{- HLINT ignore "Use record patterns" -}
module Eval where

import Parseur ( Sexp(..), Symbol )

-- ===========================================================================
-- Types
-- ===========================================================================
-- Représentation des types du mini-Haskell.
--   TInt         : le type entier primitif
--   TData sym    : un type algébrique nommé (ex. Bool, ListInt)
--   TArrow t1 t2 : un type fonction t1 -> t2

data Type = TInt
          | TData Symbol
          | TArrow Type Type
          deriving (Eq)

-- Affichage des types : les flèches sont associatives à droite,
-- on parenthèse uniquement le côté gauche si c'est lui-même une flèche.
instance Show Type where
  show :: Type -> String
  show TInt = "Int"
  show (TData sym) = sym
  show (TArrow t1 t2) = showParen' t1 ++ " -> " ++ show t2
    where showParen' x@(TArrow _ _) = "(" ++ show x ++ ")"
          showParen' x = show x

-- Un constructeur de données : son nom et la liste de ses types d'arguments.
-- Ex. : (Cons Int ListInt) → ("Cons", [TInt, TData "ListInt"])
type DataConstructor = (Symbol, [Type])

-- Une déclaration de type algébrique : le nom du type et ses constructeurs.
-- Ex. : (ListInt Nil (Cons Int ListInt)) → ("ListInt", [("Nil",[]), ("Cons",[TInt, TData "ListInt"])])
type NewDataType = (Symbol, [DataConstructor])

-- Un motif de case : le nom du constructeur, les variables liées, et le body.
-- Ex. : ((Cons h t) (+ 1 n)) → ("Cons", ["h","t"], EApp ...)
type CasePattern = (Symbol, [Symbol], Exp)

-- ===========================================================================
-- Expressions
-- ===========================================================================
-- Arbre syntaxique abstrait (ASA) du mini-Haskell.
--   EInt n          : littéral entier
--   EVar x          : variable
--   EApp f a        : application f a
--   ELam x t e      : fonction anonyme (lambda (x t) e)
--   ELet ds e       : liaison let ; ds = [(nom, type, expr)]
--   EData decls e   : déclaration de types algébriques suivie d'une expression
--   ECase e pats    : filtrage par motif

data Exp = EInt Int
         | EVar Symbol
         | EApp Exp Exp
         | ELam Symbol Type Exp
         | ELet [(Symbol, Type, Exp)] Exp
         | EData [NewDataType] Exp
         | ECase Exp [CasePattern]
         deriving (Eq)

-- ===========================================================================
-- Valeurs (résultats de l'évaluation)
-- ===========================================================================
-- VInt n          : entier
-- VLam x e env   : fermeture (lambda + environnement de capture)
-- VPrim f        : fonction primitive Haskell (+, -, *)
-- VData name vs  : valeur construite (ex. Cons 1 Nil → VData "Cons" [VInt 1, VData "Nil" []])

data Value = VInt Int
           | VLam Symbol Exp Env
           | VPrim (Value -> Value)
           | VData Symbol [Value]

-- Affichage des valeurs :
--   - un constructeur sans arguments s'affiche tel quel (ex. "True")
--   - un constructeur avec arguments est parenthésé (ex. "(Cons 1 Nil)")
--   - les fonctions ne sont pas affichables
instance Show Value where
  show (VInt n) = show n
  show (VData name []) = name
  show (VData name args) = "(" ++ name ++ " " ++ unwords (map show args) ++ ")"
  show _ = "<function>"

-- Égalité structurelle : deux valeurs sont égales si elles ont le même
-- constructeur et les mêmes arguments. Les fonctions ne sont jamais égales.
instance Eq Value where
  (VInt n1) == (VInt n2) = n1 == n2
  (VData n1 a1) == (VData n2 a2) = n1 == n2 && a1 == a2
  -- Les fonctions et primitives ne sont pas comparables
  _ == _ = False

-- ===========================================================================
-- Environnements
-- ===========================================================================
-- Un environnement associe des noms de variables à leurs valeurs.
-- On le représente comme une liste de paires (nom, valeur) ;
-- la recherche se fait de gauche à droite (les liaisons plus récentes
-- masquent les plus anciennes).

type Env = [(Symbol, Value)]

-- Environnement initial avec les opérateurs arithmétiques primitifs.
-- Chaque opérateur est une fonction curryfiée : (Int -> Int -> Int).
env0 :: Env
env0 = [("+", prim (+)),
        ("-", prim (-)),
        ("*", prim (*))]
  where prim op =
          VPrim (\ (VInt x) -> VPrim (\ (VInt y) -> VInt (x `op` y)))

type Error = String

-- ===========================================================================
-- Analyse syntaxique : Sexp → Exp
-- ===========================================================================

-- Vérifie qu'un Sexp est bien un identifiant et retourne son nom.
id2Exp :: Sexp -> Either Error Symbol
id2Exp (SSym var) = Right var
id2Exp _ = Left "Syntax Error : Expecting an identifier"

-- Convertit un Sexp représentant un type en valeur de type Type.
-- Les types sont représentés comme des listes S-expression :
--   Int            → TInt
--   Bool           → TData "Bool"
--   (Int Int)      → TArrow TInt TInt        (fonction de Int vers Int)
--   (Bool Int Int) → TArrow (TData "Bool") (TArrow TInt TInt)
-- Une liste de longueur n≥2 est interprétée comme n-1 flèches (associativité droite).
sexp2type :: Sexp -> Either Error Type
sexp2type (SSym "Int") = Right TInt
sexp2type (SSym sym) = Right (TData sym)
sexp2type (SList [x]) = sexp2type x       -- (T) est équivalent à T
sexp2type (SList (x : xs)) = do
  type1 <- sexp2type x
  type2 <- sexp2type (SList xs)
  return (TArrow type1 type2)
sexp2type _ = Left "Ill formed type"

-- Mots-clés réservés : ils ne peuvent pas être utilisés comme variables.
reservedKeywords :: [Symbol]
reservedKeywords = ["lambda", "let", "case", "data", "Error"]

-- Convertit un Sexp (arbre S-expression issu du parseur) en Exp (ASA).
-- Le pipeline complet est : String → Sexp → Exp → (typeCheck) → (eval) → Value
--
-- Syntaxe reconnue :
--   n                              → EInt n
--   x                              → EVar x
--   (lambda ((x T) ...) body)     → ELam (avec currying automatique)
--   (let ((x T expr) ...) body)   → ELet
--   (data ((Nom Con ...) ...) body)→ EData   [à implanter]
--   (case expr ((motif body)...)) → ECase   [à implanter]
--   (f arg1 arg2 ...)              → EApp (avec application gauche-associative)
sexp2Exp :: Sexp -> Either Error Exp
sexp2Exp sexp
  | hasNestedData sexp = Left "Syntax Error : nested data are forbidden."
  | otherwise = sexp2ExpRaw sexp

sexp2ExpRaw :: Sexp -> Either Error Exp
sexp2ExpRaw (SNum x) = Right (EInt x)
sexp2ExpRaw (SSym ident) | ident `elem` reservedKeywords
  = Left (ident ++ " is a reserved keyword")
sexp2ExpRaw (SSym ident) = Right (EVar ident)
sexp2ExpRaw (SList [SSym "lambda", SList [], _]) = Left "Syntax Error : No parameter"

-- Désucrage des lambda multi-paramètres :
-- (lambda ((x Int) (y Int)) body) → ELam "x" TInt (ELam "y" TInt body)
sexp2ExpRaw (SList [SSym "lambda", SList params, body]) = do
  body' <- sexp2Exp body
  params' <- mapM params2Exp params
  if not (allDistinct (map fst params'))
    then Left "Syntax Error : duplicated lambda parameters."
    else return (mkLam params' body')

  where params2Exp :: Sexp -> Either Error (Symbol, Type)
        params2Exp (SList [SSym var, t]) = do
            t' <- sexp2type t
            return (var, t')
        params2Exp _ = Left "Syntax Error : Ill formed parameter"

        mkLam :: [(Symbol, Type)] -> Exp -> Exp
        mkLam [(var, t)] body2 = ELam var t body2
        mkLam ((var, t) : xs) body2 = ELam var t (mkLam xs body2)
        mkLam _ _ = undefined -- Pattern impossible à rejoindre

-- Analyse d'un let :
-- (let ((x Int 5) (f (Int Int) (lambda ...))) body)
-- Les liaisons sont mutuellement récursives.
sexp2ExpRaw (SList [SSym "let", SList [], _]) = Left "Syntax Error : no variables declarations for let expression."
sexp2ExpRaw (SList [SSym "let", SList definitions, body]) = do
  body' <- sexp2Exp body
  params' <- mapM def2Exp definitions
  return (ELet params' body')

  where def2Exp :: Sexp -> Either Error (Symbol, Type, Exp)
        def2Exp (SList [SSym var, t, exp]) = do
            t' <- sexp2type t
            exp' <- sexp2Exp exp
            return (var, t', exp')
        def2Exp _ = Left "Syntax Error : Ill formed let definition"

sexp2ExpRaw (SList [SSym "data", SList [], _]) = Left "Syntax Error : no declarations in case expression."
sexp2ExpRaw (SList [SSym "data", SList declars, body]) = case parseDecl (SList declars) of
  Left err -> Left err
  Right newdatatype -> case sexp2Exp body of
    Left err -> Left err
    Right expr -> Right (EData newdatatype expr)

sexp2ExpRaw (SList [SSym "case", _, SList []]) = Left "Syntaxe Error : no case branch."
sexp2ExpRaw (SList [SSym "case", exprSexp, SList branchesSexp]) = do 
  exprS <- sexp2Exp exprSexp
  patterns <- mapM parseBranch branchesSexp
  return (ECase exprS patterns)

sexp2ExpRaw (SList [_]) =
  Left "Syntax Error : Singleton expression"
-- Application gauche-associative :
-- (f a b c) → EApp (EApp (EApp f a) b) c
sexp2ExpRaw (SList (func : args)) = do
  func' <- sexp2Exp func
  arg' <- mapM sexp2Exp args
  return (mkApp func' arg')

  where mkApp :: Exp -> [Exp] -> Exp
        mkApp f [arg] = EApp f arg
        mkApp f (a : as) =
          let inner = EApp f a
          in mkApp inner as

sexp2ExpRaw _ = Left "Syntax Error : Ill formed Sexp"

-- ===========================================================================
-- Évaluation
-- ===========================================================================

-- Recherche d'une variable dans l'environnement d'évaluation.
-- Erreur à l'exécution si la variable est absente (ne devrait pas arriver
-- après le typeCheck).
lookupVar :: [(Symbol, Value)] -> Symbol -> Value
lookupVar [] sym = error "oups ..."
lookupVar ((s,v) : _) sym | s == sym =  v
lookupVar (_ : xs) sym = lookupVar xs sym

-- Évalue une expression dans un environnement et retourne une valeur.
-- L'environnement env est une liste de paires (nom, valeur) représentant
-- les variables accessibles au point d'évaluation.
eval :: Env -> Exp -> Value
eval _ (EInt x) = VInt x
eval env (EVar sym) = lookupVar env sym

eval env (ELam sym t expr) = VLam sym expr env

eval env (EApp f arg) = case eval env f of
  VLam sym body envF -> eval ((sym, eval env arg):envF) body
  VPrim fun -> fun (eval env arg)
  _ -> error "Trying to apply a non-function."

eval env (ELet defs expr) = let env2 = [(sym, eval env2 expr2) | (sym, _, expr2) <- defs]++env
  in eval env2 expr

eval env (EData ndts body) =
  let envData = concatMap evalDataType ndts
      env' = envData ++ env
  in eval env' body


eval env (ECase expr branches) =
  let valS = eval env expr
  in case valS of
       VData constName valArgs -> evalBranch env constName valArgs branches
       _ -> error "Case on a non-Data value."

-- ===========================================================================
-- Vérification de types
-- ===========================================================================

-- Un environnement de typage associe des noms de variables à leurs types.
type Tenv = [(Symbol, Type)]

-- Environnement de typage initial avec les opérateurs arithmétiques.
tenv0 :: Tenv
tenv0 = [("+", TArrow TInt (TArrow TInt TInt)),
         ("-", TArrow TInt (TArrow TInt TInt)),
         ("*", TArrow TInt (TArrow TInt TInt))]

-- Recherche d'un symbole dans l'environnement de typage.
-- Retourne une erreur si le symbole n'est pas lié.
lookupSym :: [(Symbol, Type)] -> Symbol -> Either Error Type
lookupSym [] sym = Left ("Not in scope variable : " ++ show sym)
lookupSym ((s,v) : _) sym | s == sym = Right v
lookupSym (_ : xs) sym = lookupSym xs sym

-- Inférence/vérification de type d'une expression dans un environnement.
-- Retourne le type de l'expression, ou un message d'erreur.
typeCheck :: Tenv -> Exp -> Either Error Type
typeCheck _ (EInt _) = Right TInt
typeCheck env (EVar sym) = lookupSym env sym

typeCheck env (ELam sym t expr) = case typeCheck ((sym, t):env) expr of
  Left err -> Left err
  Right bodyType -> Right (TArrow t bodyType)

typeCheck env (EApp f arg) = case (typeCheck env f, typeCheck env arg) of
  (Right (TArrow t1 t2), Right t3) -> if t1 == t3
    then Right t2
    else Left "Type Error : Argument's type does not match the input type of the function."
  (Left err, _) -> Left err
  (_, Left err) -> Left err
  (_, _) -> Left "Type Error : Application malformation."

typeCheck env (ELet defs _)
  | not (allDistinct [sym | (sym, _, _) <- defs]) =
      Left "Type Error : duplicated let variable."
typeCheck env (ELet [] expr2) = typeCheck env expr2
typeCheck env (ELet ((sym, t, expr1):restDefs) expr2) = let env2 = ((sym,t):[(sym2, t2) | (sym2, t2, _) <- restDefs] ++env) in
  case typeCheck env2 expr1 of
    Left err -> Left err
    Right t1 -> if t1 == t
      then typeCheck env2 (ELet restDefs expr2)
      else Left "Type Error : Type mismatch in definitions."

typeCheck env (EData ndts body) = do
  dataEnv <- typeCheckNdt ndts
  typeCheck (dataEnv ++ env) body

typeCheck env (ECase expr branches) = do
  typeExpr <- typeCheck env expr
  nameTypeData <- case typeExpr of
    TData name -> Right name
    _ -> Left "Type Error : case expression has to be a Data type."

  let getRetType (TArrow _ t2) = getRetType t2
      getRetType t = t
      
      isConstructor sym = not (null sym) && head sym `elem` ['A'..'Z']
      
      expectedCons = [sym | (sym, t) <- env, isConstructor sym, getRetType t == TData nameTypeData]
      
      names = [name | (name, _, _) <- branches]
      
  if not (allDistinct names)
  then Left "Type Error : duplicated constructors in case expression."
  else if not (all (`elem` names) expectedCons) || not (all (`elem` expectedCons) names)
  then Left "Type Error : missing or invalid constructor."
  else do
    branchesTypes <- mapM (checkBranch env nameTypeData) branches
    
    case branchesTypes of
      [] -> Left "Type Error : empty case"
      (fstType : othTypes)
        | all (== fstType) othTypes -> Right fstType
        | otherwise -> Left "Type Error : different types between branches."


-- ------Helpers------
-- For eval EData
evalDataType :: NewDataType -> Env
evalDataType (_, constructors) =
  map evalConstructor constructors

evalConstructor :: DataConstructor -> (Symbol, Value)
evalConstructor (name, argTypes) =
  (name, makeConstructor name (length argTypes))

makeConstructor :: Symbol -> Int -> Value
makeConstructor name arity =
  build [] arity
  where
    build argsLeft 0 = VData name (reverse argsLeft)
    build argsLeft n = VPrim (\v -> build (v : argsLeft) (n - 1))


-- For typeCheck EData
typeCheckNdt :: [NewDataType] -> Either Error Tenv
typeCheckNdt ndts
  | "Int" `elem` typeNames =
      Left "Cannot redefine Int."
  | not (allDistinct typeNames) =
      Left "Duplicate data type name."
  | not (allDistinct constructorNames) =
      Left "Duplicate constructor name."
  | otherwise =
      Right (concatMap constructorsToTenv ndts)
  where
    typeNames :: [Symbol]
    typeNames = map fst ndts

    constructorNames :: [Symbol]
    constructorNames =
      concatMap (\(_, constructors) -> map fst constructors) ndts

constructorsToTenv :: NewDataType -> Tenv
constructorsToTenv (typeName, constructors) =
  map (constructorToType typeName) constructors

constructorToType :: Symbol -> DataConstructor -> (Symbol, Type)
constructorToType typeName (constructorName, argTypes) =
  (constructorName, foldr TArrow (TData typeName) argTypes)

allDistinct :: Eq a => [a] -> Bool
allDistinct [] = True
allDistinct (x:xs) =
  x `notElem` xs && allDistinct xs


-- For sexp2Exp EData
parseDecl :: Sexp -> Either String [NewDataType]
parseDecl (SList decls) =
  mapM parseOneDecl decls
parseDecl _ = Left "Syntax Error : ill formed data declaration"

parseOneDecl :: Sexp -> Either String NewDataType
parseOneDecl (SList (SSym typeName : constructors)) = do
  cons <- mapM parseCons constructors
  return (typeName, cons)
parseOneDecl _ = Left "Syntax Error : malformed type declaration"

parseCons :: Sexp -> Either String DataConstructor
parseCons (SSym name) =
  Right (name, [])

parseCons (SList (SSym name : types)) = do
  ts <- mapM sexp2type types
  return (name, ts)
parseCons _ = Left "Syntax Error : malformed constructor"

-- Detect a data expression anywhere in a S-expression.
containsDataSexp :: Sexp -> Bool
containsDataSexp (SList (SSym "data" : _)) = True
containsDataSexp (SList xs) = any containsDataSexp xs
containsDataSexp _ = False

-- Authorize data only if it is the root of the expression.
-- In that case, we verify if the body does not contain any other data.
hasNestedData :: Sexp -> Bool
hasNestedData (SList [SSym "data", _, body]) = containsDataSexp body
hasNestedData sexp = containsDataSexp sexp


-- For sexp2Exp ECase
parseBranch :: Sexp -> Either Error CasePattern

parseBranch (SList [SSym cons, bodySexp]) = do
  bodyExp <- sexp2Exp bodySexp
  return (cons, [], bodyExp)

parseBranch (SList [SList (SSym cons : varsSexp), bodySexp]) = do
  vars <- mapM id2Exp varsSexp
  bodyExp <- sexp2Exp bodySexp
  return (cons, vars, bodyExp)

parseBranch _ = Left "Syntax Error : malformed case pattern"


-- For eval ECase
evalBranch :: Env -> Symbol -> [Value] -> [CasePattern] -> Value
evalBranch env constName valArgs ((namePat, varsPat, body):rest)
  | constName == namePat = 
      let linkedVars = zip varsPat valArgs
          newEnv = linkedVars ++ env
      in eval newEnv body
  | otherwise = evalBranch env constName valArgs rest
evalBranch _ _ _ [] = error "Pattern matching failed: no matching branch"


-- For typeCheck ECase
checkBranch :: Tenv -> Symbol -> CasePattern -> Either Error Type
checkBranch env nameTypeData (constName, vars, body) = do
  consType <- lookupSym env constName
  let getArgsAndRetType (TArrow t1 t2) = 
        let (args, ret) = getArgsAndRetType t2 
        in (t1 : args, ret)
      getArgsAndRetType tOutput = ([], tOutput) 
  let (expectedType, outputType) = getArgsAndRetType consType
  
  if outputType /= TData nameTypeData
  then Left ("Type Error : constructor " ++ constName ++ " does not match the type." ++ nameTypeData)
  else if length vars /= length expectedType
  then Left ("Type Error : incorrect amount of variable for the constructor." ++ constName)
  else if not (allDistinct vars)
  then Left "Type Error : duplicated vars in case's pattern."
  else do
    let linkedVars = zip vars expectedType
    let newEnv = linkedVars ++ env
    typeCheck newEnv body
