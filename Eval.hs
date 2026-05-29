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

-- Un motif de case : le nom du constructeur, les variables liées, et le corps.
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
sexp2type (SSym sym) = Right $ TData sym
sexp2type (SList [x]) = sexp2type x       -- (T) est équivalent à T
sexp2type (SList (x : xs)) = do
  type1 <- sexp2type x
  type2 <- sexp2type (SList xs)
  return $ TArrow type1 type2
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
--   (lambda ((x T) ...) corps)     → ELam (avec currying automatique)
--   (let ((x T expr) ...) corps)   → ELet
--   (data ((Nom Con ...) ...) corps)→ EData   [à implanter]
--   (case expr ((motif corps)...)) → ECase   [à implanter]
--   (f arg1 arg2 ...)              → EApp (avec application gauche-associative)

-- 1. LA FONCTION RACINE (Niveau Global)
-- C'est l'interface officielle inchangée pour Main.hs. Elle valide le data global.
sexp2Exp :: Sexp -> Either Error Exp
sexp2Exp (SList [SSym "data", SList declars, body]) = case parseDecl (SList declars) of
  Left err -> Left err
  Right newdatatype -> case sexp2ExpInner body of
    Left err -> Left err
    Right expr -> Right (EData newdatatype expr)
sexp2Exp expr = sexp2ExpInner expr


-- 2. LA FONCTION INTERNE (Récursive)
-- Fidèle à 100% au code d'origine, simplement renommée pour suivre l'imbrication.
sexp2ExpInner :: Sexp -> Either Error Exp

-- L'unique ligne ajoutée pour intercepter et rejeter les data imbriqués :
sexp2ExpInner (SList (SSym "data" : _)) = Left "Syntax Error : data imbriqué interdit"

-- Réplication exacte du squelette du professeur :
sexp2ExpInner (SNum x) = Right $ EInt x
sexp2ExpInner (SSym ident) | ident `elem` reservedKeywords
  = Left $ ident ++ " is a reserved keyword"
sexp2ExpInner (SSym ident) = Right $ EVar ident
sexp2ExpInner (SList [SSym "lambda", SList [], _]) = Left "Syntax Error : No parameter"

-- Désucrage des lambda multi-paramètres :
-- (lambda ((x Int) (y Int)) corps) → ELam "x" TInt (ELam "y" TInt corps)
sexp2ExpInner (SList [SSym "lambda", SList params, body]) = do
  body' <- sexp2ExpInner body
  params' <- mapM params2Exp params
  return $ mkLam params' body'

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
-- (let ((x Int 5) (f (Int Int) (lambda ...))) corps)
-- Les liaisons sont mutuellement récursives.
sexp2ExpInner (SList [SSym "let", SList definitions, body]) = do
  body' <- sexp2ExpInner body
  params' <- mapM def2Exp definitions
  return $ ELet params' body'

  where def2Exp :: Sexp -> Either Error (Symbol, Type, Exp)
        def2Exp (SList [SSym var, t, exp]) = do
            t' <- sexp2type t
            exp' <- sexp2ExpInner exp
            return (var, t', exp')
        def2Exp _ = Left "Syntax Error : Ill formed let definition"

-- Analyse d'un case :
sexp2ExpInner (SList [SSym "case", exprSexp, SList branchesSexp]) = do 
  exprScrutinee <- sexp2ExpInner exprSexp
  patterns <- mapM parseBranch branchesSexp
  return $ ECase exprScrutinee patterns

-- Application gauche-associative :
-- (f a b c) → EApp (EApp (EApp f a) b) c
sexp2ExpInner (SList (func : args)) = do
  func' <- sexp2ExpInner func
  arg' <- mapM sexp2ExpInner args
  return $ mkApp func' arg'

  where mkApp :: Exp -> [Exp] -> Exp
        mkApp f [] = f
        mkApp f [arg] = EApp f arg
        mkApp f (a : as) =
          let inner = EApp f a
          in mkApp inner as

sexp2ExpInner _ = Left "Syntax Error : Ill formed Sexp"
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


-- TODO: Évaluer un case.
-- Évaluer l'expression scrutée (doit donner un VData).
-- Trouver le motif dont le constructeur correspond, lier les variables
-- aux arguments du VData, puis évaluer le corps dans c et environnement étendu.
eval env (ECase expr branches) =
  let valScrutinee = eval env expr
  in case valScrutinee of
       -- Si c'est bien un VData (ce qui est garanti par le typeCheck), on continue normalement :
       VData nomConst argsValeurs -> evalBranch env nomConst argsValeurs branches
       
       -- LE FILET DE SÉCURITÉ : si par malheur ça n'est pas un VData, on lève une belle erreur :
       _ -> error "Runtime Error : case sur une valeur non-Data"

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
lookupSym [] sym = Left $ "Not in scope variable : " ++ show sym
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
    else Left "Argument's type does not match the input type of the function."
  (Left err, _) -> Left err
  (_, Left err) -> Left err
  (_, _) -> Left "Application malformation."

-- Typage d'un let (Mutuellement récursif + Unicité des noms)
typeCheck env (ELet defs expr2) =
  let nomsDefs = [sym | (sym, _, _) <- defs]
  in if not (allDistinct nomsDefs)
     then Left "Type Error : noms de variables dupliqués dans le let"
     else 
       -- 1. Créer l'environnement mutuellement récursif complet
       let env2 = [(sym, t) | (sym, t, _) <- defs] ++ env
       -- 2. Vérifier que chaque expression de définition a le bon type
       in case mapM (\(_, t, exprDef) -> do
                        tDef <- typeCheck env2 exprDef
                        if t == tDef then Right t else Left "Type mismatch in definitions."
                    ) defs of
            Left err -> Left err
            Right _  -> typeCheck env2 expr2

typeCheck env (EData _ (EData _ _)) = Left "Can't define a data in a data expression."
typeCheck env (EData ndts body) = do
  dataEnv <- typeCheckNdt ndts
  typeCheck (dataEnv ++ env) body

  
-- TODO: Vérifier le type d'un case.
-- L'expression scrutée doit être de type TData nomType.
-- Pour chaque motif :
--   - retrouver le type du constructeur dans l'environnement
--   - lier les variables aux types des arguments du constructeur
--   - typer le corps dans cet environnement étendu
-- Vérifications supplémentaires :
--   - tous les constructeurs du type doivent être couverts (exhaustivité)
--   - tous les corps doivent avoir le même type

-- Typage d'un case (Exhaustivité parfaite)
typeCheck env (ECase expr branches) = do
  -- 1. L'expression scrutée
  typeExpr <- typeCheck env expr
  nomTypeData <- case typeExpr of
    TData nom -> Right nom
    _         -> Left "Type Error : l'expression du case doit être un type algébrique (Data)"
    
  -- 2. EXHAUSTIVITÉ ET DOUBLONS
  -- On cherche TOUS les constructeurs de ce type dans l'environnement.
  -- Règle Haskell : un constructeur commence par une majuscule !
  let getRetType (TArrow _ t2) = getRetType t2
      getRetType t = t
      
      isConstructor sym = not (null sym) && head sym `elem` ['A'..'Z']
      
      constructeursAttendus = [ sym | (sym, t) <- env, isConstructor sym, getRetType t == TData nomTypeData ]
      
      nomsFournis = [ nom | (nom, _, _) <- branches ]
      
  if not (allDistinct nomsFournis)
  then Left "Type Error : constructeurs dupliqués dans le case"
  else if not (all (`elem` nomsFournis) constructeursAttendus) || not (all (`elem` constructeursAttendus) nomsFournis)
  then Left "Type Error : exhaustivité non respectée (constructeur manquant ou invalide)"
  else do
    -- 3. Vérifier chaque branche
    typesBranches <- mapM (checkBranch env nomTypeData) branches
    
    -- 4. Tous les corps doivent avoir le même type
    case typesBranches of
      [] -> Left "Type Error : case vide"
      (premierType : autresTypes) 
        | all (== premierType) autresTypes -> Right premierType
        | otherwise -> Left "Type Error : les branches ne retournent pas toutes le même type"


--eval (for EData)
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

--typeCheck (for EData)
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


--sexpr2Exp (for EData)
parseDecl :: Sexp -> Either String [NewDataType]
parseDecl (SList decls) =
  mapM parseOneDecl decls
parseDecl _ = Left "Syntax Error : ill formed data declaration"

parseOneDecl :: Sexp -> Either String NewDataType
parseOneDecl (SList (SSym typeName : constructors)) = do
  cons <- mapM parseCons constructors
  return (typeName, cons)
parseOneDecl _ = Left "Syntax Error : ill formed type declaration"

parseCons :: Sexp -> Either String DataConstructor
parseCons (SSym name) =
  Right (name, [])

parseCons (SList (SSym name : types)) = do
  ts <- mapM sexp2type types
  return (name, ts)
parseCons _ = Left "Syntax Error : ill formed constructor"

-- Fonction d'aide pour analyser une seule branche d'un ECase
parseBranch :: Sexp -> Either Error CasePattern

-- Cas A : Motif sans argument
parseBranch (SList [SSym constructeur, corpsSexp]) = do
  corpsExp <- sexp2Exp corpsSexp
  return (constructeur, [], corpsExp)
  
-- Cas B : Motif avec arguments liés
parseBranch (SList [SList (SSym constructeur : varsSexp), corpsSexp]) = do
  variables <- mapM id2Exp varsSexp
  corpsExp <- sexp2Exp corpsSexp
  return (constructeur, variables, corpsExp)
  
-- Cas d'erreur
parseBranch _ = Left "Syntax Error : Ill formed case pattern"

evalBranch :: Env -> Symbol -> [Value] -> [CasePattern] -> Value
evalBranch env nomConst argsValeurs ((nomPat, varsPat, corps):reste)
  -- Si le nom du constructeur correspond au motif actuel :
  | nomConst == nomPat = 
      -- On associe (zip) les noms des variables avec les valeurs réelles
      let variablesLiees = zip varsPat argsValeurs
          nouvelEnv = variablesLiees ++ env
      -- On évalue le corps dans cet environnement étendu
      in eval nouvelEnv corps
      
  -- Sinon, on passe à la branche suivante (appel récursif)
  | otherwise = evalBranch env nomConst argsValeurs reste
  
-- Cas d'erreur (ne devrait pas arriver si le typeCheck garantit l'exhaustivité)
evalBranch _ _ _ [] = error "Pattern matching failed: no matching branch"

checkBranch :: Tenv -> Symbol -> CasePattern -> Either Error Type
checkBranch env nomTypeData (nomConst, variables, corps) = do
  -- a. Trouver le type du constructeur dans l'environnement
  typeConst <- lookupSym env nomConst
  
  -- b. Extraction des arguments et du type de retour
  let getArgsAndRetType (TArrow t1 t2) = 
        let (args, ret) = getArgsAndRetType t2 
        in (t1 : args, ret)
      getArgsAndRetType tRetour = ([], tRetour) 
      
  let (typesAttendus, typeRetour) = getArgsAndRetType typeConst
  
  -- c. Vérifications de sécurité
  if typeRetour /= TData nomTypeData
  then Left $ "Type Error : le constructeur " ++ nomConst ++ " ne correspond pas au type " ++ nomTypeData
  else if length variables /= length typesAttendus
  then Left $ "Type Error : mauvais nombre de variables pour le constructeur " ++ nomConst
  else if not (allDistinct variables)  -- <-- CORRECTION ICI : Unicité garantie
  then Left "Type Error : variables dupliquées dans le motif du case"
  else do
    -- d. Associer les noms des variables à leurs types et étendre
    let variablesLiees = zip variables typesAttendus
    let nouvelEnv = variablesLiees ++ env
    
    -- e. Typer le corps de la branche dans ce nouvel environnement
    typeCheck nouvelEnv corps