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
sexp2Exp :: Sexp -> Either Error  Exp
sexp2Exp (SNum x) = Right $ EInt x
sexp2Exp (SSym ident) | ident `elem` reservedKeywords
  = Left $ ident ++ " is a reserved keyword"
sexp2Exp (SSym ident) = Right $ EVar ident
sexp2Exp (SList [SSym "lambda", SList [], _]) = Left "Syntax Error : No parameter"

-- Désucrage des lambda multi-paramètres :
-- (lambda ((x Int) (y Int)) corps) → ELam "x" TInt (ELam "y" TInt corps)
sexp2Exp (SList [SSym "lambda", SList params, body]) = do
  body' <- sexp2Exp body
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
sexp2Exp (SList [SSym "let", SList definitions, body]) = do
  body' <- sexp2Exp body
  params' <- mapM def2Exp definitions
  return $ ELet params' body'

  where def2Exp :: Sexp -> Either Error (Symbol, Type, Exp)
        def2Exp (SList [SSym var, t, exp]) = do
            t' <- sexp2type t
            exp' <- sexp2Exp exp
            return (var, t', exp')
        def2Exp _ = Left "Syntax Error : Ill formed let definition"

-- TODO: Analyse d'une déclaration de types algébriques.
-- Syntaxe : (data ((NomType Con1 (Con2 T1 T2) ...) ...) corps)
-- Chaque type est une liste dont le premier élément est le nom du type,
-- suivis de ses constructeurs. Un constructeur est soit un symbole (0 argument)
-- soit une liste (nom + types des arguments).
-- Retourner EData avec la liste des NewDataType et le corps parsé.
sexp2Exp (SList [SSym "data", SList _, _]) = error "TODO: implanter sexp2Exp pour EData"

-- TODO: Analyse d'un filtrage par motif.
-- Syntaxe : (case expr ((Con1 corps1) ((Con2 x y) corps2) ...))
-- Chaque motif est soit (Con corps) pour un constructeur sans argument,
-- soit ((Con x y ...) corps) pour un constructeur avec variables liées.
-- Retourner ECase avec l'expression scrutée et la liste des CasePattern.
sexp2Exp (SList [SSym "case", exprSexp, SList branchesSexp]) = do 
  exprScrutinee <- sexp2Exp exprSexp
  patterns <- mapM parseBranch branchesSexp
  return $ ECase exprScrutinee patterns

-- Application gauche-associative :
-- (f a b c) → EApp (EApp (EApp f a) b) c
sexp2Exp (SList (func : args)) = do
  func' <- sexp2Exp func
  arg' <- mapM sexp2Exp args
  return $ mkApp func' arg'

  where mkApp :: Exp -> [Exp] -> Exp
        mkApp f [arg] = EApp f arg
        mkApp f (a : as) =
          let inner = EApp f a
          in mkApp inner as


sexp2Exp _ = Left "Syntax Error : Ill formed Sexp"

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

-- TODO: Évaluer une déclaration data.
-- Les constructeurs deviennent des valeurs dans l'environnement :
--   - constructeur sans argument → VData "Nom" []
--   - constructeur avec n arguments → une suite de VPrim qui accumulent
--     les arguments et produisent un VData quand tous sont fournis.
eval _ (EData _ _) = error "TODO: implanter eval pour EData"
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

typeCheck env (ELet [] expr2) = typeCheck env expr2
typeCheck env (ELet ((sym, t, expr1):restDefs) expr2) = let env2 = ((sym, t):[(sym2, t2) | (sym2, t2, _) <- restDefs]++env) in
  case typeCheck env2 expr1 of
    Left err -> Left err
    Right t1 -> if t1 == t
      then typeCheck env2 (ELet restDefs expr2)
      else Left "Type mismatch in definitions."
-- TODO: Vérifier le type d'une déclaration data.
-- Vérifications à effectuer :
--   1. Int ne peut pas être redéfini
--   2. Les noms de types sont tous distincts
--   3. Les noms de constructeurs sont tous distincts (globalement)
--   4. Les déclarations data ne peuvent pas être imbriquées
-- Chaque constructeur (Nom T1 T2) introduit une liaison dans l'environnement
-- de type : Nom :: T1 -> T2 -> NomType.
-- Le corps est ensuite typé dans cet environnement étendu.
typeCheck _ (EData _ _) = error "TODO: implanter typeCheck pour EData"
-- TODO: Vérifier le type d'un case.
-- L'expression scrutée doit être de type TData nomType.
-- Pour chaque motif :
--   - retrouver le type du constructeur dans l'environnement
--   - lier les variables aux types des arguments du constructeur
--   - typer le corps dans cet environnement étendu
-- Vérifications supplémentaires :
--   - tous les constructeurs du type doivent être couverts (exhaustivité)
--   - tous les corps doivent avoir le même type
typeCheck env (ECase expr branches) = do
  -- 1. Vérifier que l'expression testée est bien un type algébrique
  typeExpr <- typeCheck env expr
  nomTypeData <- case typeExpr of
    TData nom -> Right nom
    _         -> Left "Type Error : l'expression du case doit être un type algébrique (Data)"

  -- 2. Vérifier chaque branche individuellement
  typesBranches <- mapM (checkBranch env nomTypeData) branches

  -- 3. Vérifier que TOUTES les branches retournent exactement le même type
  case typesBranches of
    [] -> Left "Type Error : case vide"
    (premierType : autresTypes) 
      | all (== premierType) autresTypes -> Right premierType
      | otherwise                        -> Left "Type Error : les branches ne retournent pas toutes le même type"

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
  
  -- b. (LA PARTIE DIFFICILE RÉSOLUE) 
  -- Petite fonction récursive qui "mange" les TArrow pour extraire les arguments
  -- Elle retourne une paire : (Liste des types des arguments, Type de retour final)
  let getArgsAndRetType (TArrow t1 t2) = 
        let (args, ret) = getArgsAndRetType t2 
        in (t1 : args, ret)
      getArgsAndRetType tRetour = ([], tRetour) -- Cas de base : on est arrivé au bout
      
  let (typesAttendus, typeRetour) = getArgsAndRetType typeConst
  
  -- c. Vérifications de sécurité (très importantes pour le TP)
  if typeRetour /= TData nomTypeData
  then Left $ "Type Error : le constructeur " ++ nomConst ++ " ne correspond pas au type " ++ nomTypeData
  else if length variables /= length typesAttendus
  then Left $ "Type Error : mauvais nombre de variables pour le constructeur " ++ nomConst
  else do
    -- d. Associer les noms des variables à leurs types (zip) et étendre l'environnement
    let variablesLiees = zip variables typesAttendus
    let nouvelEnv = variablesLiees ++ env
    
    -- e. Typer le corps de la branche dans ce nouvel environnement
    typeCheck nouvelEnv corps