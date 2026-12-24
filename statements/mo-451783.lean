import Mathlib

open Nat.Partrec Denumerable
noncomputable section
namespace OMA.S_mo_451783

/-- Symbol 0 is equality. A function of arity m is recorded by its
(m+1)-ary graph, result last, including constants when m = 0. -/
structure Lang where
  valid : ℕ → Bool
  arity : ℕ → ℕ
  graph : ℕ → Bool
  cv : Computable valid
  ca : Computable arity
  cg : Computable graph
  eq0 : valid 0 = true ∧ arity 0 = 2 ∧ graph 0 = false
  pos : ∀ r, graph r = true → 0 < arity r

structure Model (L : Lang) where
  rel : ℕ → List ℕ → Bool
  comp : Computable₂ rel
  eqn : ∀ x y, rel 0 [x,y] = decide (x=y)
  typed : ∀ r xs, rel r xs = true → L.valid r = true ∧ xs.length = L.arity r
  total : ∀ r xs, L.valid r = true → L.graph r = true → xs.length + 1 = L.arity r →
    ∃! y, rel r (xs ++ [y]) = true

def Iso {L : Lang} (A B : Model L) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧ Function.LeftInverse g f ∧
    Function.LeftInverse f g ∧ ∀ r xs, A.rel r xs = B.rel r (xs.map f)

open Nat.Partrec Denumerable

/-- 前 n 个预言值，按逆序配对。 -/
def oraclePrefix (o : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => Nat.pair (o i) r) n

/-- 部分可计算泛函的索引。标记零是普通程序。其余程序按 s 的顺序
枚举 (时间界, 有限预言前缀长度)，取首次停机输出。任何预言机都可在有限
前缀上模拟，遇到越界查询就不返回，因此这种编号容纳所有预言机程序。 -/
def runO (e : ℕ) (oracle : ℕ → ℕ) (x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun s =>
    Nat.casesOn (motive := fun _ => Option ℕ) e.unpair.1
      (Code.evaln s (ofNat Code e.unpair.2) x)
      (fun _ => Code.evaln s.unpair.1 (ofNat Code e.unpair.2)
        (Nat.pair x (Nat.pair s.unpair.2 (oraclePrefix oracle s.unpair.2))))


/-- A finite term with de Bruijn variables, allowing nullary symbols. -/
inductive ScottTerm where
  | var (i : ℕ)
  | app (r n : ℕ) (args : Fin n → ScottTerm)

def termOK (L : Lang) (d : ℕ) : ScottTerm → Prop
  | .var i => i < d
  | .app r n args => L.valid r = true ∧ L.graph r = true ∧ L.arity r = n+1 ∧
      ∀ i, termOK L d (args i)

def termCode (env : List ℕ) (d : ℕ) : ScottTerm → ℕ
  | .var i => if i < d then Nat.pair 0 i else Nat.pair 1 ((env[i-d]?).getD 0)
  | .app r _ args => Nat.pair (r+2) (Encodable.encode (List.ofFn fun i => termCode env d (args i)))

/-- The value is uniquely specified on well-formed applications by Model.total. -/
def termValue {L : Lang} (B : Model L) (env : List ℕ) : ScottTerm → ℕ
  | .var i => (env[i]?).getD 0
  | .app r _ args => Classical.epsilon fun y =>
      B.rel r ((List.ofFn fun i => termValue B env (args i)) ++ [y]) = true

def isVariable : ScottTerm → Prop
  | .var _ => True
  | .app .. => False

/-- Reserve the short literal code for R(variables) and F(variables) = y.
All other atoms use the long code. Thus the choice of coding carries no
extra oracle information. -/
def longAtom (r : ℕ) (ts : List ScottTerm) : Prop :=
  (∃ t ∈ ts, ¬ isVariable t) ∧
  ¬ (r = 0 ∧ ∃ f n, ∃ args : Fin n → ScottTerm, ∃ y,
    ts = [.app f n args, .var y] ∧ ∀ i, isVariable (args i))

/-- Function symbols are recorded by their graphs. Indices are de Bruijn
indices. The unused children of a finite connective are ignored everywhere. -/
inductive ScottFrm where
  | lit (r : ℕ) (is : List ℕ) (sign : Bool)
  | terms (r : ℕ) (ts : List ScottTerm) (sign : Bool)
  | ex (p : ScottFrm)
  | all (p : ScottFrm)
  | con (size : Option ℕ) (p : ℕ → ScottFrm)
  | dis (size : Option ℕ) (p : ℕ → ScottFrm)
  | imp (p q : ScottFrm)

def good (L : Lang) (r : ℕ) (is : List ℕ) : Prop :=
  L.valid r = true ∧ is.length = L.arity r

def inside (size : Option ℕ) (i : ℕ) := ∀ n ∈ size, i < n

def Closed (L : Lang) (d : ℕ) : ScottFrm → Prop
  | .lit r is _ => good L r is ∧ ∀ i ∈ is, i < d
  | .terms r ts _ => L.valid r = true ∧ L.graph r = false ∧ ts.length = L.arity r ∧
      longAtom r ts ∧ ∀ t ∈ ts, termOK L d t
  | .ex p | .all p => Closed L (d+1) p
  | .con s p | .dis s p => ∀ i, inside s i → Closed L d (p i)
  | .imp p q => Closed L d p ∧ Closed L d q

/-- A lookup in the labelled tree substitutes the parameter values at the
free indices, leaving the d intervening binders intact. -/
def substArgs (env : List ℕ) (d : ℕ) (is : List ℕ) :=
  is.map fun i => if i < d then Nat.pair 0 i else Nat.pair 1 ((env[i-d]?).getD 0)

def tagF (n r : ℕ) := Encodable.encode (n, r, ([] : List ℕ), false)

def label (env : List ℕ) (d : ℕ) : ScottFrm → ℕ
  | .lit r is b => Encodable.encode ((0 : ℕ), r, substArgs env d is, b)
  | .terms r ts b => Encodable.encode ((6 : ℕ), r, ts.map (termCode env d), b)
  | .ex _ => tagF 1 0
  | .all _ => tagF 2 0
  | .con s _ => tagF 3 (Encodable.encode s)
  | .dis s _ => tagF 4 (Encodable.encode s)
  | .imp _ _ => tagF 5 0

open Classical in
def nextF (z : ℕ × ScottFrm) (i : ℕ) : ℕ × ScottFrm :=
  match z.2 with
  | .lit .. | .terms .. => z
  | .ex p | .all p => (z.1+1, p)
  | .con s p | .dis s p => if inside s i then (z.1, p i) else z
  | .imp p q => (z.1, if i = 0 then p else q)

def oracleF (p : ScottFrm) (env : List ℕ) (x : ℕ) : ℕ :=
  let path := (Encodable.decode (α := List ℕ) x).getD []
  let z := path.foldl nextF (0,p)
  label env z.1 z.2

def RealizesF {L : Lang} (B : Model L) : ScottFrm → List ℕ → ℕ → Prop
  | .lit r is b, env, _ => B.rel r (is.map fun i => (env[i]?).getD 0) = b
  | .terms r ts b, env, _ => B.rel r (ts.map (termValue B env)) = b
  | .ex p, env, e => RealizesF B p (e.unpair.2 :: env) e.unpair.1
  | .all p, env, e => ∀ x, ∃ c ∈ Code.eval (ofNat Code e) x, RealizesF B p (x :: env) c
  | .dis s p, env, e => inside s e.unpair.2 ∧ RealizesF B (p e.unpair.2) env e.unpair.1
  | .con s p, env, e => ∀ i, inside s i →
      ∃ c ∈ runO e (oracleF (.con s p) env) i, RealizesF B (p i) env c
  | .imp p q, env, e => ∀ c, RealizesF B p env c →
      ∃ a ∈ runO e (oracleF (.imp p q) env) c, RealizesF B q env a

theorem main : ∀ (L : Lang) (A : Model L), ∃ p : ScottFrm, Closed L 0 p ∧
    ∀ B : Model L, (∃ e, RealizesF B p [] e) ↔ Iso A B := by sorry

end OMA.S_mo_451783
