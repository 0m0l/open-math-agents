import Mathlib

/-!
# PA degrees and effective ZFC witnesses

Source: https://mathoverflow.net/questions/275576 (answer 280502)

Assume ZFC has a countable model. Every PA degree computes a presentation of a countable
model of ZFC on a computable domain, with equality and membership decidable in the oracle
and with computable witnesses for regularity on nonempty inputs, separation uniformly in
the formula and its parameters, pairing, union, powerset, and well-ordering. The well-order
and its subsets are interpreted inside the model. Infinity and replacement hold in the
model. The proof uses the uniform witness construction from the answer.

We use the characterization of PA degrees by the ability to compute models of
computably axiomatized theories. The fixed effective language below has membership
and a uniformly numbered family of function symbols at each finite arity. We use
this characterization on theories with an infinite model on ℕ. The atomic presentation
gives membership and the values of the function symbols uniformly. Equality is equality
of natural numbers. A countable model of ZFC has infinitely many elements, so the
consistency assumption can be expressed as the existence of a model on ℕ.

Formulas use natural-numbered variables. In the witness property the output variable
is 0 and the parameters occupy positions 1 through the length of the parameter list.
The convention that unused positions have value 0 amounts to naming one element of
the model. Parameters allow any choice of this element in separation and replacement.
-/

namespace OMA.S_mo_275576

open Encodable Denumerable

/-- Reuse the primitive recursive coding of finite trees in Mathlib. -/
abbrev Fml := Nat.Partrec.Code

abbrev Member := ℕ → ℕ → Prop
abbrev Functions := (ℕ × List ℕ) → ℕ

def bot : Fml := .zero
def impl (p q : Fml) : Fml := .pair p q
def atom (s : ℕ) (xs : List ℕ) : Fml := .comp (ofNat Fml s) (ofNat Fml (encode xs))
def all (i : ℕ) (p : Fml) : Fml := .prec (ofNat Fml i) p

/-- Use only the set language, with free variables outside the given context fixed at 0.
This is a first-order abbreviation for substitution of the named element for those variables.
Function applications in this abbreviation are interpreted as having constant value 0. -/
def base (n : ℕ) (p : Fml) : Fml := .rfind' (.pair (ofNat Fml n) p)

def reduct (p : Fml) : Fml := .rfind' (.comp .zero p)

/-- Read the witness from position 0 and the ordinary assignment from subsequent positions. -/
def selectAt (i : ℕ) (p : Fml) : Fml := .rfind' (.prec (ofNat Fml i) p)

def neg (p : Fml) : Fml := impl p bot
def conj (p q : Fml) : Fml := neg (impl p (neg q))
def disj (p q : Fml) : Fml := impl (neg p) q
def iffF (p q : Fml) : Fml := conj (impl p q) (impl q p)
def ex (i : ℕ) (p : Fml) : Fml := neg (all i (neg p))
def equals (i j : ℕ) : Fml := atom 0 [i, j]
def mem (i j : ℕ) : Fml := atom 1 [i, j]
def graph (s out : ℕ) (args : List ℕ) : Fml := atom (s + 2) (out :: args)

def evalAtom (E : Member) (f : Functions) (ρ : ℕ → ℕ) (s : ℕ) (args : List ℕ) : Prop :=
  match s, args with
  | 0, [i, j] => ρ i = ρ j
  | 1, [i, j] => E (ρ i) (ρ j)
  | s + 2, out :: xs => f (s, xs.map ρ) = ρ out
  | _, _ => False

def sat (E : Member) : Fml → Functions → (ℕ → ℕ) → Prop
  | .pair p q, f, ρ => sat E p f ρ → sat E q f ρ
  | .comp s xs, f, ρ =>
      evalAtom E f ρ (encode s) ((decode (α := List ℕ) (encode xs)).getD [])
  | .prec i p, f, ρ => ∀ x, sat E p f (Function.update ρ (encode i) x)
  | .rfind' (.comp _ p), _, ρ => sat E p (fun _ => 0) ρ
  | .rfind' (.prec i p), f, ρ =>
      sat E p f (Function.update (fun j => ρ (j + 1)) (encode i) (ρ 0))
  | .rfind' (.pair n p), _, ρ => sat E p (fun _ => 0) (fun i => if i < encode n then ρ i else 0)
  | _, _, _ => False
termination_by structural p => p

def setSat (E : Member) (p : Fml) (xs : List ℕ) : Prop :=
  sat E p (fun _ => 0) (fun i => xs.getD i 0)

def subsetAt (a b i : ℕ) : Fml := all i (impl (mem i a) (mem i b))
def emptyAt (a i : ℕ) : Fml := all i (neg (mem i a))

def pairAt (p a b i : ℕ) : Fml :=
  all i (iffF (mem i p) (disj (equals i a) (equals i b)))

def unionAt (u a i j : ℕ) : Fml :=
  all i (iffF (mem i u) (ex j (conj (mem j a) (mem i j))))

def powerAt (p a i j : ℕ) : Fml :=
  all i (iffF (mem i p) (subsetAt i a j))

def successorAt (s a i : ℕ) : Fml :=
  all i (iffF (mem i s) (disj (mem i a) (equals i a)))

def regularAt (a b i : ℕ) : Fml :=
  conj (mem b a) (all i (neg (conj (mem i a) (mem i b))))

/-- Kuratowski ordered pair. The input variable indices are less than 10. -/
def orderedPairAt (p a b : ℕ) : Fml :=
  ex 10 (ex 11 (conj (pairAt 10 a a 12)
    (conj (pairAt 11 a b 12) (pairAt p 10 11 12))))

def edgeAt (r a b : ℕ) : Fml :=
  ex 9 (conj (mem 9 r) (orderedPairAt 9 a b))

/-- Here a and r are variable indices 0 and 1, respectively. -/
def wellOrderAt : Fml :=
  let edges := all 2 (impl (mem 2 1) (ex 3 (ex 4
    (conj (mem 3 0) (conj (mem 4 0) (orderedPairAt 2 3 4))))))
  let irrefl := all 2 (impl (mem 2 0) (neg (edgeAt 1 2 2)))
  let total := all 2 (all 3 (impl (conj (mem 2 0) (conj (mem 3 0) (neg (equals 2 3))))
    (disj (edgeAt 1 2 3) (edgeAt 1 3 2))))
  let trans := all 2 (all 3 (all 4 (impl (conj (edgeAt 1 2 3) (edgeAt 1 3 4))
    (edgeAt 1 2 4))))
  let least := all 2 (impl (conj (subsetAt 2 0 3) (ex 3 (mem 3 2)))
    (ex 3 (conj (mem 3 2) (all 4 (impl (mem 4 2) (neg (edgeAt 1 4 3)))))))
  conj edges (conj irrefl (conj total (conj trans least)))

/-- The finite axioms. Open formulas are universally closed by the model predicate. -/
def finiteZFC : List Fml :=
  [impl (all 2 (iffF (mem 2 0) (mem 2 1))) (equals 0 1),
   ex 0 (emptyAt 0 1),
   ex 2 (pairAt 2 0 1 3),
   ex 1 (unionAt 1 0 2 3),
   ex 1 (powerAt 1 0 2 3),
   ex 0 (conj (ex 1 (conj (emptyAt 1 2) (mem 1 0)))
     (all 1 (impl (mem 1 0) (ex 2 (conj (successorAt 2 1 3) (mem 2 0)))))),
   impl (ex 1 (mem 1 0)) (ex 1 (regularAt 0 1 2)),
   ex 1 wellOrderAt]

/-- Variable 0 is the element. Variables from 1 to n-1 are parameters. -/
def separationBody (n : ℕ) (p : Fml) : Fml :=
  all 0 (iffF (mem 0 (n + 1)) (conj (mem 0 n) (base n p)))

def separation (n : ℕ) (p : Fml) : Fml := ex (n + 1) (separationBody n p)

/-- Variables 0 and 1 are the argument and value. The other variables below n are parameters. -/
def replacement (n : ℕ) (p : Fml) : Fml :=
  let b := base n p
  let unique := all (n + 2) (impl (equals (n + 2) 1)
    (all 1 (impl b (equals 1 (n + 2)))))
  impl (all 0 (impl (mem 0 n) (ex 1 (conj b unique))))
    (ex (n + 1) (all 1 (iffF (mem 1 (n + 1)) (ex 0 (conj (mem 0 n) b)))))

abbrev Index := Bool × (ℕ × (ℕ × Fml))

def zfc (q : ℕ × (ℕ × Fml)) : Fml :=
  cond (q.1 == 0) (finiteZFC.getD q.2.1 (impl bot bot))
    (cond (q.1 == 1) (separation (q.2.1 + 2) q.2.2) (replacement (q.2.1 + 2) q.2.2))

def IsZFC (E : Member) : Prop := ∀ q ρ, sat E (zfc q) (fun _ => 0) ρ

/-- The symbol indexed by p at arity n selects a witness from the given parameter tuple. -/
def skolem (n : ℕ) (p : Fml) : Fml :=
  let b := base (n + 1) p
  impl (ex 0 b) (all 0 (impl (graph (encode p) 0 ((List.range n).map Nat.succ)) b))

def extended (q : Index) : Fml :=
  cond q.1 (skolem q.2.2.1 q.2.2.2) (reduct (zfc q.2))

def SatTheory (T : Index → Fml) (E : Member) (f : Functions) : Prop :=
  ∀ q ρ, sat E (T q) f ρ

def bitOracle (A : ℕ → Bool) : ℕ →. ℕ :=
  fun n => Part.some (if A n then 1 else 0)

def ComputesMembership (A : ℕ → Bool) (E : Member) : Prop :=
  ∃ b : ℕ × ℕ → Bool, ComputableIn {bitOracle A} b ∧ ∀ x y, b (x, y) = true ↔ E x y

/-- The effective-model characterization of a PA degree, in the fixed language above. -/
def IsPADegree (A : ℕ → Bool) : Prop :=
  ∀ T : Index → Fml, Computable T →
    (∃ E f, SatTheory T E f) →
    ∃ E f, SatTheory T E f ∧ ComputesMembership A E ∧ ComputableIn {bitOracle A} f

/-- A witness computed from an output-variable index, a formula, and its input assignment. -/
def witnessAt (E : Member) (f : Functions) (i : ℕ) (p : Fml) (xs : List ℕ) : Prop :=
  sat E p (fun _ => 0)
    (Function.update (fun j => xs.getD j 0) i (f (encode (selectAt i p), xs)))

/-- The six witness operations in the question. For separation, variable 0 ranges over
the elements, the given parameters follow it, the extra parameter is fixed at 0,
and the input set is at position `xs.length + 2`. -/
def ComputesWitnesses (E : Member) (f : Functions) : Prop :=
  (∀ a, (∃ b, E b a) → witnessAt E f 1 (regularAt 0 1 2) [a]) ∧
  (∀ a (p : Fml) (xs : List ℕ),
    witnessAt E f (xs.length + 3) (separationBody (xs.length + 2) p) (0 :: xs ++ [0, a])) ∧
  (∀ a b, witnessAt E f 2 (pairAt 2 0 1 3) [a, b]) ∧
  (∀ a, witnessAt E f 1 (unionAt 1 0 2 3) [a]) ∧
  (∀ a, witnessAt E f 1 (powerAt 1 0 2 3) [a]) ∧
  (∀ a, witnessAt E f 1 wellOrderAt [a])

theorem main : (∃ E, IsZFC E) → ∀ A : ℕ → Bool, IsPADegree A →
    ∃ E f, IsZFC E ∧ ComputesMembership A E ∧
      Computable (fun p : ℕ × ℕ => p.1 == p.2) ∧
      ComputableIn {bitOracle A} f ∧ ComputesWitnesses E f := by
  sorry

end OMA.S_mo_275576
