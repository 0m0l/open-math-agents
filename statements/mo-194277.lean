import Mathlib

/-!
# Computing maximal ideals of a finite-dimensional Lie algebra

Source: https://mathoverflow.net/questions/194277

The output is a finite presentation of the family by polynomial systems over
the input field. At each candidate column matrix, the first system has a
solution exactly when its span is a proper ideal containing the supplied
generators. The second system has a solution exactly when an extra vector
outside the candidate span generates a proper ideal together with the columns.
The witnesses for exclusion from a span are separating linear forms.

This representation yields a Boolean membership algorithm with a solver for
finite systems of polynomial equations over the input field. Over a finite
field the solver and the finite collection of candidate matrices are obtained by
finite enumeration. Over any algebraically closed field, a system has
a solution exactly when its equation differences generate a proper ideal
in the polynomial ring. Thus Buchberger's algorithm, using field
arithmetic and equality, gives a terminating membership test for the
output family over such infinite fields.

The two systems also give the family over a general field, with solutions
interpreted in that field. Extending the field before solving them may
change the answer. For instance, over characteristic zero, the Lie
algebra of trace-zero two-by-two matrices over the quadratic algebra
K[t]/(t^2-a), viewed over K, is simple for a nonsquare a and splits into
two simple summands for a nonzero square a. To see the ideal
correspondence, project a Lie ideal onto the three eigenspaces of the
adjoint action of diag(1,-1), with eigenvalues 0, 2, and -2. Bracketing
with the two elementary off-diagonal matrices identifies the three
coefficient subspaces. Bracketing with their t-multiples shows that the
common coefficient subspace is an ideal of K[t]/(t^2-a).

A uniform decision procedure using only field operations and equality
would distinguish a nonsquare from the same element viewed in a splitting
field, though every arithmetic step and equality on the input is
preserved by that embedding. For the containment question a
one-dimensional central summand gives a specified minimal ideal, with
the original Lie algebra as quotient.
-/

open scoped BigOperators

namespace OMA.S_mo_194277

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}

/-- Enlarge a column span by its adjoint images under the basis vectors. -/
def enlarge (b : Fin n → L) (W : Submodule K L) : Submodule K L :=
  W ⊔ ⨆ i, W.map (LieAlgebra.ad K L (b i))

/-- Iterate the adjoint enlargement, starting from the supplied column span. -/
def close (b : Fin n → L) (W : Submodule K L) : ℕ → Submodule K L
  | 0 => W
  | k + 1 => enlarge b (close b W k)

/-- Append the adjoint images of the supplied columns. -/
def enlargeColumns (b : Fin n → L) (cols : List L) : List L :=
  cols ++ (List.ofFn fun i => cols.map fun x => ⁅b i, x⁆).flatten

/-- Build the lists of columns for the rank tests. -/
def closeColumns (b : Fin n → L) (cols : List L) : ℕ → List L
  | 0 => cols
  | k + 1 => enlargeColumns b (closeColumns b cols k)

/-- The column span tested by Gaussian elimination. -/
def columnSpan (cols : List L) : Submodule K L :=
  Submodule.span K {x | x ∈ cols}

/-- Polynomial expressions in finitely many indexed witness variables. -/
inductive PolyExpr (K α : Type*) where
  | const (a : K)
  | var (i : α)
  | add (p q : PolyExpr K α)
  | mul (p q : PolyExpr K α)
  deriving Inhabited

/-- Evaluate an expression at an assignment of the witness variables. -/
def PolyExpr.eval {α : Type*} (v : α → K) : PolyExpr K α → K
  | .const a => a
  | .var i => v i
  | .add p q => p.eval v + q.eval v
  | .mul p q => p.eval v * q.eval v

/-- Build a finite sum using the polynomial syntax. -/
def PolyExpr.sum {α : Type*} (k : ℕ) (p : Fin k → PolyExpr K α) : PolyExpr K α :=
  (List.ofFn p).foldr PolyExpr.add (.const 0)

/-- A finite list of polynomial equations. -/
abbrev System (K α : Type*) := List (PolyExpr K α × PolyExpr K α)

/-- The system has a solution in the input field. -/
def Solvable {α : Type*} (S : System K α) : Prop :=
  ∃ v : α → K, ∀ e ∈ S, e.1.eval v = e.2.eval v

/-- A decision procedure for finite polynomial systems over the input field. -/
abbrev Solver (K : Type*) :=
  {α : Type} → [Fintype α] → [DecidableEq α] → System K α → Bool

/-- Correctness specification for an equation solver. -/
def SolverCorrect (solve : Solver K) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (S : System K α), solve S = true ↔ Solvable S

/-- Enumerate every field assignment when the field is finite. -/
def finiteSolver [Fintype K] [DecidableEq K] : Solver K :=
  fun {α} _ _ S => decide (0 < ((Finset.univ : Finset (α → K)).filter fun v =>
    (S.all fun e => decide (e.1.eval v = e.2.eval v)) = true).card)

/-- The structure constants, indexed by the two inputs and the output coordinate. -/
abbrev Constants (K : Type*) (n : ℕ) := Fin n → Fin n → Fin n → K

/-- Each candidate span is represented by an arbitrary square column matrix. -/
abbrev Columns (K : Type*) (n : ℕ) := Fin n → Fin n → K

/-- Coordinates for closure coefficients, containment coefficients and a separating form. -/
abbrev GoodVars (n m : ℕ) :=
  (Fin n × Fin n × Fin n) ⊕ (Fin m × Fin n) ⊕ Fin n ⊕ Fin n

/-- Coordinates for the added vector, two separating forms and a normalization vector. -/
abbrev BadVars (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n

/-- Apply the adjoint of a basis vector to an expression-valued column. -/
def adTerm {α : Type*} (a : Constants K n) (i : Fin n) (x : Fin n → PolyExpr K α)
    (k : Fin n) : PolyExpr K α :=
  PolyExpr.sum n fun j => .mul (.const (a i j k)) (x j)

/-- A linear form applied to an expression-valued vector. -/
def dotTerm {α : Type*} (f x : Fin n → PolyExpr K α) : PolyExpr K α :=
  PolyExpr.sum n fun i => .mul (f i) (x i)

/-- Build the polynomial columns for finitely many adjoint enlargement rounds. -/
def closeTerms {α : Type*} (a : Constants K n) (cs : List (Fin n → PolyExpr K α)) :
    ℕ → List (Fin n → PolyExpr K α)
  | 0 => cs
  | k + 1 =>
    let prev := closeTerms a cs k
    prev ++ (List.ofFn fun i => prev.map (adTerm a i)).flatten

/-- System witnessing a proper invariant span and containment of the given generators. -/
def goodSystem {m : ℕ} (a : Constants K n) (C : Columns K n) (v : Fin m → Fin n → K) :
    System K (GoodVars n m) :=
  let c := fun j i => PolyExpr.const (α := GoodVars n m) (C j i)
  let f := fun i => PolyExpr.var (K := K) (Sum.inr (Sum.inr (Sum.inl i)) : GoodVars n m)
  let y := fun i => PolyExpr.var (K := K) (Sum.inr (Sum.inr (Sum.inr i)) : GoodVars n m)
  (List.ofFn fun i => (List.ofFn fun j => List.ofFn fun k =>
    (adTerm a i (c j) k, PolyExpr.sum n fun r => .mul (.var (.inl (i, j, r))) (c r k))).flatten).flatten
  ++ (List.ofFn fun j => List.ofFn fun k =>
    (.const (v j k), PolyExpr.sum n fun r => .mul (.var (.inr (.inl (j, r)))) (c r k))).flatten
  ++ List.ofFn (fun j => (dotTerm f (c j), .const 0))
  ++ [(dotTerm f y, .const 1)]

/-- System witnessing an extra vector generating a proper ideal with the columns. -/
def badSystem (a : Constants K n) (C : Columns K n) : System K (BadVars n) :=
  let c := fun j i => PolyExpr.const (α := BadVars n) (C j i)
  let x := fun i => PolyExpr.var (K := K) (Sum.inl i : BadVars n)
  let f := fun i => PolyExpr.var (K := K) (Sum.inr (Sum.inl i) : BadVars n)
  let g := fun i => PolyExpr.var (K := K) (Sum.inr (Sum.inr (Sum.inl i)) : BadVars n)
  let y := fun i => PolyExpr.var (K := K) (Sum.inr (Sum.inr (Sum.inr i)) : BadVars n)
  List.ofFn (fun j => (dotTerm f (c j), .const 0))
  ++ (closeTerms a (x :: List.ofFn c) n).map (fun z => (dotTerm g z, .const 0))
  ++ [(dotTerm f x, .const 1), (dotTerm g y, .const 1)]

/-- The Boolean test for a candidate matrix with a specified generator constraint. -/
def keep {m : ℕ} (solve : Solver K) (a : Constants K n)
    (v : Fin m → Fin n → K) (C : Columns K n) : Bool :=
  solve (goodSystem a C v) && !(solve (badSystem a C))

/-- Matrices returned by exhaustive enumeration over a finite field. -/
def finiteOutput {m : ℕ} [Fintype K] [DecidableEq K]
    (a : Constants K n) (v : Fin m → Fin n → K) : Finset (Columns K n) :=
  (Finset.univ : Finset (Columns K n)).filter fun C => keep finiteSolver a v C = true

/-- Recover the actual submodule from a candidate matrix. -/
def decode (b : Module.Basis (Fin n) K L) (C : Columns K n) : Submodule K L :=
  Submodule.span K (Set.range fun j => b.equivFun.symm (C j))

/-- The polynomial presentation of the output family. -/
def family {m : ℕ} (b : Module.Basis (Fin n) K L) (a : Constants K n)
    (v : Fin m → Fin n → K) : Set (Submodule K L) :=
  {W | ∃ C, decode b C = W ∧ Solvable (goodSystem a C v) ∧ ¬Solvable (badSystem a C)}

/-- Interpret the syntax in the polynomial ring for ideal membership. -/
noncomputable def PolyExpr.polynomial {α : Type*} : PolyExpr K α → MvPolynomial α K
  | .const a => MvPolynomial.C a
  | .var i => MvPolynomial.X i
  | .add p q => p.polynomial + q.polynomial
  | .mul p q => p.polynomial * q.polynomial

/-- The finite generating list for the polynomial ideal of a system. -/
noncomputable def equationIdeal {α : Type*} (S : System K α) : Ideal (MvPolynomial α K) :=
  Ideal.span {p | p ∈ S.map fun e => e.1.polynomial - e.2.polynomial}

/-- The output solves both questions, and its Boolean and finite enumeration versions agree. -/
theorem main :
    ∀ {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {n : ℕ}
      (b : Module.Basis (Fin n) K L) (a : Constants K n),
      (∀ i j k, a i j k = b.repr ⁅b i, b j⁆ k) →
      (family b a (m := 0) Fin.elim0 = {W | ∃ J : LieIdeal K L, IsCoatom J ∧ J.toSubmodule = W}) ∧
      (∀ (I : LieIdeal K L) {m : ℕ} (v : Fin m → Fin n → K),
        Submodule.span K (Set.range fun j => b.equivFun.symm (v j)) = I.toSubmodule →
        family b a v = {W | ∃ J : LieIdeal K L, IsCoatom J ∧ I ≤ J ∧ J.toSubmodule = W}) ∧
      (∀ {m : ℕ} (v : Fin m → Fin n → K) (solve : Solver K), SolverCorrect solve →
        family b a v = {W | ∃ C, decode b C = W ∧ keep solve a v C = true}) ∧
      (∀ [Fintype K] [DecidableEq K] {m : ℕ} (v : Fin m → Fin n → K),
        family b a v = {W | ∃ C ∈ finiteOutput a v, decode b C = W}) ∧
      (∀ [IsAlgClosed K] {m : ℕ} (v : Fin m → Fin n → K),
        family b a v = {W | ∃ C, decode b C = W ∧
          equationIdeal (goodSystem a C v) ≠ ⊤ ∧ equationIdeal (badSystem a C) = ⊤}) := by
  sorry

end OMA.S_mo_194277
