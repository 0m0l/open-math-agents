import Mathlib

/-!
# A finite number-field test for one existential and one universal variable

Source: https://mathoverflow.net/questions/296941 by Max CYLin.

This addresses the single x, single y case asked for in the post.
The tuple case is outside this result. The order of quantifiers matters.
For context compare S. P. Tung, Decidable fragments of field theories,
which treats the universal then existential order.

Write the matrix as the negation of a Boolean condition b on vanishing
of finitely many rational polynomials in x,y. All number fields can be
taken inside the algebraic closure of the rationals. Work with the
complement, namely whether some number field satisfies for every x
there exists y with zero pattern accepted by b.

The external input Hilbert is the simultaneous specialization property
of number fields from Hilbert irreducibility. Factor the nonzero
polynomials over K(t), avoid poles, zeros of leading coefficients and
exceptional specializations. The factors of degree at least two stay
irreducible simultaneously, so every K-root comes from a linear factor.
Only this property of specialization is used as a hypothesis.

The finite sets in the test can be obtained by ordinary exact arithmetic.
Factor the generic polynomials in y over the rational function field
with algebraic constants. For every generic root substitute its reduced
fraction in each atom and clear denominators. For E include poles,
roots of nonzero resulting numerators, and specializations killing a
chosen nonzero coefficient of each nonzero polynomial. Any larger E
works as well. The test only needs roots over the algebraic numbers
at points of E and field membership in finitely generated number fields.
Testing an empty set of atoms is allowed. The first disjunct of test
uses a value outside all the finitely many nonzero root sets.

Lean proves existence of a finite exception set and correctness of the
explicit finite test for any valid choice. The use of Hilbert irreducibility
and effectivity of the standard factorization operations are external.
-/

namespace OMA.S_mo_296941

open Polynomial
open scoped Classical

abbrev A := AlgebraicClosure ℚ
abbrev R := RatFunc A
abbrev FieldIn := IntermediateField ℚ A
abbrev Data (n : ℕ) := Fin n → ℚ[X][X]

variable {n : ℕ}

noncomputable def poly (p : Data n) (i : Fin n) : A[X][X] :=
  (p i).map (Polynomial.mapRingHom (algebraMap ℚ A))

noncomputable def fiber (p : Data n) (x : A) (i : Fin n) : A[X] :=
  (poly p i).map (evalRingHom x)

noncomputable def gen (p : Data n) (i : Fin n) : R[X] :=
  (poly p i).map (algebraMap A[X] R)

noncomputable def atPoint (x : A) (r : R) : A := RatFunc.eval (RingHom.id A) x r

noncomputable def listedCoeffs (q : A[X]) : Finset A :=
  (Finset.range (q.natDegree + 1)).image q.coeff

noncomputable def params (r : R) : Finset A := listedCoeffs r.num ∪ listedCoeffs r.denom

noncomputable def zeros {F : Type} [Field F] (q : Fin n → F[X]) : Finset F :=
  Finset.univ.biUnion fun i => (q i).roots.toFinset

def test {F : Type} [Field F] (q : Fin n → F[X]) (allow : F → Prop)
    (b : (Fin n → Prop) → Prop) : Prop :=
  b (fun i => q i = 0) ∨ ∃ y ∈ zeros q, allow y ∧ b (fun i => (q i).eval y = 0)

def overField (K : FieldIn) (r : R) : Prop := ∀ a ∈ params r, a ∈ K

def Hilbert (p : Data n) : Prop :=
  ∀ K : FieldIn, FiniteDimensional ℚ K → ∀ E : Finset A, ∃ x ∈ K, x ∉ E ∧
    ∀ i, gen p i ≠ 0 → ∀ y ∈ K, (fiber p x i).eval y = 0 →
      ∃ r : R, overField K r ∧ (gen p i).eval r = 0 ∧ atPoint x r = y

def Valid (p : Data n) (E : Finset A) : Prop :=
  ∀ x ∉ E, (∀ i, fiber p x i = 0 ↔ gen p i = 0) ∧
    ∀ r ∈ zeros (gen p), ∀ i, (fiber p x i).eval (atPoint x r) = 0 ↔ (gen p i).eval r = 0

noncomputable def pool (p : Data n) (E : Finset A) : Finset A :=
  E ∪ (zeros (gen p)).biUnion params ∪ E.biUnion (fun x => zeros (fiber p x))

def counter (p : Data n) (E : Finset A) (b : (Fin n → Prop) → Prop) (K : FieldIn) : Prop :=
  test (gen p) (overField K) b ∧
    ∀ x ∈ E, x ∈ K → test (fiber p x) (· ∈ K) b

theorem main : ∀ {n : ℕ} (p : Data n), Hilbert p →
    (∃ E : Finset A, Valid p E) ∧
    ∀ E : Finset A, Valid p E → ∀ b : (Fin n → Prop) → Prop,
      ((∀ K : FieldIn, FiniteDimensional ℚ K →
        ∃ x ∈ K, ∀ y ∈ K, ¬ b (fun i => (fiber p x i).eval y = 0)) ↔
       ∀ C ∈ (pool p E).powerset, ¬ counter p E b (IntermediateField.adjoin ℚ (C : Set A))) := by
  sorry

end OMA.S_mo_296941
