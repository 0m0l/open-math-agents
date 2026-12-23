import Mathlib

/-!
Source: https://mathoverflow.net/questions/484097

For each number field K and integers n ≥ 2 and d ≥ n + 1, do there exist positive integers
M and N such that every projective K-variety X of dimension n and degree d has its K-rational
points in the union of at most M proper subvarieties of X, each of degree at most N?

We use homogeneous coordinates for an arbitrary projective embedding. Closed sets are given
by positive-degree homogeneous equations over K. Their geometric cones are taken over an
algebraic closure. A projective variety has a nonzero geometric point and an irreducible
geometric cone. Dimension and degree are the degree and the factorial-scaled leading
coefficient of the Hilbert polynomial of the reduced homogeneous coordinate ring.
The bounds are chosen before the projective embedding and the equations for X.
-/

namespace OMA.S_mo_484097

open MvPolynomial

/-- Homogeneous equations of positive degree over the field of definition. -/
abbrev Equations (K ι : Type) [Field K] :=
  Set (Σ j : ℕ, homogeneousSubmodule ι K (j + 1))

def cone {K ι L : Type} [Field K] [Field L] [Algebra K L]
    (E : Equations K ι) : Set (ι → L) :=
  {x | ∀ f ∈ E, aeval x (f.2 : MvPolynomial ι K) = 0}

abbrev geometricCone {K ι : Type} [Field K] (E : Equations K ι) :=
  cone (L := AlgebraicClosure K) E

def IsVariety {K ι : Type} [Field K] (E : Equations K ι) : Prop :=
  (∃ x ∈ geometricCone E, x ≠ 0) ∧
    ∀ (a b : ℕ)
      (p : homogeneousSubmodule ι (AlgebraicClosure K) a)
      (q : homogeneousSubmodule ι (AlgebraicClosure K) b),
      (∀ x ∈ geometricCone E, eval x (p.1 * q.1) = 0) →
      (∀ x ∈ geometricCone E, eval x p.1 = 0) ∨
      (∀ x ∈ geometricCone E, eval x q.1 = 0)

noncomputable def restriction {F ι : Type} [Field F] (V : Set (ι → F)) :
    MvPolynomial ι F →ₗ[F] (V → F) where
  toFun p x := eval x.1 p
  map_add' p q := by ext x; exact map_add (eval x.1) p q
  map_smul' c p := by
    ext x
    change eval x.1 (c • p) = c * eval x.1 p
    simp [Algebra.smul_def]

noncomputable def hilbert {K ι : Type} [Field K] (E : Equations K ι) (j : ℕ) : ℕ :=
  Module.finrank (AlgebraicClosure K)
    ((homogeneousSubmodule ι (AlgebraicClosure K) j).map
      (restriction (geometricCone E)))

def HasDimDegree {K ι : Type} [Field K] (E : Equations K ι) (n d : ℕ) : Prop :=
  ∃ P : Polynomial ℚ, P.natDegree = n ∧
    P.leadingCoeff = (d : ℚ) / n.factorial ∧
    ∃ t : ℕ, ∀ j ≥ t, (hilbert E j : ℚ) = P.eval (j : ℚ)

theorem main : ∀ (K : Type) [Field K] [NumberField K] (n d : ℕ),
    2 ≤ n → n + 1 ≤ d →
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
      ∀ (ι : Type) [Finite ι] (E : Equations K ι),
        IsVariety E → HasDimDegree E n d →
        ∃ (l : ℕ) (Y : Fin l → Equations K ι), l ≤ M ∧
          (∀ i, IsVariety (Y i) ∧ geometricCone (Y i) ⊂ geometricCone E ∧
            ∃ a b : ℕ, 0 < b ∧ b ≤ N ∧ HasDimDegree (Y i) a b) ∧
          ∀ x ∈ cone (L := K) E, x ≠ 0 → ∃ i, x ∈ cone (L := K) (Y i) := by
  sorry

end OMA.S_mo_484097
