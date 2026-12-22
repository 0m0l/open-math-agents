import Mathlib

/-!
# Orthogonality of Pfaffian polynomials in $SO(2m)$

Source: https://mathoverflow.net/questions/87817
Credit: @bufoproover

Let m be a natural number. For each sign vector v in {-1, 1}^m, let S(v)
be the real block diagonal matrix with j-th block
`[[0, v_j], [-v_j, 0]]`. Let S be the set of all these matrices. In Lean a
sign vector is a function from `Fin m` to `Bool`, with true representing 1.
The row and column index `(a, j)` denotes position `2*j + a` in zero-based
block order, with `a` in `Fin 2` and `j` in `Fin m`.

Fix any I in S and any function g from the real skew-symmetric matrices to
the nonnegative reals, interpreting the source's ℝ₊ as including zero.
Determine a real-valued function ω on the skew-symmetric matrices such that,
for every R in SO(2m),

`g(R I Rᵀ) = ∫ (∑_{S₀ ∈ S} ω(Qᵀ S₀ Q) Pf(Qᵀ S₀ Q + Rᵀ I R)) dμ(Q)`.

Here μ is Haar probability measure on the Borel sets of the real special
orthogonal group, and for each S₀ in S the function `Q ↦ ω(Qᵀ S₀ Q)` must
be integrable. The equation is pointwise in R, and the sum over S is not
normalized. The Pfaffian uses the stated block order and has value a on
`[[0, a], [-a, 0]]`. Empty products, including the Pfaffian at m = 0, are 1.

The inversion is stated as an exact solvability criterion with a
reconstruction. In the permutation formula for `Pf(A + B)`, index terms by
a permutation and a subset of the m pairs. Write each term as `a_i(A) b_i(B)`,
using the subset for the factors from A and the complementary subset for
the factors from B, with the normalized permutation sign in `b_i`.
Let `Gᵢⱼ` be the sum over S₀ of the Haar integrals of `a_i a_j` evaluated
at `Qᵀ S₀ Q`. An integrable weight exists exactly when some real coefficient
vector c gives `g(R I Rᵀ) = ∑ᵢ (Gc)ᵢ b_i(Rᵀ I R)` for every R.
Every such c gives the solution `ω(A) = ∑ᵢ cᵢ a_i(A)`.
-/

namespace OMA.S_mo_87817

open MeasureTheory
open scoped BigOperators Matrix NNReal

abbrev Index (m : ℕ) := Fin 2 × Fin m

abbrev Mat (m : ℕ) := Matrix (Index m) (Index m) ℝ

abbrev Skew (m : ℕ) := ↥(skewAdjoint (Mat m))

abbrev SO (m : ℕ) := ↥(Matrix.specialOrthogonalGroup (Index m) ℝ)

noncomputable def signBlocks {m : ℕ} (v : Fin m → Bool) : Skew m :=
  let U : Mat m := Matrix.blockDiagonal fun j : Fin m =>
    !![(0 : ℝ), (if v j then 1 else -1); 0, 0]
  ⟨U - star U, by
    change star (U - star U) = -(U - star U)
    rw [star_sub, star_star, neg_sub]⟩

noncomputable def conjugate {m : ℕ} (Q : Mat m) (A : Skew m) : Skew m :=
  ⟨Q * A.val * star Q, by
    have h : star A.val = -A.val := A.property
    change star (Q * A.val * star Q) = -(Q * A.val * star Q)
    simp [star_mul, star_star, h, neg_mul, mul_neg, mul_assoc]⟩

noncomputable def orbit {m : ℕ} (v : Fin m → Bool) (Q : SO m) : Skew m :=
  conjugate (star (Q : Mat m)) (signBlocks v)

abbrev Term (m : ℕ) := Equiv.Perm (Index m) × Finset (Fin m)

noncomputable def partialProduct {m : ℕ} (p : Equiv.Perm (Index m))
    (t : Finset (Fin m)) (A : Mat m) : ℝ :=
  ∏ j ∈ t, A (p (0, j)) (p (1, j))

noncomputable def permCoeff {m : ℕ} (p : Equiv.Perm (Index m)) : ℝ :=
  ((Equiv.Perm.sign p : ℤ) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))

noncomputable def pfaffian {m : ℕ} (A : Mat m) : ℝ :=
  ∑ p : Equiv.Perm (Index m), permCoeff p * partialProduct p Finset.univ A

noncomputable def gram {m : ℕ} [MeasurableSpace (SO m)] (μ : Measure (SO m)) :
    Matrix (Term m) (Term m) ℝ :=
  Matrix.of fun i j =>
    ∑ v : Fin m → Bool,
      (∫ Q : SO m, partialProduct i.1 i.2 (orbit v Q).val *
        partialProduct j.1 j.2 (orbit v Q).val ∂μ)

def Solves {m : ℕ} [MeasurableSpace (SO m)] (μ : Measure (SO m))
    (I : Skew m) (g : Skew m → ℝ≥0) (ω : Skew m → ℝ) : Prop :=
  (∀ v : Fin m → Bool, Integrable (fun Q : SO m => ω (orbit v Q)) μ) ∧
    ∀ R : SO m, (g (conjugate (R : Mat m) I) : ℝ) =
      ∫ Q : SO m,
        (∑ v : Fin m → Bool, ω (orbit v Q) *
          pfaffian ((orbit v Q).val + (conjugate (star (R : Mat m)) I).val)) ∂μ

def Fits {m : ℕ} [MeasurableSpace (SO m)] (μ : Measure (SO m))
    (I : Skew m) (g : Skew m → ℝ≥0) (c : Term m → ℝ) : Prop :=
  ∀ R : SO m, (g (conjugate (R : Mat m) I) : ℝ) =
    ∑ i : Term m, Matrix.mulVec (gram μ) c i *
      (permCoeff i.1 *
        partialProduct i.1 (Finset.univ \ i.2) (conjugate (star (R : Mat m)) I).val)

theorem main :
    ∀ m : ℕ,
      letI : MeasurableSpace (SO m) := borel (SO m)
      ∀ (μ : Measure (SO m)), μ.IsHaarMeasure → IsProbabilityMeasure μ →
      ∀ (I : Skew m), I ∈ Set.range (signBlocks (m := m)) →
      ∀ (g : Skew m → ℝ≥0),
        ((∃ ω : Skew m → ℝ, Solves μ I g ω) ↔
          ∃ c : Term m → ℝ, Fits μ I g c) ∧
        (∀ c : Term m → ℝ, Fits μ I g c →
          Solves μ I g (fun A => ∑ i : Term m, c i * partialProduct i.1 i.2 A.val)) := by
  sorry

end OMA.S_mo_87817
