import Mathlib

/-!
Source: https://arxiv.org/html/2408.04513v1

Theorem 5.1, the global L¹ extension assertion for convex domains as stated.
For every positive dimension and every nonempty bounded open convex domain Ω in ℝⁿ,
there is a bounded linear operator from L¹(Ω; ℝⁿ) to L¹(ℝⁿ; ℝⁿ). Its output agrees
almost everywhere on Ω with its input. If the input has zero distributional divergence
on Ω, the output has zero distributional divergence on ℝⁿ.

We use the coordinate model of ℝⁿ with its product Lebesgue measure. The choice of
equivalent finite-dimensional norm does not affect the assertion. We use the
distributional definition that the integral of the field paired with the gradient
of every smooth test function compactly supported in the domain is zero.
-/

namespace OMA.S_arxiv_2408_04513

open MeasureTheory Set
open scoped ENNReal ContDiff

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable abbrev Fields {n : ℕ} (s : Set (Space n)) :=
  Lp (Space n) 1 (volume.restrict s)

noncomputable def pairing {n : ℕ} (φ : Space n → ℝ) (x v : Space n) : ℝ :=
  ∑ i : Fin n, v i * fderiv ℝ φ x (Pi.single i 1)

def Solenoidal {n : ℕ} {s : Set (Space n)} (u : Fields s) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ x, pairing φ x (u x) ∂(volume.restrict s)) = 0

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ s : Set (Space n),
      s.Nonempty → IsOpen s → Bornology.IsBounded s → Convex ℝ s →
      ∃ E : Fields s →L[ℝ] Fields (Set.univ : Set (Space n)),
        (∀ u : Fields s, (fun x => E u x) =ᵐ[volume.restrict s] (fun x => u x)) ∧
        (∀ u : Fields s, Solenoidal u → Solenoidal (E u)) := by
  sorry

end OMA.S_arxiv_2408_04513
