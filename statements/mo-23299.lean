import Mathlib

/-!
# Bulk suppression and parity selection in high trace moments

MathOverflow 23299 asks about the edge argument in Sections 2.1.2 and
2.1.3 of Andrei Okounkov, Random Matrices and Random Permutations.
https://mathoverflow.net/questions/23299
https://arxiv.org/abs/math/9903176

For normalized eigenvalues, the contribution of the fixed bulk band to each
power sum is exponentially small in the exponent. For the surviving edge
moments, an equal-weight combination of the even-total parity patterns
recovers the upper-edge moment. The linear functional models expectation
and the symmetry exchanges the upper and lower edge magnitudes.
-/

namespace OMA.S_mo_23299

open scoped BigOperators

def edgeProduct {ι Ω : Type*} [Fintype ι]
    (A B : ι → Ω → ℝ) (p : ι → Fin 2) : Ω → ℝ :=
  fun x => ∏ i, (A i x + (-1 : ℝ) ^ (p i).val * B i x)

theorem main :
    (∀ (n k : ℕ) (u : Fin n → ℝ) (q : ℝ), 0 ≤ q → q < 1 →
      |∑ i ∈ Finset.univ.filter (fun i => |u i| ≤ q), u i ^ k| ≤ (n : ℝ) * q ^ k) ∧
    (∀ (ι Ω : Type*) [Fintype ι] [DecidableEq ι] (A B : ι → Ω → ℝ)
      (flip : Ω → Ω) (L : (Ω → ℝ) →ₗ[ℝ] ℝ),
      (∀ i x, A i (flip x) = B i x) → (∀ i x, B i (flip x) = A i x) →
      (∀ f : Ω → ℝ, L (fun x => f (flip x)) = L f) →
      (∑ p : ι → Fin 2, if Even (∑ i, (p i).val) then L (edgeProduct A B p) else 0) =
        2 ^ Fintype.card ι * L (fun x => ∏ i, A i x)) := by
  sorry

end OMA.S_mo_23299
