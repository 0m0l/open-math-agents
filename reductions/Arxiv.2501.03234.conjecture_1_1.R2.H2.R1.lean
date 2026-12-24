import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2

/-!
# Split the second residual at initial Euclidean quotient two

For the terms with quotient two, the remainder is odd and the reduced
denominators of its fractions are all odd. Decomposing by the first signed
offset leads to the two divisor windows (p/(m+2)) and (p/(m-2)).
For quotients at least three, odd-quotient blocks also admit even reduced
denominators. The repeated terms with a fixed such denominator cancel in
pairs. The two ranges therefore invite different estimates.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1

open Finset

/-- The initial quotient-two contribution is at least (-M(p)/5). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p →
    0 ≤ 5 * (∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)).filter
          (fun a => p/a = 2),
          ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))) +
      ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)

/-- The remaining initial quotients contribute at least (-M(p)/5). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p →
    0 ≤ 5 * (∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)).filter
          (fun a => 3 ≤ p/a),
          ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))) +
      ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2.H2 := by
  intro hTwo hTail p hp hp2
  let S := (Ico 3 p).filter (fun a => Odd a ∧ 2*a < p)
  let g : ℕ → ℤ := fun a => ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a*j/(p % a))
  let M : ℤ := ∑ a ∈ (Ico 1 p).filter Odd, ((p/a : ℕ) : ℤ)
  have h₁ := hTwo p hp hp2
  have h₂ := hTail p hp hp2
  change 0 ≤ 5*(∑ a ∈ S.filter (fun a => p/a = 2), g a)+M at h₁
  change 0 ≤ 5*(∑ a ∈ S.filter (fun a => 3 ≤ p/a), g a)+M at h₂
  change 0 ≤ 5*(∑ a ∈ S, g a)+2*M
  have heq : S.filter (fun a => ¬ p/a = 2) = S.filter (fun a => 3 ≤ p/a) := by
    ext a
    simp only [mem_filter]
    refine and_congr_right ?_
    intro ha
    have ⟨hr, _, hl⟩ := mem_filter.mp ha
    have ha0 : 0 < a := by have := (mem_Ico.mp hr).1; omega
    have hq : 2 ≤ p/a := (Nat.le_div_iff_mul_le ha0).2 hl.le
    omega
  have hsplit := sum_filter_add_sum_filter_not S (fun a => p/a = 2) g
  rw [heq] at hsplit
  linarith only [h₁,h₂,hsplit]


end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1
