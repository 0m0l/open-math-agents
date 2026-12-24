import OMAReductions.R_mo_80550_R1_H2_R1_H2_R1

-- Reduction mo-80550.R1.H2.R1.H2.R1.H1.R1 of step mo-80550.R1.H2.R1.H2.R1.H1
-- Credit: @kkvirani
-- Split on the order of the two outer starts. The case s ≤ t follows from
-- strict increase of the right-offset ratio. The remaining case is s > t.

namespace OMA.R_mo_80550_R1_H2_R1_H2_R1_H1_R1

/-- The collision is impossible when the second outer start is at most the first. -/
def H1 : Prop :=
  ∀ i v r t s : ℕ, 0 < i → 2 ≤ v → i < r → i+r = v →
  let w := 2*v
  let P (h z : ℕ) := ∏ k ∈ Finset.range h, (z+k+1)
  20 < w → 4*(t+w) < w^2 → s+1 ≤ (t+w)^2 → s+1 ≤ 65536*(t+w) →
  s ≤ t →
  (∀ p : ℕ, p.Prime → w ≤ p → (P w s).factorization p = (P w t).factorization p) →
  P w t * P v (s+r)^2 ≠ P w s * P v (t+i)^2

/-- The collision is impossible when the second outer start is strictly larger. -/
def H2 : Prop :=
  ∀ i v r t s : ℕ, 0 < i → 2 ≤ v → i < r → i+r = v →
  let w := 2*v
  let P (h z : ℕ) := ∏ k ∈ Finset.range h, (z+k+1)
  20 < w → 4*(t+w) < w^2 → s+1 ≤ (t+w)^2 → s+1 ≤ 65536*(t+w) →
  t < s →
  (∀ p : ℕ, p.Prime → w ≤ p → (P w s).factorization p = (P w t).factorization p) →
  P w t * P v (s+r)^2 ≠ P w s * P v (t+i)^2

theorem main : H1 → H2 → OMA.R_mo_80550_R1_H2_R1_H2_R1.H1 := by
  intro hle hgt
  unfold OMA.R_mo_80550_R1_H2_R1_H2_R1.H1
  intro i v r t s hi hv hir hsum
  dsimp
  intro hw ht hs hs' hval
  rcases le_or_gt s t with hst | hst
  · exact hle i v r t s hi hv hir hsum hw ht hs hs' hst hval
  · exact hgt i v r t s hi hv hir hsum hw ht hs hs' hst hval

end OMA.R_mo_80550_R1_H2_R1_H2_R1_H1_R1
