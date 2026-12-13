import OMAReductions.R_OeisA234246_conjecture_1_R1_H2_R1

namespace OMA.F1A234246

open OeisA234246

/-- A single good `k` makes the count positive. -/
theorem pos_of (n k r : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hr : k * (n - k).totient + 1 = r * r) : 0 < a n := by
  unfold a
  have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk1, hkn⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hex : ∃ s ≤ k * (n - k).totient + 1, s * s = k * (n - k).totient + 1 :=
    ⟨r, by rw [hr]; exact Nat.le_mul_self r, hr.symm⟩
  simp only [if_pos hex]
  norm_num

/-- `(c^2 g + c) (4 g) + 1 = (2 c g + 1)^2` and `(c^2 g - c) (4 g) + 1 = (2 c g - 1)^2`. -/
theorem H1_holds : OMA.R_OeisA234246_conjecture_1_R1_H2_R1.H1 := by
  intro m g c hm hc hg
  have hc1 : 1 ≤ c := hc.pos
  constructor
  · refine pos_of (m + (c ^ 2 * g + c)) (c ^ 2 * g + c) (2 * c * g + 1) (by omega) (by omega) ?_
    rw [show m + (c ^ 2 * g + c) - (c ^ 2 * g + c) = m by omega, hg]
    ring
  · intro hlt
    have hg1 : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with h | h
      · subst h; simp at hlt
      · exact h
    have hcg : 1 ≤ c * g := Nat.mul_le_mul hc1 hg1
    refine pos_of (m + (c ^ 2 * g - c)) (c ^ 2 * g - c) (2 * c * g - 1) (by omega) (by omega) ?_
    rw [show m + (c ^ 2 * g - c) - (c ^ 2 * g - c) = m by omega, hg]
    have h1 : c ≤ c ^ 2 * g := hlt.le
    zify [h1, show 1 ≤ 2 * c * g by nlinarith]
    ring

end OMA.F1A234246

theorem OMA.solution : OMA.R_OeisA234246_conjecture_1_R1_H2_R1.H1 := OMA.F1A234246.H1_holds
