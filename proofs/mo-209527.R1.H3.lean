import OMAReductions.R_mo_209527_R1

-- Adapted from the proof of MO 209527 in #276767.
open OMA.S_mo_209527

namespace WeightTableBound
noncomputable section
variable {r : ℕ}
def cap (r : ℕ) : ℝ := if r = 1 then 1/2 else 8 * (r : ℝ)

lemma table_bound {d : ℝ} (ht : weightTable r d) : d ≤ cap r := by
  unfold cap
  rcases ht with ⟨n,k,hk,hkn,hn,h⟩ | h | h | h | h | h
  · have h1 : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h2 : (n : ℝ) ≤ r := by exact_mod_cast hn
    rcases h with h | ⟨hn',h|h|h⟩ | ⟨hn',h⟩
    · rw [h,div_le_iff₀ (by positivity)]
      split
      · have : k = 1 := by omega
        have : n = 1 := by omega
        norm_num [show k = 1 by omega, this]
      · nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2)
          (show (0 : ℝ) ≤ n + 1 by positivity)]
    all_goals rw [if_neg (by omega)]; linarith
  all_goals
    obtain ⟨hr,hd⟩ := h
    rw [if_neg (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have hh : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
    push_cast at hr'
    grind

end
end WeightTableBound

open WeightTableBound

theorem OMA.solution : OMA.R_mo_209527_R1.H3 := by
  intro r s data
  have hcap : (∑ i, s i) ≤ 2 * bound r ^ 2 := by
    refine le_trans (Finset.sum_le_sum (fun i _ => table_bound (data i))) ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold cap bound
    split
    · subst r; norm_num
    · exact le_of_eq (by ring)
  have hb : 0 ≤ bound r := by unfold bound; split <;> positivity
  exact (Real.sqrt_le_iff.mpr ⟨hb,by linarith⟩)
