import OMAReductions.R_oeis_a255160_R1_H2_R1

-- Credit: @vavo

-- Counting lemmas adapted from proofs/oeis-a255160.R1.H1.lean.
-- Replaced the earlier interval check with a new witness for 101.
namespace OMA.A255160Step


def isTri (v : ℕ) : Bool := Nat.sqrt (8*v+1) * Nat.sqrt (8*v+1) == 8*v+1
def r2 (m : ℕ) : ℕ := ((Finset.range (m.sqrt+1) ×ˢ Finset.range (m.sqrt+1)).filter
  (fun q => q.1 ≤ q.2 ∧ q.1^2+q.2^2 < m ∧ isTri (m - q.1^2 - q.2^2) = true)).card

lemma tri_eight (t : ℕ) : 8 * (t * (t + 1) / 2) + 1 = (2*t+1)*(2*t+1) := by
  have h : 2 ∣ t * (t+1) := (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨k, hk⟩ := h
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith

lemma root_tri (t : ℕ) : (Nat.sqrt (8 * (t * (t + 1) / 2) + 1) - 1) / 2 = t := by
  rw [tri_eight, Nat.sqrt_eq]; omega

lemma isTri_spec (v : ℕ) (h : isTri v = true) :
    ((Nat.sqrt (8*v+1) - 1) / 2) * ((Nat.sqrt (8*v+1) - 1) / 2 + 1) / 2 = v := by
  simp only [isTri, beq_iff_eq] at h
  obtain ⟨k, hk⟩ : ∃ k, Nat.sqrt (8*v+1) = 2*k+1 := by
    rcases Nat.even_or_odd (Nat.sqrt (8*v+1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; rw [hk] at h; have : (k+k)*(k+k) = 4*(k*k) := by ring
      omega
    · exact ⟨k, hk⟩
  rw [hk] at h ⊢
  have e : (2*k+1-1)/2 = k := by omega
  rw [e]
  have h2 : 2 ∣ k * (k+1) := (Nat.even_mul_succ_self k).two_dvd
  obtain ⟨j, hj⟩ := h2
  rw [hj, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith

lemma r_eq (m : ℕ) : OMA.S_oeis_a255160.r m = r2 m := by
  unfold OMA.S_oeis_a255160.r r2
  apply Finset.card_nbij' (fun p => (p.1, p.2.1))
    (fun q => (q.1, q.2, (Nat.sqrt (8*(m - q.1^2 - q.2^2)+1) - 1) / 2))
  · rintro ⟨x, y, t⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨hx, hy, ht⟩, hxy, ht0, he⟩ := hp
    have hT : 0 < t * (t + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega)),
      Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))⟩, hxy, by omega, ?_⟩
    have : m - x^2 - y^2 = t * (t + 1) / 2 := by omega
    simp only [isTri, beq_iff_eq, this, tri_eight, Nat.sqrt_eq]
  · rintro ⟨x, y⟩ hq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨⟨hx, hy⟩, hxy, hlt, htri⟩ := hq
    have hs := isTri_spec _ htri
    set t := (Nat.sqrt (8*(m - x^2 - y^2)+1) - 1) / 2 with htdef
    have hx2 : x^2 < m := lt_of_le_of_lt (Nat.le_add_right _ _) hlt
    have hy2 : y^2 < m := lt_of_le_of_lt (Nat.le_add_left _ _) hlt
    have hxm : x ≤ m := le_trans (Nat.le_self_pow two_ne_zero x) hx2.le
    have hym : y ≤ m := le_trans (Nat.le_self_pow two_ne_zero y) hy2.le
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hs; omega
      · exact h
    have htm : t ≤ t * (t + 1) / 2 := by
      apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr; nlinarith
    refine ⟨⟨by omega, by omega, by omega⟩, hxy, ht0, by omega⟩
  · rintro ⟨x, y, t⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
    obtain ⟨-, -, -, he⟩ := hp
    have : m - x^2 - y^2 = t * (t + 1) / 2 := by omega
    simp only [this, root_tri]
  · rintro ⟨x, y⟩ _
    rfl

end OMA.A255160Step

open OMA.A255160Step

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a255160_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  refine ⟨6311, by decide, ?_⟩
  rw [r_eq]
  decide +kernel
