import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2
import Mathlib.Tactic.NormNum.Prime

-- Credit: @bigdegenenergy

private lemma not_special_at_exceptions {p : ℕ} (hp : p = 11 ∨ p = 23) :
    ¬ Mersenne.Nat.IsSpecialForm p := by
  rintro ⟨k, hk⟩
  have hbound : p ≤ 23 := by omega
  have hklt : k < 5 := by
    by_contra! h
    have h2 : (2 : ℕ) ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
    have h4 : (4 : ℕ) ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) h
    norm_num at h2 h4
    rcases hk with he | he | he | he <;> omega
  interval_cases k <;> norm_num at hk <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2.H1 := by
  intro p hp ho hb
  have hlo := hp.two_le
  have h11 := not_special_at_exceptions (p := 11) (Or.inl rfl)
  have h23 := not_special_at_exceptions (p := 23) (Or.inr rfl)
  interval_cases p <;> norm_num at hp <;> norm_num [Nat.odd_iff] at ho <;>
    norm_num [mersenne, Nat.odd_iff, Mersenne.Nat.GivesWagstaffPrime, h11, h23]
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
