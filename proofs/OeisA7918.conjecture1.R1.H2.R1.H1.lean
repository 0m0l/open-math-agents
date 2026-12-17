import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

open OeisA7918

namespace OMA.A7918H1

theorem a_eq (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p) (hmin : ∀ q, q.Prime → n ≤ q → p ≤ q) :
    a n = p := by
  unfold a
  exact (show IsLeast {p : ℕ | p.Prime ∧ n ≤ p} p from ⟨⟨hp, hnp⟩, fun q hq => hmin q hq.1 hq.2⟩).csInf_eq

theorem a1 : a 1 = 2 := a_eq 1 2 Nat.prime_two (by norm_num) fun q hq _ => hq.two_le
theorem a2 : a 2 = 2 := a_eq 2 2 Nat.prime_two le_rfl fun q hq _ => hq.two_le
theorem a3 : a 3 = 3 := a_eq 3 3 Nat.prime_three le_rfl fun q _ h => h
theorem a4 : a 4 = 5 := a_eq 4 5 (by norm_num) (by norm_num) fun q hq h => by
  by_contra hc
  have : q = 4 := by omega
  subst this; norm_num at hq
theorem a5 : a 5 = 5 := a_eq 5 5 (by norm_num) le_rfl fun q _ h => h

end OMA.A7918H1

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro h n hn
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · interval_cases n
    · exact ⟨1, by norm_num, fun k hk => by
        rw [OMA.A7918H1.a1]; interval_cases k <;> norm_num⟩
    · exact ⟨1, by norm_num, fun k hk => by
        rw [OMA.A7918H1.a2]; interval_cases k <;> norm_num⟩
    · exact ⟨2, by norm_num, fun k hk => by
        rw [OMA.A7918H1.a3]; interval_cases k <;> norm_num⟩
    · exact ⟨6, by norm_num, fun k hk => by
        rw [OMA.A7918H1.a4]; interval_cases k <;> norm_num⟩
    · exact ⟨6, by norm_num, fun k hk => by
        rw [OMA.A7918H1.a5]; interval_cases k <;> norm_num⟩
  · obtain ⟨m, hm, hp⟩ := h n h6
    exact ⟨30 * m, by omega, hp⟩
