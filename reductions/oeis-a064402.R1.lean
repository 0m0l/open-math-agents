import OMAStatements.S_oeis_a064402

namespace OMA.R_oeis_a064402_R1

def H1 : Prop :=
  ∀ d : ℕ, 8 ≤ d → d ≠ 12 → d % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a064402.a (n + 1) - OMA.S_oeis_a064402.a n = d

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d % 4 = 2 →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a064402.a (n + 1) - OMA.S_oeis_a064402.a n = d

section Helpers

open OMA.S_oeis_a064402

private lemma prime_eq {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = n - 1) : prime n = p := by
  have _ := hn
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

private lemma p1 : prime 1 = 2 := prime_eq (by omega) (by decide) (by decide)
private lemma p2 : prime 2 = 3 := prime_eq (by omega) (by decide) (by decide)
private lemma p4 : prime 4 = 7 := prime_eq (by omega) (by decide) (by decide)
private lemma p6 : prime 6 = 13 := prime_eq (by omega) (by decide) (by decide)
private lemma p8 : prime 8 = 19 := prime_eq (by omega) (by decide) (by decide)
private lemma p10 : prime 10 = 29 := prime_eq (by omega) (by decide) (by decide)
private lemma p12 : prime 12 = 37 := prime_eq (by omega) (by decide) (by decide)
private lemma p14 : prime 14 = 43 := prime_eq (by omega) (by decide) (by decide)
private lemma p16 : prime 16 = 53 := prime_eq (by omega) (by decide) (by decide)
private lemma p18 : prime 18 = 61 := prime_eq (by omega) (by decide) (by decide)
private lemma p20 : prime 20 = 71 := prime_eq (by omega) (by decide) (by decide)
private lemma p22 : prime 22 = 79 := prime_eq (by omega) (by decide) (by decide)

private lemma even_of_isTerm_ge_two {k : ℕ} (hk : IsTerm k) (h2 : 2 ≤ k) : Even k := by
  have hp_val : (prime k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hgt : 2 < prime k := by
    have h0 : Nat.nth Nat.Prime 0 = 2 := by
      have h : Nat.count Nat.Prime 2 = 0 := by decide
      rw [← h]; exact Nat.nth_count Nat.prime_two
    rw [← h0]
    unfold prime
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hodd_p : Odd (prime k) := hp_val.odd_of_ne_two (by omega)
  by_contra hne
  have hodd_k : Odd k := Nat.not_even_iff_odd.mp hne
  have heven_s : Even (prime k + k) := hodd_p.add_odd hodd_k
  have hd2 : 2 ∣ prime k + k := even_iff_two_dvd.mp heven_s
  have h2eq : prime k + k = 2 := by
    rcases hk.2.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
  omega

private lemma isTerm_iff_le_22 {k : ℕ} (hk : k ≤ 22) :
    IsTerm k ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 18 ∨ k = 22 := by
  constructor
  · intro ht
    by_cases h1 : k = 1
    · exact Or.inl h1
    have hge2 : 2 ≤ k := by have := ht.1; omega
    have he := even_of_isTerm_ge_two ht hge2
    have hp := ht.2
    interval_cases k
    · exact Or.inr (Or.inl rfl)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p8] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p10] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p12] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p14] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p16] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exfalso; rw [p20] at hp; exact absurd hp (by decide)
    · exfalso; rcases he with ⟨t, ht⟩; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by omega, by rw [p1]; decide⟩
    · exact ⟨by omega, by rw [p2]; decide⟩
    · exact ⟨by omega, by rw [p4]; decide⟩
    · exact ⟨by omega, by rw [p6]; decide⟩
    · exact ⟨by omega, by rw [p18]; decide⟩
    · exact ⟨by omega, by rw [p22]; decide⟩

open scoped Classical in
private lemma count_isTerm_eq {k : ℕ} (hk : k ≤ 22) :
    Nat.count IsTerm k =
      ((Finset.range k).filter (fun j => j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 18 ∨ j = 22)).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hj => ?_
  simpa using isTerm_iff_le_22 (by omega)

open scoped Classical in
private lemma a_eq_of_count {n k : ℕ} (hn : 1 ≤ n) (hk : IsTerm k)
    (hc : Nat.count IsTerm k = n - 1) : a n = k := by
  have _ := hn
  unfold a
  rw [← hc]
  convert Nat.nth_count hk

private lemma a_two : a 2 = 2 :=
  a_eq_of_count (by omega) ((isTerm_iff_le_22 (by omega)).mpr (Or.inr (Or.inl rfl)))
    (by rw [count_isTerm_eq (by omega)]; decide)

private lemma a_three : a 3 = 4 :=
  a_eq_of_count (by omega) ((isTerm_iff_le_22 (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))))
    (by rw [count_isTerm_eq (by omega)]; decide)

private lemma a_four : a 4 = 6 :=
  a_eq_of_count (by omega) ((isTerm_iff_le_22 (by omega)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (by rw [count_isTerm_eq (by omega)]; decide)

private lemma a_five : a 5 = 18 :=
  a_eq_of_count (by omega) ((isTerm_iff_le_22 (by omega)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (by rw [count_isTerm_eq (by omega)]; decide)

private lemma a_six : a 6 = 22 :=
  a_eq_of_count (by omega) ((isTerm_iff_le_22 (by omega)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    (by rw [count_isTerm_eq (by omega)]; decide)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064402.main := by
  intro h1 h2 d hd heven
  by_cases h2d : d = 2
  · subst h2d; exact ⟨2, by omega, by rw [a_three, a_two]⟩
  by_cases h4d : d = 4
  · subst h4d; exact ⟨5, by omega, by rw [a_six, a_five]⟩
  by_cases h12d : d = 12
  · subst h12d; exact ⟨4, by omega, by rw [a_five, a_four]⟩
  have hmod : d % 4 = 0 ∨ d % 4 = 2 := by
    rcases heven with ⟨t, rfl⟩
    omega
  rcases hmod with h0 | h2m
  · exact h1 d (by omega) h12d h0
  · exact h2 d (by omega) h2m

end OMA.R_oeis_a064402_R1
