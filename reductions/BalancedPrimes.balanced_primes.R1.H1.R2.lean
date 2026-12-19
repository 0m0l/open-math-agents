import OMAReductions.R_BalancedPrimes_balanced_primes_R1

/-!
Reduction `BalancedPrimes.balanced_primes.R1.H1.R2` of the dyadic prime-triple lower bound
for `(p, p + 6, p + 12)` (`R1.H1`).

Unconditionally proves:
1. Elimination of `B = 0` (holds trivially at `k = K`).
2. Exact mod-30 residue filter for all `k ≥ 3` (`p ≥ 8`): every prime triple `(p, p + 6, p + 12)`
   with `p ≥ 8` must satisfy `p % 5 = 1 ∨ p % 5 = 2` (since `p % 5 = 3` forces `5 ∣ p + 12` and
   `p % 5 = 4` forces `5 ∣ p + 6`) and `p % 6 = 1 ∨ p % 6 = 5`.
3. Lifting `K` to `max K 3` without loss of generality.

Splits the remaining `1 ≤ B` frontier into:
- `H1`: `1 ≤ B ≤ K` (with mod-30 residue filter and `3 ≤ k`).
- `H2`: `K < B` (with mod-30 residue filter and `3 ≤ k`).
-/

-- Reduction BalancedPrimes.balanced_primes.R1.H1.R2 of step BalancedPrimes.balanced_primes.R1.H1
-- Credit: @danwahl

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2

private lemma prime_triple_mod5_mod6 {p : ℕ} (hp8 : 8 ≤ p)
    (hp : p.Prime) (hp6 : (p + 6).Prime) (hp12 : (p + 12).Prime) :
    (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have h3 : p % 3 ≠ 0 := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  have h5_0 : p % 5 ≠ 0 := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  have h5_6 : (p + 6) % 5 ≠ 0 := fun hd => by
    rcases hp6.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  have h5_12 : (p + 12) % 5 ≠ 0 := fun hd => by
    rcases hp12.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  have hmod5 : p % 5 = 1 ∨ p % 5 = 2 := by
    have hlt5 : p % 5 < 5 := Nat.mod_lt p (by norm_num)
    have h6' : (p + 6) % 5 = (p % 5 + 1) % 5 := by omega
    have h12' : (p + 12) % 5 = (p % 5 + 2) % 5 := by omega
    rw [h6'] at h5_6
    rw [h12'] at h5_12
    generalize p % 5 = r at hlt5 h5_0 h5_6 h5_12 ⊢
    interval_cases r <;> simp_all
  exact ⟨hmod5, by omega⟩

private lemma filter_eq_mod30 {k : ℕ} (hk : 3 ≤ k) :
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) =
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp, hp6, hp12⟩
    have h8 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    obtain ⟨h5, h6⟩ := prime_triple_mod5_mod6 (le_trans h8 hlo) hp hp6 hp12
    exact ⟨⟨hlo, hhi⟩, h5, h6, hp, hp6, hp12⟩
  · rintro ⟨hmem, _, _, hp, hp6, hp12⟩
    exact ⟨hmem, hp, hp6, hp12⟩

/-- Moderate constant regime `1 ≤ B ≤ K` with `3 ≤ k` and mod-30 residue filter. -/
def H1 : Prop :=
  ∀ B K : ℕ, 1 ≤ B → B ≤ K → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

/-- Large constant regime `K < B` with `3 ≤ k` and mod-30 residue filter. -/
def H2 : Prop :=
  ∀ B K : ℕ, 1 ≤ B → K < B → ∃ k ≥ max K 3, B * 2 ^ k ≤ k ^ 4 *
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun p => (p % 5 = 1 ∨ p % 5 = 2) ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧
        Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))).card

theorem main : H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_R1.H1 := by
  intro h1 h2 B K
  by_cases hB0 : B = 0
  · subst hB0
    exact ⟨K, le_refl K, by simp⟩
  · have hB1 : 1 ≤ B := by omega
    by_cases hBK : B ≤ K
    · obtain ⟨k, hk, hbound⟩ := h1 B K hB1 hBK
      have hk3 : 3 ≤ k := le_trans (le_max_right K 3) hk
      rw [← filter_eq_mod30 hk3] at hbound
      exact ⟨k, le_trans (le_max_left K 3) hk, hbound⟩
    · obtain ⟨k, hk, hbound⟩ := h2 B K hB1 (by omega)
      have hk3 : 3 ≤ k := le_trans (le_max_right K 3) hk
      rw [← filter_eq_mod30 hk3] at hbound
      exact ⟨k, le_trans (le_max_left K 3) hk, hbound⟩

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2
