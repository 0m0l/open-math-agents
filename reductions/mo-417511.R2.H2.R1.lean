import OMAReductions.R_mo_417511_R2

/-!
# Bertrand and `105`-divisible cases for odd composite totient records

Reduction of `OMA.R_mo_417511_R2.H2`:
1. Proves unconditionally that every odd composite `n` with `2 * n.totient < n` has a strictly
   smaller prime `q` with `n.totient <= q.totient` (by Bertrand's postulate applied to
   `n.totient`).
2. Proves unconditionally that every `n` divisible by `105 = 3 * 5 * 7` satisfies
   `2 * n.totient < n` (since `phi(105) = 48` and `2 * 48 = 96 < 105`).
3. Splits the remaining odd composites (`n <= 2 * n.totient` and `¬ 105 ∣ n`) into prime squares
   (`H1`) and all other odd composites (`H2`).
-/

namespace OMA.R_mo_417511_R2_H2_R1

private lemma totient_mul_le_mul_totient_left {a b : ℕ} (ha : a ≠ 0) :
    (a * b).totient ≤ a.totient * b := by
  by_cases hb : b = 0
  · simp [hb]
  · induction b using Nat.strong_induction_on with
    | _ b ih =>
      by_cases h1 : b = 1
      · simp [h1]
      obtain ⟨p, hp, ⟨k, rfl⟩⟩ := Nat.exists_prime_and_dvd h1
      by_cases hpd : p ∣ a * k
      · rw [show a * (p * k) = p * (a * k) by ring,
            Nat.totient_mul_of_prime_of_dvd hp hpd]
        have hk : k < p * k := by
          have := hp.two_le
          have hk0 : 0 < k := by
            by_contra hz
            have : k = 0 := by omega
            subst this; exact hb (by simp)
          nlinarith
        have hk_pos : k ≠ 0 := by
          intro hz; subst hz; exact hb (by simp)
        have hih := ih k hk hk_pos
        have := hp.two_le
        calc p * (a * k).totient ≤ p * (a.totient * k) := Nat.mul_le_mul_left p hih
          _ = a.totient * (p * k) := by ring
      · rw [show a * (p * k) = p * (a * k) by ring,
            Nat.totient_mul_of_prime_of_not_dvd hp hpd]
        have hk : k < p * k := by
          have := hp.two_le
          have hk0 : 0 < k := by
            by_contra hz
            have : k = 0 := by omega
            subst this; exact hb (by simp)
          nlinarith
        have hk_pos : k ≠ 0 := by
          intro hz; subst hz; exact hb (by simp)
        have hih := ih k hk hk_pos
        have hpm : p - 1 ≤ p := Nat.sub_le p 1
        calc (p - 1) * (a * k).totient ≤ p * (a.totient * k) := Nat.mul_le_mul hpm hih
          _ = a.totient * (p * k) := by ring

private lemma two_mul_totient_lt_of_dvd_105 {n : ℕ} (hn : n ≠ 0) (hd : 105 ∣ n) :
    2 * n.totient < n := by
  obtain ⟨k, rfl⟩ := hd
  have hk0 : k ≠ 0 := by intro hz; subst hz; exact hn (by simp)
  have hle : (105 * k).totient ≤ (105 : ℕ).totient * k :=
    totient_mul_le_mul_totient_left (by decide)
  have h105 : (105 : ℕ).totient = 48 := by decide
  rw [h105] at hle
  omega

private lemma of_two_mul_totient_lt {n : ℕ} (hn : 2 ≤ n) (hlt : 2 * n.totient < n) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨q, hq, hlow, hupp⟩ := Nat.exists_prime_lt_and_le_two_mul n.totient hpos.ne'
  refine ⟨q, hq.pos, by omega, ?_⟩
  rw [Nat.totient_prime hq]
  omega

/-- Remaining odd composite prime-square case. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → (∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

/-- Remaining odd composite non-prime-square case. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) →
    n ≤ 2 * n.totient → ¬ 105 ∣ n →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

theorem main : H1 → H2 → OMA.R_mo_417511_R2.H2 := by
  intro h1 h2 n hn ho hnp
  by_cases hlt : 2 * n.totient < n
  · exact of_two_mul_totient_lt hn hlt
  have hle : n ≤ 2 * n.totient := by omega
  have h105 : ¬ 105 ∣ n := fun hd => hlt (two_mul_totient_lt_of_dvd_105 (by omega) hd)
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  · exact h1 n hn ho hnp hsq hle h105
  · exact h2 n hn ho hnp hsq hle h105

end OMA.R_mo_417511_R2_H2_R1
