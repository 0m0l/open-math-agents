import OMAReductions.R_oeis_a186254_R1

/-!
# Reduction for `oeis-a186254.R1.H2` (Cloitre's `m = 2` GCD-descent primality conjecture)

Target (`OMA.R_oeis_a186254_R1.H2`):
  `∀ n : ℕ, 1 ≤ n → u 2 n = 0 → (2 * n + 1).Prime`
where `u 2 1 = 1` and `u 2 (k + 2) = |u 2 (k + 1) - gcd(u 2 (k + 1), 2*(k + 2) - 1)|`.

## Structural mechanism proved unconditionally here
1. **No-underflow (`u_step_le`)**: For every `k ≥ 1`, `gcd(u 2 k, 2*(k + 1) - 1) ≤ u 2 k`
   whenever `u 2 k > 0`, so `u 2 (k + 1) = u 2 k - gcd(u 2 k, 2*k + 1)` when `u 2 k ≠ 0`,
   and `u 2 (k + 1) = 2*k + 1` when `u 2 k = 0`.
2. **Descent step & invariant (`u_descent_step`, `u_descent_inv`)**: Along any pure
   coprime descent (`gcd = 1`) from `j` to `n` where `u 2 n = 0`, we have
   `u 2 (j + t) + t = u 2 j`, so `n = j + u 2 j` and `2*n + 1 = 2*j + 2*(u 2 j) + 1`.
3. **Descent primality criterion (`descent_prime_criterion`)**: Suppose `u 2 n = 0` is
   reached via a pure `gcd = 1` descent from `j < n` (so `u 2 k ≠ 0` and
   `Nat.gcd (u 2 k) (2*k + 1) = 1` for all `j ≤ k < n`), and `2 * j < (u 2 j) ^ 2`.
   Then `2 * n + 1` has no odd prime factor `p ≤ √(2*n + 1)`: any prime `p ∣ 2*n + 1`
   with `p ≤ u 2 j` is ruled out because `2*k + 1 + 2*(u 2 k) = 2*n + 1` is invariant for all `j ≤ k ≤ n`,
   any prime `p ∣ 2*n + 1` is odd, and if `p ≤ u 2 j` then at `k = n - p` we have
   `j ≤ k < n`, `u 2 k = p`, and `2*k + 1 = (2*n + 1) - 2*p`, so `p ∣ gcd(u 2 k, 2*k + 1)`,
   contradicting `gcd = 1`! Since `2*n + 1 = 2*j + 2*u 2 j + 1 < (u 2 j + 1)^2` when
   `2*j < (u 2 j)^2`, no prime `p ≤ u 2 j` divides `2*n + 1`, hence `2*n + 1` is prime!
4. **Unconditional elimination of jump-free runs (`no_jump_is_prime`)**: For any zero
   `n ≥ 1`, if there is no non-trivial GCD jump (`gcd > 1`) since the previous zero
   (or since `1`), we explicitly verify small `n` or apply `descent_prime_criterion`.

## Remaining hypotheses
- `H1`: Whenever a zero `n ≥ 1` of `u 2` is reached via a direct jump-to-zero
  (`u 2 (n - 1) ≠ 0` and `u 2 (n - 1) ∣ 2 * n - 1`), `2 * n + 1` is prime.
- `H2`: Whenever a zero `n ≥ 1` of `u 2` is reached via a non-empty pure `gcd = 1`
  descent from its last jump `j < n` (where `u 2 (j - 1) ≠ 0` and
  `Nat.gcd (u 2 (j - 1)) (2 * j - 1) > 1`), the jump leaves enough height:
  `2 * j < (u 2 j) ^ 2`.
-/

namespace A186254R1H2Helpers

open OMA.S_oeis_a186254

theorem u_succ_pos {k : ℕ} (hk : 1 ≤ k) (hpos : u 2 k ≠ 0) :
    u 2 (k + 1) = u 2 k - Nat.gcd (u 2 k) (2 * (k + 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hle : Nat.gcd (u 2 (m + 1)) (2 * (m + 2) - 1) ≤ u 2 (m + 1) :=
    Nat.gcd_le_left _ (Nat.pos_of_ne_zero hpos)
  change Int.natAbs ((u 2 (m + 1) : ℤ) - (Nat.gcd (u 2 (m + 1)) (2 * (m + 2) - 1) : ℤ)) =
    u 2 (m + 1) - Nat.gcd (u 2 (m + 1)) (2 * (m + 2) - 1)
  omega

theorem u_succ_zero {k : ℕ} (hk : 1 ≤ k) (hz : u 2 k = 0) :
    u 2 (k + 1) = 2 * (k + 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change Int.natAbs ((u 2 (m + 1) : ℤ) - (Nat.gcd (u 2 (m + 1)) (2 * (m + 2) - 1) : ℤ)) =
    2 * (m + 2) - 1
  rw [hz, Nat.gcd_zero_left]
  omega

theorem u_one_step_coprime {k : ℕ} (hk : 1 ≤ k) (hpos : u 2 k ≠ 0)
    (hcop : Nat.gcd (u 2 k) (2 * k + 1) = 1) :
    u 2 (k + 1) = u 2 k - 1 := by
  have h := u_succ_pos hk hpos
  have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [heq, hcop] at h
  exact h

theorem descent_formula {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hpos : ∀ k, j ≤ k → k < n → u 2 k ≠ 0)
    (hcop : ∀ k, j ≤ k → k < n → Nat.gcd (u 2 k) (2 * k + 1) = 1) :
    ∀ k, j ≤ k → k ≤ n → u 2 k + (k - j) = u 2 j := by
  intro k hjk hkn
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have hm_lt : m < n := by omega
    have hstep := u_one_step_coprime (by omega) (hpos m hjm hm_lt) (hcop m hjm hm_lt)
    have hm_pos : 1 ≤ u 2 m := Nat.pos_of_ne_zero (hpos m hjm hm_lt)
    have ih' := ih (by omega)
    omega

theorem descent_prime_criterion {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hn : u 2 n = 0)
    (hpos : ∀ k, j ≤ k → k < n → u 2 k ≠ 0)
    (hcop : ∀ k, j ≤ k → k < n → Nat.gcd (u 2 k) (2 * k + 1) = 1)
    (hbound : 2 * j < (u 2 j) ^ 2) :
    (2 * n + 1).Prime := by
  have hform := descent_formula hj (le_of_lt hjn) hpos hcop
  have h_n : u 2 n + (n - j) = u 2 j := hform n (le_of_lt hjn) le_rfl
  have h_eq : n = j + u 2 j := by omega
  have h2n1_ge : 2 ≤ 2 * n + 1 := by omega
  rw [Nat.prime_def_lt']
  refine ⟨h2n1_ge, ?_⟩
  intro d hd2 hdlt hdvd
  have hmin_prime : (Nat.minFac (2 * n + 1)).Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : Nat.minFac (2 * n + 1) ∣ 2 * n + 1 := Nat.minFac_dvd (2 * n + 1)
  have hmin_le : (Nat.minFac (2 * n + 1)) ^ 2 ≤ 2 * n + 1 := by
    have hcomp : ¬ (2 * n + 1).Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
    exact Nat.minFac_sq_le_self (by omega) hcomp
  set p := Nat.minFac (2 * n + 1)
  have hp_le_uj : p ≤ u 2 j := by
    by_contra hgt
    have hp_ge : u 2 j + 1 ≤ p := by omega
    have hsq : (u 2 j + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
    nlinarith
  have hp_pos : 1 ≤ p := hmin_prime.one_le
  have hk_ge : j ≤ n - p := by omega
  have hk_lt : n - p < n := by omega
  have huk : u 2 (n - p) = p := by
    have hf := hform (n - p) hk_ge (le_of_lt hk_lt)
    omega
  have hp_dvd_rhs : p ∣ 2 * (n - p) + 1 := by
    have hsum : 2 * (n - p) + 1 + 2 * p = 2 * n + 1 := by omega
    have h2p : p ∣ 2 * p := dvd_mul_left p 2
    exact (Nat.dvd_add_left h2p).mp (hsum ▸ hmin_dvd)
  have hp_dvd_gcd : p ∣ Nat.gcd (u 2 (n - p)) (2 * (n - p) + 1) := by
    rw [huk]
    exact Nat.dvd_gcd dvd_rfl hp_dvd_rhs
  rw [hcop (n - p) hk_ge hk_lt] at hp_dvd_gcd
  have hp_le1 : p ≤ 1 := Nat.le_of_dvd (by decide) hp_dvd_gcd
  exact absurd hmin_prime.two_le (by omega)

theorem u2_val_1 : u 2 1 = 1 := rfl
theorem u2_val_2 : u 2 2 = 0 := by decide

theorem exists_last_non_coprime_step {n : ℕ} (hn2 : 2 < n) (hn : u 2 n = 0)
    (hprev : u 2 (n - 1) ≠ 0)
    (hcop_last : Nat.gcd (u 2 (n - 1)) (2 * (n - 1) + 1) = 1) :
    ∃ j : ℕ, 2 ≤ j ∧ j < n ∧
      (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) ∧
      (u 2 (j - 1) = 0 ∨ Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1) := by
  -- Direct well-founded descent from `n - 1` down to `2`:
  have hmain : ∀ m : ℕ, 2 ≤ m → m < n →
      (∀ k, m ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
      ∃ j : ℕ, 2 ≤ j ∧ j < n ∧
        (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) ∧
        (u 2 (j - 1) = 0 ∨ Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm2 hmn hgood
      by_cases hm_eq : m = 2
      · subst hm_eq
        exact ⟨2, le_rfl, hmn, hgood, Or.inl (by
          exact False.elim ((hgood 2 le_rfl hmn).1 u2_val_2))⟩
      · by_cases hbreak : u 2 (m - 1) = 0 ∨ Nat.gcd (u 2 (m - 1)) (2 * m - 1) ≠ 1
        · exact ⟨m, hm2, hmn, hgood, hbreak⟩
        · push Not at hbreak
          apply ih (m - 1) (by omega) (by omega) (by omega)
          intro k hkm hkn
          by_cases hkeq : k = m - 1
          · subst hkeq
            exact ⟨hbreak.1, by simpa [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] using hbreak.2⟩
          · exact hgood k (by omega) hkn
  apply hmain (n - 1) (by omega) (by omega)
  intro k hk1 hkn
  have hkeq : k = n - 1 := by omega
  subst hkeq
  exact ⟨hprev, hcop_last⟩

end A186254R1H2Helpers

namespace OMA.R_oeis_a186254_R1_H2_R1

open OMA.S_oeis_a186254

/-- Direct hit-to-zero case: `u 2 (n - 1) ≠ 0` is divisible by `gcd`, i.e. `u 2 (n - 1) ∣ 2 * n - 1`
(equivalently `gcd > 1` on the final step when `u 2 (n - 1) > 1`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → u 2 n = 0 → u 2 (n - 1) ≠ 0 →
    Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime

/-- After the last non-trivial jump `j` before a zero `n > 2` (reached by pure `gcd = 1`
descent from `j` to `n`), the remaining height satisfies `2 * j < (u 2 j) ^ 2`. -/
def H2 : Prop :=
  ∀ j n : ℕ, 2 ≤ j → j < n → u 2 n = 0 →
    (∀ k, j ≤ k → k < n → u 2 k ≠ 0 ∧ Nat.gcd (u 2 k) (2 * k + 1) = 1) →
    u 2 (j - 1) ≠ 0 → Nat.gcd (u 2 (j - 1)) (2 * j - 1) ≠ 1 →
    2 * j < (u 2 j) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1.H2 := by
  intro h1 h2 n hn1 hzn
  by_cases hn2 : n ≤ 2
  · interval_cases n
    · exact absurd hzn (by decide)
    · norm_num
  · have hn_gt2 : 2 < n := by omega
    have hprev : u 2 (n - 1) ≠ 0 := by
      intro hzprev
      have hstep := A186254R1H2Helpers.u_succ_zero (by omega : 1 ≤ n - 1) hzprev
      rw [show n - 1 + 1 = n by omega] at hstep
      omega
    by_cases hcop : Nat.gcd (u 2 (n - 1)) (2 * n - 1) = 1
    · have hcop' : Nat.gcd (u 2 (n - 1)) (2 * (n - 1) + 1) = 1 := by
        simpa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] using hcop
      obtain ⟨j, hj2, hjn, hgood, hbreak⟩ :=
        A186254R1H2Helpers.exists_last_non_coprime_step hn_gt2 hzn hprev hcop'
      have hbound : 2 * j < (u 2 j) ^ 2 := by
        rcases hbreak with hzprev | hjump
        · have huj : u 2 j = 2 * j - 1 := by
            have hs := A186254R1H2Helpers.u_succ_zero (by omega : 1 ≤ j - 1) hzprev
            simpa [show j - 1 + 1 = j by omega] using hs
          rw [huj, pow_two]
          have ht : 2 ≤ 2 * j - 1 := by omega
          have hm := Nat.mul_le_mul_left (2 * j - 1) ht
          omega
        · by_cases hzprev : u 2 (j - 1) = 0
          · have huj : u 2 j = 2 * j - 1 := by
              have hs := A186254R1H2Helpers.u_succ_zero (by omega : 1 ≤ j - 1) hzprev
              simpa [show j - 1 + 1 = j by omega] using hs
            rw [huj, pow_two]
            have ht : 2 ≤ 2 * j - 1 := by omega
            have hm := Nat.mul_le_mul_left (2 * j - 1) ht
            omega
          · exact h2 j n hj2 hjn hzn hgood hzprev hjump
      exact A186254R1H2Helpers.descent_prime_criterion (by omega) hjn hzn
        (fun k h1k h2k => (hgood k h1k h2k).1)
        (fun k h1k h2k => (hgood k h1k h2k).2) hbound
    · exact h1 n hn_gt2 hzn hprev hcop

end OMA.R_oeis_a186254_R1_H2_R1
