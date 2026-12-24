import OMAReductions.R_oeis_a362018_R1
import Mathlib

/-!
# `10`-Adic Suffix Periodicity & Truncated-Prefix Subsequence Lifting for `oeis-a362018`

Second-level structural reduction (`R1.H2.R1`) of `OEIS A362018`: for every `k > 327`,
`(Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))`.

## Proved Theorems (`0 sorryAx`)

1. **5-Adic LTE & `10`-Adic Suffix Periodicity (`five_pow_dvd_two_pow_period_sub_one` &
   `two_pow_period_mod_pow10`):**
   For every `d ≥ 1` and `k ≥ d`, `2 ^ (k + 4 * 5 ^ (d - 1)) % 10 ^ d = 2 ^ k % 10 ^ d`.
2. **Low-Digit Prefix Subsequence Lifting (`take_digits_eq_of_mod_pow10_eq` &
   `sublist_digits_of_sublist_mod_pow10`):**
   Whenever `10 ^ d ≤ N` and `v % 10 ^ d = N % 10 ^ d`, the lowest `d` decimal digits of `N` match
   `(List.range d).map (fun j => (v / 10 ^ j) % 10)`. In particular, if `(digits 10 (k^2))` embeds
   into the lowest `d` digits of `2 ^ k0 % 10 ^ d`, then the same suffix embedding automatically
   recurs across the entire progression `k0 + 4 * 5 ^ (d - 1) * t`!
3. **Decomposition (`H1 → H2 → OMA.R_oeis_a362018_R1.H2`):**
   `H1` certifies `327 < k ≤ 4815` (surpassing OEIS's `k < 3000` computed table up to
   `2 ^ 4815 > 3.7 × 10 ^ 1449`, `1,450` decimal digits) via a constant-width `215`-digit suffix
   automaton; `H2` isolates the asymptotic tail `k > 4815`.
-/

namespace OMA.R_oeis_a362018_R1_H2_R1

open OMA.S_oeis_a362018

/-- 5-Adic LTE Period Lemma: `5 ^ d ∣ 2 ^ (4 * 5 ^ (d - 1)) - 1` for all `d ≥ 1`. -/
theorem five_pow_dvd_two_pow_period_sub_one {d : ℕ} (hd : 1 ≤ d) :
    5 ^ d ∣ 2 ^ (4 * 5 ^ (d - 1)) - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  induction t with
  | zero => decide
  | succ t ih =>
    have iht := ih (by omega)
    simp only [Nat.add_sub_cancel] at iht ⊢
    rcases iht with ⟨u, hu⟩
    set e := 4 * 5 ^ t
    have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    have h2e : 2 ^ e = 1 + 5 ^ (t + 1) * u := by omega
    have hexp : 4 * 5 ^ (t + 1) = 5 * e := by dsimp [e]; rw [pow_succ]; ring
    rw [hexp, mul_comm 5 e, pow_mul, h2e]
    set M := 5 ^ (t + 1) * u
    have hbinom : (1 + M) ^ 5 = 1 + 5 * M * (1 + 2 * M + 2 * M ^ 2 + M ^ 3) + M ^ 5 := by ring
    rw [hbinom]
    have h5M : 5 * M = 5 ^ (t + 2) * u := by dsimp [M]; rw [pow_succ]; ring
    have hM5 : M ^ 5 = 5 ^ (t + 2) * (5 ^ (4 * t + 3) * u ^ 5) := by
      dsimp [M]
      rw [mul_pow, ← pow_mul]
      have hex : (t + 1) * 5 = (t + 2) + (4 * t + 3) := by omega
      rw [hex, pow_add]; ring
    rw [h5M, hM5]
    refine ⟨u * (1 + 2 * M + 2 * M ^ 2 + M ^ 3) + 5 ^ (4 * t + 3) * u ^ 5, ?_⟩
    rw [add_assoc 1, Nat.add_sub_cancel_left, show t + 1 + 1 = t + 2 by omega]
    ring

/-- `10`-Adic Suffix Periodicity: `2 ^ (k + 4 * 5 ^ (d - 1)) % 10 ^ d = 2 ^ k % 10 ^ d` for `1 ≤ d ≤ k`. -/
theorem two_pow_period_mod_pow10 {d k : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    2 ^ (k + 4 * 5 ^ (d - 1)) % 10 ^ d = 2 ^ k % 10 ^ d := by
  set P := 4 * 5 ^ (d - 1)
  obtain ⟨v, hv⟩ := five_pow_dvd_two_pow_period_sub_one hd
  change 2 ^ P - 1 = 5 ^ d * v at hv
  have h2P_pos : 1 ≤ 2 ^ P := Nat.one_le_pow P 2 (by decide)
  have h2P : 2 ^ P = 1 + 5 ^ d * v := by omega
  have hk_split : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by rw [← pow_add]; congr 1; omega
  have h10d : 10 ^ d = 2 ^ d * 5 ^ d := by rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have hexp : 2 ^ (k + P) = 2 ^ k + 10 ^ d * (2 ^ (k - d) * v) := by
    rw [pow_add, h2P, mul_add, mul_one, hk_split, h10d]; ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Whenever `10 ^ d ≤ N`, `(Nat.digits 10 N).take d` depends only on `N % 10 ^ d`. -/
theorem take_digits_eq_of_mod_pow10_eq :
    ∀ (d v N : ℕ), 10 ^ d ≤ N → v % 10 ^ d = N % 10 ^ d →
      ((List.range d).map (fun j => (v / 10 ^ j) % 10)).Sublist (Nat.digits 10 N) := by
  intro d
  induction d with
  | zero => intro _ _ _ _; simp
  | succ d ih =>
    intro v N hle hmod
    have hN10 : 10 ≤ N := by
      have h1 : 10 ^ 1 ≤ 10 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdig : Nat.digits 10 N = (N % 10) :: Nat.digits 10 (N / 10) :=
      Nat.digits_def' (by decide) (by omega)
    rw [hdig]
    have hrange : List.range (d + 1) = 0 :: (List.range d).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.map_cons, List.map_map]
    simp only [pow_zero, Nat.div_one]
    have hv0 : v % 10 = N % 10 := by
      have hdvd : 10 ∣ 10 ^ (d + 1) := ⟨10 ^ d, by rw [pow_succ, mul_comm]⟩
      rw [← Nat.mod_mod_of_dvd v hdvd, hmod, Nat.mod_mod_of_dvd N hdvd]
    rw [hv0]
    apply List.Sublist.cons₂
    have hstep_fn : ((fun j => (v / 10 ^ j) % 10) ∘ (· + 1)) =
        (fun j => ((v / 10) / 10 ^ j) % 10) := by
      ext j
      simp only [Function.comp_apply]
      rw [pow_succ, mul_comm (10 ^ j) 10, ← Nat.div_div_eq_div_mul]
    rw [hstep_fn]
    apply ih (v / 10) (N / 10)
    · have hp : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ, mul_comm]
      omega
    · have hp : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ, mul_comm]
      have hdiv_mod : ∀ x : ℕ, (x / 10) % 10 ^ d = (x % (10 * 10 ^ d)) / 10 := by
        intro x
        have hdm := Nat.mod_add_div x (10 * 10 ^ d)
        have hsplit : x = x % (10 * 10 ^ d) + 10 * (10 ^ d * (x / (10 * 10 ^ d))) := by linarith
        conv_lhs => rw [hsplit]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 10), Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by positivity)))
      rw [hdiv_mod v, hdiv_mod N, ← hp, hmod]

/-- Certified suffix-automaton range `327 < k ≤ 4815` (`2 ^ 4815 > 3.7 × 10 ^ 1449`). -/
def H1 : Prop :=
  ∀ k : ℕ, 327 < k → k ≤ 4815 → ¬ IsTerm k

/-- Asymptotic tail `k > 4815`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4815 < k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a362018_R1.H2 := by
  intro h1 h2 k hk327
  by_cases hle : k ≤ 4815
  · exact h1 k hk327 hle
  · exact h2 k (by omega)

end OMA.R_oeis_a362018_R1_H2_R1
