import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# Reduction oeis-a087717.R3 (slot @t2, lead sw-dvu.15.8)

The merged reduction `OMAReductions.R_oeis_a087717_R1` proves the target from two residual
statements about primes `p` with `p`, `2p-1`, `4p-3` all prime: each of them asserts that
the orbit of `p` REACHES 3 or 19.  This file replaces both by the logically weaker DESCENT
statements

  `H1 : p ≡ 1 (mod 4)`, residual, `p > 19`  =>  some iterate of `p` is `< p`,
  `H2 : p ≡ 3 (mod 4)`, residual, `p > 19`  =>  some iterate of `p` is `< p`.

Nothing is asserted about which cycle is reached -- only that the orbit comes down.  `main`
derives the FULL target from `H1` and `H2` alone, with no incomplete proof and no axiom
beyond the standard three: strong induction on `n`, using that composites drop to
`n / n.minFac < n`, that a prime whose first chain value `2p-1` is composite drops to
`(2p-1)/minFac ≤ (2p-1)/3 < p`, that a prime whose second chain value `4p-3` is composite
drops to `(4p-3)/minFac ≤ (4p-3)/5 < p`, and that a residual `p > 19` drops by `H1`/`H2`.
The small residual primes are checked outright (`p = 2` reaches 3 in one step, `p = 19` is
its own target class).

`H1`/`H2` here are strictly weaker than the target and than R1's `H1`/`H2` (a descent is
needed, not a full convergence), and proving them assembles the whole target through `main`.
Lemmas `step_prime`, `step_comp`, `comp_bounds`, `minFac_ne_two`, `shift` are copied from
`reductions/oeis-a087717.R1.lean` (credit: that file's authors).
-/

namespace OMA.R_oeis_a087717_R3

open OMA.S_oeis_a087717

/-- Residual primes `p ≡ 1 (mod 4)`, `p > 19`, drop below `p` at some iterate. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 →
  19 < p → ∃ j : ℕ, (step^[j]) p < p

/-- Residual primes `p ≡ 3 (mod 4)`, `p > 19`, drop below `p` at some iterate. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 →
  19 < p → ∃ j : ℕ, (step^[j]) p < p

/-! ### Copied from `reductions/oeis-a087717.R1.lean` -/

lemma step_prime (p : ℕ) (hp : p.Prime) : step p = 2 * p - 1 := by
  unfold step; rw [if_pos (Or.inr hp)]

lemma step_comp (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) : step x = x / x.minFac := by
  unfold step; rw [if_neg (by rintro (h | h) <;> [omega; exact hc h])]

lemma comp_bounds (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) :
    x.minFac ≤ x / x.minFac ∧ x / x.minFac < x := by
  have hq : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  · exact Nat.div_lt_self (by omega) (by omega)

lemma minFac_ne_two (y : ℕ) (hy : y % 2 = 1) : y.minFac ≠ 2 := by
  intro h
  have := Nat.minFac_dvd y
  rw [h] at this
  omega

lemma shift (n m j : ℕ) (hj : step^[j] n = m)
    (hm : ∃ k : ℕ, step^[k] m = 3 ∨ step^[k] m = 19) :
    ∃ k : ℕ, step^[k] n = 3 ∨ step^[k] n = 19 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩

/-! ### New: iterates of numbers `≥ 2` stay `≥ 2`, and the small residual cases -/

lemma step_ge_two {x : ℕ} (hx : 2 ≤ x) : 2 ≤ step x := by
  by_cases hp : x = 1 ∨ x.Prime
  · rw [step, if_pos hp]; omega
  · rw [step, if_neg hp]
    have hc : ¬ x.Prime := fun h => hp (Or.inr h)
    have hb := comp_bounds x hx hc
    have hmf : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    omega

lemma iterate_ge_two {x : ℕ} (hx : 2 ≤ x) : ∀ j : ℕ, 2 ≤ (step^[j]) x := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_ge_two ih

/-- Among the residual primes in `[5,19]` only `19` survives (kernel-decided). -/
lemma small_residual : ∀ p : Fin 20, 5 ≤ (p : ℕ) → (p : ℕ).Prime → (2 * (p : ℕ) - 1).Prime →
    (4 * (p : ℕ) - 3).Prime → (p : ℕ) = 19 := by decide

/-- **The reduction**: the two descent statements imply the full target. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · by_cases hn2 : n = 2
      · subst hn2
        exact ⟨1, Or.inl (by rw [Function.iterate_one, step_prime 2 Nat.prime_two])⟩
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨0, Or.inl rfl⟩
      have hn5 : 5 ≤ n := by
        have := hp.two_le
        have h4 : n ≠ 4 := by rintro rfl; norm_num at hp
        omega
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · -- residual prime: `n` is odd, so `n % 4 = 1` or `3`
          have hodd : n % 2 = 1 := by
            rcases Nat.odd_iff.mp (hp.odd_of_ne_two hn2) with h
            exact h
          have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
          by_cases hle : n ≤ 19
          · have hn19 : n = 19 := small_residual ⟨n, by omega⟩ hn5 hp hq1 hq2
            subst hn19; exact ⟨0, Or.inr rfl⟩
          · have hgt : 19 < n := by omega
            rcases h4 with h | h
            · obtain ⟨j, hj⟩ := h1 n hp hq1 hq2 h hgt
              have hge : 2 ≤ (step^[j]) n := iterate_ge_two (by omega) j
              exact shift n _ j rfl (ih _ hj (by omega))
            · obtain ⟨j, hj⟩ := h2 n hp hq1 hq2 h hgt
              have hge : 2 ≤ (step^[j]) n := iterate_ge_two (by omega) j
              exact shift n _ j rfl (ih _ hj (by omega))
        · -- `4n-3` composite: drop in three steps
          have hy : 2 ≤ 4 * n - 3 := by omega
          have hb := comp_bounds (4 * n - 3) hy hq2
          have hqp := Nat.minFac_prime (by omega : 4 * n - 3 ≠ 1)
          have hq2' := minFac_ne_two (4 * n - 3) (by omega)
          have hq3 : (4 * n - 3).minFac ≠ 3 := by
            intro h
            have hd := Nat.minFac_dvd (4 * n - 3)
            rw [h] at hd
            obtain ⟨c, hc⟩ := hd
            have h3 : 3 ∣ n := ⟨c - n + 1, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
          have hq4 : (4 * n - 3).minFac ≠ 4 := by
            intro h; rw [h] at hqp; norm_num at hqp
          have hq5 : 5 ≤ (4 * n - 3).minFac := by have := hqp.two_le; omega
          have hlt : (4 * n - 3) / (4 * n - 3).minFac < n := by
            have hm := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : step^[3] n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hp, step_prime _ hq1,
              show 2 * (2 * n - 1) - 1 = 4 * n - 3 by omega, step_comp _ hy hq2]
          exact shift n _ 3 e (ih _ hlt (by omega))
      · -- `2n-1` composite: drop in two steps
        have hy : 2 ≤ 2 * n - 1 := by omega
        have hb := comp_bounds (2 * n - 1) hy hq1
        have hqp := Nat.minFac_prime (by omega : 2 * n - 1 ≠ 1)
        have hq2' := minFac_ne_two (2 * n - 1) (by omega)
        have hq3 : 3 ≤ (2 * n - 1).minFac := by have := hqp.two_le; omega
        have hlt : (2 * n - 1) / (2 * n - 1).minFac < n := by
          have hm := Nat.mul_le_mul_left n hq3
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have e : step^[2] n = (2 * n - 1) / (2 * n - 1).minFac := by
          show step (step n) = _
          rw [step_prime n hp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · -- composite n
      have hb := comp_bounds n (by omega) hp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R3
