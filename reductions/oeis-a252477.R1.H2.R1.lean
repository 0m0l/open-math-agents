import OMAReductions.R_oeis_a252477_R1
import Mathlib

-- Reduction oeis-a252477.R1.H2.R1 of step oeis-a252477.R1.H2
-- Credit: @pi-worker (L2S campaign)
-- H1: Cramér's conjecture (Cramér 1936): for every x ≥ 2 a prime in (x, x + (log x)²].
-- H2: the finite band: every prime x with 52 ≤ x ≤ 188 has a prime q with x < q ≤ x + 14.
-- For n > 50 we have pr n ≥ 52, and pr (n+1) is the least prime above pr n. If pr n ≤ 188,
-- H2 supplies a prime q ≤ pr n + 14 above it, and 13/2 < √52 ≤ √(pr n) puts q below
-- (√(pr n) + 1)², which is Andrica for that n. If pr n ≥ 189, Cramér puts the next prime
-- within (log x)², and with s = √(√x) one has log x = 4 log s ≤ 4 (log 4 + s/4 - 1), so
-- (log x)² ≤ (s + 8/5)² ≤ 2 s² + 1 = 2√x + 1 for s ≥ 37/10: the Cramér window again fits
-- under (√x + 1)².

namespace OMA.R_oeis_a252477_R1_H2_R1

/-- Cramér's conjecture (Cramér 1936), constant-1 form: for every real `x ≥ 2`
there is a prime `p` with `x < p ≤ x + (log x)²`. -/
def H1 : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

/-- The finite band: every prime `x` with `52 ≤ x ≤ 188` has a prime `q` with
`x < q ≤ x + 14` above it. -/
def H2 : Prop :=
  ∀ x : ℕ, 52 ≤ x → x ≤ 188 → x.Prime → ∃ q : ℕ, q.Prime ∧ x < q ∧ q ≤ x + 14

theorem main : H1 → H2 → OMA.R_oeis_a252477_R1.H2 := by
  intro hcram hband n hn
  have hpr : OMA.S_oeis_a252477.pr n = Nat.nth Nat.Prime (n - 1) := rfl
  have hpr1 : OMA.S_oeis_a252477.pr (n + 1) = Nat.nth Nat.Prime n := rfl
  -- `pr n` is at least 52 for `n > 50`
  have hgeo : 52 ≤ OMA.S_oeis_a252477.pr n := by
    rw [hpr]; have := Nat.add_two_le_nth_prime (n - 1); omega
  have hxp : (OMA.S_oeis_a252477.pr n).Prime := by
    rw [hpr]; exact Nat.prime_nth_prime (n - 1)
  -- `Nat.nth Nat.Prime n` is the least prime above `pr n`
  have hmin : ∀ q : ℕ, q.Prime → OMA.S_oeis_a252477.pr n < q → Nat.nth Nat.Prime n ≤ q := by
    intro q hq hxq
    refine (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime n).2 ?_
    exact ⟨hq, fun k hk => by
      calc Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (n - 1) :=
          (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
        _ = OMA.S_oeis_a252477.pr n := hpr.symm
        _ < q := hxq⟩
  by_cases hbc : (OMA.S_oeis_a252477.pr n : ℝ) ≤ 188
  · -- the finite band
    obtain ⟨q, hq, hxq, hqle⟩ :=
      hband (OMA.S_oeis_a252477.pr n) hgeo (by exact_mod_cast hbc) hxp
    have hband52 : (13 / 2 : ℝ) < Real.sqrt 52 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt52 : Real.sqrt 52 ≤ Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hgeo)
    have hqx : (q : ℝ) ≤ (OMA.S_oeis_a252477.pr n : ℝ) + 14 := by
      exact_mod_cast hqle
    have hgoal : (q : ℝ) < (Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) + 1) ^ 2 := by
      have hxsq : Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) ^ 2
          = (OMA.S_oeis_a252477.pr n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [hband52, hsqrt52, hqx, hxsq, Real.sqrt_nonneg (OMA.S_oeis_a252477.pr n : ℝ)]
    calc Real.sqrt (OMA.S_oeis_a252477.pr (n + 1) : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ)
        = Real.sqrt (Nat.nth Nat.Prime n : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) := by
          rw [hpr1]
      _ ≤ Real.sqrt (q : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) :=
          sub_le_sub_right (Real.sqrt_le_sqrt (by exact_mod_cast hmin q hq hxq)) _
      _ < 1 := by
          have hsq : Real.sqrt (q : ℝ) < Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity)]
            exact hgoal
          linarith
  · -- Cramér's window
    push_neg at hbc
    have hnat : 189 ≤ OMA.S_oeis_a252477.pr n := by
      by_contra h
      push_neg at h
      have h' : OMA.S_oeis_a252477.pr n ≤ 188 := by omega
      have hle : (OMA.S_oeis_a252477.pr n : ℝ) ≤ 188 := by exact_mod_cast h'
      linarith
    have hx189 : (189 : ℝ) ≤ (OMA.S_oeis_a252477.pr n : ℝ) := by exact_mod_cast hnat
    obtain ⟨q, hq, hxq, hqle⟩ :=
      hcram (OMA.S_oeis_a252477.pr n : ℝ) (by linarith)
    -- the analytic core: (log x)² < 2√x + 1 for x ≥ 189
    have hkey : (Real.log (OMA.S_oeis_a252477.pr n : ℝ)) ^ 2
        < 2 * Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) + 1 := by
      set X := (OMA.S_oeis_a252477.pr n : ℝ) with hXdef
      have hX : (189 : ℝ) ≤ X := hx189
      have hX0 : 0 < X := by linarith
      set s := Real.sqrt (Real.sqrt X) with hsdef
      have hs0 : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hX0)
      have hlogs : Real.log s = Real.log X / 4 := by
        rw [hsdef, Real.log_sqrt (Real.sqrt_nonneg X), Real.log_sqrt (le_of_lt hX0)]
        ring
      have hlb : (37 / 10 : ℝ) ≤ s := by
        have e1 : Real.sqrt ((137 / 10 : ℝ) ^ 2) = 137 / 10 := Real.sqrt_sq (by norm_num)
        have e2 : Real.sqrt ((37 / 10 : ℝ) ^ 2) = 37 / 10 := Real.sqrt_sq (by norm_num)
        calc (37 / 10 : ℝ) = Real.sqrt ((37 / 10) ^ 2) := e2.symm
          _ ≤ Real.sqrt (137 / 10) := Real.sqrt_le_sqrt (by norm_num)
          _ ≤ Real.sqrt (Real.sqrt 188) := Real.sqrt_le_sqrt (by
            rw [← e1]; exact Real.sqrt_le_sqrt (by norm_num))
          _ ≤ Real.sqrt (Real.sqrt X) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
          _ = s := hsdef.symm
      have hup : Real.log s < s / 4 + 2 / 5 := by
        have hdiv : Real.log (s / 4) = Real.log s - Real.log 4 :=
          Real.log_div (ne_of_gt hs0) (by norm_num)
        have hle1 : Real.log (s / 4) ≤ s / 4 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hlog4 : Real.log 4 < 7 / 5 := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [h4]; linarith [Real.log_two_lt_d9]
        linarith
      have hlogpos : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hlb])
      calc (Real.log X) ^ 2 = (4 * Real.log s) ^ 2 := by rw [hlogs]; ring
        _ = 16 * (Real.log s) ^ 2 := by ring
        _ < 16 * (s / 4 + 2 / 5) ^ 2 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hup hlogpos (by norm_num)) (by norm_num)
        _ = (s + 8 / 5) ^ 2 := by ring
        _ ≤ 2 * s ^ 2 + 1 := by nlinarith [sq_nonneg (s - 37 / 10), hlb]
        _ = 2 * Real.sqrt X + 1 := by
            rw [hsdef, Real.sq_sqrt (Real.sqrt_nonneg X)]
    have hgoal : (q : ℝ) < (Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) + 1) ^ 2 := by
      have hxsq : Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) ^ 2
          = (OMA.S_oeis_a252477.pr n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [hkey, hqle, hxsq, Real.sqrt_nonneg (OMA.S_oeis_a252477.pr n : ℝ)]
    calc Real.sqrt (OMA.S_oeis_a252477.pr (n + 1) : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ)
        = Real.sqrt (Nat.nth Nat.Prime n : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) := by
          rw [hpr1]
      _ ≤ Real.sqrt (q : ℝ) - Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) :=
          sub_le_sub_right (Real.sqrt_le_sqrt (by exact_mod_cast (hmin q hq (by exact_mod_cast hxq)))) _
      _ < 1 := by
          have hsq : Real.sqrt (q : ℝ) < Real.sqrt (OMA.S_oeis_a252477.pr n : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity)]
            exact hgoal
          linarith

end OMA.R_oeis_a252477_R1_H2_R1