import OMAReductions.R_oeis_a014015_R1

-- Reduction oeis-a014015.R1.H1.R1 of step oeis-a014015.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a014015_R1_H1_R1

open OMA.S_oeis_a014015

private theorem normalized_log_growth (u : ℕ → ℕ) (N : ℕ) (B : ℝ)
    (hbase : Real.log (u N) + (N+1 : ℕ) ≤ B * 2^N)
    (hg : ∀ n, N ≤ n → 0 < u (n+1) ∧ u (n+1) ≤ 2^n * (u n)^2) :
    ∀ n, N ≤ n → Real.log (u n) + (n+1 : ℕ) ≤ B * 2^n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    obtain ⟨hp, hu⟩ := hg n hn
    have hnz : u n ≠ 0 := by intro hz; simp [hz] at hu; omega
    have hr : (u (n+1) : ℝ) ≤ (2 : ℝ)^n * (u n : ℝ)^2 := by exact_mod_cast hu
    have hp' : (0 : ℝ) < u (n+1) := by exact_mod_cast hp
    have h := Real.log_le_log hp' hr
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (by exact_mod_cast hnz)), Real.log_pow, Real.log_pow] at h
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have hc : (n : ℝ) * Real.log 2 ≤ n := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 1 - Real.log 2 by linarith)]
    push_cast at ih h ⊢
    rw [pow_succ]
    linarith

private theorem floor_successor_of_gap (x : ℝ) (a n : ℕ) (ha : 1 ≤ a)
    (hx : (a : ℝ) ≤ x) (hx' : x < a + 1) (hgap : 2 ≤ (2 : ℝ)^n * (x-a)) :
    0 < ⌊1 / (1 / (a : ℝ) - 1/x)⌋₊ ∧
      ⌊1 / (1 / (a : ℝ) - 1/x)⌋₊ ≤ 2^n * a^2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha₀ : (0 : ℝ) < a := by linarith
  have hx₀ : 0 < x := by linarith
  have hθ : 0 < x - a := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2^n by positivity) h
    linarith
  have form : 1 / (1 / (a : ℝ) - 1/x) = (a*x)/(x-a) := by
    field_simp
  rw [form]
  constructor
  · apply Nat.floor_pos.mpr
    apply (le_div_iff₀ hθ).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hx₀.le]
  · apply Nat.floor_le_of_le
    push_cast
    apply (div_le_iff₀ hθ).mpr
    have h₁ := mul_le_mul_of_nonneg_left (show x ≤ 2*a by linarith) ha₀.le
    have h₂ := mul_le_mul_of_nonneg_left hgap (sq_nonneg (a : ℝ))
    nlinarith only [h₁, h₂]

private theorem positive_tail (n : ℕ) (hn : 20 ≤ n) : 0 < a n := by
  have h : (0.97486 : ℝ) < Real.log (a n) / 2^n := A014015.eventual_lower n (by omega)
  by_contra! hz
  have : a n = 0 := by omega
  norm_num [this] at h

/-- A finite power-of-two upper bound at the single checkpoint. -/
def H1 : Prop := a 20 ≤ 2^1474759

/-- The reciprocal remainder avoids an exponentially small interval above its floor. -/
def H2 : Prop := ∀ n : ℕ, 20 ≤ n → 2 ≤ (2 : ℝ)^n * (1 / r n - a n)

theorem uniform_upper (hb : H1) (hg : H2) (n : ℕ) :
    Real.log (a n) / 2^n ≤ (0.97489 : ℝ) := by
  have ha : (0 : ℝ) < a 20 := by exact_mod_cast positive_tail 20 le_rfl
  have hb' : (a 20 : ℝ) ≤ (2 : ℝ)^1474759 := by exact_mod_cast (show a 20 ≤ 2^1474759 from hb)
  have hlog := Real.log_le_log ha hb'
  rw [Real.log_pow] at hlog
  have hbase : Real.log (a 20) + ((20+1 : ℕ) : ℝ) ≤ (0.97489 : ℝ) * 2^20 := by
    norm_num only [Nat.cast_ofNat] at hlog ⊢
    linarith only [hlog, Real.log_two_lt_d9.le]
  by_cases hn : 20 ≤ n
  · have hstep (m : ℕ) (hm : 20 ≤ m) : 0 < a (m+1) ∧ a (m+1) ≤ 2^m * (a m)^2 := by
      have hm' := positive_tail m hm
      have hx₁ : (1 : ℝ) ≤ 1 / r m := (Nat.one_le_floor_iff _).mp hm'
      have hx : (a m : ℝ) ≤ 1 / r m := Nat.floor_le (by linarith)
      have res := floor_successor_of_gap (1 / r m) (a m) m hm' hx (Nat.lt_floor_add_one _) (hg m hm)
      change 0 < ⌊1 / (1 / (a m : ℝ) - r m)⌋₊ ∧ ⌊1 / (1 / (a m : ℝ) - r m)⌋₊ ≤ 2^m * (a m)^2
      simpa only [one_div, inv_inv] using res
    have hi := normalized_log_growth a 20 0.97489 hbase hstep n hn
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hi, Nat.cast_nonneg (α := ℝ) (n+1)]
  · have hmono : Real.log (a n) / 2^n ≤ Real.log (a 20) / 2^20 := A014015.normalLog_mono (by omega : n ≤ 20)
    refine hmono.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [hbase, Nat.cast_nonneg (α := ℝ) (20+1)]

theorem main : H1 → H2 → OMA.R_oeis_a014015_R1.H1 := by
  intro h₁ h₂ n
  exact (uniform_upper h₁ h₂ n).trans (by norm_num)

end OMA.R_oeis_a014015_R1_H1_R1
