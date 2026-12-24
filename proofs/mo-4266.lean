import OMAStatements.S_mo_4266
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_4266.main := by
  intro u s R A C n hn hs sn ha hc init step low high
  have even (k : ℕ) (hk : k ≤ 2*n) :
      |u (2*k) - 2*k*R| ≤ (k:ℝ)*A := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      have h := abs_le.mp (ih (Nat.le_of_succ_le hk))
      have h' := abs_le.mp (step k hk)
      rw [Nat.cast_succ]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have a := abs_le.mp (even n (by omega))
  have b := abs_le.mp (even (2*n) le_rfl)
  rw [Nat.cast_mul, Nat.cast_ofNat, show (2:ℝ)*(2*n) = 4*n by ring] at b
  have na := mul_nonneg hn.le ha
  have n2 : 0 < (2:ℝ)*n := by linarith
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ n2
    have d := mul_le_mul_of_nonneg_left a.1 (show (0:ℝ) ≤ 4*n-s by linarith)
    have e := mul_le_mul_of_nonneg_left b.2 (sub_nonneg.mpr sn)
    linarith [mul_nonneg hs na, mul_nonneg hs hc]
  · apply le_of_mul_le_mul_left _ n2
    have d := mul_le_mul_of_nonneg_left a.2 hs
    linarith [mul_nonneg (sub_nonneg.mpr sn) na,
      mul_nonneg hn.le na, mul_nonneg hn.le hc]
