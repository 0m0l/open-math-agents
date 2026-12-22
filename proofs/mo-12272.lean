import OMAStatements.S_mo_12272
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

theorem OMA.solution : type_of% @OMA.S_mo_12272.main := by
  intro d hd t
  have hesc : ∀ z : ℂ, max 2 ‖t‖ < ‖z‖ →
      Filter.Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ d + t)^[n] z‖)
        Filter.atTop Filter.atTop := by
    intro z hz
    set R := ‖z‖
    have hR2 : 2 < R := lt_of_le_of_lt (le_max_left 2 ‖t‖) hz
    have hRt : ‖t‖ < R := lt_of_le_of_lt (le_max_right 2 ‖t‖) hz
    set c := R - 1
    have hc1 : 1 < c := by linarith
    have hRpos : 0 < R := by linarith
    have hstep : ∀ w : ℂ, R ≤ ‖w‖ → c * ‖w‖ ≤ ‖w ^ d + t‖ := by
      intro w hw
      have htri : ‖w ^ d‖ - ‖t‖ ≤ ‖w ^ d + t‖ := by
        have h1 := norm_add_le (w ^ d + t) (-t)
        simp only [add_neg_cancel_right, norm_neg] at h1
        linarith
      have hpow_ge : ‖w‖ * R ≤ ‖w ^ d‖ := by
        rw [norm_pow]
        have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        have hw1 : 1 ≤ ‖w‖ := by linarith
        have hpow1 : R ≤ ‖w‖ ^ (d - 1) := by
          calc R ≤ ‖w‖ := hw
            _ = ‖w‖ ^ 1 := (pow_one _).symm
            _ ≤ ‖w‖ ^ (d - 1) := pow_le_pow_right₀ hw1 (by omega)
        calc ‖w‖ * R ≤ ‖w‖ * ‖w‖ ^ (d - 1) :=
              mul_le_mul_of_nonneg_left hpow1 (norm_nonneg w)
          _ = ‖w‖ ^ ((d - 1) + 1) := by rw [pow_succ']
          _ = ‖w‖ ^ d := by rw [← hd1]
      nlinarith
    have hbound : ∀ n : ℕ, c ^ n * R ≤ ‖(fun w : ℂ => w ^ d + t)^[n] z‖ := by
      intro n
      induction n with
      | zero => simp [R]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hc_pow : 1 ≤ c ^ n := one_le_pow₀ (by linarith)
        have hgeR : R ≤ ‖(fun w : ℂ => w ^ d + t)^[n] z‖ := by nlinarith
        have h1 := hstep _ hgeR
        calc c ^ (n + 1) * R = c * (c ^ n * R) := by rw [pow_succ']; ring
          _ ≤ c * ‖(fun w : ℂ => w ^ d + t)^[n] z‖ :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ‖(fun w : ℂ => w ^ d + t)^[n] z ^ d + t‖ := h1
    have htend : Filter.Tendsto (fun n : ℕ => c ^ n * R) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hRpos (tendsto_pow_atTop_atTop_of_one_lt hc1)
    exact Filter.tendsto_atTop_mono hbound htend
  refine ⟨hesc, fun ht => ?_⟩
  have hz2 : max 2 ‖t‖ < ‖(fun w : ℂ => w ^ d + t)^[2] 0‖ := by
    have h2eq : (fun w : ℂ => w ^ d + t)^[2] 0 = t ^ d + t := by
      simp [Function.iterate_succ_apply', zero_pow (by omega : d ≠ 0)]
    rw [h2eq]
    have htri : ‖t ^ d‖ - ‖t‖ ≤ ‖t ^ d + t‖ := by
      have h1 := norm_add_le (t ^ d + t) (-t)
      simp only [add_neg_cancel_right, norm_neg] at h1
      linarith
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    have ht1 : 1 ≤ ‖t‖ := by linarith
    have hpow : ‖t‖ * ‖t‖ ≤ ‖t ^ d‖ := by
      rw [norm_pow]
      have h1 : ‖t‖ ≤ ‖t‖ ^ (d - 1) := by
        calc ‖t‖ = ‖t‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖t‖ ^ (d - 1) := pow_le_pow_right₀ ht1 (by omega)
      calc ‖t‖ * ‖t‖ ≤ ‖t‖ * ‖t‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg t)
        _ = ‖t‖ ^ ((d - 1) + 1) := by rw [pow_succ']
        _ = ‖t‖ ^ d := by rw [← hd1]
    have hmax : max 2 ‖t‖ = ‖t‖ := max_eq_right (le_of_lt ht)
    rw [hmax]
    nlinarith
  have hshift := hesc ((fun w : ℂ => w ^ d + t)^[2] 0) hz2
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have heq : (fun n => ‖(fun w : ℂ => w ^ d + t)^[n + 2] 0‖) =
      (fun n => ‖(fun w : ℂ => w ^ d + t)^[n] ((fun w : ℂ => w ^ d + t)^[2] 0)‖) := by
    funext n
    rw [Function.iterate_add_apply]
  rw [heq]
  exact hshift
