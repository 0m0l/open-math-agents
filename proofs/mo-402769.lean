import OMAStatements.S_mo_402769
import Mathlib

namespace OMA_H_C

lemma powerSmall {z : ℂ} (hz : ‖z‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖z ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz hn.ne'

lemma logBound {w : ℂ} (hw : ‖w‖ < 1) :
    |Real.log ‖1 - w‖| ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖ := by
  calc
    _ ≤ ‖Complex.log (1 - w)‖ := by
      rw [← Complex.log_re]
      exact Complex.abs_re_le_norm _
    _ ≤ _ := by
      simpa [sub_eq_add_neg] using Complex.norm_log_one_add_le (z := -w) (by simpa)

lemma rowBound {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    |Real.log ‖1 - z ^ (m + 2)‖| ≤
      (1 + (1 - ‖z‖)⁻¹ / 2) * ‖z‖ ^ (m + 2) := by
  have hs := powerSmall hz (n := m + 2) (by omega)
  have hp : ‖z ^ (m + 2)‖ ≤ ‖z‖ := by
    rw [norm_pow]
    simpa only [pow_one] using (pow_le_pow_of_le_one (norm_nonneg z) hz.le (m := 1) (n := m + 2) (by omega))
  have hi : (1 - ‖z ^ (m + 2)‖)⁻¹ ≤ (1 - ‖z‖)⁻¹ :=
    inv_le_inv₀ (sub_pos.mpr hs) (sub_pos.mpr hz) |>.mpr (by linarith)
  calc
    _ ≤ ‖z ^ (m + 2)‖ ^ 2 * (1 - ‖z ^ (m + 2)‖)⁻¹ / 2 + ‖z ^ (m + 2)‖ :=
      logBound hs
    _ ≤ ‖z ^ (m + 2)‖ * (1 - ‖z‖)⁻¹ / 2 + ‖z ^ (m + 2)‖ := by
      gcongr
      simpa only [pow_one] using (pow_le_pow_of_le_one (norm_nonneg (z ^ (m + 2))) hs.le (m := 1) (n := 2) (by decide))
    _ = _ := by rw [norm_pow]; ring

set_option maxHeartbeats 1500000 in
lemma traceSeries {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' m : ℕ, -Real.log ‖1 - z ^ (m + 2)‖) =
    ∑' k : ℕ, (z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - z ^ (k + 1)))).re := by
  let f : ℕ × ℕ → ℝ := fun p =>
    ((z ^ (p.1 + 2)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℂ)).re
  have hg := summable_geometric_of_norm_lt_one (x := ‖z‖) (by simpa using hz)
  have hg2 : Summable (fun m : ℕ => ‖z‖ ^ (m + 2)) := by
    simpa [pow_add] using hg.mul_right (‖z‖ ^ 2)
  have hb : Summable (fun p : ℕ × ℕ => ‖z‖ ^ (p.1 + 2) * ‖z‖ ^ p.2) :=
    summable_mul_of_summable_norm (f := fun m : ℕ => ‖z‖ ^ (m + 2)) (g := fun k : ℕ => ‖z‖ ^ k)
      (by simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _) ] using hg2)
      (by simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _) ] using hg)
  have hf : Summable f := hb.of_norm_bounded fun ⟨m, k⟩ => by
    dsimp [f]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, norm_pow, norm_pow, ← pow_mul, ← pow_add]
    have hd : 1 ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast (show 1 ≤ k + 1 by omega)
    refine (div_le_self (pow_nonneg (norm_nonneg _) _) hd).trans ?_
    apply pow_le_pow_of_le_one (norm_nonneg _) hz.le
    rw [Nat.mul_succ]
    have hk : k ≤ (m + 2) * k := by
      simpa using Nat.mul_le_mul_right k (show 1 ≤ m + 2 by omega)
    omega
  have hr (m : ℕ) : (∑' k, f (m,k)) = -Real.log ‖1 - z ^ (m + 2)‖ := by
    have h := (Complex.hasSum_taylorSeries_neg_log' (powerSmall hz (n := m + 2) (by omega))).map
      Complex.reCLM Complex.reCLM.continuous
    simpa [f, Complex.log_re, Nat.cast_add] using h.tsum_eq
  have hc (k : ℕ) : (∑' m, f (m,k)) =
      (z ^ (2 * (k + 1)) / (((k + 1 : ℕ) : ℂ) * (1 - z ^ (k + 1)))).re := by
    have h := ((hasSum_geometric_of_norm_lt_one (powerSmall hz (n := k + 1) (by omega))).mul_left
      (z ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ))).map Complex.reCLM Complex.reCLM.continuous
    refine Eq.trans (tsum_congr fun m => ?_) (h.tsum_eq.trans ?_)
    · change ((z ^ (m + 2)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re =
        ((z ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ)) * (z ^ (k + 1)) ^ m).re
      congr 1
      simp only [← pow_mul, Nat.add_mul, pow_add, Nat.mul_comm m (k + 1)]
      ring
    · change ((z ^ (2 * (k + 1)) / ((k + 1 : ℕ) : ℂ)) * (1 - z ^ (k + 1))⁻¹).re = _
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm (((k + 1 : ℕ) : ℂ)⁻¹)]
  calc
    _ = ∑' m, ∑' k, f (m,k) := tsum_congr fun m => (hr m).symm
    _ = ∑' k, ∑' m, f (m,k) := (hf.tsum_comm (f := fun m k => f (m,k))).symm
    _ = _ := tsum_congr hc

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_402769.main := by
  classical
  intro P q hq hq2
  let a : P → ℕ → ℝ := fun p m => |Real.log ‖1 - q p ^ (m + 2)‖|
  have g (p : P) : HasSum (fun m : ℕ => ‖q p‖ ^ (m + 2))
      (‖q p‖ ^ 2 * (1 - ‖q p‖)⁻¹) := by
    simpa [pow_add, mul_comm] using
      (hasSum_geometric_of_norm_lt_one (ξ := ‖q p‖) (by simpa using hq p)).mul_left (‖q p‖ ^ 2)
  have row (p : P) : Summable (a p) := by
    refine ((g p).summable.mul_left (1 + (1 - ‖q p‖)⁻¹ / 2)).of_norm_bounded ?_
    intro m
    simpa [a, Real.norm_eq_abs] using OMA_H_C.rowBound (hq p) m
  have small : ∀ᶠ p in Filter.cofinite, ‖q p‖ ≤ 1 / 2 := by
    filter_upwards [hq2.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with p hp
    nlinarith [norm_nonneg (q p)]
  have all : Summable (fun p : P × ℕ => a p.1 p.2) := by
    refine (summable_prod_of_nonneg (fun p => abs_nonneg _)).mpr ⟨row, ?_⟩
    refine (hq2.mul_left 4).of_norm_bounded_eventually ?_
    filter_upwards [small] with p hp
    have hi : (1 - ‖q p‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr (hq p))]
      linarith
    have he := ((g p).mul_left 2)
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
    calc
      _ ≤ 2 * (‖q p‖ ^ 2 * (1 - ‖q p‖)⁻¹) := by
        refine hasSum_le (fun m => (OMA_H_C.rowBound (hq p) m).trans ?_) (row p).hasSum he
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) _)
      _ ≤ 4 * ‖q p‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖q p‖)]
  let b : P → ℕ → ℝ := fun p m => -Real.log ‖1 - q p ^ (m + 2)‖
  have sb : Summable (fun p : P × ℕ => b p.1 p.2) :=
    all.of_norm_bounded fun p => by simp [a, b, Real.norm_eq_abs]
  have prodRow (p : P) : HasProd (fun m : ℕ => ‖1 - q p ^ (m + 2)‖⁻¹)
      (Real.exp (∑' m, b p m)) := by
    convert (sb.prod_factor p).hasSum.rexp using 1
    funext m
    change _ = Real.exp (-Real.log ‖1 - q p ^ (m + 2)‖)
    rw [Real.exp_neg, Real.exp_log]
    apply norm_pos_iff.mpr
    intro h
    have hh := OMA_H_C.powerSmall (hq p) (n := m + 2) (by omega)
    rw [← sub_eq_zero.mp h, norm_one] at hh
    exact (lt_irrefl _ hh)
  refine ⟨fun p => ⟨row p, (prodRow p).multipliable, OMA_H_C.traceSeries (hq p)⟩, all, ?_⟩
  have h : HasProd (fun p : P => ∏' m, ‖1 - q p ^ (m + 2)‖⁻¹)
      (Real.exp (∑' p, ∑' m, b p m)) := by
    convert sb.prod.hasSum.rexp using 1
    funext p
    exact (prodRow p).tprod_eq
  exact h.tprod_eq.symm
