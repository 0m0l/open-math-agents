import OMAStatements.S_mo_513038
import Mathlib

namespace OMA.S_mo_513038

open Polynomial Real Filter Topology

private theorem hermite (a b : ℝ) (hab : a ≠ b) (m n : ℕ) (P Q : ℝ[X]) :
    ∃! H : ℝ[X], H.degree < ↑(m+n) ∧ (X-C a)^m ∣ H-P ∧ (X-C b)^n ∣ H-Q := by
  let A : ℝ[X] := (X-C a)^m
  let B : ℝ[X] := (X-C b)^n
  have co : IsCoprime A B := (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  obtain ⟨u, v, huv⟩ := co
  let R := P + u*A*(Q-P)
  have ha : A ∣ R-P := ⟨u*(Q-P), by dsimp [R]; ring⟩
  have hb : B ∣ R-Q := by
    refine ⟨v*(P-Q), ?_⟩
    dsimp [R]
    linear_combination (Q-P)*huv
  let H := R %ₘ (A*B)
  have mon : (A*B).Monic := ((monic_X_sub_C a).pow _).mul ((monic_X_sub_C b).pow _)
  have deg : (A*B).degree = ↑(m+n) := by simp [A, B, degree_mul, degree_pow]
  have hmod : A*B ∣ H-R := dvd_modByMonic_sub R _
  have hA : A ∣ H-P := by
    convert dvd_add ((dvd_mul_right A B).trans hmod) ha using 1; ring
  have hB : B ∣ H-Q := by
    convert dvd_add ((dvd_mul_left B A).trans hmod) hb using 1; ring
  have hdeg : H.degree < (A*B).degree := degree_modByMonic_lt R mon
  refine ⟨H, ⟨deg ▸ hdeg, hA, hB⟩, ?_⟩
  rintro J ⟨hj, ja, jb⟩
  have jA : A ∣ J-H := by convert dvd_sub ja hA using 1; ring
  have jB : B ∣ J-H := by convert dvd_sub jb hB using 1; ring
  by_contra h
  have big := degree_le_of_dvd ((show IsCoprime A B from ⟨u,v,huv⟩).mul_dvd jA jB) (sub_ne_zero.mpr h)
  have small := (degree_sub_le J H).trans_lt (max_lt (hj.trans_eq deg.symm) hdeg)
  exact small.not_ge big

private theorem fit (L V D A e : ℝ) (hne : L ≠ V) :
    (powerModel L A e 1 = V ∧ HasDerivAt (powerModel L A e) D 1 ↔
     A = L-V ∧ e = -D/(L-V)) := by
  have hd : HasDerivAt (powerModel L A e) (-(A*e)) 1 := by
    have hr := Real.hasDerivAt_rpow_const (x := 1) (p := e) (Or.inl one_ne_zero)
    unfold powerModel
    convert (hr.const_mul A).const_sub L using 1 <;> first | rfl | simp
  have eqv : powerModel L A e 1 = L-A := by simp [powerModel]
  rw [eqv]
  constructor
  · rintro ⟨hv, hder⟩
    have hh := hder.unique hd
    refine ⟨by linarith, (eq_div_iff (sub_ne_zero.mpr hne)).mpr ?_⟩
    rw [show L-V = A by linarith]
    linarith only [hh, mul_comm e A]
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by convert hd using 1; field_simp⟩

private theorem agm_at_one : agmOne 1 = 1 := by simp [agmOne]

private theorem agm_tangent (x : ℝ) (hx : 0 ≤ x) :
    |agmOne x - (1+x)/2| ≤ (x-1)^2 := by
  have low : sqrt x ≤ agmOne x := by
    have h := NNReal.agmSequences_fst_le_agm (x := 1) (y := x.toNNReal) 0
    simpa [agmOne, Real.coe_sqrt, Real.coe_toNNReal x hx] using (NNReal.coe_le_coe.mpr h)
  have high : agmOne x ≤ (1+x)/2 := by
    have h := NNReal.agm_le_agmSequences_snd (x := 1) (y := x.toNNReal) 0
    simpa [agmOne, Real.coe_toNNReal x hx] using (NNReal.coe_le_coe.mpr h)
  have root := Real.sq_sqrt hx
  have gap : (sqrt x - 1)^2 ≤ (x-1)^2 := calc
    _ ≤ (sqrt x-1)^2 * (sqrt x+1)^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sqrt_nonneg x])
    _ = (x-1)^2 := by rw [← mul_pow]; congr 1; nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr high)]
  nlinarith [sq_nonneg (sqrt x-1)]

private theorem agm_derivative : HasDerivAt agmOne (1/2) 1 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun x : ℝ => |x-1|) (𝓝[≠] (1:ℝ)) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := (1:ℝ)))).abs.continuousAt (x := (1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hzero
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hpos
  have hne : x-1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
  rw [Real.norm_eq_abs, slope_def_field, agm_at_one]
  have he : (agmOne x - 1)/(x-1) - 1/2 = (agmOne x - (1+x)/2)/(x-1) := by
    field_simp; ring
  rw [he, abs_div, div_le_iff₀ (abs_pos.mpr hne), ← sq, sq_abs]
  exact agm_tangent x hpos.le

private theorem log_four : log 4 = 2*log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num

private theorem normalized_value : normalized 1 = 4*log 2 := by
  simp [normalized, agm_at_one, log_four]; ring

private theorem normalized_derivative : HasDerivAt normalized (2*log 2-2) 1 := by
  have dl := ((Real.hasDerivAt_log (x := 1) one_ne_zero).const_sub (log 4)).const_mul 2
  have h := dl.mul agm_derivative
  have target : HasDerivAt (fun x : ℝ => 2*(log 4-log x)*agmOne x) (2*log 2-2) 1 := by
    convert h using 1 <;> first | rfl | (norm_num [agm_at_one, log_four]; ring)
  apply target.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (show (1:ℝ) ≠ 0 by norm_num)] with x hx
  simp [normalized, hx, Real.log_div (by norm_num : (4:ℝ) ≠ 0) hx]

end OMA.S_mo_513038

open OMA.S_mo_513038 Real in
theorem OMA.solution : type_of% @OMA.S_mo_513038.main := by
  refine ⟨hermite, fit, normalized_value, normalized_derivative, ?_⟩
  have gap : 0 < π-4*log 2 := by linarith [Real.pi_gt_three, Real.log_two_lt_d9]
  have ep : 0 < exponent := div_pos (by linarith [Real.log_two_lt_d9]) gap
  have h := (fit π (4*log 2) (2*log 2-2) (π-4*log 2) exponent (by linarith)).mpr
    ⟨rfl, by unfold exponent; ring⟩
  exact ⟨by simp [powerModel, normalized, Real.zero_rpow ep.ne'], h.1.trans normalized_value.symm, h.2⟩
