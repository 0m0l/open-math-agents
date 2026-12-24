import OMAStatements.S_mo_172713
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_172713 Set MeasureTheory
namespace Proof_S_mo_172713
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ} {u w : ℕ → P → E} {A : ℕ → P → E →L[ℝ] E} {i : ℕ}

private lemma curvature_eq (h : Sweep N u w A) (hi : i < N) (z : P) (v : E) :
    curvature (A i) z v = (fderiv ℝ (A i) z (0,1)) v := by
  have ha := (h.cA i hi).differentiable one_ne_zero z
  have h₁ : Ds (A i) (fun _ => v) = fun p => A i p v := by
    funext p
    simp [Ds]
  have h₂ : Dt (fun _ => v) = fun _ => (0:E) := by
    funext p
    simp [Dt]
  rw [curvature, h₁, h₂]
  unfold Dt Ds
  rw [fderiv_clm_apply ha (differentiableAt_const v)]
  simp

private lemma dt_remaining [CompleteSpace E] (h : Sweep N u w A) (hi : i < N) (z : P) :
    Dt (remaining N u i) z = -u i z := by
  rcases z with ⟨s,t⟩
  have hc : Continuous (fun r => u i (s,r)) :=
    (h.cu i hi).continuous.comp (continuous_const.prodMk continuous_id)
  have hf := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t 1)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd : HasDerivAt (fun r => (s,r)) ((0,1) : P) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  have hg := ((h.cr i hi).differentiable one_ne_zero (s,t)).hasFDerivAt.comp_hasDerivAt t hd
  exact hg.unique (hf.add_const (∑ j ∈ Finset.Ico (i+1) N, edge (u j) s))

private noncomputable def flux (N : ℕ) (u w : ℕ → P → E)
    (A : ℕ → P → E →L[ℝ] E) (i : ℕ) (z : P) :=
  w i z + A i z (remaining N u i z)

private lemma fluxSmooth (h : Sweep N u w A) (hi : i < N) :
    ContDiff ℝ 1 (flux N u w A i) :=
  (h.cw i hi).add ((h.cA i hi).clm_apply (h.cr i hi))

private lemma divergence [CompleteSpace E] (h : Sweep N u w A) (hi : i < N) (z : P) (hz : z ∈ square) :
    fderiv ℝ (-u i) z (1,0) + fderiv ℝ (flux N u w A i) z (0,1) =
      curvature (A i) z (remaining N u i z) := by
  have hw := (h.cw i hi).differentiable one_ne_zero z
  have ha := (h.cA i hi).differentiable one_ne_zero z
  have hr := (h.cr i hi).differentiable one_ne_zero z
  have dt := dt_remaining h hi z
  have tor := (h.torsion i hi z hz).symm
  unfold Dt at dt tor
  unfold Ds at tor
  unfold flux
  rw [curvature_eq h hi, fderiv_neg, fderiv_fun_add hw (ha.clm_apply hr), fderiv_clm_apply ha hr]
  simp only [neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, dt, tor, map_neg]
  abel

private noncomputable def side (N : ℕ) (u w : ℕ → P → E)
    (A : ℕ → P → E →L[ℝ] E) (i : ℕ) (t : ℝ) :=
  ∫ s in (0:ℝ)..1, flux N u w A i (s,t)

private lemma strip [CompleteSpace E] (h : Sweep N u w A) (hi : i < N) :
    (∫ z in square, curvature (A i) z (remaining N u i z)) =
      side N u w A i 1 - side N u w A i 0 - edge (u i) 1 + edge (u i) 0 := by
  have hu := (h.cu i hi).neg
  have hg := fluxSmooth h hi
  have integ : Continuous (fun z => fderiv ℝ (-u i) z (1,0) +
      fderiv ℝ (flux N u w A i) z (0,1)) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  rw [← setIntegral_congr_fun (show MeasurableSet square from measurableSet_Icc)
    (show EqOn (fun z => fderiv ℝ (-u i) z (1,0) + fderiv ℝ (flux N u w A i) z (0,1))
      (fun z => curvature (A i) z (remaining N u i z)) square from fun z hz => divergence h hi z hz)]
  unfold square
  refine (integral_divergence_prod_Icc_of_hasFDerivAt_of_le (-u i) (flux N u w A i)
    _ _ (0,0) (1,1) (by constructor <;> norm_num) hu.continuous.continuousOn
    hg.continuous.continuousOn (fun z _ => (hu.differentiable one_ne_zero z).hasFDerivAt)
    (fun z _ => (hg.differentiable one_ne_zero z).hasFDerivAt) integ.continuousOn.integrableOn_Icc).trans ?_
  simp only [side, edge, Pi.neg_apply, intervalIntegral.integral_neg,
    sub_eq_add_neg, neg_neg]

private lemma seam (h : Sweep N u w A) (hi : i+1 < N) :
    side N u w A i 1 = side N u w A (i+1) 0 := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨hw,ha⟩ := h.join i hi s hs
  have hr : remaining N u i (s,1) = remaining N u (i+1) (s,0) := by
    simp only [remaining, intervalIntegral.integral_same, zero_add]
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    rfl
  change flux N u w A i (s,1) = flux N u w A (i+1) (s,0)
  rw [flux, flux, hw, ha, hr]

private lemma sweep [CompleteSpace E] (h : Sweep N u w A) :
    development N u 1 = development N u 0 - surface N u A := by
  let B : ℕ → E := fun j => if j < N then side N u w A j 0 else 0
  have h0 : B 0 = 0 := by
    by_cases hn : 0 < N
    · simp only [B, if_pos hn, side]
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simp [flux, (h.initial s hs).1, (h.initial s hs).2]
    · simp [B, hn]
  have hN : B N = 0 := by simp [B]
  have top (j : ℕ) (hj : j < N) : side N u w A j 1 = B (j+1) := by
    by_cases hn : j+1 < N
    · simpa only [B, if_pos hn] using seam h hn
    · have he : j+1 = N := by omega
      simp only [B, if_neg hn, side]
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simp [flux, remaining, h.final j he s hs, he]
  have eq : surface N u A = ∑ j ∈ Finset.range N,
      (B (j+1) - B j - edge (u j) 1 + edge (u j) 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [strip h hj', top j hj', show B j = side N u w A j 0 from if_pos hj']
  unfold development
  rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub, h0, hN]
  abel

end Proof_S_mo_172713
open Proof_S_mo_172713

theorem OMA.solution : type_of% @OMA.S_mo_172713.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ N ℓ X h
    rw [← real_inner_self_eq_norm_sq, polygon, sum_inner, sq (∑ i ∈ Finset.range N, ℓ i),
      Finset.sum_mul]
    simp_rw [inner_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
      h i (Finset.mem_range.mp hi), h j (Finset.mem_range.mp hj)]
    ring
  · intro V _ _ _ N ℓ X u w A h hu
    have he : polygon N ℓ X = development N u 1 := by
      symm
      apply Finset.sum_congr rfl
      intro i hi
      unfold edge
      have hc := intervalIntegral.integral_congr (μ := volume) (a := (0:ℝ)) (b := 1)
        (f := fun t => u i (1,t)) (g := fun _ => ℓ i • X i)
        (by rw [uIcc_of_le zero_le_one]; exact fun t ht => hu i (Finset.mem_range.mp hi) t ht)
      rw [hc]
      simp
    have hv := he.trans (sweep h)
    refine ⟨hv, fun h0 => ?_⟩
    have hz : development N u 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      unfold edge
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le zero_le_one]
      exact fun t ht => h0 i (Finset.mem_range.mp hi) t ht
    rw [hv, hz, zero_sub, norm_neg]
  · have he : polygon 3 (fun _ => 1/3) (fun _ => (1:ℝ)) = 1 := by
      norm_num [polygon, Finset.sum_range_succ]
    exact ⟨he.symm ▸ AddCircle.coe_period (1:ℝ), he⟩

