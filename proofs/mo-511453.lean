import OMAStatements.S_mo_511453

open OMA.S_mo_511453
open Set Real
open scoped BigOperators

namespace OMA.P_mo_511453

lemma spos {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < sin (x/2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])

lemma cpos {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < cos (x/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩

lemma inv_eq (B x : ℝ) : lampertiInv B x = B / 2 * (1 - cos x) := by
  unfold lampertiInv
  rw [← show 2 * (x/2) = x by ring, cos_two_mul_eq_one_sub]
  ring

noncomputable abbrev p (B x : ℝ) := B / 2 * sin x
noncomputable abbrev q (B x : ℝ) := B / 2 * cos x

lemma dp (B x : ℝ) : HasDerivAt (p B) (q B x) x :=
  (Real.hasDerivAt_sin x).const_mul (B/2)

lemma di (B x : ℝ) : HasDerivAt (lampertiInv B) (p B x) x := by
  rw [show lampertiInv B = fun t => B/2*(1-cos t) from funext (inv_eq B)]
  have H : HasDerivAt (fun t : ℝ => B/2*(1-cos t)) (B/2*(0 - -sin x)) x :=
    ((hasDerivAt_const x (1:ℝ)).sub (Real.hasDerivAt_cos x)).const_mul (B/2)
  simpa only [zero_sub, neg_neg, p] using H

lemma p_eq (B x : ℝ) : p B x = B * sin (x/2) * cos (x/2) := by
  have H := sin_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at H
  dsimp [p]
  rw [H]
  ring

lemma sqrt_eq {B x : ℝ} (hB : 0 < B) (hx : x ∈ Ioo 0 π) :
    sqrt (lampertiInv B x * (B-lampertiInv B x)) = p B x := by
  rw [p_eq, lampertiInv]
  have h : B - B * sin (x/2)^2 = B * cos (x/2)^2 := by
    nlinarith [congrArg (fun t : ℝ => B*t) (sin_sq_add_cos_sq (x/2))]
  rw [h, ← sqrt_sq (show 0 ≤ B * sin (x/2) * cos (x/2) by
    exact (mul_pos (mul_pos hB (spos hx)) (cpos hx)).le)]
  congr 1
  ring

lemma drift_eq {T M B S x : ℝ} (hB : 0 < B) (hx : x ∈ Ioo 0 π) :
    lampertiDrift T M B S x * p B x + (1/2:ℝ)*S*S*q B x =
      T*(M-lampertiInv B x) := by
  rw [p_eq]
  have hc := cpos hx
  have hs := spos hx
  have htr := sin_sq_add_cos_sq (x/2)
  have hq : q B x = B/2*(cos (x/2)^2-sin (x/2)^2) := by
    have H := cos_two_mul' (x/2)
    rw [show 2*(x/2) = x by ring] at H
    simp only [q, H]
  rw [hq, lampertiDrift, fellerLow, fellerHigh, lampertiInv]
  calc
    _ = T*M*(cos (x/2)^2+sin (x/2)^2)-T*B*sin (x/2)^2 := by
      field_simp [hB.ne', hc.ne', hs.ne'] <;> ring
    _ = _ := by rw [add_comm (cos (x/2)^2), htr]; ring

lemma mapDeriv {d : ℕ} (B y : State d) :
    HasFDerivAt (lampertiMap B)
      (ContinuousLinearMap.pi (fun j => p (B j) (y j) •
        (ContinuousLinearMap.proj j : State d →L[ℝ] ℝ))) y :=
  hasFDerivAt_pi.mpr fun j => (di (B j) (y j)).comp_hasFDerivAt y (hasFDerivAt_apply j y)

lemma chain {d : ℕ} (B y : State d) (f : State d → ℝ) (i : Fin d)
    (hf : DifferentiableAt ℝ f (lampertiMap B y)) :
    partialD i (fun z => f (lampertiMap B z)) y =
      p (B i) (y i) * partialD i f (lampertiMap B y) := by
  have h := mapDeriv B y
  have hvec : (ContinuousLinearMap.pi (fun j => p (B j) (y j) •
      (ContinuousLinearMap.proj j : State d →L[ℝ] ℝ))) (stdBasis i) =
      p (B i) (y i) • stdBasis i := by
    ext j
    by_cases hj : j = i <;> simp [stdBasis, Pi.single_apply, hj, eq_comm]
  unfold partialD
  change fderiv ℝ (f ∘ lampertiMap B) y (stdBasis i) = _
  rw [(hf.hasFDerivAt.comp y h).fderiv, ContinuousLinearMap.comp_apply, hvec, map_smul]
  rfl

lemma second {d : ℕ} (B y : State d) (f : State d → ℝ) (i j : Fin d)
    (hf : ContDiff ℝ 2 f) :
    partialD2 i j (fun z => f (lampertiMap B z)) y =
      p (B j) (y j) * p (B i) (y i) * partialD2 i j f (lampertiMap B y) +
      (if i = j then q (B j) (y j) * partialD j f (lampertiMap B y) else 0) := by
  classical
  have hd := hf.differentiable (by norm_num)
  have hdj : Differentiable ℝ (partialD j f) := by
    apply (show ContDiff ℝ 1 (partialD j f) from
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
    norm_num
  have he : partialD j (fun z => f (lampertiMap B z)) =
      fun z => p (B j) (z j) * partialD j f (lampertiMap B z) :=
    funext fun z => chain B z f j (hd _)
  have hp := (dp (B j) (y j)).comp_hasFDerivAt (f := fun z : State d => z j) y (hasFDerivAt_apply (𝕜 := ℝ) j y)
  have hg := (hdj (lampertiMap B y)).hasFDerivAt.comp y (mapDeriv B y)
  have hchain := chain B y (partialD j f) i (hdj _)
  unfold partialD2
  rw [he]
  change fderiv ℝ ((p (B j) ∘ fun z : State d => z j) * (partialD j f ∘ lampertiMap B)) y (stdBasis i) = _
  rw [(hp.mul hg).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.proj_apply]
  change p (B j) (y j) * _ + _ = _
  have hh := congrArg (fun L : State d →L[ℝ] ℝ => L (stdBasis i)) hg.fderiv
  change fderiv ℝ (partialD j f ∘ lampertiMap B) y (stdBasis i) = _ at hchain
  rw [hh] at hchain
  rw [hchain]
  by_cases hij : i = j <;> simp [stdBasis, Pi.single_apply, hij, eq_comm] <;> ring

lemma generator {d : ℕ} (T M B S : State d) (ρ : Fin d → Fin d → ℝ)
    (f : State d → ℝ) (y : State d) (hB : ∀ i, 0 < B i)
    (hr : ∀ i, ρ i i = 1) (hy : ∀ i, y i ∈ Ioo 0 π) (hf : ContDiff ℝ 2 f) :
    wfGenerator T M B S ρ f (lampertiMap B y) =
      lampertiGenerator T M B S ρ (fun z => f (lampertiMap B z)) y := by
  classical
  unfold wfGenerator lampertiGenerator
  simp_rw [chain B _ f _ (hf.differentiable (by norm_num) _), second B y f _ _ hf]
  simp_rw [show ∀ i, sqrt (lampertiMap B y i * (B i-lampertiMap B y i)) =
    p (B i) (y i) from fun i => sqrt_eq (hB i) (hy i)]
  have hc : ∀ i j, ρ i j * S i * S j *
      (p (B j) (y j) * p (B i) (y i) * partialD2 i j f (lampertiMap B y) +
       (if i = j then q (B j) (y j) * partialD j f (lampertiMap B y) else 0)) =
      ρ i j * S i * S j * p (B i) (y i) * p (B j) (y j) * partialD2 i j f (lampertiMap B y) +
      (if i = j then S i * S i * q (B i) (y i) * partialD i f (lampertiMap B y) else 0) := by
    intro i j
    split_ifs with h
    · subst j; rw [hr]; ring
    · ring
  simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_add, ← add_assoc, add_comm _ (_ * _), add_assoc]
  have hd : ∀ i, T i * (M i-lampertiMap B y i) * partialD i f (lampertiMap B y) =
      lampertiDrift (T i) (M i) (B i) (S i) (y i) * (p (B i) (y i) * partialD i f (lampertiMap B y)) +
      (1/2:ℝ)*(S i*S i*q (B i) (y i)*partialD i f (lampertiMap B y)) := by
    intro i
    have h := drift_eq (T := T i) (M := M i) (S := S i) (hB i) (hy i)
    change _ * (_ - lampertiInv _ _) * _ = _
    rw [← h]; ring
  simp_rw [hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

noncomputable abbrev resol (a c h x : ℝ) := x - h*(a*(cos (x/2)/sin (x/2))-c*(sin (x/2)/cos (x/2)))

lemma dr {a c h x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (resol a c h) (1+h*(a/(2*sin (x/2)^2)+c/(2*cos (x/2)^2))) x := by
  have hs := (Real.hasDerivAt_sin (x/2)).comp x ((hasDerivAt_id x).div_const 2)
  have hc := (Real.hasDerivAt_cos (x/2)).comp x ((hasDerivAt_id x).div_const 2)
  have hd := (hasDerivAt_id x).sub (((hc.div hs (spos hx).ne').const_mul a).sub
    ((hs.div hc (cpos hx).ne').const_mul c) |>.const_mul h)
  change HasDerivAt (resol a c h) _ x at hd
  convert hd using 1
  simp only [Function.comp_apply, id_eq]
  have ht := sin_sq_add_cos_sq (x/2)
  have h1 : -sin (x/2)*(1/2)*sin (x/2)-cos (x/2)*(cos (x/2)*(1/2)) = -1/2 := by nlinarith
  have h2 : cos (x/2)*(1/2)*cos (x/2)-sin (x/2)*(-sin (x/2)*(1/2)) = 1/2 := by nlinarith
  rw [h1,h2]
  field_simp [(spos hx).ne', (cpos hx).ne'] <;> ring

lemma growth {a c h x z : ℝ} (ha : 0 < a) (hc : 0 < c) (hh : 0 < h)
    (hx : x ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) (hle : x ≤ z) :
    (1+h*(a+c)/2)*(z-x) ≤ resol a c h z - resol a c h x := by
  apply (convex_Ioo 0 π).mul_sub_le_image_sub_of_le_deriv
    (fun u hu => (dr hu).continuousAt.continuousWithinAt)
  · rw [interior_Ioo]
    exact fun u hu => (dr hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro u hu
    rw [(dr hu).deriv]
    have hs := spos hu
    have hc' := cpos hu
    have h1 : a/2 ≤ a/(2*sin (u/2)^2) := (le_div_iff₀ (by positivity)).2 (by
      nlinarith [mul_nonneg ha.le (sq_nonneg (cos (u/2))), congrArg (fun t : ℝ => a*t) (sin_sq_add_cos_sq (u/2))])
    have h2 : c/2 ≤ c/(2*cos (u/2)^2) := (le_div_iff₀ (by positivity)).2 (by
      nlinarith [mul_nonneg hc.le (sq_nonneg (sin (u/2))), congrArg (fun t : ℝ => c*t) (sin_sq_add_cos_sq (u/2))])
    nlinarith [mul_nonneg hh.le (sub_nonneg.mpr (add_le_add h1 h2))]
  exact hx
  exact hz
  exact hle

lemma contraction {a c h x z : ℝ} (ha : 0 < a) (hc : 0 < c) (hh : 0 < h)
    (hx : x ∈ Ioo 0 π) (hz : z ∈ Ioo 0 π) :
    |x-z| ≤ |resol a c h x-resol a c h z|/(1+h*(a+c)/2) := by
  apply (le_div_iff₀ (by positivity)).2
  rcases le_total x z with H|H
  · rw [abs_of_nonpos (sub_nonpos.mpr H), abs_sub_comm (resol a c h x)]
    have hg := growth ha hc hh hx hz H
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (show 0 ≤ 1+h*(a+c)/2 by positivity) (sub_nonneg.mpr H)])]
    linarith [show -(x-z)*(1+h*(a+c)/2) = (1+h*(a+c)/2)*(z-x) by ring]
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    have hg := growth ha hc hh hz hx H
    rw [abs_of_nonneg (by nlinarith [mul_nonneg (show 0 ≤ 1+h*(a+c)/2 by positivity) (sub_nonneg.mpr H)])]
    linarith [show (x-z)*(1+h*(a+c)/2) = (1+h*(a+c)/2)*(x-z) by ring]

lemma exists_resol {a c h r : ℝ} (ha : 0 < a) (hc : 0 < c) (hh : 0 < h) :
    ∃ x ∈ Ioo 0 π, resol a c h x = r := by
  let F := fun x : ℝ => (x-r)*sin (x/2)*cos (x/2) - h*a*cos (x/2)^2 + h*c*sin (x/2)^2
  have hf : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < 0 := by simp [F]; positivity
  have hπ : 0 < F π := by simp [F]; positivity
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc pi_pos.le hf.continuousOn
    (show 0 ∈ Icc (F 0) (F π) from ⟨h0.le,hπ.le⟩)
  have hx' : x ∈ Ioo 0 π := ⟨lt_of_le_of_ne hx.1 (by intro H; subst x; linarith),
    lt_of_le_of_ne hx.2 (by intro H; subst x; linarith)⟩
  refine ⟨x,hx',?_⟩
  dsimp [F] at he
  change x-h*(a*(cos (x/2)/sin (x/2))-c*(sin (x/2)/cos (x/2))) = r
  field_simp [(spos hx').ne', (cpos hx').ne']
  linear_combination he

end OMA.P_mo_511453

open OMA.P_mo_511453

theorem OMA.solution : type_of% @OMA.S_mo_511453.main := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun d T M B S ρ f y hB hr hy hf => generator T M B S ρ f y hB hr hy hf
  · intro d T M B S h r hh hB ha hc
    choose y hy he using fun i => exists_resol (r := r i) (ha i) (hc i) hh
    refine ⟨y, ⟨hy,he⟩, ?_⟩
    intro z hz
    funext i
    have H := contraction (ha i) (hc i) hh (hz.1 i) (hy i)
    have hz' : resol _ _ _ (z i) = r i := hz.2 i
    rw [hz', he i, sub_self, abs_zero, zero_div] at H
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm H (abs_nonneg _)))
  · intro d T M B S h y z r r' hh ha hc hy hz he he' i
    have H := contraction (ha i) (hc i) hh (hy i) (hz i)
    exact (show resol _ _ _ (y i) = r i from he i) ▸
      (show resol _ _ _ (z i) = r' i from he' i) ▸ H
  · intro B y z hB
    constructor
    · intro h0 hπ
      have hs := spos ⟨h0,hπ⟩
      have hc := cpos ⟨h0,hπ⟩
      unfold lampertiInv
      refine ⟨by positivity, ?_⟩
      have H := sin_sq_add_cos_sq (y/2)
      have := mul_pos hB (sq_pos_of_pos hc)
      nlinarith [congrArg (fun t : ℝ => B*t) H]
    · rw [inv_eq, inv_eq, ← mul_sub, abs_mul, abs_of_pos (show 0 < B/2 by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show 1-cos y-(1-cos z) = cos z-cos y by ring, abs_sub_comm y z]
      exact abs_cos_sub_cos_le z y
