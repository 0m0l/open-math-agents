import OMAStatements.S_mo_410402

open Set Real MeasureTheory OMA.S_mo_410402

namespace StripEstimate

private theorem areaIntegrable {g : Scalar} (hg : Continuous g) : Integrable g area := by
  rw [area,Measure.prod_restrict]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem areaLp {g : Scalar} (hg : Continuous g) : MemLp g 2 area := by
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
  exact areaIntegrable (hg.pow 2)

private theorem cauchy {g h : Scalar} (hg : MemLp g 2 area) (hh : MemLp h 2 area) :
    |∫ z, g z * h z ∂area| ≤ size g * size h := by
  have B := integral_mul_norm_le_Lp_mul_Lq (μ := area) Real.HolderConjugate.two_two
    (f := g) (g := h) (by simpa using hg) (by simpa using hh)
  calc
    _ ≤ ∫ z, ‖g z‖ * ‖h z‖ ∂area := by simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := area) (fun z ↦ g z * h z))
    _ ≤ _ := by simpa [size,Real.sqrt_eq_rpow,one_div,Real.rpow_two,Real.norm_eq_abs,sq_abs] using B

private theorem slices {g : Scalar} (hg : Continuous g) :
    (∫ z, g z ∂area) = ∫ x in Icc (-1:ℝ) 1, ∫ s in (0:ℝ)..1, g (x,s) := by
  rw [show (∫ z, g z ∂area) = _ from integral_prod g (areaIntegrable hg)]
  simp only [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

private theorem liftIntegral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f z.2 ∂area) = 2 * ∫ s in (0:ℝ)..1, f s := by
  rw [slices (g := fun z ↦ f z.2) (hf.comp continuous_snd)]
  norm_num [Real.volume_real_Icc]

private theorem vertCont {φ : Scalar} (h : ContDiff ℝ 1 φ) : Continuous (vertical φ) :=
  (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem vertDeriv {φ : Scalar} (h : ContDiff ℝ 1 φ) (x s : ℝ) :
    HasDerivAt (fun t ↦ φ (x,t)) (vertical φ (x,s)) s := by
  exact ((h.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))

private def wall (n : ℕ) (s : ℝ) := (2*s-1)^(2*n)
private def force (n : ℕ) (s : ℝ) := (2*n : ℝ)*2*(2*s-1)^(2*n-1)
private noncomputable def solution (n : ℕ) (s : ℝ) :=
  s - (2*s-1)^(2*n+1) / (2 * (2*n+1 : ℝ))

private theorem dwall (n : ℕ) (s : ℝ) : HasDerivAt (wall n) (force n s) s := by
  have H := ((((hasDerivAt_id s).const_mul 2).sub_const 1).pow (2*n))
  apply H.congr_deriv
  simp [force]
  ring

private theorem dsol (n : ℕ) (s : ℝ) : HasDerivAt (solution n) (1-wall n s) s := by
  have H := (hasDerivAt_id s).sub (((((hasDerivAt_id s).const_mul 2).sub_const 1).pow (2*n+1)).div_const (2*(2*n+1 : ℝ)))
  apply H.congr_deriv
  simp [wall]
  field_simp

private theorem wallEnds (n : ℕ) : wall n 0 = 1 ∧ wall n 1 = 1 := by
  norm_num [wall,pow_mul]

private theorem wallIntegral (n : ℕ) :
    (∫ s in (0:ℝ)..1, wall n s) = 1/(2*n+1 : ℝ) := by
  let B (s : ℝ) := (2*s-1)^(2*n+1)/(2*(2*n+1 : ℝ))
  have hd (s : ℝ) : HasDerivAt B (wall n s) s := by
    have H := (((((hasDerivAt_id s).const_mul 2).sub_const 1).pow (2*n+1)).div_const (2*(2*n+1 : ℝ)))
    apply H.congr_deriv
    simp [wall]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (Continuous.intervalIntegrable (by unfold wall; fun_prop) _ _)]
  norm_num [B,pow_succ,pow_mul]
  field_simp <;> ring

private theorem wallSize (n : ℕ) :
    size (fun z ↦ wall n z.2) = sqrt (2 / (4*n+1 : ℝ)) := by
  have eq (s : ℝ) : wall n s ^ 2 = wall (2*n) s := by
    dsimp [wall]; rw [←pow_mul]; congr 1; omega
  unfold size
  simp_rw [eq]
  rw [liftIntegral (by unfold wall; fun_prop),wallIntegral]
  push_cast
  ring_nf


private theorem sliceIBP (n : ℕ) {φ : Scalar} (hc : ContDiff ℝ 1 φ) (x : ℝ) :
    (∫ s in (0:ℝ)..1, force n s * φ (x,s)) =
      φ (x,1) - φ (x,0) - ∫ s in (0:ℝ)..1, wall n s * vertical φ (x,s) := by
  have E := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := 1) (fun s _ ↦ vertDeriv hc x s) (fun s _ ↦ dwall n s)
    ((vertCont hc |>.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((by unfold force; fun_prop : Continuous (force n)).intervalIntegrable _ _)
  simpa only [(wallEnds n).1,(wallEnds n).2,mul_one,one_mul,mul_comm] using E

private theorem dirichlet (n : ℕ) (φ : Scalar) (hφ : Test φ) (bottom : ∀ x : ℝ, φ (x,0) = 0) :
    |∫ z, force n z.2 * φ z ∂area| ≤ size (fun z ↦ wall n z.2) * size (vertical φ) := by
  have continuousW : Continuous (fun z : Plane ↦ wall n z.2) := by unfold wall; fun_prop
  have continuousF : Continuous (fun z : Plane ↦ force n z.2) := by unfold force; fun_prop
  have eq : (∫ z, force n z.2 * φ z ∂area) = -(∫ z, wall n z.2 * vertical φ z ∂area) := by
    rw [slices (g := fun z ↦ force n z.2 * φ z) (continuousF.mul hφ.1.continuous),
      slices (g := fun z ↦ wall n z.2 * vertical φ z) (continuousW.mul (vertCont hφ.1))]
    simp_rw [sliceIBP n hφ.1,hφ.2.2,bottom,sub_zero,zero_sub]
    rw [integral_neg]
  rw [eq,abs_neg]
  exact cauchy (areaLp continuousW) (areaLp (vertCont hφ.1))

private def probe (z : Plane) := z.2 - 1

private theorem probeTest : Test probe :=
  ⟨by unfold probe; fun_prop,fun _ _ ↦ rfl,fun _ ↦ sub_self _⟩

private theorem probeDeriv (z : Plane) : horizontal probe z = 0 ∧ vertical probe z = 1 := by
  have H := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z) |>.sub_const 1
  change HasFDerivAt probe (ContinuousLinearMap.snd ℝ ℝ ℝ) z at H
  simp [horizontal,vertical,H.fderiv]

private theorem lower (n : ℕ) (hn : 1 ≤ n) {gx gy : Scalar} (hg : LowerEquation (force n) gx gy) :
    1/2 ≤ size gy := by
  have idTest := hg.2.2 probe probeTest
  simp only [fun z ↦ (probeDeriv z).1,fun z ↦ (probeDeriv z).2,mul_zero,zero_add,mul_one] at idTest
  have cf : Continuous (fun s : ℝ ↦ force n s * (s-1)) := by unfold force; fun_prop
  change (∫ z, gy z ∂area) = ∫ z, force n z.2 * (z.2 - 1) ∂area at idTest
  rw [liftIntegral cf] at idTest
  have sIB := sliceIBP n probeTest.1 0
  simp only [probeDeriv,probe,mul_one,sub_self,zero_sub,sub_neg_eq_add,zero_add] at sIB
  rw [sIB,wallIntegral] at idTest
  have B := cauchy hg.2.1 (areaLp (g := fun _ ↦ 1) continuous_const)
  have sizeOne : size (fun _ ↦ 1) = sqrt 2 := by
    unfold size
    simp only [one_pow]
    rw [liftIntegral (f := fun _ ↦ (1:ℝ)) continuous_const]
    simp
  simp only [mul_one,sizeOne] at B
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : 1/(2*(n:ℝ)+1) ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  have sgy : 0 ≤ size gy := sqrt_nonneg _
  have small : sqrt 2 ≤ 2 := by norm_num
  have absB := (le_abs_self (∫ z, gy z ∂area)).trans B
  have B' := mul_le_mul_of_nonneg_left small sgy
  linarith

end StripEstimate

open StripEstimate

theorem OMA.solution : type_of% @OMA.S_mo_410402.main := by
  intro C hC
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*C+1)^2)
  have hnR : (1:ℝ) ≤ n := by
    have := sq_nonneg C
    nlinarith
  have hn' : 1 ≤ n := by exact_mod_cast hnR
  let ε := sqrt (2 / (4*n+1 : ℝ))
  have pos : 0 < ε := by dsimp [ε]; positivity
  have gap : C*ε < 1/2 := by
    have den : (0:ℝ) < 4*n+1 := by positivity
    have e2 : ε^2 * (4*n+1) = 2 := by
      dsimp [ε]; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ den.ne']
    have bound : C^2 * ε^2 < 1/4 := by
      apply (mul_lt_mul_iff_of_pos_right den).mp
      calc
        C^2 * ε^2 * (4*(n:ℝ)+1) = 2*C^2 := by rw [mul_assoc,e2,mul_comm]
        _ < (1/4 : ℝ) * (4*(n:ℝ)+1) := by nlinarith [sq_nonneg C]
    apply (sq_lt_sq₀ (mul_nonneg hC.le pos.le) (by norm_num : (0:ℝ) ≤ 1/2)).mp
    nlinarith [mul_pow C ε 2]
  have ds (s : ℝ) := dsol n s
  have dfn : deriv (StripEstimate.solution n) = fun s ↦ 1-wall n s := funext fun s ↦ (ds s).deriv
  refine ⟨force n,StripEstimate.solution n,ε,pos,by unfold StripEstimate.solution; fun_prop,by unfold force; fun_prop,?_,?_,?_,?_,?_,?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ dwall n s)
      ((by unfold force; fun_prop : Continuous (force n)).intervalIntegrable _ _),
      (wallEnds n).1,(wallEnds n).2,sub_self]
  · intro s
    rw [dfn,((dwall n s).const_sub 1).deriv]
    simp
  · rw [dfn]; simp [(wallEnds n).1]
  · rw [dfn]; simp [(wallEnds n).2]
  · intro φ hφ hb
    simpa [ε,wallSize] using dirichlet n φ hφ hb
  · exact fun _ _ H ↦ gap.trans_le (lower n hn' H)
