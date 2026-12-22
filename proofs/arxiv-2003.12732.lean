import OMAStatements.S_arxiv_2003_12732
import Mathlib

open Filter Complex
open scoped Topology
open OMA.S_arxiv_2003_12732

namespace OMA.Aux200312732

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2
noncomputable abbrev Op := H →L[ℂ] H
noncomputable abbrev U := H ≃ₗᵢ[ℂ] H
noncomputable abbrev K := EuclideanSpace ℝ (Fin 1)
noncomputable abbrev op (A : U) : Op := A.toLinearIsometry.toContinuousLinearMap

noncomputable def applyW (e : ℤ ≃ ℤ) (g : ℤ → Circle) (x : H) : H :=
  ⟨fun j => (g j : ℂ) * x (e j), by
    apply memℓp_gen
    simp only [norm_mul,Circle.norm_coe,one_mul]
    exact e.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩

noncomputable def W (e : ℤ ≃ ℤ) (g : ℤ → Circle) : U where
  toFun := applyW e g
  invFun := applyW e.symm (fun j => (g (e.symm j))⁻¹)
  left_inv x := by ext j; simp [applyW,mul_assoc]
  right_inv x := by ext j; simp [applyW,← mul_assoc]
  map_add' x y := by ext j; change _ * (x (e j) + y (e j)) = _ * x (e j) + _ * y (e j); apply mul_add
  map_smul' c x := by ext j; simp [applyW,smul_eq_mul,mul_left_comm]
  norm_map' x := by
    change ‖applyW e g x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow (by norm_num) (applyW e g x),lp.norm_eq_tsum_rpow (by norm_num) x]
    have hw (j : ℤ) : ‖applyW e g x j‖ = ‖x (e j)‖ := by change ‖(g j : ℂ) * _‖ = _; rw [norm_mul,Circle.norm_coe,one_mul]
    simp_rw [hw]
    rw [e.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)]

noncomputable def shift (j : ℤ) := W (Equiv.subRight j) (fun _ => 1)
noncomputable def phase (t : ℝ) := W (Equiv.refl ℤ) (fun j => Circle.exp ((j : ℝ)*t))
noncomputable def phaseOp (t : ℝ) (A : U) : U := phase t * A * phase (-t)

theorem shiftAt (j : ℤ) (x : H) (k : ℤ) : shift j x k = x (k-j) := by
  change ((1 : Circle) : ℂ) * _ = _
  simp [Equiv.subRight]

theorem phaseAt (t : ℝ) (x : H) (k : ℤ) : phase t x k = (Circle.exp ((k : ℝ)*t) : ℂ) * x k := rfl

theorem shiftAdd (i j : ℤ) : shift (i+j) = shift i * shift j := by
  ext x k
  change shift (i+j) x k = shift i (shift j x) k
  simp [shiftAt,sub_sub]

theorem phaseAdd (a b : ℝ) : phase (a+b) = phase a * phase b := by
  ext x k
  change phase (a+b) x k = phase a (phase b x) k
  simp [phaseAt,mul_add,Circle.exp_add,mul_assoc]

theorem phaseZero : phase 0 = 1 := by ext x k; simp [phaseAt]

noncomputable def coord : Coordinates 1 H where
  toFun k := phase (k.toAdd 0)
  map_one' := phaseZero
  map_mul' a b := phaseAdd _ _

theorem phaseSingle (t : ℝ) (i : ℤ) (z : ℂ) :
    phase t (lp.single 2 i z) = (Circle.exp ((i : ℝ)*t) : ℂ) • lp.single 2 i z := by
  ext j
  by_cases h : j=i
  · subst j
    simp [phaseAt,lp.single_apply,lp.coeFn_smul]
  · simp [phaseAt,lp.single_apply,Pi.single_eq_of_ne h,lp.coeFn_smul]

theorem strong (x : H) : Continuous fun t : ℝ => phase t x := by
  let F := fun (s : Finset ℤ) (t : ℝ) => phase t (∑ j ∈ s, lp.single 2 j (x j))
  have hf (s : Finset ℤ) : Continuous (F s) := by
    simp only [F,map_sum,phaseSingle]
    apply continuous_finsetSum
    intro j hj
    fun_prop
  have hu : TendstoUniformly F (fun t => phase t x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have h := (Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x) ε hε)
    filter_upwards [h] with s hs t
    change dist (phase t x) (phase t _) < ε
    rw [(phase t).dist_map]
    simpa only [dist_comm] using hs
  exact hu.continuous (Eventually.of_forall hf).frequently

theorem shiftZero : shift 0 = 1 := by ext x k; simp [shiftAt]

noncomputable def translations : Multiplicative ℤ →* U where
  toFun j := shift j.toAdd
  map_one' := shiftZero
  map_mul' i j := shiftAdd _ _

theorem shiftPow (j : ℤ) : shift j = (shift 1)^j := by
  have h := map_zpow translations (Multiplicative.ofAdd (1 : ℤ)) j
  simpa [translations,← ofAdd_zsmul] using h

noncomputable def delta (j : ℤ) : H := lp.single 2 j 1

theorem deltaShift (j : ℤ) : delta j = shift j (delta 0) := by
  ext k
  by_cases h : k=j
  · subst k
    simp [delta,shiftAt,lp.single_apply]
  · simp [delta,shiftAt,lp.single_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (sub_ne_zero.mpr h)]

theorem singleScale (j : ℤ) (z : ℂ) : lp.single 2 j z = z • delta j := by
  simpa [delta] using (lp.single_smul (E := fun _ : ℤ => ℂ) 2 j z (1 : ℂ))

theorem trComm (A : U) (h : Commute A (shift 1)) (j : ℤ) (x : H) :
    A (shift j x) = shift j (A x) := by
  have ht : Commute A (shift j) := shiftPow j ▸ h.zpow_right j
  exact DFunLike.congr_fun ht.eq x

theorem formula (A : U) (h : Commute A (shift 1)) (x : H) (k : ℤ) :
    (A x) k = ∑' j, x j * (A (delta 0)) (k-j) := by
  let L : H →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp (op A)
  have Hs := lp.hasSum_single (by norm_num) x
  change L x = _
  conv_lhs => rw [← Hs.tsum_eq, L.map_tsum Hs.summable]
  apply tsum_congr
  intro i
  change A (lp.single 2 i (x i)) k = _
  rw [singleScale,map_smul,deltaShift i,trComm A h]
  change x i * (shift i (A (delta 0))) k = _
  rw [shiftAt]

theorem abelian (A B : U) (ha : Commute A (shift 1)) (hb : Commute B (shift 1)) : Commute A B := by
  have hz : A (B (delta 0)) = B (A (delta 0)) := by
    ext k
    rw [formula A ha,formula B hb]
    rw [← (Equiv.subLeft k).tsum_eq (fun j => (A (delta 0)) j * (B (delta 0)) (k-j))]
    apply tsum_congr
    intro j
    change _ = (A (delta 0)) (k-j) * (B (delta 0)) (k-(k-j))
    rw [sub_sub_cancel,mul_comm]
  have hh : op (A*B) = op (B*A) := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro z
    change A (B (lp.single 2 j z)) = B (A (lp.single 2 j z))
    rw [singleScale,deltaShift j,map_smul,map_smul,map_smul,map_smul,trComm B hb,trComm A ha,trComm A ha,trComm B hb,hz]
  ext x : 1
  exact DFunLike.congr_fun hh x

noncomputable def scalar (z : Circle) := W (Equiv.refl ℤ) (fun _ => z)

theorem scalarAt (z : Circle) (x : H) : scalar z x = (z : ℂ) • x := rfl

theorem scalarComm (z : Circle) (A : U) : Commute (scalar z) A := by
  ext x : 1
  change scalar z (A x) = A (scalar z x)
  rw [scalarAt,scalarAt,map_smul]

theorem scalarMul (a b : Circle) : scalar (a*b) = scalar a * scalar b := by
  ext x : 1
  change scalar (a*b) x = scalar a (scalar b x)
  simp [scalarAt,smul_smul,mul_comm]

theorem scalarOne : scalar 1 = 1 := by ext x : 1; simp [scalarAt]

theorem covShift (t : ℝ) : phaseOp t (shift 1) = scalar (Circle.exp t) * shift 1 := by
  ext x k
  change phase t (shift 1 (phase (-t) x)) k = scalar (Circle.exp t) (shift 1 x) k
  simp only [scalarAt,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,phaseAt,shiftAt]
  rw [← mul_assoc,← Circle.coe_mul,← Circle.exp_add]
  congr 3
  push_cast
  ring

theorem uniformShift : IsUniform coord (shift 1) := by
  change Continuous fun k : K => op (phaseOp (k 0) (shift 1))
  have he (k : K) : op (phaseOp (k 0) (shift 1)) = (Circle.exp (k 0) : ℂ) • op (shift 1) := by
    rw [covShift]
    ext x : 1
    rfl
  simp_rw [he]
  fun_prop


theorem phaseInv (t : ℝ) : phase (-t) = (phase t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← phaseAdd,neg_add_cancel,phaseZero]

theorem conjugateSq (t : ℝ) (V : U) : (phaseOp t V)^2 = phaseOp t (V^2) := by
  simp [phaseOp,phaseInv,pow_two,mul_assoc]

noncomputable def root (t : ℝ) (V : U) : U := scalar (Circle.exp (-t/2)) * phaseOp t V

theorem rootSq (V : U) (h : V^2 = shift 1) (t : ℝ) : (root t V)^2 = shift 1 := by
  rw [root,(scalarComm _ _).mul_pow,conjugateSq,h,covShift,pow_two,← mul_assoc,← scalarMul,← scalarMul,
    ← Circle.exp_add,← Circle.exp_add,show -t/2 + -t/2 + t = 0 by ring,Circle.exp_zero,scalarOne,one_mul]

theorem rootComm (V : U) (h : V^2 = shift 1) (t : ℝ) : Commute (root t V) V := by
  apply abelian
  · rw [← rootSq V h t]
    exact (Commute.refl _).pow_right 2
  · rw [← h]
    exact (Commute.refl _).pow_right 2

noncomputable def dif (t : ℝ) (V : U) : U := root t V * V⁻¹

theorem difSq (V : U) (h : V^2 = shift 1) (t : ℝ) : (dif t V)^2 = 1 := by
  rw [dif,(rootComm V h t).inv_right.mul_pow,inv_pow,rootSq V h,h,mul_inv_cancel]

theorem invGap (A : Op) (ha : A*A=1) (h : ‖1-A‖ < 1) : A = 1 := by
  let D : Op := 1 - A
  have hd : D*D = (2 : ℂ) • D := by
    unfold D
    rw [two_smul]
    noncomm_ring [ha]
  have hh := norm_mul_le D D
  rw [hd,norm_smul] at hh
  norm_num at hh
  have hn := norm_nonneg D
  change ‖D‖ < 1 at h
  have hz : ‖D‖ = 0 := by nlinarith [mul_nonneg hn (sub_nonneg.mpr h.le)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem opMul (A B : U) : op (A*B) = op A * op B := rfl

theorem pathConst (V : U) (h : V^2 = shift 1) (hc : Continuous fun t => op (dif t V)) :
    ∀ t, dif t V = 1 := by
  let S := {t : ℝ | op (dif t V) = (1 : Op)}
  have hz : dif 0 V = 1 := by simp [dif,root,phaseOp,phaseZero,scalarOne]
  have hopen : IsOpen S := by
    have he : S = {t : ℝ | ‖1-op (dif t V)‖ < 1} := by
      ext t
      constructor
      · rintro ht
        simp [show op (dif t V) = (1 : Op) from ht]
      · intro ht
        apply invGap _ _ ht
        rw [← opMul,← pow_two,difSq V h]
        rfl
    rw [he]
    exact isOpen_lt ((continuous_const.sub hc).norm) continuous_const
  have hclosed : IsClosed S := isClosed_eq hc continuous_const
  have hs := IsClopen.eq_univ (show IsClopen S from ⟨hclosed,hopen⟩) (show S.Nonempty from ⟨0,by change op (dif 0 V) = 1; rw [hz]; rfl⟩)
  intro t
  have ht : t ∈ S := hs ▸ Set.mem_univ _
  ext x : 1
  exact DFunLike.congr_fun (show op (dif t V) = 1 from ht) x

theorem impossible (V : U) (h : V^2 = shift 1) (hu : IsUniform coord V) : False := by
  let line := fun t : ℝ => t • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hline : Continuous line := continuous_id.smul continuous_const
  have hp : Continuous (fun t => op (phaseOp t V)) := by
    have hh := hu.comp hline
    convert! hh using 1
    ext t : 1
    change op (phaseOp t V) = op (phaseOp (line t 0) V)
    simp [line,PiLp.smul_apply,EuclideanSpace.single_apply]
  have hc : Continuous fun t => op (dif t V) := by
    have he (t : ℝ) : op (dif t V) = (Circle.exp (-t/2) : ℂ) • op (phaseOp t V) * op V⁻¹ := by
      rw [dif,opMul]
      rfl
    simp_rw [he]
    exact ((by fun_prop : Continuous (fun t : ℝ => (Circle.exp (-t/2) : ℂ))).smul hp).mul continuous_const
  have ht := pathConst V h hc (2 * Real.pi)
  have hp2 : phase (2*Real.pi) = 1 := by
    ext x j
    simp [phaseAt,Circle.exp_int_mul_two_pi]
  have hz : scalar (Circle.exp (-Real.pi)) = 1 := by
    simpa [dif,root,phaseOp,phaseInv,hp2,mul_assoc,show -(2*Real.pi)/2 = -Real.pi by ring] using ht
  have he := DFunLike.congr_fun hz (delta 0)
  have hh := congrArg (fun x : H => x 0) he
  change (Circle.exp (-Real.pi) : ℂ) * delta 0 0 = delta 0 0 at hh
  have hh' : Circle.exp (-Real.pi) = 1 := by
    apply Subtype.ext
    simpa [delta,lp.single_apply] using hh
  exact Circle.exp_pi_ne_one (by simpa using hh')

end OMA.Aux200312732

open OMA.Aux200312732

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) := by
  intro hr
  obtain ⟨v,hv,_,hu⟩ := hr 1 H coord (fun x => (strong x).comp (by fun_prop : Continuous (fun k : K => k 0))) (shift 1) uniformShift
  let V := v (Multiplicative.ofAdd (1/2 : ℝ))
  apply impossible V _ (hu _)
  change (v (Multiplicative.ofAdd (1/2 : ℝ)))^2 = _
  rw [← map_pow,← ofAdd_nsmul]
  norm_num [two_nsmul,hv]

