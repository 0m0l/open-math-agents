import OMAStatements.S_mo_75390
import Mathlib
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.GroupLieAlgebra

namespace Slot5Torus

/-- A constant-coefficient complex ODE along a lifted circle. -/
theorem eq_exp_mul_of_hasDerivAt {u : ℝ → ℂ} {a : ℂ}
    (hu : ∀ t, HasDerivAt u (a * u t) t) (t : ℝ) :
    u t = Complex.exp (a * (t : ℂ)) * u 0 := by
  let v : ℝ → ℂ := fun s => Complex.exp (-a * (s : ℂ)) * u s
  have hneg (s : ℝ) : HasDerivAt (fun x : ℝ => -a * (x : ℂ)) (-a) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).ofReal_comp.mul_const (-a))
  have hv (s : ℝ) : HasDerivAt v 0 s := by
    have hd := ((hneg s).cexp).mul (hu s)
    have hzero : Complex.exp (-a * (s : ℂ)) * -a * u s +
        Complex.exp (-a * (s : ℂ)) * (a * u s) = 0 := by ring
    change HasDerivAt v (Complex.exp (-a * (s : ℂ)) * -a * u s +
      Complex.exp (-a * (s : ℂ)) * (a * u s)) s at hd
    rwa [hzero] at hd
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hv s).differentiableAt) (fun s => (hv s).deriv) t 0
  have hinit : Complex.exp (-a * (t : ℂ)) * u t = u 0 := by
    simpa only [v, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hc
  calc
    u t = (Complex.exp (a * (t : ℂ)) * Complex.exp (-a * (t : ℂ))) * u t := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (a * (t : ℂ)) * u 0 := by rw [mul_assoc, hinit]

theorem exp_eq_one_of_return_at {u : ℝ → ℂ} {a : ℂ} {T : ℝ}
    (hu : ∀ t, HasDerivAt u (a * u t) t) (hu₀ : u 0 ≠ 0) (hret : u T = u 0) :
    Complex.exp (a * (T : ℂ)) = 1 := by
  have h := eq_exp_mul_of_hasDerivAt hu T
  rw [hret] at h
  exact mul_right_cancel₀ hu₀ (by simpa only [one_mul] using h.symm)


end Slot5Torus

open scoped Manifold ContDiff

namespace Slot5Torus



theorem circleTangentInclusion_exp (x v : ℝ) :
    circleTangentInclusion (Circle.exp x) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x v) =
      v • (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) := by
  let := finrank_real_complex_fact'
  let incl : Circle → ℂ := fun z => z.val
  have hincl : ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) 1 incl :=
    contMDiff_coe_sphere
  have hexp : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) 1 Circle.exp :=
    contMDiff_circleExp
  have hcomp : HasDerivAt (incl ∘ Circle.exp)
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := by
    have h := ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
    simpa [incl, Function.comp_def, Circle.coe_exp] using h
  have hmf := mfderiv_comp x
    (hincl.mdifferentiableAt (by simp)) (hexp.mdifferentiableAt (by simp))
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  let E : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) (𝓘(ℝ, ℂ)) incl (Circle.exp x)
  have hDE : E.comp D = fderiv ℝ (incl ∘ Circle.exp) x :=
    hmf.symm.trans (mfderiv_eq_fderiv (f := incl ∘ Circle.exp) (x := x))
  change (E.comp D) v = _
  rw [hDE, hcomp.hasFDerivAt.fderiv]
  simp

theorem circleTangentInclusion_exp_norm (x v : ℝ) :
    ‖circleTangentInclusion (Circle.exp x) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x v)‖ = |v| := by
  rw [circleTangentInclusion_exp, norm_smul, ← Circle.coe_exp, norm_mul]
  simp

/-- The standard circle covering has nonzero tangent derivative. -/
theorem circleExp_mfderiv_injective (x : ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  let E := circleTangentInclusion (Circle.exp x)
  change Function.Injective D
  intro a b hab
  have hv := (circleTangentInclusion_exp x a).symm.trans
    ((congrArg E hab).trans (circleTangentInclusion_exp x b))
  rw [← sub_eq_zero, ← sub_smul] at hv
  rcases smul_eq_zero.mp hv with h | h
  · exact sub_eq_zero.mp h
  · exact (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h).elim

noncomputable abbrev anglePlane := 𝓘(ℝ, ℝ × ℝ)


noncomputable def torusCover : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp

theorem torusCover_is_quotient_projection (p : ℝ × ℝ) :
    torusCover p = (AddCircle.homeomorphCircle' p.1, AddCircle.homeomorphCircle' p.2) :=
  rfl

theorem torusCover_smooth {n : ℕ∞ω} : ContMDiff anglePlane circleProduct n torusCover := by
  rw [anglePlane, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_circleExp.prodMap contMDiff_circleExp

/-- The two components of the derivative of the standard product covering. -/
theorem torusCover_mfderiv (p : ℝ × ℝ) :
    mfderiv anglePlane circleProduct torusCover p =
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.1).prodMap
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) 1 Circle.exp := contMDiff_circleExp
  rw [anglePlane, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact mfderiv_prodMap (h.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))



theorem torusCover_preserves_tangent_length (p v : ℝ × ℝ) :
    torusTangentSq (torusCover p) (mfderiv anglePlane circleProduct torusCover p v) =
      v.1 ^ 2 + v.2 ^ 2 := by
  rw [torusCover_mfderiv]
  change ‖circleTangentInclusion (Circle.exp p.1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.1 v.1)‖ ^ 2 +
      ‖circleTangentInclusion (Circle.exp p.2)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.2 v.2)‖ ^ 2 = _
  simp only [circleTangentInclusion_exp_norm, sq_abs]

theorem circleTangentInclusion_injective (z : Circle) :
    Function.Injective (circleTangentInclusion z) := by
  let := finrank_real_complex_fact'
  exact injective_mvfderiv_subtypeVal_sphere (n := 1) z

theorem circleExp_mfderiv_periodic (x : ℝ) :
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp (x + 2 * Real.pi) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  let D₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp (x + 2 * Real.pi)
  let D₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  change D₁ = D₀
  apply ContinuousLinearMap.ext
  intro v
  apply circleTangentInclusion_injective (Circle.exp x)
  have h : Circle.exp (x + 2 * Real.pi) = Circle.exp x := Circle.exp_add_two_pi x
  have hcomplex : Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
    simpa only [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ)) h
  have hleft := (circleTangentInclusion_exp (x + 2 * Real.pi) v).trans
    (congrArg (fun z : ℂ => v • (z * Complex.I)) hcomplex)
  rw [h] at hleft
  exact hleft.trans (circleTangentInclusion_exp x v).symm

theorem circleExp_mfderiv_surjective (x : ℝ) :
    Function.Surjective (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  have hd : Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := D.toLinearMap)).mp (circleExp_mfderiv_injective x)


theorem torusCover_mfderiv_bijective (p : ℝ × ℝ) :
    Function.Bijective (mfderiv anglePlane circleProduct torusCover p) := by
  rw [torusCover_mfderiv]
  constructor
  · intro a b h
    exact Prod.ext (circleExp_mfderiv_injective p.1 (congrArg Prod.fst h))
      (circleExp_mfderiv_injective p.2 (congrArg Prod.snd h))
  · intro v
    obtain ⟨a, ha⟩ := circleExp_mfderiv_surjective p.1 v.1
    obtain ⟨b, hb⟩ := circleExp_mfderiv_surjective p.2 v.2
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem torusCover_mfderiv_isInvertible (p : ℝ × ℝ) :
    (mfderiv anglePlane circleProduct torusCover p).IsInvertible := by
  let D : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv anglePlane circleProduct torusCover p
  have h : Function.Bijective D := torusCover_mfderiv_bijective p
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩


end Slot5Torus

open scoped Manifold ContDiff

namespace Slot5Torus

noncomputable def complexCover : ℂ → Circle × Circle := torusCover ∘ Complex.equivRealProdCLM

theorem complexCover_smooth {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℂ) circleProduct n complexCover :=
  torusCover_smooth.comp Complex.equivRealProdCLM.contDiff.contMDiff

theorem complexCover_mfderiv (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z =
    (mfderiv anglePlane circleProduct torusCover (Complex.equivRealProdCLM z)).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) anglePlane Complex.equivRealProdCLM z :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have hg := (torusCover_smooth (n := 1)).mdifferentiableAt (by simp)
    (x := Complex.equivRealProdCLM z)
  let D : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv anglePlane circleProduct torusCover (Complex.equivRealProdCLM z)
  unfold complexCover
  rw [mfderiv_comp z hg hf]
  have hD : mfderiv 𝓘(ℝ, ℂ) anglePlane Complex.equivRealProdCLM z =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
    rw [anglePlane, mfderiv_eq_fderiv]
    exact (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℝ × ℝ => D.comp L) hD

theorem complexCover_preserves_tangent_length (z v : ℂ) :
    torusTangentSq (complexCover z) (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z v) =
      v.re ^ 2 + v.im ^ 2 := by
  rw [complexCover_mfderiv]
  exact torusCover_preserves_tangent_length (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM v)

theorem complexCover_mfderiv_isInvertible (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z).IsInvertible := by
  rw [complexCover_mfderiv]
  exact (torusCover_mfderiv_isInvertible _).comp ContinuousLinearMap.isInvertible_equiv

theorem complexCover_period (z : ℂ) : complexCover (z + (2 * Real.pi : ℝ)) = complexCover z := by
  change (Circle.exp (z + (2 * Real.pi : ℝ)).re, Circle.exp (z + (2 * Real.pi : ℝ)).im) =
    (Circle.exp z.re, Circle.exp z.im)
  simp

theorem complexCover_mfderiv_period (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover (z + (2 * Real.pi : ℝ)) :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
    (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  rw [complexCover_mfderiv, complexCover_mfderiv, torusCover_mfderiv, torusCover_mfderiv]
  have hr : (Complex.equivRealProdCLM (z + (2 * Real.pi : ℝ))).1 = z.re + 2 * Real.pi := by
    change (z + (2 * Real.pi : ℝ)).re = _
    simp
  have hi : (Complex.equivRealProdCLM (z + (2 * Real.pi : ℝ))).2 = z.im := by
    change (z + (2 * Real.pi : ℝ)).im = _
    simp
  rw [hr, hi, circleExp_mfderiv_periodic]
  rfl

end Slot5Torus

open scoped Manifold ContDiff Bundle
open Bundle

namespace Slot5Torus

theorem complexCover_add (u v : ℂ) : complexCover (u + v) = complexCover u * complexCover v := by
  change (Circle.exp (u + v).re, Circle.exp (u + v).im) =
    (Circle.exp u.re * Circle.exp v.re, Circle.exp u.im * Circle.exp v.im)
  simp [Circle.exp_add]

theorem complexCover_zero : complexCover 0 = 1 := by
  change (Circle.exp (0 : ℂ).re, Circle.exp (0 : ℂ).im) = (1, 1)
  simp

/-- The invariant half-speed horizontal field on the standard circle product. -/
noncomputable def horizontalField (z : Circle × Circle) : TangentSpace circleProduct z :=
  mulInvariantVectorField
    (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover 0 (1 / 2 : ℂ)) z

theorem horizontalField_smooth : ContMDiff circleProduct
    (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∞
    (fun z : Circle × Circle => (⟨z, horizontalField z⟩ :
      TangentBundle circleProduct (Circle × Circle))) := by
  let G := Circle × Circle
  let E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let v : GroupLieAlgebra circleProduct G :=
    mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover 0 (1 / 2 : ℂ)
  let f₀ : G → TangentBundle circleProduct G := fun z => Bundle.TotalSpace.mk' E z 0
  let f₁ : G → TangentBundle circleProduct G := fun _ => Bundle.TotalSpace.mk' E 1 v
  have hf₀ : ContMDiff circleProduct circleProduct.tangent ∞ f₀ := contMDiff_zeroSection _ _
  have hf₁ : ContMDiff circleProduct circleProduct.tangent ∞ f₁ := contMDiff_const
  let F₁ : G → TangentBundle circleProduct G × TangentBundle circleProduct G :=
    fun z => (f₀ z, f₁ z)
  have hF₁ : ContMDiff circleProduct (circleProduct.tangent.prod circleProduct.tangent) ∞ F₁ :=
    hf₀.prodMk hf₁
  let F₂ : TangentBundle circleProduct G × TangentBundle circleProduct G →
      TangentBundle (circleProduct.prod circleProduct) (G × G) :=
    (equivTangentBundleProd circleProduct G circleProduct G).symm
  have hF₂ : ContMDiff (circleProduct.tangent.prod circleProduct.tangent)
      (circleProduct.prod circleProduct).tangent ∞ F₂ := contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (circleProduct.prod circleProduct) (G × G) →
      TangentBundle circleProduct G :=
    tangentMap (circleProduct.prod circleProduct) circleProduct (fun q : G × G => q.1 * q.2)
  have hmul : ContMDiff (circleProduct.prod circleProduct) circleProduct ∞
      (fun q : G × G => q.1 * q.2) := contMDiff_mul circleProduct ∞
  have hF₃ : ContMDiff (circleProduct.prod circleProduct).tangent circleProduct.tangent ∞ F₃ := by
    apply ContMDiff.contMDiff_tangentMap (m := ∞) (n := ∞) _ le_rfl
    simpa using hmul
  have hEq : (fun z : G => (⟨z, horizontalField z⟩ : TangentBundle circleProduct G)) =
      (F₃ ∘ F₂) ∘ F₁ := by
    funext z
    change Bundle.TotalSpace.mk' E z (horizontalField z) =
      tangentMap (circleProduct.prod circleProduct) circleProduct (fun q : G × G => q.1 * q.2)
        (Bundle.TotalSpace.mk' (E × E) (z, (1 : G)) (0, v))
    unfold tangentMap
    rw [mfderiv_prod_eq_add_apply (hmul.mdifferentiableAt (by simp))]
    let left : E →L[ℝ] E := mfderiv circleProduct circleProduct (fun x : G => z * x) (1 : G)
    let right : E →L[ℝ] E := mfderiv circleProduct circleProduct (fun x : G => x * 1) z
    change (⟨z, left v⟩ : TangentBundle circleProduct G) =
      (⟨z * (1 : G), (right 0 + left v : E)⟩ : TangentBundle circleProduct G)
    rw [right.map_zero, zero_add, mul_one]
  rw [hEq]
  exact (hF₃.comp hF₂).comp hF₁

theorem horizontalField_cover (z : ℂ) :
    horizontalField (complexCover z) = mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z (1 / 2 : ℂ) := by
  let tr : ℂ → ℂ := fun v => z + v
  let ml : Circle × Circle → Circle × Circle := fun v => complexCover z * v
  have htr : HasFDerivAt tr (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).const_add z
  have hml : ContMDiff circleProduct circleProduct 1 ml := contMDiff_const.mul contMDiff_id
  have hq : ContMDiff 𝓘(ℝ, ℂ) circleProduct 1 complexCover := complexCover_smooth
  have heq : complexCover ∘ tr = ml ∘ complexCover := funext (complexCover_add z)
  have hl := mfderiv_comp (0 : ℂ)
    (hq.mdifferentiableAt (by simp) (x := tr 0)) htr.differentiableAt.mdifferentiableAt
  have hr := mfderiv_comp (0 : ℂ) (hml.mdifferentiableAt (by simp) (x := complexCover 0))
    (hq.mdifferentiableAt (by simp) (x := 0))
  have ht : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) tr 0 = ContinuousLinearMap.id ℝ ℂ :=
    htr.hasMFDerivAt.mfderiv
  rw [heq, hr, ht] at hl
  have hz : tr 0 = z := by simp [tr]
  rw [hz, complexCover_zero] at hl
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
    L (1 / 2)) hl

end Slot5Torus

namespace Slot5Torus

private def turn (u : ℂ) : ℂ := Complex.I * u

private def angleRate (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

private theorem eq_turn_of_orthogonal {u w : ℂ}
    (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (hw : u.re * w.re + u.im * w.im = 0) :
    w = angleRate u w • turn u := by
  apply Complex.ext
  · simp [angleRate, turn, Complex.mul_re]
    nlinarith [congrArg (fun x : ℝ => x * w.re) hu,
      congrArg (fun x : ℝ => x * u.re) hw]
  · simp [angleRate, turn, Complex.mul_im]
    nlinarith [congrArg (fun x : ℝ => x * w.im) hu,
      congrArg (fun x : ℝ => x * u.im) hw]

private theorem one_in_frame {u : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) :
    (1 : ℂ) = u.re • u - u.im • turn u := by
  apply Complex.ext
  · simp [turn, Complex.mul_re]
    nlinarith
  · simp [turn, Complex.mul_im]
    ring

/-- The horizontal derivative of the first vector of a positively oriented
orthonormal frame is determined by the horizontal component of its bracket. -/
theorem horizontal_derivative_of_unit_frame (u : ℂ) (D : ℂ →L[ℝ] ℂ)
    (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (hnorm : ∀ v, u.re * (D v).re + u.im * (D v).im = 0) :
    D 1 = (-(turn (D u) - D (turn u)).re) • turn u := by
  have hA := eq_turn_of_orthogonal hu (hnorm u)
  have hB := eq_turn_of_orthogonal hu (hnorm (turn u))
  have hturn (r : ℝ) : turn (r • turn u) = -(r • u) := by
    apply Complex.ext <;> simp [turn, Complex.mul_re, Complex.mul_im]
  have hR (r : ℝ) : (turn (r • turn u)).re = -(r * u.re) := by
    rw [hturn]
    simp
  have hbr : (turn (D u) - D (turn u)).re =
      -(angleRate u (D u) * u.re) + angleRate u (D (turn u)) * u.im := by
    have ha : (turn (D u)).re = -(angleRate u (D u) * u.re) := by
      conv_lhs => rw [hA]
      exact hR _
    have hb : (D (turn u)).re = -(angleRate u (D (turn u)) * u.im) := by
      conv_lhs => rw [hB]
      simp [turn, Complex.mul_re]
    rw [Complex.sub_re, ha, hb]
    ring
  have hD : D 1 = u.re • D u - u.im • D (turn u) := by
    conv_lhs => rw [one_in_frame hu]
    rw [map_sub, map_smul, map_smul]
  rw [hD]
  conv_lhs => rw [hA, hB, smul_smul, smul_smul, ← sub_smul]
  rw [hbr]
  congr 1
  ring

end Slot5Torus

open Filter Topology

namespace Slot5Torus

theorem orthogonal_of_locally_unit_hasDerivAt {f : ℝ → ℂ} {t : ℝ} {w : ℂ}
    (hf : HasDerivAt f w t)
    (hunit : ∀ᶠ s in 𝓝 t, (f s).re ^ 2 + (f s).im ^ 2 = 1) :
    (f t).re * w.re + (f t).im * w.im = 0 := by
  have hre : HasDerivAt (fun s => (f s).re) w.re t := by
    exact (Complex.reCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) w.im t := by
    exact (Complex.imCLM.hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  have hzero : HasDerivAt (fun s => (f s).re ^ 2 + (f s).im ^ 2) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hunit
  have h := ((hre.pow 2).add (him.pow 2)).unique hzero
  norm_num at h
  linarith

theorem hasDerivAt_affine_line (x v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id t).smul_const v).const_add x)

theorem orthogonal_of_locally_unit_hasFDerivAt {A : ℂ → ℂ} {x : ℂ}
    {D : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt A D x)
    (hunit : ∀ᶠ z in 𝓝 x, (A z).re ^ 2 + (A z).im ^ 2 = 1) (v : ℂ) :
    (A x).re * (D v).re + (A x).im * (D v).im = 0 := by
  have hline := hasDerivAt_affine_line x v 0
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have hc := hline.continuousAt
    change Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 (x + (0 : ℝ) • v)) at hc
    simpa only [zero_smul, add_zero] using hc
  have hA' : HasFDerivAt A D (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hA
  have hcomp := hA'.comp_hasDerivAt 0 hline
  have h := orthogonal_of_locally_unit_hasDerivAt hcomp (ht.eventually hunit)
  simpa only [Function.comp_apply, zero_smul, add_zero] using h

/-- Horizontal restriction of an oriented unit frame to a lifted straight line. -/
theorem hasDerivAt_horizontal_of_unit_frame {A : ℂ → ℂ} {x : ℂ} {t b : ℝ}
    {D : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt A D (x + t • (1 : ℂ)))
    (hunit : ∀ᶠ z in 𝓝 (x + t • (1 : ℂ)), (A z).re ^ 2 + (A z).im ^ 2 = 1)
    (hbr : (Complex.I * D (A (x + t • (1 : ℂ))) -
      D (Complex.I * A (x + t • (1 : ℂ)))).re = b) :
    HasDerivAt (fun s : ℝ => A (x + s • (1 : ℂ)))
      (-((b : ℂ)) * Complex.I * A (x + t • (1 : ℂ))) t := by
  have hunitAt := @Filter.Eventually.self_of_nhds ℂ _ (x + t • (1 : ℂ))
    (fun z => (A z).re ^ 2 + (A z).im ^ 2 = 1) hunit
  have hd := horizontal_derivative_of_unit_frame (A (x + t • (1 : ℂ))) D
    hunitAt (orthogonal_of_locally_unit_hasFDerivAt hA hunit)
  change D 1 = (-(Complex.I * D (A (x + t • (1 : ℂ))) -
    D (Complex.I * A (x + t • (1 : ℂ)))).re) •
      (Complex.I * A (x + t • (1 : ℂ))) at hd
  have hcomp := hA.comp_hasDerivAt t (hasDerivAt_affine_line x 1 t)
  change HasDerivAt (fun s : ℝ => A (x + s • (1 : ℂ))) (D 1) t at hcomp
  rw [hbr] at hd
  rw [hd] at hcomp
  simpa only [Complex.real_smul, Complex.ofReal_neg, ← mul_assoc] using hcomp

/-- The horizontal ODE for the actual Lie bracket of two complex-coordinate fields. -/
theorem hasDerivAt_horizontal_of_bracket {A B : ℂ → ℂ} {x : ℂ} {t b : ℝ}
    {D : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt A D (x + t • (1 : ℂ)))
    (hunit : ∀ᶠ z in 𝓝 (x + t • (1 : ℂ)), (A z).re ^ 2 + (A z).im ^ 2 = 1)
    (hor : B =ᶠ[𝓝 (x + t • (1 : ℂ))] fun z => Complex.I * A z)
    (hbr : (VectorField.lieBracket ℝ A B (x + t • (1 : ℂ))).re = b) :
    HasDerivAt (fun s : ℝ => A (x + s • (1 : ℂ)))
      (-((b : ℂ)) * Complex.I * A (x + t • (1 : ℂ))) t := by
  have hB := (hA.const_mul Complex.I).congr_of_eventuallyEq hor
  change ((fderiv ℝ B (x + t • (1 : ℂ))) (A (x + t • (1 : ℂ))) -
      (fderiv ℝ A (x + t • (1 : ℂ))) (B (x + t • (1 : ℂ)))).re = b at hbr
  rw [hB.fderiv, hA.fderiv, hor.eq_of_nhds] at hbr
  refine hasDerivAt_horizontal_of_unit_frame hA hunit ?_
  simpa only [smul_apply, smul_eq_mul] using hbr

def frameDet (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem planar_orthonormal_orientation {a b : ℂ}
    (ha : a.re ^ 2 + a.im ^ 2 = 1) (hb : b.re ^ 2 + b.im ^ 2 = 1)
    (hab : a.re * b.re + a.im * b.im = 0) :
    (frameDet a b = 1 ∧ b = Complex.I * a) ∨
      (frameDet a b = -1 ∧ b = -(Complex.I * a)) := by
  have hd : frameDet a b ^ 2 = 1 := calc
    _ = (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) -
        (a.re * b.re + a.im * b.im) ^ 2 := by unfold frameDet; ring
    _ = 1 := by rw [ha, hb, hab]; norm_num
  have hprod : (frameDet a b - 1) * (frameDet a b + 1) = 0 := by nlinarith only [hd]
  have hvec : b = frameDet a b • (Complex.I * a) := by
    apply Complex.ext
    · simp [frameDet, Complex.mul_re]
      nlinarith [congrArg (fun x : ℝ => x * b.re) ha,
        congrArg (fun x : ℝ => x * a.re) hab]
    · simp [frameDet, Complex.mul_im]
      nlinarith [congrArg (fun x : ℝ => x * b.im) ha,
        congrArg (fun x : ℝ => x * a.im) hab]
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · have he : frameDet a b = 1 := by linarith
    exact Or.inl ⟨he, by simpa only [he, one_smul] using hvec⟩
  · have he : frameDet a b = -1 := by linarith
    exact Or.inr ⟨he, by simpa only [he, neg_one_smul] using hvec⟩


end Slot5Torus

open Filter Topology

namespace Slot5Torus

theorem no_half_bracket_on_closed_horizontal_lift (A B : ℂ → ℂ) (x : ℂ)
    (hA : ∀ t : ℝ, DifferentiableAt ℝ A (x + t • (1 : ℂ)))
    (hB : ∀ t : ℝ, DifferentiableAt ℝ B (x + t • (1 : ℂ)))
    (hunit : ∀ t : ℝ, ∀ᶠ z in 𝓝 (x + t • (1 : ℂ)),
      (A z).re ^ 2 + (A z).im ^ 2 = 1 ∧ (B z).re ^ 2 + (B z).im ^ 2 = 1 ∧
      (A z).re * (B z).re + (A z).im * (B z).im = 0)
    (hbr : ∀ t : ℝ, (VectorField.lieBracket ℝ A B (x + t • (1 : ℂ))).re = 1 / 2)
    (hret : A (x + (2 * Real.pi : ℝ) • (1 : ℂ)) = A (x + (0 : ℝ) • (1 : ℂ))) : False := by
  let p : ℝ → ℂ := fun t => x + t • (1 : ℂ)
  let d : ℝ → ℝ := fun t => frameDet (A (p t)) (B (p t))
  have hd (t : ℝ) : d t = 1 ∨ d t = -1 := by
    obtain ⟨h₁, h₂, h₃⟩ := (hunit t).self_of_nhds
    rcases planar_orthonormal_orientation h₁ h₂ h₃ with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hp (t : ℝ) : ContinuousAt p t := (hasDerivAt_affine_line x 1 t).continuousAt
  have hAd : Continuous (A ∘ p) := continuous_iff_continuousAt.mpr fun t => by
    have hc : ContinuousAt A (p t) := (hA t).continuousAt
    exact hc.comp (hp t)
  have hBd : Continuous (B ∘ p) := continuous_iff_continuousAt.mpr fun t => by
    have hc : ContinuousAt B (p t) := (hB t).continuousAt
    exact hc.comp (hp t)
  have hdc : Continuous d := by
    change Continuous (fun t => frameDet ((A ∘ p) t) ((B ∘ p) t))
    exact ((Complex.continuous_re.comp hAd).mul (Complex.continuous_im.comp hBd)).sub
      ((Complex.continuous_im.comp hAd).mul (Complex.continuous_re.comp hBd))
  have hsign (t : ℝ) : d t = d 0 := by
    by_contra ne
    have hz : (0 : ℝ) ∈ Set.uIcc (d t) (d 0) := by
      rcases hd t with ht | ht <;> rcases hd 0 with hzero | hzero <;>
        simp_all [Set.uIcc]
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hdc.continuousOn hz
    rcases hd s with h | h <;> linarith
  have h₀ : A (p 0) ≠ 0 := by
    have h := (hunit 0).self_of_nhds.1
    intro hz
    change (A (p 0)).re ^ 2 + (A (p 0)).im ^ 2 = 1 at h
    simp [hz] at h
  have exp_ne_one_of_sign (c : ℝ) (hc : c = 1 / 2 ∨ c = -(1 / 2)) :
      Complex.exp ((-(c : ℂ) * Complex.I) * (↑(2 * Real.pi) : ℂ)) ≠ 1 := by
    rcases hc with rfl | rfl
    · have heq : (-(↑(1 / 2 : ℝ) : ℂ) * Complex.I) * (↑(2 * Real.pi) : ℂ) =
          (↑(-Real.pi) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]
      intro h
      have hc : Circle.exp (-Real.pi) = 1 := Circle.coe_injective (by
        simpa only [Circle.coe_exp, Circle.coe_one] using h)
      rw [Circle.exp_neg, inv_eq_one] at hc
      exact Circle.exp_pi_ne_one hc
    · have heq : (-(↑(-(1 / 2) : ℝ) : ℂ) * Complex.I) * (↑(2 * Real.pi) : ℂ) =
          (↑Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [heq]
      intro h
      exact Circle.exp_pi_ne_one (Circle.coe_injective (by
        simpa only [Circle.coe_exp, Circle.coe_one] using h))
  rcases hd 0 with hpos | hneg
  · have hODE (t : ℝ) : HasDerivAt (A ∘ p) (-(↑(1 / 2 : ℝ) : ℂ) * Complex.I * A (p t)) t := by
      have hdet : ContinuousAt (fun z => frameDet (A z) (B z)) (p t) := by
        have ha := (hA t).continuousAt
        have hb := (hB t).continuousAt
        unfold frameDet
        fun_prop
      have ht : 0 < frameDet (A (p t)) (B (p t)) := by change 0 < d t; rw [hsign, hpos]; norm_num
      have hh : B =ᶠ[𝓝 (p t)] fun z => Complex.I * A z := by
        filter_upwards [hunit t, hdet.eventually (Ioi_mem_nhds ht)] with z hn hs
        rcases planar_orthonormal_orientation hn.1 hn.2.1 hn.2.2 with ⟨_, e⟩ | ⟨e, _⟩
        · exact e
        · exact (by linarith : False).elim
      exact hasDerivAt_horizontal_of_bracket (hA t).hasFDerivAt
        ((hunit t).mono fun _ hz => hz.1) hh (hbr t)
    exact exp_ne_one_of_sign _ (.inl rfl) (exp_eq_one_of_return_at hODE h₀ hret)
  · have hODE (t : ℝ) : HasDerivAt (A ∘ p) (-(↑(-(1 / 2) : ℝ) : ℂ) * Complex.I * A (p t)) t := by
      have hdet : ContinuousAt (fun z => frameDet (A z) (B z)) (p t) := by
        have ha := (hA t).continuousAt
        have hb := (hB t).continuousAt
        unfold frameDet
        fun_prop
      have ht : frameDet (A (p t)) (B (p t)) < 0 := by change d t < 0; rw [hsign, hneg]; norm_num
      have hh : (fun z => -B z) =ᶠ[𝓝 (p t)] fun z => Complex.I * A z := by
        filter_upwards [hunit t, hdet.eventually (Iio_mem_nhds ht)] with z hn hs
        rcases planar_orthonormal_orientation hn.1 hn.2.1 hn.2.2 with ⟨e, _⟩ | ⟨_, e⟩
        · exact (by linarith : False).elim
        · simp [e]
      have hnbr : (VectorField.lieBracket ℝ A (fun z => -B z) (p t)).re = -(1 / 2) := by
        have hb := VectorField.lieBracket_const_smul_right (𝕜 := ℝ) (c := -1)
          (V := A) (W := B) (hB t)
        have hh : (VectorField.lieBracket ℝ A (fun z => -B z) (p t)).re =
            -(VectorField.lieBracket ℝ A B (p t)).re := by
          change (VectorField.lieBracket ℝ A (-B) (x + t • (1 : ℂ))).re = _
          simpa only [p, Pi.smul_apply, neg_one_smul, Complex.neg_re, Pi.neg_apply] using
            congrArg Complex.re hb
        exact hh.trans (congrArg Neg.neg (hbr t))
      exact hasDerivAt_horizontal_of_bracket (hA t).hasFDerivAt
        ((hunit t).mono fun _ hz => hz.1) hh hnbr
    exact exp_ne_one_of_sign _ (.inr rfl) (exp_eq_one_of_return_at hODE h₀ hret)

end Slot5Torus

open scoped Manifold ContDiff Bundle
open Filter Set Topology

namespace Slot5Torus



noncomputable def liftField (A : TorusField) : ℂ → ℂ :=
  VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct complexCover A

private theorem liftField_sq (A : TorusField) (z : ℂ) :
    torusTangentSq (complexCover z) (A (complexCover z)) =
      (liftField A z).re ^ 2 + (liftField A z).im ^ 2 := by
  have h := complexCover_preserves_tangent_length z (liftField A z)
  have hinv : mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z (liftField A z) = A (complexCover z) :=
    (complexCover_mfderiv_isInvertible z).self_apply_inverse (A (complexCover z))
  rw [hinv] at h
  exact h

private theorem liftField_add (A B : TorusField) (z : ℂ) :
    liftField (fun q => A q + B q) z = liftField A z + liftField B z := by
  exact map_add (mfderiv 𝓘(ℝ, ℂ) circleProduct complexCover z).inverse _ _

private theorem liftField_differentiableAt (A : TorusField) (z : ℂ)
    (hA : ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) (complexCover z)) :
    DifferentiableAt ℝ (liftField A) z := by
  have h := hA.mpullback_vectorField_preimage (complexCover_smooth (n := 2)).contMDiffAt
    (complexCover_mfderiv_isInvertible z) (by norm_num)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by simp)

private theorem liftField_bracket (A B : TorusField) (z : ℂ)
    (hA : MDifferentiableAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) (complexCover z))
    (hB : MDifferentiableAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) (complexCover z)) :
    liftField (VectorField.mlieBracket circleProduct A B) z =
      VectorField.lieBracket ℝ (liftField A) (liftField B) z := by
  unfold liftField
  rw [VectorField.mpullback_mlieBracket hA hB (complexCover_smooth (n := 2)).contMDiffAt (by simp)]
  simp only [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ)
    (V := liftField A) (W := liftField B)) z

private theorem liftField_period (A : TorusField) (z : ℂ) :
    liftField A (z + (2 * Real.pi : ℝ)) = liftField A z := by
  unfold liftField VectorField.mpullback
  rw [complexCover_mfderiv_period, complexCover_period]
  rfl

private theorem liftField_horizontal (z : ℂ) : liftField horizontalField z = (1 / 2 : ℂ) := by
  unfold liftField VectorField.mpullback
  rw [horizontalField_cover]
  exact (complexCover_mfderiv_isInvertible z).inverse_apply_self (1 / 2 : ℂ)

private theorem avoid_finite_horizontal_circles (S : Set (Circle × Circle)) (hS : S.Finite) :
    ∃ y : ℝ, ∀ t : ℝ, complexCover ((y : ℂ) * Complex.I + t • (1 : ℂ)) ∉ S := by
  have hinj : Set.InjOn Circle.exp (Set.Ioo (0 : ℝ) 1) := by
    apply Circle.exp_injOn_of_forall_sub_mem_Ioo
    intro a ha b hb
    have hpi := Real.pi_gt_three
    exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hinf : (Circle.exp '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite zero_lt_one).image hinj
  obtain ⟨_, ⟨y, _, rfl⟩, hy⟩ := hinf.exists_notMem_finite (hS.image Prod.snd)
  refine ⟨y, fun t ht => hy ⟨_, ht, ?_⟩⟩
  change Circle.exp (((y : ℂ) * Complex.I + t • (1 : ℂ)).im) = Circle.exp y
  simp [Complex.mul_im]

/-- The standard flat torus has a smooth half-speed horizontal field which is
not the bracket of an orthonormal frame, even after removing finitely many points. -/
theorem horizontalField_not_unit_bracket
    (S : Set (Circle × Circle)) (hS : S.Finite) (A B : TorusField)
    (hA : ∀ q ∉ S, ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) q)
    (hB : ∀ q ∉ S, ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) q)
    (hON : ∀ q ∉ S, torusTangentSq q (A q) = 1 ∧ torusTangentSq q (B q) = 1 ∧
      torusTangentSq q (A q + B q) = 2)
    (hbr : ∀ q ∉ S, VectorField.mlieBracket circleProduct A B q = horizontalField q) : False := by
  obtain ⟨y, hy⟩ := avoid_finite_horizontal_circles S hS
  let x : ℂ := (y : ℂ) * Complex.I
  have hgood (z : ℂ) (hz : complexCover z ∉ S) :
      (liftField A z).re ^ 2 + (liftField A z).im ^ 2 = 1 ∧
      (liftField B z).re ^ 2 + (liftField B z).im ^ 2 = 1 ∧
      (liftField A z).re * (liftField B z).re + (liftField A z).im * (liftField B z).im = 0 := by
    have ha := (liftField_sq A z).symm.trans (hON _ hz).1
    have hb := (liftField_sq B z).symm.trans (hON _ hz).2.1
    have hc := (liftField_sq (fun q => A q + B q) z).symm.trans (hON _ hz).2.2
    rw [liftField_add, Complex.add_re, Complex.add_im] at hc
    exact ⟨ha, hb, by nlinarith⟩
  refine no_half_bracket_on_closed_horizontal_lift (liftField A) (liftField B) x
    (fun t => liftField_differentiableAt A _ (hA _ (hy t)))
    (fun t => liftField_differentiableAt B _ (hB _ (hy t))) ?_ ?_ ?_
  · intro t
    have ho : IsOpen (complexCover ⁻¹' Sᶜ) :=
      hS.isClosed.isOpen_compl.preimage (complexCover_smooth (n := 1)).continuous
    filter_upwards [ho.mem_nhds (hy t)] with z hz
    exact hgood z hz
  · intro t
    let z : ℂ := x + t • (1 : ℂ)
    have h := liftField_bracket A B z
      ((hA _ (hy t)).mdifferentiableAt (by simp)) ((hB _ (hy t)).mdifferentiableAt (by simp))
    have heq : liftField (VectorField.mlieBracket circleProduct A B) z = liftField horizontalField z := by
      unfold liftField VectorField.mpullback
      rw [hbr _ (hy t)]
    rw [← h, heq, liftField_horizontal]
    norm_num
  · simpa [Complex.real_smul] using liftField_period A x

/-- The global obstruction asked about in the author's clarification. -/
theorem flat_torus_global_obstruction :
    ∃ Z : TorusField,
      ContMDiff circleProduct
        (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∞
        (fun q => (⟨q, Z q⟩ : TangentBundle circleProduct (Circle × Circle))) ∧
      (∀ q, torusTangentSq q (Z q) = 1 / 4) ∧
      ∀ (S : Set (Circle × Circle)) (_ : S.Finite) (A B : TorusField),
        (∀ q ∉ S, ContMDiffAt circleProduct
          (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
          (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) q) →
        (∀ q ∉ S, ContMDiffAt circleProduct
          (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
          (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) q) →
        (∀ q ∉ S, torusTangentSq q (A q) = 1 ∧ torusTangentSq q (B q) = 1 ∧
          torusTangentSq q (A q + B q) = 2) →
        ¬ (∀ q ∉ S, VectorField.mlieBracket circleProduct A B q = Z q) := by
  refine ⟨horizontalField, horizontalField_smooth, ?_, horizontalField_not_unit_bracket⟩
  intro q
  obtain ⟨x, hx⟩ := Circle.exp_surjective q.1
  obtain ⟨y, hy⟩ := Circle.exp_surjective q.2
  let z : ℂ := Complex.equivRealProdCLM.symm (x, y)
  have hq : complexCover z = q := by
    unfold complexCover
    rw [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext hx hy
  rw [← hq, liftField_sq, liftField_horizontal]
  norm_num

end Slot5Torus


theorem OMA.solution : type_of% @OMA.S_mo_75390.main :=
  Slot5Torus.flat_torus_global_obstruction
