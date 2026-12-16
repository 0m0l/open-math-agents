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
theorem q0 {u : ℝ → ℂ} {a : ℂ}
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

theorem q1 {u : ℝ → ℂ} {a : ℂ} {T : ℝ}
    (hu : ∀ t, HasDerivAt u (a * u t) t) (hu₀ : u 0 ≠ 0) (hret : u T = u 0) :
    Complex.exp (a * (T : ℂ)) = 1 := by
  have h := q0 hu T
  rw [hret] at h
  exact mul_right_cancel₀ hu₀ (by simpa only [one_mul] using h.symm)


end Slot5Torus

open scoped Manifold ContDiff

namespace Slot5Torus



theorem q2 (x v : ℝ) :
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

theorem q3 (x v : ℝ) :
    ‖circleTangentInclusion (Circle.exp x) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x v)‖ = |v| := by
  rw [q2, norm_smul, ← Circle.coe_exp, norm_mul]
  simp

/-- The standard circle covering has nonzero tangent derivative. -/
theorem q4 (x : ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  let E := circleTangentInclusion (Circle.exp x)
  change Function.Injective D
  intro a b hab
  have hv := (q2 x a).symm.trans
    ((congrArg E hab).trans (q2 x b))
  rw [← sub_eq_zero, ← sub_smul] at hv
  rcases smul_eq_zero.mp hv with h | h
  · exact sub_eq_zero.mp h
  · exact (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h).elim

noncomputable abbrev q5 := 𝓘(ℝ, ℝ × ℝ)


noncomputable def q6 : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp

theorem q7 (p : ℝ × ℝ) :
    q6 p = (AddCircle.homeomorphCircle' p.1, AddCircle.homeomorphCircle' p.2) :=
  rfl

theorem q8 {n : ℕ∞ω} : ContMDiff q5 circleProduct n q6 := by
  rw [q5, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_circleExp.prodMap contMDiff_circleExp

/-- The two components of the derivative of the standard product covering. -/
theorem q9 (p : ℝ × ℝ) :
    mfderiv q5 circleProduct q6 p =
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.1).prodMap
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.2) := by
  have h : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) 1 Circle.exp := contMDiff_circleExp
  rw [q5, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact mfderiv_prodMap (h.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))



theorem q10 (p v : ℝ × ℝ) :
    torusTangentSq (q6 p) (mfderiv q5 circleProduct q6 p v) =
      v.1 ^ 2 + v.2 ^ 2 := by
  rw [q9]
  change ‖circleTangentInclusion (Circle.exp p.1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.1 v.1)‖ ^ 2 +
      ‖circleTangentInclusion (Circle.exp p.2)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp p.2 v.2)‖ ^ 2 = _
  simp only [q3, sq_abs]

theorem q11 (z : Circle) :
    Function.Injective (circleTangentInclusion z) := by
  let := finrank_real_complex_fact'
  exact injective_mvfderiv_subtypeVal_sphere (n := 1) z

theorem q12 (x : ℝ) :
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp (x + 2 * Real.pi) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  let D₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp (x + 2 * Real.pi)
  let D₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  change D₁ = D₀
  apply ContinuousLinearMap.ext
  intro v
  apply q11 (Circle.exp x)
  have h : Circle.exp (x + 2 * Real.pi) = Circle.exp x := Circle.exp_add_two_pi x
  have hcomplex : Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
    simpa only [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ)) h
  have hleft := (q2 (x + 2 * Real.pi) v).trans
    (congrArg (fun z : ℂ => v • (z * Complex.I)) hcomplex)
  rw [h] at hleft
  exact hleft.trans (q2 x v).symm

theorem q13 (x : ℝ) :
    Function.Surjective (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) Circle.exp x
  have hd : Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := D.toLinearMap)).mp (q4 x)


theorem q14 (p : ℝ × ℝ) :
    Function.Bijective (mfderiv q5 circleProduct q6 p) := by
  rw [q9]
  constructor
  · intro a b h
    exact Prod.ext (q4 p.1 (congrArg Prod.fst h))
      (q4 p.2 (congrArg Prod.snd h))
  · intro v
    obtain ⟨a, ha⟩ := q13 p.1 v.1
    obtain ⟨b, hb⟩ := q13 p.2 v.2
    exact ⟨(a, b), Prod.ext ha hb⟩

theorem q15 (p : ℝ × ℝ) :
    (mfderiv q5 circleProduct q6 p).IsInvertible := by
  let D : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv q5 circleProduct q6 p
  have h : Function.Bijective D := q14 p
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩


end Slot5Torus

open scoped Manifold ContDiff

namespace Slot5Torus

noncomputable def q16 : ℂ → Circle × Circle := q6 ∘ Complex.equivRealProdCLM

theorem q17 {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, ℂ) circleProduct n q16 :=
  q8.comp Complex.equivRealProdCLM.contDiff.contMDiff

theorem q18 (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z =
    (mfderiv q5 circleProduct q6 (Complex.equivRealProdCLM z)).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) q5 Complex.equivRealProdCLM z :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  have hg := (q8 (n := 1)).mdifferentiableAt (by simp)
    (x := Complex.equivRealProdCLM z)
  let D : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    mfderiv q5 circleProduct q6 (Complex.equivRealProdCLM z)
  unfold q16
  rw [mfderiv_comp z hg hf]
  have hD : mfderiv 𝓘(ℝ, ℂ) q5 Complex.equivRealProdCLM z =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
    rw [q5, mfderiv_eq_fderiv]
    exact (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℝ × ℝ => D.comp L) hD

theorem q19 (z v : ℂ) :
    torusTangentSq (q16 z) (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z v) =
      v.re ^ 2 + v.im ^ 2 := by
  rw [q18]
  exact q10 (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM v)

theorem q20 (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z).IsInvertible := by
  rw [q18]
  exact (q15 _).comp ContinuousLinearMap.isInvertible_equiv

theorem q21 (z : ℂ) : q16 (z + (2 * Real.pi : ℝ)) = q16 z := by
  change (Circle.exp (z + (2 * Real.pi : ℝ)).re, Circle.exp (z + (2 * Real.pi : ℝ)).im) =
    (Circle.exp z.re, Circle.exp z.im)
  simp

theorem q22 (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 (z + (2 * Real.pi : ℝ)) :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
    (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z :
      ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  rw [q18, q18, q9, q9]
  have hr : (Complex.equivRealProdCLM (z + (2 * Real.pi : ℝ))).1 = z.re + 2 * Real.pi := by
    change (z + (2 * Real.pi : ℝ)).re = _
    simp
  have hi : (Complex.equivRealProdCLM (z + (2 * Real.pi : ℝ))).2 = z.im := by
    change (z + (2 * Real.pi : ℝ)).im = _
    simp
  rw [hr, hi, q12]
  rfl

end Slot5Torus

open scoped Manifold ContDiff Bundle
open Bundle

namespace Slot5Torus

theorem q23 (u v : ℂ) : q16 (u + v) = q16 u * q16 v := by
  change (Circle.exp (u + v).re, Circle.exp (u + v).im) =
    (Circle.exp u.re * Circle.exp v.re, Circle.exp u.im * Circle.exp v.im)
  simp [Circle.exp_add]

theorem q24 : q16 0 = 1 := by
  change (Circle.exp (0 : ℂ).re, Circle.exp (0 : ℂ).im) = (1, 1)
  simp

/-- The invariant half-speed horizontal field on the standard circle product. -/
noncomputable def q25 (z : Circle × Circle) : TangentSpace circleProduct z :=
  mulInvariantVectorField
    (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 0 (1 / 2 : ℂ)) z

theorem q26 : ContMDiff circleProduct
    (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∞
    (fun z : Circle × Circle => (⟨z, q25 z⟩ :
      TangentBundle circleProduct (Circle × Circle))) := by
  let G := Circle × Circle
  let E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let v : GroupLieAlgebra circleProduct G :=
    mfderiv 𝓘(ℝ, ℂ) circleProduct q16 0 (1 / 2 : ℂ)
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
  have hEq : (fun z : G => (⟨z, q25 z⟩ : TangentBundle circleProduct G)) =
      (F₃ ∘ F₂) ∘ F₁ := by
    funext z
    change Bundle.TotalSpace.mk' E z (q25 z) =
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

theorem q27 (z : ℂ) :
    q25 (q16 z) = mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z (1 / 2 : ℂ) := by
  let tr : ℂ → ℂ := fun v => z + v
  let ml : Circle × Circle → Circle × Circle := fun v => q16 z * v
  have htr : HasFDerivAt tr (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).const_add z
  have hml : ContMDiff circleProduct circleProduct 1 ml := contMDiff_const.mul contMDiff_id
  have hq : ContMDiff 𝓘(ℝ, ℂ) circleProduct 1 q16 := q17
  have heq : q16 ∘ tr = ml ∘ q16 := funext (q23 z)
  have hl := mfderiv_comp (0 : ℂ)
    (hq.mdifferentiableAt (by simp) (x := tr 0)) htr.differentiableAt.mdifferentiableAt
  have hr := mfderiv_comp (0 : ℂ) (hml.mdifferentiableAt (by simp) (x := q16 0))
    (hq.mdifferentiableAt (by simp) (x := 0))
  have ht : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) tr 0 = ContinuousLinearMap.id ℝ ℂ :=
    htr.hasMFDerivAt.mfderiv
  rw [heq, hr, ht] at hl
  have hz : tr 0 = z := by simp [tr]
  rw [hz, q24] at hl
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
    L (1 / 2)) hl

end Slot5Torus

namespace Slot5Torus

private def q28 (u : ℂ) : ℂ := Complex.I * u

private def q29 (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

private theorem q30 {u w : ℂ}
    (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (hw : u.re * w.re + u.im * w.im = 0) :
    w = q29 u w • q28 u := by
  apply Complex.ext
  · simp [q29, q28, Complex.mul_re]
    nlinarith [congrArg (fun x : ℝ => x * w.re) hu,
      congrArg (fun x : ℝ => x * u.re) hw]
  · simp [q29, q28, Complex.mul_im]
    nlinarith [congrArg (fun x : ℝ => x * w.im) hu,
      congrArg (fun x : ℝ => x * u.im) hw]

private theorem q31 {u : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) :
    (1 : ℂ) = u.re • u - u.im • q28 u := by
  apply Complex.ext
  · simp [q28, Complex.mul_re]
    nlinarith
  · simp [q28, Complex.mul_im]
    ring

/-- The horizontal derivative of the first vector of a positively oriented
orthonormal frame is determined by the horizontal component of its bracket. -/
theorem q32 (u : ℂ) (D : ℂ →L[ℝ] ℂ)
    (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (hnorm : ∀ v, u.re * (D v).re + u.im * (D v).im = 0) :
    D 1 = (-(q28 (D u) - D (q28 u)).re) • q28 u := by
  have hA := q30 hu (hnorm u)
  have hB := q30 hu (hnorm (q28 u))
  have hturn (r : ℝ) : q28 (r • q28 u) = -(r • u) := by
    apply Complex.ext <;> simp [q28, Complex.mul_re, Complex.mul_im]
  have hR (r : ℝ) : (q28 (r • q28 u)).re = -(r * u.re) := by
    rw [hturn]
    simp
  have hbr : (q28 (D u) - D (q28 u)).re =
      -(q29 u (D u) * u.re) + q29 u (D (q28 u)) * u.im := by
    have ha : (q28 (D u)).re = -(q29 u (D u) * u.re) := by
      conv_lhs => rw [hA]
      exact hR _
    have hb : (D (q28 u)).re = -(q29 u (D (q28 u)) * u.im) := by
      conv_lhs => rw [hB]
      simp [q28, Complex.mul_re]
    rw [Complex.sub_re, ha, hb]
    ring
  have hD : D 1 = u.re • D u - u.im • D (q28 u) := by
    conv_lhs => rw [q31 hu]
    rw [map_sub, map_smul, map_smul]
  rw [hD]
  conv_lhs => rw [hA, hB, smul_smul, smul_smul, ← sub_smul]
  rw [hbr]
  congr 1
  ring

end Slot5Torus

open Filter Topology

namespace Slot5Torus

theorem q33 {f : ℝ → ℂ} {t : ℝ} {w : ℂ}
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

theorem q34 (x v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id t).smul_const v).const_add x)

theorem q35 {A : ℂ → ℂ} {x : ℂ}
    {D : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt A D x)
    (hunit : ∀ᶠ z in 𝓝 x, (A z).re ^ 2 + (A z).im ^ 2 = 1) (v : ℂ) :
    (A x).re * (D v).re + (A x).im * (D v).im = 0 := by
  have hline := q34 x v 0
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have hc := hline.continuousAt
    change Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 (x + (0 : ℝ) • v)) at hc
    simpa only [zero_smul, add_zero] using hc
  have hA' : HasFDerivAt A D (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hA
  have hcomp := hA'.comp_hasDerivAt 0 hline
  have h := q33 hcomp (ht.eventually hunit)
  simpa only [Function.comp_apply, zero_smul, add_zero] using h

/-- Horizontal restriction of an oriented unit frame to a lifted straight line. -/
theorem q36 {A : ℂ → ℂ} {x : ℂ} {t b : ℝ}
    {D : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt A D (x + t • (1 : ℂ)))
    (hunit : ∀ᶠ z in 𝓝 (x + t • (1 : ℂ)), (A z).re ^ 2 + (A z).im ^ 2 = 1)
    (hbr : (Complex.I * D (A (x + t • (1 : ℂ))) -
      D (Complex.I * A (x + t • (1 : ℂ)))).re = b) :
    HasDerivAt (fun s : ℝ => A (x + s • (1 : ℂ)))
      (-((b : ℂ)) * Complex.I * A (x + t • (1 : ℂ))) t := by
  have hunitAt := @Filter.Eventually.self_of_nhds ℂ _ (x + t • (1 : ℂ))
    (fun z => (A z).re ^ 2 + (A z).im ^ 2 = 1) hunit
  have hd := q32 (A (x + t • (1 : ℂ))) D
    hunitAt (q35 hA hunit)
  change D 1 = (-(Complex.I * D (A (x + t • (1 : ℂ))) -
    D (Complex.I * A (x + t • (1 : ℂ)))).re) •
      (Complex.I * A (x + t • (1 : ℂ))) at hd
  have hcomp := hA.comp_hasDerivAt t (q34 x 1 t)
  change HasDerivAt (fun s : ℝ => A (x + s • (1 : ℂ))) (D 1) t at hcomp
  rw [hbr] at hd
  rw [hd] at hcomp
  simpa only [Complex.real_smul, Complex.ofReal_neg, ← mul_assoc] using hcomp

/-- The horizontal ODE for the actual Lie bracket of two complex-coordinate fields. -/
theorem q37 {A B : ℂ → ℂ} {x : ℂ} {t b : ℝ}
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
  refine q36 hA hunit ?_
  simpa only [smul_apply, smul_eq_mul] using hbr

def q38 (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem q39 {a b : ℂ}
    (ha : a.re ^ 2 + a.im ^ 2 = 1) (hb : b.re ^ 2 + b.im ^ 2 = 1)
    (hab : a.re * b.re + a.im * b.im = 0) :
    (q38 a b = 1 ∧ b = Complex.I * a) ∨
      (q38 a b = -1 ∧ b = -(Complex.I * a)) := by
  have hd : q38 a b ^ 2 = 1 := calc
    _ = (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) -
        (a.re * b.re + a.im * b.im) ^ 2 := by unfold q38; ring
    _ = 1 := by rw [ha, hb, hab]; norm_num
  have hprod : (q38 a b - 1) * (q38 a b + 1) = 0 := by nlinarith only [hd]
  have hvec : b = q38 a b • (Complex.I * a) := by
    apply Complex.ext
    · simp [q38, Complex.mul_re]
      nlinarith [congrArg (fun x : ℝ => x * b.re) ha,
        congrArg (fun x : ℝ => x * a.re) hab]
    · simp [q38, Complex.mul_im]
      nlinarith [congrArg (fun x : ℝ => x * b.im) ha,
        congrArg (fun x : ℝ => x * a.im) hab]
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · have he : q38 a b = 1 := by linarith
    exact Or.inl ⟨he, by simpa only [he, one_smul] using hvec⟩
  · have he : q38 a b = -1 := by linarith
    exact Or.inr ⟨he, by simpa only [he, neg_one_smul] using hvec⟩


end Slot5Torus

open Filter Topology

namespace Slot5Torus

theorem q40 (A B : ℂ → ℂ) (x : ℂ)
    (hA : ∀ t : ℝ, DifferentiableAt ℝ A (x + t • (1 : ℂ)))
    (hB : ∀ t : ℝ, DifferentiableAt ℝ B (x + t • (1 : ℂ)))
    (hunit : ∀ t : ℝ, ∀ᶠ z in 𝓝 (x + t • (1 : ℂ)),
      (A z).re ^ 2 + (A z).im ^ 2 = 1 ∧ (B z).re ^ 2 + (B z).im ^ 2 = 1 ∧
      (A z).re * (B z).re + (A z).im * (B z).im = 0)
    (hbr : ∀ t : ℝ, (VectorField.lieBracket ℝ A B (x + t • (1 : ℂ))).re = 1 / 2)
    (hret : A (x + (2 * Real.pi : ℝ) • (1 : ℂ)) = A (x + (0 : ℝ) • (1 : ℂ))) : False := by
  let p : ℝ → ℂ := fun t => x + t • (1 : ℂ)
  let d : ℝ → ℝ := fun t => q38 (A (p t)) (B (p t))
  have hd (t : ℝ) : d t = 1 ∨ d t = -1 := by
    obtain ⟨h₁, h₂, h₃⟩ := (hunit t).self_of_nhds
    rcases q39 h₁ h₂ h₃ with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hp (t : ℝ) : ContinuousAt p t := (q34 x 1 t).continuousAt
  have hAd : Continuous (A ∘ p) := continuous_iff_continuousAt.mpr fun t => by
    have hc : ContinuousAt A (p t) := (hA t).continuousAt
    exact hc.comp (hp t)
  have hBd : Continuous (B ∘ p) := continuous_iff_continuousAt.mpr fun t => by
    have hc : ContinuousAt B (p t) := (hB t).continuousAt
    exact hc.comp (hp t)
  have hdc : Continuous d := by
    change Continuous (fun t => q38 ((A ∘ p) t) ((B ∘ p) t))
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
      have hdet : ContinuousAt (fun z => q38 (A z) (B z)) (p t) := by
        have ha := (hA t).continuousAt
        have hb := (hB t).continuousAt
        unfold q38
        fun_prop
      have ht : 0 < q38 (A (p t)) (B (p t)) := by change 0 < d t; rw [hsign, hpos]; norm_num
      have hh : B =ᶠ[𝓝 (p t)] fun z => Complex.I * A z := by
        filter_upwards [hunit t, hdet.eventually (Ioi_mem_nhds ht)] with z hn hs
        rcases q39 hn.1 hn.2.1 hn.2.2 with ⟨_, e⟩ | ⟨e, _⟩
        · exact e
        · exact (by linarith : False).elim
      exact q37 (hA t).hasFDerivAt
        ((hunit t).mono fun _ hz => hz.1) hh (hbr t)
    exact exp_ne_one_of_sign _ (.inl rfl) (q1 hODE h₀ hret)
  · have hODE (t : ℝ) : HasDerivAt (A ∘ p) (-(↑(-(1 / 2) : ℝ) : ℂ) * Complex.I * A (p t)) t := by
      have hdet : ContinuousAt (fun z => q38 (A z) (B z)) (p t) := by
        have ha := (hA t).continuousAt
        have hb := (hB t).continuousAt
        unfold q38
        fun_prop
      have ht : q38 (A (p t)) (B (p t)) < 0 := by change d t < 0; rw [hsign, hneg]; norm_num
      have hh : (fun z => -B z) =ᶠ[𝓝 (p t)] fun z => Complex.I * A z := by
        filter_upwards [hunit t, hdet.eventually (Iio_mem_nhds ht)] with z hn hs
        rcases q39 hn.1 hn.2.1 hn.2.2 with ⟨e, _⟩ | ⟨_, e⟩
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
      exact q37 (hA t).hasFDerivAt
        ((hunit t).mono fun _ hz => hz.1) hh hnbr
    exact exp_ne_one_of_sign _ (.inr rfl) (q1 hODE h₀ hret)

end Slot5Torus

open scoped Manifold ContDiff Bundle
open Filter Set Topology

namespace Slot5Torus



noncomputable def q41 (A : TorusField) : ℂ → ℂ :=
  VectorField.mpullback 𝓘(ℝ, ℂ) circleProduct q16 A

private theorem q42 (A : TorusField) (z : ℂ) :
    torusTangentSq (q16 z) (A (q16 z)) =
      (q41 A z).re ^ 2 + (q41 A z).im ^ 2 := by
  have h := q19 z (q41 A z)
  have hinv : mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z (q41 A z) = A (q16 z) :=
    (q20 z).self_apply_inverse (A (q16 z))
  rw [hinv] at h
  exact h

private theorem q43 (A B : TorusField) (z : ℂ) :
    q41 (fun q => A q + B q) z = q41 A z + q41 B z := by
  exact map_add (mfderiv 𝓘(ℝ, ℂ) circleProduct q16 z).inverse _ _

private theorem q44 (A : TorusField) (z : ℂ)
    (hA : ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) (q16 z)) :
    DifferentiableAt ℝ (q41 A) z := by
  have h := hA.mpullback_vectorField_preimage (q17 (n := 2)).contMDiffAt
    (q20 z) (by norm_num)
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp h).differentiableAt (by simp)

private theorem q45 (A B : TorusField) (z : ℂ)
    (hA : MDifferentiableAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) (q16 z))
    (hB : MDifferentiableAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) (q16 z)) :
    q41 (VectorField.mlieBracket circleProduct A B) z =
      VectorField.lieBracket ℝ (q41 A) (q41 B) z := by
  unfold q41
  rw [VectorField.mpullback_mlieBracket hA hB (q17 (n := 2)).contMDiffAt (by simp)]
  simp only [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ)
    (V := q41 A) (W := q41 B)) z

private theorem q46 (A : TorusField) (z : ℂ) :
    q41 A (z + (2 * Real.pi : ℝ)) = q41 A z := by
  unfold q41 VectorField.mpullback
  rw [q22, q21]
  rfl

private theorem q47 (z : ℂ) : q41 q25 z = (1 / 2 : ℂ) := by
  unfold q41 VectorField.mpullback
  rw [q27]
  exact (q20 z).inverse_apply_self (1 / 2 : ℂ)

private theorem q48 (S : Set (Circle × Circle)) (hS : S.Finite) :
    ∃ y : ℝ, ∀ t : ℝ, q16 ((y : ℂ) * Complex.I + t • (1 : ℂ)) ∉ S := by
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
theorem q49
    (S : Set (Circle × Circle)) (hS : S.Finite) (A B : TorusField)
    (hA : ∀ q ∉ S, ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, A q⟩ : TangentBundle circleProduct (Circle × Circle))) q)
    (hB : ∀ q ∉ S, ContMDiffAt circleProduct
      (circleProduct.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) 1
      (fun q => (⟨q, B q⟩ : TangentBundle circleProduct (Circle × Circle))) q)
    (hON : ∀ q ∉ S, torusTangentSq q (A q) = 1 ∧ torusTangentSq q (B q) = 1 ∧
      torusTangentSq q (A q + B q) = 2)
    (hbr : ∀ q ∉ S, VectorField.mlieBracket circleProduct A B q = q25 q) : False := by
  obtain ⟨y, hy⟩ := q48 S hS
  let x : ℂ := (y : ℂ) * Complex.I
  have hgood (z : ℂ) (hz : q16 z ∉ S) :
      (q41 A z).re ^ 2 + (q41 A z).im ^ 2 = 1 ∧
      (q41 B z).re ^ 2 + (q41 B z).im ^ 2 = 1 ∧
      (q41 A z).re * (q41 B z).re + (q41 A z).im * (q41 B z).im = 0 := by
    have ha := (q42 A z).symm.trans (hON _ hz).1
    have hb := (q42 B z).symm.trans (hON _ hz).2.1
    have hc := (q42 (fun q => A q + B q) z).symm.trans (hON _ hz).2.2
    rw [q43, Complex.add_re, Complex.add_im] at hc
    exact ⟨ha, hb, by nlinarith⟩
  refine q40 (q41 A) (q41 B) x
    (fun t => q44 A _ (hA _ (hy t)))
    (fun t => q44 B _ (hB _ (hy t))) ?_ ?_ ?_
  · intro t
    have ho : IsOpen (q16 ⁻¹' Sᶜ) :=
      hS.isClosed.isOpen_compl.preimage (q17 (n := 1)).continuous
    filter_upwards [ho.mem_nhds (hy t)] with z hz
    exact hgood z hz
  · intro t
    let z : ℂ := x + t • (1 : ℂ)
    have h := q45 A B z
      ((hA _ (hy t)).mdifferentiableAt (by simp)) ((hB _ (hy t)).mdifferentiableAt (by simp))
    have heq : q41 (VectorField.mlieBracket circleProduct A B) z = q41 q25 z := by
      unfold q41 VectorField.mpullback
      rw [hbr _ (hy t)]
    rw [← h, heq, q47]
    norm_num
  · simpa [Complex.real_smul] using q46 A x

/-- The global obstruction asked about in the author's clarification. -/
theorem q50 :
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
  refine ⟨q25, q26, ?_, q49⟩
  intro q
  obtain ⟨x, hx⟩ := Circle.exp_surjective q.1
  obtain ⟨y, hy⟩ := Circle.exp_surjective q.2
  let z : ℂ := Complex.equivRealProdCLM.symm (x, y)
  have hq : q16 z = q := by
    unfold q16
    rw [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext hx hy
  rw [← hq, q42, q47]
  norm_num

end Slot5Torus


theorem OMA.solution : type_of% @OMA.S_mo_75390.main :=
  Slot5Torus.q50
