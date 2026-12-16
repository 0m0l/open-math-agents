import OMAStatements.S_mo_427457
import Mathlib

open scoped ContDiff Manifold

namespace OMA.D427457

open OMA.S_mo_427457

abbrev E : Type := EuclideanSpace ℝ (Fin 2)

abbrev SF : Type := SmoothFun 2 E

lemma jacobi_aux {A : Type*} [CommRing A] (X Y : A → A)
    (hXs : ∀ a b, X (a - b) = X a - X b) (hYs : ∀ a b, Y (a - b) = Y a - Y b)
    (hX : ∀ a b, X (a * b) = X a * b + a * X b) (hY : ∀ a b, Y (a * b) = Y a * b + a * Y b)
    (hc : ∀ a, X (Y a) = Y (X a)) (f g h : A) :
    X f * Y (X g * Y h - Y g * X h) - Y f * X (X g * Y h - Y g * X h) =
    (X (X f * Y g - Y f * X g) * Y h - Y (X f * Y g - Y f * X g) * X h) +
    (X g * Y (X f * Y h - Y f * X h) - Y g * X (X f * Y h - Y f * X h)) := by
  simp only [hXs, hYs, hX, hY, hc]
  ring

lemma cd (f : SF) : ContDiff ℝ ∞ (⇑f) := f.2.contDiff

lemma diff (f : SF) : Differentiable ℝ (⇑f) := (cd f).differentiable (by simp)

lemma cd' (f : SF) : ContDiff ℝ ∞ (fderiv ℝ (⇑f)) := (cd f).fderiv_right (m := ∞) (by simp)

-- The directional derivative along `v`, as a linear map on smooth functions.
noncomputable def D (v : E) : SF →ₗ[ℝ] SF where
  toFun f := ⟨fun p => fderiv ℝ (⇑f) p v, ((cd' f).clm_apply contDiff_const).contMDiff⟩
  map_add' f g := by
    ext p
    show fderiv ℝ (⇑(f + g)) p v = fderiv ℝ (⇑f) p v + fderiv ℝ (⇑g) p v
    rw [ContMDiffMap.coe_add, fderiv_add (diff f p) (diff g p)]
    rfl
  map_smul' c f := by
    ext p
    show fderiv ℝ (⇑(c • f)) p v = c • fderiv ℝ (⇑f) p v
    rw [ContMDiffMap.coe_smul, fderiv_const_smul (diff f p) c]
    rfl

lemma D_apply (v : E) (f : SF) (p : E) : D v f p = fderiv ℝ (⇑f) p v := rfl

lemma D_mul (v : E) (f g : SF) : D v (f * g) = D v f * g + f * D v g := by
  ext p
  simp only [D_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.add_apply, Pi.mul_apply]
  rw [fderiv_mul (diff f p) (diff g p)]
  simp
  ring

lemma D_comm (v w : E) (f : SF) : D v (D w f) = D w (D v f) := by
  ext p
  simp only [D_apply]
  have h1 : ∀ u : E, (⇑(D u f) : E → ℝ) = fun q => fderiv ℝ (⇑f) q u := fun u => rfl
  rw [h1, h1]
  have hd : DifferentiableAt ℝ (fderiv ℝ (⇑f)) p := (cd' f).differentiable (by simp) p
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact ((cd f).contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)).eq v w

noncomputable def e0 : E := EuclideanSpace.single 0 1

noncomputable def e1 : E := EuclideanSpace.single 1 1

-- The standard Poisson bracket on the plane.
noncomputable def B0 : SF →ₗ[ℝ] SF →ₗ[ℝ] SF :=
  (LinearMap.mul ℝ SF).compl₁₂ (D e0) (D e1) - (LinearMap.mul ℝ SF).compl₁₂ (D e1) (D e0)

lemma B0_apply (f g : SF) : B0 f g = D e0 f * D e1 g - D e1 f * D e0 g := rfl

lemma B0_poisson : IsPoissonBracket 2 E B0 where
  antisymm f g := by
    simp only [B0_apply]
    ring
  leibniz f g h := by
    simp only [B0_apply, D_mul]
    ring
  jacobi f g h := by
    simp only [B0_apply]
    exact jacobi_aux (fun a => D e0 a) (fun a => D e1 a) (fun a b => map_sub _ a b)
      (fun a b => map_sub _ a b) (D_mul e0) (D_mul e1) (D_comm e0 e1) f g h

noncomputable def xf : SF :=
  ⟨fun p => p 0, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff⟩

noncomputable def yf : SF :=
  ⟨fun p => p 1, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff⟩

lemma fderiv_coord (i : Fin 2) (p v : E) : fderiv ℝ (fun q : E => q i) p v = v i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).hasFDerivAt (x := p)
  have h2 : fderiv ℝ (fun q : E => q i) p = EuclideanSpace.proj (𝕜 := ℝ) i := h.fderiv
  rw [h2]
  rfl

lemma xf_apply (p : E) : xf p = p 0 := rfl

lemma yf_apply (p : E) : yf p = p 1 := rfl

lemma coe_xf : (⇑xf : E → ℝ) = fun p => p 0 := rfl

lemma coe_yf : (⇑yf : E → ℝ) = fun p => p 1 := rfl

lemma D_xf (v : E) : D v xf = (v 0) • (1 : SF) := by
  ext p
  rw [D_apply, coe_xf, fderiv_coord]
  simp

lemma D_yf (v : E) : D v yf = (v 1) • (1 : SF) := by
  ext p
  rw [D_apply, coe_yf, fderiv_coord]
  simp

lemma D0x : D e0 xf = 1 := by rw [D_xf]; simp [e0]

lemma D1x : D e1 xf = 0 := by rw [D_xf]; simp [e1]

lemma D0y : D e0 yf = 0 := by rw [D_yf]; simp [e0]

lemma D1y : D e1 yf = 1 := by rw [D_yf]; simp [e1]

lemma smoothH : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 0 + p.2 * p.1 1) := by
  have hx : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 0) :=
    xf.2.comp contMDiff_fst
  have hy : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : E × ℝ => p.1 1) :=
    yf.2.comp contMDiff_fst
  exact hx.add (contMDiff_snd.mul hy)

lemma poisson_self {B : SF →ₗ[ℝ] SF →ₗ[ℝ] SF} (hB : IsPoissonBracket 2 E B) (f : SF) :
    B f f = 0 := by
  have h := hB.antisymm f f
  ext p
  have h2 := congrArg (fun F : SF => F p) h
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at h2
  simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
  linarith

lemma poisson_one {B : SF →ₗ[ℝ] SF →ₗ[ℝ] SF} (hB : IsPoissonBracket 2 E B) (f : SF) :
    B 1 f = 0 := by
  have h := hB.leibniz f 1 1
  simp at h
  rw [hB.antisymm, h, neg_zero]

lemma const_of_D {f : SF} (h0 : D e0 f = 0) (h1 : D e1 f = 0) : f = (f 0) • (1 : SF) := by
  have hfd : ∀ p, fderiv ℝ (⇑f) p = 0 := by
    intro p
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
    intro i
    fin_cases i
    · have := congrArg (fun F : SF => F p) h0
      simpa [D_apply, e0] using this
    · have := congrArg (fun F : SF => F p) h1
      simpa [D_apply, e1] using this
  ext p
  simp
  exact is_const_of_fderiv_eq_zero (diff f) hfd p 0

end OMA.D427457

open OMA.D427457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427457.main) := by
  intro hmain
  obtain ⟨H₀, B, hB, -, hH⟩ := hmain 2 E B0 B0_poisson (fun p => p.1 0 + p.2 * p.1 1) smoothH
  have h0 : ∀ f, B0 xf f = B 0 H₀ f := hH 0 xf (by intro x; simp [xf_apply])
  have h1 : ∀ f, B0 (xf + yf) f = B 1 H₀ f :=
    hH 1 (xf + yf) (by intro x; rw [ContMDiffMap.coe_add]; simp [xf_apply, yf_apply])
  have a0 : B0 xf H₀ = 0 := by rw [h0, poisson_self (hB 0)]
  have a1 : B0 (xf + yf) H₀ = 0 := by rw [h1, poisson_self (hB 1)]
  have d1 : D e1 H₀ = 0 := by
    simpa [B0_apply, D0x, D1x] using a0
  have d0 : D e0 H₀ = 0 := by
    simpa [B0_apply, D0x, D1x, D0y, D1y, d1] using a1
  have hc := const_of_D d0 d1
  have b : B0 xf yf = 0 := by
    rw [h0, hc, map_smul, LinearMap.smul_apply, poisson_one (hB 0), smul_zero]
  have b2 : B0 xf yf = 1 := by
    simp [B0_apply, D0x, D1x, D0y, D1y]
  rw [b2] at b
  have := congrArg (fun F : SF => F 0) b
  simp at this
