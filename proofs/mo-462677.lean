import OMAStatements.S_mo_462677
import Mathlib

open scoped ComplexOrder InnerProductSpace

namespace OMA.W462677

variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def Bf (K : G → G → H →L[ℂ] H) (f g : G →₀ H) : ℂ :=
  f.sum fun s u => g.sum fun t v => ⟪K s t v, u⟫_ℂ

theorem Bf_add_left (K : G → G → H →L[ℂ] H) (f₁ f₂ g : G →₀ H) :
    Bf K (f₁ + f₂) g = Bf K f₁ g + Bf K f₂ g := by
  unfold Bf
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s u₁ u₂
    rw [← Finsupp.sum_add]
    simp

theorem Bf_add_right (K : G → G → H →L[ℂ] H) (f g₁ g₂ : G →₀ H) :
    Bf K f (g₁ + g₂) = Bf K f g₁ + Bf K f g₂ := by
  unfold Bf
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro s _
  rw [Finsupp.sum_add_index']
  · intro t; simp
  · intro t v₁ v₂
    simp

theorem Bf_smul_right (K : G → G → H →L[ℂ] H) (f g : G →₀ H) (c : ℂ) :
    Bf K f (c • g) = (starRingEnd ℂ) c * Bf K f g := by
  have hs : ∀ s u, (c • g).sum (fun t v => ⟪K s t v, u⟫_ℂ) =
      (starRingEnd ℂ) c * g.sum (fun t v => ⟪K s t v, u⟫_ℂ) := by
    intro s u
    rw [Finsupp.sum_smul_index' (by simp)]
    simp only [Finsupp.sum, Finset.mul_sum, map_smul, inner_smul_left]
  unfold Bf
  simp only [hs]
  simp only [Finsupp.sum, Finset.mul_sum]

theorem Bf_smul_left (K : G → G → H →L[ℂ] H) (f g : G →₀ H) (c : ℂ) :
    Bf K (c • f) g = c * Bf K f g := by
  unfold Bf
  rw [Finsupp.sum_smul_index' (by simp)]
  simp only [Finsupp.sum, Finset.mul_sum, inner_smul_right]

theorem Bf_single (K : G → G → H →L[ℂ] H) (s t : G) (u v : H) :
    Bf K (Finsupp.single s u) (Finsupp.single t v) = ⟪K s t v, u⟫_ℂ := by
  unfold Bf
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · rw [Finsupp.sum_single_index] <;> simp

theorem Bf_symm (K : G → G → H →L[ℂ] H) (hQ : ∀ f, (Bf K f f).im = 0) (f g : G →₀ H) :
    Bf K f g = (starRingEnd ℂ) (Bf K g f) := by
  have h1 := hQ (f + g)
  have h2 := hQ (f + Complex.I • g)
  have hf := hQ f
  have hg := hQ g
  rw [Bf_add_left, Bf_add_right, Bf_add_right] at h1
  rw [Bf_add_left, Bf_add_right, Bf_add_right, Bf_smul_left, Bf_smul_left, Bf_smul_right,
    Bf_smul_right] at h2
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.mul_re] at h1 h2
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

end OMA.W462677

open scoped ComplexOrder InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  constructor
  · intro hpd
    let K : Matrix G G (H →L[ℂ] H) := Matrix.of fun s t => φ (star s * t)
    have hQ : ∀ f, (OMA.W462677.Bf (fun s t => φ (star s * t)) f f).im = 0 := by
      intro f
      have := hpd f
      exact ((Complex.nonneg_iff.mp this).2).symm
    have hHerm : K.IsHermitian := by
      refine Matrix.ext fun s t => ContinuousLinearMap.ext fun v => ?_
      apply ext_inner_right ℂ
      intro u
      simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      have := OMA.W462677.Bf_symm _ hQ (Finsupp.single s u) (Finsupp.single t v)
      rw [OMA.W462677.Bf_single, OMA.W462677.Bf_single] at this
      rw [← inner_conj_symm, ← this]
    have hpos : K.PosSemidef := by
      have htf := (RKHS.posSemidef_tfae (K := K)).out 2 0
      refine htf.mp ⟨hHerm, fun vv => ?_⟩
      have := hpd vv
      rw [Finsupp.sum_comm]
      exact (Complex.nonneg_iff.mp this).1
    have : Fact K.PosSemidef := ⟨hpos⟩
    refine ⟨RKHS.OfKernel K, inferInstance, inferInstance, inferInstance,
      fun s => RKHS.kerFun (RKHS.OfKernel K) s, ?_⟩
    intro s t
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  · rintro ⟨K, _, _, _, V, hV⟩ f
    have e : (f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
        ⟪f.sum fun t v => V t v, f.sum fun s u => V s u⟫_ℂ := by
      rw [Finsupp.inner_sum]
      apply Finsupp.sum_congr
      intro s _
      rw [Finsupp.sum_inner]
      apply Finsupp.sum_congr
      intro t _
      rw [hV, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [e]
    exact Complex.nonneg_iff.mpr ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩

