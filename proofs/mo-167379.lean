import OMAStatements.S_mo_167379
import Mathlib

namespace OMA.P167379
open Module

lemma exists_equiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (f g : V →ₗ[K] W)
    (h : LinearMap.range f = LinearMap.range g) : ∃ Q : V ≃ₗ[K] V, ∀ x, f (Q x) = g x := by
  obtain ⟨Cf, hf⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨Cg, hg⟩ := (LinearMap.ker g).exists_isCompl
  let θf : Cf ≃ₗ[K] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker f) Cf hf).symm ≪≫ₗ f.quotKerEquivRange
  let θg : Cg ≃ₗ[K] LinearMap.range g :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker g) Cg hg).symm ≪≫ₗ g.quotKerEquivRange
  have hθf : ∀ c, (θf c : W) = f c := fun c => by simp [θf]
  have hθg : ∀ c, (θg c : W) = g c := fun c => by simp [θg]
  let φ : Cg ≃ₗ[K] Cf := θg ≪≫ₗ LinearEquiv.ofEq _ _ h.symm ≪≫ₗ θf.symm
  have hφ : ∀ c, f (φ c) = g c := by
    intro c
    rw [← hθf, ← hθg]
    simp [φ]
  have hfr : finrank K (LinearMap.ker g) = finrank K (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [h] at h1
    omega
  let ψ : LinearMap.ker g ≃ₗ[K] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hfr
  let Q : V ≃ₗ[K] V := (Submodule.prodEquivOfIsCompl Cg (LinearMap.ker g) hg.symm).symm ≪≫ₗ
    φ.prodCongr ψ ≪≫ₗ Submodule.prodEquivOfIsCompl Cf (LinearMap.ker f) hf.symm
  refine ⟨Q, fun x => ?_⟩
  set y := (Submodule.prodEquivOfIsCompl Cg (LinearMap.ker g) hg.symm).symm x with hy
  have hx : x = (y.1 : V) + y.2 := by
    rw [← Submodule.coe_prodEquivOfIsCompl' Cg (LinearMap.ker g) hg.symm, hy,
      LinearEquiv.apply_symm_apply]
  have hQ : Q x = (φ y.1 : V) + ψ y.2 := by
    simp only [Q, LinearEquiv.trans_apply, ← hy, LinearEquiv.prodCongr_apply,
      Submodule.coe_prodEquivOfIsCompl']
  have hk1 : f (ψ y.2) = 0 := (ψ y.2).2
  have hk2 : g (y.2 : V) = 0 := y.2.2
  rw [hQ, map_add, hk1, add_zero, hφ]
  conv_rhs => rw [hx]
  rw [map_add, hk2, add_zero]

end OMA.P167379

theorem OMA.solution : type_of% @OMA.S_mo_167379.main := by
  intro m n M edge
  constructor
  · rintro ⟨P, hP, hedge⟩
    refine ⟨(P * M).row, hedge, ?_⟩
    rw [← range_vecMulLinear, ← range_vecMulLinear]
    have hcomp : (P * M).vecMulLinear = M.vecMulLinear ∘ₗ P.vecMulLinear := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [hcomp, LinearMap.range_comp_of_range_eq_top]
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨Pinv, hPinv⟩ := hP.exists_left_inv
    obtain ⟨u, hu⟩ := hP
    refine ⟨Matrix.vecMul y (u⁻¹ : Matrix (Fin m) (Fin m) ℝ), ?_⟩
    simp [Matrix.vecMul_vecMul, ← hu]
  · rintro ⟨rows, hedge, hspan⟩
    have h : LinearMap.range M.vecMulLinear = LinearMap.range (Matrix.of rows).vecMulLinear := by
      rw [range_vecMulLinear, range_vecMulLinear]
      exact hspan.symm
    obtain ⟨Q, hQ⟩ := OMA.P167379.exists_equiv _ _ h
    refine ⟨(LinearMap.toMatrix' (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))).transpose, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det,
        LinearMap.isUnit_toMatrix'_iff, Module.End.isUnit_iff]
      exact Q.bijective
    · intro i j
      rw [hedge]
      have := congrFun (hQ (Pi.single i 1)) j
      simp only [Matrix.vecMulLinear_apply] at this
      have e1 : ((LinearMap.toMatrix' (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))).transpose * M) i j =
          Matrix.vecMul (Q (Pi.single i 1)) M j := by
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, LinearMap.toMatrix'_apply]
      rw [e1, this]
      simp
