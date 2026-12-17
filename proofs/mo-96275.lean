import OMAStatements.S_mo_96275
import Mathlib

open scoped InnerProductSpace

namespace OMA_mo_96275_proof

universe u v

private lemma eigen_mem_A_of_B
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type v} [AddCommGroup F] [Module ℝ F]
    {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F} {i : F →ₗ[ℝ] E}
    (hinj : Function.Injective i) (hcomm : A.comp i = i.comp B)
    {r : ℝ} (hr : OMA.S_mo_96275.isEigenvalue B r) :
    OMA.S_mo_96275.isEigenvalue A r := by
  obtain ⟨y, hy0, hBy⟩ := hr
  refine ⟨i y, fun h => hy0 (hinj (by simpa using h)), ?_⟩
  have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
  rw [h1, hBy, map_smul]

private lemma mapsTo_orth
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type v} [AddCommGroup F] [Module ℝ F]
    {A : E →ₗ[ℝ] E} {B : F →ₗ[ℝ] F} {i : F →ₗ[ℝ] E}
    (hsym : A.IsSymmetric) (hcomm : A.comp i = i.comp B)
    {x : E} (hx : x ∈ (LinearMap.range i)ᗮ) :
    A x ∈ (LinearMap.range i)ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rcases hu with ⟨y, rfl⟩
  have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
  rw [← hsym (i y) x, h1]
  exact hx (i (B y)) ⟨B y, rfl⟩

end OMA_mo_96275_proof

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hsym hinj hcomm r hr hminB
  constructor
  · rintro ⟨_, hminA⟩ s x _ hx0 hAx
    exact hminA s ⟨x, hx0, hAx⟩
  · intro horth
    refine ⟨OMA_mo_96275_proof.eigen_mem_A_of_B hinj hcomm hr, ?_⟩
    intro s hs
    obtain ⟨x, hx0, hAx⟩ := hs
    set K := LinearMap.range i
    set x₁ : E := K.starProjection x
    set x₂ : E := x - x₁
    have hx₁ : x₁ ∈ K := (K.orthogonalProjectionOnto x).2
    have hx₂ : x₂ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hx_eq : x₁ + x₂ = x := add_sub_cancel x₁ x
    have hAx₁ : A x₁ ∈ K := by
      rcases hx₁ with ⟨y, hy⟩
      have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
      exact ⟨B y, by rw [← h1, hy]⟩
    have hAx₂ : A x₂ ∈ Kᗮ :=
      OMA_mo_96275_proof.mapsTo_orth hsym hcomm hx₂
    have heq : A x₁ - s • x₁ = s • x₂ - A x₂ := by
      have hadd : A x₁ + A x₂ = s • x₁ + s • x₂ := by
        have h1 : A (x₁ + x₂) = s • (x₁ + x₂) := by rwa [hx_eq]
        simpa [map_add, smul_add] using h1
      have hsub := congrArg (fun v => v - s • x₁ - A x₂) hadd
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsub
    have hmem1 : A x₁ - s • x₁ ∈ K :=
      Submodule.sub_mem _ hAx₁ (Submodule.smul_mem _ s hx₁)
    have hmem2 : A x₁ - s • x₁ ∈ Kᗮ := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ s hx₂) hAx₂
    have hzero : A x₁ - s • x₁ = 0 := by
      rw [Submodule.mem_orthogonal] at hmem2
      exact inner_self_eq_zero.mp (hmem2 (A x₁ - s • x₁) hmem1)
    have hA1 : A x₁ = s • x₁ := sub_eq_zero.mp hzero
    have hA2 : A x₂ = s • x₂ := by
      have : s • x₂ - A x₂ = 0 := heq.symm.trans hzero
      exact (sub_eq_zero.mp this).symm
    by_cases hx₁0 : x₁ = 0
    · have hx₂0 : x₂ ≠ 0 := by
        intro h0
        exact hx0 (by rw [← hx_eq, hx₁0, h0, add_zero])
      exact horth s x₂ hx₂ hx₂0 hA2
    · rcases hx₁ with ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0
        exact hx₁0 (by rw [← hy, h0, map_zero])
      have hBy : B y = s • y := by
        apply hinj
        have h1 : A (i y) = i (B y) := congrFun (congrArg DFunLike.coe hcomm) y
        rw [← h1, hy, hA1, map_smul, hy]
      exact hminB s ⟨y, hy0, hBy⟩
