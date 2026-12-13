import OMAStatements.S_mo_328171
import Mathlib

open OMA.S_mo_328171

namespace OMA.P_mo_328171

variable {G : Type*} [Group G]

lemma absCenter_comm {z : G} (hz : z ∈ absCenter G) (y : G) : y * z = z * y := by
  have := hz (MulAut.conj y)
  rw [MulAut.conj_apply] at this
  calc y * z = y * z * y⁻¹ * y := by group
    _ = z * y := by rw [this]

lemma conj_absCentral {φ β : MulAut G} (hβ : β ∈ absCentralAut G) :
    φ * β * φ⁻¹ ∈ absCentralAut G := by
  intro g
  have h := hβ (φ⁻¹ g)
  have hfix := h φ
  intro γ
  have key : g⁻¹ * (φ * β * φ⁻¹) g = φ ((φ⁻¹ g)⁻¹ * β (φ⁻¹ g)) := by
    simp [MulAut.mul_apply, map_mul, map_inv]
  rw [key, hfix]
  exact h γ

lemma conj_centVar {φ α : MulAut G} (hα : α ∈ centVar G) : φ * α * φ⁻¹ ∈ centVar G := by
  intro β hβ
  have h1 : φ⁻¹ * β * φ ∈ absCentralAut G := by
    have := conj_absCentral (φ := φ⁻¹) hβ
    simpa using this
  have h2 := hα _ h1
  calc φ * α * φ⁻¹ * β = φ * (α * (φ⁻¹ * β * φ)) * φ⁻¹ := by group
    _ = φ * ((φ⁻¹ * β * φ) * α) * φ⁻¹ := by rw [h2]
    _ = β * (φ * α * φ⁻¹) := by group

lemma inner_centVar (y : G) : MulAut.conj y ∈ centVar G := by
  intro β hβ
  ext g
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  have hz := hβ y
  set z := y⁻¹ * β y with hzdef
  have hy : β y = y * z := by rw [hzdef]; group
  rw [hy]
  have hc := absCenter_comm hz (β g)
  calc y * β g * y⁻¹ = y * β g * y⁻¹ := rfl
    _ = y * (z * β g * z⁻¹) * y⁻¹ := by rw [← hc]; group
    _ = y * z * β g * (y * z)⁻¹ := by group

end OMA.P_mo_328171

open OMA.P_mo_328171 in
theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  constructor
  · rw [Subgroup.characteristic_iff_le_comap]
    intro φ
    rw [E, Subgroup.closure_le]
    rintro z ⟨g, α, hα, rfl⟩
    show φ.toMonoidHom (g⁻¹ * α g) ∈ E G
    apply Subgroup.subset_closure
    refine ⟨φ g, φ * α * φ⁻¹, conj_centVar hα, ?_⟩
    simp [MulAut.mul_apply, map_mul, map_inv]
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    apply Subgroup.subset_closure
    refine ⟨a⁻¹, MulAut.conj b, inner_centVar b, ?_⟩
    simp only [MulAut.conj_apply, commutatorElement_def, inv_inv]
    group
