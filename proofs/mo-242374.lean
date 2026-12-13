import OMAStatements.S_mo_242374
import Mathlib

namespace OMA.H242374

lemma key {T W : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup W] [Module ℝ W]
    (d : T →ₗ[ℝ] W) (hd : Function.Surjective d) (P : Submodule ℝ T) :
    IsCompl (LinearMap.ker d) P ↔
      ∃! s : W →ₗ[ℝ] T, d.comp s = LinearMap.id ∧ LinearMap.range s = P := by
  have hds : ∀ s : W →ₗ[ℝ] T, d.comp s = LinearMap.id → ∀ w, d (s w) = w :=
    fun s h w => by simpa using LinearMap.congr_fun h w
  constructor
  · intro h
    have hinj : Function.Injective (d.comp P.subtype) := by
      intro a b hab
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hab
      have h1 : (a : T) - b ∈ LinearMap.ker d := by simp [hab]
      have h2 : (a : T) - b ∈ P := sub_mem a.2 b.2
      have := Submodule.disjoint_def.1 h.disjoint _ h1 h2
      exact Subtype.ext (sub_eq_zero.1 this)
    have hsurj : Function.Surjective (d.comp P.subtype) := by
      intro w
      obtain ⟨x, rfl⟩ := hd w
      have hx : x ∈ LinearMap.ker d ⊔ P := by rw [h.sup_eq_top]; trivial
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      exact ⟨⟨z, hz⟩, by simp [LinearMap.mem_ker.1 hy]⟩
    let e := LinearEquiv.ofBijective (d.comp P.subtype) ⟨hinj, hsurj⟩
    have he : ∀ w, d (e.symm w : T) = w := by
      intro w
      have := e.apply_symm_apply w
      exact this
    refine ⟨P.subtype.comp e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · ext w; simp [he]
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_subtype_top]
    · rintro s' ⟨h1, h2⟩
      ext w
      have hs'w : s' w ∈ P := h2 ▸ LinearMap.mem_range_self s' w
      have k1 : s' w - (e.symm w : T) ∈ LinearMap.ker d := by
        simp [hds s' h1, he]
      have k2 : s' w - (e.symm w : T) ∈ P := sub_mem hs'w (e.symm w).2
      have := Submodule.disjoint_def.1 h.disjoint _ k1 k2
      simpa using sub_eq_zero.1 this
  · rintro ⟨s, ⟨h1, h2⟩, _⟩
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hk hp
      rw [← h2] at hp
      obtain ⟨w, rfl⟩ := hp
      have : w = 0 := by rw [← hds s h1 w]; exact LinearMap.mem_ker.1 hk
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨x - s (d x), by simp [hds s h1], s (d x), h2 ▸ LinearMap.mem_range_self s _, by abel⟩

theorem X : type_of% @OMA.S_mo_242374.main := by
  intro E F _ _ _ _ _ _ _ _ _ _ I J G M _ _ _ _ _ _ _ _ _ p _ d hd P
  exact key d hd P
end OMA.H242374

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := OMA.H242374.X
