import OMAStatements.S_mo_136381
import Mathlib
-- Credit: @pankajarm

namespace OMA.X136381

theorem key (G : Type) [Group G] (N H : Subgroup G) [N.Normal] (hNH : N ⊓ H = ⊥) :
    ∃ (φ : H →* MulAut N) (e : SemidirectProduct N H φ ≃* ↥(N ⊔ H)),
      (∀ (h : H) (n : N), ((φ h n : N) : G) = (h : G) * (n : G) * (h : G)⁻¹) ∧
      (∀ (n : N) (h : H), (e ⟨n, h⟩ : G) = (n : G) * (h : G)) := by
  let φ : H →* MulAut N := MulAut.conjNormal.comp H.subtype
  let f : SemidirectProduct N H φ →* ↥(N ⊔ H) :=
    SemidirectProduct.lift (Subgroup.inclusion le_sup_left) (Subgroup.inclusion le_sup_right)
      (by
        intro g
        ext n
        simp [φ, MulAut.conjNormal_apply])
  have hf : ∀ (n : N) (h : H), (f ⟨n, h⟩ : G) = (n : G) * (h : G) := by
    intro n h
    rfl
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨n, h⟩ hx
    have h1 : (n : G) * (h : G) = 1 := by
      rw [← hf, hx]
      rfl
    have hn : (n : G) = (h : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hmem : (n : G) ∈ N ⊓ H := ⟨n.2, hn ▸ H.inv_mem h.2⟩
    rw [hNH, Subgroup.mem_bot] at hmem
    have hh : (h : G) = 1 := by
      rw [hmem, one_mul] at h1
      exact h1
    have hn1 : n = 1 := Subtype.ext hmem
    have hh1 : h = 1 := Subtype.ext hh
    subst hn1 hh1
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ ((N ⊔ H : Subgroup G) : Set G) := hx
    rw [Subgroup.normal_mul] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext rfl⟩
  refine ⟨φ, MulEquiv.ofBijective f ⟨hinj, hsurj⟩, ?_, fun n h => hf n h⟩
  intro h n
  simp [φ, MulAut.conjNormal_apply]

end OMA.X136381

theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  intro G _ N H _ hNH
  exact OMA.X136381.key G N H hNH
