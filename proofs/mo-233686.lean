import OMAStatements.S_mo_233686
import Mathlib

namespace OMA_H_S

lemma idx (π Γ : Type) [Group π] [Group Γ] [Finite Γ] (ρ : π →* Γ) : ρ.ker.index ∣ Nat.card Γ := by
  rw [Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_233686.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π Γ _ _ _ ρ
    exact ⟨inferInstance, OMA_H_S.idx π Γ ρ, Nat.le_of_dvd Nat.card_pos (OMA_H_S.idx π Γ ρ), fun g hg => hg⟩
  · intro S C φ f fC h
    refine ⟨fun x y hxy => by rw [h, h, hxy], fun x => ?_⟩
    apply fC.injective
    rw [← h]
    simp
  · intro π Γ _ _ ρ Compat
    refine ⟨⟨1, fun g => by simp⟩, ?_, ?_⟩
    · rintro α ⟨a, ha⟩ β ⟨b, hb⟩
      refine ⟨a * b, fun g => ?_⟩
      rw [MulAut.mul_apply, ha, hb]
      group
    · rintro α ⟨a, ha⟩
      refine ⟨a⁻¹, fun g => ?_⟩
      have := ha (α⁻¹ g)
      rw [MulAut.apply_inv_self] at this
      rw [this]
      group
  · intro π Γ _ _ _ ρ
    have key : ∀ n, Nat.card Γ = n → ρ.ker.index ∈ n.divisors := by
      intro n hn
      have h := OMA_H_S.idx π Γ ρ
      rw [hn] at h
      exact Nat.mem_divisors.2 ⟨h, hn ▸ Nat.card_pos.ne'⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := key 2 h
      rw [show Nat.divisors 2 = {1,2} by decide] at this
      simpa using this
    · have := key 4 h
      rw [show Nat.divisors 4 = {1,2,4} by decide] at this
      simpa using this
    · have := key 6 h
      rw [show Nat.divisors 6 = {1,2,3,6} by decide] at this
      simpa using this
