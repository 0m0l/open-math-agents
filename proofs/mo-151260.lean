import OMAStatements.S_mo_151260
import Mathlib

namespace OMA.MO151260

open OMA.S_mo_151260

open OMA.S_mo_151260

theorem main' : 
    ∀ {G : Type} [Group G],
      (¬ ∀ x y : G, x * y = y * x) → ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤
    := by
  intro G _ h
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨y, hy⟩ := not_forall.mp hx
  refine ⟨Subgroup.zpowers x, ?_, ?_⟩
  · intro hbot
    have hxm : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    rw [hbot] at hxm
    have hx1 : x = 1 := Subgroup.mem_bot.mp hxm
    apply hy
    rw [hx1, one_mul, mul_one]
  · intro htop
    have hy' : y ∈ Subgroup.zpowers x := by
      rw [htop]
      exact Subgroup.mem_top y
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy'
    exact hy ((Commute.refl x).zpow_right n).eq

end OMA.MO151260

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  exact OMA.MO151260.main'
