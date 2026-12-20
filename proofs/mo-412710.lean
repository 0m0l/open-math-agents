import OMAStatements.S_mo_412710
import Mathlib

-- Problem: mo-412710
-- Upstream: https://mathoverflow.net/questions/412710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_412710
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  classical
  intro G V _ _ _ n b ρ
  constructor
  · exact ⟨(Set.toFinite (Set.range (actionMatrix b ρ))).toFinset, fun A =>
      Set.Finite.mem_toFinset _⟩
  intro table ht
  have act (g : G) (x : V) :
      actionMatrix b ρ g *ᵥ b.equivFun x = b.equivFun (ρ g x) :=
    by
      have eq : actionMatrix b ρ g = LinearMap.toMatrix b b (ρ g) := by
        ext i j
        exact (LinearMap.toMatrix_apply b b (ρ g) i j).symm
      rw [eq, b.equivFun_apply, b.equivFun_apply]
      exact LinearMap.toMatrix_mulVec_repr b b (ρ g) x
  have mem (x : V) (y : Coordinates n) :
      y ∈ orbitFromTable table (b.equivFun x) ↔ ∃ g, b.equivFun (ρ g x) = y := by
    rw [orbitFromTable, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · exact ⟨1, by simp⟩
      · obtain ⟨g, rfl⟩ := (ht A).mp hA
        exact ⟨g, (act g x).symm⟩
    · rintro ⟨g, rfl⟩
      exact Or.inr ⟨_, (ht _).mpr ⟨g, rfl⟩, act g x⟩
  have rep (x : V) : ∃ g, b.equivFun (ρ g x) = representative table (b.equivFun x) := by
    apply (mem x _).mp
    let _ := coordinateOrder n
    exact Finset.min'_mem _ _
  refine ⟨mem, rep, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨g, hg⟩ := rep x
    obtain ⟨k, hk⟩ := rep y
    have e := b.equivFun.injective (hg.trans (h.trans hk.symm))
    refine ⟨k⁻¹ * g, ?_⟩
    rw [map_mul, Module.End.mul_apply, e, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  · rintro ⟨g, rfl⟩
    have same : orbitFromTable table (b.equivFun x) =
        orbitFromTable table (b.equivFun (ρ g x)) := by
      ext z
      rw [mem, mem]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k * g⁻¹, ?_⟩
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      · rintro ⟨k, rfl⟩
        exact ⟨k * g, by rw [map_mul, Module.End.mul_apply]⟩
    unfold representative
    simp only [same]
