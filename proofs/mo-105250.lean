import OMAStatements.S_mo_105250
import Mathlib

open OMA.S_mo_105250

theorem OMA.solution : type_of% @OMA.S_mo_105250.main := by
  intro R _ _ _ _ F G _ _ _ _ k
  intro I q
  rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have hmem : x - G ∈ I := Ideal.Quotient.eq.mp hxq
    rw [Submodule.mem_sup]
    refine ⟨-(x - G), I.neg_mem hmem, x, hx, by ring⟩
  · intro hG
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hG
    refine ⟨z, hz, ?_⟩
    have : q y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [map_add, this, zero_add]
