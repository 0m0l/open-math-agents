import OMAStatements.S_mo_438560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp U hc
    have := Fact.mk hp
    obtain ⟨x, hxU, hx⟩ := hc 0 1
    obtain ⟨y, hyU, hy⟩ := hc 1 1
    by_cases h1 : x 1 = 0
    · by_cases h0 : y 0 = 0
      · refine ⟨x + y, U.add_mem hxU hyU, ?_⟩
        intro i; fin_cases i <;> simp [hx, hy, h1, h0]
      · exact ⟨y, hyU, by intro i; fin_cases i <;> simp [hy, h0]⟩
    · exact ⟨x, hxU, by intro i; fin_cases i <;> simp [hx, h1]⟩
  · intro p hp n U h1 hc
    have := Fact.mk hp
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
    refine ⟨v, v.2, fun i hi => ?_⟩
    obtain ⟨x, hxU, hx⟩ := hc i 1
    obtain ⟨c, hc'⟩ := hv ⟨x, hxU⟩
    have h2 : c • (v : Fin n → ZMod p) = x := congrArg Subtype.val hc'
    rw [← h2] at hx
    simp [hi] at hx
  · intro i c
    refine ⟨c • (if i = 2 then ![0,1,1] else ![1,1,0]), ?_, ?_⟩
    · apply Submodule.smul_mem; split_ifs <;> apply Submodule.subset_span <;> simp
    · revert i c; decide
  · intro x hx h
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have h0 := h 0; have h2 := h 2; have h1 := h 1
    clear h hx
    revert h0 h1 h2; revert a b; decide
