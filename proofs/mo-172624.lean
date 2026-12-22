import OMAStatements.S_mo_172624
import Mathlib

open OMA.S_mo_172624 in
theorem OMA.solution : type_of% @OMA.S_mo_172624.main := by
  intro n V _ _ e f x _ hxf hx A B C
  have hxf' : ∀ v, (x - e) (f v) = f ((x - e) v) := fun v => LinearMap.congr_fun hxf v
  refine ⟨⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · refine LinearMap.ext fun v => ?_
    have := congrArg Prod.snd (h2 (v, 0))
    simp only [act, map_zero, add_zero, LinearMap.zero_apply] at this
    simp only [zero_add] at this
    exact this
  · intro i v hv
    have := h3 i (v, A v) ⟨hv, by simp⟩
    obtain ⟨_, h⟩ := this
    simp only [act] at h
    have e1 : x (A v) + B v - A (x v) = (B - (A * x - x * A)) v := by
      simp only [LinearMap.sub_apply, Module.End.mul_apply]; abel
    rw [← e1]; exact h
  · intro p
    have hb : B (f p.1) = f (B p.1) := LinearMap.congr_fun h2 p.1
    simp only [act, Prod.mk.injEq, LinearMap.zero_apply, add_zero, map_add]
    exact ⟨hxf' _, by rw [hxf', hb]⟩
  · intro i p hp
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨hx i _ hp1, ?_⟩
    simp only [act]
    have e1 : x p.2 + B p.1 - A (x p.1) = x (p.2 - A p.1) + (B - (A * x - x * A)) p.1 := by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]; abel
    rw [e1]
    exact Submodule.add_mem _ (hx i _ hp2) (h3 i _ hp1)
  · intro h i v hv
    have hmem : (v, A v) ∈ liftLevel (V i) A := ⟨hv, by simp⟩
    rw [h i] at hmem
    simpa [LinearMap.sub_apply] using hmem.2
  · intro h i
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : p.2 - C p.1 = (p.2 - A p.1) + (A - C) p.1 := by
        simp only [LinearMap.sub_apply]; abel
      rw [this]; exact Submodule.add_mem _ h2 (h i _ h1)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : p.2 - A p.1 = (p.2 - C p.1) - (A - C) p.1 := by
        simp only [LinearMap.sub_apply]; abel
      rw [this]; exact Submodule.sub_mem _ h2 (h i _ h1)
