import OMAStatements.S_mo_248848
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_248848.main := by
  intro Γ V C0 C1 C2 _ _ _ _ _ _ _ _ _ i d0 d1 hi hd0 hd1 inj ex0 ex1 acyc
  have d0i : ∀ v : V, d0 (i v) = 0 := fun v => (ex0 _).2 ⟨v, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨hinv, hc⟩
      obtain ⟨v, rfl⟩ := (ex0 c).1 hc
      refine ⟨v, fun g => inj ?_, rfl⟩
      rw [hi, hinv]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun g => ?_, d0i v⟩
      rw [← hi, hv]
  · intro α hinv hα
    obtain ⟨f, rfl⟩ := (ex1 _).1 hα
    have hz : ∀ g : Γ, ∃ v : V, i v = g • f - f := by
      intro g
      apply (ex0 _).1
      rw [map_sub, hd0, hinv, sub_self]
    choose z hz using hz
    refine ⟨z, ?_, f, rfl, hz⟩
    intro g h
    apply inj
    rw [map_add, hi, hz, hz, hz, smul_sub, mul_smul]
    abel
  · intro z hz
    have hw : OMA.S_mo_248848.IsCocycle (fun g => i (z g)) := by
      intro g h
      simp only
      rw [hz, map_add, hi]
    obtain ⟨c, hc⟩ := acyc _ hw
    refine ⟨d0 c, ?_, (ex1 _).2 ⟨c, rfl⟩, c, rfl, hc⟩
    intro g
    rw [← hd0]
    have : g • c = c + i (z g) := by rw [show i (z g) = g • c - c from hc g]; abel
    rw [this, map_add, d0i, add_zero]
  · rintro α₁ α₂ z₁ z₂ ⟨f₁, h₁, k₁⟩ ⟨f₂, h₂, k₂⟩
    refine ⟨f₁ + f₂, by rw [map_add, h₁, h₂], fun g => ?_⟩
    rw [map_add, k₁, k₂, smul_add]
    abel
  · rintro α₁ α₂ z₁ z₂ ⟨f₁, h₁, k₁⟩ ⟨f₂, h₂, k₂⟩
    constructor
    · rintro ⟨f, hf, hdf⟩
      obtain ⟨v, hv⟩ := (ex0 (f₁ - f₂ - f)).1 (by rw [map_sub, map_sub, h₁, h₂, hdf, sub_self])
      refine ⟨v, fun g => inj ?_⟩
      have e : f₁ - f₂ = i v + f := by rw [hv]; abel
      rw [map_sub, map_sub, k₁, k₂, hi]
      calc g • f₁ - f₁ - (g • f₂ - f₂) = g • (f₁ - f₂) - (f₁ - f₂) := by rw [smul_sub]; abel
        _ = g • i v - i v := by rw [e, smul_add, hf]; abel
    · rintro ⟨v, hv⟩
      refine ⟨f₁ - f₂ - i v, fun g => ?_, by rw [map_sub, map_sub, h₁, h₂, d0i, sub_zero]⟩
      have e := congrArg i (hv g)
      simp only [map_sub, k₁, k₂, hi] at e
      rw [smul_sub, smul_sub]
      linear_combination (norm := abel) e
