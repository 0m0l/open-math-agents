import OMAStatements.S_mo_73090
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_73090.main := by
  intro H G D _ _ _ _ f q
  have key : (q.comp f).range = q.range ↔ ∀ g, q g ∈ (q.comp f).range := by
    constructor
    · intro h g
      rw [h]
      exact ⟨g, rfl⟩
    · intro h
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact ⟨f x, rfl⟩
      · rintro _ ⟨g, rfl⟩
        exact h g
  refine ⟨?_, ?_⟩
  · rw [key]
    constructor
    · rintro ⟨B, h1, h2, h3⟩ g
      by_contra hg
      have a := h2 1 g (by simpa using hg)
      have b := h3 1 g
      have c := h1 1
      have d := h1 g
      linarith
    · intro h
      exact ⟨fun _ _ => 1, fun _ => by norm_num, fun g k hn => absurd (h _) hn, fun _ _ => by norm_num⟩
  · rw [key]
    constructor
    · intro h g
      obtain ⟨x, hx⟩ := h g
      have hx' : q (f x) = q g := hx
      refine ⟨x, (f x)⁻¹ * g, ?_, by group⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hx', inv_mul_cancel]
    · intro h g
      obtain ⟨x, k, hk, rfl⟩ := h g
      refine ⟨x, ?_⟩
      rw [MonoidHom.mem_ker] at hk
      rw [map_mul, hk, mul_one]
      rfl
