import OMAStatements.S_mo_320973
import Mathlib

namespace OMA.MO320973

open OMA.S_mo_320973

open OMA.S_mo_320973

theorem main' : 
    (∀ a : Tropical (WithTop ℝ), a + a = a) ∧
    (∀ a b : Tropical (WithTop ℝ), a + b = 0 → a = 0 ∧ b = 0) ∧
    (∀ (S R : Type) [Semiring S] [Ring R],
      (∀ x : S, x + x = x) →
      (∃ f : S →+* R, Function.Injective f) →
      ∀ x y : S, x = y)
    := by
  refine ⟨fun a => Tropical.add_self a, fun a b h => Tropical.add_eq_zero_iff.mp h, ?_⟩
  rintro S R _ _ hidem ⟨f, hf⟩ x y
  have h0 : ∀ z : S, z = 0 := by
    intro z
    apply hf
    have h1 : f z + f z = f z + 0 := by
      rw [add_zero, ← map_add, hidem z]
    rw [map_zero]
    exact add_left_cancel h1
  rw [h0 x, h0 y]

end OMA.MO320973

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  exact OMA.MO320973.main'
