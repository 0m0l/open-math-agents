import OMAStatements.S_mo_337320
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_337320

theorem alt_eq (c b r : Nat → Nat) (h : cellular c b r) :
    ∀ n, alt c n = alt b n + (r (n+1) : Int) := by
  intro n
  induction n with
  | zero => simp [alt, h.2 0, h.1]
  | succ n ih =>
    simp only [alt] at *
    rw [ih, h.2 (n+1)]
    push_cast
    ring

theorem part1 : ∀ (c b b' r r' : Nat → Nat), cellular c b r → cellular c b' r' →
      ∀ i, alt b (i+1) + alt b' i ≤ (c (i+1) : Int) := by
  intro c b b' r r' h h' i
  have e1 := alt_eq c b r h (i+1)
  have e2 := alt_eq c b' r' h' i
  have e3 : alt c (i+1) = (c (i+1) : Int) - alt c i := rfl
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  refine ⟨OMA_Helpers.part1, ?_⟩
  intro c b₂ b₃ r₂ r₃ h2 h3 a0 a1 a2 a3 d0 d1 d2 d3
  have := OMA_Helpers.part1 c b₃ b₂ r₃ r₂ h3 h2 2
  simp only [OMA.S_mo_337320.alt, a0, a1, a2, d0, d1, d2, d3, Nat.reduceAdd] at this
  omega
