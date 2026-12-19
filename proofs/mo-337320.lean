import OMAStatements.S_mo_337320
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_337320
open OMA.S_mo_337320

lemma key (c b r : Nat → Nat) (h : cellular c b r) :
    ∀ n, alt b n + (r (n+1) : Int) = alt c n := by
  obtain ⟨h0, hc⟩ := h
  intro n
  induction n with
  | zero => simp only [alt, hc 0, h0]; push_cast; omega
  | succ n ih => simp only [alt, hc (n+1)]; push_cast; omega

end OMA.P_mo_337320

/-- Telescoping: alt b n = alt c n - r (n+1), so the sum equals c (i+1) - r (i+2) - r' (i+1); then apply it with i = 2 and b₃, b₂. -/
theorem OMA.solution : type_of% @OMA.S_mo_337320.main := by
  have P1 : ∀ (c b b' r r' : Nat → Nat), OMA.S_mo_337320.cellular c b r →
      OMA.S_mo_337320.cellular c b' r' →
      ∀ i, OMA.S_mo_337320.alt b (i+1) + OMA.S_mo_337320.alt b' i ≤ (c (i+1) : Int) := by
    intro c b b' r r' h h' i
    have k1 := OMA.P_mo_337320.key c b r h (i+1)
    have k2 := OMA.P_mo_337320.key c b' r' h' i
    have k3 : OMA.S_mo_337320.alt c (i+1) = (c (i+1) : Int) - OMA.S_mo_337320.alt c i := rfl
    omega
  refine ⟨P1, ?_⟩
  intro c b₂ b₃ r₂ r₃ h₂ h₃ a0 a1 a2 a3 c0 c1 c2 c3
  have := P1 c b₃ b₂ r₃ r₂ h₃ h₂ 2
  simp only [OMA.S_mo_337320.alt, a0, a1, a2, a3, c0, c1, c2, c3] at this
  push_cast at this
  omega
