import OMAStatements.S_mo_236562
import Mathlib

/-!
If F t p = c with c fixed, then p = F (-t) (F t p) = F (-t) c = c. Conversely take c = p, t = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hfix p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have h1 : p = F (-t) (F t p) := by
      rw [← hadd, neg_add_cancel, h0]
    rw [h1, ht, hfix c hc]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
