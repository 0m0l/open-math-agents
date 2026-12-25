import OMAStatements.S_mo_161219

/-!
Source: https://mathoverflow.net/questions/161219
Credit: @Kay0k1

Genus-one nonsplit multiplicative component model: for odd valuation of the short Weierstrass discriminant, inversion fixes exactly one cyclic component. Assumes the standard cyclic inversion model, does not construct a Neron model.
-/

open OMA.S_mo_161219

theorem OMA.solution : type_of% @OMA.S_mo_161219.main := by
  intro A B v n hn
  refine ⟨0, neg_zero, ?_⟩
  intro x hx
  have hd : x+x = 0 := by simpa only [hx] using neg_add_cancel x
  have hz : (n : ZMod n) * x = 0 := by simp
  obtain ⟨k,hk⟩ := hn
  have he : (n : ZMod n) = 2*(k : ZMod n)+1 := by simpa using congrArg (fun a : ℕ => (a : ZMod n)) hk
  rw [he] at hz
  calc
    x = (2*(k : ZMod n)+1)*x - k*(x+x) := by ring
    _ = 0 := by rw [hz, hd]; simp
