import OMAStatements.S_mo_495341
import Mathlib

/-- For d = -1 the coefficient conditions force both polynomials to vanish, so the type of global sections is a subsingleton. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k, _, h⟩
  have key : ∀ (p q : Polynomial k), (∀ n : ℤ,
      (if 0 ≤ n + (-1) then p.coeff (n + (-1)).toNat else 0) =
        (if n ≤ 0 then q.coeff (-n).toNat else 0)) → p = 0 ∧ q = 0 := by
    intro p q hh
    constructor
    · ext m
      have := hh ((m : ℤ) + 1)
      simpa [show ¬ ((m:ℤ) + 1 ≤ 0) by omega] using this
    · ext m
      have := hh (-(m:ℤ))
      simpa [show ¬ (0 ≤ -(m:ℤ) + -1) by omega] using this.symm
  obtain ⟨⟨⟨p, q⟩, hpq⟩, ⟨⟨p', q'⟩, hpq'⟩, hne⟩ := (h (-1)).exists_pair_ne
  apply hne
  obtain ⟨rfl, rfl⟩ := key p q hpq
  obtain ⟨rfl, rfl⟩ := key p' q' hpq'
  rfl
