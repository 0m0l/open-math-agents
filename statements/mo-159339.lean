import Mathlib.Data.ZMod.Basic

/-!
Source: https://mathoverflow.net/questions/159339
Credit: @Kay0k1

Multiplicity reconstruction from cyclic monodromy in the tame, marked
case. C is the cyclic image written additively, e identifies it with
Z/d, and t i is the image of the chosen positive inertia generator at
component i. In Kummer coordinates a multiplicity a gives translation
by a modulo d. We classify all effective lifts, compute the inertia
order, and show that a change of marking multiplies all residues by
one common unit, even when the boundary inertia does not generate C.
This treats the local multiplicity question, not existence of a global
compactification, descent of roots of unity, or noncyclic covers.
-/

namespace OMA.S_mo_159339

theorem main :
    ∀ (d : ℕ) [NeZero d] (C : Type) [AddCommGroup C] (I : Type)
      (t : I → C) (e : C ≃+ ZMod d),
      (∃! a : I → ℕ, ∀ i, a i < d ∧ (a i : ZMod d) = e (t i)) ∧
      (∀ i (b : ℕ), (b : ZMod d) = e (t i) ↔
        ∃ k : ℕ, b = (e (t i)).val + d * k) ∧
      (∀ i, addOrderOf (t i) = d / Nat.gcd d (e (t i)).val) ∧
      (∀ f : C ≃+ ZMod d, ∃ u : (ZMod d)ˣ, ∀ x : C, f x = (u : ZMod d) * e x) := by
  sorry

end OMA.S_mo_159339
