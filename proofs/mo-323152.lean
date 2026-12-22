import OMAStatements.S_mo_323152
import Mathlib

open OMA.S_mo_323152 in
theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
  rintro X hX ⟨f, E, hf, hadd, hdel, hE⟩
  have cadd : ∀ u v, closed u → closed v → closed (u+v) := by
    intro u v hu hv x a b c d e
    have h1 := hu x a b c d e; have h2 := hv x a b c d e
    simp only [Pi.add_apply]; linear_combination h1 + h2
  obtain ⟨g, hg⟩ := hX 1
  have h2 := cadd f f hf hf
  have h4 := cadd _ _ h2 h2
  have key : delta (fun a b c d => ∑ x, f x a b c d) = (f+f) + (f+f) + ((f+f)+(f+f)) := by
    funext a b c d e
    have hs : ∑ x, (f a b c d e - f (x+a) b c d e + f x (a+b) c d e - f x a (b+c) d e + f x a b (c+d) e - f x a b c (d+e) + f x a b c d) = 0 := by
      exact Finset.sum_eq_zero (fun x _ => hf x a b c d e)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    have hshift : ∑ x : G, f (x+a) b c d e = ∑ x, f x b c d e := Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => rfl)
    rw [hshift] at hs
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card] at hs
    simp only [delta, Pi.add_apply]
    rw [nsmul_eq_mul] at hs; push_cast at hs
    linear_combination (-1 : A) * hs
  have := hdel g (fun a b c d => ∑ x, f x a b c d)
  rw [key, hadd _ _ _ h4 h4, hadd _ _ _ h2 h2, hadd _ _ _ hf hf, hE, hg] at this
  revert this; decide
