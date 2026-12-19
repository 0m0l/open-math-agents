import OMAStatements.S_mo_284862
import Mathlib

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_284862

/-!
No rational point is fixed by all automorphisms when a group of automorphisms acts
transitively on at least two rational points. If `p` were fixed by every automorphism, pick
a different point `q`; transitivity gives `g` with `p ≫ g = q`, but `g` fixes `p`, so `q = p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284862.main := by
  intro k _ _ _ X G _ htrans
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨q, hq⟩ := exists_ne p
  obtain ⟨g, hg⟩ := htrans p q
  exact hq (hg.symm.trans (hp g.val))
