import OMAStatements.S_mo_478508
import Mathlib

/-!
# Reduction of MathOverflow 478508 (how many 3-cocycle values fix a class)

The statement is `sInf {k | ∃ S, S.card = k ∧ Determines S} = 2`, i.e. the *least* number of
input triples whose 3-cocycle values pin down the cohomology class. A least-element claim splits
naturally into the two halves of the equality:

* `H1`, the existence half: two triples already suffice. This asks for an explicit pair `S` with
  `S.card = 2` and `Determines S`, i.e. a computer search in `ZMod 3 × ZMod 3 × ZMod 3` together
  with the verification that every pair of cocycles agreeing on those two triples is
  cohomologous;
* `H2`, the obstruction half: neither no triple nor a single triple can suffice. This asks for two
  cocycles that are not cohomologous (they exist: `H ^ 3(ZMod 3, Z) = ZMod 3 ≠ 0`), and for each
  of the 27 single triples a pair of non-cohomologous cocycles agreeing there.

With the two halves the `sInf` is immediate: the set of admissible cardinalities contains `2` and
neither `0` nor `1`.
-/

namespace OMA.R_mo_478508_R1
open OMA.S_mo_478508

/-- Existence half: two input triples determine the class. -/
def H1 : Prop :=
  ∃ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = 2 ∧ Determines S

/-- Obstruction half: the empty set and every singleton fail to determine the class. -/
def H2 : Prop :=
  ¬ Determines (∅ : Finset (ZMod 3 × ZMod 3 × ZMod 3)) ∧
    ∀ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = 1 → ¬ Determines S

theorem main : H1 → H2 → type_of% @OMA.S_mo_478508.main := by
  rintro ⟨S, hS, hdet⟩ ⟨h0, h1⟩
  set X : Set ℕ := {k : ℕ | ∃ S : Finset (ZMod 3 × ZMod 3 × ZMod 3), S.card = k ∧ Determines S}
    with hX
  have h2mem : (2 : ℕ) ∈ X := ⟨S, hS, hdet⟩
  have hzero : (0 : ℕ) ∉ X := by
    rintro ⟨S', hcard, hdet'⟩
    rw [Finset.card_eq_zero] at hcard
    exact h0 (hcard ▸ hdet')
  have hone : (1 : ℕ) ∉ X := by
    rintro ⟨S', hcard, hdet'⟩
    exact h1 S' hcard hdet'
  have hge : ∀ k ∈ X, 2 ≤ k := by
    intro k hk
    rcases k with _ | k
    · exact absurd hk hzero
    rcases k with _ | k
    · exact absurd hk hone
    show 2 ≤ Nat.succ (Nat.succ k)
    omega
  refine le_antisymm (Nat.sInf_le h2mem) ?_
  exact hge (sInf X) (Nat.sInf_mem ⟨2, h2mem⟩)

end OMA.R_mo_478508_R1
