import OMAStatements.S_oeis_a393125
import Mathlib

open OMA.S_oeis_a393125

/-!
# A393125: reduction of the 24 listed divergent orbits to 6 seed orbits

The statement asserts that the 24 listed starting values `n <= 50` have orbits which are
not bounded above under the `5x+1` map `f`. Unboundedness is forward invariant: if the
orbit of `n` passes through `m`, then the orbit of `m` is a subset of the orbit of `n`,
so unboundedness of `m` propagates back to `n`.

Explicit computation of the orbits shows that every one of the 24 listed values reaches
one of the six values `21, 29, 37, 41, 45, 49` (and these six never meet each other within
a very large range). Hence:

* `H1` (finite, decidable): each of the 18 remaining listed values reaches one of the six
  seeds in at most 20 steps.
* `H2` (the open core, OEIS's conjecture): the orbits of the six seeds
  `21, 29, 37, 41, 45, 49` are all unbounded.

`main` combines them with forward invariance to give the full statement.
-/

namespace OMA.R_oeis_a393125_R1

/-- Forward invariance of unboundedness: if `m` lies on the orbit of `n`, then the orbit of
`m` is contained in the orbit of `n`, so an unbounded orbit above `m` is also unbounded
above `n`. -/
theorem not_bddAbove_of_reaches {n m : ℕ} (h : ∃ j : ℕ, f^[j] n = m)
    (hm : ¬ BddAbove (Set.range fun k : ℕ => f^[k] m)) :
    ¬ BddAbove (Set.range fun k : ℕ => f^[k] n) := by
  obtain ⟨j, hj⟩ := h
  intro hb
  refine hm (BddAbove.mono ?_ hb)
  rintro y ⟨k, rfl⟩
  exact ⟨k + j, by simp only [Function.iterate_add_apply, hj]⟩

/-- Finite (decidable) part: each listed value different from the six seeds reaches a seed. -/
def H1 : Prop :=
  f^[8] 7 = 29 ∧ f^[5] 9 = 29 ∧ f^[12] 11 = 29 ∧ f^[9] 14 = 29 ∧ f^[6] 18 = 29 ∧
  f^[13] 22 = 29 ∧ f^[3] 23 = 29 ∧ f^[19] 25 = 49 ∧ f^[10] 28 = 29 ∧ f^[6] 31 = 49 ∧
  f^[17] 35 = 29 ∧ f^[7] 36 = 29 ∧ f^[3] 39 = 49 ∧ f^[1] 42 = 21 ∧ f^[14] 44 = 29 ∧
  f^[4] 46 = 29 ∧ f^[7] 47 = 37 ∧ f^[20] 50 = 49

/-- Open core: the six seed orbits are unbounded. -/
def H2 : Prop :=
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 21)) ∧
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 29)) ∧
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 37)) ∧
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 41)) ∧
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 45)) ∧
  (¬ BddAbove (Set.range fun k : ℕ => f^[k] 49))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393125.main := by
  intro h1 h2
  obtain ⟨e7, e9, e11, e14, e18, e22, e23, e25, e28, e31,
    e35, e36, e39, e42, e44, e46, e47, e50⟩ := h1
  obtain ⟨h21, h29, h37, h41, h45, h49⟩ := h2
  intro n hn
  simp only [unbounded, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_bddAbove_of_reaches ⟨8, e7⟩ h29
  · exact not_bddAbove_of_reaches ⟨5, e9⟩ h29
  · exact not_bddAbove_of_reaches ⟨12, e11⟩ h29
  · exact not_bddAbove_of_reaches ⟨9, e14⟩ h29
  · exact not_bddAbove_of_reaches ⟨6, e18⟩ h29
  · exact h21
  · exact not_bddAbove_of_reaches ⟨13, e22⟩ h29
  · exact not_bddAbove_of_reaches ⟨3, e23⟩ h29
  · exact not_bddAbove_of_reaches ⟨19, e25⟩ h49
  · exact not_bddAbove_of_reaches ⟨10, e28⟩ h29
  · exact h29
  · exact not_bddAbove_of_reaches ⟨6, e31⟩ h49
  · exact not_bddAbove_of_reaches ⟨17, e35⟩ h29
  · exact not_bddAbove_of_reaches ⟨7, e36⟩ h29
  · exact h37
  · exact not_bddAbove_of_reaches ⟨3, e39⟩ h49
  · exact h41
  · exact not_bddAbove_of_reaches ⟨1, e42⟩ h21
  · exact not_bddAbove_of_reaches ⟨14, e44⟩ h29
  · exact h45
  · exact not_bddAbove_of_reaches ⟨4, e46⟩ h29
  · exact not_bddAbove_of_reaches ⟨7, e47⟩ h37
  · exact h49
  · exact not_bddAbove_of_reaches ⟨20, e50⟩ h49

end OMA.R_oeis_a393125_R1
