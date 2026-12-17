import Mathlib

/-!
# Random submonoids by thinning the edge maps of a rooted tree

Source: https://mathoverflow.net/questions/98038
Credit: @kent234535

This gives a model of the random subset of T_n asked for in the original
post, and computes both synchronization statistics specified there.
Choose a rooted tree on the states, randomly if desired, with n = r+1.
Index each edge by its non-root child. The corresponding self-map moves
that child to its parent and fixes every other state. Retain each of these
r distinct maps independently with probability 1/2. The number of selected
maps is random. The theorem is conditional on the choice of the tree, so
a further arbitrary distribution over trees gives the same answers.

Label the root by zero and parents before their children. A synchronizing
word exists exactly when every edge map survives. The shortest length is
r on this event, so its conditional expectation given synchronization is r.
If failure is assigned length infinity, the unconditional expectation is
infinite for r > 0. The synchronization probability is 2^(-r).
Here the empty word is permitted, as is customary for the one-state
automaton. When r > 0 a constant word always has positive length.
-/

namespace OMA.S_mo_98038

abbrev States (r : ℕ) := Fin (r+1)
abbrev Edges (r : ℕ) := Fin r
abbrev Parents (r : ℕ) := Edges r → States r

def letter {r : ℕ} (parent : Parents r) (i : Edges r) (x : States r) : States r :=
  if x = i.succ then parent i else x

def run {r : ℕ} (parent : Parents r) : List (Edges r) → States r → States r
  | [], x => x
  | i :: w, x => run parent w (letter parent i x)

def resets {r : ℕ} (parent : Parents r) (kept : Finset (Edges r)) (w : List (Edges r)) : Prop :=
  (∀ i ∈ w, i ∈ kept) ∧ ∀ x, run parent w x = run parent w 0

noncomputable def shortest {r : ℕ} (parent : Parents r) (kept : Finset (Edges r)) : WithTop ℕ :=
  sInf {l | ∃ w, resets parent kept w ∧ (w.length : WithTop ℕ) = l}

noncomputable def outcomes {r : ℕ} (parent : Parents r) : Finset (Finset (Edges r)) :=
  open Classical in
    Finset.univ.filter fun kept => ∃ w, resets parent kept w

noncomputable def probability {r : ℕ} (parent : Parents r) : ℝ :=
  (outcomes parent).card / (Fintype.card (Finset (Edges r)) : ℝ)

theorem main : ∀ (r : ℕ) (parent : Parents r),
    (∀ i, (parent i).val < i.succ.val) →
    (∀ kept : Finset (Edges r),
      (∃ w, resets parent kept w) ↔ kept = Finset.univ) ∧
    (∀ kept : Finset (Edges r),
      shortest parent kept = if kept = Finset.univ then (r : WithTop ℕ) else ⊤) ∧
    probability parent = (1 : ℝ) / 2^r := by
  sorry

end OMA.S_mo_98038
