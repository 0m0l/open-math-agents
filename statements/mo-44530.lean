import Mathlib

/-!
# When does a Hurwitz passport give just one connected covering?

Source: https://mathoverflow.net/questions/44530 (grok, CC BY-SA). The author's
clarification specifies ordered monodromies modulo simultaneous conjugation.
Formalization: @manolosake.

A profile lists the lengths of its nontrivial cycles. The degree supplies the
omitted fixed points. For a sphere self-cover the sum of the ramification
defects is 2d-2. The criterion below applies to every list of profiles, hence
in particular to that genus-zero locus. A cut is a nonempty proper subset of
the sheets. Exactly the connected monodromies leave no cut invariant.

The numerical test processes the profiles one at a time. Its state consists
of the partial product and the cuts still preserved. Each conjugating
permutation permits only letters in its centralizer. The final total is d!
precisely for passports with one isomorphism class of connected covers.
-/

namespace OMA.S_mo_44530

abbrev DeckPerm (d : ℕ) := Equiv.Perm (Fin d)
abbrev Passport := List (Multiset ℕ)

def cuts (d : ℕ) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun s => (∃ i, i ∈ s) ∧ ∃ j, j ∉ s

def preserves {d : ℕ} (g : DeckPerm d) (s : Finset (Fin d)) : Prop :=
  ∀ i, i ∈ s ↔ g i ∈ s

def killsCuts {d : ℕ} (remaining : Finset (Finset (Fin d))) (w : List (DeckPerm d)) : Prop :=
  ∀ s ∈ remaining, ¬ ∀ g ∈ w, preserves g s

def transitiveMonodromy {d : ℕ} (w : List (DeckPerm d)) : Prop :=
  ∀ x y : Fin d, ∃ g ∈ Subgroup.closure {h : DeckPerm d | h ∈ w}, g x = y

def admissible {d : ℕ} (p : Passport) (w : List (DeckPerm d)) : Prop :=
  w.map Equiv.Perm.cycleType = p ∧ w.prod = 1 ∧ transitiveMonodromy w

def relabel {d : ℕ} (z : DeckPerm d) (w : List (DeckPerm d)) : List (DeckPerm d) :=
  w.map (MulAut.conj z)

def uniqueCover (d : ℕ) (p : Passport) : Prop :=
  ∃ w : List (DeckPerm d), admissible p w ∧
    ∀ v : List (DeckPerm d), admissible p v → ∃ z : DeckPerm d, relabel z w = v

instance {d : ℕ} (g : DeckPerm d) (s : Finset (Fin d)) : Decidable (preserves g s) :=
  inferInstanceAs (Decidable (∀ i, i ∈ s ↔ g i ∈ s))

private instance {d : ℕ} (g h : DeckPerm d) : Decidable (Commute g h) :=
  inferInstanceAs (Decidable (g * h = h * g))

def transfer {d : ℕ} (z : DeckPerm d) :
    Passport → DeckPerm d → Finset (Finset (Fin d)) → ℕ
  | [], u, rem => if u = 1 ∧ rem = ∅ then 1 else 0
  | c :: cs, u, rem =>
    ∑ g ∈ Finset.univ.filter (fun g : DeckPerm d => g.cycleType = c ∧ Commute z g),
      transfer z cs (u * g) (rem.filter (preserves g))

theorem main : ∀ (d : ℕ) (p : Passport), uniqueCover d p ↔
    (∑ z : DeckPerm d, transfer z p 1 (cuts d)) = d.factorial := by
  sorry

end OMA.S_mo_44530
