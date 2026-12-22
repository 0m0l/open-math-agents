import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Bounding the number of branches by the size of the forcing
Source: https://mathoverflow.net/questions/508677/existence-of-kurepa-trees-in-the-generic-extension-of-size-larger-than-the-for
Credit: @Cameron-Lyons

Yes. In fact the existence of a tree with exactly the stated
number of branches is unnecessary. Write p ≤ q when q is stronger.
We give the ground-model statement in terms of decisions of names.

Index the levels by I = ω₁. Number the nodes of each level by
distinct natural numbers. A reading R p b i k says that p forces
branch name b to have number k at level i. Different names in B
are forced to name distinct branches, so every condition can be
extended to read different numbers at some level.

The countable-level hypothesis gives the lists in thin below.
For any ground-model countable set s of levels choose a higher
level. Below any condition, decide the list of predecessor codes
on s of the nodes there, using countable closure. Every subsequent
condition reads each branch consistently with at least one row,
since it can be extended to decide the node on the higher level.
Entries outside s are immaterial. We need no other tree axioms.

If some condition forced more than λ = ℵ_(ω₁) branches, work below
it and take names for λ⁺ pairwise distinct branches. Closure and
the chain condition preserve cardinals. GCH implies that λ is a
strong limit, the only power-set hypothesis used in the proof.
-/

namespace OMA.S_mo_508677

open Set Function Cardinal
open scoped Classical Cardinal Ordinal

noncomputable section

abbrev I := Ordinal.ToType (ω₁ : Ordinal.{0})
def target : Cardinal.{0} := ℵ_ (ω₁)

variable {P B : Type} [Preorder P]

def closedP (P : Type) [Preorder P] : Prop :=
  ∀ p : ℕ → P, (∀ n, p n ≤ p (n+1)) → ∃ q, ∀ n, p n ≤ q

def chainBound (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, ∀ r, p ≤ r → q ≤ r → p = q) → #A ≤ ℵ₁

abbrev Reading (P B : Type) := P → B → I → ℕ → Prop
abbrev Table := ℕ → I → ℕ

def matchesRow (R : Reading P B) (s : Set I) (v : Table) (p : P) (b : B) (n : ℕ) :=
  ∀ i ∈ s, ∀ k, R p b i k → k = v n i

def listsAt (R : Reading P B) (s : Set I) (v : Table) (p : P) :=
  ∀ q ≥ p, ∀ b, ∃ n, matchesRow R s v q b n

structure Thin (R : Reading P B) : Prop where
  persist : ∀ {p q b i k}, p ≤ q → R p b i k → R q b i k
  different : ∀ b c, b ≠ c → ∀ p, ∃ q ≥ p, ∃ i k l, R q b i k ∧ R q c i l ∧ k ≠ l
  thin : ∀ s : Set I, s.Countable → ∀ p, ∃ q ≥ p, ∃ v, listsAt R s v q

theorem main :
    IsStrongLimit target →
    ∀ (P B : Type) [Preorder P] [Nonempty P], #P ≤ target →
      closedP P → chainBound P → ∀ R : Reading P B, Thin R → #B ≤ target := by
  sorry

end

end OMA.S_mo_508677
