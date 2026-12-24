import Mathlib

/-!
# Is it cheaper to make exactly x molecules if the mixture need not know when it is done?

Source: A. Luchsinger, D. Doty and D. Soloveichik, Optimal information encoding in chemical
reaction networks, DNA 29 (2023), LIPIcs 276,
https://drops.dagstuhl.de/storage/00lipics/lipics-vol276-dna29/LIPIcs.DNA.29.9/LIPIcs.DNA.29.9.pdf
Problem: https://lefttosolve.com/p/counting-molecules-halting-versus-stable
Credit: @nlhoahiep

Question, as the source states it: "A discrete chemical reaction network has finitely many species
and reactions; a state gives a nonnegative integer count of each species, and a reaction can fire
when its reactants are present, removing them and adding its products. All networks here use at
most three reactants and three products per reaction and start from one molecule of a leader
species L. A network stably generates x if from every reachable state one can still reach a state
with exactly x molecules of Y after which no sequence of reactions changes the count of Y. It
haltingly generates x if, moreover, there is a halting species F such that, in every reachable
state containing F, the count of Y is x and can no longer change, and F can never disappear again,
and from every reachable state a state containing F can be reached. Let S(x) and H(x) be the
smallest numbers of reactions needed to do so. Question: is there a constant C with H(x) ≤ C·S(x)
for all integers x ≥ 1?"

Conventions:
* Species are `Fin s`; a state is `c : Fin s → ℕ`; a reaction has reactant and product count
  vectors with at most three molecules each, and fires from `c` when `reac ≤ c`, giving
  `c - reac + prod`. A network is a list of reactions with a leader species and an output species
  `Y`; it starts from one leader molecule and nothing else. Its number of reactions is the length
  of the list.
* `S(x)` and `H(x)` are never named: `H(x) ≤ C·S(x)` for all `x ≥ 1` is stated as: whenever a
  network with `r` reactions stably generates `x ≥ 1`, some network with at most `C * r` reactions
  haltingly generates `x`.

`main` states the positive answer; its negation says `H(x)/S(x)` is unbounded.
-/

namespace OMA.S_counting_molecules_halting_versus_stable

open BigOperators

/-- A reaction on the species `Fin s`. -/
structure Reaction (s : ℕ) where
  reac : Fin s → ℕ
  prod : Fin s → ℕ

/-- A network: reactions, a leader species and an output species `Y`. -/
structure CRN (s : ℕ) where
  reactions : List (Reaction s)
  leader : Fin s
  Y : Fin s

variable {s : ℕ}

/-- Every reaction has at most three reactants and at most three products. -/
def CRN.Small (N : CRN s) : Prop :=
  ∀ ρ ∈ N.reactions, ∑ X, ρ.reac X ≤ 3 ∧ ∑ X, ρ.prod X ≤ 3

/-- One reaction fires from `c` and gives `d`. -/
def CRN.Step (N : CRN s) (c d : Fin s → ℕ) : Prop :=
  ∃ ρ ∈ N.reactions, ρ.reac ≤ c ∧ d = c - ρ.reac + ρ.prod

/-- `d` is reachable from `c`. -/
def CRN.Reach (N : CRN s) (c d : Fin s → ℕ) : Prop :=
  Relation.ReflTransGen N.Step c d

/-- The start state: one leader molecule. -/
def CRN.start (N : CRN s) : Fin s → ℕ :=
  fun X => if X = N.leader then 1 else 0

/-- From `c` the count of `Y` is `x` and never changes again. -/
def CRN.YFixed (N : CRN s) (x : ℕ) (c : Fin s → ℕ) : Prop :=
  ∀ e, N.Reach c e → e N.Y = x

/-- The network stably generates `x`. -/
def CRN.StablyGenerates (N : CRN s) (x : ℕ) : Prop :=
  ∀ c, N.Reach N.start c → ∃ d, N.Reach c d ∧ N.YFixed x d

/-- The network haltingly generates `x`, with halting species `F`. -/
def CRN.HaltinglyGenerates (N : CRN s) (x : ℕ) : Prop :=
  N.StablyGenerates x ∧ ∃ F : Fin s,
    (∀ c, N.Reach N.start c → 0 < c F →
      N.YFixed x c ∧ ∀ e, N.Reach c e → 0 < e F) ∧
    ∀ c, N.Reach N.start c → ∃ d, N.Reach c d ∧ 0 < d F

/-- Halting generation costs at most a constant factor more reactions than stable generation. -/
theorem main :
    ∃ C : ℕ, ∀ (x : ℕ) (s : ℕ) (N : CRN s), 1 ≤ x → N.Small → N.StablyGenerates x →
      ∃ (s' : ℕ) (N' : CRN s'), N'.Small ∧ N'.HaltinglyGenerates x ∧
        N'.reactions.length ≤ C * N.reactions.length := by
  sorry

end OMA.S_counting_molecules_halting_versus_stable
