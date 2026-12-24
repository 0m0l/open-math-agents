import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Conforti–Cornuéjols conjecture

Source: https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/cs/p/g-conforti-cornuejols
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_conforti_cornuejols

open Finset
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def properEdges {n : ℕ} (F : Family n) : Prop :=
  ∀ E ∈ F, E.Nonempty

def clutter {n : ℕ} (F : Family n) : Prop :=
  properEdges F ∧ ∀ E ∈ F, ∀ D ∈ F, E ⊆ D → E = D

/-- Delete U, contract V, and keep only inclusion-minimal surviving sets. -/
def minor {n : ℕ} (F : Family n) (U V : Finset (Fin n)) : Family n :=
  let H := (F.filter fun E => Disjoint E U).image fun E => E \ V
  H.filter fun E => ∀ D ∈ H, D ⊆ E → D = E

def hits {n : ℕ} (F : Family n) (S : Finset (Fin n)) : Prop :=
  ∀ E ∈ F, ∃ x ∈ E, x ∈ S

def packs {n : ℕ} (F : Family n) : Prop :=
  ∃ (P : Family n) (S : Finset (Fin n)), P ⊆ F ∧
    (∀ E ∈ P, ∀ D ∈ P, E ≠ D → Disjoint E D) ∧ hits F S ∧ P.card = S.card

/-- An integral flow and a vertex cover meeting with equal value for every capacity. -/
def mfmc {n : ℕ} (F : Family n) : Prop :=
  ∀ c : Fin n → ℕ, ∃ (y : Finset (Fin n) → ℕ) (S : Finset (Fin n)),
    hits F S ∧ (∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ c x) ∧
    (∑ E ∈ F, y E) = ∑ x ∈ S, c x

theorem main : ∀ (n : ℕ) (F : Family n), clutter F →
    (∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V)) →
    mfmc F := by
  sorry

end OMA.S_g_conforti_cornuejols
