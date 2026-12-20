import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Minimal

/-!
# Partial information decomposition for tangle machines

Source: https://mathoverflow.net/questions/252397 (momeara)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

The question asks for a relation and a possible relaxation of the fusion
axioms. We give one at the level of the *whole* Williams--Beer redundancy
lattice (arXiv:1004.2515, equations 4--6). A colour is the upward closure
of a nonempty antichain of nonempty source sets. Redundancy order is reverse
inclusion. Joint sources use intersection of upsets, redundancy uses union.
These and the identity update are total operations, a special case of the
possibly partial operations in Carmi--Moskovich (arXiv:1409.5505, Def. 3.1).

We drop just causal invertibility. We test the remaining identities for
all mixed pairs of operations, generate every colour with dyadic gates
and recover the PI atoms from terminal readouts. We work for every
real-valued redundancy functional, including I_min. Numerical information
is read from the resulting source collection, not fused as two scalars.
No claim of invariance under the reversible second move is made.
-/

open Finset
noncomputable section
namespace OMA.S_mo_252397

abbrev Colour (n : ℕ) := {u : Set (Set (Fin n)) //
  ∅ ∉ u ∧ Set.univ ∈ u ∧ ∀ a b, a ∈ u → a ⊆ b → b ∈ u}

variable {n : ℕ}

def sources (q : Colour n) : Set (Set (Fin n)) := {a | Minimal (· ∈ q.val) a}

def input (i : Fin n) : Colour n :=
  ⟨{a | i ∈ a}, by simp, by simp, fun _ _ h e => e h⟩

inductive Gate
  | keep
  | joint
  | redundant

def update : Gate → Colour n → Colour n → Colour n
  | .keep, a, _ => a
  | .joint, a, b => ⟨a.val ∩ b.val, fun h => a.property.1 h.1,
      ⟨a.property.2.1,b.property.2.1⟩, fun s t h e =>
        ⟨a.property.2.2 s t h.1 e, b.property.2.2 s t h.2 e⟩⟩
  | .redundant, a, b => ⟨a.val ∪ b.val, fun h => h.elim a.property.1 b.property.1,
      Or.inl a.property.2.1, fun s t h e =>
        Or.imp (fun k => a.property.2.2 s t k e) (fun k => b.property.2.2 s t k e) h⟩

inductive Built : Colour n → Prop
  | leaf (i : Fin n) : Built (input i)
  | cross (g : Gate) {a b} : Built a → Built b → Built (update g a b)

/-- Williams--Beer equation (3), taking the table of specific information
for each outcome and each source as input. -/
def minimumInfo {m : ℕ} (p : Fin m → ℝ) (info : Fin m → Set (Fin n) → ℝ)
    (q : Colour n) : ℝ := ∑ s, p s * sInf (info s '' sources q)

/-- Williams--Beer equation (6) on the reachable colours. -/
def reads (R atoms : Colour n → ℝ) : Prop := by
  classical
  exact ∀ a : Colour n, Built a → R a = ∑ b : Colour n with a.val ⊆ b.val, atoms b

theorem main : ∀ n : ℕ,
    (∀ a b : Colour n, b.val ⊆ a.val ↔
      ∀ B ∈ sources b, ∃ A ∈ sources a, A ⊆ B) ∧
    (∀ a : Colour n, update .keep a = fun _ => a) ∧
    (∀ (g : Gate) (a : Colour n), update g a a = a) ∧
    (∀ (g h : Gate) (a b c : Colour n),
      update h (update g a b) c = update g (update h a c) (update h b c)) ∧
    (∀ a : Colour n, Built a) ∧
    (∀ R : Colour n → ℝ, ∃! atoms, reads R atoms) ∧
    (∀ (m : ℕ) (p : Fin m → ℝ) (info : Fin m → Set (Fin n) → ℝ),
      ∃! atoms, reads (minimumInfo p info) atoms) ∧
    (∀ f : Colour n → Colour n → Colour n,
      (∀ a b, a.val ⊆ (f a b).val) ∨ (∀ a b, (f a b).val ⊆ a.val) →
      (∀ b, Function.Injective (fun a => f a b)) → ∀ a b, f a b = a) ∧
    (2 ≤ n → ∀ g : Gate,
      (∃ undo : Colour n → Colour n → Colour n, ∀ a b, undo (update g a b) b = a) ↔
        g = .keep) := by
  sorry

end OMA.S_mo_252397
