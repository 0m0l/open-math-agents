import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.LocalExtr

/-!
# Can information theory characterise a (topological) space?

Source: https://mathoverflow.net/questions/438636 (Tessa van der Heiden)
Credit: @PianothShaveck (astra63-campaign5-A, gpt-6.3-astra)

The question asks for a way to characterize a network of marked points of
an arbitrary objective, and for partitions of its local minima. We use the
sublevel path connectivity network (as in disconnectivity graphs), with
inactive points isolated. No smoothness or finiteness of the set is assumed.
We give information determining every labelled restriction, hence the whole
network, without claiming to reconstruct the ambient space up to homeomorphism.
For the symmetry example we use coordinate permutations preserving the
objective, including a swap when f(x,y) = f(y,x) identically.
-/

open Finset
noncomputable section
namespace OMA.S_mo_438636

abbrev Point (d : ℕ) := Fin d → ℝ

def byValue {d : ℕ} (f : Point d → ℝ) (x y : Point d) := f x = f y

def bySymmetry {d : ℕ} (f : Point d → ℝ) (x y : Point d) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), (∀ z, f (z ∘ σ) = f z) ∧ y = x ∘ σ

def linked {d : ℕ} (f : Point d → ℝ) (t : ℝ) (x y : Point d) : Prop :=
  x = y ∨ JoinedIn {z | f z ≤ t} x y

def edges {n : ℕ} (r : Fin n → Fin n → Prop) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun p => p.1 < p.2 ∧ r p.1 p.2

/-- Rényi entropy of order two of the block label of a random index with
probabilities proportional to w. The collision sum is expanded over the
diagonal and the two orientations of each within-block pair. -/
def entropy {n : ℕ} (w : Fin n → ℕ) (r : Fin n → Fin n → Prop) : ℝ :=
  -Real.log (((∑ i, w i ^ 2) + 2 * ∑ p ∈ edges r, w p.1 * w p.2 : ℕ) /
    ((∑ i, w i : ℕ) : ℝ) ^ 2)

def restrictTo {d n : ℕ} (x : Fin n → Point d) (r : Point d → Point d → Prop)
    (i j : Fin n) := r (x i) (x j)

/-- Each partition can be distinguished from every other partition on the
same sample, by one entropy measurement with weights fixed before sampling. -/
def identifies {n : ℕ} (w : Fin n → ℕ) (r : Fin n → Fin n → Prop) : Prop :=
  Equivalence r ∧ ∀ s, Equivalence s → (entropy w r = entropy w s ↔ r = s)

theorem main : ∀ (d : ℕ) (f : Point d → ℝ),
    Equivalence (byValue f) ∧ Equivalence (bySymmetry f) ∧
    (∀ x y, bySymmetry f x y → byValue f x y) ∧
    (∀ t, Equivalence (linked f t)) ∧
    (∀ n : ℕ, 0 < n → ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧
      (∀ x : Fin n → {z | IsLocalMin f z},
        identifies w (restrictTo (fun i => (x i).val) (byValue f)) ∧
        identifies w (restrictTo (fun i => (x i).val) (bySymmetry f))) ∧
      ∀ x : Fin n → Point d,
        (∀ t, identifies w (restrictTo x (linked f t))) ∧
        ∀ t u, t ≤ u →
          (∀ i j, linked f t (x i) (x j) → linked f u (x i) (x j)) ∧
          (entropy w (restrictTo x (linked f u)) < entropy w (restrictTo x (linked f t)) ↔
            ∃ i j, ¬ linked f t (x i) (x j) ∧ linked f u (x i) (x j))) := by
  sorry

end OMA.S_mo_438636
