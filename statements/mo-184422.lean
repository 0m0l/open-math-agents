import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Nonmeager sets after the product of two random forcings
Source: https://mathoverflow.net/questions/184422/nonmeager-in-random-times-random-extension
Credit: @Cameron-Lyons

No. We prove the upper bound non(M) in the extension ≤ b of the
ground model. Start, for instance, in the usual model obtained
by adjoining ℵ₂ random reals to a CH model, where b = ℵ₁ and
non(M) ≥ ℵ₂. The product is ccc. Details are in the proof file.

Here is the ground-model dense-set formulation of the stronger
bound. Use the Cantor group and its translation-invariant probability
(the fair coin law). A condition is a pair of positive Borel sets.
A name for a sequence of finite blocks on [n,m_n), m_n > n,
is read on a countable maximal antichain for each n. List the
decisions with repetitions allowed. We only require predensity
and allow even inconsistent labels on overlapping rectangles.

For any ground family of strictly increasing maps unbounded in
eventual domination, use the proposed names
   x_f(k) = r₀(f(k)) XOR r₁(f(k)),
where r₀,r₁ are the two generic reals. For each table one fixed f
will force agreement on infinitely many of its blocks. The test
below gives a common stronger rectangle witnessing agreement, in
every condition and past every cutoff.

This is precisely a nonmeagerness test. In the extension a meager
set is covered by an increasing sequence of closed nowhere dense
sets. For each n one finite word appended to any n-bit prefix
takes the cylinder off the nth closed set. Conversely reals matching
only finitely many of any such sequence of blocks form a meager
set. A name can be completed arbitrarily outside a condition.
Thus no condition can force the displayed family to be meager.
-/

namespace OMA.S_mo_184422

open Set Filter Function MeasureTheory PiNat
open scoped Classical Topology ENNReal BigOperators

noncomputable section

abbrev Bits := ℕ → Bool

def shift (z x : Bits) : Bits := fun k => xor (z k) (x k)

def coin (μ : Measure Bits) : Prop :=
  ∀ (z : Bits) (s : Set Bits), MeasurableSet s → μ (shift z ⁻¹' s) = μ s

def positive (μ : Measure Bits) (s : Set Bits) : Prop :=
  MeasurableSet s ∧ 0 < μ.real s

structure Decision where
  left : Set Bits
  right : Set Bits
  stop : ℕ
  word : Bits

abbrev Table := ℕ → ℕ → Decision

def predense (μ : Measure Bits) (D : Table) : Prop :=
  (∀ n j, positive μ (D n j).left ∧ positive μ (D n j).right ∧ n < (D n j).stop) ∧
    ∀ n, ∀ X Y, positive μ X → positive μ Y →
      ∃ j, 0 < μ.real (X ∩ (D n j).left) ∧ 0 < μ.real (Y ∩ (D n j).right)

def unboundedFamily (F : Set (ℕ → ℕ)) : Prop :=
  (∀ f ∈ F, StrictMono f) ∧ ∀ g : ℕ → ℕ, ∃ f ∈ F, ∀ N, ∃ n ≥ N, g n < f n

def agrees (μ : Measure Bits) (D : Table) (f : ℕ → ℕ) (N : ℕ) (X Y : Set Bits) : Prop :=
  ∃ n ≥ N, ∃ j, ∃ A B : Set Bits, positive μ A ∧ positive μ B ∧
    A ⊆ X ∩ (D n j).left ∧ B ⊆ Y ∩ (D n j).right ∧
    ∀ x ∈ A, ∀ y ∈ B, ∀ k, n ≤ k → k < (D n j).stop →
      xor (x (f k)) (y (f k)) = (D n j).word k

def matchesBlock (x : Bits) (n m : ℕ) (u : Bits) : Prop :=
  ∀ k, n ≤ k → k < m → x k = u k

def blockSmall (S : Set Bits) : Prop :=
  ∃ (m : ℕ → ℕ) (u : ℕ → Bits), (∀ n, n < m n) ∧
    ∀ x ∈ S, ∀ᶠ n in atTop, ¬ matchesBlock x n (m n) (u n)

def productCCC (μ : Measure Bits) : Prop :=
  ∀ A : Set (Set Bits × Set Bits), (∀ p ∈ A, positive μ p.1 ∧ positive μ p.2) →
    (∀ p ∈ A, ∀ q ∈ A, 0 < μ.real (p.1 ∩ q.1) → 0 < μ.real (p.2 ∩ q.2) → p = q) →
      A.Countable

theorem main :
    (∀ S : Set Bits, IsMeagre S ↔ blockSmall S) ∧
    ∀ (μ : Measure Bits) [IsProbabilityMeasure μ], coin μ → productCCC μ ∧
    ∀ F, unboundedFamily F → ∀ D, predense μ D →
    ∃ f ∈ F, ∀ N X Y, positive μ X → positive μ Y → agrees μ D f N X Y := by
  sorry

end

end OMA.S_mo_184422
