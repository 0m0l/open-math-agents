import Mathlib

/-!
# Panyushev's duality for root-poset antichains

Source: https://mathoverflow.net/questions/331431
Credit: @i-qedaudit

The question refers to Conjecture 6.1 of Panyushev, *Ad-nilpotent ideals of a
Borel subalgebra: generators and duality* (https://arxiv.org/abs/math/0303107).
It asks for an involution for all types. Defant and Hopkins give the classical
types in Theorem 1.4 and restate the conjecture in Conjecture 2.11
(https://arxiv.org/abs/2101.02329).

The six conditions of Conjecture 6.1 describe the required compatibility.
The same operation receives the positive and simple root sets of each standard
parabolic subsystem. This lets the component and deletion equations compare
actual sets of root vectors. Heights are one-based, so height one is the set
of simple roots and one plus the largest height is the empty layer.
-/

namespace OMA.S_mo_331431

universe u v w

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
variable (P : RootPairing ι ℝ M N) [Fintype ι]

/-- Nonnegative integral combinations of the selected simple roots. -/
def positiveCone (J : Finset ι) : AddSubmonoid M :=
  AddSubmonoid.closure (↑(J.map P.root) : Set M)

/-- The positive roots of the standard parabolic subsystem with simple indices J. -/
noncomputable def positiveIndices (J : Finset ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => P.root i ∈ positiveCone P J

noncomputable def positiveRoots (J : Finset ι) : Finset M :=
  (positiveIndices P J).map P.root

def admissible (J : Finset ι) (A : Finset M) : Prop :=
  A ⊆ positiveRoots P J ∧ IsAntichain (fun x y => y-x ∈ positiveCone P J) (A : Set M)

/-- A disjoint orthogonal split of the simple roots gives a direct sum of root systems. -/
def orthogonalSplit (I K : Finset ι) : Prop :=
  Disjoint I K ∧ ∀ i ∈ I, ∀ k ∈ K, P.pairing i k = 0

def connectedBasis (J : Finset ι) : Prop := by
  classical
  exact J.Nonempty ∧ ∀ I K, I ∪ K = J → orthogonalSplit P I K → I = ∅ ∨ K = ∅

noncomputable def layer (b : P.Base) (J : Finset ι) (k : ℤ) : Finset M := by
  classical
  exact ((positiveIndices P J).filter fun i => b.height i = k).map P.root

/-- RootForm is Weyl-invariant and gives the length classes on each irreducible component. -/
noncomputable def lengthCount (A : Finset M) (s : ℝ) : ℕ := by
  classical
  exact (A.filter fun x => P.RootForm x x = s).card

def dualityLaws (b : P.Base) (dual : Finset M → Finset M → Finset M → Finset M) : Prop := by
  classical
  let d (J : Finset ι) := dual (positiveRoots P J) (J.map P.root)
  exact ∀ J ⊆ b.support,
    (∀ A, admissible P J A →
      admissible P J (d J A) ∧ d J (d J A) = A ∧
      A.card + (d J A).card = J.card ∧
      (∀ s : ℝ, lengthCount P A s + lengthCount P (d J A) s = lengthCount P (J.map P.root) s) ∧
      (∀ a ∈ J, (P.root a ∈ A →
          d J A ⊆ positiveRoots P (J.erase a) ∧ d J A = d (J.erase a) (A.erase (P.root a))) ∧
        (A ⊆ positiveRoots P (J.erase a) → d J A = insert (P.root a) (d (J.erase a) A)))) ∧
    (∀ I K, I ∪ K = J → orthogonalSplit P I K →
      ∀ A, admissible P J A →
        d J A = d I (A ∩ positiveRoots P I) ∪ d K (A ∩ positiveRoots P K)) ∧
    (connectedBasis P J →
      ∀ θ ∈ positiveIndices P J, (∀ i ∈ positiveIndices P J, b.height i ≤ b.height θ) →
      ∀ k : ℤ, 1 ≤ k → k ≤ b.height θ + 1 →
        d J (layer P b J k) = layer P b J (b.height θ + 2 - k))

/-- For every real root space there is a coherent involution on the antichains of all
finite reduced crystallographic based root systems in it, including their parabolics. -/
theorem main : ∀ (V : Type u) [AddCommGroup V] [Module ℝ V],
    ∃ dual : Finset V → Finset V → Finset V → Finset V,
      ∀ (I : Type v) (W : Type w) [Fintype I] [AddCommGroup W] [Module ℝ W]
        (Q : RootPairing I ℝ V W) [Q.IsRootSystem] [Q.IsReduced] [Q.IsCrystallographic]
        (b : Q.Base), dualityLaws Q b dual := by
  sorry

end OMA.S_mo_331431
