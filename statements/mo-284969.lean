import Mathlib
/-! # Constructing the Von Neumann Hierarchy at ω+ω in a structural set theory
https://mathoverflow.net/questions/284969 -/
namespace OMA.S_mo_284969

/-- The collection formula: one set B with a labeling into the natural numbers,
whose occupied levels form the finite tower. Equivalences are bijective relations;
the powerset equivalence says the successor fiber classifies subsets of the fiber. -/
def Tower {S : Type*} (El : S → Type) (a : S) (n : ℕ) (x : S) : Prop :=
  ∃ B : S, ∃ p : El B → ℕ, (∀ b, p b ≤ n) ∧
    Nonempty ({b // p b = 0} ≃ El a) ∧ Nonempty ({b // p b = n} ≃ El x) ∧
    ∀ k < n, Nonempty ({b // p b = k+1} ≃ Set {b // p b = k})

/-- A collected family, with a copy of the index object and disjoint fibers. -/
def Collected {S : Type*} (El : S → Type) (I : S) (R : El I → S → Prop) (B : S) : Prop :=
  ∃ J : S, ∃ e : El J ≃ El I, ∃ p : El B → El J,
    ∀ j, ∃ x, R (e j) x ∧ Nonempty ({b // p b = j} ≃ El x)

theorem main : ∀ (S : Type*) (El : S → Type) (N E : S) (num : El N ≃ ℕ), IsEmpty (El E) →
    (∀ x, ∃ y, Nonempty (El y ≃ Set (El x))) →
    (∀ x y, ∃ z, Nonempty (El z ≃ El x ⊕ El y)) →
    (∀ a : S, (∀ i : El N, ∃ x, Tower El a (num i) x) →
      ∃ B, Collected El N (fun i => Tower El a (num i)) B) →
    ∃ W D T : S,
      Collected El N (fun i => Tower El E (num i)) W ∧
      Collected El N (fun i => Tower El W (num i)) D ∧
      Collected El N (fun i => Tower El N (num i)) T ∧
      Cardinal.mk (El W) = (ZFSet.vonNeumann Ordinal.omega0).card ∧
      Cardinal.mk (El D) = (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0)).card ∧
      Cardinal.mk (El T) = (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0)).card := by sorry
end OMA.S_mo_284969
