import Mathlib

/-!
# Selecting an almost disjoint family in a given family of sets

Taras Banakh asks for the greatest cardinal `a'` such that every family of
fewer than `a'` infinite subsets of the naturals has an almost-disjoint refinement.
The answer is the continuum. In particular `a' ≤ r < c` is impossible for any
cardinal `r`, including the reaping number.

The first conjunct expresses the greatest-cardinal property. Each selected
set is infinite and contained in its assigned input, and two distinct
selected sets have finite intersection. The second conjunct also gives a
refinement with finite intersection at any two distinct indices.

Santi Spadaro identifies this known answer as a consequence of Theorem 2.1
of Baumgartner, Hajnal and Máté, *Weak saturation properties of ideals*.
Bowler, Geschke and Pitz give the refinement theorem as Theorem 3.1 of
*Minimal obstructions for normal spanning trees*, crediting Hechler independently.

https://mathoverflow.net/questions/357695#comment899650_357695
https://www.researchgate.net/publication/267113047_Weak_saturation_properties_of_ideals
https://www.math.uni-hamburg.de/home/geschke/papers/MinimalObstructions.pdf#page=9
-/

namespace OMA.S_mo_357695

open scoped Cardinal

universe u

def HasRefinement {ι : Type u} (X : ι → Set ℕ) : Prop :=
  ∃ A : ι → Set ℕ,
    (∀ i, (A i).Infinite ∧ A i ⊆ X i) ∧
    (Set.range A).Pairwise (fun s t => (s ∩ t).Finite)

def RefinementBound (b : Cardinal.{u}) : Prop :=
  ∀ (ι : Type u), Cardinal.mk ι < b →
    ∀ X : ι → Set ℕ, (∀ i, (X i).Infinite) → HasRefinement X

theorem main :
    IsGreatest {b : Cardinal.{u} | RefinementBound b} 𝔠 ∧
    (∀ (ι : Type u), Cardinal.mk ι < 𝔠 →
      ∀ X : ι → Set ℕ, (∀ i, (X i).Infinite) →
        ∃ A : ι → Set ℕ,
          (∀ i, (A i).Infinite ∧ A i ⊆ X i) ∧
          Pairwise (fun i j => (A i ∩ A j).Finite)) := by
  sorry

end OMA.S_mo_357695
