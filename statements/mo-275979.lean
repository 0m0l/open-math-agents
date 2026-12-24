import Mathlib

/-!
Source: https://mathoverflow.net/questions/275979

Question 2 asks whether every section of a forgetful projection between real flag
manifolds has a discrete version on coordinate axes. The precise claim is that for
every inclusion of dimension sets and every continuous section there is a real
basis of the ambient space for which the section sends coordinate flags to
coordinate flags. Here a coordinate subspace is the span of a subset of that
same basis. The Grassmannian has the quotient topology from independent real
frames, and a flag manifold has the induced topology in the product of its
Grassmannians. Including the ambient space as the last subspace is optional,
since it is fixed. The statement addresses Q2 of the post.
-/

namespace OMA.S_mo_275979

abbrev V (n : ℕ) := Fin n → ℝ

def Grass (n k : ℕ) := {U : Submodule ℝ (V n) // Module.finrank ℝ U = k}

abbrev Frame (n k : ℕ) := {v : Fin k → V n // LinearIndependent ℝ v}

def frameGrass {n k : ℕ} (v : Frame n k) : Grass n k :=
  ⟨Submodule.span ℝ (Set.range v.1), by simpa using finrank_span_eq_card v.2⟩

instance (n k : ℕ) : TopologicalSpace (Grass n k) :=
  TopologicalSpace.coinduced (frameGrass (n := n) (k := k)) inferInstance

abbrev Flag (n : ℕ) (S : Finset ℕ) :=
  {f : (k : S) → Grass n k // ∀ i j : S, i.val ≤ j.val → (f i).1 ≤ (f j).1}

def forget {n : ℕ} {A B : Finset ℕ} (h : A ⊆ B) (f : Flag n B) : Flag n A :=
  ⟨fun k => f.1 ⟨k.val, h k.property⟩,
    fun i j hij => f.2 ⟨i.val, h i.property⟩ ⟨j.val, h j.property⟩ hij⟩

def Coordinate {n : ℕ} {S : Finset ℕ} (b : Module.Basis (Fin n) ℝ (V n))
    (f : Flag n S) : Prop :=
  ∀ k : S, ∃ t : Finset (Fin n), t.card = k.val ∧
    (f.1 k).1 = Submodule.span ℝ (b '' (t : Set (Fin n)))

theorem main :
    ∀ (n : ℕ) (A B : Finset ℕ) (h : A ⊆ B),
    (∀ k ∈ B, 1 ≤ k ∧ k ≤ n) → ∀ (s : Flag n A → Flag n B),
    Continuous s → Function.RightInverse s (forget h) →
    ∃ b : Module.Basis (Fin n) ℝ (V n), ∀ f : Flag n A,
      Coordinate b f → Coordinate b (s f) := by
  sorry

end OMA.S_mo_275979
