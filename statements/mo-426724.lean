import Mathlib

/-!
# When does the tangent microbundle of a closed orientable topological $4k$-manifold have a trivial rank 2 subbundle?

Source: https://mathoverflow.net/questions/426724
Credit: @qadmium
Conventions: TOP 2-fields in Stern, Definition 3.1 and Theorem 3.2 (doi:10.1016/0040-9383(75)90007-5).
The top real Betti number detects orientability. OnVertices counts vertices, Cochain uses degree.
A signed diagonal cup matrix of full middle dimension computes the signature up to orientation.
-/

namespace OMA.S_mo_426724

open CategoryTheory AlgebraicTopology

noncomputable section

abbrev Plane := Fin 2 → ℝ

variable {M : Type} [TopologicalSpace M]

def LocallyFlat (n : ℕ) (f : C(Plane, M)) : Prop :=
  Topology.IsEmbedding f ∧
  ∀ u : Plane, ∃ e : OpenPartialHomeomorph (Plane × (Fin (n - 2) → ℝ)) M,
    (u, 0) ∈ e.source ∧ ∀ v : Plane, (v, 0) ∈ e.source → e (v, 0) = f v

def HasTopTwoField (M : Type) [TopologicalSpace M] (n : ℕ) : Prop :=
  ∃ f : C(M, C(Plane, M)), ∀ x, f x 0 = x ∧ LocallyFlat n (f x)

def betti (M : Type) [TopologicalSpace M] (d : ℕ) : ℕ :=
  let H := (singularHomologyFunctor (ModuleCat.{0} ℝ) d).obj (ModuleCat.of ℝ ℝ)
  Module.finrank ℝ (H.obj (TopCat.of M))

def euler (M : Type) [TopologicalSpace M] (n : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (n + 1), (-1 : ℤ) ^ d * (betti M d : ℤ)

abbrev OnVertices (M : Type) [TopologicalSpace M] (r : ℕ) :=
  C(↥(stdSimplex ℝ (Fin r)), M) → ℝ

abbrev Cochain (M : Type) [TopologicalSpace M] (d : ℕ) := OnVertices M (d + 1)

def δ {r : ℕ} (a : OnVertices M r) : OnVertices M (r + 1) :=
  fun σ => ∑ i : Fin (r + 1), (-1 : ℝ) ^ i.val *
    a (σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩)

def IsExact {d : ℕ} (a : Cochain M d) : Prop :=
  ∃ b : OnVertices M d, a = δ b

def cup {d : ℕ} (a b : Cochain M d) : Cochain M (d + d) :=
  let front := Fin.castLE (Nat.succ_le_succ (Nat.le_add_right d d))
  let back : Fin (d + 1) → Fin (d + d + 1) := Fin.natAdd d
  fun σ =>
    a (σ.comp ⟨stdSimplex.map front, stdSimplex.continuous_map front⟩) *
    b (σ.comp ⟨stdSimplex.map back, stdSimplex.continuous_map back⟩)

def SignatureMultipleOfFour (M : Type) [TopologicalSpace M] (d : ℕ) : Prop :=
  ∃ (u : Cochain M (d + d)) (a : Fin (betti M d) → Cochain M d)
    (s : Fin (betti M d) → ℤ),
    δ u = 0 ∧ ¬ IsExact u ∧
    (∀ i, δ (a i) = 0 ∧ (s i = 1 ∨ s i = -1)) ∧
    (∀ i j, IsExact (cup (a i) (a j) - if i = j then s i • u else 0)) ∧
    4 ∣ ∑ i, s i

theorem main :
    ∀ (k : ℕ), 1 < k →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Fin (4 * k) → ℝ) M],
      betti M (4 * k) = 1 →
      (HasTopTwoField M (4 * k) ↔
        euler M (4 * k) = 0 ∧ SignatureMultipleOfFour M (2 * k)) := by
  sorry

end

end OMA.S_mo_426724
