import Mathlib

/-!
# Graph decompositions in projective geometries

Source: https://arxiv.org/abs/1907.03194
Authors: Marco Buratti, Anamari Nakić, and Alfred Wassermann
Credit: @marcusbuffett

Conjecture 10.2. A regular graph on `[v-1]_q` vertices of degree
`qi`, where `1 ≤ i ≤ [v-2]_q`, admits a graceful Singer labeling.

Graphs are represented by symmetric irreflexive Boolean adjacency matrices.
Differences are counted on ordered adjacent pairs, as in Definition 9.1.
A Singer difference set is the image of a hyperplane under the cyclic
numbering of projective points by a Singer cycle.
-/

namespace OMA.S_arxiv_1907_03194

/-- The projective number `[v]_q = 1 + q + ⋯ + q^(v-1)`. -/
def qInteger (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => 1 + q * qInteger q v

def setDifferenceCount {m : ℕ} (D : Finset (ZMod m)) (δ : ZMod m) : ℕ :=
  ((D.product D).filter fun p => p.1 - p.2 = δ).card

def edgeDifferenceCount {k m : ℕ} (adj : Fin k → Fin k → Bool)
    (f : Fin k → ZMod m) (δ : ZMod m) : ℕ :=
  ((Finset.univ.product Finset.univ).filter
    fun p : Fin k × Fin k => adj p.1 p.2 = true ∧ f p.1 - f p.2 = δ).card

/-- Representatives of one projective point differ by a nonzero scalar. -/
def SamePoint {K : Type} [Field K] {v : ℕ} (x y : Fin v → K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ x = c • y

def IsSingerSet (K : Type) [Field K] [Fintype K] (v : ℕ)
    (q : ℕ) (D : Finset (ZMod (qInteger q v))) : Prop :=
  let m := qInteger q v
  D.card = qInteger q (v - 1) ∧
  (∀ δ : ZMod m, δ ≠ 0 → setDifferenceCount D δ = qInteger q (v - 2)) ∧
  ∃ (T : (Fin v → K) ≃ₗ[K] (Fin v → K)) (x : Fin v → K)
      (h : (Fin v → K) →ₗ[K] K),
    x ≠ 0 ∧ h ≠ 0 ∧ SamePoint ((T : (Fin v → K) → Fin v → K)^[m] x) x ∧
    (∀ y : Fin v → K, y ≠ 0 →
      ∃! a : ZMod m, SamePoint ((T : (Fin v → K) → Fin v → K)^[a.val] x) y) ∧
    ∀ a : ZMod m, a ∈ D ↔ h ((T : (Fin v → K) → Fin v → K)^[a.val] x) = 0

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (q v i : ℕ),
      Fintype.card K = q →
      let k := qInteger q (v - 1)
      1 ≤ i → i ≤ qInteger q (v - 2) →
      ∀ adj : Fin k → Fin k → Bool,
        (∀ u, adj u u = false) →
        (∀ u w, adj u w = adj w u) →
        (∀ u, (Finset.univ.filter fun w => adj u w = true).card = q * i) →
        ∃ (D : Finset (ZMod (qInteger q v))) (f : Fin k → ZMod (qInteger q v)),
          IsSingerSet K v q D ∧ Function.Injective f ∧ (∀ u, f u ∈ D) ∧
          ∀ δ : ZMod (qInteger q v), δ ≠ 0 → edgeDifferenceCount adj f δ = i := by
  sorry

end OMA.S_arxiv_1907_03194
