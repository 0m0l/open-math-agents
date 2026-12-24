import Mathlib

namespace OMA.S_e_deg3_emst_ratio

/-- A spanning tree oriented towards the root. The root has itself as a
sentinel parent. Each other vertex contributes the edge to its parent. -/
def RootedTree {n : ℕ} (r : Fin n) (t : Fin n → Fin n) : Prop :=
  t r = r ∧ ∀ v, ∃ k : ℕ, (t^[k]) v = r

def children {n : ℕ} (r : Fin n) (t : Fin n → Fin n) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase r).filter fun x => t x = v

def treeDegree {n : ℕ} (r : Fin n) (t : Fin n → Fin n) (v : Fin n) : ℕ :=
  (children r t v).card + if v = r then 0 else 1

noncomputable def treeLength {d n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin n) (t : Fin n → Fin n) : ℝ :=
  ∑ v ∈ Finset.univ.erase r, dist (p (t v)) (p v)

/-- One subcubic spanning tree costs at most 1.499999 times the length
of every unrestricted spanning tree. Repeated point locations are allowed. -/
theorem main : ∀ (d n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n),
    ∃ u : Fin n → Fin n, RootedTree r u ∧ (∀ v, treeDegree r u v ≤ 3) ∧
      ∀ t : Fin n → Fin n, RootedTree r t →
        treeLength p r u ≤ (1499999 / 1000000 : ℝ) * treeLength p r t := by sorry

end OMA.S_e_deg3_emst_ratio
