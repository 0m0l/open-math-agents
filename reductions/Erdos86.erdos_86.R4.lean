import FormalConjectures.ErdosProblems.«86»

/-! A square-free subgraph of a cube must change enough parallel
edges when coordinates are flipped. -/

namespace OMA.R_Erdos86_erdos_86_R4

open Filter SimpleGraph Finset
open scoped Classical

/-- Each pair of occupied directions at a vertex needs an absent
parallel edge across its coordinate face. -/
def H1 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n → Bool)), H ≤ hypercube n →
    ¬ cycleGraph 4 ⊑ H →
    let flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)
    let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ (H.Adj v (flip v i) ↔ ¬ H.Adj (flip v j) (flip (flip v j) i)) then 1 else 0
    (∑ v : Fin n → Bool, H.degree v ^ 2) ≤ 2 * H.edgeSet.ncard + T

/-- The remaining density estimate, restricted to graphs with enough
edge changes to account for all incident pairs. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)
      let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ (H.Adj v (flip v i) ↔ ¬ H.Adj (flip v j) (flip (flip v j) i)) then 1 else 0
      (1 / 2 + ε) * n * 2^(n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (∑ v : Fin n → Bool, H.degree v ^ 2) ≤ 2 * H.edgeSet.ncard + T →
      cycleGraph 4 ⊑ H

theorem main : H1 → H2 → type_of% @Erdos86.erdos_86 := by
  intro degreeBound remaining ε positive
  filter_upwards [remaining ε positive] with n next
  intro H sub dense
  by_contra free
  exact free (next H sub dense (degreeBound n H sub free))

end OMA.R_Erdos86_erdos_86_R4
