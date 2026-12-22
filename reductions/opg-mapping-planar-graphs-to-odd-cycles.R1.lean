import OMAStatements.S_opg_mapping_planar_graphs_to_odd_cycles
import Mathlib

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

/-- Every `2`-colorable graph admits a homomorphism to `cycleGraph (2 * k + 1)` for `k ≥ 1`. -/
lemma colorable_two_hom_cycle {V : Type} {G : SimpleGraph V}
    (hc : G.Colorable 2) {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (G →g cycleGraph (2 * k + 1)) := by
  obtain ⟨c⟩ := hc
  rcases k with _ | k'
  · omega
  let z : Fin (2 * (k' + 1) + 1) := ⟨0, by omega⟩
  let o : Fin (2 * (k' + 1) + 1) := ⟨1, by omega⟩
  have hadj : (cycleGraph (2 * (k' + 1) + 1)).Adj z o := by
    change (cycleGraph ((2 * k' + 1) + 2)).Adj z o
    rw [SimpleGraph.cycleGraph_adj]
    right
    ext
    simp [z, o]
  refine ⟨⟨fun v => if c v = 0 then z else o, ?_⟩⟩
  intro u v huv
  have hne : c u ≠ c v := c.valid huv
  have hu : c u = 0 ∨ c u = 1 := by
    rcases c u with ⟨val, hlt⟩
    interval_cases val <;> [left; right] <;> rfl
  have hv : c v = 0 ∨ c v = 1 := by
    rcases c v with ⟨val, hlt⟩
    interval_cases val <;> [left; right] <;> rfl
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  · exact absurd (hu0.trans hv0.symm) hne
  · simp [hu0, hv1, hadj]
  · simp [hu1, hv0, hadj.symm]
  · exact absurd (hu1.trans hv1.symm) hne

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    Nonempty (G →g cycleGraph 3)

def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    Nonempty (G →g cycleGraph (2 * k + 1))

theorem main : H1 → H2 → type_of% @OMA.S_opg_mapping_planar_graphs_to_odd_cycles.main := by
  intro h1 h2 k hk V _ G hpl hgirth
  by_cases hc : G.Colorable 2
  · exact colorable_two_hom_cycle hc hk
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · exact h1 V G hpl hgirth hc
    · exact h2 k hk2 V G hpl hgirth hc

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1
