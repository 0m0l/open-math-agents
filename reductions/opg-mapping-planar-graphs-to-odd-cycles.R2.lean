import OMAStatements.S_opg_mapping_planar_graphs_to_odd_cycles

/-!
# Odd-girth reduction for the planar odd-cycle homomorphism conjecture

Naserasr's high odd-girth bound leaves only graphs that actually contain a
cycle of length `4k+1`, under the original ordinary-girth hypothesis.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

/-- The high odd-girth case, stated as Corollary 5 of arXiv:2611.08862. -/
def H1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G →
    (∀ (v : V) (w : G.Walk v v), w.IsCycle → Odd w.length → 4 * k + 3 ≤ w.length) →
    Nonempty (G →g cycleGraph (2 * k + 1))

/-- The borderline case has a shortest odd cycle of length `4k+1`. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    Nonempty (G →g cycleGraph (2 * k + 1))

theorem main : H1 → H2 → type_of% @OMA.S_opg_mapping_planar_graphs_to_odd_cycles.main := by
  intro high borderline k hk V _ G planar girth
  by_cases hcycle : ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1
  · exact borderline k hk V G planar girth hcycle
  · apply high k hk V G planar
    intro v w hw hodd
    have lower : 4 * k ≤ w.length :=
      ENat.natCast_le_natCast.mp (girth.trans (egirth_le_length hw))
    have hne : w.length ≠ 4 * k + 1 := fun eq => hcycle ⟨v, w, hw, eq⟩
    obtain ⟨a, ha⟩ := hodd
    omega

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2
