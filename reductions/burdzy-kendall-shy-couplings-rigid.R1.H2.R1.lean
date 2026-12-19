import OMAReductions.R_burdzy_kendall_shy_couplings_rigid_R1

/-!
# Split of `burdzy-kendall-shy-couplings-rigid.R1.H2` into Planar (`d = 2`) vs Higher Dimensions (`3 ≤ d`)

Separates non-convex bounded connected open domains supporting shy couplings into planar
domains (`d = 2`) and spatial/higher-dimensional domains (`3 ≤ d`).
-/

open MeasureTheory Set Filter OMA.S_burdzy_kendall_shy_couplings_rigid
open scoped ENNReal NNReal Topology ContDiff

namespace OMA.R_burdzy_kendall_shy_couplings_rigid_R1_H2_R1

/-- Rigidity of shy couplings on non-convex bounded connected planar domains (`d = 2`). -/
def H1 : Prop :=
  ∀ D : Set (E 2),
    IsOpen D → IsConnected D → Bornology.IsBounded D → ¬ Convex ℝ D →
    IsCompact (closure D) → 0 < Metric.diam D → D.Nontrivial →
    (∃ (P : Measure (Paths 2 × Paths 2)) (ε : ℝ),
      Shy D P ∧ 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D}) →
    ∃ (P : Measure (Paths 2 × Paths 2)) (f : E 2 → E 2),
      Shy D P ∧ ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.2 t = f (p.1 t)

/-- Rigidity of shy couplings on non-convex bounded connected domains in dimension `3 ≤ d`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ D : Set (E d),
    IsOpen D → IsConnected D → Bornology.IsBounded D → ¬ Convex ℝ D →
    IsCompact (closure D) → 0 < Metric.diam D → D.Nontrivial →
    (∃ (P : Measure (Paths d × Paths d)) (ε : ℝ),
      Shy D P ∧ 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D}) →
    ∃ (P : Measure (Paths d × Paths d)) (f : E d → E d),
      Shy D P ∧ ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.2 t = f (p.1 t)

theorem main : H1 → H2 → OMA.R_burdzy_kendall_shy_couplings_rigid_R1.H2 := by
  intro h1 h2 d hd D hopen hconn hbdd hnc hcomp hdiam hnt hshy
  by_cases hd2 : d = 2
  · subst hd2
    exact h1 D hopen hconn hbdd hnc hcomp hdiam hnt hshy
  · exact h2 d (by omega) D hopen hconn hbdd hnc hcomp hdiam hnt hshy

end OMA.R_burdzy_kendall_shy_couplings_rigid_R1_H2_R1
