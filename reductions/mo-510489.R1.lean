import OMAStatements.S_mo_510489
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Topology.Homeomorph.Defs

namespace OMA.R_mo_510489_R1

open Set Metric
open scoped NNReal InnerProductSpace
open OMA.S_mo_510489

/-- Ambient Jordan–Schönflies extension in the form used for polygon exhaustion. -/
def H1 : Prop :=
  ∀ {C : Set Plane}, (sphere (0 : Plane) 1 ≃ₜ C) →
    ∃ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = C

/-- Uniform polygonal decomposition with supported circular cuts and quantitative short paths. -/
def H2 : Prop :=
  let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  let interior (g : Curve) := g '' Ioo 0 1
  ∃ (A : ℝ≥0) (b M k : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < k ∧
    ∀ P : Set Plane, polygon P → ∃ G : Set Curve,
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ interior g, ∀ y ∈ interior h,
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / (A : ℝ) * min t (1-t) ≤ dist (g t) z

/-- An exhaustion and compactness transfer from supported polygonal decompositions. -/
def H3 : Prop :=
  (∀ {C : Set Plane}, (sphere (0 : Plane) 1 ≃ₜ C) →
    ∃ F : Plane ≃ₜ Plane, F '' sphere (0 : Plane) 1 = C) →
  (let polygon (P : Set Plane) :=
    IsOpen P ∧ Bornology.IsBounded P ∧ OMA.S_mo_510489.IsSimplyConnected P ∧
    ∃ (s : Curve) (m : ℕ) (t : Fin (m+1) → ℝ),
      3 ≤ m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
      ContinuousOn s interval ∧ InjOn s (Ico 0 1) ∧ s 0 = s 1 ∧ s '' interval = frontier P ∧
      ∀ i : Fin m, MapsTo s (Icc (t i.castSucc) (t i.succ))
        (segment ℝ (s (t i.castSucc)) (s (t i.succ)))
  let interior (g : Curve) := g '' Ioo 0 1
  ∃ (A : ℝ≥0) (b M k : ℝ), 1 ≤ A ∧ 0 < b ∧ 0 < M ∧ 0 < k ∧
    ∀ P : Set Plane, polygon P → ∃ G : Set Curve,
      (∀ g ∈ G, IsCrosscut P g ∧
        ∃ (a v : ℂ) (w : ℝ) (c : Plane) (r : ℝ),
          EqOn g (fun t => Complex.orthonormalBasisOneI.repr
            (a + v * (t : ℂ) * dslope Complex.exp 0 ((w : ℂ) * Complex.I * (t : ℂ)))) interval ∧
          |w| ≤ 2 * Real.pi ∧ ball c r ⊆ P ∧ MapsTo g interval (closedBall c r) ∧
          g 0 ∈ sphere c r ∧ g 1 ∈ sphere c r ∧ ‖v‖ ≤ M * dist (g 0) (g 1) ∧
          k * ‖v‖ * r ≤ |⟪Complex.orthonormalBasisOneI.repr v, g 0 - c⟫_ℝ|) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → ∀ x ∈ interior g, ∀ y ∈ interior h,
        ∀ r > 0, ball x r ⊆ P → ball y r ⊆ P → b * r ≤ dist x y) ∧
      ∀ x y, (∃ g : Curve, IsPath (remainder P G) x y g) →
        ∃ g : Curve, IsPath (remainder P G) x y g ∧
          LipschitzOnWith (A * ⟨dist x y, dist_nonneg⟩) g interval ∧
          ∀ t ∈ Ioo 0 1, ∀ z ∉ remainder P G,
            dist x y / (A : ℝ) * min t (1-t) ≤ dist (g t) z) →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set Plane, IsOpen U →
    OMA.S_mo_510489.IsSimplyConnected U → ∃ G : Set Curve,
      G.Countable ∧ (∀ g ∈ G, IsCrosscut U g) ∧
      (∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint (g '' Ioo 0 1) (h '' Ioo 0 1)) ∧
      IsOpen (remainder U G) ∧ ComponentsQuasiconvex (remainder U G) C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_510489.main := by
  intro htop hpolygon hlimit
  exact hlimit htop hpolygon

end OMA.R_mo_510489_R1
