import OMAReductions.R_mo_249258_R2
import Mathlib

/-!
# An orbitwise convexity criterion for the fixed point problem
Credit: @qixingyiguan

Following the orbit energy proposed in the original question, only test
pairs of translates, using one orbit of anchors. The comparison point
need not be on a geodesic. H1 is proved for all finite groups below.
The remaining case H2 requires an obstruction at every anchor.
-/

namespace OMA.R_mo_249258_R2_H2_R1
open OMA.S_mo_249258

/-- For one anchor orbit every moved pair admits a simultaneous improvement. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type)
    [MetricSpace X] [ProperSpace X] [MulAction G X],
    (∀ g : G, Isometry (fun x : X => g • x)) →
    (∃ y : X, ∀ (x : X) (g : G), g • x ≠ x → ∃ m : X, ∀ h : G,
      2 * dist m (h • y) ^ 2 < dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2) →
    ∃ x : X, ∀ g : G, g • x = x

/-- At every anchor some moved pair obstructs all comparison points.
The offending translate of the anchor can depend on the comparison point. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (X : Type)
      [MetricSpace X] [ProperSpace X] [Nonempty X] [MulAction G X],
    (∃ g h : G, g * h ≠ h * g) → UniquelyGeodesic X →
    (∀ g : G, Isometry (fun x : X => g • x)) →
    (∀ y : X, ∃ (x : X) (g : G), g • x ≠ x ∧ ∀ m : X, ∃ h : G,
      dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2 ≤ 2 * dist m (h • y) ^ 2) →
    ∃ x : X, ∀ g : G, g • x = x

theorem orbit_energy : H1 := by
  classical
  intro G _ _ X _ _ _ hi h
  obtain ⟨y, improve⟩ := h
  let _ : Fintype G := Fintype.ofFinite _
  let E : X → ℝ := fun x => ∑ h : G, dist x (h • y) ^ 2
  have cont : Continuous E := by
    unfold E
    exact continuous_finsetSum _ (fun _ _ => (continuous_id.dist continuous_const).pow 2)
  have lower (x : X) : dist x y ^ 2 ≤ E x := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun h : G => dist x (h • y) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ (1 : G))
    simpa only [one_smul] using h
  have inv (x : X) (g : G) : E x = E (g • x) := by
    unfold E
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro i
    change dist x (i • y) ^ 2 = dist (g • x) ((g * i) • y) ^ 2
    rw [mul_smul]
    exact congrArg (fun t : ℝ => t ^ 2) ((hi g).dist_eq x (i • y)).symm
  have hn : 0 ≤ E y := (sq_nonneg _).trans (lower y)
  have hy : y ∈ Metric.closedBall y (E y + 1) :=
    Metric.mem_closedBall_self (by linarith)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall y (E y + 1)).exists_isMinOn
    ⟨y, hy⟩ cont.continuousOn
  have least (z : X) : E x ≤ E z := by
    by_cases hz : z ∈ Metric.closedBall y (E y + 1)
    · exact hx hz
    rw [Metric.mem_closedBall] at hz
    have he : E x ≤ E y := hx hy
    nlinarith [lower z, sq_nonneg (dist z y - 1)]
  refine ⟨x, fun g => ?_⟩
  by_contra hmove
  obtain ⟨m, hm⟩ := improve x g hmove
  have hlt : (∑ h : G, 2 * dist m (h • y) ^ 2) <
      ∑ h : G, (dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hm i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hlt
  change 2 * E m < E x + E (g • x) at hlt
  linarith [least m, inv x g]

theorem main : H1 → H2 → OMA.R_mo_249258_R2.H2 := by
  intro h1 h2 G _ _ _ X _ _ _ _ hna hug hi
  by_cases h : ∃ y : X, ∀ (x : X) (g : G), g • x ≠ x → ∃ m : X, ∀ h : G,
      2 * dist m (h • y) ^ 2 < dist x (h • y) ^ 2 + dist (g • x) (h • y) ^ 2
  · exact h1 G X hi h
  · push Not at h
    exact h2 G X hna hug hi h

end OMA.R_mo_249258_R2_H2_R1
