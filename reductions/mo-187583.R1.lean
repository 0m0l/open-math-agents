import OMAStatements.S_mo_187583

-- Credit: @bigdegenenergy
namespace OMA.R_mo_187583_R1

open Set OMA.S_mo_187583
open scoped ContDiff Manifold

/-- A shared positively transverse vector field provides an affine normalization
of both conormals, so that they can be joined before restoring unit norm. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    (p q : Conormals M) (V : M → E → E),
    PlaneField p → PlaneField q → Foliated q →
    (∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target) →
    (∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
      fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
        (V a (chartAt E a x)) = V b (chartAt E b x)) →
    (∀ a y, y ∈ (chartAt E a).target → 0 < p a y (V a y) ∧ 0 < q a y (V a y)) →
    ∃ K : unitInterval → Conormals M, ContinuousFamily K ∧ K 0 = p ∧ K 1 = q

/-- The residual path-component problem for inputs with no common positive transversal. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M], PositiveCharts M →
    ∀ p : Conormals M, PlaneField p →
    (¬ ∃ (q : Conormals M) (V : M → E → E), PlaneField q ∧ Foliated q ∧
      (∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target) ∧
      (∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
        fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
          (V a (chartAt E a x)) = V b (chartAt E b x)) ∧
      (∀ a y, y ∈ (chartAt E a).target → 0 < p a y (V a y) ∧ 0 < q a y (V a y))) →
    ∃ K : unitInterval → Conormals M, ContinuousFamily K ∧ K 0 = p ∧ Foliated (K 1)

/-- The positive-dimensional relative deformation problem. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M], PositiveCharts M →
    ∀ (d : ℕ), 0 < d → ∀ (p : Disk d → Conormals M), ContinuousFamily p →
      (∀ x : Disk d, ‖x.val‖ = 1 → Foliated (p x)) →
      ∃ H : unitInterval × Disk d → Conormals M, ContinuousFamily H ∧
        (∀ x, H (0, x) = p x) ∧
        (∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → H (t, x) = p x) ∧
        ∀ x, Foliated (H (1, x))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_187583.main := by
  classical
  intro h₁ h₂ h₃ M _ _ _ _ _ hor d p hp hb
  cases d with
  | succ n => exact h₃ M hor (n + 1) (Nat.succ_pos n) p hp hb
  | zero =>
    let o : Disk 0 := ⟨0, Metric.mem_closedBall.mpr (by simp)⟩
    have hval (x : Disk 0) : x.val = 0 := Subsingleton.elim _ _
    have hx (x : Disk 0) : x = o := Subtype.ext (hval x)
    have hpath : ∃ K : unitInterval → Conormals M,
        ContinuousFamily K ∧ K 0 = p o ∧ Foliated (K 1) := by
      by_cases hex : ∃ (q : Conormals M) (V : M → E → E), PlaneField q ∧ Foliated q ∧
          (∀ a, ContDiffOn ℝ ∞ (V a) (chartAt E a).target) ∧
          (∀ a b x : M, x ∈ (chartAt E a).source → x ∈ (chartAt E b).source →
            fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
              (V a (chartAt E a x)) = V b (chartAt E b x)) ∧
          (∀ a y, y ∈ (chartAt E a).target →
            0 < p o a y (V a y) ∧ 0 < q a y (V a y))
      · obtain ⟨q, V, hq, hF, hs, hV, hpos⟩ := hex
        obtain ⟨K, hK, h0, h1⟩ := h₁ M (p o) q V (hp.1 o) hq hF hs hV hpos
        exact ⟨K, hK, h0, h1.symm ▸ hF⟩
      · exact h₂ M hor (p o) (hp.1 o) hex
    obtain ⟨K, hK, h0, hF⟩ := hpath
    refine ⟨fun z => K z.1, ⟨fun z => hK.1 z.1, ?_⟩, ?_, ?_, fun _ => hF⟩
    · intro a k
      exact (hK.2 a k).comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun w hw => ⟨mem_univ _, hw.2⟩)
    · intro x
      simpa only [hx x] using h0
    · intro t x hx'
      simp [hval x] at hx'

end OMA.R_mo_187583_R1
