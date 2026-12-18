import OMAStatements.S_mo_417146
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

open OMA.S_mo_417146

theorem OMA.solution : type_of% @OMA.S_mo_417146.main := by
  intro n L
  let K := unitCube n
  let S : Set C(K, ℝ) := {f : C(K, ℝ) | (∀ x : K, |f x| ≤ L) ∧ LipschitzWith L f}
  have himg : (ContinuousMap.toFun '' S : Set (K → ℝ)) =
      {g : K → ℝ | (∀ x : K, |g x| ≤ L) ∧ ∀ x y : K, dist (g x) (g y) ≤ (L : ℝ) * dist x y} := by
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨f, ⟨hb, hlip⟩, rfl⟩
      exact ⟨hb, fun x y => hlip.dist_le_mul x y⟩
    · rintro ⟨hb, hlip⟩
      have hL : LipschitzWith L g := LipschitzWith.of_dist_le_mul hlip
      exact ⟨⟨g, hL.continuous⟩, ⟨hb, hL⟩, rfl⟩
  have hclosed : IsClosed (ContinuousMap.toFun '' S : Set (K → ℝ)) := by
    rw [himg]
    have h1 : IsClosed {g : K → ℝ | ∀ x : K, |g x| ≤ L} := by
      have heq : {g : K → ℝ | ∀ x : K, |g x| ≤ L} =
          ⋂ x : K, (fun g : K → ℝ => |g x|) ⁻¹' Set.Iic (L : ℝ) := by
        ext g; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_Iic.preimage (continuous_abs.comp (continuous_apply x))
    have h2 : IsClosed {g : K → ℝ | ∀ x y : K, dist (g x) (g y) ≤ (L : ℝ) * dist x y} := by
      have heq : {g : K → ℝ | ∀ x y : K, dist (g x) (g y) ≤ (L : ℝ) * dist x y} =
          ⋂ x : K, ⋂ y : K, (fun g : K → ℝ => dist (g x) (g y)) ⁻¹' Set.Iic ((L : ℝ) * dist x y) := by
        ext g; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_Iic.preimage ((continuous_apply x).dist (continuous_apply y))
    exact h1.inter h2
  have hsub : (ContinuousMap.toFun '' S : Set (K → ℝ)) ⊆
      Set.pi Set.univ fun _ : K => Set.Icc (-(L : ℝ)) (L : ℝ) := by
    rw [himg]
    rintro g ⟨hb, -⟩ x _
    exact abs_le.1 (hb x)
  have hbox : IsCompact (Set.pi Set.univ fun _ : K => Set.Icc (-(L : ℝ)) (L : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hS1 : IsCompact (ContinuousMap.toFun '' S : Set (K → ℝ)) :=
    hbox.of_isClosed_subset hclosed hsub
  have hS2 : Equicontinuous (fun (f : S) => (f.1 : K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    refine ⟨ε / ((L : ℝ) + 1), div_pos hε hL1, fun y hy f => ?_⟩
    have hlip : dist (f.1 x) (f.1 y) ≤ (L : ℝ) * dist x y := f.2.2.dist_le_mul x y
    calc
      dist (f.1 x) (f.1 y) ≤ (L : ℝ) * dist x y := hlip
      _ ≤ ((L : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
      _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left (dist_comm y x ▸ hy) hL1
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  exact ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS2
