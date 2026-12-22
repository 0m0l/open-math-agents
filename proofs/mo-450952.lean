import OMAStatements.S_mo_450952

open Set Metric MeasureTheory
open scoped ENNReal

private theorem thinNet {X : Type*} [MetricSpace X] (s : ℝ) (hs : 0 < s) (A : Finset X) :
    ∃ F : Finset X, (↑F : Set X).PairwiseDisjoint (fun x => ball x s) ∧
      ∀ x ∈ A, ∃ y ∈ F, dist x y < 2*s := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨F,hF,hcov⟩ := ih
    by_cases ha : ∃ y ∈ F, dist a y < 2*s
    · exact ⟨F,hF,fun x hx => (Finset.mem_insert.mp hx).elim (fun he => he ▸ ha) (hcov x)⟩
    · push Not at ha
      refine ⟨insert a F, ?_, ?_⟩
      · rw [Finset.coe_insert]
        apply Set.pairwiseDisjoint_insert.mpr
        exact ⟨hF,fun y hy _ => ball_disjoint_ball (by linarith [ha y hy])⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨x,Finset.mem_insert_self _ _,by simpa using hs⟩
        · obtain ⟨y,hy,hd⟩ := hcov x hx
          exact ⟨y,Finset.mem_insert_of_mem hy,hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_450952.main := by
  classical
  intro X _ _ _ _ μ _ n δ R hμ _ _ _ C hC htop hex l _ hl r hr _
  obtain ⟨s,hs,hsr,hscale⟩ := hex r hr
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ball x s)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hs⟩)
  obtain ⟨F,hF,hcov⟩ := thinNet s hs A
  refine ⟨s,hs,hsr,F,hF,?_⟩
  have hcover : univ ⊆ ⋃ y ∈ F, ball y (3*s) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hA hx)
    obtain ⟨y,hy,hay⟩ := hcov a ha
    exact mem_iUnion₂.mpr ⟨y,hy, by
      have h := mem_ball.mp hxa
      exact mem_ball.mpr (by linarith [dist_triangle x a y])⟩
  have hsum : μ univ ≤ C * ∑ x ∈ F, μ (ball x s) := calc
    _ ≤ _ := measure_mono hcover
    _ ≤ _ := measure_biUnion_finset_le F _
    _ ≤ ∑ x ∈ F, C * μ (ball x s) := Finset.sum_le_sum (fun x _ => hscale x)
    _ = _ := (Finset.mul_sum ..).symm
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
  calc
    l * μ univ < C⁻¹ * μ univ := by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hμ (measure_ne_top _ _) hl
    _ ≤ C⁻¹ * (C * ∑ x ∈ F, μ (ball x s)) := mul_le_mul_right hsum _
    _ = _ := ENNReal.inv_mul_cancel_left hC0 htop.ne

