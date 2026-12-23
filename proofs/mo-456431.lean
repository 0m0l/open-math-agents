import OMAStatements.S_mo_456431
import Mathlib

-- Problem: mo-456431
-- Upstream: https://mathoverflow.net/questions/456431
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set OMA.S_mo_456431

theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  let R : Bool → Box := fun t => ⟨(0,0,0), 2, 1, 1, by norm_num, t⟩
  let C : ℝ → Box := fun t => ⟨(3,t,t), 1, 1, 1, by norm_num, false⟩
  constructor
  · refine ⟨R false, R true, C 0, ?_, ?_, ?_⟩
    · unfold data
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext v w
      simp [squaredDist, vertex, R]
      ring
    · apply Set.disjoint_left.mpr
      intro p hp hq
      have h := (abs_le.mp hp.1).2
      have k := (abs_le.mp hq.1).1
      norm_num [R, C] at h k
      linarith
    · let f : ℝ × ℝ → Point := fun p => (2,p)
      have hi : Isometry f := by
        apply Isometry.of_dist_eq
        intro x y
        simp [f, Prod.dist_eq]
      let U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
      apply lt_of_lt_of_le _ (measure_mono (s := f '' U) ?_)
      · rw [hi.hausdorffMeasure_image (Or.inl (by norm_num)),
          hausdorffMeasure_prod_real]
        exact (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume
          ⟨(0,0), by norm_num [mem_prod]⟩
      · rintro _ ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
        have h₁ : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        have h₂ : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
        norm_num [surface, R, C, f, h₁, h₂]
  · refine ⟨R false, C 2, ⟨(2,1,1), by norm_num [surface, R, C]⟩, ?_⟩
    let inst : NullSingletonClass (μH[2] : Measure Point) :=
      Measure.nullSingletonClass_hausdorff Point (by norm_num)
    apply measure_mono_null _ (measure_singleton (μ := μH[2]) ((2,1,1) : Point))
    rintro p ⟨hp,hq⟩
    have hx := (abs_le.mp hp.1).2
    have hy := (abs_le.mp hp.2.1).2
    have hz := (abs_le.mp hp.2.2.1).2
    have kx := (abs_le.mp hq.1).1
    have ky := (abs_le.mp hq.2.1).1
    have kz := (abs_le.mp hq.2.2.1).1
    norm_num [R, C] at hx hy hz kx ky kz
    apply mem_singleton_iff.mpr
    exact Prod.ext (by change p.1 = 2; linarith)
      (Prod.ext (by change p.2.1 = 1; linarith) (by change p.2.2 = 1; linarith))
