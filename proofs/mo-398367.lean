import OMAStatements.S_mo_398367

-- Credit: @menelikbaye-digitalmethod

open Submodule
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  classical
  intro E _ _ X _ x₀ _ m _
  let d : X → E := fun z => z.val-x₀.val
  have fg : (span ℝ (Set.range d)).FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s,hs,hspan⟩ := (fg_span_iff_fg_span_finset_subset (R := ℝ) (Set.range d)).1 fg
  choose q hq using fun z : ↥s => hs z.property
  let idx := Fintype.equivFin ↥s
  let n := Fintype.card ↥s
  let p (i : Fin (n+3)) : X := if h : i.val < n then q (idx.symm ⟨i.val,h⟩) else x₀
  refine ⟨n+3, by omega, p, ?_⟩
  suffices hempty : {x : X | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ by
    rw [hempty]
    exact MeasureTheory.OuterMeasureClass.measure_empty m
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨y,hy,hxy⟩
  have base : dist x.val x₀.val = dist y.val x₀.val := by
    simpa [p, Subtype.dist_eq] using hxy ⟨n, by omega⟩
  have atq (z : ↥s) : dist x.val (q z).val = dist y.val (q z).val := by
    have hi : (idx z).val < n := (idx z).isLt
    simpa [p,hi,Subtype.dist_eq] using hxy ⟨(idx z).val, by omega⟩
  have perp : span ℝ (Set.range d) ≤ (ℝ ∙ (y.val-x.val))ᗮ := by
    rw [hspan, span_le]
    intro z hz
    let v : ↥s := ⟨z,hz⟩
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪(v : E), y.val-x.val⟫ = 0
    rw [← hq v]
    exact EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq base (atq v)
  have diff : y.val-x.val ∈ span ℝ (Set.range d) := by
    have hz : d y-d x ∈ span ℝ (Set.range d) :=
      (span ℝ (Set.range d)).sub_mem (subset_span ⟨y,rfl⟩) (subset_span ⟨x,rfl⟩)
    simpa [d] using hz
  have zero := inner_self_eq_zero.mp (mem_orthogonal_singleton_iff_inner_left.mp (perp diff))
  exact hy (Subtype.ext (sub_eq_zero.mp zero))
