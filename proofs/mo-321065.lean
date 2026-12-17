import OMAStatements.S_mo_321065
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open Set Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_321065.main := by
  classical
  intro H _ _ _ M _ _ n L hdim hcharts
  choose p v hp hn hd hv using hcharts
  have hzero : (0 : Fin n → ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hwiden : ball (0 : Fin n → ℂ) (1 / 16) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  obtain ⟨t, _, hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : M ↦ p x '' ball 0 (1 / 16)) (fun x _ ↦ hn x)
  let V : Submodule ℂ H := Submodule.span ℂ ((fun x ↦ v x 0) '' (t : Set M))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (t.finite_toSet.image _)
  let Q : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - V.starProjection
  have hQ (y : H) : Q y = 0 ↔ y ∈ V := by
    change y - V.starProjection y = 0 ↔ y ∈ V
    rw [sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  have hcenter (x : M) (hx : x ∈ t) : Q (v x 0) = 0 :=
    (hQ _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hline (x : M) (z : Fin n → ℂ) (hz : z ∈ ball 0 1) :
      L (p x z) = Submodule.span ℂ {v x z} := by
    have hpos : 0 < ‖v x z‖ := lt_of_lt_of_le (by norm_num) (hv x z hz).2.1
    exact eq_span_singleton_of_mem_of_finrank_eq_one (hdim _).1 (hv x z hz).1
      (norm_pos_iff.mp hpos)
  -- Measure the largest residual among the lifts on all the unit balls.
  let A : Set ℝ := {r | r = 0 ∨ ∃ (x : M) (z : Fin n → ℂ),
    z ∈ ball 0 1 ∧ r = ‖Q (v x z)‖}
  let R : ℝ := sSup A
  have hA : BddAbove A := by
    refine ⟨‖Q‖ * 2, ?_⟩
    intro r hr
    rcases hr with (rfl | ⟨x, z, hz, rfl⟩)
    · positivity
    · exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv x z hz).2.2 (norm_nonneg _))
  have hnonempty : (0 : ℝ) ∈ A := Or.inl rfl
  have hR : 0 ≤ R := le_csSup hA hnonempty
  have hbound (x : M) (z : Fin n → ℂ) (hz : z ∈ ball 0 1) :
      ‖Q (v x z)‖ ≤ R := le_csSup hA (Or.inr ⟨x, z, hz, rfl⟩)
  have hsmall (x : M) (hx : x ∈ t) (z : Fin n → ℂ) (hz : z ∈ ball 0 (1 / 16)) :
      ‖Q (v x z)‖ ≤ R / 16 := by
    have hm : MapsTo (Q ∘ v x) (ball 0 1) (closedBall ((Q ∘ v x) 0) R) := by
      intro w hw
      simpa [Function.comp_apply, hcenter x hx] using hbound x w hw
    have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (Q.differentiable.comp_differentiableOn (hd x)) hm (hwiden hz)
    have hz' : ‖z‖ ≤ 1 / 16 := le_of_lt (by simpa using hz)
    calc
      ‖Q (v x z)‖ ≤ R * ‖z‖ := by simpa [Function.comp_apply, hcenter x hx] using hs
      _ ≤ R * (1 / 16) := mul_le_mul_of_nonneg_left hz' hR
      _ = R / 16 := by ring
  -- Every lift is a bounded scalar multiple of a lift from the finite subcover.
  have hshrink (x : M) (z : Fin n → ℂ) (hz : z ∈ ball 0 1) :
      ‖Q (v x z)‖ ≤ R / 4 := by
    obtain ⟨i, hi, w, hw, heq⟩ := mem_iUnion₂.mp (hcover (mem_univ (p x z)))
    have hmem := (hv x z hz).1
    rw [← heq, hline i w (hwiden hw)] at hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have ha' := mul_le_mul_of_nonneg_left (hv i w (hwiden hw)).2.1 (norm_nonneg a)
    rw [← norm_smul, ha] at ha'
    have ha4 : ‖a‖ ≤ 4 := by linarith [(hv x z hz).2.2]
    rw [← ha, map_smul, norm_smul]
    calc
      ‖a‖ * ‖Q (v i w)‖ ≤ 4 * (R / 16) :=
        mul_le_mul ha4 (hsmall i hi w hw) (norm_nonneg _) (by norm_num)
      _ = R / 4 := by ring
  have hsup : R ≤ R / 4 := by
    refine csSup_le ⟨0, hnonempty⟩ ?_
    intro r hr
    rcases hr with (rfl | ⟨x, z, hz, rfl⟩)
    · positivity
    · exact hshrink x z hz
  have hRzero : R = 0 := by linarith
  refine ⟨V, inferInstance, fun x ↦ ?_⟩
  have hmem : v x 0 ∈ V := (hQ _).1 (norm_le_zero_iff.mp (hRzero ▸ hbound x 0 hzero))
  simpa only [hp x] using (hline x 0 hzero).le.trans
    (Submodule.span_le.mpr (singleton_subset_iff.mpr hmem))
