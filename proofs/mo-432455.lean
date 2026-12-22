import OMAStatements.S_mo_432455
import Mathlib
open OMA.S_mo_432455 Set Topology
private def clock (t : ℝ) : unitInterval := ⟨min 1 (max 0 (2*t-1)), by constructor <;> grind⟩
private theorem clock_cont : Continuous clock := by unfold clock; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_432455.main := by
  classical
  intro n S
  constructor
  · intro h
    obtain ⟨e⟩ := h.hequiv_unit'
    obtain ⟨H⟩ := e.left_inv
    let c := e.invFun ()
    let T : Set (ℝ × E n) := {p | p = 0 ∨ 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ S}
    have ht : StarConvex ℝ 0 T := by
      rintro p (hp | ⟨hp,hs⟩) a b - hb -
      · simp [hp,T]
      rcases hb.eq_or_lt with rfl | hb
      · simp [T]
      right
      exact ⟨by simp; positivity, by simpa [smul_smul, hb.ne'] using hs⟩
    let i : C(S,T) := ⟨fun x => ⟨(1,x.val), Or.inr (by simp [x.property])⟩, by fun_prop⟩
    let x (p : T) : S := if h : p.val.1⁻¹ • p.val.2 ∈ S then ⟨_,h⟩ else c
    let r (p : T) := H (clock p.val.1, x p)
    have hx (p : T) (hp : 0 < p.val.1) : (x p).val = p.val.1⁻¹ • p.val.2 := by
      obtain he | hs := p.2 <;> simp_all [x]
    have hc : Continuous r := by
      apply continuous_iff_continuousAt.2
      intro p
      have hh : Continuous (fun q : T => q.val.1) := by fun_prop
      by_cases hp : 0 < p.val.1
      · have hxc : ContinuousAt x p := by
          apply IsInducing.subtypeVal.continuousAt_iff.2
          apply ContinuousAt.congr_of_eventuallyEq ((hh.continuousAt.inv₀ hp.ne').smul (show ContinuousAt (fun q : T => q.val.2) p by fun_prop))
          filter_upwards [hh.continuousAt.eventually (lt_mem_nhds hp)] with q hq using hx q hq
        exact H.continuous.continuousAt.comp (((clock_cont.comp hh).continuousAt).prodMk hxc)
      · apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := c))
        filter_upwards [hh.continuousAt.eventually (gt_mem_nhds (show p.val.1 < 1/2 by linarith))] with q hq
        simp [r, show clock q.val.1 = 0 from Subtype.ext (by simp [clock]; grind)]; rfl
    refine ⟨T,0,Or.inl rfl,ht,i,⟨r,hc⟩,fun y => ?_⟩
    have hi : x (i y) = y := Subtype.ext (by simpa [i] using hx (i y) (by norm_num [i]))
    change H (clock 1,x (i y)) = y
    rw [hi,show clock 1 = 1 from Subtype.ext (by norm_num [clock])]
    exact H.map_one_left y
  · rintro ⟨T,c,hc,ht,i,r,hi⟩
    obtain ⟨e⟩ := (ht.contractibleSpace ⟨c,hc⟩).hequiv_unit'
    obtain ⟨H⟩ := e.left_inv
    exact ⟨⟨e.toFun.comp i, r.comp e.invFun, ⟨{ toFun := fun p => r (H (p.1,i p.2)), map_zero_left := by simp, map_one_left := fun x => by simpa using hi x }⟩, .refl _⟩⟩
