import OMAStatements.S_mo_242825
import Mathlib
open OMA.S_mo_242825 Set
private lemma closedOne : IsClosed (range (F 1)) := by
  have he : range (F 1) = {v : V | v.1.1 = Real.exp v.2.1} ∩ {v : V | v.2.2 = 0} := by
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      simp [F]
    · rintro ⟨h,k⟩
      change v.1.1 = Real.exp v.2.1 at h
      change v.2.2 = 0 at k
      exact ⟨(v.2.1,v.1.2), by ext <;> simp [F,h,k]⟩
  rw [he]
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
private lemma notClosedZero : ¬ IsClosed (range (F 0)) := by
  intro h
  let g : ℝ → V := fun x => ((x,0),(0,0))
  have eqn : g ⁻¹' range (F 0) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨p,hp⟩
      have e := congrArg (fun v : V => v.1.1) hp
      have ex : Real.exp p.1 = x := by simpa [F, g] using e
      rw [← ex]
      exact Real.exp_pos p.1
    · intro hx
      exact ⟨(Real.log x,0), by simp [F,g,Real.exp_log hx]⟩
  have hh := h.preimage (show Continuous g by dsimp [g]; fun_prop)
  rw [eqn] at hh
  have hz : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; simp
  rw [hh.closure_eq] at hz
  exact (lt_irrefl (0 : ℝ)) hz
 theorem OMA.solution : type_of% @OMA.S_mo_242825.main := by
  refine ⟨by unfold F; fun_prop, ?_, ?_⟩
  · intro t
    constructor
    · refine Topology.IsEmbedding.of_comp (f := F t) (g := fun v : V => v.1)
          (by unfold F; fun_prop) (by fun_prop) ?_
      convert (Real.isOpenEmbedding_exp.isEmbedding.prodMap
        (Topology.IsEmbedding.id : Topology.IsEmbedding (id : ℝ → ℝ))) using 1
      ext p <;> rfl
    · intro p
      let a := ContinuousLinearMap.fst ℝ ℝ ℝ
      let b := ContinuousLinearMap.snd ℝ ℝ ℝ
      have ha : HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1) (Real.exp p.1 • a) p := (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p a.hasFDerivAt
      have hd := (ha.prodMk b.hasFDerivAt).prodMk ((a.hasFDerivAt.const_smul t).prodMk (hasFDerivAt_const (0:ℝ) p))
      rw [show fderiv ℝ (F t) p = _ from hd.fderiv]
      simpa [omega,a,b] using Real.exp_pos p.1
  · rintro ⟨h,hh⟩
    apply notClosedZero
    have hc := closedOne.preimage h.continuous
    rwa [← hh, Set.preimage_image_eq _ h.injective] at hc
