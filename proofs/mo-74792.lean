import OMAStatements.S_mo_74792

open OMA.S_mo_74792 Filter Topology

namespace OMA_Helpers
noncomputable section
universe u v

abbrev T := ULift.{u} (Circle × Circle)

def q (z : ℂ) : T.{u} := ⟨(Circle.exp z.re, Circle.exp z.im)⟩

lemma loc : IsLocalHomeomorph q.{u} := by
  intro z
  obtain ⟨e, he, ee⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph z.re
  obtain ⟨f, hf, ef⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph z.im
  refine ⟨(Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans
    (e.prod f)).trans Homeomorph.ulift.symm.toOpenPartialHomeomorph,
    ⟨⟨Set.mem_univ _, he, hf⟩, Set.mem_univ _⟩, ?_⟩
  funext w
  unfold q
  rw [ee]
  change _ = ULift.up (e w.re, f w.im)
  rw [← ee, ← ef]

def c (i : ULift.{v} ℂ) : OpenPartialHomeomorph ℂ T.{u} := (loc i.down).choose

lemma cq (i : ULift.{v} ℂ) : ⇑(c.{u} i) = q := (loc i.down).choose_spec.2.symm

lemma transEq (i j : ULift.{v} ℂ) (z : ℂ) (hz : z ∈ (c.{u} j) ⁻¹' (c.{u} i).target) :
    (fun w => (c.{u} i).symm (c.{u} j w)) =ᶠ[𝓝 z]
      fun w => (w-z) + (c.{u} i).symm (c.{u} j z) := by
  simp only [cq] at hz ⊢
  let x := (c.{u} i).symm (q z)
  have hx : x ∈ (c.{u} i).source := (c.{u} i).map_target hz
  have he : q x = q.{u} z := by simpa only [cq] using (c.{u} i).right_inv hz
  have ht : Tendsto (fun w => (w-z)+x) (𝓝 z) (𝓝 x) := by
    simpa using (show Continuous (fun w : ℂ => (w-z)+x) by fun_prop).tendsto z
  filter_upwards [ht ((c.{u} i).open_source.mem_nhds hx)] with w hw
  have hq : c.{u} i ((w-z)+x) = q.{u} w := by
    rw [cq]
    have h1 := congrArg (fun t : T.{u} => t.down.1) he
    have h2 := congrArg (fun t : T.{u} => t.down.2) he
    change Circle.exp x.re = Circle.exp z.re at h1
    change Circle.exp x.im = Circle.exp z.im at h2
    have h (a b d : ℝ) (hd : Circle.exp d = Circle.exp b) :
        Circle.exp (a-b+d) = Circle.exp a := by
      rw [Circle.exp_add, hd, ← Circle.exp_add, sub_add_cancel]
    simp [q, h _ _ _ h1, h _ _ _ h2]
  rw [← hq]
  exact (c.{u} i).left_inv hw

def atlas : SurfaceAtlas 2 T.{u} (ULift.{v} ℂ) where
  chart i := (c i).symm
  covers p := by
    obtain ⟨a, ha⟩ := Circle.exp_surjective p.down.1
    obtain ⟨b, hb⟩ := Circle.exp_surjective p.down.2
    let z : ℂ := ⟨a,b⟩
    have hp : q z = p := by simp [q,z,ha,hb]
    refine ⟨⟨z⟩, ?_⟩
    rw [← hp, ← cq (ULift.up.{v} z)]
    exact (c _).map_source (loc z).choose_spec.1
  transitionAnalytic i j z hz := by
    exact ((analyticAt_id.sub analyticAt_const).add analyticAt_const).congr
      (transEq.{u} i j z hz.2).symm

lemma cd (i j : ULift.{v} ℂ) (p : T.{u}) (hi : p ∈ (atlas.{u,v}.chart i).source)
    (hj : p ∈ (atlas.{u,v}.chart j).source) :
    chartTransDeriv atlas.{u,v} i j (atlas.{u,v}.chart j p) = 1 := by
  have hh : c.{u} j ((c j).symm p) ∈ (c.{u} i).target := by
    rw [(c j).right_inv hj]; exact hi
  unfold chartTransDeriv
  change deriv (fun w => (c.{u} i).symm (c j w)) ((c j).symm p) = _
  rw [(transEq i j _ hh).deriv_eq]
  simp

def bundle : HolomorphicRankTwoBundle atlas.{u,v} where
  transition _ _ _ := ContinuousLinearMap.id ℂ _
  analytic _ _ _ _ := analyticAt_const
  transitionSelf _ _ _ _ := rfl
  transitionComp _ _ _ _ _ _ _ _ := rfl

lemma tm (i j : ULift.{v} ℂ) (z : ℂ) :
    transitionMatrix bundle.{u,v} i j z = 1 := by
  ext a b
  simp [transitionMatrix, bundle, Pi.single_apply, Matrix.one_apply]

lemma ch : FirstChernEqNegCanonical bundle.{u,v} := by
  refine ⟨fun _ _ => 1, fun _ _ _ => analyticAt_const, fun _ _ _ => one_ne_zero, ?_⟩
  intro i j p hi hj
  simp [bundleDet, tm, cd i j p hi hj]

lemma pos : PosHermitian (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · intro a b
    simp [Matrix.one_apply, eq_comm]
  intro v hv
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at ha
  simp [innerMat, Matrix.one_apply, Complex.mul_re, ← sq]
  have hp := Complex.normSq_pos.mpr ha
  rw [Complex.normSq_apply] at hp
  fin_cases a <;> simp at hp <;> nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im,
    sq_nonneg (v 1).re, sq_nonneg (v 1).im]

def conn : UnitaryConnection atlas.{u,v} bundle where
  hermitian _ _ := 1
  hermitianSmooth _ _ _ := contDiffOn_const
  hermitianPos _ _ _ := pos
  hermitianTransform _ _ _ _ _ _ := rfl
  connZ _ _ := -1
  connZbar _ _ := 1
  connZSmooth _ _ _ := contDiffOn_const
  connZbarSmooth _ _ _ := contDiffOn_const
  gaugeZ := by intros; simp [tm]; ext; simp
  gaugeZbar := by intros; simp [tm]
  unitaryZ := by intros; ext; simp [wirt1]
  unitaryZbar := by intros; ext; simp [wirt1Bar]

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74792.main) := by
  intro h
  let S := T
  let _ : ConnectedSpace S :=
    (Homeomorph.ulift : S ≃ₜ Circle × Circle).symm.surjective.connectedSpace
      Homeomorph.ulift.symm.continuous
  obtain ⟨m, hm⟩ := h 2 (by decide) S (ULift ℂ) atlas bundle ch conn
  obtain ⟨i, hi⟩ := atlas.covers (Classical.arbitrary S)
  have he := (hm i _ ((atlas.chart i).map_source hi)).1 0 0
  simp [conn] at he
