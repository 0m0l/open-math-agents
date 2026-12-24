import OMAStatements.S_mo_371620
import Mathlib

-- Problem: mo-371620
-- Upstream: https://mathoverflow.net/questions/371620
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_371620
open OMA.S_mo_371620 Filter Topology
open scoped Manifold ContDiff
noncomputable section
universe u

abbrev P := Plane 1
abbrev E := Model 1
abbrev C := AddCircle (1 : ℝ)
abbrev T := C × C
abbrev B := ULift.{u} Bool
abbrev X := B.{u} × T

def coord : P ≃L[ℝ] ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

def shear : E ≃ₜ ℝ × ℝ where
  toFun x := (coord x.1, x.2 + Real.sqrt 2 * coord x.1)
  invFun x := (coord.symm x.1, x.2 - Real.sqrt 2 * x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def proj : E →+ T where
  toFun x := (↑(coord x.1), ↑(x.2 + Real.sqrt 2 * coord x.1))
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    rw [add_add_add_comm x.2 y.2]
    simp

lemma localProj : IsLocalHomeomorph proj := by
  let f : ℝ → C := fun x => ↑x
  have hf : IsLocalHomeomorph f := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph
  have h : IsLocalHomeomorph (Prod.map f f) := by
    intro x
    obtain ⟨e, he, h⟩ := hf x.1
    obtain ⟨d, hd, k⟩ := hf x.2
    exact ⟨e.prod d, ⟨he,hd⟩, congrArg₂ Prod.map h k⟩
  exact h.comp shear.isLocalHomeomorph

lemma onto : Function.Surjective proj := by
  rintro ⟨x,y⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨shear.symm (a,b), ?_⟩
  change Prod.map (fun t : ℝ => (t : C)) (fun t : ℝ => (t : C))
    (shear (shear.symm (a,b))) = _
  rw [Homeomorph.apply_symm_apply]
  exact Prod.ext ha hb

def line : P →+ T where
  toFun v := proj (v,0)
  map_zero' := map_zero proj
  map_add' x y := by simpa using map_add proj (x,0) (y,0)

lemma faithful : Function.Injective line := by
  apply (injective_iff_map_eq_zero line).2
  intro v hv
  have h : (↑(coord v) : C) = 0 := congrArg Prod.fst hv
  have k : (↑((0:ℝ) + Real.sqrt 2 * coord v) : C) = 0 := congrArg Prod.snd hv
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).mp k
  simp only [zsmul_eq_mul, mul_one, zero_add] at hn hm
  by_cases hn0 : n = 0
  · apply coord.injective
    simp [← hn, hn0]
  · exfalso
    apply irrational_sqrt_two.ne_rational m n
    rw [eq_div_iff (by exact_mod_cast hn0 : (n : ℝ) ≠ 0), hn, hm]

lemma charts (t : T) : ∃ e : OpenPartialHomeomorph E T, t ∈ e.target ∧ ⇑e = proj := by
  obtain ⟨x,rfl⟩ := onto t
  obtain ⟨e,hx,h⟩ := localProj x
  exact ⟨e, h.symm ▸ e.map_source hx, h.symm⟩

def liftChart (b : B) (e : OpenPartialHomeomorph E T) : OpenPartialHomeomorph X E where
  toFun x := e.symm x.2
  invFun z := (b,e z)
  source := {b} ×ˢ e.target
  target := e.source
  map_source' _ hx := e.map_target hx.2
  map_target' _ hz := ⟨rfl,e.map_source hz⟩
  left_inv' _ hx := Prod.ext (Eq.symm hx.1) (e.right_inv hx.2)
  right_inv' _ hz := e.left_inv hz
  open_source := (isOpen_discrete _).prod e.open_target
  open_target := e.open_source
  continuousOn_toFun := e.symm.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
  continuousOn_invFun := continuousOn_const.prodMk e.continuousOn

instance atlasX : ChartedSpace E X where
  atlas := {c | ∃ b, ∃ e : OpenPartialHomeomorph E T, ⇑e = proj ∧ c = liftChart b e}
  chartAt p := liftChart p.1 (charts p.2).choose
  mem_chart_source p := ⟨rfl,(charts p.2).choose_spec.1⟩
  chart_mem_atlas p := ⟨_,_,(charts p.2).choose_spec.2,rfl⟩

lemma formula (e : OpenPartialHomeomorph E T) (he : ⇑e = proj)
    (t : T) (z : E) (hz : t + proj z ∈ e.target) :
    ∀ᶠ w in 𝓝 z, e.symm (t + proj w) = e.symm (t + proj z) + (w - z) := by
  have hc : ContinuousAt (fun w => e.symm (t + proj z) + (w - z)) z := by fun_prop
  have hs : e.symm (t + proj z) + (z - z) ∈ e.source := by
    simpa using e.map_target hz
  filter_upwards [hc (e.open_source.mem_nhds hs)] with w hw
  change e.symm (t + proj z) + (w - z) ∈ e.source at hw
  have h := e.right_inv hz
  rw [he] at h
  have h' := e.left_inv hw
  rw [he, map_add, h, map_sub, add_assoc, add_sub_cancel] at h'
  exact h'

instance smoothX : IsManifold 𝓘(ℝ, E) ∞ X := by
  apply isManifold_of_contDiffOn
  rintro c d ⟨b,e,he,rfl⟩ ⟨a,f,hf,rfl⟩ z hz
  have h : e z ∈ f.target := hz.1.2.2
  rw [he] at h
  change ContDiffWithinAt ℝ ∞ (fun w => f.symm (e w)) _ z
  rw [he]
  have hl := formula f hf 0 z (by simpa using h)
  simp only [zero_add] at hl
  have hc : ContDiffAt ℝ ∞ (fun w => f.symm (proj z) + (w - z)) z := by fun_prop
  exact (hc.congr_of_eventuallyEq hl).contDiffWithinAt

lemma shift (g : P → P) (u a : P) (hg : ∀ᶠ v in 𝓝 u, g v = a + v) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ g u := by
  let s := {v | g v = a + v}
  let e := (Homeomorph.addLeft a).toOpenPartialHomeomorph.restr s
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, ?_, ?_⟩,
    ⟨Set.mem_univ _, mem_interior_iff_mem_nhds.mpr hg⟩, ?_⟩
  · apply contMDiffOn_iff_contDiffOn.mpr
    change ContDiffOn ℝ ∞ (fun v => a + v) _
    fun_prop
  · apply contMDiffOn_iff_contDiffOn.mpr
    change ContDiffOn ℝ ∞ (fun v => -a + v) _
    fun_prop
  · intro v hv
    exact (show v ∈ s from interior_subset hv.2)

open Classical in
def swap (x : X) : X :=
  (if x.2 = 0 then ⟨!x.1.down⟩ else x.1, x.2)

lemma twice (x : X) : swap (swap x) = x := by
  rcases x with ⟨⟨b⟩,t⟩
  by_cases h : t = 0 <;> simp [swap,h]

def leaf (x : X) (v : P) : X := swap ((swap x).1, x.2 + line v)

lemma base (x : X) : leaf x 0 = x := by
  unfold leaf
  rw [map_zero, add_zero]
  exact twice x

lemma action (x : X) (u v : P) : leaf (leaf x u) v = leaf x (u + v) := by
  unfold leaf
  rw [twice, map_add, ← add_assoc]
  rfl

lemma fol : PlaneFoliation 1 (leaf.{u}) := by
  refine ⟨?_, fun x => ⟨0,base x⟩, ?_, ?_⟩
  · intro x u v h
    have hh : x.2 + line u = x.2 + line v := congrArg Prod.snd h
    exact faithful (add_left_cancel hh)
  · rintro x _ ⟨u,rfl⟩
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨u+v,(action x u v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v-u, by rw [action, add_sub_cancel]⟩
  · intro p
    let c := chartAt E p
    refine ⟨c, ⟨⟨c.toPartialEquiv, c.open_source, c.open_target,
      contMDiffOn_chart, contMDiffOn_chart_symm⟩, mem_chart_source E p, fun _ _ => rfl⟩, ?_⟩
    let e := (charts p.2).choose
    filter_upwards [c.open_source.mem_nhds (mem_chart_source E p)] with q hq
    intro x u hu
    subst q
    have h : x.2 + proj (u,0) ∈ e.target := hq.2
    have ht : Tendsto (fun v : P => (v,(0:ℝ))) (𝓝 u) (𝓝 (u,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hl := ht.eventually (formula e (charts p.2).choose_spec.2 x.2 (u,0) h)
    change ∀ᶠ v in 𝓝 u, c (leaf x v) = c (leaf x u) + ((v,(0:ℝ)) - (u,0)) at hl
    constructor
    · apply shift _ _ ((c (leaf x u)).1 - u)
      filter_upwards [hl] with v hv
      rw [hv, Prod.fst_add, Prod.fst_sub]
      abel
    · filter_upwards [hl] with v hv
      rw [hv, Prod.snd_add, Prod.snd_sub, sub_zero, add_zero]

lemma impossible (a : P → X → X) (h0 : ∀ x, a 0 x = x)
    (hc : Continuous (Function.uncurry a))
    (hr : ∀ x, Set.range (fun u => a u x) = Set.range (leaf x)) : False := by
  let x : X := (⟨false⟩,0)
  obtain ⟨v,hv⟩ := exists_ne (0 : P)
  have hn : line v ≠ 0 := fun h => hv (faithful (h.trans (map_zero line).symm))
  have hm : leaf x v ∈ Set.range (fun u => a u x) := by
    rw [hr]
    exact ⟨v,rfl⟩
  obtain ⟨w, hw⟩ := hm
  change a w x = leaf x v at hw
  have h : IsLocallyConstant (fun u => (a u x).1) :=
    (IsLocallyConstant.iff_continuous _).mpr
      (hc.comp (continuous_id.prodMk continuous_const)).fst
  have he := h.apply_eq_of_preconnectedSpace w 0
  change (a w x).1 = (a 0 x).1 at he
  rw [hw, h0] at he
  simp [leaf, swap, x, hn] at he

end
end OMA.Aux_mo_371620

open OMA.Aux_mo_371620 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371620.main) := by
  intro h
  obtain ⟨a,h0,_,hc,_,hr⟩ := h 1 X leaf fol
  exact impossible a h0 hc.continuous hr
