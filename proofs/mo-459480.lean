import OMAStatements.S_mo_459480

open Topology Set Filter TopologicalSpace
open scoped Manifold ContDiff
namespace Counter
open OMA.S_mo_459480
abbrev A := AddCircle (1 : ℝ)
abbrev T := A × A
abbrev E := Fin 2 → ℂ
abbrev X := T × T
noncomputable section

def q : ℂ →+ T where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by simp

lemma localq : ∃ e : OpenPartialHomeomorph ℂ T, (0 : ℂ) ∈ e.source ∧ ⇑q = e := by
  obtain ⟨f,hf,he⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph 0
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans
    (f.prod f), ⟨trivial, hf, hf⟩, ?_⟩
  funext z
  change ((z.re : A), (z.im : A)) = (f z.re, f z.im)
  rw [← he]

def Q : E →+ X where
  toFun z := (q (z 0), q (z 1))
  map_zero' := by simp
  map_add' z w := by simp

def D : OpenPartialHomeomorph E X :=
  (Homeomorph.finTwoArrow : E ≃ₜ ℂ × ℂ).toOpenPartialHomeomorph.trans
    (localq.choose.prod localq.choose)

lemma D_eq : ⇑D = Q := by
  funext z
  change (localq.choose (z 0), localq.choose (z 1)) = (q (z 0), q (z 1))
  simp only [← localq.choose_spec.2]

lemma D0 : (0 : E) ∈ D.source :=
  ⟨trivial,localq.choose_spec.1,localq.choose_spec.1⟩

def good (b : T) (x : X) : Set X :=
  {y | (y.1 = 0 → x.1 = 0) ∧ (y.2 = 0 → x.2 = 0) ∧ (y.2 = b → x.2 = b)}

lemma good_open (b : T) (x : X) : IsOpen (good b x) := by
  simp only [good, imp_iff_not_or, ofPred_and, ofPred_or]
  exact ((isClosed_eq continuous_fst continuous_const).isOpen_compl.union
    isOpen_const).inter (((isClosed_eq continuous_snd continuous_const).isOpen_compl.union
    isOpen_const).inter ((isClosed_eq continuous_snd continuous_const).isOpen_compl.union
    isOpen_const))

universe u

def chart (b : T) (x : X) : OpenPartialHomeomorph (ULift.{u} X) E :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans
    (((Homeomorph.subRight x).toOpenPartialHomeomorph.trans D.symm).restr (good b x))

lemma center (b : T) (x : X) : ULift.up x ∈ (chart.{u} b x).source := by
  refine ⟨trivial,⟨trivial, ?_⟩, ?_⟩
  · change x - x ∈ D.target
    simpa [D_eq] using D.map_source D0
  · rw [(good_open b x).interior_eq]
    exact ⟨id,id,id⟩

lemma coord {b : T} {x : X} {y : ULift.{u} X} (h : y ∈ (chart b x).source) :
    Q (chart b x y) = y.down - x := by
  rw [← D_eq]
  exact D.right_inv h.2.1.2

abbrev charts (b : T) : ChartedSpace E (ULift.{u} X) :=
  ⟨range (chart b), fun x => chart b x.down, fun x => center b x.down, fun x => mem_range_self x.down⟩

lemma smooth (b : T) : letI := charts.{u} b; IsManifold 𝓘(ℂ,E) ω (ULift.{u} X) := by
  let := charts.{u} b
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  let f := (chart.{u} b x).symm.trans (chart b y)
  have hz' : z ∈ f.source := hz.1
  have hc := f.continuousAt hz'
  have ha : ∀ w ∈ f.source, Q (f w) - Q w = x - y := by
    intro w hw
    change Q (chart b y ((chart b x).symm w)) - Q w = _
    rw [coord (y := (chart b x).symm w) hw.2]
    have h := coord ((chart b x).map_target hw.1)
    rw [(chart b x).right_inv hw.1] at h
    rw [h]
    abel
  have hn : ∀ᶠ w in 𝓝 z, f w - w - (f z - z) ∈ D.source := by
    apply ((hc.sub continuousAt_id).sub continuousAt_const).eventually
    exact D.open_source.mem_nhds (by simpa using D0)
  have he : f =ᶠ[𝓝 z] fun w => w + (f z - z) := by
    filter_upwards [hn, f.open_source.mem_nhds hz'] with w hw hw'
    have h : f w - w - (f z - z) = 0 := by
      apply D.injOn hw D0
      rw [D_eq, map_sub, map_sub, map_sub, ha w hw', ha z hz', sub_self, map_zero]
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h)
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq he).contDiffWithinAt

def cross (b : T) : Set X := {x | x.1 = 0 ∨ x.2 = 0 ∨ x.2 = b}

lemma closed (b : T) : IsClosed (cross b) :=
  (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

lemma normal (b : T) : letI := charts.{u} b; NormalCrossings 2 (ULift.down ⁻¹' cross b) := by
  let := charts.{u} b
  let := smooth.{u} b
  refine ⟨(closed b).preimage continuous_uliftDown, ?_⟩
  rintro ⟨x⟩ (hx : x ∈ cross b)
  let s : Set (Fin 2) := {i | if i = 0 then x.1 = 0 else x.2 = 0 ∨ x.2 = b}
  refine ⟨chart b x, s, IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,E)) (n := ω) (ULift.up x), center b x, ?_, ?_, ?_⟩
  · change D.symm (x - x) = 0
    simpa [D_eq] using D.left_inv D0
  · rcases hx with h|h
    · exact ⟨0, by simpa [s]⟩
    · exact ⟨1, by simpa [s]⟩
  rintro ⟨y⟩ hy
  have hg : y ∈ good b x := interior_subset hy.2.2
  have hm : chart.{u} b x (ULift.up y) ∈ D.source := D.map_target hy.2.1.2
  have zero (i : Fin 2) : chart.{u} b x (ULift.up y) i = 0 ↔ q (chart.{u} b x (ULift.up y) i) = 0 := by
    refine ⟨fun h => by rw [h,map_zero], fun h => ?_⟩
    apply localq.choose.injOn _ localq.choose_spec.1
    · simp only [← localq.choose_spec.2, h, map_zero]
    · fin_cases i
      · exact hm.2.1
      · exact hm.2.2
  have h0 : q (chart.{u} b x (ULift.up y) 0) = y.1 - x.1 := congrArg Prod.fst (coord hy)
  have h1 : q (chart.{u} b x (ULift.up y) 1) = y.2 - x.2 := congrArg Prod.snd (coord hy)
  change y ∈ cross b ↔ ∃ i ∈ s, chart.{u} b x (ULift.up y) i = 0
  simp only [cross, mem_ofPred_eq, Fin.exists_fin_two, s, if_true, one_ne_zero,
    if_false, zero, h0, h1, sub_eq_zero]
  unfold good at hg
  simp only [mem_ofPred_eq] at hg
  grind

def reflect (x : T) : T := (x.1,-x.2)

open Classical in
def flip (b : T) (x : X) : X := (if x.2 = b then reflect x.1 else x.1, x.2)

lemma fixed (b y : T) : flip b (0,y) = (0,y) := by
  simp [flip,reflect]

lemma embedding (b : T) (hb : b ≠ 0) :
    IsEmbedding ((cross b).domRestrict (flip b)) := by
  have : CompactSpace (cross b) := isCompact_iff_compactSpace.mp (closed b).isCompact
  have hc : ContinuousOn (flip b) (cross b) := by
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq continuous_snd continuous_const) (isClosed_eq continuous_snd continuous_const))
      (isClosed_eq continuous_fst continuous_const)
      ((isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
    · apply continuousOn_id.congr
      rintro ⟨x,y⟩ (h : x = 0)
      subst x
      exact fixed b y
    · apply continuousOn_id.congr
      rintro ⟨x,y⟩ (h : y = 0)
      simp [flip,h,Ne.symm hb]
    · apply (show Continuous (fun x : X => (reflect x.1, x.2)) by unfold reflect; fun_prop).continuousOn.congr
      rintro ⟨x,y⟩ (h : y = b)
      simp [flip,h]
  apply (continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding _ |>.isEmbedding
  have hi : Function.Involutive (flip b) := by
    rintro ⟨x,y⟩
    by_cases h : y = b <;> simp [flip,h,reflect]
  exact hi.injective.comp Subtype.val_injective

abbrev J := unitInterval
open Complex
open scoped ComplexConjugate Real

lemma constantDiff {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g : Y → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, exp (f x) = exp (g x)) (x y : Y) :
    f x - g x = f y - g y := by
  have h : (fun t => f t - g t) = fun _ => f y - g y := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq (hf.sub hg) continuous_const _ y rfl
    funext t
    apply Subtype.ext
    change exp (f t - g t) = exp (f y - g y)
    simp [exp_sub,he,exp_ne_zero]
  exact congrFun h x

def circleLog (a t : ℝ) : ℂ := a + t * I

lemma winding (a : ℝ) (F : J × ℝ → ℂ) (hc : Continuous F)
    (hn : ∀ p, F p ≠ 0)
    (h0 : ∀ t, F (0,t) = exp (circleLog a t))
    (h1 : ∀ t, F (1,t) = conj (exp (circleLog a t)))
    (hp : ∀ t, F (t,2 * π) = F (t,0)) : False := by
  let H : C(J × ℝ, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨F p, hn p⟩,hc.subtype_mk _⟩
  let f : C(ℝ,ℂ) := ⟨circleLog a, by unfold circleLog; fun_prop⟩
  have he : ∀ t, H (0,t) = ⟨exp (f t), exp_ne_zero _⟩ := fun t => Subtype.ext (h0 t)
  let L := Complex.isCoveringMap_exp.liftHomotopy H f he
  have hl (p) : exp (L p) = F p :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f he) p)
  have hz (t) : L (0,t) = circleLog a t :=
    Complex.isCoveringMap_exp.liftHomotopy_zero H f he t
  have h := constantDiff (f := fun t : J => L (t,2 * π)) (g := fun t => L (t,0))
    (by fun_prop) (by fun_prop) (by intro t; simp only [hl,hp]) 0 1
  have k := constantDiff (f := fun t : ℝ => L (1,t)) (g := fun t => conj (circleLog a t))
    (by fun_prop) (by unfold circleLog; fun_prop)
    (by intro t; rw [hl,h1,Complex.exp_conj]) (2 * π) 0
  rw [hz,hz] at h
  have m := congrArg Complex.im h
  have n := congrArg Complex.im k
  simp [circleLog] at m n
  linarith [Real.pi_pos]

lemma obstruction (b : T) (hb : b ≠ 0) (U : Set X) (i : cross b ⊆ U)
    (g : U → X) (hu : IsOpen U) (hg : IsEmbedding g)
    (he : ∀ x : cross b, g ⟨x.val,i x.property⟩ = flip b x) : False := by
  obtain ⟨e,hz,hq⟩ := localq
  have ez : e 0 = 0 := by rw [← hq,map_zero]
  have ht : (0 : T) ∈ e.target := ez ▸ e.map_source hz
  have fixg (y : T) : g ⟨(0,y),i (Or.inl rfl)⟩ = (0,y) :=
    (he ⟨(0,y),Or.inl rfl⟩).trans (fixed b y)
  let W := (fun x : U => (g x).1) ⁻¹' e.target
  have hw : IsOpen W := e.open_target.preimage hg.continuous.fst
  obtain ⟨u,v,hu',_,hu0,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : T))) (isCompact_univ (X := T))
    (hu.isOpenMap_subtype_val W hw) (by
      rintro ⟨x,y⟩ ⟨(rfl : x = 0),_⟩
      refine ⟨⟨(0,y),i (Or.inl rfl)⟩,?_,rfl⟩
      change (g _).1 ∈ e.target
      rw [fixg]
      exact ht)
  have hc : Continuous q := by
    change Continuous (fun z : ℂ => ((z.re : A), (z.im : A)))
    fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, z ∈ e.source ∧ conj z ∈ e.source ∧ q z ∈ u := by
    refine Eventually.and (e.open_source.mem_nhds hz) (Eventually.and ?_ ?_)
    · exact (show Continuous (fun z : ℂ => conj z) by fun_prop).continuousAt
        |>.eventually (e.open_source.mem_nhds (by simpa using hz))
    · exact hc.continuousAt.eventually (hu'.mem_nhds (by rw [map_zero]; exact hu0 rfl))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hn
  let a := Real.log (r/2)
  let z := fun t => exp (circleLog a t)
  have small (t) : z t ∈ e.source ∧ conj (z t) ∈ e.source ∧ q (z t) ∈ u := by
    apply hr'
    simp [dist_zero_right,z,norm_exp,circleLog,a,Real.exp_log (by positivity : 0 < r/2)]
    linarith
  let p := PathConnectedSpace.somePath (0 : T) b
  let P := fun s : J × ℝ => (q (z s.2), p s.1)
  have hP (s) : P s ∈ (Subtype.val '' W) :=
    hsub ⟨(small s.2).2.2,hv (mem_univ _)⟩
  let R : J × ℝ → U := fun s => ⟨P s, by obtain ⟨x,_,hx⟩ := hP s; rw [← hx]; exact x.property⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    unfold P z circleLog
    fun_prop
  have goodR (s) : (g (R s)).1 ∈ e.target := by
    obtain ⟨x,hx,h⟩ := hP s
    have hh : R s = x := Subtype.ext h.symm
    rw [hh]
    exact hx
  let F := fun s => e.symm (g (R s)).1
  apply winding a F
  · exact e.continuousOn_symm.comp_continuous (hg.continuous.comp hR).fst goodR
  · intro s hs
    have h : (g (R s)).1 = 0 := by
      rw [← e.right_inv (goodR s)]
      exact (congrArg e hs).trans ez
    have k : R s = ⟨(0,(g (R s)).2),i (Or.inl rfl)⟩ := by
      apply hg.injective
      rw [fixg]
      exact Prod.ext h rfl
    have j : q (z s.2) = 0 := congrArg (fun x : U => x.val.1) k
    apply exp_ne_zero (circleLog a s.2)
    apply e.injOn (small s.2).1 hz
    rw [← hq,j,map_zero]
  · intro t
    have h : (g (R (0,t))).1 = q (z t) := by
      have m : P (0,t) ∈ cross b := Or.inr (Or.inl p.source)
      change (g ⟨P (0,t),i m⟩).1 = _
      rw [he ⟨_,m⟩]
      simp [flip,P,p.source,hb.symm]
    unfold F
    rw [h,hq]
    exact e.left_inv (small t).1
  · intro t
    have h : (g (R (1,t))).1 = q (conj (z t)) := by
      have m : P (1,t) ∈ cross b := Or.inr (Or.inr p.target)
      change (g ⟨P (1,t),i m⟩).1 = _
      rw [he ⟨_,m⟩]
      simp [flip,P,p.target]
      change (( (z t).re : A), -((z t).im : A)) = (( (conj (z t)).re : A), ((conj (z t)).im : A))
      simp
    unfold F
    rw [h,hq]
    exact e.left_inv (small t).2.1
  · intro t
    have h : z (2 * π) = z 0 := by
      simp [z,circleLog,exp_add,exp_two_pi_mul_I]
    have k : R (t,2 * π) = R (t,0) := Subtype.ext (Prod.ext (congrArg q h) rfl)
    unfold F
    rw [k]

lemma point : ∃ b : T, b ≠ 0 := by
  obtain ⟨e,hz,hq⟩ := localq
  have h : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ e.source ∧ z ≠ 0 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hz))
      self_mem_nhdsWithin
  obtain ⟨z,hz',hn⟩ := h.exists
  refine ⟨e z, fun h => hn (e.injOn hz' hz ?_)⟩
  rw [← hq,map_zero]
  rwa [hq]

lemma fails (hall : ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ω M] (C : Set M), NormalCrossings 2 C →
    ∀ h : unitInterval → C → M, Isotopy h → ExtendsToNeighborhood h) : False := by
  obtain ⟨b,hb⟩ := point
  let := charts.{u} b
  let := smooth.{u} b
  let d : ULift.{u} X ≃ₜ X := Homeomorph.ulift
  let C := d ⁻¹' cross b
  let j : C → cross b := fun x => ⟨d x.val,x.property⟩
  have hj : IsEmbedding j := by
    apply IsEmbedding.of_comp (g := Subtype.val) (by unfold j; fun_prop) continuous_subtype_val
    exact d.isEmbedding.comp IsEmbedding.subtypeVal
  let h := fun _ : unitInterval => d.symm ∘ (cross b).domRestrict (flip b) ∘ j
  have hh : IsEmbedding (h 0) := d.symm.isEmbedding.comp ((embedding b hb).comp hj)
  have hi : Isotopy h := ⟨hh.continuous.comp continuous_snd, fun _ => hh⟩
  obtain ⟨U,i,g,hu,hg,he⟩ := hall (ULift.{u} X) C (normal b) h hi
  let V := d.symm ⁻¹' U
  have iv : cross b ⊆ V := fun x hx => i (show d.symm x ∈ C from hx)
  let k : V → U := fun x => ⟨d.symm x.val,x.property⟩
  have hk : IsEmbedding k := by
    apply IsEmbedding.of_comp (g := Subtype.val) (by unfold k; fun_prop) continuous_subtype_val
    exact d.symm.isEmbedding.comp IsEmbedding.subtypeVal
  refine obstruction b hb V iv (d ∘ g 0 ∘ k) (hu.preimage d.symm.continuous)
    (d.isEmbedding.comp ((hg.2 0).comp hk)) ?_
  intro x
  exact congrArg d (he 0 ⟨d.symm x.val,x.property⟩)

end
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459480.main) := by
  intro hall
  exact Counter.fails (hall 2)
