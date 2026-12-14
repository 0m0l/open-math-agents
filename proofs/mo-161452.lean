import OMAStatements.S_mo_161452

/-!
Compact-group topology, the half-Haar-mass test, generic ergodicity and the torus examples.
The translation argument adapts the Apache-2.0 proof of MO 488911 from
lefttosolve2/open-math-agents. The remaining arguments are given below.
-/

noncomputable section
namespace CircleAuto
open Set MeasureTheory OMA.S_mo_161452
variable {A : Type*} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
theorem graphsEmbedding : Topology.IsEmbedding (graphs A) := by
  refine ⟨⟨rfl⟩,fun f g h => ContinuousAddEquiv.ext fun t => ?_⟩
  exact congrArg (fun z : C(A,A) × C(A,A) => z.1 t) h

theorem topGroup : IsTopologicalGroup (Aut A) := by
  have h : Continuous (graphs A) := continuous_induced_dom
  have hf := continuous_fst.comp h
  have hi := continuous_snd.comp h
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    exact ((hf.comp continuous_fst).compCM (hf.comp continuous_snd)).prodMk
      ((hi.comp continuous_snd).compCM (hi.comp continuous_fst))
  · apply continuous_induced_rng.mpr
    exact hi.prodMk hf

theorem haar [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    [Measure.IsAddHaarMeasure μ] (f : Aut A) : MeasurePreserving f μ μ := by
  have hm := (map_continuous f).measurable
  let : (Measure.map f μ).IsAddHaarMeasure := f.isAddHaarMeasure_map μ
  let : IsProbabilityMeasure (Measure.map f μ) := Measure.isProbabilityMeasure_map hm.aemeasurable
  exact ⟨hm,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Set MeasureTheory OMA.S_mo_161452
open scoped Topology
variable {A : Type*} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
theorem uniformNeighbour (f : Aut A) {O : Set (Aut A)} (ho : IsOpen O) (hf : f ∈ O) :
    ∃ V : Set A, IsOpen V ∧ 0 ∈ V ∧ ∀ g : Aut A, (∀ x, g x-f x ∈ V) → g ∈ O := by
  obtain ⟨W,hw,rfl⟩ := (isOpen_induced_iff.mp ho)
  let H := graphs A f
  let C0 := C(A,A)
  let Q : Set (C0 × C0) := (fun z => z+H) ⁻¹' W
  have zo : IsOpen Q := hw.preimage (continuous_id.add continuous_const)
  have zmem : ((0,0) : C0 × C0) ∈ Q := by
    change (0 : C0 × C0)+H ∈ W
    simpa [H] using hf
  obtain ⟨B,hB,D,hD,sub⟩ := mem_nhds_prod_iff.mp (zo.mem_nhds zmem)
  have basis := (nhds_basis_opens (0:A)).nhds_continuousMapConst (X:=A)
  obtain ⟨⟨K,U⟩,⟨_,hu0,hu⟩,hK⟩ := basis.mem_iff.mp hB
  obtain ⟨⟨J,T⟩,⟨_,ht0,ht⟩,hJ⟩ := basis.mem_iff.mp hD
  let V := U ∩ (fun z => f.symm (-z)) ⁻¹' T
  refine ⟨V,hu.inter (ht.preimage ((map_continuous f.symm).comp continuous_neg)),
    ⟨hu0,by simpa using ht0⟩,?_⟩
  intro g h
  have hb : (graphs A g).1-H.1 ∈ B := hK (fun x _ => (h x).1)
  have hd : (graphs A g).2-H.2 ∈ D := by
    apply hJ
    intro x _
    have hin := (h (g.symm x)).2
    change f.symm (-(g (g.symm x)-f (g.symm x))) ∈ T at hin
    change g.symm x-f.symm x ∈ T
    simpa only [ContinuousAddEquiv.apply_symm_apply,neg_sub,map_sub,ContinuousAddEquiv.symm_apply_apply] using hin
  have key := sub (show graphs A g-H ∈ B ×ˢ D from ⟨hb,hd⟩)
  change graphs A g-H+H ∈ W at key
  simpa using key

theorem smaller {V : Set A} (hv : IsOpen V) (hz : 0 ∈ V) :
    ∃ U : Set A, IsOpen U ∧ 0 ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a-b ∈ V := by
  have h : (fun p : A × A => p.1-p.2) ⁻¹' V ∈ 𝓝 ((0,0) : A × A) :=
    (hv.preimage (continuous_fst.sub continuous_snd)).mem_nhds (by simpa using hz)
  obtain ⟨S,T,hs,hs0,ht,ht0,hst⟩ := mem_nhds_prod_iff'.mp h
  exact ⟨S∩T,hs.inter ht,⟨hs0,ht0⟩,fun a ha b hb => hst (show (a,b) ∈ S ×ˢ T from ⟨ha.1,hb.2⟩)⟩

variable [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ] [Measure.IsAddHaarMeasure μ]
theorem overlap {E : Set A} (he : MeasurableSet E) (hm : 1/2 < μ.real E) (z : A) :
    ∃ y, y ∈ E ∧ z+y ∈ E := by
  by_contra! h
  have sub : (fun y => z+y) ⁻¹' E ⊆ Eᶜ := by
    intro y hy hy'
    exact h y hy' hy
  have b := measureReal_mono (μ:=μ) sub
  have inv := (measurePreserving_add_left μ z).measure_preimage he.nullMeasurableSet
  have b' : μ.real E ≤ μ.real Eᶜ := by
    convert b using 1
    exact (congrArg ENNReal.toReal inv).symm
  rw [measureReal_compl he] at b'
  simp only [Measure.real,measure_univ,ENNReal.toReal_one] at b' hm
  linarith

theorem halfClosure (S : Set (Aut A)) (f : Aut A) :
    f ∈ closure S ↔ ∀ U : Set A, IsOpen U → 0 ∈ U → ∃ g ∈ S, 1/2 < μ.real {x | g x-f x ∈ U} := by
  constructor
  · intro hm U hu h0
    let V : Set (Aut A) := {g | ∀ x, g x-f x ∈ U}
    have hV : IsOpen V := by
      have c : Continuous (fun g : Aut A => (graphs A g).1 - (graphs A f).1) :=
        (continuous_fst.comp (continuous_induced_dom : Continuous (graphs A))).sub continuous_const
      convert (ContinuousMap.isOpen_setOfPred_mapsTo (X:=A) isCompact_univ hu).preimage c using 1
      ext g
      change (∀ x, g x-f x ∈ U) ↔ ∀ ⦃x⦄, x ∈ (univ : Set A) → g x-f x ∈ U
      simp
    obtain ⟨g,hg,gs⟩ := mem_closure_iff.mp hm V hV (by intro x; simpa using h0)
    refine ⟨g,gs,?_⟩
    have e : {x | g x-f x ∈ U}=univ := eq_univ_of_forall hg
    rw [e]
    norm_num [Measure.real]
  · intro criterion
    apply mem_closure_iff.mpr
    intro O ho hf
    obtain ⟨V,hv,h0,small⟩ := uniformNeighbour f ho hf
    obtain ⟨U,hu,hz,sub⟩ := smaller hv h0
    obtain ⟨g,hs,hg⟩ := criterion U hu hz
    refine ⟨g,small g (fun z => ?_),hs⟩
    let E := {x | g x-f x ∈ U}
    have he : MeasurableSet E := (hu.preimage ((map_continuous g).sub (map_continuous f))).measurableSet
    obtain ⟨y,hy,hyz⟩ := overlap μ he hg z
    have mem := sub (g (z+y)-f (z+y)) hyz (g y-f y) hy
    rw [map_add,map_add] at mem
    convert mem using 1 <;> abel
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Set MeasureTheory OMA.S_mo_161452
abbrev T := UnitAddCircle
theorem slope (f : T →+ T) (hc : Continuous f) :
    ∃ k : ℤ, ∀ x : ℝ, f (x : T) = (((k:ℝ)*x:ℝ):T) := by
  let F : C(ℝ,T) := ⟨fun x => f (x : T), hc.comp (AddCircle.continuous_mk' 1)⟩
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨g, ⟨hg0,hg⟩, _⟩ := cov.existsUnique_continuousMap_lifts F (0:ℝ) (0:ℝ) (by simp [F])
  have proj (x : ℝ) : ((g x : ℝ) : T) = f (x : T) := congrFun hg x
  have hadd (x y : ℝ) : g (x+y)=g x+g y := by
    have e : (fun z : ℝ × ℝ => g (z.1+z.2)) = (fun z => g z.1+g z.2) := by
      apply cov.eq_of_comp_eq (g.continuous.comp (continuous_fst.add continuous_snd))
        ((g.continuous.comp continuous_fst).add (g.continuous.comp continuous_snd)) ?_ ((0,0) : ℝ × ℝ)
      swap
      · funext z
        change ((g (z.1+z.2) : ℝ):T) = ((g z.1+g z.2:ℝ):T)
        rw [proj,QuotientAddGroup.mk_add,QuotientAddGroup.mk_add,map_add,proj,proj]
      · simp [hg0]
    exact congrFun e (x,y)
  let h : ℝ →+ ℝ := ⟨⟨g,hg0⟩,hadd⟩
  have linear (x : ℝ) : g x = x*g 1 := by
    have e := map_real_smul h g.continuous x 1
    change g (x*1) = x*g 1 at e
    simpa using e
  have hg1 : ((g 1 : ℝ) : T) = 0 := by
    simpa only [AddCircle.coe_period,map_zero] using proj 1
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hg1
  have hk' : (k:ℝ)=g 1 := by simpa using hk
  exact ⟨k,fun x => by rw [←proj,linear,←hk',mul_comm]⟩

theorem uniqueSlope {a b : ℝ} (h : ∀ x : ℝ, ((a*x : ℝ):T) = ((b*x : ℝ):T)) : a=b := by
  have e := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
    (continuous_const.mul continuous_id : Continuous (fun x : ℝ => a*x))
    (continuous_const.mul continuous_id : Continuous (fun x : ℝ => b*x))
    (funext h) 0 (by simp)
  simpa using congrFun e 1

theorem circleClass (f : Aut T) : f=1 ∨ f=reflected := by
  obtain ⟨k,hk⟩ := slope f.toAddEquiv.toAddMonoidHom (map_continuous f)
  obtain ⟨l,hl⟩ := slope f.symm.toAddEquiv.toAddMonoidHom (map_continuous f.symm)
  change ∀ x : ℝ, f (x:T)=_ at hk
  change ∀ x : ℝ, f.symm (x:T)=_ at hl
  have t : (l:ℝ)*k=1 := uniqueSlope (fun x => by
    rw [mul_assoc,one_mul,←hl,←hk,ContinuousAddEquiv.symm_apply_apply])
  have z : k*l=1 := by exact_mod_cast (mul_comm (k:ℝ) (l:ℝ)).trans t
  rcases Int.eq_one_or_neg_one_of_mul_eq_one z with he|he
  · left
    apply ContinuousAddEquiv.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      change f (v:T)=(v:T)
      simpa [he] using hk v
  · right
    apply ContinuousAddEquiv.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ v =>
      change f (v:T)= -(v:T)
      simpa [he] using hk v
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Set MeasureTheory OMA.S_mo_161452
abbrev TT := T × T

/-- A nonzero circle endomorphism reaches the antipode. -/
theorem smallEnd (f : T →+ T) (hc : Continuous f) (h : ∀ t, ‖f t‖ < 1/2) (t : T) : f t=0 := by
  obtain ⟨k,hk⟩ := slope f hc
  by_cases hk0 : k=0
  · induction t using QuotientAddGroup.induction_on with
    | _ v => simpa [hk0] using hk v
  · have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have e : (k:ℝ)*(1/(2*(k:ℝ)))=1/2 := by field_simp
    have b := h (((1/(2*(k:ℝ))) : ℝ) : T)
    rw [hk,e,AddCircle.norm_half_period_eq] at b
    norm_num at b

def shear : Aut TT where
  toFun z := (z.1+z.2,z.2)
  invFun z := (z.1-z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp <;> abel
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd

theorem squareSep {f g : Aut TT}
    (b : dist (graphs TT f).1 (graphs TT g).1 < 1/2) : f=g := by
  let d : TT →+ TT := f.toAddEquiv.toAddMonoidHom - g.toAddEquiv.toAddMonoidHom
  have hc : Continuous d := (map_continuous f).sub (map_continuous g)
  have bd (p : TT) : ‖d p‖ < 1/2 := by
    have h := (ContinuousMap.dist_apply_le_dist (f:=(graphs TT f).1) (g:=(graphs TT g).1) p).trans_lt b
    exact (dist_eq_norm (f p) (g p)) ▸ h
  have small (i : T →+ TT) (hi : Continuous i) (j : TT →+ T) (hj : Continuous j)
      (bound : ∀ z, ‖j z‖ ≤ ‖z‖) (x : T) : j (d (i x))=0 :=
    smallEnd (j.comp (d.comp i)) (hj.comp (hc.comp hi)) (fun v => (bound _).trans_lt (bd _)) x
  have hfst : ∀ z : TT, ‖z.1‖ ≤ ‖z‖ := fun z => le_max_left _ _
  have hsnd : ∀ z : TT, ‖z.2‖ ≤ ‖z‖ := fun z => le_max_right _ _
  have hz (x : T) : d (x,0)=0 :=
    Prod.ext (small (.inl T T) (continuous_id.prodMk continuous_const) (.fst T T) continuous_fst hfst x)
      (small (.inl T T) (continuous_id.prodMk continuous_const) (.snd T T) continuous_snd hsnd x)
  have hy (y : T) : d (0,y)=0 :=
    Prod.ext (small (.inr T T) (continuous_const.prodMk continuous_id) (.fst T T) continuous_fst hfst y)
      (small (.inr T T) (continuous_const.prodMk continuous_id) (.snd T T) continuous_snd hsnd y)
  apply ContinuousAddEquiv.ext
  rintro ⟨x,y⟩
  apply sub_eq_zero.mp
  change d (x,y)=0
  have he : (x,y)=(x,0)+(0,y) := by simp
  rw [he,map_add,hz,hy,zero_add]

theorem squareDisc : DiscreteTopology (Aut TT) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro f
  have h : Continuous (fun g : Aut TT => (graphs TT g).1) :=
    continuous_fst.comp (continuous_induced_dom : Continuous (graphs TT))
  convert (Metric.isOpen_ball.preimage h : IsOpen ((fun g : Aut TT => (graphs TT g).1) ⁻¹'
    Metric.ball (graphs TT f).1 (1/2))) using 1
  ext g
  simp only [mem_preimage,Metric.mem_ball,mem_singleton_iff]
  exact ⟨fun e => by simp [e],squareSep⟩

theorem shearPow (n : ℕ) (z : TT) : (shear^n) z = (z.1+n • z.2,z.2) := by
  induction n with
  | zero => change z=(_,_); simp
  | succ n ih =>
    rw [pow_succ']
    change shear ((shear^n) z)=_
    rw [ih]
    simp [shear,add_assoc,succ_nsmul]

theorem nonPeriodic : ¬ Dense (periodic (A:=TT)) := by
  letI : DiscreteTopology (Aut TT) := squareDisc
  intro hd
  have hs := hd shear
  rw [(isClosed_discrete _).closure_eq] at hs
  obtain ⟨n,hn,he⟩ := hs
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let t : ℝ := 1/(2*(n:ℝ))
  have ee := congrArg (fun f : Aut TT => (f (0,(t:T))).1) he
  change ((shear^n) (0,(t:T))).1=0 at ee
  rw [shearPow] at ee
  have e : n • (t:T)=0 := by simpa using ee
  have half : (n:ℝ)*t=1/2 := by dsimp [t]; field_simp
  have ec : (((1/2:ℝ):T))=0 := by
    rw [←half,←nsmul_eq_mul,AddCircle.coe_nsmul]
    exact e
  have eh := AddCircle.norm_half_period_eq (p:=(1:ℝ))
  rw [ec] at eh
  norm_num at eh
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Set MeasureTheory OMA.S_mo_161452
theorem distinct : (1 : Aut T) ≠ reflected := by
  intro h
  have eq := congrArg (fun f : Aut T => f (((1/4:ℝ):T))) h
  change (((1/4:ℝ):T)) = - (((1/4:ℝ):T)) at eq
  have e : (((1/2:ℝ):T))=0 := by
    convert add_eq_zero_iff_eq_neg.mpr eq using 1
    rw [←QuotientAddGroup.mk_add]
    norm_num
  have eh := AddCircle.norm_half_period_eq (p:=(1:ℝ))
  rw [e] at eh
  norm_num at eh

def autBool : Bool ≃ Aut T := by
  classical
  exact {
    toFun b := if b then reflected else 1
    invFun f := if f=1 then false else true
    left_inv b := by cases b <;> simp [distinct.symm]
    right_inv f := by rcases circleClass f with rfl|rfl <;> simp [distinct.symm]
  }

theorem reflectSq : reflected*reflected=1 := by
  apply ContinuousAddEquiv.ext
  intro x
  change - -x=x
  simp

theorem circleConsequences (f : Aut T) : (f=1 ∨ f=reflected) ∧ f^2=1 ∧ conjugates f={f} ∧
    ¬Dense (conjugates f) ∧ ¬Ergodic f (volume : Measure T) := by
  have c := circleClass f
  have comm (g : Aut T) : g*f=f*g := by
    rcases c with hf|hf <;> rcases circleClass g with hg|hg <;> simp [hf,hg]
  have conj : conjugates f={f} := by
    ext x
    change (∃ g : Aut T, g*f*g⁻¹=x) ↔ x=f
    simp [comm,mul_assoc,eq_comm]
  refine ⟨c,?_,conj,?_,?_⟩
  · rcases c with rfl|rfl <;> simp [pow_two,reflectSq]
  · haveI : T2Space (Aut T) := graphsEmbedding.t2Space
    intro hd
    rw [conj] at hd
    have hx (x : Aut T) := hd x
    simp only [closure_singleton,mem_singleton_iff] at hx
    exact distinct ((hx 1).trans (hx reflected).symm)
  · intro erg
    have invariant : (fun x : T => ‖x‖) ∘ f = (fun x : T => ‖x‖) := by
      funext x
      rcases c with rfl|rfl
      · rfl
      · exact norm_neg _
    obtain ⟨v,hv⟩ := erg.toPreErgodic.ae_eq_const_of_ae_eq_comp measurable_norm invariant
    have allEq := ((continuous_norm : Continuous (fun x : T => ‖x‖)).ae_eq_iff_eq
      (volume : Measure T) continuous_const).mp hv
    have zero := congrFun allEq 0
    have half := congrFun allEq (((1/2:ℝ):T))
    change ‖(0:T)‖=v at zero
    change ‖(((1/2:ℝ):T))‖=v at half
    rw [AddCircle.norm_half_period_eq] at half
    norm_num at zero half
    linarith
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Function Set MeasureTheory OMA.S_mo_161452
open scoped ENNReal
/-- Translation in L¹ detects nontrivial invariant sets. Adapted from
lefttosolve2/open-math-agents, proofs/mo-488911.lean, Apache-2.0. -/
theorem ergIff {G : Type*} [MetricSpace G] [AddCommGroup G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] (f : Aut G) : Ergodic f μ ↔ transitive f := by
  have hc := map_continuous f
  have hp := haar μ f
  constructor
  · intro he U V hU hUne hV hVne
    by_contra! hmiss
    let W : Set G := ⋃ n : ℕ, (f^[n]) ⁻¹' V
    have hW : IsOpen W := isOpen_iUnion fun n => hV.preimage (hc.iterate n)
    have hVW : V ⊆ W := fun x hx => mem_iUnion.mpr ⟨0, hx⟩
    have hpre : f ⁻¹' W ⊆ W := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n + 1, hn⟩
    rcases he.ae_empty_or_univ_of_preimage_ae_le hW.measurableSet.nullMeasurableSet
        (Filter.Eventually.of_forall hpre) with hnull | hfull
    · exact (hV.measure_pos (μ := μ) hVne).ne' <|
        measure_mono_null hVW (by simpa using measure_congr hnull)
    · have hUW : U ⊆ Wᶜ := by
        intro x hx hxW
        obtain ⟨n, hn⟩ := mem_iUnion.mp hxW
        exact hmiss n x hx hn
      exact (hU.measure_pos (μ := μ) hUne).ne' <|
        measure_mono_null hUW (by simpa using hfull)
  · intro ht
    refine ⟨hp, ⟨?_⟩⟩
    intro s hs hfs
    let v : Lp ℝ 1 μ := indicatorConstLp 1 hs (measure_ne_top μ s) 1
    let L : G → C(G, G) := fun g => ⟨(g + ·), continuous_const.add continuous_id⟩
    have hL : Continuous L := ContinuousMap.continuous_of_continuous_uncurry L
      (continuous_fst.add continuous_snd)
    have hmp : ∀ g, MeasurePreserving (L g) μ μ := measurePreserving_add_left μ
    let P := Lp.compMeasurePreserving (E := ℝ) (p := 1) f hp
    let T : G → Lp ℝ 1 μ := fun g => Lp.compMeasurePreserving (L g) (hmp g) v
    have hT : Continuous T := continuous_const.compMeasurePreservingLp hL hmp (by simp)
    have hPv : P v = v := by
      change Lp.compMeasurePreserving f hp (indicatorConstLp 1 hs _ (1 : ℝ)) = _
      rw [Lp.indicatorConstLp_compMeasurePreserving]
      exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (Filter.EventuallyEq.of_eq hfs)
    have hPT (g : G) : P (T (f g)) = T g := by
      have hcomp : (L (f g) : G → G) ∘ f = f ∘ L g :=
        funext fun x => (map_add f g x).symm
      change Lp.compMeasurePreserving f hp
          (Lp.compMeasurePreserving (L (f g)) (hmp (f g)) v) = _
      rw [← Lp.compMeasurePreserving_comp_apply v (hmp (f g)) hp]
      simp only [hcomp]
      exact congrArg (Lp.compMeasurePreserving (L g) (hmp g)) hPv
    let d : G → ℝ := fun g => dist (T g) v
    have hd : Continuous d := hT.dist continuous_const
    have hdf (g : G) : d (f g) = d g := by
      change dist (T (f g)) v = dist (T g) v
      calc
        _ = dist (P (T (f g))) (P v) :=
          ((Lp.isometry_compMeasurePreserving (E := ℝ) (p := 1) hp).dist_eq _ _).symm
        _ = _ := by rw [hPT, hPv]
    have hdone : d 0 = 0 := by
      have hOne : (L 0 : G → G) = id := funext zero_add
      have hT1 : T 0 = v := by
        change Lp.compMeasurePreserving (L 0) (hmp 0) v = v
        simp only [hOne, Lp.compMeasurePreserving_id_apply]
      simp [d, hT1]
    have hdz (g : G) : d g = 0 := by
      by_contra h
      have hg : 0 < d g := lt_of_le_of_ne dist_nonneg (Ne.symm h)
      let r := d g / 2
      have hre : 0 < r := by dsimp [r]; positivity
      have hrg : r < d g := by dsimp [r]; linarith
      let U : Set G := {x | d x < r}
      let V : Set G := {x | r < d x}
      obtain ⟨n, x, hx, hn⟩ :=
        ht U V (isOpen_lt hd continuous_const) ⟨0, by change d 0 < r; rwa [hdone]⟩
          (isOpen_lt continuous_const hd) ⟨g, hrg⟩
      have hiter : d (f^[n] x) = d x := by
        clear hn
        induction n with
        | zero => rfl
        | succ n ih =>
          simpa only [Function.iterate_succ_apply', hdf] using ih
      change d x < r at hx
      change r < d (f^[n] x) at hn
      rw [hiter] at hn
      exact (not_lt_of_ge hn.le) hx
    apply aeconst_of_forall_preimage_vadd_ae_eq G hs.nullMeasurableSet
    intro g
    have heq : T g = v := dist_eq_zero.mp (hdz g)
    change Lp.compMeasurePreserving (g + ·) (hmp g)
        (indicatorConstLp 1 hs _ (1 : ℝ)) = indicatorConstLp 1 hs _ 1 at heq
    rw [Lp.indicatorConstLp_compMeasurePreserving] at heq
    exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mp heq

end CircleAuto
end

noncomputable section
namespace CircleAuto
open Function Set MeasureTheory OMA.S_mo_161452
variable {A : Type*} [MetricSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
def hits (U V : Set A) : Set (Aut A) := {f | ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V}

theorem hitsOpen (U V : Set A) (hv : IsOpen V) : IsOpen (hits U V) := by
  let G : Aut A → C(A,A) := fun f => (graphs A f).1
  have hc : Continuous G := continuous_fst.comp (continuous_induced_dom : Continuous (graphs A))
  have ev (n : ℕ) (x : A) : Continuous (fun f : Aut A => (f : A → A)^[n] x) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact continuous_eval.comp (hc.prodMk ih)
  have he : hits U V = ⋃ n : ℕ, ⋃ x : U, (fun f : Aut A => (f : A → A)^[n] x.val) ⁻¹' V := by
    ext f
    simp [hits]
  rw [he]
  exact isOpen_iUnion fun n => isOpen_iUnion fun x => hv.preimage (ev n x.val)

theorem ergGDelta [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] : IsGδ {f : Aut A | Ergodic f μ} := by
  obtain ⟨B,hc,hne,base⟩ := TopologicalSpace.exists_countable_basis A
  let _ : Countable B := hc.to_subtype
  have eq : {f : Aut A | Ergodic f μ} = ⋂ U : B, ⋂ V : B, hits U.val V.val := by
    ext f
    simp only [mem_ofPred_eq,mem_iInter,ergIff μ]
    constructor
    · intro ht U V
      exact ht U.val V.val (base.isOpen U.property) (Set.nonempty_iff_ne_empty.mpr
        (fun h => hne (h ▸ U.property))) (base.isOpen V.property) (Set.nonempty_iff_ne_empty.mpr
        (fun h => hne (h ▸ V.property)))
    · intro h U V ho hu hp hv
      obtain ⟨u,hb,_,hU⟩ := base.exists_nonempty_subset hu ho
      obtain ⟨v,hc,_,hV⟩ := base.exists_nonempty_subset hv hp
      obtain ⟨n,x,hx,ht⟩ := h ⟨u,hb⟩ ⟨v,hc⟩
      exact ⟨n,x,hU hx,hV ht⟩
  rw [eq]
  exact IsGδ.iInter fun U => IsGδ.iInter_of_isOpen fun V => hitsOpen _ _ (base.isOpen V.property)
end CircleAuto
end

noncomputable section
namespace CircleAuto
open Function Set MeasureTheory OMA.S_mo_161452
variable {A : Type*} [MetricSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
theorem graphsClosed : Topology.IsClosedEmbedding (graphs A) := by
  refine ⟨graphsEmbedding,?_⟩
  let C0 := C(A,A)
  let fixed (p : C0 × C0) := (∀ x, p.2 (p.1 x)=x) ∧ (∀ x, p.1 (p.2 x)=x) ∧
    ∀ x y, p.1 (x+y)=p.1 x+p.1 y
  have E : range (graphs A) = {p | fixed p} := by
    ext p
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g.left_inv,g.right_inv,map_add g⟩
    · rintro ⟨left,right,add⟩
      let g : Aut A := {
        toFun := p.1
        invFun := p.2
        left_inv := left
        right_inv := right
        map_add' := add
        continuous_toFun := p.1.continuous
        continuous_invFun := p.2.continuous }
      exact ⟨g,rfl⟩
  rw [E]
  have eval1 (x : A) : Continuous (fun p : C0 × C0 => p.1 x) :=
    (continuous_eval_const x).comp continuous_fst
  have eval2 (x : A) : Continuous (fun p : C0 × C0 => p.2 x) :=
    (continuous_eval_const x).comp continuous_snd
  have allClosed {Q : A → C0 × C0 → Prop} (hq : ∀ x, IsClosed {p | Q x p}) :
      IsClosed {p | ∀ x, Q x p} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter hq
  exact (allClosed (fun x => isClosed_eq (continuous_eval.comp
    (continuous_snd.prodMk (eval1 x))) continuous_const)).inter
    ((allClosed (fun x => isClosed_eq (continuous_eval.comp
      (continuous_fst.prodMk (eval2 x))) continuous_const)).inter
    (allClosed fun x => allClosed fun y =>
      isClosed_eq (eval1 (x+y)) ((eval1 x).add (eval1 y))))

theorem ergGeneric [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] : Dense {f : Aut A | Ergodic f μ} ↔
      ∀ U V : Set A, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → Dense (hits U V) := by
  constructor
  · intro h U V hu0 hu hv0 hv
    exact h.mono (fun f hf => (ergIff μ f).mp hf U V hu0 hu hv0 hv)
  · intro h
    let _ := (graphsClosed (A:=A)).IsCompletelyMetrizableSpace
    obtain ⟨B,hc,hne,base⟩ := TopologicalSpace.exists_countable_basis A
    let _ : Countable B := hc.to_subtype
    let S (p : B × B) := hits p.1.val p.2.val
    have nonempty (U : B) : U.val.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e => hne (e ▸ U.property)
    have hd : Dense (⋂ p, S p) := dense_iInter_of_isOpen (fun p => hitsOpen _ _ (base.isOpen p.2.property))
      (fun p => h _ _ (base.isOpen p.1.property) (nonempty _) (base.isOpen p.2.property) (nonempty _))
    apply hd.mono
    intro f hf
    apply (ergIff μ f).mpr
    intro U V ho hu hp hv
    obtain ⟨u,hb,_,hU⟩ := base.exists_nonempty_subset hu ho
    obtain ⟨v,hc,_,hV⟩ := base.exists_nonempty_subset hv hp
    obtain ⟨n,x,hx,ht⟩ := mem_iInter.mp hf (⟨u,hb⟩,⟨v,hc⟩)
    exact ⟨n,x,hU hx,hV ht⟩
end CircleAuto
end

open CircleAuto OMA.S_mo_161452
theorem OMA.solution : type_of% @OMA.S_mo_161452.main := by
  refine ⟨?_,?_,?_,?_,circleConsequences,nonPeriodic⟩
  · intro A _ _ _ _ _
    exact ⟨graphsEmbedding.t2Space,topGroup,fun {_} {_} μ {_} {_} f =>
      ⟨haar μ f,fun S => halfClosure μ S f⟩⟩
  · intro A _ _ _ _ _ _ μ _ _
    exact ⟨ergIff μ,ergGDelta μ,ergGeneric μ⟩
  · have : T2Space (Aut UnitAddCircle) := graphsEmbedding.t2Space
    have : Finite (Aut UnitAddCircle) := Finite.of_equiv Bool autBool
    infer_instance
  · exact (Nat.card_congr autBool.symm).trans (by simp [Nat.card_eq_fintype_card])
