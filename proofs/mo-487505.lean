import OMAStatements.S_mo_487505

open OMA.S_mo_487505 Set Function

namespace OMA.P_mo_487505

universe u

variable {k G A B C : Type u} [CommRing k] [Group G]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable {S : FunctionRingedSpace k A} {T : FunctionRingedSpace k B}
variable {U : FunctionRingedSpace k C}
variable {a : RingedGroupAction G S} {q : RingedMorphism S T}

def pb (m : A → B) (V : Set B) (f : V → k) : (m ⁻¹' V) → k :=
  fun x => f ⟨m x, x.2⟩

theorem desc (h : IsGeometricQuotient a q) {V : Set B} (hV : IsOpen V) (f : V → k)
    (hf : pb q.toFun V f ∈ S.isReg _ (hV.preimage q.continuous_toFun)) :
    f ∈ T.isReg V hV := by
  have hi : pb q.toFun V f ∈ invariantRegSubring a _ (hV.preimage q.continuous_toFun)
      (fun g y hy => show q.toFun ((a.actHom g).toFun y) ∈ V from h.invariant g y ▸ hy) :=
    ⟨hf, fun g y => congrArg f (Subtype.ext (h.invariant g y))⟩
  obtain ⟨d, hd⟩ := (h.sheaf_iso V hV).2 ⟨_, hi⟩
  have he : d.val = f := by
    ext z
    obtain ⟨y, hy⟩ := h.surjective z.val
    let x : q.toFun ⁻¹' V := ⟨y, show q.toFun y ∈ V by rw [hy]; exact z.2⟩
    have hh : d.val ⟨q.toFun x, x.2⟩ = f ⟨q.toFun x, x.2⟩ :=
      congrArg (fun p => p.val x) hd
    simpa only [show (⟨q.toFun x, x.2⟩ : V) = z from Subtype.ext hy] using hh
  exact he ▸ d.2

theorem regCongr {m n : A → B} (hm : Continuous m) (hn : Continuous n) (he : m = n)
    (V : Set B) (hV : IsOpen V) (f : V → k) :
    pb m V f ∈ S.isReg _ (hV.preimage hm) ↔ pb n V f ∈ S.isReg _ (hV.preimage hn) := by
  subst n
  rfl

theorem morphExt {m n : RingedMorphism S T} (h : m.toFun = n.toFun) : m = n := by
  cases m
  cases n
  cases h
  rfl

theorem cat (h : IsGeometricQuotient a q) : IsCategoricalQuotient a q := by
  classical
  refine ⟨h.invariant, ?_⟩
  intro C _ U m hm
  let s := surjInv h.surjective
  have hs : RightInverse s q.toFun := rightInverse_surjInv h.surjective
  let b := m.toFun ∘ s
  have hb (y : A) : b (q.toFun y) = m.toFun y := by
    obtain ⟨g, hg⟩ := (h.fibers_eq_orbits (s (q.toFun y)) y).1 (hs _)
    change m.toFun (s (q.toFun y)) = m.toFun y
    simpa only [hg] using (hm g (s (q.toFun y))).symm
  have hc : Continuous b := h.isQuotientMap.continuous_iff.2
    (show Continuous (b ∘ q.toFun) from (funext hb : b ∘ q.toFun = m.toFun).symm ▸ m.continuous_toFun)
  let n : RingedMorphism T U :=
    ⟨b, hc, fun V hV f hf => desc h (hV.preimage hc) (pb b V f) (by
      have he : b ∘ q.toFun = m.toFun := funext hb
      exact (regCongr (hc.comp q.continuous_toFun) m.continuous_toFun he V hV f).2
        (m.pullback_mem V hV f hf))⟩
  refine ⟨n, hb, ?_⟩
  intro p hp
  apply morphExt
  funext z
  obtain ⟨y, rfl⟩ := h.surjective z
  exact (hp y).trans (hb y).symm


theorem makeGeo
    (hfib : ∀ x y, q.toFun x = q.toFun y ↔ ∃ g, (a.actHom g).toFun x = y)
    (hs : Surjective q.toFun) (ho : IsOpenMap q.toFun)
    (hd : ∀ V (hV : IsOpen V) (f : V → k),
      pb q.toFun V f ∈ S.isReg _ (hV.preimage q.continuous_toFun) → f ∈ T.isReg V hV) :
    IsGeometricQuotient a q := by
  have hi : IsGInvariant a q := fun g y => ((hfib y _).2 ⟨g, rfl⟩).symm
  refine ⟨hi, hs, hfib, ho, ho.isQuotientMap q.continuous_toFun hs, ?_⟩
  intro V hV
  constructor
  · intro f e he
    apply Subtype.ext
    ext z
    obtain ⟨y, hy⟩ := hs z.val
    let x : q.toFun ⁻¹' V := ⟨y, show q.toFun y ∈ V by rw [hy]; exact z.2⟩
    have hz : (⟨q.toFun x, x.2⟩ : V) = z := Subtype.ext hy
    have hh : f.val ⟨q.toFun x, x.2⟩ = e.val ⟨q.toFun x, x.2⟩ :=
      congrArg (fun p => p.val x) he
    simpa only [hz] using hh
  · classical
    intro f
    let s := surjInv hs
    have hr : RightInverse s q.toFun := rightInverse_surjInv hs
    let d : V → k := fun z => f.val ⟨s z, show q.toFun (s z) ∈ V from (hr z).symm ▸ z.2⟩
    have he : pb q.toFun V d = f.val := by
      ext y
      obtain ⟨g, hg⟩ := (hfib (s (q.toFun y)) y).1 (hr _)
      have hmem : q.toFun (s (q.toFun y)) ∈ V := by rw [hr]; exact y.2
      have h := f.2.2 g ⟨s (q.toFun y), hmem⟩
      exact (congrArg f.val (Subtype.ext hg.symm)).trans h
        |>.symm
    refine ⟨⟨d, hd V hV d (he.symm ▸ f.2.1)⟩, Subtype.ext he⟩

def comp (n : RingedMorphism T U) (m : RingedMorphism S T) : RingedMorphism S U where
  toFun := n.toFun ∘ m.toFun
  continuous_toFun := n.continuous_toFun.comp m.continuous_toFun
  pullback_mem V hV f hf :=
    m.pullback_mem _ (hV.preimage n.continuous_toFun) _ (n.pullback_mem V hV f hf)

theorem ofSection (s : RingedMorphism T S) (hs : RightInverse s.toFun q.toFun)
    (hfib : ∀ x y, q.toFun x = q.toFun y ↔ ∃ g, (a.actHom g).toFun x = y) :
    IsGeometricQuotient a q := by
  refine makeGeo hfib hs.surjective ?_ ?_
  · intro W hW
    have he : q.toFun '' W = s.toFun ⁻¹' ⋃ g : G, (a.actHom g).toFun ⁻¹' W := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨g, hg⟩ := (hfib (s.toFun (q.toFun y)) y).1 (hs _)
        apply mem_iUnion.2
        refine ⟨g, ?_⟩
        change (a.actHom g).toFun (s.toFun (q.toFun y)) ∈ W
        rwa [hg]
      · intro hz
        obtain ⟨g, hg⟩ := mem_iUnion.1 hz
        exact ⟨_, hg, (((hfib _ _).2 ⟨g, rfl⟩).symm.trans (hs z))⟩
    rw [he]
    exact (isOpen_iUnion fun g => hW.preimage (a.actHom g).continuous_toFun).preimage s.continuous_toFun
  · intro V hV f hf
    have hp := s.pullback_mem _ (hV.preimage q.continuous_toFun) _ hf
    have hsub : V ⊆ s.toFun ⁻¹' (q.toFun ⁻¹' V) := fun z hz =>
      show q.toFun (s.toFun z) ∈ V from (hs z).symm ▸ hz
    have h := T.res_mem ((hV.preimage q.continuous_toFun).preimage s.continuous_toFun)
      hV hsub _ hp
    convert h using 1
    funext z
    exact congrArg f (Subtype.ext (hs z).symm)


theorem triv (D : TrivialAssociatedData k G) :
    @IsGeometricQuotient G _ k _ _ _ D.topXGF D.topXF D.sXGF D.sXF D.diagAct D.phi := by
  letI := D.topXGF
  letI := D.topXF
  have hs : RightInverse D.sec.toFun D.phi.toFun := by
    rintro ⟨x, f⟩
    rw [D.sec_eq, D.phi_eq]
    exact congrArg (Prod.mk x) (D.fiberAct.one_smul f)
  have pivot (y : (D.X × G) × D.F) :
      (D.diagAct.actHom y.1.2).toFun y = D.sec.toFun (D.phi.toFun y) := by
    rcases y with ⟨⟨x, g⟩, f⟩
    rw [D.diagAct_eq, D.phi_eq, D.sec_eq, mul_inv_cancel]
  have hi (g : G) (y : (D.X × G) × D.F) : D.phi.toFun ((D.diagAct.actHom g).toFun y) = D.phi.toFun y := by
    rcases y with ⟨⟨x, t⟩, f⟩
    rw [D.diagAct_eq, D.phi_eq, D.phi_eq]
    apply congrArg (Prod.mk x)
    exact (D.fiberAct.mul_smul (t * g⁻¹) g f).symm.trans
      (congrArg (fun b => D.fiberAct.smul b f) (by rw [mul_assoc, inv_mul_cancel, mul_one]))
  refine ofSection D.sec hs fun x y => ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ (hi g x).symm⟩
  refine ⟨y.1.2⁻¹ * x.1.2, ?_⟩
  have hxy := (pivot x).trans ((congrArg D.sec.toFun h).trans (pivot y).symm)
  rw [D.diagAct.actHom_toFun, D.diagAct.actHom_toFun] at hxy
  rw [D.diagAct.actHom_toFun]
  let m := D.diagAct.mulAction
  calc
    m.smul (y.1.2⁻¹ * x.1.2) x = m.smul y.1.2⁻¹ (m.smul x.1.2 x) := m.mul_smul _ _ _
    _ = m.smul y.1.2⁻¹ (m.smul y.1.2 y) := congrArg (m.smul y.1.2⁻¹) hxy
    _ = m.smul (y.1.2⁻¹ * y.1.2) y := (m.mul_smul _ _ _).symm
    _ = y := (congrArg (fun b => m.smul b y) (inv_mul_cancel _)).trans (m.one_smul _)

theorem subReg {O V : Set A} (hO : IsOpen O) (hV : IsOpen V) (f : V → k) :
    pb (Subtype.val : O → A) V f ∈
      (S.openSubspace O hO).isReg _ (hV.preimage continuous_subtype_val) ↔
    (fun x : ↥(V ∩ O) => f ⟨x, x.2.1⟩) ∈ S.isReg _ (hV.inter hO) := by
  let W := (Subtype.val : O → A) ⁻¹' V
  have hle : Subtype.val '' W ⊆ V ∩ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, x.2⟩
  have hge : V ∩ O ⊆ Subtype.val '' W := fun x hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩
  have hW := hO.isOpenMap_subtype_val W (hV.preimage continuous_subtype_val)
  constructor
  · intro h
    exact S.res_mem hW (hV.inter hO) hge _ h
  · intro h
    exact S.res_mem (hV.inter hO) hW hle _ h

theorem localGeo (hi : IsGInvariant a q) {ι : Type u} (V : ι → Set B)
    (hV : ∀ i, IsOpen (V i)) (hc : (univ : Set B) ⊆ ⋃ i, V i)
    (hl : ∀ i, IsGeometricQuotient
      (a.restrict (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)
        (fun g y hy => show q.toFun ((a.actHom g).toFun y) ∈ V i from (hi g y).symm ▸ hy))
      (q.restrictToOpen (V i) (hV i))) : IsGeometricQuotient a q := by
  have cover (z : B) : ∃ i, z ∈ V i := mem_iUnion.1 (hc (mem_univ z))
  refine makeGeo (fun x y => ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ (hi g x).symm⟩) ?_ ?_ ?_
  · obtain ⟨i, hx⟩ := cover (q.toFun x)
    obtain ⟨g, hg⟩ := ((hl i).fibers_eq_orbits ⟨x, hx⟩ ⟨y, show q.toFun y ∈ V i from h ▸ hx⟩).1 (Subtype.ext h)
    exact ⟨g, congrArg Subtype.val hg⟩
  · intro z
    obtain ⟨i, hz⟩ := cover z
    obtain ⟨y, hy⟩ := (hl i).surjective ⟨z, hz⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩
  · intro W hW
    have he : q.toFun '' W = ⋃ i, (q.toFun '' W) ∩ V i := by
      ext z
      exact ⟨fun hz => let ⟨i, hi⟩ := cover z; mem_iUnion.2 ⟨i, hz, hi⟩,
        fun hz => let ⟨_, h⟩ := mem_iUnion.1 hz; h.1⟩
    rw [he]
    apply isOpen_iUnion
    intro i
    let qi := q.restrictToOpen (V i) (hV i)
    let Wi := (Subtype.val : (q.toFun ⁻¹' V i) → A) ⁻¹' W
    have he' : (q.toFun '' W) ∩ V i = Subtype.val '' (qi.toFun '' Wi) := by
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        exact ⟨_, ⟨⟨y, hz⟩, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨⟨y.val, hy, rfl⟩, y.2⟩
    rw [he']
    exact (hV i).isOpenMap_subtype_val _ ((hl i).isOpenMap Wi (hW.preimage continuous_subtype_val))
  · intro W hW f hf
    refine T.sheaf_glue hW f (fun i => W ∩ V i) (fun i => hW.inter (hV i))
      (fun _ => inter_subset_left) ?_ ?_
    · intro z hz
      obtain ⟨i, hi⟩ := cover z
      exact mem_iUnion.2 ⟨i, hz, hi⟩
    · intro i
      apply (subReg (hV i) hW f).1
      apply desc (hl i) (hW.preimage continuous_subtype_val)
      apply (subReg ((hV i).preimage q.continuous_toFun) (hW.preimage q.continuous_toFun)
        (pb q.toFun W f)).2
      exact S.res_mem (hW.preimage q.continuous_toFun) _ inter_subset_left _ hf

theorem bundle (D : ZariskiAssociatedBundleData k G) :
    @IsGeometricQuotient G _ k _ _ _ D.topPF D.topE D.sPF D.sE D.actPF D.q := by
  letI := D.topPF
  letI := D.topE
  letI := D.topX
  refine localGeo D.q_inv (fun i => D.piE.toFun ⁻¹' D.U i)
    (fun i => (D.hU_open i).preimage D.piE.continuous_toFun) ?_ ?_
  · intro z _
    obtain ⟨i, hi⟩ := mem_iUnion.1 (D.hU_cov (mem_univ (D.piE.toFun z)))
    exact mem_iUnion.2 ⟨i, hi⟩
  · intro i
    letI := (D.triv i).topXGF
    letI := (D.triv i).topXF
    let p := D.isoPF i
    let e := D.isoE i
    let d := D.triv i
    let q' := D.q.restrictToOpen _ ((D.hU_open i).preimage D.piE.continuous_toFun)
    let s := comp p.invHom (comp d.sec e.toHom)
    have hs : RightInverse s.toFun q'.toFun := by
      intro z
      apply (LeftInverse.injective e.left_inv)
      change e.toHom.toFun (q'.toFun (p.invHom.toFun (d.sec.toFun (e.toHom.toFun z)))) = _
      rw [D.comm i, p.right_inv]
      rcases e.toHom.toFun z with ⟨x, f⟩
      rw [d.sec_eq, d.phi_eq]
      exact congrArg (Prod.mk x) (d.fiberAct.one_smul f)
    refine ofSection s hs fun x y => ?_
    have he : q'.toFun x = q'.toFun y ↔
        d.phi.toFun (p.toHom.toFun x) = d.phi.toFun (p.toHom.toFun y) := by
      rw [← D.comm i x, ← D.comm i y]
      exact (LeftInverse.injective e.left_inv).eq_iff.symm
    rw [he, (triv d).fibers_eq_orbits]
    apply exists_congr
    intro g
    rw [← D.isoPF_equiv i g x]
    exact (LeftInverse.injective p.left_inv).eq_iff

end OMA.P_mo_487505

open OMA.P_mo_487505

theorem OMA.solution : type_of% @OMA.S_mo_487505.main := by
  refine ⟨fun _ _ h => cat h, ?_, ?_, ?_⟩
  · intro k _ G _ D
    letI := D.topXGF
    letI := D.topXF
    exact ⟨triv D, cat (triv D)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hi _ V hV hc hl
    exact localGeo hi V hV hc hl
  · intro k _ G _ D
    letI := D.topPF
    letI := D.topE
    exact ⟨bundle D, cat (bundle D)⟩
