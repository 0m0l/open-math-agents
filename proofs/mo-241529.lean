import OMAStatements.S_mo_241529

open Function Set Topology OMA.S_mo_241529

namespace OMA.P_mo_241529

section Orbits
variable {H X Y V : Type*} [Group H] [MulAction H X] [MulAction H Y] [MulAction H V]

lemma mkEq {x y : X} : orbitMk H x = orbitMk H y ↔ ∃ h : H, h • x = y :=
  ⟨fun e => MulAction.mem_orbit_iff.mp (Quotient.exact e.symm),
    fun e => (Quotient.sound (MulAction.mem_orbit_iff.mpr e)).symm⟩

lemma cancelAt (free : ∀ (h : H) (x : X), h • x = x → h = 1)
    {h j : H} {x : X} (e : h • x = j • x) : h = j := by
  have t := free (j⁻¹ * h) x (by rw [mul_smul, e, inv_smul_smul])
  exact inv_mul_eq_one.mp t |>.symm

lemma prodEq {x x' : X} {v v' : V} :
    orbitMk H (x,v) = orbitMk H (x',v') ↔ ∃ h : H, h • x = x' ∧ h • v = v' := by
  rw [mkEq]
  exact exists_congr (fun _ => ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  [ContinuousConstSMul H X] [ContinuousConstSMul H Y] [ContinuousConstSMul H V]

lemma qOpen : IsOpenQuotientMap (orbitMk H : X → Orb H X) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma contOrbit (f : X → Y) (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (hc : Continuous f) : Continuous (orbitMap f hf) :=
  qOpen.isQuotientMap.continuous_iff.mpr (qOpen.continuous.comp hc)

lemma restrictOrbit {U : Set X} (ho : IsOpen U)
    (hi : Injective (fun u : U => orbitMk H u.val)) :
    IsOpenEmbedding (fun u : U => orbitMk H u.val) :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨qOpen.continuous.comp continuous_subtype_val, hi,
      qOpen.isOpenMap.comp (ho.isOpenEmbedding_subtypeVal).isOpenMap⟩

lemma associated [Finite H] [T2Space X] [AddCommGroup V] [Module ℝ V]
    (free : ∀ (h : H) (x : X), h • x = x → h = 1)
    (linear : ∀ h : H, ∃ L : V ≃ₗ[ℝ] V, ∀ v, L v = h • v) :
    Associated H X V := by
  refine ⟨contOrbit Prod.fst _ continuous_fst, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · intro a b e
      obtain ⟨h, hx, hv⟩ := prodEq.mp (congrArg Subtype.val e)
      rwa [free h x hx, one_smul] at hv
    · rintro ⟨⟨y,v⟩, (e : orbitMk H y = orbitMk H x)⟩
      obtain ⟨h, hh⟩ := mkEq.mp e
      exact ⟨h • v, Subtype.ext (prodEq.mpr ⟨h⁻¹, by rw [← hh, inv_smul_smul],
        inv_smul_smul h v⟩)⟩
  · intro x
    let A := {h : H // h ≠ 1}
    have sep (h : A) := t2_separation (fun e => h.2 (free h.1 x e))
    choose U W hU hW hxW hxU hd using sep
    let B := ⋂ h : A, W h ∩ (h.val • ·) ⁻¹' U h
    have hb : IsOpen B := isOpen_iInter_of_finite fun h =>
      (hW h).inter ((hU h).preimage (continuous_const_smul h.val))
    have hx : x ∈ B := mem_iInter.mpr fun h => ⟨hxU h, hxW h⟩
    have uniq (h : H) {a b : X} (ha : a ∈ B) (hb' : b ∈ B) (e : h • a = b) : h = 1 := by
      by_contra hn
      let j : A := ⟨h, hn⟩
      exact Set.disjoint_left.mp (hd j) (e ▸ (mem_iInter.mp ha j).2)
        (mem_iInter.mp hb' j).1
    refine ⟨B, hb, hx, restrictOrbit hb ?_, ?_, ?_⟩
    · intro a b e
      obtain ⟨h, hh⟩ := mkEq.mp e
      exact Subtype.ext (by simpa [uniq h a.2 b.2 hh] using hh)
    · refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨
        qOpen.continuous.comp (continuous_subtype_val.prodMap continuous_id), ?_,
        qOpen.isOpenMap.comp ((hb.isOpenEmbedding_subtypeVal).prodMap
          IsOpenEmbedding.id).isOpenMap⟩
      intro a b e
      obtain ⟨h, hh, hv⟩ := prodEq.mp e
      have e := uniq h a.1.2 b.1.2 hh
      rw [e, one_smul] at hh hv
      exact Prod.ext (Subtype.ext hh) hv
    · ext t
      induction t using Quotient.inductionOn' with
      | _ p =>
        rcases p with ⟨y,v⟩
        constructor
        · rintro ⟨⟨u,w⟩, e⟩
          exact ⟨u.val, u.2, congrArg (projection H X V) e⟩
        · rintro ⟨u, hu, (e : orbitMk H u = orbitMk H y)⟩
          obtain ⟨h, hh⟩ := mkEq.mp e
          exact ⟨(⟨u,hu⟩,h⁻¹ • v), prodEq.mpr ⟨h, hh, smul_inv_smul h v⟩⟩
  · intro x y e
    obtain ⟨h, hh⟩ := mkEq.mp e
    obtain ⟨L, hL⟩ := linear h
    exact ⟨L, fun v => prodEq.mpr ⟨h, hh, (hL v).symm⟩⟩

lemma compare [Finite H] [T2Space Y] (r : X → Y)
    (hr : ∀ (h : H) x, r (h • x) = h • r x) (hc : Continuous r)
    (free : ∀ (h : H) (y : Y), h • y = y → h = 1) :
    IsHomeomorph (comparison (V := V) r hr) := by
  let c := comparison (V := V) r hr
  have inj : Injective c := by
    rintro ⟨x,v⟩ ⟨y,w⟩ e
    obtain ⟨h, hh⟩ := mkEq.mp (congrArg (fun t => t.val.1) e)
    obtain ⟨j, hj, hv⟩ := prodEq.mp (congrArg (fun t => t.val.2) e)
    have he : j = h := cancelAt free (hj.trans ((hr h x).symm.trans (congrArg r hh)).symm)
    exact prodEq.mpr ⟨h, hh, he ▸ hv⟩
  have sur : Surjective c := by
    rintro ⟨⟨⟨x⟩,⟨y,v⟩⟩, e⟩
    obtain ⟨h, hh⟩ := mkEq.mp e
    exact ⟨orbitMk H (x,h⁻¹ • v), Subtype.ext (Prod.ext rfl
      (prodEq.mpr ⟨h, hh, smul_inv_smul h v⟩))⟩
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨?_, ?_, inj, sur⟩
  · apply qOpen.isQuotientMap.continuous_iff.mpr
    exact ((qOpen.continuous.comp continuous_fst).prodMk
      (qOpen.continuous.comp (hc.prodMap continuous_id))).subtype_mk _
  · intro S hS
    let Q := Prod.map (orbitMk H : X → Orb H X) (orbitMk H : Y × V → Orb H (Y × V))
    let P : Set (Orb H X × Orb H (Y × V)) :=
      {p | orbitMap r hr p.1 = projection H Y V p.2}
    have hQ : IsOpenQuotientMap Q := qOpen.prodMap qOpen
    rw [← (hQ.restrictPreimage P).isQuotientMap.isClosed_preimage]
    let D := Q ⁻¹' P
    let F (h : H) : Set D := {p | h • r p.val.1 = p.val.2.1 ∧
      orbitMk H (p.val.1,h⁻¹ • p.val.2.2) ∈ S}
    have equ : (P.restrictPreimage Q) ⁻¹' (c '' S) = ⋃ h, F h := by
      ext p
      obtain ⟨x,y,v⟩ := p.val
      obtain ⟨h, hh⟩ := mkEq.mp p.2
      have hit (j : H) (hj : j • r p.val.1 = p.val.2.1) :
          c (orbitMk H (p.val.1,j⁻¹ • p.val.2.2)) = P.restrictPreimage Q p :=
        Subtype.ext (Prod.ext rfl (prodEq.mpr ⟨j, hj, smul_inv_smul j _⟩))
      constructor
      · rintro ⟨t, ht, et⟩
        exact mem_iUnion.mpr ⟨h, hh, inj (et.trans (hit h hh).symm) ▸ ht⟩
      · intro hp
        obtain ⟨j, hj, hS'⟩ := mem_iUnion.mp hp
        exact ⟨_, hS', hit j hj⟩
    rw [equ]
    exact isClosed_iUnion_of_finite fun h =>
      (isClosed_eq ((continuous_const_smul h).comp (hc.comp
        (continuous_fst.comp continuous_subtype_val)))
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).inter
        (hS.preimage (qOpen.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_const_smul h⁻¹).comp (continuous_snd.comp
            (continuous_snd.comp continuous_subtype_val))))))
end Orbits

lemma descend {H X T : Type*} [Group H] [MulAction H X] [TopologicalSpace X]
    [ContinuousConstSMul H X] [TopologicalSpace T] (f : X → T)
    (hf : IsOpenQuotientMap f)
    (fib : ∀ x y, f x = f y ↔ orbitMk H x = orbitMk H y) :
    ∃ e : Orb H X ≃ₜ T, ∀ x, e (orbitMk H x) = f x := by
  let g : Orb H X → T := Quotient.lift f fun x y h => (fib x y).mpr (Quotient.sound h)
  have hg : IsHomeomorph g := by
    refine ⟨qOpen.isQuotientMap.continuous_iff.mpr hf.continuous, ?_, ?_, ?_⟩
    · intro S hS
      have he : g '' S = f '' ((orbitMk H : X → Orb H X) ⁻¹' S) := by
        ext t
        constructor
        · rintro ⟨⟨x⟩, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨orbitMk H x, hx, rfl⟩
      rw [he]
      exact hf.isOpenMap _ (qOpen.continuous.isOpen_preimage _ hS)
    · rintro ⟨x⟩ ⟨y⟩ e
      exact (fib x y).mp e
    · intro t
      obtain ⟨x, hx⟩ := hf.surjective t
      exact ⟨orbitMk H x, hx⟩
  exact ⟨hg.homeomorph, fun _ => rfl⟩

lemma projectiveT2 : T2Space RealProjectivePlane := by
  let N := {v : Fin 3 → ℝ // v ≠ 0}
  let q : N → RealProjectivePlane := Projectivization.mk' ℝ
  have rel (v w : N) : q v = q w ↔ ∃ a : ℝˣ, a • w = v := by
    refine (Projectivization.mk_eq_mk_iff ℝ v.val w.val v.2 w.2).trans
      (exists_congr fun a => ?_)
    change a • w.val = v.val ↔ (a • w : N) = v
    exact ⟨fun e => Subtype.ext e, fun e => congrArg (fun n : N => n.val) e⟩
  haveI : ContinuousConstSMul ℝˣ N := ⟨fun a =>
    ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _⟩
  have hq : IsOpenQuotientMap q := by
    refine ⟨fun x => ⟨⟨x.rep,x.rep_nonzero⟩, Projectivization.mk_rep x⟩,
      continuous_coinduced_rng, ?_⟩
    intro S hs
    change IsOpen (q ⁻¹' (q '' S))
    have he : q ⁻¹' (q '' S) = ⋃ a : ℝˣ, (a • ·) '' S := by
      ext v
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨w, hw, e⟩
        obtain ⟨a, ha⟩ := (rel v w).mp e.symm
        exact ⟨a,w,hw,ha⟩
      · rintro ⟨a,w,hw,rfl⟩
        exact ⟨w,hw,((rel _ _).mpr ⟨a,rfl⟩).symm⟩
    rw [he]
    exact isOpen_iUnion fun a => isOpenMap_smul a S hs
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have eqn : {p : N × N | q p.1 = q p.2} =
      ⋂ i : Fin 3, ⋂ j : Fin 3,
        {p : N × N | p.1.val i * p.2.val j = p.1.val j * p.2.val i} := by
    ext ⟨v,w⟩
    simp only [mem_setOf_eq, mem_iInter]
    change (Projectivization.mk ℝ v.val v.2 = Projectivization.mk ℝ w.val w.2) ↔ _
    rw [Projectivization.mk_eq_mk_iff' ℝ v.val w.val v.2 w.2]
    constructor
    · rintro ⟨a,ha⟩
      have ha' (i : Fin 3) : a * w.val i = v.val i := congrFun ha i
      intro i j
      rw [← ha' i, ← ha' j]
      ring
    · intro he
      obtain ⟨j,hj⟩ : ∃ j, w.val j ≠ 0 := by
        by_contra! hn
        exact w.2 (funext hn)
      refine ⟨v.val j / w.val j, funext fun i => ?_⟩
      change v.val j / w.val j * w.val i = v.val i
      rw [div_mul_eq_mul_div, div_eq_iff hj, he i j]
  rw [eqn]
  have ev (i : Fin 3) : Continuous (fun v : N => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (((ev i).comp continuous_fst).mul ((ev j).comp continuous_snd))
    (((ev j).comp continuous_fst).mul ((ev i).comp continuous_snd))

lemma compactQuotient {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [T2Space X] [ContinuousSMul G X] :
    T2Space (Orb G X) := by
  apply (t2Space_iff_of_isOpenQuotientMap qOpen).mpr
  have he : {p : X × X | orbitMk G p.1 = orbitMk G p.2} =
      Prod.snd '' {p : G × (X × X) | p.1 • p.2.1 = p.2.2} := by
    ext p
    simpa only [mem_setOf_eq, mem_image, Prod.exists, exists_eq_right] using
      (mkEq (H := G) (x := p.1) (y := p.2))
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_eq
    (continuous_fst.smul (continuous_fst.comp continuous_snd))
    (continuous_snd.comp continuous_snd))

end OMA.P_mo_241529

open OMA.P_mo_241529

theorem OMA.solution : type_of% @OMA.S_mo_241529.main := by
  intro G E _ _ _ _ _ _ _ _ _ freeG k
  let X := Config RealProjectivePlane k
  let H := Perm k
  let V := Coord k
  letI : T2Space RealProjectivePlane := projectiveT2
  letI : MulAction G X := configAction G RealProjectivePlane k
  have ev (i : Fin k) : Continuous (fun x : X => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  letI : ContinuousSMul G X := ⟨by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_pi fun i => continuous_fst.smul ((ev i).comp continuous_snd)⟩
  letI : ContinuousConstSMul H X := ⟨fun h => by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_pi fun i => ev (h.symm i)⟩
  letI : ContinuousConstSMul H V := ⟨fun h =>
    continuous_pi fun i => continuous_apply (h.symm i)⟩
  letI : MulAction H (E × X) := actOnSecond
  letI : ContinuousConstSMul H (E × X) := ⟨fun h =>
    continuous_fst.prodMk ((continuous_const_smul h).comp continuous_snd)⟩
  let Y := Orb G (E × X)
  letI : T2Space Y := compactQuotient
  letI : MulAction H Y := quotientAction (fun (g : G) (h : H) (x : E × X) => rfl)
  letI : ContinuousConstSMul H Y := ⟨fun h => qOpen.isQuotientMap.continuous_iff.mpr
    (qOpen.continuous.comp (continuous_const_smul h : Continuous (h • · : E × X → E × X)))⟩
  have freeX (h : H) (x : X) (e : h • x = x) : h = 1 := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    change h.symm i = i
    exact x.2 (congrFun (congrArg Subtype.val e) i)
  have freeZ (h : H) (z : E × X) (e : h • z = z) : h = 1 :=
    freeX h z.2 (congrArg Prod.snd e)
  have freeY (h : H) (y : Y) (e : h • y = y) : h = 1 := by
    induction y using Quotient.inductionOn' with
    | _ z =>
      obtain ⟨g, hg⟩ := mkEq.mp e
      have eqg := freeG g z.1 (congrArg Prod.fst hg)
      rw [eqg, one_smul] at hg
      exact freeZ h z hg
  have lin (h : H) : ∃ L : V ≃ₗ[ℝ] V, ∀ v, L v = h • v :=
    ⟨LinearEquiv.piCongrLeft' ℝ (fun _ : Fin k => ℝ) h, fun _ => rfl⟩
  change Associated H (E × X) V ∧ Associated H Y V ∧ _
  refine ⟨associated freeZ lin, associated freeY lin, ?_, ?_, ?_, fun _ _ => rfl⟩
  · obtain ⟨e, he⟩ := descend (H := H) (X := E × X) (Prod.map id (orbitMk H : X → Orb H X))
      (IsOpenQuotientMap.id.prodMap qOpen) (by
        rintro ⟨a,x⟩ ⟨b,y⟩
        simp only [Prod.map, id_eq, Prod.mk.injEq, mkEq]
        constructor
        · rintro ⟨rfl,h,hh⟩
          exact ⟨h,Prod.ext rfl hh⟩
        · rintro ⟨h,hh⟩
          exact ⟨congrArg Prod.fst hh,h,congrArg Prod.snd hh⟩)
    exact ⟨e, fun a x => he (a,x)⟩
  · let f := Prod.map id (orbitMk H : X × V → Orb H (X × V)) ∘
      (Homeomorph.prodAssoc E X V)
    obtain ⟨e, he⟩ := descend (H := H) (X := (E × X) × V) f
      ((IsOpenQuotientMap.id.prodMap qOpen).comp (Homeomorph.prodAssoc E X V).isOpenQuotientMap)
      (by
        rintro ⟨⟨a,x⟩,v⟩ ⟨⟨b,y⟩,w⟩
        change (a,orbitMk H (x,v)) = (b,orbitMk H (y,w)) ↔ _
        simp only [Prod.mk.injEq, prodEq]
        constructor
        · rintro ⟨rfl,h,hx,hv⟩
          exact ⟨h,Prod.ext rfl hx,hv⟩
        · rintro ⟨h,hx,hv⟩
          exact ⟨congrArg Prod.fst hx,h,congrArg Prod.snd hx,hv⟩)
    exact ⟨e, fun a x v => he ((a,x),v)⟩
  · exact compare (orbitMk G) (fun _ _ => rfl) qOpen.continuous freeY
