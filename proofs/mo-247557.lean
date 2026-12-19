import OMAStatements.S_mo_247557
import Mathlib.Topology.LocalAtTarget

open OMA.S_mo_247557 Topology Function
namespace Aux
variable {X Y Z K : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

omit [Group K] [IsTopologicalGroup K] in
lemma orbitOpen (r : Setoid X) (a : X → K → X)
    (ca : Continuous fun z : X × K => a z.1 z.2)
    (rel : ∀ x y, r.r x y ↔ ∃ k, a x k = y) :
    IsOpenQuotientMap (Quotient.mk r) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, ?_⟩
  intro s hs
  change IsOpen[TopologicalSpace.coinduced (Quotient.mk r) inferInstance] _
  rw [isOpen_coinduced]
  have e : Quotient.mk r ⁻¹' (Quotient.mk r '' s) = ⋃ k, (fun x => a x k) ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨k, rfl⟩ := (rel x y).mp (Quotient.exact he.symm)
      exact ⟨k, hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, (Quotient.sound ((rel x _).mpr ⟨k, rfl⟩)).symm⟩
  rw [e]
  exact isOpen_iUnion fun k => hs.preimage (ca.comp (continuous_id.prodMk continuous_const))

lemma descend {f : X → Y} (hf : IsOpenQuotientMap f) (g : X → Z) (hg : Continuous g)
    (he : ∀ x y, f x = f y → g x = g y) :
    ∃ d : Y → Z, Continuous d ∧ ∀ x, d (f x) = g x := by
  choose i hi using hf.surjective
  have h : ∀ x, g (i (f x)) = g x := fun x => he _ _ (hi _)
  refine ⟨g ∘ i, hf.isQuotientMap.continuous_iff.mpr ?_, h⟩
  exact hg.congr fun x => (h x).symm

lemma principal (a : X → K → X) (q : X → Y) (hq : IsOpenQuotientMap q)
    (rel : ∀ x y, q x = q y ↔ ∃ k, a x k = y)
    (ca : Continuous fun z : X × K => a z.1 z.2)
    (one : ∀ x, a x 1 = x) (mul : ∀ x g h, a (a x g) h = a x (g*h))
    (loc : ∀ x, ∃ s : Set X, IsOpen s ∧ x ∈ s ∧
      (∀ y ∈ s, ∀ k, a y k ∈ s) ∧ ∃ c : s → K, Continuous c ∧
      ∀ (y : s) k (h : a y.1 k ∈ s), c ⟨_, h⟩ = c y * k) :
    IsPrincipalBundle a q := by
  have inv : ∀ x k, q (a x k) = q x := fun x k => ((rel x _).mpr ⟨k,rfl⟩).symm
  refine ⟨ca, one, mul, hq.continuous, inv, ?_⟩
  intro b
  obtain ⟨x, rfl⟩ := hq.surjective b
  obtain ⟨s, hs, hx, sat, c, hc, eq⟩ := loc x
  let U := q '' s
  have mem : ∀ y, q y ∈ U → y ∈ s := by
    rintro y ⟨z, hz, e⟩
    obtain ⟨k,rfl⟩ := (rel z y).mp e
    exact sat _ hz k
  let D := q ⁻¹' U
  let t : D → K := fun y => c ⟨y.1, mem _ y.2⟩
  have ct : Continuous t := hc.comp (continuous_subtype_val.subtype_mk _)
  let A : D → K → D := fun y k => ⟨a y.1 k, show q (a y.1 k) ∈ U by rw [inv]; exact y.2⟩
  have et : ∀ y k, t (A y k) = t y * k :=
    fun y k => eq ⟨_, mem _ y.2⟩ k _
  have cm : Continuous (fun z : D × K => A z.1 z.2) :=
    (ca.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  let Q : D → U := U.restrictPreimage q
  obtain ⟨d, cd, hd⟩ := descend (hq.restrictPreimage U) (fun y => A y (t y)⁻¹)
    (cm.comp (continuous_id.prodMk ct.inv)) (by
      intro y z e
      obtain ⟨k,hk⟩ := (rel y.1 z.1).mp (congrArg Subtype.val e)
      have ez : z = A y k := Subtype.ext hk.symm
      rw [ez, et]
      apply Subtype.ext
      change a y.1 _ = a (a y.1 k) _
      rw [mul, mul_inv_rev, mul_inv_cancel_left])
  have hd' : ∀ y, d (Q y) = A y (t y)⁻¹ := hd
  refine ⟨U, hq.isOpenMap _ hs, ⟨x,hx,rfl⟩, ?_⟩
  let φ : D ≃ₜ U × K := {
    toFun := fun y => (Q y,t y)
    invFun := fun z => A (d z.1) z.2
    left_inv := by
      intro y
      change A (d (Q y)) (t y) = y
      rw [hd']
      apply Subtype.ext
      change a (a y.1 _) _ = _
      rw [mul, inv_mul_cancel, one]
    right_inv := by
      rintro ⟨u,k⟩
      obtain ⟨y,rfl⟩ := (hq.restrictPreimage U).surjective u
      change (Q (A (d (Q y)) k), t (A (d (Q y)) k)) = (Q y,k)
      rw [hd', et, et, mul_inv_cancel, one_mul]
      exact Prod.ext (Subtype.ext ((inv _ _).trans (inv _ _))) rfl
    continuous_toFun := (hq.restrictPreimage U).continuous.prodMk ct
    continuous_invFun := cm.comp ((cd.comp continuous_fst).prodMk continuous_snd) }
  exact ⟨φ, fun _ => rfl, fun y k h => Prod.ext (Subtype.ext (inv _ _)) (et y k)⟩

variable {P B G : Type} [TopologicalSpace P] [TopologicalSpace B]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma bundle {m : P → K → P} {p : P → B} (hp : IsPrincipalBundle m p)
    (ρ : G →* K) (hr : IsOpenQuotientMap ρ)
    (a : X → G → X) (ca : Continuous fun z : X × G => a z.1 z.2)
    (one : ∀ x, a x 1 = x) (mul : ∀ x g h, a (a x g) h = a x (g*h))
    (q : P × X → Y) (hq : IsOpenQuotientMap q)
    (rel : ∀ u v, q u = q v ↔ ∃ g, m u.1 (ρ g) = v.1 ∧ a u.2 g = v.2)
    (r : X → Z) (hr' : IsOpenQuotientMap r)
    (ker : ∀ x y, r x = r y ↔ ∃ g, ρ g = 1 ∧ a x g = y)
    (π : Y → B) (proj : ∀ u, π (q u) = p u.1) :
    IsFiberBundle (F := Z) π ∧ ∀ w : P, ∃ e : Z ≃ₜ {y // π y = p w},
      ∀ x, (e (r x)).1 = q (w,x) := by
  have cp : Continuous π := hq.isQuotientMap.continuous_iff.mpr
    ((hp.2.2.2.1.comp continuous_fst).congr fun u => (proj u).symm)
  have chart : ∀ w : P, ∃ U : Set B, IsOpen U ∧ p w ∈ U ∧
      ∃ e : (π ⁻¹' U) ≃ₜ U × Z, (∀ y, (e y).1.1 = π y.1) ∧
        ∀ x (h : π (q (w,x)) ∈ U), (e ⟨q (w,x),h⟩).2 = r x := by
    intro w
    obtain ⟨U,hu,hw,φ,base,eq⟩ := hp.2.2.2.2.2 (p w)
    let k := (φ ⟨w,hw⟩).2
    let s : U → P := fun u => (φ.symm (u,k)).1
    have cs : Continuous s := continuous_subtype_val.comp
      (φ.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have ps : ∀ u, p (s u) = u.1 := by
      intro u
      unfold s
      rw [← base, φ.apply_symm_apply]
    have coord (u : U) (l : K) :
        m (s u) l = (φ.symm (u,k*l)).1 := by
      have h : p (m (s u) l) ∈ U := by rw [hp.2.2.2.2.1, ps]; exact u.2
      have e := eq (φ.symm (u,k)) l h
      rw [φ.apply_symm_apply] at e
      exact congrArg Subtype.val (φ.injective (e.trans (φ.apply_symm_apply _).symm))
    let L : U × G → P := fun z => m (s z.1) (ρ z.2)
    have cl : Continuous L := hp.1.comp ((cs.comp continuous_fst).prodMk
      (hr.continuous.comp continuous_snd))
    have ol : IsOpenMap L := by
      have o := (hu.preimage hp.2.2.2.1).isOpenMap_subtype_val.comp
        (φ.symm.isOpenMap.comp ((IsOpenMap.id : IsOpenMap (id : U → U)).prodMap
          ((Homeomorph.mulLeft k).isOpenMap.comp hr.isOpenMap)))
      convert o using 1
      funext z
      exact coord _ _
    let D := π ⁻¹' U
    have pl (z : U × G) : p (L z) = z.1.1 := (hp.2.2.2.2.1 _ _).trans (ps _)
    let f : (U × G) × X → D := fun z => ⟨q (L z.1,z.2), by
      change π (q _) ∈ U
      rw [proj, show p (L z.1) = _ from pl z.1]
      exact z.1.1.2⟩
    have hf : IsOpenQuotientMap f := by
      refine ⟨?_, (hq.continuous.comp (cl.prodMap continuous_id)).subtype_mk _,
        (hq.isOpenMap.comp (ol.prodMap IsOpenMap.id)).subtype_mk _⟩
      rintro ⟨y,hy⟩
      obtain ⟨⟨v,x⟩,rfl⟩ := hq.surjective y
      have hv : p v ∈ U := (proj (v,x)) ▸ (show π (q (v,x)) ∈ U from hy)
      let t := φ ⟨v,hv⟩
      obtain ⟨g,hg⟩ := hr.surjective (k⁻¹*t.2)
      refine ⟨((t.1,g),x), Subtype.ext ?_⟩
      change q (m (s t.1) (ρ g),x) = _
      rw [coord, hg, mul_inv_cancel_left, Prod.mk.eta]
      exact congrArg (fun z => q (z.1,x)) (φ.symm_apply_apply ⟨v,hv⟩)
    let N : (U × G) × X → U × Z := fun z => (z.1.1, r (a z.2 z.1.2⁻¹))
    have cn : Continuous N := (continuous_fst.comp continuous_fst).prodMk
      (hr'.continuous.comp (ca.comp (continuous_snd.prodMk
        (continuous_snd.comp continuous_fst).inv)))
    obtain ⟨d,cd,hd⟩ := descend hf N cn (by
      rintro ⟨⟨u,g⟩,x⟩ ⟨⟨v,h⟩,y⟩ e
      obtain ⟨l,hl,hx⟩ := (rel (L (u,g),x) (L (v,h),y)).mp (congrArg Subtype.val e)
      change m (m (s u) (ρ g)) (ρ l) = m (s v) (ρ h) at hl
      rw [hp.2.2.1, coord, coord] at hl
      have E := φ.symm.injective (Subtype.ext hl)
      have uv : u = v := congrArg Prod.fst E
      have gh : ρ g * ρ l = ρ h := mul_left_cancel (congrArg Prod.snd E)
      refine Prod.ext uv ((ker _ _).mpr ⟨g*l*h⁻¹, ?_, ?_⟩)
      · rw [map_mul, map_mul, map_inv, gh, mul_inv_cancel]
      · change a (a x g⁻¹) _ = a y h⁻¹
        change a x l = y at hx
        rw [← hx, mul, mul, ← mul_assoc, inv_mul_cancel_left])
    let R : U × X → U × Z := Prod.map id r
    have hR : IsOpenQuotientMap R := IsOpenQuotientMap.id.prodMap hr'
    let j : U × X → D := fun z => ⟨q (s z.1,z.2), by
      change π (q _) ∈ U
      rw [proj]; exact (ps z.1).symm ▸ z.1.2⟩
    obtain ⟨i,ci,hi⟩ := descend hR j
      ((hq.continuous.comp (cs.prodMap continuous_id)).subtype_mk _) (by
        rintro ⟨u,x⟩ ⟨v,y⟩ e
        have uv : u = v := congrArg Prod.fst e
        obtain ⟨g,hg,hx⟩ := (ker x y).mp (congrArg Prod.snd e)
        exact Subtype.ext ((rel (s u,x) (s v,y)).mpr
          ⟨g,by change m (s u) (ρ g) = s v; rw [hg,hp.2.1,uv],hx⟩))
    have dj (u : U) (x : X) : d (j (u,x)) = (u,r x) := by
      have e : j (u,x) = f ((u,1),x) := by
        apply Subtype.ext
        change q (s u,x) = q (m (s u) (ρ 1),x)
        rw [map_one,hp.2.1]
      rw [e, hd]
      change (u,r (a x (1 : G)⁻¹)) = _
      rw [inv_one,one]
    let E : D ≃ₜ U × Z := {
      toFun := d
      invFun := i
      left_inv := by
        intro z
        obtain ⟨⟨⟨u,g⟩,x⟩,rfl⟩ := hf.surjective z
        rw [hd]
        change i (R (u,a x g⁻¹)) = _
        rw [hi]
        exact Subtype.ext ((rel (s u,a x g⁻¹) (L (u,g),x)).mpr
          ⟨g,rfl,by change a (a x g⁻¹) g = x; rw [mul,inv_mul_cancel,one]⟩)
      right_inv := by
        intro z
        obtain ⟨⟨u,x⟩,rfl⟩ := hR.surjective z
        rw [hi]; exact dj u x
      continuous_toFun := cd
      continuous_invFun := ci }
    refine ⟨U,hu,hw,E,?_,?_⟩
    · intro z
      obtain ⟨t,rfl⟩ := hf.surjective z
      change (d (f t)).1.1 = π (q (L t.1,t.2))
      rw [hd,proj]
      exact (pl _).symm
    · intro x h
      let u := (φ ⟨w,hw⟩).1
      have sw : s u = w := congrArg Subtype.val (φ.symm_apply_apply ⟨w,hw⟩)
      have e : (⟨q (w,x),h⟩ : D) = j (u,x) :=
        Subtype.ext (congrArg (fun v => q (v,x)) sw.symm)
      change (d _).2 = _
      rw [e,dj]
  constructor
  · refine ⟨cp, fun b => ?_⟩
    obtain ⟨V,_,hb,ψ,hψ,_⟩ := hp.2.2.2.2.2 b
    let w := ψ.symm (⟨b,hb⟩,1)
    have pw : p w.1 = b := by rw [← hψ]; unfold w; rw [ψ.apply_symm_apply]
    obtain ⟨U,hu,hw,e,he,_⟩ := chart w.1
    exact ⟨U,hu,pw ▸ hw,e,he⟩
  · intro w
    obtain ⟨U,_,hw,e,he,hrw⟩ := chart w
    let u : U := ⟨p w,hw⟩
    let D := {y : Y // π y = p w}
    let t : D → (π ⁻¹' U) := fun y => ⟨y.1, show π y.1 ∈ U by rw [y.2]; exact hw⟩
    have ct : Continuous t := continuous_subtype_val.subtype_mk _
    have pr (z : Z) : π (e.symm (u,z)).1 = p w := by
      rw [← he,e.apply_symm_apply]
    let E : Z ≃ₜ D := {
      toFun := fun z => ⟨_,pr z⟩
      invFun := fun y => (e (t y)).2
      left_inv := by
        intro z
        change (e (e.symm (u,z))).2 = z
        rw [e.apply_symm_apply]
      right_inv := by
        intro y
        have h : u = (e (t y)).1 := Subtype.ext ((he (t y)).trans y.2).symm
        apply Subtype.ext
        change (e.symm (u,(e (t y)).2)).1 = y.1
        rw [h,Prod.mk.eta,e.symm_apply_apply]
      continuous_toFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _
      continuous_invFun := (e.continuous.comp ct).snd }
    refine ⟨E, fun x => ?_⟩
    have h : π (q (w,x)) ∈ U := by rw [proj]; exact hw
    have eq : e ⟨q (w,x),h⟩ = (u,r x) :=
      Prod.ext (Subtype.ext ((he _).trans (proj _))) (hrw x h)
    change (e.symm (u,r x)).1 = _
    rw [← eq,e.symm_apply_apply]

lemma restrictBundle {a : P → G → P} {p : P → B} (hp : IsPrincipalBundle a p)
    (H : Subgroup G) [H.Normal]
    (hh : IsPrincipalBundle (fun (g : G) (h : H) => g * (h : G))
      (QuotientGroup.mk : G → G ⧸ H)) :
    IsPrincipalBundle (fun (x : P) (h : H) => a x h) (Quotient.mk (subOrbitSetoid hp H)) := by
  let b : P → H → P := fun x h => a x h
  have cb : Continuous (fun z : P × H => b z.1 z.2) :=
    hp.1.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  apply principal b _ (orbitOpen _ b cb (fun _ _ => Iff.rfl))
    (fun _ _ => ⟨Quotient.exact,fun h => Quotient.sound h⟩) cb hp.2.1
    (fun x g h => hp.2.2.1 x g h)
  intro x
  obtain ⟨U,hu,hx,φ,_,eq⟩ := hp.2.2.2.2.2 (p x)
  let D := p ⁻¹' U
  let t : D → G := fun y => (φ y).2
  have ct : Continuous t := φ.continuous.snd
  let ρ := (QuotientGroup.mk : G → G ⧸ H)
  obtain ⟨V,hv,hx',ψ,_,eq'⟩ := hh.2.2.2.2.2 (ρ (t ⟨x,hx⟩))
  let S := (ρ ∘ t) ⁻¹' V
  let W := (Subtype.val : D → P) '' S
  have hw : IsOpen W := (hu.preimage hp.2.2.2.1).isOpenMap_subtype_val _
    (hv.preimage (hh.2.2.2.1.comp ct))
  have mem (y : W) : p y.1 ∈ U := by
    obtain ⟨z,_,e⟩ := y.2
    rw [← e]; exact z.2
  let i : W → D := fun y => ⟨_,mem y⟩
  have mi (y : W) : ρ (t (i y)) ∈ V := by
    obtain ⟨z,hz,e⟩ := y.2
    rw [show i y = z from Subtype.ext e.symm]; exact hz
  let j : W → (ρ ⁻¹' V) := fun y => ⟨_,mi y⟩
  have cj : Continuous j := (ct.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  refine ⟨W,hw,⟨⟨x,hx⟩,hx',rfl⟩,?_,fun y => (ψ (j y)).2,
    (ψ.continuous.comp cj).snd,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ h
    have h1 : p (a z.1 h) ∈ U := by rw [hp.2.2.2.2.1]; exact z.2
    refine ⟨⟨_,h1⟩,?_,rfl⟩
    change ρ (φ ⟨_,h1⟩).2 ∈ V
    rw [eq z h h1]
    change ρ (t z * h.val) ∈ V
    rw [show ρ (t z * h.val) = ρ (t z) from hh.2.2.2.2.1 _ h]
    exact hz
  · intro y h hy
    let z : W := ⟨b y.1 h,hy⟩
    have e : (j z).1 = (j y).1 * h.val := congrArg Prod.snd
      (eq (i y) h (mem z))
    have hm : ρ ((j y).1 * h.val) ∈ V := e ▸ (j z).2
    have ej : j z = ⟨_,hm⟩ := Subtype.ext e
    change (ψ (j z)).2 = _
    rw [ej,eq' (j y) h hm]

end Aux
open Aux

theorem OMA.solution : type_of% @OMA.S_mo_247557.main := by
  intro G P B X C _ _ _ H _ _ _ _ _ a p m l w hh cp hp cx hl
  let ρ := QuotientGroup.mk' H
  let b : X → G → X := fun x g => m x (ρ g)
  let A := diagAct a m
  let q := Quotient.mk (diagOrbitSetoid hp hl)
  let r := Quotient.mk (subOrbitSetoid hp H)
  have hr : IsOpenQuotientMap ρ :=
    ⟨QuotientGroup.mk_surjective,QuotientGroup.continuous_mk,QuotientGroup.isOpenMap_coe⟩
  have cb : Continuous (fun z : X × G => b z.1 z.2) :=
    hl.1.comp (continuous_fst.prodMk (hr.continuous.comp continuous_snd))
  have ob (x) : b x 1 = x := by unfold b; rw [map_one,hl.2.1]
  have mb (x g h) : b (b x g) h = b x (g*h) := by unfold b; rw [hl.2.2.1,map_mul]
  have ca : Continuous (fun z : (P × X) × G => A z.1 z.2) :=
    (hp.1.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      (cb.comp (continuous_fst.snd.prodMk continuous_snd))
  have hq : IsOpenQuotientMap q := orbitOpen _ A ca (fun _ _ => Iff.rfl)
  have rel (u v) : q u = q v ↔ ∃ g, A u g = v :=
    ⟨Quotient.exact,fun h => Quotient.sound h⟩
  have hs := restrictBundle hp H hh
  have ho : IsOpenQuotientMap r := orbitOpen _ _ hs.1 (fun _ _ => Iff.rfl)
  have hg := bundle hp (MonoidHom.id G) IsOpenQuotientMap.id b cb ob mb q hq
    (by
      intro u v
      rw [rel]
      exact exists_congr fun _ => Prod.ext_iff)
    id IsOpenQuotientMap.id (by
      intro x y
      constructor
      · intro e; exact ⟨1,rfl,(ob x).trans e⟩
      · rintro ⟨g,hg,e⟩
        change g = 1 at hg
        rw [hg,ob] at e; exact e)
    (projToBG hp hl) (fun _ => rfl)
  have hq' := bundle hl ρ hr a hp.1 hp.2.1 hp.2.2.1
    (fun z : X × P => q (z.2,z.1)) (hq.comp (Homeomorph.prodComm X P).isOpenQuotientMap)
    (by
      intro u v
      rw [rel]
      exact exists_congr fun _ => Prod.ext_iff.trans and_comm)
    r ho (by
      intro x y
      constructor
      · intro e
        obtain ⟨h,he⟩ := Quotient.exact e
        exact ⟨h,(QuotientGroup.eq_one_iff _).mpr h.2,he⟩
      · rintro ⟨g,hg,he⟩
        exact Quotient.sound ⟨⟨g,(QuotientGroup.eq_one_iff _).mp hg⟩,he⟩)
    (mapBProj hp hl) (fun _ => rfl)
  obtain ⟨E,hE⟩ := hq'.2 w
  refine ⟨⟨cp,hs⟩,⟨inferInstance,?_,hg.1⟩,hq'.1,?_,?_,fun _ => rfl,E,?_⟩
  · apply principal A q hq rel ca (fun u => Prod.ext (hp.2.1 _) (ob _))
      (fun u g h => Prod.ext (hp.2.2.1 _ _ _) (mb _ _ _))
    intro u
    obtain ⟨U,hu,hw,φ,_,eq⟩ := hp.2.2.2.2.2 (p u.1)
    let S := (fun z : P × X => p z.1) ⁻¹' U
    let i : S → (p ⁻¹' U) := fun z => ⟨z.1.1,z.2⟩
    have ci : Continuous i := continuous_subtype_val.fst.subtype_mk _
    refine ⟨S,hu.preimage (hp.2.2.2.1.comp continuous_fst),hw,?_,
      fun z => (φ (i z)).2,(φ.continuous.comp ci).snd,?_⟩
    · intro v hv g
      change p (a v.1 g) ∈ U
      rw [hp.2.2.2.2.1]; exact hv
    · intro v g h
      exact congrArg Prod.snd (eq (i v) g h)
  · exact ho.isQuotientMap.continuous_iff.mpr
      (hq.continuous.comp (continuous_id.prodMk continuous_const))
  · intro y
    obtain ⟨x,rfl⟩ := ho.surjective y
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := ho.surjective y
    exact hE x
