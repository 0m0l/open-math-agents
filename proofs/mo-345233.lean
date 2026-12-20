import OMAStatements.S_mo_345233
import Mathlib

-- Problem: mo-345233
-- Upstream: https://mathoverflow.net/questions/345233
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_345233
open OMA.S_mo_345233 unitInterval Topology
noncomputable section

lemma haus {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (s : Setoid A) (h : IsClosed {p : A × A | s.r p.1 p.2}) : T2Space (Quotient s) := by
  let q := Quotient.mk s
  have H : IsQuotientMap q := isQuotientMap_quotient_mk'
  have P : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨H.continuous, ?_, ?_⟩
    · intro u hu
      apply H.isCoinducing.isClosed_preimage.mp
      have e : q ⁻¹' (q '' u) = Prod.snd '' ({p : A × A | s.r p.1 p.2} ∩ Prod.fst ⁻¹' u) := by
        ext x
        constructor
        · rintro ⟨y, hy, he⟩
          exact ⟨(y,x), ⟨Quotient.exact he, hy⟩, rfl⟩
        · rintro ⟨⟨y,z⟩, ⟨he,hy⟩, rfl⟩
          exact ⟨y, hy, Quotient.sound he⟩
      rw [e]
      exact ((h.inter (hu.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
    · intro b
      obtain ⟨a,rfl⟩ := H.surjective b
      have e : q ⁻¹' {q a} = {x | s.r x a} := Set.ext fun _ => Quotient.eq
      rw [e]
      exact (h.preimage (continuous_id.prodMk (continuous_const (y := a)))).isCompact
  apply t2_iff_isClosed_diagonal.mpr
  let f := Prod.map q q
  have fs : Function.Surjective f := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := H.surjective x
    obtain ⟨b,rfl⟩ := H.surjective y
    exact ⟨(a,b),rfl⟩
  rw [← Set.image_preimage_eq (Set.diagonal (Quotient s)) fs]
  apply (P.prodMap P).isClosedMap
  have e : f ⁻¹' Set.diagonal _ = {p : A × A | s.r p.1 p.2} := Set.ext fun _ => Quotient.eq
  exact e.symm ▸ h

variable {Y : Type} {n : ℕ}

def ht (z : Cone Y) : I :=
  Quotient.lift Prod.snd (by
    intro a b h
    rcases h with rfl | ⟨ha,hb⟩
    · rfl
    · exact ha.trans hb.symm) z

def ray (z : Cone Y) (t : I) : Susp Y :=
  Quotient.lift (fun p : Y × I => Quotient.mk (suspSetoid Y) (p.1,p.2*t)) (by
    intro a b h
    rcases h with rfl | ⟨ha,hb⟩
    · rfl
    · exact Quotient.sound (.inr (.inl ⟨by simp [ha], by simp [hb]⟩))) z

lemma rayC [TopologicalSpace Y] : Continuous (fun p : Cone Y × I => ray p.1 p.2) := by
  have h : IsQuotientMap (Quotient.mk (coneSetoid Y)) := isQuotientMap_quotient_mk'
  apply h.continuous_lift_prod_left
  exact continuous_quotient_mk'.comp
    ((continuous_fst.fst).prodMk (continuous_fst.snd.mul continuous_snd))

lemma topHt (z : Cone Y) : ht z = 1 ↔ ∃ y, z = Quotient.mk (coneSetoid Y) (y,1) := by
  constructor
  · obtain ⟨⟨y,t⟩,rfl⟩ := Quotient.exists_rep z
    intro h
    change t = 1 at h
    exact ⟨y, by rw [h]⟩
  · rintro ⟨y,rfl⟩
    rfl

lemma rayEq {a b : Cone Y} {t u : I} (h : ray a t = ray b u) :
    ht a * t = ht b * u := by
  obtain ⟨⟨x,r⟩,rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨y,s⟩,rfl⟩ := Quotient.exists_rep b
  change Quotient.mk (suspSetoid Y) (x,r*t) = Quotient.mk _ (y,s*u) at h
  rcases Quotient.exact h with e | ⟨e,f⟩ | ⟨e,f⟩
  · exact congrArg Prod.snd e
  · exact e.trans f.symm
  · exact e.trans f.symm

lemma rayInj {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    Function.Injective (fun a : Cone Y => ray a t) := by
  intro a b h
  obtain ⟨⟨x,r⟩,rfl⟩ := Quotient.exists_rep a
  obtain ⟨⟨y,s⟩,rfl⟩ := Quotient.exists_rep b
  have e : r*t = s*t := rayEq h
  have d : r = s := Subtype.ext (mul_right_cancel₀ (show (t : ℝ) ≠ 0 from
    fun he => h0 (Subtype.ext he)) (congrArg Subtype.val e))
  subst s
  change Quotient.mk (suspSetoid Y) (x,r*t) = Quotient.mk _ (y,r*t) at h
  rcases Quotient.exact h with he | ⟨he,_⟩ | ⟨he,_⟩
  · have : x = y := congrArg Prod.fst he
    rw [this]
  · have hr : r = 0 := Subtype.ext ((mul_eq_zero.mp
      (show (r : ℝ) * t = 0 from congrArg Subtype.val he)).resolve_right
        (fun h => h0 (Subtype.ext h)))
    exact Quotient.sound (.inr ⟨hr,hr⟩)
  · exact (h1 (le_antisymm t.property.2 (he ▸ (mul_le_right (x := r) (y := t))))).elim


def R (a : JoinSpace n Y) (t : I) (i : Fin n) := ray (a.val i) t

lemma peak (a : JoinSpace n Y) : ∃ i, ht (a.val i) = 1 := by
  obtain ⟨i,h⟩ := a.property
  exact ⟨i,(topHt _).mpr h⟩

lemma radius {a b : JoinSpace n Y} {t u : I} (h : R a t = R b u) : t = u := by
  suffices ∀ (c d : JoinSpace n Y) (r s : I), R c r = R d s → r ≤ s from
    le_antisymm (this a b t u h) (this b a u t h.symm)
  intro c d r s e
  obtain ⟨i,hi⟩ := peak c
  have he := rayEq (congrFun e i)
  rw [hi,one_mul] at he
  exact he.le.trans mul_le_right

lemma origin (a b : JoinSpace n Y) : R a 0 = R b 0 := by
  funext i
  unfold R
  obtain ⟨⟨x,r⟩,hx⟩ := Quotient.exists_rep (a.val i)
  obtain ⟨⟨y,s⟩,hy⟩ := Quotient.exists_rep (b.val i)
  rw [← hx, ← hy]
  apply Quotient.sound
  exact .inr (.inl ⟨mul_zero _,mul_zero _⟩)

def north (y : Y) : Susp Y := Quotient.mk (suspSetoid Y) (y,1)

lemma boundary (y : Y) (a : JoinSpace n Y) (t : I) :
    (∃ i, R a t i = north y) ↔ t = 1 := by
  constructor
  · rintro ⟨i,hi⟩
    have e := rayEq (a := a.val i) (t := t)
      (b := Quotient.mk (coneSetoid Y) (y,1)) (u := 1)
      (hi.trans (by change Quotient.mk _ (y,(1:I)) = Quotient.mk _ (y,1*1); rw [one_mul]))
    change _ = (1:I)*1 at e
    rw [one_mul] at e
    exact le_antisymm t.property.2 (e.ge.trans mul_le_right)
  · rintro rfl
    obtain ⟨i,x,hx⟩ := a.property
    refine ⟨i,?_⟩
    unfold R
    rw [hx]
    exact Quotient.sound (.inr (.inr ⟨one_mul _,rfl⟩))

lemma ontoR [Nonempty (Fin n)] (x : Fin n → Susp Y) :
    ∃ (a : JoinSpace n Y) (t : I), R a t = x := by
  choose p hp using fun i => Quotient.exists_rep (x i)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => (p i).2)
    Finset.univ_nonempty
  let t := (p j).2
  have le (i) : (p i).2 ≤ t := hj i (Finset.mem_univ _)
  have ex (i) : ∃ r : I, r*t = (p i).2 ∧ (i = j → r = 1) := by
    by_cases h : i = j
    · subst i
      exact ⟨1,one_mul _,fun _ => rfl⟩
    by_cases z : (t : ℝ) = 0
    · refine ⟨0, ?_, fun e => (h e).elim⟩
      rw [zero_mul]
      exact le_antisymm (p i).2.property.1 ((le i).trans (le_of_eq (Subtype.ext z)))
    have pos := lt_of_le_of_ne t.property.1 (Ne.symm z)
    refine ⟨⟨(p i).2.val / t.val, div_nonneg (p i).2.property.1 pos.le,
      (div_le_one pos).mpr (le i)⟩, Subtype.ext (div_mul_cancel₀ _ z), fun e => (h e).elim⟩
  choose r hr using ex
  refine ⟨⟨fun i => Quotient.mk (coneSetoid Y) ((p i).1,r i),
    j,(p j).1,by dsimp only; rw [(hr j).2 rfl]⟩, t, ?_⟩
  funext i
  change Quotient.mk (suspSetoid Y) ((p i).1,r i*t) = _
  rw [(hr i).1]
  exact hp i

variable [TopologicalSpace Y]

lemma RC : Continuous (fun p : JoinSpace n Y × I => R p.1 p.2) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun p : JoinSpace n Y × I => p.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  exact (rayC (Y := Y)).comp (h.prodMk continuous_snd)

def attach (y : Y) (a : JoinSpace n Y) : FatWedge n (pointedSusp Y y) :=
  ⟨R a 1,(boundary y a 1).mpr rfl⟩

lemma joinCompact [CompactSpace Y] : CompactSpace (JoinSpace n Y) := by
  have : CompactSpace (Cone Y) := inferInstanceAs (CompactSpace (Quotient (coneSetoid Y)))
  have hc : Continuous (ht (Y := Y)) :=
    (isQuotientMap_quotient_mk' (s := coneSetoid Y)).continuous_iff.mpr continuous_snd
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {z : Fin n → Cone Y | ∃ i, ∃ y, z i = Quotient.mk (coneSetoid Y) (y,1)}
  simp_rw [← topHt, Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (hc.comp (continuous_apply i)) continuous_const


lemma descend {A B : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B]
    [T2Space B] (s : Setoid A) (f : A → B) (hc : Continuous f)
    (hs : Function.Surjective f) (he : ∀ a b, f a = f b ↔ s.r a b) :
    ∃ e : Quotient s ≃ₜ B, ∀ a, e (Quotient.mk s a) = f a := by
  let g := Quotient.lift f (fun a b => (he a b).mpr)
  have bij : Function.Bijective g := by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      exact fun h => Quotient.sound ((he x y).mp h)
    · intro b
      obtain ⟨x,rfl⟩ := hs b
      exact ⟨Quotient.mk s x,rfl⟩
  have cg : Continuous g := (isQuotientMap_quotient_mk' (s := s)).continuous_iff.mpr hc
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cg,fun _ => rfl⟩

lemma suspHaus [CompactSpace Y] [T2Space Y] : T2Space (Susp Y) := by
  apply haus (suspSetoid Y)
  have h (t : I) : IsClosed {p : Y × I | p.2 = t} := isClosed_eq continuous_snd continuous_const
  exact isClosed_diagonal.union (((h 0).prod (h 0)).union ((h 1).prod (h 1)))

variable (y : Y)

lemma fwClosed [T2Space (Susp Y)] :
    IsClosed {x : Fin n → Susp Y | ∃ i, x i = north y} := by
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const

def raw (p : (JoinSpace n Y × I) ⊕ FatWedge n (pointedSusp Y y)) : Fin n → Susp Y :=
  Sum.elim (fun a => R a.1 a.2) Subtype.val p

omit [TopologicalSpace Y] in
lemma inside {a b : JoinSpace n Y} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (h : R a t = R b t) : a = b :=
  Subtype.ext (funext fun i => rayInj h0 h1 (congrFun h i))

lemma edge {a : JoinSpace n Y} {t : I} {w : FatWedge n (pointedSusp Y y)}
    (h : R a t = w.val) : t = 1 ∧ w = attach y a := by
  have e := (boundary y a t).mp (by rw [h]; exact w.property)
  subst t
  exact ⟨rfl,Subtype.ext h.symm⟩

lemma rawEq (a b : (JoinSpace n Y × I) ⊕ FatWedge n (pointedSusp Y y)) :
    raw y a = raw y b ↔ (mappingConeSetoid (attach y)).r a b := by
  constructor
  · rcases a with ⟨a,t⟩ | w <;> rcases b with ⟨b,u⟩ | v <;> intro h
    · change R a t = R b u at h
      obtain rfl := radius h
      by_cases z : t = 0
      · subst t
        exact .inr (.inl ⟨a,b,rfl,rfl⟩)
      by_cases o : t = 1
      · subst t
        exact .inr (.inr (.inl ⟨a,b,rfl,rfl,Subtype.ext h⟩))
      obtain rfl := inside z o h
      exact .inl rfl
    · obtain ⟨rfl,rfl⟩ := edge y (a := a) (t := t) (w := v) h
      exact .inr (.inr (.inr (.inl ⟨a,rfl,rfl⟩)))
    · obtain ⟨rfl,rfl⟩ := edge y (a := b) (t := u) (w := w) h.symm
      exact .inr (.inr (.inr (.inr ⟨b,rfl,rfl⟩)))
    · have : w = v := Subtype.ext h
      subst v
      exact .inl rfl
  · rintro (rfl | ⟨a,b,rfl,rfl⟩ | ⟨a,b,rfl,rfl,h⟩ | ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩)
    · rfl
    · exact origin a b
    · exact congrArg Subtype.val h
    · rfl
    · rfl

def smashed (p : JoinSpace n Y × I) := smashQuot n (pointedSusp Y y) (R p.1 p.2)

lemma smashEq (p q : JoinSpace n Y × I) :
    smashed y p = smashed y q ↔ (suspSetoid (JoinSpace n Y)).r p q := by
  obtain ⟨a,t⟩ := p
  obtain ⟨b,u⟩ := q
  change Quotient.mk (smashSetoid n (pointedSusp Y y)) (R a t) = Quotient.mk _ (R b u) ↔ _
  refine Quotient.eq.trans ?_
  change R a t = R b u ∨ ((∃ i, R a t i = north y) ∧ (∃ i, R b u i = north y)) ↔
    (a,t) = (b,u) ∨ (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1)
  rw [boundary,boundary]
  constructor
  · rintro (h|h)
    · obtain rfl := radius h
      by_cases z : t = 0
      · exact .inr (.inl ⟨z,z⟩)
      by_cases o : t = 1
      · exact .inr (.inr ⟨o,o⟩)
      rw [inside z o h]
      exact .inl rfl
    · exact .inr (.inr h)
  · rintro (e|⟨rfl,rfl⟩|h)
    · cases e
      exact .inl rfl
    · exact .inl (origin a b)
    · exact .inr h

lemma first :
    (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (n : ℕ),
      1 ≤ n →
      ∃ (μ : JoinSpace n Y → FatWedge n (pointedSusp Y y₀)) (c₀ : JoinSpace n Y)
        (Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier))
        (Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀)),
        Continuous μ ∧
        (∀ w : FatWedge n (pointedSusp Y y₀),
          Φ (mappingConeIncl μ w) = fatWedgeIncl n (pointedSusp Y y₀) w) ∧
        (∀ z : MappingCone μ,
          Ψ (mappingConeCollapse μ c₀ z) = smashQuot n (pointedSusp Y y₀) (Φ z))) := by
  intro A _ _ _ a n hn
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : CompactSpace (JoinSpace n A) := joinCompact
  have : CompactSpace (Susp A) := inferInstanceAs (CompactSpace (Quotient (suspSetoid A)))
  have : T2Space (Susp A) := suspHaus
  have fw := fwClosed (n := n) a
  have : CompactSpace (FatWedge n (pointedSusp A a)) :=
    isCompact_iff_compactSpace.mp fw.isCompact
  have : T2Space (Quotient (smashSetoid n (pointedSusp A a))) := by
    have : T2Space (pointedSusp A a).carrier := suspHaus (Y := A)
    have : CompactSpace (pointedSusp A a).carrier := inferInstanceAs (CompactSpace (Susp A))
    apply haus
    exact isClosed_diagonal.union (fw.prod fw)
  have cs : Continuous (raw (n := n) a) :=
    continuous_sum_dom.mpr ⟨RC,continuous_subtype_val⟩
  have ss : Function.Surjective (raw (n := n) a) := by
    intro x
    obtain ⟨b,t,h⟩ := ontoR x
    exact ⟨.inl (b,t),h⟩
  obtain ⟨F,hF⟩ := descend _ _ cs ss (rawEq a)
  have cq : Continuous (fun p : JoinSpace n A × I =>
      Quotient.mk (smashSetoid n (pointedSusp A a)) (R p.1 p.2)) :=
    continuous_quotient_mk'.comp RC
  have sq : Function.Surjective (fun p : JoinSpace n A × I =>
      Quotient.mk (smashSetoid n (pointedSusp A a)) (R p.1 p.2)) := by
    intro z
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    obtain ⟨b,t,h⟩ := ontoR x
    exact ⟨(b,t),congrArg (Quotient.mk _) h⟩
  obtain ⟨G,hG⟩ := descend _ _ cq sq (smashEq a)
  obtain ⟨c,_,_⟩ := ontoR (n := n) (fun _ => north a)
  refine ⟨attach a,c,F,G,?_,fun w => hF (.inr w),?_⟩
  · have h : Continuous (fun b : JoinSpace n A => R b 1) :=
      RC.comp (continuous_id.prodMk continuous_const)
    exact h.subtype_mk _
  · intro z
    obtain ⟨p,rfl⟩ := Quotient.exists_rep z
    refine Eq.trans ?_ (congrArg (smashQuot n (pointedSusp A a)) (hF p).symm)
    rcases p with p|w
    · exact hG p
    · refine (hG (c,1)).trans ?_
      exact Quotient.sound (.inr ⟨(boundary a c 1).mpr rfl,w.property⟩)


def level : Susp Y → I :=
  Quotient.lift Prod.snd (by
    intro a b h
    rcases h with rfl | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rfl
    · exact ha.trans hb.symm
    · exact ha.trans hb.symm)

def patch (Y : Type) (v : I) : Set (Susp Y) := {z | level z ≠ v}

lemma op (v : I) : IsOpen (patch Y v) := by
  have hc : Continuous (level (Y := Y)) :=
    (isQuotientMap_quotient_mk' (s := suspSetoid Y)).continuous_iff.mpr continuous_snd
  exact (isClosed_eq hc (continuous_const (y := v))).isOpen_compl

include y in
lemma contract (v w : I) (hw : w = 0 ∨ w = 1)
    (ends : ∀ r : I, (r = 0 ∨ r = 1) → r ≠ v → r = w)
    (f : I → I → I) (hc : Continuous (fun p : I × I => f p.1 p.2))
    (start : ∀ r, f r 0 = r) (stop : ∀ r, f r 1 = w) (fixw : ∀ t, f w t = w) :
    ∃ (p : Susp Y) (H : patch Y v × I → Susp Y), Continuous H ∧
      (∀ u : patch Y v, H (u,0) = u.val) ∧ (∀ u : patch Y v, H (u,1) = p) := by
  let q : Y × I → Susp Y := Quotient.mk (suspSetoid Y)
  let g := fun (a : Y × I) (t : I) => q (a.1,f a.2 t)
  let H := fun p : patch Y v × I => g (Quotient.out p.1.val) p.2
  have pole (a b : Y) : q (a,w) = q (b,w) := by
    apply Quotient.sound
    rcases hw with h|h
    · exact .inr (.inl ⟨h,h⟩)
    · exact .inr (.inr ⟨h,h⟩)
  have agree (a b : Y × I) (t : I) (ha : a.2 ≠ v) (e : q a = q b) :
      g b t = g a t := by
    have aux (h : a.2 = 0 ∨ a.2 = 1) (d : a.2 = b.2) : g b t = g a t := by
      unfold g
      rw [← d,ends _ h ha,fixw]
      exact pole _ _
    rcases Quotient.exact e with rfl | ⟨h,k⟩ | ⟨h,k⟩
    · rfl
    · exact aux (.inl h) (h.trans k.symm)
    · exact aux (.inr h) (h.trans k.symm)
  refine ⟨q (y,w),H,?_,?_,?_⟩
  · have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
    apply (hq.restrictPreimage_isOpen (op v)).continuous_lift_prod_left
    have he : (fun p : (q ⁻¹' patch Y v) × I =>
        H ((patch Y v).restrictPreimage q p.1,p.2)) =
        fun p => g p.1.val p.2 := by
      funext p
      exact agree p.1.val _ _ p.1.property (Quotient.out_eq _).symm
    rw [he]
    exact hq.continuous.comp
      (continuous_fst.subtype_val.fst.prodMk
        (hc.comp (continuous_fst.subtype_val.snd.prodMk continuous_snd)))
  · intro u
    dsimp only [H,g]
    rw [start]
    exact Quotient.out_eq _
  · intro u
    dsimp only [H,g]
    rw [stop]
    exact pole _ _

include y in
lemma cat : HasLSCatLeOne (Susp Y) := by
  refine ⟨patch Y 1,patch Y 0,op _,op _,?_,?_,?_⟩
  · intro z
    by_cases h : level z = 1
    · exact .inr (show level z ≠ 0 by rw [h]; exact one_ne_zero)
    · exact .inl h
  · exact contract y 1 0 (.inl rfl) (fun _ h e => h.resolve_right e)
      (fun r t => r * σ t) (by fun_prop) (by simp) (by simp) (by simp)
  · exact contract y 0 1 (.inr rfl) (fun _ h e => h.resolve_left e)
      (fun r t => σ (σ r * σ t)) (by fun_prop) (by simp) (by simp) (by simp)


end
end OMA.Aux_mo_345233

open OMA.S_mo_345233 OMA.Aux_mo_345233 in
theorem OMA.solution : type_of% @OMA.S_mo_345233.main := by
  refine ⟨first, ?_, ?_, ?_⟩
  · intro C _ h
    exact cat (Classical.choice h)
  · intro n hn
    refine ⟨?_,?_,?_⟩
    · intro f g h
      funext k
      simp [cp2SmashCup,mul_assoc]
    · intro f g
      funext k
      simp [cp2SmashCup,mul_comm]
    · refine ⟨fun _ => 1, fun h => ?_⟩
      have hh := congrFun h (fun _ => 1)
      simp [cp2SmashCup] at hh
  · intro n _
    refine ⟨fun _ => Quotient.mk (suspSetoid Bool) (false,0),?_⟩
    rintro ⟨i,h⟩
    exact zero_ne_one (α := ↥unitInterval) (congrArg level h)

