import OMAStatements.S_mo_325876

open OMA.S_mo_325876 Set TopologicalSpace CategoryTheory Opposite
namespace OMA.P_mo_325876
universe u v
variable {X : Type u} [TopologicalSpace X] {θ : Ordinal.{v}}

lemma upper_sub {A : Type*} [CompleteLinearOrder A] [WellFoundedLT A]
    (f : X → A) (a : A) :
    {x | upperEnvelope f x ≤ a} = interior {x | f x ≤ a} := by
  ext x
  change (⨅ U : OpenAround x, ⨆ y : (U.1 : Set X), f y) ≤ a ↔ _
  constructor
  · intro h
    obtain ⟨U, hU⟩ := ciInf_mem (fun U : OpenAround x => ⨆ y : (U.1 : Set X), f y)
    rw [← hU] at h
    exact interior_maximal (fun y hy => (le_iSup (fun z : (U.1 : Set X) => f z) ⟨y, hy⟩).trans h) U.1.isOpen U.2
  · intro h
    let U : OpenAround x := ⟨⟨_, isOpen_interior⟩, h⟩
    apply (iInf_le _ U).trans
    apply iSup_le
    intro y
    exact interior_subset (s := {x | f x ≤ a}) y.2

lemma lower_sub {A : Type*} [CompleteLinearOrder A] [WellFoundedLT A]
    (f : X → A) (a : A) :
    {x | lowerEnvelope f x ≤ a} = closure {x | f x ≤ a} := by
  ext x
  change (⨆ U : OpenAround x, ⨅ y : (U.1 : Set X), f y) ≤ a ↔ _
  rw [iSup_le_iff, mem_closure_iff]
  constructor
  · intro h s hs hx
    let U : OpenAround x := ⟨⟨s, hs⟩, hx⟩
    letI : Nonempty (U.1 : Set X) := ⟨⟨x, U.2⟩⟩
    obtain ⟨y, hy⟩ := ciInf_mem (fun y : (U.1 : Set X) => f y)
    refine ⟨y, y.2, ?_⟩
    change f y ≤ a
    calc
      f y = (⨅ z : (U.1 : Set X), f z) := hy
      _ ≤ a := h U
  · intro h U
    obtain ⟨y, hy, hz⟩ := h U.1 U.1.isOpen U.2
    exact (iInf_le (fun z : (U.1 : Set X) => f z) ⟨y, hy⟩).trans (show f y ≤ a from hz)

lemma topcut (f : X → Values θ) (a : Values θ) :
    {x | asTop f x ≤ (↑a.val : WithTop Ordinal)} = cutoff f a := by
  ext x
  simp [asTop, asOrdinal, cutoff]

lemma detect (f : X → Values θ) (g : X → WithTop Ordinal.{v}) :
    g = asTop f ↔ ∀ a : Values θ, {x | g x ≤ (↑a.val : WithTop Ordinal)} = cutoff f a := by
  constructor
  · rintro rfl a
    exact topcut f a
  · intro h
    funext x
    have hx := Set.ext_iff.mp (h (f x)) x
    have hle : g x ≤ asTop f x := hx.mpr (by change f x ≤ f x; exact le_rfl)
    apply le_antisymm hle
    by_contra hn
    have hlt := lt_of_not_ge hn
    cases hg : g x with
    | top => simp [hg, asTop] at hlt
    | coe b =>
      have hb : b < (f x).val := by simpa [hg, asTop, asOrdinal] using hlt
      let a : Values θ := ⟨b, hb.trans (f x).2⟩
      have ha := (Set.ext_iff.mp (h a) x).mp (by change g x ≤ ↑b; rw [hg])
      exact (not_le_of_gt hb) ha

lemma continuous_cuts (f : X → Values θ) :
    Continuous f ↔ ∀ a, IsClopen (cutoff f a) := by
  constructor
  · intro h a
    have h' : Continuous (fun x => (f x).val) := continuous_subtype_val.comp h
    change IsClopen ((fun x => (f x).val) ⁻¹' Iic a.val)
    have ho : IsOpen (Iic a.val) := by rw [← Set.Iio_succ_eq_Iic]; exact isOpen_Iio
    exact ⟨isClosed_Iic.preimage h', ho.preimage h'⟩
  · intro h
    apply continuous_induced_rng.mpr
    apply OrderTopology.continuous_iff.mpr
    intro b
    change IsOpen ((fun x => (f x).val) ⁻¹' Ioi b) ∧ IsOpen ((fun x => (f x).val) ⁻¹' Iio b)
    constructor
    · by_cases hb : b < θ
      · have he : (fun x => (f x).val) ⁻¹' Ioi b = (cutoff f ⟨b, hb⟩)ᶜ := by
          ext x
          change b < (f x).val ↔ ¬ (f x).val ≤ b
          exact lt_iff_not_ge
        rw [he]
        exact (h ⟨b, hb⟩).1.isOpen_compl
      · have he : (fun x => (f x).val) ⁻¹' Ioi b = ∅ := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]
          exact not_lt_of_ge ((f x).2.le.trans (le_of_not_gt hb))
        rw [he]; exact isOpen_empty
    · have he : (fun x => (f x).val) ⁻¹' Iio b =
          ⋃ a : {a : Values θ // a.val < b}, cutoff f a.1 := by
        ext x
        simp only [mem_preimage, mem_Iio, mem_iUnion, cutoff, mem_setOf_eq]
        exact ⟨fun hx => ⟨⟨f x, hx⟩, le_rfl⟩, fun ⟨a, ha⟩ => lt_of_le_of_lt ha a.2⟩
      rw [he]; exact isOpen_iUnion fun a => (h a.1).2

def cond (k : Kind) (s : Set X) : Prop :=
  match k with
  | .upper => interior s = s
  | .normal => interior (closure s) = s
  | .continuous => IsClopen s

lemma source_iff (k : Kind) (f : X → Values θ) :
    sourceCondition k f ↔ ∀ a, cond k (cutoff f a) := by
  cases k
  · simp only [sourceCondition, isUpper, detect, upper_sub, topcut, cond]
  · simp only [sourceCondition, isNormal, detect, upper_sub, lower_sub, topcut, cond]
  · exact continuous_cuts f

lemma cond_open (k : Kind) (s : Set X) (h : cond k s) : IsOpen s := by
  cases k
  · exact h ▸ isOpen_interior
  · exact h ▸ isOpen_interior
  · exact h.2

lemma cond_preimage {Y : Type*} [TopologicalSpace Y] {g : Y → X}
    (hg : IsOpenMap g) (hc : Continuous g) (k : Kind) (s : Set X) (h : cond k s) :
    cond k (g ⁻¹' s) := by
  cases k
  · change interior (g ⁻¹' s) = _
    rw [← hg.preimage_interior_eq_interior_preimage hc, show interior s = s from h]
  · change interior (closure (g ⁻¹' s)) = _
    rw [← hg.preimage_closure_eq_closure_preimage hc, ← hg.preimage_interior_eq_interior_preimage hc, show interior (closure s) = s from h]
  · exact ⟨h.1.preimage hc, h.2.preimage hc⟩

lemma cond_local {T : TopCat.{u}} {U : Opens T} (s : Set U) (k : Kind)
    (h : ∀ x : U, ∃ (V : Opens T) (_ : x.1 ∈ V) (i : V ⟶ U),
      cond k (Set.inclusion i.le ⁻¹' s)) : cond k s := by
  have heq (F G : Set U) (hl : ∀ (V : Opens T) (i : V ⟶ U), cond k (Set.inclusion i.le ⁻¹' s) →
      Set.inclusion i.le ⁻¹' F = Set.inclusion i.le ⁻¹' G) : F = G := by
    ext x
    obtain ⟨V, hx, i, hi⟩ := h x
    exact Set.ext_iff.mp (hl V i hi) (⟨x.val, hx⟩ : V)
  cases k
  · apply heq
    intro V i hi
    rw [(Opens.isOpenEmbedding_of_le i.le).isOpenMap.preimage_interior_eq_interior_preimage (Opens.isOpenEmbedding_of_le i.le).continuous]
    exact hi
  · apply heq
    intro V i hi
    let e := Opens.isOpenEmbedding_of_le i.le
    rw [e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous, e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]
    exact hi
  · constructor
    · apply closure_eq_iff_isClosed.mp
      apply heq
      intro V i hi
      rw [(Opens.isOpenEmbedding_of_le i.le).isOpenMap.preimage_closure_eq_closure_preimage (Opens.isOpenEmbedding_of_le i.le).continuous]
      exact hi.1.closure_eq
    · apply interior_eq_iff_isOpen.mp
      apply heq
      intro V i hi
      rw [(Opens.isOpenEmbedding_of_le i.le).isOpenMap.preimage_interior_eq_interior_preimage (Opens.isOpenEmbedding_of_le i.le).continuous]
      exact hi.2.interior_eq

def localPred (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) :
    TopCat.LocalPredicate (fun _ : T => Values θ) where
  pred f := sourceCondition k f
  res i f h := (source_iff _ _).mpr fun a =>
    cond_preimage (Opens.isOpenEmbedding_of_le i.le).isOpenMap (Opens.isOpenEmbedding_of_le i.le).continuous _ _ ((source_iff _ _).mp h a)
  locality f h := (source_iff _ _).mpr fun a =>
    cond_local (cutoff f a) k fun x => by
      obtain ⟨V, hx, i, hi⟩ := h x
      exact ⟨V, hx, i, (source_iff _ _).mp hi a⟩

lemma internal_iff (k : Kind) (C : Cuts X θ) :
    internalCondition k C ↔ ∀ a, cond k (C.truth a : Set X) := by
  cases k
  · exact ⟨fun _ a => (C.truth a).isOpen.interior_eq, fun _ => trivial⟩
  · simp only [internalCondition, cond, ← Opens.coe_inj, Opens.coe_compl_eq_interior_compl, ← closure_compl, compl_compl]
  · change (∀ a, _) ↔ _
    apply forall_congr'
    intro a
    change _ = _ ↔ IsClopen _
    rw [← Opens.coe_inj, Opens.coe_sup, Opens.coe_compl_eq_interior_compl]
    constructor
    · intro h
      refine ⟨isOpen_compl_iff.mp ?_, (C.truth a).isOpen⟩
      apply interior_eq_iff_isOpen.mp
      apply subset_antisymm interior_subset
      intro x hx
      have hm : x ∈ (C.truth a : Set X) ∪ interior (C.truth a : Set X)ᶜ := by rw [h]; trivial
      exact hm.resolve_left hx
    · intro h
      rw [h.1.isOpen_compl.interior_eq]
      exact union_compl_self _

noncomputable def toCuts (k : Kind) (f : sourceSections X θ k) : Cuts X θ where
  truth a := ⟨cutoff f.1 a, cond_open k _ ((source_iff _ _).mp f.2 a)⟩
  monotone a b h x hx := le_trans hx h
  cover := by
    ext x
    exact ⟨fun _ => trivial, fun _ => Opens.mem_iSup.mpr ⟨f.1 x, by change f.1 x ≤ f.1 x; exact le_rfl⟩⟩

lemma exists_cut (C : Cuts X θ) (x : X) : ∃ a, x ∈ C.truth a := by
  apply Opens.mem_iSup.mp
  rw [C.cover]; trivial

noncomputable def fromCuts (C : Cuts X θ) (x : X) : Values θ :=
  WellFounded.min wellFounded_lt {a | x ∈ C.truth a} (exists_cut C x)

lemma fromCuts_spec (C : Cuts X θ) (x : X) (a : Values θ) :
    fromCuts C x ≤ a ↔ x ∈ C.truth a := by
  constructor
  · intro h
    apply C.monotone h
    exact WellFounded.min_mem (α := Values θ) wellFounded_lt {a | x ∈ C.truth a} (exists_cut C x)
  · intro h
    exact WellFounded.min_le (β := Values θ) wellFounded_lt (s := {a | x ∈ C.truth a}) h

noncomputable def viewEquiv (k : Kind) : sourceSections X θ k ≃ truthSections X θ k where
  toFun f := ⟨toCuts k f, (internal_iff _ _).mpr ((source_iff _ _).mp f.2)⟩
  invFun C := ⟨fromCuts C.1, (source_iff _ _).mpr fun a => by
    convert (internal_iff _ _).mp C.2 a using 1
    ext x; exact fromCuts_spec C.1 x a⟩
  left_inv f := by
    apply Subtype.ext; funext x
    apply le_antisymm
    · exact (fromCuts_spec (toCuts k f) x (f.1 x)).mpr (by change f.1 x ≤ f.1 x; exact le_rfl)
    · exact (fromCuts_spec (toCuts k f) x _).mp le_rfl
  right_inv C := by
    apply Subtype.ext
    let f : sourceSections X θ k := ⟨fromCuts C.1, (source_iff _ _).mpr fun a => by
      convert (internal_iff _ _).mp C.2 a using 1
      ext x; exact fromCuts_spec C.1 x a⟩
    change toCuts k f = C.1
    have ht : (toCuts k f).truth = C.1.truth := by
      funext a
      apply Opens.ext
      ext x
      exact fromCuts_spec _ x a
    generalize toCuts k f = D at ht ⊢
    cases D
    cases C with
    | mk C h =>
      cases C
      simp only at ht
      cases ht
      rfl

end OMA.P_mo_325876

open OMA.P_mo_325876
theorem OMA.solution : type_of% @OMA.S_mo_325876.main := by
  intro T θ k
  let L := localPred T θ k
  refine ⟨(TopCat.subsheafToTypes L).presheaf, L, fun _ _ => Iff.rfl, Iso.refl _, fun U => viewEquiv k, ?_, ?_, ?_⟩
  · intro U V i c
    congr
  · intro U c a
    rfl
  · intro U c d
    constructor
    · exact ⟨fun h a x hx => (h x).trans hx, fun h x => h _ (show x ∈ (toCuts k d).truth (d.1 x) from by change d.1 x ≤ d.1 x; exact le_rfl)⟩
    · constructor
      · intro h a x hx
        exact Opens.mem_iSup.mpr ⟨⟨c.1 x, (h x).trans_le hx⟩, by change c.1 x ≤ c.1 x; exact le_rfl⟩
      · intro h x
        obtain ⟨b, hb⟩ := Opens.mem_iSup.mp (h (d.1 x) (show x ∈ (toCuts k d).truth (d.1 x) from by change d.1 x ≤ d.1 x; exact le_rfl))
        exact lt_of_le_of_lt hb b.2
