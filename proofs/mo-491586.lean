-- sprint: S142
-- model: gpt-6.2-sol
-- Sprint work on the exact frozen mo-491586 statement.
-- Compression and the bounded case are adapted from factory attempts
-- ced8c92e57444478adbf800b39ef02b8 and 8a1d455838c54e539349a8ba25210dec.
-- The thin-ladder argument follows the approachability construction in
-- James Cummings, Notes on Singular Cardinal Combinatorics, Sections 9-11.
import OMAStatements.S_mo_491586

open Cardinal Ordinal OMA.S_mo_491586

namespace Silver491586

universe u v


def Good (δ μ : Cardinal.{u}) :=
  {a : μ.ord.ToType // a.toOrd.val.card.ord = a.toOrd.val ∧
    δ < a.toOrd.val.card ∧ Order.cof (SmallSubsets δ a.toOrd.val.card) ≤ Order.succ a.toOrd.val.card}

noncomputable def Good.card {δ μ : Cardinal.{u}} (γ : Good δ μ) := γ.val.toOrd.val.card

theorem Good.lt {δ μ : Cardinal.{u}} (γ : Good δ μ) : γ.card < μ :=
  ord_lt_ord.mp (γ.prop.1.symm ▸ γ.val.toOrd.prop)

theorem exists_good_above {μ δ : Cardinal.{u}}
    (hs : IsStationary {α : Set.Iio μ.ord | ∃ γ : Cardinal.{u},
      γ.ord = α.val ∧ δ < γ ∧ Order.cof (SmallSubsets δ γ) ≤ Order.succ γ})
    (x : μ.ord.ToType) : ∃ γ : Good δ μ, x.toOrd.val ≤ γ.card.ord := by
  have club : IsClub (Set.Ici x.toOrd) := by
    constructor
    · intro d hd hn _ a ha
      obtain ⟨y, hy⟩ := hn
      exact (hd hy).trans (ha.1 hy)
    · intro y
      exact ⟨max y x.toOrd, (show x.toOrd ≤ max y x.toOrd from le_max_right _ _), le_max_left _ _⟩
  obtain ⟨α, ⟨γ, hγ, hd, hc⟩, hα⟩ := hs club
  have he : α.val.card = γ := by rw [← hγ, card_ord]
  refine ⟨⟨Ordinal.ToType.mk α, ?_⟩, ?_⟩
  · have hk : (Ordinal.ToType.mk α).toOrd = α := Ordinal.ToType.mk.symm_apply_apply α
    change (Ordinal.ToType.mk α).toOrd.val.card.ord = (Ordinal.ToType.mk α).toOrd.val ∧
      δ < (Ordinal.ToType.mk α).toOrd.val.card ∧
      Order.cof (SmallSubsets δ (Ordinal.ToType.mk α).toOrd.val.card) ≤
        Order.succ (Ordinal.ToType.mk α).toOrd.val.card
    rw [hk, he]
    exact ⟨hγ, hd, hc⟩
  · change x.toOrd.val ≤ (Ordinal.ToType.mk.symm (Ordinal.ToType.mk α)).val.card.ord
    rw [OrderIso.symm_apply_apply, he, hγ]
    exact hα

noncomputable def includeOrd {μ γ : Cardinal.{u}} (h : γ ≤ μ) : γ.ord.ToType ↪ μ.ord.ToType :=
  (Ordinal.ToType.mk.symm.toEquiv.toEmbedding.trans
    (Set.embeddingOfSubset _ _ (Set.Iio_subset_Iio (ord_le_ord.mpr h)))).trans
      Ordinal.ToType.mk.toEquiv.toEmbedding

theorem includeOrd_apply {μ γ : Cardinal.{u}} (h : γ ≤ μ) (x : γ.ord.ToType) :
    (includeOrd h x).toOrd.val = x.toOrd.val := by
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val = _
  rw [OrderIso.symm_apply_apply]
  rfl

theorem includeOrd_exists {μ γ : Cardinal.{u}} (h : γ ≤ μ) (x : μ.ord.ToType)
    (hx : x.toOrd.val < γ.ord) : ∃ y, includeOrd h y = x := by
  refine ⟨Ordinal.ToType.mk ⟨x.toOrd.val, hx⟩, ?_⟩
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  rw [includeOrd_apply]
  exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨x.toOrd.val, hx⟩)

theorem bounded {μ δ : Cardinal.{u}} (hμ : μ.IsSingular) (hδ : δ ≤ μ.ord.cof)
    (hs : IsStationary {α : Set.Iio μ.ord | ∃ γ : Cardinal.{u},
      γ.ord = α.val ∧ δ < γ ∧ Order.cof (SmallSubsets δ γ) ≤ Order.succ γ}) :
    Order.cof (SmallSubsets δ μ) ≤ μ := by
  classical
  choose D hD hDc using fun γ : Good δ μ => Order.exists_cof_eq (SmallSubsets δ γ.card)
  let F : ((γ : Good δ μ) × D γ) → SmallSubsets δ μ := fun ⟨γ, b⟩ =>
    ⟨includeOrd γ.lt.le '' b.val.val, mk_image_le.trans_lt b.val.prop⟩
  apply (Order.cof_le (s := Set.range F) ?_).trans
  · apply mk_range_le.trans
    rw [mk_sigma]
    apply (sum_le_lift_mk_mul_iSup _).trans
    rw [Cardinal.lift_id]
    have hG : #(Good δ μ) ≤ μ := by
      exact (mk_le_of_injective (f := fun q : Good δ μ => q.val)
        Subtype.val_injective).trans_eq (mk_ord_toType μ)
    have hF : (⨆ i : Good δ μ, #(D i)) ≤ μ := by
      apply ciSup_le'
      intro i
      rw [hDc]
      exact i.prop.2.2.trans (Order.succ_le_of_lt i.lt)
    exact (mul_le_mul' hG hF).trans_eq (mul_eq_self hμ.aleph0_le)
  intro a
  have hna : ¬ IsCofinal a.val := by
    intro h
    have hl := Order.cof_le h
    rw [cof_toType] at hl
    exact (a.prop.trans_le hδ).not_ge hl
  obtain ⟨x, hx⟩ : ∃ x : μ.ord.ToType, ∀ y ∈ a.val, y < x := by
    simpa [IsCofinal, not_le] using hna
  obtain ⟨γ, hγ⟩ := exists_good_above hs x
  let e := includeOrd γ.lt.le
  have hc : #(e ⁻¹' a.val : Set γ.card.ord.ToType) ≤ #a.val := by
    exact mk_le_of_injective (f := fun z : (e ⁻¹' a.val : Set γ.card.ord.ToType) =>
      (⟨e z.val, z.prop⟩ : a.val)) (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  let a' : SmallSubsets δ γ.card := ⟨e ⁻¹' a.val, hc.trans_lt a.prop⟩
  obtain ⟨b, hb, hab⟩ := hD γ a'
  refine ⟨F ⟨γ, ⟨b, hb⟩⟩, ⟨⟨γ, ⟨b, hb⟩⟩, rfl⟩, ?_⟩
  intro y hy
  have hyx : y.toOrd.val < x.toOrd.val := Ordinal.ToType.mk.symm.strictMono (hx y hy)
  obtain ⟨z, hz⟩ := includeOrd_exists γ.lt.le y (hyx.trans_le hγ)
  exact ⟨z, hab (show e z ∈ a.val from hz.symm ▸ hy), hz⟩

theorem union_small {δ : Cardinal.{u}} (hδ : δ.IsRegular) (hδ0 : ℵ₀ < δ) {ι X : Type u}
    (hi : #ι < δ) (A : ι → Set X) (hA : ∀ i, #(A i) < δ) : #(⋃ i, A i) < δ := by
  have hs : (⨆ i, #(A i)) < δ :=
    Cardinal.iSup_lt_of_lt_cof_ord (hδ.cof_ord.symm ▸ hi) hA
  let c := max ℵ₀ (max #ι (⨆ i, #(A i)))
  have hm : c < δ := max_lt hδ0 (max_lt hi hs)
  have h₁ : #ι ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (⨆ i, #(A i)) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  exact (mk_iUnion_le A).trans_lt ((mul_le_mul' h₁ h₂).trans_lt
    ((mul_eq_self (le_max_left _ _)).trans_lt hm))

theorem cover_on_type {δ γ : Cardinal.{u}} (hc : Order.cof (SmallSubsets δ γ) ≤ Order.succ γ)
    {X : Type u} (hX : #X ≤ γ) : ∃ D : Set {a : Set X // #a < δ},
      IsCofinal D ∧ #D ≤ Order.succ γ := by
  classical
  rw [← mk_ord_toType γ] at hX
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hX
  obtain ⟨D, hD, hDc⟩ := Order.exists_cof_eq (SmallSubsets δ γ)
  have hp (s : Set γ.ord.ToType) : #(e ⁻¹' s) ≤ #s :=
    mk_le_of_injective (f := fun z : e ⁻¹' s => (⟨e z.val, z.prop⟩ : s))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  let F : D → {a : Set X // #a < δ} := fun a =>
    ⟨e ⁻¹' a.val.val, (hp _).trans_lt a.val.prop⟩
  refine ⟨Set.range F, ?_, mk_range_le.trans (hDc.trans_le hc)⟩
  intro a
  let a' : SmallSubsets δ γ := ⟨e '' a.val, mk_image_le.trans_lt a.prop⟩
  obtain ⟨b, hb, hab⟩ := hD a'
  refine ⟨F ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, ?_⟩
  intro x hx
  exact hab ⟨x, hx, rfl⟩

abbrev Z (μ : Cardinal.{u}) := μ.ord.ToType

theorem point_lt {μ : Cardinal.{u}} {x y : Z μ} : x.toOrd.val < y.toOrd.val ↔ x < y :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem point_le {μ : Cardinal.{u}} {x y : Z μ} : x.toOrd.val ≤ y.toOrd.val ↔ x ≤ y :=
  Ordinal.ToType.mk.symm.le_iff_le

theorem cof_nonmax {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof) : NoMaxOrder (Z μ) := by
  constructor
  intro x
  by_contra! hmax
  have hc : IsCofinal ({x} : Set (Z μ)) := fun y => ⟨x, rfl, hmax y⟩
  have hh := Order.cof_le hc
  rw [cof_toType, mk_singleton] at hh
  exact (h.trans_le hh).not_ge one_le_aleph0

theorem ord_lub {μ : Cardinal.{u}} {ι : Type v} [Small.{u} ι] (f : ι → Z μ)
    (h : (⨆ i, (f i).toOrd.val) < μ.ord) :
    IsLUB (Set.range f) (Ordinal.ToType.mk ⟨⨆ i, (f i).toOrd.val, h⟩) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change (f i).toOrd ≤ Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup (fun i => (f i).toOrd.val) i
  · intro b hb
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    change Ordinal.ToType.mk.symm (Ordinal.ToType.mk _) ≤ b.toOrd
    rw [OrderIso.symm_apply_apply]
    apply Ordinal.iSup_le
    intro i
    exact Ordinal.ToType.mk.symm.monotone (hb ⟨i, rfl⟩)

theorem club_closure {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof)
    (F : Z μ → Z μ) (hF : Monotone F) : IsClub {x | ∀ y < x, F y ≤ x} := by
  classical
  let := cof_nonmax h
  constructor
  · intro d hd hn _ x hx y hy
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ d, y < z := by
      by_contra! hh
      exact hy.not_ge (hx.2 hh)
    exact (hd hz y hyz).trans (hx.1 hz)
  · intro x
    let step (y : Z μ) := Classical.choose (exists_gt (max y (F y)))
    have hstep (y : Z μ) : max y (F y) < step y := Classical.choose_spec (exists_gt _)
    let f (n : ULift.{u} ℕ) : Z μ := Nat.rec x (fun _ y => step y) n.down
    have hlt : (⨆ i, (f i).toOrd.val) < μ.ord :=
      Ordinal.iSup_lt_of_lt_cof (a := μ.ord) (α := ULift.{u} ℕ) (by simpa using h) (fun i => (f i).toOrd.prop)
    let b := Ordinal.ToType.mk ⟨⨆ i, (f i).toOrd.val, hlt⟩
    have hb : IsLUB (Set.range f) b := ord_lub f hlt
    refine ⟨b, ?_, hb.1 (show f ⟨0⟩ ∈ Set.range f from ⟨⟨0⟩, rfl⟩)⟩
    intro y hy
    obtain ⟨n, hn⟩ : ∃ n, y < f n := by
      by_contra! hh
      exact hy.not_ge (hb.2 (by rintro _ ⟨n, rfl⟩; exact hh n))
    exact (hF hn.le).trans ((le_max_right _ _ |>.trans (hstep (f n)).le).trans
      (hb.1 (show f ⟨n.down+1⟩ ∈ Set.range f from ⟨⟨n.down+1⟩, rfl⟩)))

theorem small_club {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof) :
    ∃ C : Set (Z μ), IsClub C ∧ #C ≤ μ.ord.cof := by
  classical
  let := cof_nonmax h
  obtain ⟨K, hK, hKc⟩ := Order.exists_cof_eq (Z μ)
  have hne (x : Z μ) : (K ∩ Set.Ioi x).Nonempty := by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨z, hz, hzy⟩ := hK y
    exact ⟨z, hz, hy.trans_le hzy⟩
  have hleast (x : Z μ) : ∃ y, IsLeast (K ∩ Set.Ioi x) y := by
    obtain ⟨y, hy, hm⟩ := wellFounded_lt.has_min _ (hne x)
    exact ⟨y, hy, fun z hz => le_of_not_gt (hm z hz)⟩
  choose F hF using hleast
  have hm : Monotone F := fun _ _ hxy => (hF _).2 ⟨(hF _).1.1, hxy.trans_lt (hF _).1.2⟩
  let C : Set (Z μ) := {x | ∀ y < x, F y ≤ x}
  refine ⟨C, club_closure h F hm, ?_⟩
  rw [← cof_toType, ← hKc]
  apply mk_le_of_injective (f := fun x : C => (⟨F x.val, (hF _).1.1⟩ : K))
  apply StrictMono.injective
  intro x y hxy
  exact (y.prop x.val hxy).trans_lt (hF y.val).1.2

theorem regress_bound {μ : Cardinal.{u}} (h : ℵ₀ < μ.ord.cof) {S : Set (Z μ)}
    (hS : IsStationary S) (r : S → Z μ) (hr : ∀ x, r x < x.val) :
    ∃ b : Z μ, IsCofinal {x : Z μ | ∃ hx : x ∈ S, r ⟨x, hx⟩ ≤ b} := by
  classical
  by_contra! hbad
  have hb (b : Z μ) : ∃ y : Z μ, ∀ x : S, r x ≤ b → x.val < y := by
    obtain ⟨y, hy⟩ : ∃ y : Z μ, ∀ x ∈ {x : Z μ | ∃ hx : x ∈ S, r ⟨x, hx⟩ ≤ b}, x < y := by
      simpa [IsCofinal, not_le] using hbad b
    exact ⟨y, fun x hx => hy x.val ⟨x.prop, hx⟩⟩
  let f (b : Z μ) := ⨆ x : {x : S // r x ≤ b}, x.val.val.toOrd.val
  have hf (b : Z μ) : f b < μ.ord := by
    obtain ⟨y, hy⟩ := hb b
    refine (show f b ≤ y.toOrd.val from Ordinal.iSup_le (fun x => ?_)).trans_lt
      (show y.toOrd.val < μ.ord from y.toOrd.prop)
    exact (Ordinal.ToType.mk.symm.strictMono (hy x.val x.prop)).le
  let F (b : Z μ) : Z μ := Ordinal.ToType.mk ⟨f b, hf b⟩
  have hF (b : Z μ) : IsLUB (Set.range (fun x : {x : S // r x ≤ b} => x.val.val)) (F b) :=
    ord_lub _ (hf b)
  have hm : Monotone F := by
    intro a b hab
    apply (hF a).2
    rintro _ ⟨x, rfl⟩
    exact (hF b).1 ⟨⟨x.val, x.prop.trans hab⟩, rfl⟩
  let := cof_nonmax h
  let step (b : Z μ) := Order.succ b
  have hsm : Monotone step := Order.succ_mono
  obtain ⟨x, hx, hc⟩ := hS (club_closure h (step ∘ F) (hsm.comp hm))
  have hxlt := hr ⟨x, hx⟩
  have hle : step (F (r ⟨x, hx⟩)) ≤ x := hc _ hxlt
  have hxe : x ≤ F (r ⟨x, hx⟩) := (hF _).1 ⟨⟨⟨x, hx⟩, le_rfl⟩, rfl⟩
  exact (Order.lt_succ _).not_ge (hle.trans hxe)

theorem family_le {μ δ : Cardinal.{u}} (hμ : μ.IsSingular) (D : Good δ μ → Type u)
    (hD : ∀ γ, #(D γ) ≤ μ) : #((γ : Good δ μ) × D γ) ≤ μ := by
  rw [mk_sigma]
  apply (sum_le_lift_mk_mul_iSup _).trans
  rw [Cardinal.lift_id]
  have hG : #(Good δ μ) ≤ μ := by
    exact (mk_le_of_injective (f := fun q : Good δ μ => q.val)
      Subtype.val_injective).trans_eq (mk_ord_toType μ)
  have hF : (⨆ i : Good δ μ, #(D i)) ≤ μ := ciSup_le' hD
  exact (mul_le_mul' hG hF).trans_eq (mul_eq_self hμ.aleph0_le)

theorem compress {μ δ : Cardinal.{u}} (hμ : μ.IsSingular) (hω : ℵ₀ < μ.ord.cof)
    (hκ : μ.ord.cof < δ) (hδ : δ.IsRegular)
    (hs : IsStationary {α : Set.Iio μ.ord | ∃ γ : Cardinal.{u},
      γ.ord = α.val ∧ δ < γ ∧ Order.cof (SmallSubsets δ γ) ≤ Order.succ γ})
    (S : Set (Z μ)) (hSc : #S ≤ μ.ord.cof) (code : S → Z μ → SmallSubsets δ μ) :
    ∃ B : Set (SmallSubsets δ μ), #B ≤ μ ∧ ∀ (a : SmallSubsets δ μ)
      (R : Set S), IsStationary {x : Z μ | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ R} →
      ∀ r : R → Z μ, (∀ x, r x < x.val.val) →
      (∀ (x : R) (y : Z μ), y < x.val.val → y ∈ a.val → y ∈ (code x.val (r x)).val) →
      ∃ b ∈ B, a ≤ b := by
  classical
  let X (γ : Good δ μ) := S × γ.card.ord.ToType
  have hX (γ : Good δ μ) : #(X γ) ≤ γ.card := by
    change #(S × γ.card.ord.ToType) ≤ γ.card
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    have h := hSc.trans (hκ.trans γ.prop.2.1).le
    exact (mul_le_mul' h (le_refl γ.card)).trans_eq (mul_eq_self (hδ.aleph0_le.trans γ.prop.2.1.le))
  choose D hD hDc using fun γ : Good δ μ => cover_on_type γ.prop.2.2 (hX γ)
  let U (γ : Good δ μ) (b : D γ) (x : b.val.val) : Set (Z μ) :=
    (code x.val.1 (includeOrd γ.lt.le x.val.2)).val
  let F : ((γ : Good δ μ) × D γ) → SmallSubsets δ μ := fun ⟨γ, b⟩ =>
    ⟨⋃ x, U γ b x, union_small hδ (hω.trans hκ) b.val.prop _ (fun x =>
      (code x.val.1 (includeOrd γ.lt.le x.val.2)).prop)⟩
  refine ⟨Set.range F, mk_range_le.trans (family_le hμ _ (fun γ =>
    (hDc γ).trans (Order.succ_le_of_lt γ.lt))), ?_⟩
  intro a R hR r hr hcover
  let T : Set (Z μ) := {x : Z μ | ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ R}
  let toR (x : T) : R := ⟨⟨x.val, x.prop.choose⟩, x.prop.choose_spec⟩
  obtain ⟨c, hc⟩ := regress_bound hω hR (fun x : T => r (toR x)) (fun x => hr (toR x))
  obtain ⟨z, hz⟩ := (cof_nonmax hω).exists_gt c
  obtain ⟨γ, hγ⟩ := exists_good_above hs z
  have hrange (x : R) (hx : r x ≤ c) : ∃ t, includeOrd γ.lt.le t = r x := by
    apply includeOrd_exists
    exact (point_le.mpr hx).trans_lt ((point_lt.mpr hz).trans_le hγ)
  let P := {x : R // r x ≤ c}
  let e (x : P) := Classical.choose (hrange x.val x.prop)
  let G (x : P) : X γ := ⟨x.val.val, e x⟩
  have hcP : #P ≤ #S := by
    apply mk_le_of_injective (f := fun x : P => x.val.val)
    intro x y he
    exact Subtype.ext (Subtype.ext he)
  let q : {a : Set (X γ) // #a < δ} := ⟨Set.range G, mk_range_le.trans_lt (hcP.trans_lt (hSc.trans_lt hκ))⟩
  obtain ⟨b, hb, hqb⟩ := hD γ q
  refine ⟨F ⟨γ, ⟨b, hb⟩⟩, ⟨⟨γ, ⟨b, hb⟩⟩, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨v, hv⟩ := (cof_nonmax hω).exists_gt y
  obtain ⟨w, ⟨hwT, hwc⟩, hvw⟩ := hc v
  let x : P := ⟨toR ⟨w, hwT⟩, hwc⟩
  let t : b.val := ⟨G x, hqb (show G x ∈ Set.range G from ⟨x, rfl⟩)⟩
  apply Set.mem_iUnion.mpr
  refine ⟨t, ?_⟩
  change y ∈ (code x.val.val (includeOrd γ.lt.le (e x))).val
  rw [Classical.choose_spec (hrange x.val x.prop)]
  exact hcover x.val y (hv.trans_le hvw) hy

theorem stationarity_transfer {μ : Cardinal.{u}} {S : Set (Z μ)}
    (h : IsStationary (Ordinal.ToType.mk ⁻¹' S : Set (Set.Iio μ.ord))) : IsStationary S := by
  intro T hT
  let e : Set.Iio μ.ord ≃o Z μ := Ordinal.ToType.mk
  have hpre : IsClub (e ⁻¹' T) := by
    constructor
    · intro d hd hn _ a ha
      apply hT.isLUB_mem (t := e '' d)
      · rintro _ ⟨x, hx, rfl⟩
        exact hd hx
      · exact hn.image _
      · constructor
        · rintro _ ⟨x, hx, rfl⟩
          exact e.monotone (ha.1 hx)
        · intro b hb
          have hle : a ≤ e.symm b := ha.2 (fun x hx => e.le_iff_le.mp (by simpa using hb ⟨x, hx, rfl⟩))
          simpa using e.monotone hle
    · intro a
      obtain ⟨b, hb, hab⟩ := hT.isCofinal (e a)
      exact ⟨e.symm b, by simpa using hb, by simpa using e.symm.monotone hab⟩
  obtain ⟨a, ha, ha'⟩ := h hpre
  exact ⟨e a, ha, ha'⟩

theorem interval_code {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (t : (Order.succ c).ord.ToType) : Nonempty ((Set.Iic t : Set (Order.succ c).ord.ToType) ↪ c.ord.ToType) := by
  apply (Cardinal.le_def _ _).mp
  have h : t.toOrd.val.card ≤ c := (Order.lt_succ_iff).mp (Cardinal.lt_ord.mp t.toOrd.prop)
  calc
    #(Set.Iic t : Set (Order.succ c).ord.ToType) ≤ #(Order.succ t.toOrd.val).ToType := by
      let f (z : Set.Iic t) : (Order.succ t.toOrd.val).ToType := Ordinal.ToType.mk
        ⟨z.val.toOrd.val, (point_le.mpr z.prop).trans_lt (Order.lt_succ _)⟩
      apply mk_le_of_injective (f := f)
      intro a b hab
      apply Subtype.ext
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      have h := congrArg (fun z : (Order.succ t.toOrd.val).ToType => z.toOrd.val) hab
      simpa only [f, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using h
    _ ≤ #c.ord.ToType := by
      rw [mk_toType, mk_ord_toType]
      change (t.toOrd.val + 1).card ≤ c
      rw [card_add_one]
      exact Cardinal.add_le_of_le hc h (one_le_aleph0.trans hc)

def Sparse {μ δ : Cardinal.{u}} (A : (Order.succ μ).ord.ToType → SmallSubsets δ μ) : Prop :=
  ∀ b : SmallSubsets δ μ, #({i | A i ≤ b} : Set (Order.succ μ).ord.ToType) ≤ μ


/-- Large coordinate ranges on every successor-sized subfamily suffice for
sparsity of the graphs. This does not require the functions to be a scale. -/
theorem sparse_of_large_coordinate_ranges {μ δ : Cardinal.{u}} {J : Type u}
    (hJ : #J < δ) (X : J → Type u) (hsize : #(Σ j, X j) ≤ μ)
    (F : Z (Order.succ μ) → (j : J) → X j)
    (hlarge : ∀ s : Set (Z (Order.succ μ)), μ < #s →
      ∃ j, δ ≤ #(Set.range (fun i : s => F i.val j))) :
    ∃ A : Z (Order.succ μ) → SmallSubsets δ μ, Sparse A := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def (Σ j, X j) (Z μ)).mp (hsize.trans_eq (mk_ord_toType μ).symm)
  let A (i : Z (Order.succ μ)) : SmallSubsets δ μ :=
    ⟨Set.range (fun j => e ⟨j, F i j⟩), mk_range_le.trans_lt hJ⟩
  refine ⟨A, fun b => ?_⟩
  by_contra! h
  let s : Set (Z (Order.succ μ)) := {i | A i ≤ b}
  obtain ⟨j, hj⟩ := hlarge s h
  have he (v : Set.range fun i : s => F i.val j) : e ⟨j, v.val⟩ ∈ b.val := by
    obtain ⟨i, hi⟩ := v.prop
    rw [← hi]
    exact i.prop ⟨j, rfl⟩
  have hle : #(Set.range fun i : s => F i.val j) ≤ #b.val := by
    apply mk_le_of_injective (f := fun v => (⟨e ⟨j, v.val⟩, he v⟩ : b.val))
    intro u v huv
    have hs := e.injective (congrArg Subtype.val huv)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj hs).2)
  exact (hj.trans hle).not_gt b.prop

/-- At a good point with a cofinal pointwise increasing subsequence, any other
cofinal subsequence has a large pointwise range after passing to one tail. -/
theorem large_column_of_interleaving {δ : Cardinal.{u}} (hd : δ.IsRegular)
    {J : Type u} [LinearOrder J] (hJ : #J < δ)
    {T : Type u} [LinearOrder T] {X : J → Type u} [∀ j, LinearOrder (X j)]
    (F : T → (j : J) → X j)
    (hi : ∀ a b, a < b → ∃ j₀, ∀ j ≥ j₀, F a j < F b j)
    (s : Set T) (E : Z δ → T) (hE : StrictMono E)
    (hbetween : ∀ i, ∃ t ∈ s, E i < t ∧ ∃ k, t < E k)
    (j₀ : J) (hmono : ∀ j ≥ j₀, StrictMono fun i => F (E i) j) :
    ∃ j, δ ≤ #(Set.range (fun t : s => F t.val j)) := by
  classical
  choose t ht hl k hk using hbetween
  choose l hL using fun i => hi (E i) (t i) (hl i)
  choose r hR using fun i => hi (t i) (E (k i)) (hk i)
  let cutoff : Z δ → J := fun i => max j₀ (max (l i) (r i))
  have hfiber : ∃ j, δ ≤ #({i : Z δ | cutoff i = j} : Set (Z δ)) := by
    by_contra! h
    let fib (j : J) := {i : Z δ | cutoff i = j}
    have hUnion : (⋃ j, fib j) = Set.univ :=
      Set.eq_univ_of_forall (fun i => Set.mem_iUnion.mpr ⟨cutoff i, rfl⟩)
    have hlt : #(⋃ j, fib j) < δ := by
      calc
        #(⋃ j, fib j) ≤ #J * ⨆ j, #(fib j) := mk_iUnion_le _
        _ < δ := mul_lt_of_lt hd.aleph0_le hJ
          (Cardinal.iSup_lt_of_lt_cof_ord (hd.cof_ord.symm ▸ hJ) h)
    rw [hUnion, mk_univ, mk_ord_toType] at hlt
    exact hlt.false
  obtain ⟨j, hj⟩ := hfiber
  let S : Set (Z δ) := {i | cutoff i = j}
  have hcofinal (a : Z δ) : ∃ i ∈ S, a < i := by
    by_contra! hn
    have hs : S ⊆ Set.Iic a := fun x hx => hn x hx
    have hI : #(Set.Iic a) < δ := by
      simpa only [mk_ord_toType] using
        (mk_Iic_lt a (by simp) (by simpa using hd.aleph0_le))
    exact (hj.trans (mk_le_mk_of_subset hs)).not_gt hI
  -- Extract disjoint ordinal intervals indexed by the regular cardinal.
  have hiSup (i : Z δ) (g : Set.Iio i → Z δ) : ∃ a : Z δ, ∀ z, g z < a := by
    have hcard : #(Set.Iio i) < δ := by
      simpa only [mk_ord_toType] using
        (mk_Iio_lt i (by simp [mk_ord_toType]))
    have hnc : ¬ IsCofinal (Set.range g) := by
      intro h
      exact (mk_range_le.trans_lt hcard).not_ge (by
        simpa [cof_toType, hd.cof_ord] using Order.cof_le h)
    obtain ⟨a, ha⟩ : ∃ a : Z δ, ∀ b ∈ Set.range g, b < a := by
      by_contra! hn
      exact hnc (fun a => hn a)
    exact ⟨a, fun z => ha _ ⟨z, rfl⟩⟩
  let step (i : Z δ) (g : ∀ a < i, S) : S :=
    let a := (hiSup i (fun z => k (g z.val z.prop).val)).choose
    let z := hcofinal a
    ⟨z.choose, z.choose_spec.1⟩
  let idx : Z δ → S := WellFounded.fix (inferInstance : WellFoundedLT (Z δ)).wf step
  have hidx (a b : Z δ) (hab : a < b) : k (idx a).val < (idx b).val := by
    conv_rhs => rw [show idx b = step b (fun x _ => idx x) from WellFounded.fix_eq _ _ _]
    change _ < (hcofinal _).choose
    exact ((hiSup b (fun z => k (idx z.val).val)).choose_spec ⟨a, hab⟩).trans
      (hcofinal _).choose_spec.2
  have hcomparison (a b : Z δ) (hab : a < b) : F (t (idx a).val) j < F (t (idx b).val) j := by
    have ha : cutoff (idx a).val = j := (idx a).prop
    have hb : cutoff (idx b).val = j := (idx b).prop
    have hj₀ : j₀ ≤ j := ha ▸ le_max_left _ _
    have hjr : r (idx a).val ≤ j := ha ▸ (le_max_right _ _).trans (le_max_right _ _)
    have hjl : l (idx b).val ≤ j := hb ▸ (le_max_left _ _).trans (le_max_right _ _)
    exact (hR _ j hjr).trans ((hmono j hj₀ (hidx a b hab)).trans (hL _ j hjl))
  refine ⟨j, ?_⟩
  rw [← mk_ord_toType δ]
  apply mk_le_of_injective (f := fun a =>
    (⟨F (t (idx a).val) j, ⟨⟨t (idx a).val, ht (idx a).val⟩, rfl⟩⟩ :
      Set.range fun w : s => F w.val j))
  intro a b hab
  exact (show StrictMono (fun a => F (t (idx a).val) j) from hcomparison).injective
    (congrArg Subtype.val hab)

/-- A successor-sized set of indices is unbounded in the initial ordinal. -/
theorem succ_set_cofinal {μ : Cardinal.{u}} (s : Set (Z (Order.succ μ)))
    (hμ : ℵ₀ ≤ μ) (hs : μ < #s) : ∀ a, ∃ t ∈ s, a < t := by
  intro a
  by_contra! h
  have hle := mk_le_mk_of_subset (show s ⊆ Set.Iic a from h)
  have hlt : #(Set.Iic a) < Order.succ μ := by
    simpa only [mk_ord_toType] using (mk_Iic_lt a (by simp) (by simpa using hμ.trans (Order.le_succ μ)))
  exact hs.not_ge (Order.lt_succ_iff.mp (hle.trans_lt hlt))

set_option maxHeartbeats 500000 in
/-- The strict accumulation points of an unbounded set are club. -/
theorem club_accumulation {Λ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hω : ℵ₀ < Λ)
    (s : Set (Z Λ)) (hs : ∀ a, ∃ t ∈ s, a < t) :
    IsClub {b | ∀ a < b, ∃ t ∈ s, a < t ∧ t < b} := by
  classical
  constructor
  · intro d hd hn _ b hb a ha
    obtain ⟨z, hz, haz⟩ : ∃ z ∈ d, a < z := by
      by_contra! hall
      exact ha.not_ge (hb.2 hall)
    obtain ⟨t, ht, hat, htz⟩ := hd hz a haz
    exact ⟨t, ht, hat, htz.trans_le (hb.1 hz)⟩
  · intro a
    choose g hg hstrict using hs
    let x : ℕ → Z Λ := fun n => g^[n] (g a)
    have hstep (n : ℕ) : x n < x (n + 1) := by
      simpa only [x, Function.iterate_succ_apply'] using hstrict (x n)
    have hxS (n : ℕ) : x n ∈ s := by
      cases n with
      | zero => exact hg a
      | succ n => simpa only [x, Function.iterate_succ_apply'] using hg (x n)
    have hsup : (⨆ n, (x n).toOrd.val) < Λ.ord := by
      exact Ordinal.lift_iSup_lt_of_lt_cof (by simpa [hΛ.cof_ord] using hω)
        (fun n => (x n).toOrd.prop)
    let b : Z Λ := Ordinal.ToType.mk ⟨_, hsup⟩
    have hL : IsLUB (Set.range x) b := ord_lub x hsup
    refine ⟨b, ?_, (hstrict a).le.trans (hL.1 ⟨0, rfl⟩)⟩
    intro u hu
    obtain ⟨n, hn⟩ : ∃ n, u < x n := by
      by_contra! hh
      exact hu.not_ge (hL.2 (by rintro _ ⟨n, rfl⟩; exact hh n))
    exact ⟨x n, hxS n, hn, (hstep n).trans_le (hL.1 ⟨n+1, rfl⟩)⟩

set_option maxHeartbeats 500000 in
/-- It suffices to construct an eventually increasing sequence with stationarily
many good points of the single cofinality delta. -/
theorem sparse_of_stationary_good_points {μ δ : Cardinal.{u}} (hω : ℵ₀ ≤ μ)
    (hd : δ.IsRegular) {J : Type u} [LinearOrder J] (hJ : #J < δ)
    (X : J → Type u) [∀ j, LinearOrder (X j)] (hsize : #(Σ j, X j) ≤ μ)
    (F : Z (Order.succ μ) → (j : J) → X j)
    (hi : ∀ a b, a < b → ∃ j₀, ∀ j ≥ j₀, F a j < F b j)
    (hgood : IsStationary {b : Z (Order.succ μ) |
      ∃ (E : Z δ → Z (Order.succ μ)), StrictMono E ∧
        (∀ i, E i < b) ∧ (∀ a < b, ∃ i, a < E i) ∧
        ∃ j₀, ∀ j ≥ j₀, StrictMono fun i => F (E i) j}) :
    ∃ A : Z (Order.succ μ) → SmallSubsets δ μ, Sparse A := by
  apply sparse_of_large_coordinate_ranges hJ X hsize F
  intro s hs
  have hΛ := isRegular_succ hω
  have hacc := club_accumulation hΛ (hω.trans_lt (Order.lt_succ μ)) s (succ_set_cofinal s hω hs)
  obtain ⟨b, ⟨E, hE, hBelow, hAbove, j₀, hmono⟩, hb⟩ := hgood hacc
  apply large_column_of_interleaving hd hJ F hi s E hE ?_ j₀ hmono
  intro i
  obtain ⟨t, ht, hit, htb⟩ := hb _ (hBelow i)
  obtain ⟨k, hkt⟩ := hAbove _ htb
  exact ⟨t, ht, hit, k, hkt⟩


theorem mk_lt_bounded {ρ : Cardinal.{u}} (hρ : ρ.IsRegular) {I : Type u}
    (hI : #I < ρ) (f : I → Z ρ) :
    ∃ b : Z ρ, ∀ i, f i < b := by
  have hc : Order.cof (Z ρ) = ρ := by rw [cof_toType, hρ.cof_ord]
  have hnot : ¬ IsCofinal (Set.range f) := by
    intro h
    exact (mk_range_le.trans_lt hI).not_ge (hc ▸ Order.cof_le h)
  by_contra! h
  exact hnot fun b => by
    obtain ⟨i, hi⟩ := h b
    exact ⟨f i, ⟨i, rfl⟩, hi⟩

theorem initial_small {ρ : Cardinal.{u}} (b : Z ρ) : #(Set.Iio b) < ρ := by
  simpa only [mk_ord_toType] using (mk_Iio_lt b (by simp [mk_ord_toType]))

/-- An ordinal below the initial ordinal of rho with a cofinal subset
of cardinality at most delta. -/
def Reaches {ρ : Cardinal.{u}} (δ : Cardinal.{u}) (b : Z ρ) (D : Set (Z ρ)) :=
  #D ≤ δ ∧ D ⊆ Set.Iio b ∧ ∀ a < b, ∃ x ∈ D, a < x

theorem reaches_in_club {ρ δ : Cardinal.{u}} (hρ : ρ.IsRegular) (hδ : δ.IsRegular)
    (hω : ℵ₀ < δ) (hdρ : δ < ρ) (E : Set (Z ρ)) (hE : IsClub E) :
    ∃ b : Z ρ, b.toOrd.val.cof = δ ∧
      ∃ D : Set (Z ρ), Reaches δ b D ∧ D ⊆ E := by
  classical
  letI : NoMaxOrder (Z ρ) := cof_nonmax (by rw [hρ.cof_ord]; exact hω.trans hdρ)
  letI : NoMaxOrder (Z δ) := cof_nonmax (by rwa [hδ.cof_ord])
  have next (i : Z δ) (f : Set.Iio i → E) : ∃ t : E, ∀ a, (f a).val < t.val := by
    obtain ⟨b, hb⟩ := mk_lt_bounded hρ ((initial_small i).trans hdρ) (fun a => (f a).val)
    obtain ⟨t, ht, hbt⟩ := hE.isCofinal b
    exact ⟨⟨t, ht⟩, fun a => (hb a).trans_le hbt⟩
  let step (i : Z δ) (f : ∀ j < i, E) : E :=
    (next i (fun a => f a.val a.prop)).choose
  let F : Z δ → E := WellFounded.fix (inferInstance : WellFoundedLT (Z δ)).wf step
  let f (i : Z δ) : Z ρ := (F i).val
  have hlt : StrictMono f := by
    intro a b hab
    change (F a).val < (F b).val
    conv_rhs => rw [show F b = step b (fun x _ => F x) from WellFounded.fix_eq _ _ _]
    exact (next b (fun x => F x.val)).choose_spec ⟨a, hab⟩
  have hsup : (⨆ i, (f i).toOrd.val) < ρ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa only [hρ.cof_ord, mk_ord_toType] using hdρ)
      (fun i => (f i).toOrd.prop)
  let b := Ordinal.ToType.mk ⟨_, hsup⟩
  have hL : IsLUB (Set.range f) b := ord_lub f hsup
  have hb : b.toOrd.val.cof = δ := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val.cof = δ
    rw [OrderIso.symm_apply_apply, Ordinal.cof_iSup (fun _ _ h => point_lt.mpr (hlt h))]
    rw [cof_toType, hδ.cof_ord]
  refine ⟨b, hb, Set.range f, ⟨mk_range_le.trans_eq (mk_ord_toType δ), ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := exists_gt i
    exact (hlt hj).trans_le (hL.1 ⟨j, rfl⟩)
  · intro a ha
    by_contra! hn
    exact ha.not_ge (hL.2 (by rintro _ ⟨i, rfl⟩; exact hn _ ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact (F i).prop

noncomputable def cut {ρ : Cardinal.{u}} (E : Set (Z ρ)) (x : Z ρ) : Z ρ :=
  Ordinal.ToType.mk ⟨⨆ t : (E ∩ Set.Iic x : Set (Z ρ)), t.val.toOrd.val,
    (Ordinal.iSup_le (fun t => point_le.mpr t.prop.2)).trans_lt x.toOrd.prop⟩

theorem cut_lub {ρ : Cardinal.{u}} (E : Set (Z ρ)) (x : Z ρ) :
    IsLUB (E ∩ Set.Iic x) (cut E x) := by
  let f (t : (E ∩ Set.Iic x : Set (Z ρ))) : Z ρ := t.val
  have h := ord_lub f ((Ordinal.iSup_le (fun t => point_le.mpr t.prop.2)).trans_lt x.toOrd.prop)
  have he : Set.range f = E ∩ Set.Iic x := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact t.prop
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [he] at h
  exact h

theorem cut_mono_set {ρ : Cardinal.{u}} {E H : Set (Z ρ)} (hEH : E ⊆ H) (x : Z ρ) :
    cut E x ≤ cut H x :=
  (cut_lub E x).2 fun t ht => (cut_lub H x).1 ⟨hEH ht.1, ht.2⟩

def hasTrail {ρ : Cardinal.{u}} (E : Set (Z ρ)) (b : Z ρ) :=
  ∀ a < b, ∃ t ∈ E, a < t ∧ t < b

noncomputable def dropLadder {ρ : Cardinal.{u}} (E L : Set (Z ρ)) : Set (Z ρ) :=
  cut E '' {x ∈ L | (E ∩ Set.Iic x).Nonempty}

theorem drop_reaches {ρ δ : Cardinal.{u}} {E L : Set (Z ρ)} {b : Z ρ}
    (hE : IsClub E) (hL : Reaches δ b L) (hB : hasTrail E b) :
    Reaches δ b (dropLadder E L) ∧ dropLadder E L ⊆ E := by
  refine ⟨⟨mk_image_le.trans ((mk_le_mk_of_subset (fun x hx => hx.1)).trans hL.1), ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ((cut_lub E x).2 fun _ ht => ht.2).trans_lt (hL.2.1 hx)
  · intro a ha
    obtain ⟨t, ht, hat, htb⟩ := hB a ha
    obtain ⟨x, hx, htx⟩ := hL.2.2 t htb
    refine ⟨cut E x, ⟨x, ⟨hx, ⟨t, ht, htx.le⟩⟩, rfl⟩, ?_⟩
    exact hat.trans_le ((cut_lub E x).1 ⟨ht, htx.le⟩)
  · rintro _ ⟨x, ⟨_, hn⟩, rfl⟩
    exact hE.isLUB_mem Set.inter_subset_left hn (cut_lub E x)

noncomputable def zeroPoint {c : Cardinal.{u}} (hc : 0 < c.ord) : Z c :=
  Ordinal.ToType.mk ⟨0, hc⟩

theorem zeroPoint_le {c : Cardinal.{u}} (hc : 0 < c.ord) (x : Z c) : zeroPoint hc ≤ x := by
  apply point_le.mp
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val ≤ _
  rw [OrderIso.symm_apply_apply]
  exact bot_le

set_option maxHeartbeats 500000 in
/-- Weak club guessing with ladders of size at most delta. -/
theorem club_guessing {ρ δ : Cardinal.{u}} (hρ : ρ.IsRegular) (hδ : δ.IsRegular)
    (hω : ℵ₀ < δ) (hgap : Order.succ δ < ρ) :
    ∃ (L : {b : Z ρ // b.toOrd.val.cof = δ ∧ ∃ D, Reaches δ b D} → Set (Z ρ)),
      (∀ b, Reaches δ b.val (L b)) ∧
        ∀ E : Set (Z ρ), IsClub E → ∃ b, L b ⊆ E := by
  classical
  let B := {b : Z ρ // b.toOrd.val.cof = δ ∧ ∃ D, Reaches δ b D}
  let C := {E : Set (Z ρ) // IsClub E}
  let Ladder := ∀ b : B, {D : Set (Z ρ) // Reaches δ b.val D}
  let base : Ladder := fun b => ⟨b.prop.2.choose, b.prop.2.choose_spec⟩
  have hωρ : ℵ₀ < ρ := hω.trans ((Order.lt_succ δ).trans hgap)
  have hc : Order.cof (Z ρ) = ρ := by rw [cof_toType, hρ.cof_ord]
  letI : NoMaxOrder (Z ρ) := cof_nonmax (by rwa [hρ.cof_ord])
  letI : NoMaxOrder (Z (Order.succ δ)) := cof_nonmax (by
    rw [(isRegular_succ hω.le).cof_ord]; exact hω.trans (Order.lt_succ δ))
  by_contra hn
  have bad_exists (A : Ladder) : ∃ E : C, ∀ b : B, ¬ (A b).val ⊆ E.val := by
    by_contra! h
    apply hn
    refine ⟨fun b => (A b).val, fun b => (A b).prop, ?_⟩
    exact fun E hE => h ⟨E, hE⟩
  let adapt (E : C) (b : B) : {D : Set (Z ρ) // Reaches δ b.val D} :=
    if h : hasTrail E.val b.val then
      ⟨dropLadder E.val (base b).val, (drop_reaches E.prop (base b).prop h).1⟩
    else base b
  let bad (E : C) : C := (bad_exists (adapt E)).choose
  let zero := zeroPoint hρ.ord_pos
  let pos : Set (Z ρ) := Set.Ioi zero
  have hpos : IsClub pos := by
    constructor
    · intro d hd hn _ b hb
      obtain ⟨t, ht⟩ := hn
      exact (hd ht).trans_le (hb.1 ht)
    · intro a
      obtain ⟨t, ht⟩ := exists_gt a
      exact ⟨t, (zeroPoint_le hρ.ord_pos a).trans_lt ht, ht.le⟩
  let smaller (E : C) := E.val ∩ (bad E).val
  have hsmaller (E : C) : IsClub (smaller E) :=
    E.prop.inter (by rw [hc]; exact hωρ.ne') (bad E).prop
  let I := Z (Order.succ δ)
  letI : Nonempty I := ⟨zeroPoint (isRegular_succ hω.le).ord_pos⟩
  let step (i : I) (f : ∀ a < i, C) : C :=
    ⟨pos ∩ ⋂ t : Set.Iio i, smaller (f t.val t.prop),
      hpos.inter (by rw [hc]; exact hωρ.ne') (IsClub.iInter (by rw [hc]; exact hωρ.ne')
        (by simpa only [Cardinal.lift_id, hc] using (initial_small i).trans hgap)
        (fun t => hsmaller _))⟩
  let E : I → C := WellFounded.fix (inferInstance : WellFoundedLT I).wf step
  have he (i : I) : (E i).val = pos ∩ ⋂ t : Set.Iio i, smaller (E t.val) := by
    conv_lhs => rw [show E i = step i (fun x _ => E x) from WellFounded.fix_eq _ _ _]
  have hEpos (i : I) : (E i).val ⊆ pos := by rw [he]; exact Set.inter_subset_left
  have hEsmaller {i j : I} (hij : i < j) : (E j).val ⊆ smaller (E i) := by
    rw [he j]
    intro x hx
    exact Set.mem_iInter.mp hx.2 ⟨i, hij⟩
  have hEanti : Antitone fun i => (E i).val := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact Set.Subset.rfl
    · exact (hEsmaller hij).trans Set.inter_subset_left
  let Eall := ⋂ i : I, (E i).val
  have hEall : IsClub Eall :=
    IsClub.iInter (by rw [hc]; exact hωρ.ne') (by simpa only [Cardinal.lift_id, hc, I, mk_ord_toType] using hgap)
      (fun i => (E i).prop)
  obtain ⟨b, hb, D, hD, hsub⟩ := reaches_in_club hρ hδ hω ((Order.lt_succ δ).trans hgap) Eall hEall
  let b₀ : B := ⟨b, hb, D, hD⟩
  have htrail (i : I) : hasTrail (E i).val b := by
    intro a ha
    obtain ⟨t, ht, hat⟩ := hD.2.2 a ha
    exact ⟨t, Set.mem_iInter.mp (hsub ht) i, hat, hD.2.1 ht⟩
  have stable (x : (base b₀).val) : ∃ i : I, ∀ j ≥ i, cut (E j).val x.val = cut (E i).val x.val := by
    let f (i : I) := cut (E i).val x.val
    have hant : Antitone f := fun _ _ h => cut_mono_set (hEanti h) x.val
    obtain ⟨z, ⟨i, rfl⟩, hz⟩ := wellFounded_lt.has_min (Set.range f) (Set.range_nonempty f)
    exact ⟨i, fun j hij => (hant hij).antisymm (le_of_not_gt (hz (f j) ⟨j, rfl⟩))⟩
  choose iₓ hiₓ using stable
  have hcard : #((base b₀).val : Set (Z ρ)) < Order.succ δ :=
    (base b₀).prop.1.trans_lt (Order.lt_succ δ)
  obtain ⟨i, hi⟩ := mk_lt_bounded (isRegular_succ hω.le) hcard iₓ
  obtain ⟨j, hij⟩ := exists_gt i
  have hh : ¬ (adapt (E i) b₀).val ⊆ (bad (E i)).val := (bad_exists _).choose_spec b₀
  apply hh
  have hadapt : (adapt (E i) b₀).val = dropLadder (E i).val (base b₀).val := by
    simp only [adapt]
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot (show hasTrail (E i).val b₀.val from htrail i))
  rw [hadapt]
  rintro y ⟨x, ⟨hx, hne⟩, rfl⟩
  have eqcut : cut (E j).val x = cut (E i).val x :=
    (hiₓ ⟨x, hx⟩ j ((hi ⟨x, hx⟩).trans hij).le).trans
      (hiₓ ⟨x, hx⟩ i (hi ⟨x, hx⟩).le).symm
  have hp : zero < cut (E i).val x := by
    obtain ⟨t, ht⟩ := hne
    exact (hEpos i ht.1).trans_le ((cut_lub _ _).1 ht)
  have hne' : ((E j).val ∩ Set.Iic x).Nonempty := by
    by_contra hnone
    have hb : cut (E j).val x ≤ zero := (cut_lub _ _).2 fun t ht => False.elim (hnone ⟨t, ht⟩)
    exact hp.not_ge (eqcut ▸ hb)
  have hy : cut (E j).val x ∈ (E j).val :=
    (E j).prop.isLUB_mem Set.inter_subset_left hne' (cut_lub _ _)
  rw [← eqcut]
  exact (hEsmaller hij hy).2


/-- Taking strict suprema of earlier values makes an increasing sequence
continuous at its nonzero limit indices. -/
noncomputable def envelope {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ)
    (hF : StrictMono F) (i : Z ρ) : Z Λ :=
  Ordinal.ToType.mk ⟨⨆ k : Set.Iio i, (F k.val).toOrd.val + 1,
    (Ordinal.iSup_le (fun k => Order.succ_le_of_lt (point_lt.mpr (hF k.prop)))).trans_lt
      (F i).toOrd.prop⟩

theorem envelope_le {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ) (hF : StrictMono F) (i : Z ρ) :
    envelope F hF i ≤ F i := by
  apply point_le.mp
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val ≤ _
  rw [OrderIso.symm_apply_apply]
  exact Ordinal.iSup_le (fun k => Order.succ_le_of_lt (point_lt.mpr (hF k.prop)))

theorem lt_envelope {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ) (hF : StrictMono F)
    {i j : Z ρ} (hij : i < j) : F i < envelope F hF j := by
  apply point_lt.mp
  change _ < (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val
  rw [OrderIso.symm_apply_apply]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun k : Set.Iio j => (F k.val).toOrd.val + 1) ⟨i, hij⟩)

theorem envelope_mono {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ) (hF : StrictMono F) :
    StrictMono (envelope F hF) := fun i j h => (envelope_le F hF i).trans_lt (lt_envelope F hF h)

theorem envelope_lub {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ) (hF : StrictMono F)
    (i : Z ρ) (hlim : ∀ a < i, ∃ k < i, a < k) :
    IsLUB (Set.range fun k : Set.Iio i => envelope F hF k.val) (envelope F hF i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (envelope_mono F hF k.prop).le
  · intro b hb
    apply point_le.mp
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val ≤ _
    rw [OrderIso.symm_apply_apply]
    apply Ordinal.iSup_le
    intro k
    obtain ⟨j, hj, hkj⟩ := hlim k.val k.prop
    exact Order.succ_le_of_lt (point_lt.mpr ((lt_envelope F hF hkj).trans_le (hb ⟨⟨j, hj⟩, rfl⟩)))

set_option maxHeartbeats 500000 in
theorem envelope_agreement {ρ Λ : Cardinal.{u}} (hω : ℵ₀ < ρ.ord.cof)
    (F G : Z ρ → Z Λ) (hF : StrictMono F) (hG : StrictMono G)
    (b : Z Λ) (hFb : ∀ i, F i < b) (hGb : ∀ i, G i < b)
    (hFcof : ∀ a < b, ∃ i, a < F i) (hGcof : ∀ a < b, ∃ i, a < G i) :
    ∃ C : Set (Z ρ), IsClub C ∧ ∀ i ∈ C,
      (∀ a < i, ∃ k < i, a < k) ∧ envelope F hF i = envelope G hG i := by
  classical
  letI : NoMaxOrder (Z ρ) := cof_nonmax hω
  let r (i : Z ρ) : Set (Z ρ) := { j | i < j ∧ F i < G j ∧ G i < F j }
  have hn (i : Z ρ) : (r i).Nonempty := by
    obtain ⟨k, hk⟩ := hFcof _ (hGb i)
    obtain ⟨l, hl⟩ := hGcof _ (hFb i)
    obtain ⟨j, hj⟩ := exists_gt (max i (max k l))
    exact ⟨j, (le_max_left _ _).trans_lt hj,
      hl.trans_le (hG.monotone ((le_max_right _ _).trans ((le_max_right _ _).trans hj.le))),
      hk.trans_le (hF.monotone ((le_max_left _ _).trans ((le_max_right _ _).trans hj.le)))⟩
  have hm (i : Z ρ) : ∃ j, IsLeast (r i) j := by
    obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min _ (hn i)
    exact ⟨j, hj, fun k hk => le_of_not_gt (hmin k hk)⟩
  choose g hg using hm
  have hGmono : Monotone g := by
    intro i j hij
    exact (hg i).2 ⟨hij.trans_lt (hg j).1.1,
      (hF.monotone hij).trans_lt (hg j).1.2.1, (hG.monotone hij).trans_lt (hg j).1.2.2⟩
  let C := {i : Z ρ | ∀ a < i, Order.succ (g a) ≤ i}
  have hC : IsClub C := club_closure hω _ (Order.succ_mono.comp hGmono)
  refine ⟨C, hC, ?_⟩
  intro i hi
  have hlim (a : Z ρ) (ha : a < i) : ∃ k < i, a < k :=
    ⟨g a, (Order.lt_succ _).trans_le (hi a ha), (hg a).1.1⟩
  refine ⟨hlim, le_antisymm ?_ ?_⟩
  · refine (envelope_lub F hF i hlim).2 ?_
    rintro _ ⟨a, rfl⟩
    have hgi : g a.val < i := (Order.lt_succ _).trans_le (hi a.val a.prop)
    exact (envelope_le F hF a.val).trans
      ((hg a.val).1.2.1.le.trans (lt_envelope G hG hgi).le)
  · refine (envelope_lub G hG i hlim).2 ?_
    rintro _ ⟨a, rfl⟩
    have hgi : g a.val < i := (Order.lt_succ _).trans_le (hi a.val a.prop)
    exact (envelope_le G hG a.val).trans
      ((hg a.val).1.2.2.le.trans (lt_envelope F hF hgi).le)


set_option maxHeartbeats 500000 in
theorem reaching_sequence {Λ ρ : Cardinal.{u}} (hρ : ρ.IsRegular) (hω : ℵ₀ < ρ)
    (b : Z Λ) (hb : b.toOrd.val.cof = ρ) (L : Set (Z Λ))
    (hL : L ⊆ Set.Iio b) (hreach : hasTrail L b) :
    ∃ F : Z ρ → Z Λ, StrictMono F ∧ (∀ i, F i ∈ L) ∧ (∀ a < b, ∃ i, a < F i) := by
  classical
  let below (v : Set.Iio b.toOrd.val) : Z Λ :=
    Ordinal.ToType.mk ⟨v.val, (show v.val < b.toOrd.val from v.prop).trans b.toOrd.prop⟩
  have belowOrd (v : Set.Iio b.toOrd.val) : (below v).toOrd.val = v.val := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val = _
    rw [OrderIso.symm_apply_apply]
  have below_lt (v : Set.Iio b.toOrd.val) : below v < b := by
    exact point_lt.mp ((belowOrd v).trans_lt v.prop)
  obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq (congrArg Cardinal.ord hb)
  let seed (i : Z ρ) := below (g i.toOrd)
  have hseed (a : Z Λ) (ha : a < b) : ∃ i, a ≤ seed i := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hg.isCofinal_range ⟨a.toOrd.val, point_lt.mpr ha⟩
    refine ⟨Ordinal.ToType.mk i, point_le.mp ?_⟩
    change a.toOrd.val ≤ (below (g (Ordinal.ToType.mk.symm (Ordinal.ToType.mk i)))).toOrd.val
    rw [OrderIso.symm_apply_apply, belowOrd]
    exact hi
  have bound (i : Z ρ) (f : ∀ a < i, L) : ∃ a : Z Λ, a < b ∧ ∀ k (hk : k < i), (f k hk).val ≤ a := by
    let l := ⨆ k : Set.Iio i, (f k.val k.prop).val.toOrd.val
    have hl : l < b.toOrd.val := by
      apply Ordinal.iSup_lt_of_lt_cof (hb.symm ▸ initial_small i)
      intro k
      exact point_lt.mpr (hL (f k.val k.prop).prop)
    let a := below ⟨l, hl⟩
    refine ⟨a, below_lt _, fun k hk => point_le.mp ?_⟩
    exact (Ordinal.le_iSup (fun x : Set.Iio i => (f x.val x.prop).val.toOrd.val) ⟨k, hk⟩).trans_eq
      (belowOrd ⟨l, hl⟩).symm
  have next (i : Z ρ) (f : ∀ a < i, L) : ∃ t : L, seed i < t.val ∧ ∀ k (hk : k < i), (f k hk).val < t.val := by
    obtain ⟨a, ha, hf⟩ := bound i f
    obtain ⟨t, ht, hlt, _⟩ := hreach (max a (seed i)) (max_lt ha (below_lt _))
    exact ⟨⟨t, ht⟩, (le_max_right _ _).trans_lt hlt, fun k hk =>
      ((hf k hk).trans (le_max_left _ _)).trans_lt hlt⟩
  let step (i : Z ρ) (f : ∀ a < i, L) : L := (next i f).choose
  let F : Z ρ → L := WellFounded.fix (inferInstance : WellFoundedLT (Z ρ)).wf step
  have hfix (i : Z ρ) : F i = step i (fun x _ => F x) := WellFounded.fix_eq _ _ _
  refine ⟨fun i => (F i).val, ?_, fun i => (F i).prop, ?_⟩
  · intro a b hab
    change (F a).val < (F b).val
    rw [hfix b]
    exact (next b (fun x _ => F x)).choose_spec.2 a hab
  · intro a ha
    obtain ⟨i, hi⟩ := hseed a ha
    refine ⟨i, hi.trans_lt ?_⟩
    change seed i < (F i).val
    rw [hfix i]
    exact (next i (fun x _ => F x)).choose_spec.1

def prefixRange {ρ Λ : Cardinal.{u}} (F : Z ρ → Z Λ) (i : Z ρ) : Set (Z Λ) :=
  Set.range fun k : Set.Iio i => F k.val

set_option maxHeartbeats 500000 in
/-- Thin ladders can be obtained from club guessing on a smaller regular
cardinal. The proof codes all prefixes from a fixed cofinal sequence at
each point of cofinality rho, then closes the comparison sequence under
the ranks of prefixes it already sees. -/
theorem thin_ladders {Λ ρ δ : Cardinal.{u}} (hΛ : Λ.IsRegular) (hρ : ρ.IsRegular)
    (hδ : δ.IsRegular) (hω : ℵ₀ < δ) (hgap : Order.succ δ < ρ) (hρΛ : ρ < Λ) :
    ∃ (Q : Set (Set (Z Λ))) (code : Q ↪ Z Λ),
      (∀ a : Q, #a.val < δ) ∧
        IsStationary {b : Z Λ | ∃ E : Z δ → Z Λ, StrictMono E ∧
          (∀ i, E i < b) ∧ (∀ a < b, ∃ i, a < E i) ∧
          ∀ i, ∃ h : prefixRange E i ∈ Q, code ⟨_, h⟩ < b} := by
  classical
  let B := {b : Z ρ // b.toOrd.val.cof = δ ∧ ∃ D, Reaches δ b D}
  obtain ⟨L, hL, hguess⟩ := club_guessing hρ hδ hω hgap
  choose D hD hDL hDcof using fun b : B =>
    reaching_sequence hδ hω b.val b.prop.1 (L b) (hL b).2.1 (fun a ha => by
      obtain ⟨t, ht, hat⟩ := (hL b).2.2 a ha
      exact ⟨t, ht, hat, (hL b).2.1 ht⟩)
  let P := {b : Z Λ // b.toOrd.val.cof = ρ}
  have hwρ : ℵ₀ < ρ := hω.trans ((Order.lt_succ δ).trans hgap)
  have hwΛ : ℵ₀ < Λ := hwρ.trans hρΛ
  letI : NoMaxOrder (Z ρ) := cof_nonmax (by rwa [hρ.cof_ord])
  letI : NoMaxOrder (Z Λ) := cof_nonmax (by rwa [hΛ.cof_ord])
  have reaches (b : P) : hasTrail (Set.univ : Set (Z Λ)) b.val := by
    intro a ha
    have hlim : Order.IsSuccLimit b.val.toOrd.val :=
      Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans_le (b.prop.symm ▸ hwρ.le))
    let t := Order.succ a.toOrd.val
    have hat : a.toOrd.val < t := Order.lt_succ _
    have htb : t < b.val.toOrd.val := hlim.succ_lt (point_lt.mpr ha)
    let x : Z Λ := Ordinal.ToType.mk ⟨t, htb.trans b.val.toOrd.prop⟩
    have hx : x.toOrd.val = t := by
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val = _
      rw [OrderIso.symm_apply_apply]
    exact ⟨x, Set.mem_univ _, point_lt.mp (hat.trans_eq hx.symm), point_lt.mp (hx.trans_lt htb)⟩
  have seed (b : P) : ∃ F : Z ρ → Z Λ, StrictMono F ∧
      (∀ i, F i < b.val) ∧ ∀ a < b.val, ∃ i, a < F i := by
    apply reaching_sequence hρ hwρ b.val b.prop (Set.Iio b.val) (fun _ h => h)
    intro a ha
    obtain ⟨x, _, hax, hxb⟩ := reaches b a ha
    exact ⟨x, hxb, hax, hxb⟩
  choose F hF hBelow hCof using seed
  let A (p : P × B × Z δ) : Set (Z Λ) :=
    prefixRange (envelope (F p.1) (hF p.1) ∘ D p.2.1) p.2.2
  let Q : Set (Set (Z Λ)) := Set.range A
  have hB : #B ≤ ρ := (mk_le_mk_of_subset (Set.subset_univ _)).trans_eq (by simp)
  have hP : #P ≤ Λ := (mk_le_mk_of_subset (Set.subset_univ _)).trans_eq (by simp)
  have hQ : #Q ≤ Λ := by
    apply mk_range_le.trans
    have hfac : #(B × Z δ) ≤ Λ := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
      exact (mul_le_mul' (hB.trans hρΛ.le) (((Order.lt_succ δ).trans hgap).trans hρΛ).le).trans_eq
        (mul_eq_self hwΛ.le)
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hP hfac).trans_eq (mul_eq_self hwΛ.le)
  obtain ⟨code⟩ := (Cardinal.le_def _ _).mp (hQ.trans_eq (mk_ord_toType Λ).symm)
  refine ⟨Q, code, ?_, ?_⟩
  · rintro ⟨_, p, rfl⟩
    exact mk_range_le.trans_lt (initial_small p.2.2)
  intro C hC
  -- Build a sequence in the supplied club while bounding the codes of
  -- all prescribed prefixes that are already defined.
  let Code (A' : Set (Z Λ)) : Z Λ := if h : A' ∈ Q then code ⟨A', h⟩ else zeroPoint hΛ.ord_pos
  let Info (i : Z ρ) := {q : B × Z δ // ∀ k < q.2, D q.1 k < i}
  have hInfo (i : Z ρ) : #(Info i) < Λ := by
    apply (mk_le_mk_of_subset (Set.subset_univ _)).trans_lt
    rw [mk_univ, mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    exact Cardinal.mul_lt_of_lt hwΛ.le (hB.trans_lt hρΛ) (((Order.lt_succ δ).trans hgap).trans hρΛ)
  let rawPrefix (i : Z ρ) (R : ∀ j < i, C) (q : Info i) : Set (Z Λ) :=
    Set.range (fun k : Set.Iio q.val.2 =>
      let s := ⨆ j : Set.Iio (D q.val.1 k.val), ((R j.val (j.prop.trans (q.prop k.val k.prop))).val).toOrd.val + 1
      if hs : s < Λ.ord then Ordinal.ToType.mk ⟨s, hs⟩ else zeroPoint hΛ.ord_pos)
  have next (i : Z ρ) (R : ∀ j < i, C) :
      ∃ a : C, (∀ j (hj : j < i), (R j hj).val < a.val) ∧
        ∀ q : Info i, Code (rawPrefix i R q) < a.val := by
    obtain ⟨u, hu⟩ := mk_lt_bounded hΛ ((initial_small i).trans hρΛ) (fun k => (R k.val k.prop).val)
    obtain ⟨v, hv⟩ := mk_lt_bounded hΛ (hInfo i) (fun q => Code (rawPrefix i R q))
    obtain ⟨a, ha⟩ := exists_gt (max u v)
    obtain ⟨b, hb, hab⟩ := hC.isCofinal a
    exact ⟨⟨b, hb⟩, fun j hj => (hu ⟨j, hj⟩).trans_le ((le_max_left _ _).trans (ha.le.trans hab)),
      fun q => (hv q).trans_le ((le_max_right _ _).trans (ha.le.trans hab))⟩
  let step (i : Z ρ) (R : ∀ j < i, C) : C := (next i R).choose
  let Rc : Z ρ → C := WellFounded.fix (inferInstance : WellFoundedLT (Z ρ)).wf step
  let R (i : Z ρ) : Z Λ := (Rc i).val
  have fixR (i : Z ρ) : Rc i = step i (fun j _ => Rc j) := WellFounded.fix_eq _ _ _
  have hchosen (i : Z ρ) : (∀ j (hj : j < i), R j < R i) ∧
      ∀ q : Info i, Code (rawPrefix i (fun j _ => Rc j) q) < R i := by
    change (∀ j (hj : j < i), (Rc j).val < (Rc i).val) ∧
      ∀ q : Info i, Code (rawPrefix i (fun j _ => Rc j) q) < (Rc i).val
    rw [fixR i]
    exact (next i (fun j _ => Rc j)).choose_spec
  have hR : StrictMono R := fun a b hab => (hchosen b).1 a hab
  have hsup : (⨆ i, (R i).toOrd.val) < Λ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa only [hΛ.cof_ord, mk_ord_toType] using hρΛ)
      (fun i => (R i).toOrd.prop)
  let b := Ordinal.ToType.mk ⟨_, hsup⟩
  have hLub : IsLUB (Set.range R) b := ord_lub R hsup
  have hbc : b.toOrd.val.cof = ρ := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val.cof = ρ
    rw [OrderIso.symm_apply_apply, Ordinal.cof_iSup (fun _ _ h => point_lt.mpr (hR h))]
    rw [cof_toType, hρ.cof_ord]
  have hRb (i : Z ρ) : R i < b := by
    obtain ⟨j, hj⟩ := exists_gt i
    exact (hR hj).trans_le (hLub.1 ⟨j, rfl⟩)
  have hRcof (a : Z Λ) (ha : a < b) : ∃ i, a < R i := by
    by_contra! h
    exact ha.not_ge (hLub.2 (by rintro _ ⟨i, rfl⟩; exact h i))
  let p : P := ⟨b, hbc⟩
  obtain ⟨G, hG, hagree⟩ := envelope_agreement (by rwa [hρ.cof_ord])
    R (F p) hR (hF p) b hRb (hBelow p) hRcof (hCof p)
  obtain ⟨z, hz⟩ := hguess G hG
  let β := envelope R hR z.val
  have hlim : ∀ a < z.val, ∃ k < z.val, a < k := by
    intro a ha
    obtain ⟨k, hk⟩ := hDcof z a ha
    exact ⟨D z k, (hL z).2.1 (hDL z k), hk⟩
  have hRlub : IsLUB (Set.range fun k : Set.Iio z.val => R k.val) β := by
    constructor
    · rintro _ ⟨k, rfl⟩
      exact (lt_envelope R hR k.prop).le
    · intro a ha
      apply point_le.mp
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val ≤ a.toOrd.val
      rw [OrderIso.symm_apply_apply]
      apply Ordinal.iSup_le
      intro i
      obtain ⟨j, hj, hij⟩ := hlim i.val i.prop
      exact Order.succ_le_of_lt (point_lt.mpr ((hR hij).trans_le (ha ⟨⟨j, hj⟩, rfl⟩)))
  have hn : (Set.range fun k : Set.Iio z.val => R k.val).Nonempty :=
    ⟨R (D z (zeroPoint hδ.ord_pos)), ⟨⟨D z (zeroPoint hδ.ord_pos), (hL z).2.1 (hDL z _)⟩, rfl⟩⟩
  have hβ : β ∈ C := hC.isLUB_mem (by rintro _ ⟨i, rfl⟩; exact (Rc i.val).prop) hn hRlub
  let E := envelope R hR ∘ D z
  refine ⟨β, ⟨E, (envelope_mono R hR).comp (hD z), ?_, ?_, ?_⟩, hβ⟩
  · intro i
    exact envelope_mono R hR (show D z i < z.val from (hL z).2.1 (hDL z i))
  · intro a ha
    obtain ⟨i, hi⟩ : ∃ i : Set.Iio z.val, a < R i.val := by
      by_contra! hh
      exact ha.not_ge (hRlub.2 (by rintro _ ⟨i, rfl⟩; exact hh i))
    obtain ⟨j, hj⟩ := hDcof z i.val i.prop
    exact ⟨j, hi.trans (lt_envelope R hR hj)⟩
  · intro i
    have heq : prefixRange E i = A (p, z, i) := by
      apply congrArg Set.range
      funext k
      exact (hagree _ (hz (hDL z k.val))).2
    have hQ' : prefixRange E i ∈ Q := ⟨(p, z, i), heq.symm⟩
    let t := D z i
    let q : Info t := ⟨(z, i), fun k hk => hD z hk⟩
    have hraw : rawPrefix t (fun j _ => Rc j) q = prefixRange E i := by
      apply congrArg Set.range
      funext k
      change (if hs : (⨆ j : Set.Iio (D z k.val), (R j.val).toOrd.val + 1) < Λ.ord
        then Ordinal.ToType.mk ⟨_, hs⟩ else zeroPoint hΛ.ord_pos) = E k.val
      have hcalc : (⨆ j : Set.Iio (D z k.val), (R j.val).toOrd.val + 1) < Λ.ord :=
        (Ordinal.iSup_le (fun j => Order.succ_le_of_lt (point_lt.mpr (hR j.prop)))).trans_lt
          (R (D z k.val)).toOrd.prop
      rw [dif_pos hcalc]
      rfl
    have hlt := (hchosen t).2 q
    refine ⟨hQ', ?_⟩
    simp only [hraw, Code, dif_pos hQ'] at hlt
    exact hlt.trans (lt_envelope R hR (show t < z.val from (hL z).2.1 (hDL z i)))


set_option maxHeartbeats 500000 in
/-- Uniformize the tail of pointwise domination using regularity of delta. -/
theorem good_from_prefix_domination {Λ δ : Cardinal.{u}} (hd : δ.IsRegular)
    {J : Type u} [LinearOrder J] (hJ : #J < δ)
    {X : J → Type u} [∀ j, LinearOrder (X j)]
    (F : Z Λ → (j : J) → X j)
    (hi : ∀ a b, a < b → ∃ j₀, ∀ j ≥ j₀, F a j < F b j)
    (b : Z Λ) (E : Z δ → Z Λ) (hE : StrictMono E)
    (hbelow : ∀ i, E i < b) (habove : ∀ a < b, ∃ i, a < E i)
    (hprefix : ∀ i, ∃ a < b, ∃ j₀, ∀ j ≥ j₀, ∀ k < i, F (E k) j < F a j) :
    ∃ (E' : Z δ → Z Λ), StrictMono E' ∧
        (∀ i, E' i < b) ∧ (∀ a < b, ∃ i, a < E' i) ∧
        ∃ j₀, ∀ j ≥ j₀, StrictMono fun i => F (E' i) j := by
  classical
  have ht (i : Z δ) : ∃ q, i < q ∧ ∃ j₀, ∀ j ≥ j₀, ∀ k < i, F (E k) j < F (E q) j := by
    obtain ⟨a, ha, j, hj⟩ := hprefix i
    obtain ⟨q, hq⟩ := habove (max (E i) a) (max_lt (hbelow i) ha)
    obtain ⟨l, hl⟩ := hi a (E q) ((le_max_right _ _).trans_lt hq)
    exact ⟨q, hE.lt_iff_lt.mp ((le_max_left _ _).trans_lt hq), max j l,
      fun t ht k hk => (hj t ((le_max_left _ _).trans ht) k hk).trans
        (hl t ((le_max_right _ _).trans ht))⟩
  choose q hq c hc using ht
  have hfiber : ∃ j, δ ≤ #({i : Z δ | c i = j} : Set (Z δ)) := by
    by_contra! h
    let fib (j : J) := {i : Z δ | c i = j}
    have hUnion : (⋃ j, fib j) = Set.univ :=
      Set.eq_univ_of_forall (fun i => Set.mem_iUnion.mpr ⟨c i, rfl⟩)
    have hlt : #(⋃ j, fib j) < δ := by
      exact (mk_iUnion_le _).trans_lt (mul_lt_of_lt hd.aleph0_le hJ
        (Cardinal.iSup_lt_of_lt_cof_ord (hd.cof_ord.symm ▸ hJ) h))
    rw [hUnion, mk_univ, mk_ord_toType] at hlt
    exact hlt.false
  obtain ⟨j, hj⟩ := hfiber
  let S : Set (Z δ) := {i | c i = j}
  have hcofinal (a : Z δ) : ∃ i : S, a < i.val := by
    by_contra! hn
    have hs : S ⊆ Set.Iic a := fun x hx => hn ⟨x, hx⟩
    have hI : #(Set.Iic a) < δ := by
      simpa only [mk_ord_toType] using (mk_Iic_lt a (by simp) (by simpa using hd.aleph0_le))
    exact (hj.trans (mk_le_mk_of_subset hs)).not_gt hI
  let step (i : Z δ) (g : ∀ a < i, S) : S :=
    let a := (mk_lt_bounded hd (initial_small i) (fun z => q (g z.val z.prop).val)).choose
    (hcofinal a).choose
  let idx : Z δ → S := WellFounded.fix (inferInstance : WellFoundedLT (Z δ)).wf step
  have hidx (a b : Z δ) (hab : a < b) : q (idx a).val < (idx b).val := by
    conv_rhs => rw [show idx b = step b (fun x _ => idx x) from WellFounded.fix_eq _ _ _]
    change _ < ((hcofinal _).choose : Z δ)
    exact ((mk_lt_bounded hd (initial_small b) (fun z => q (idx z.val).val)).choose_spec
      ⟨a, hab⟩).trans (hcofinal _).choose_spec
  have hidxMono : StrictMono fun a => q (idx a).val :=
    fun a b hab => (hidx a b hab).trans (hq _)
  let E' a := E (q (idx a).val)
  refine ⟨E', hE.comp hidxMono, fun i => hbelow _, ?_, j, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := habove a ha
    have hle : i ≤ q (idx i).val := hidxMono.le_apply
    exact ⟨i, hi.trans_le (hE.monotone hle)⟩
  · intro t ht a b hab
    have he : c (idx b).val = j := (idx b).prop
    exact hc (idx b).val t (he.symm ▸ ht) (q (idx a).val) (hidx a b hab)


theorem union_bounded {I J : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (S : J → Set I) (hJ : #J ≤ μ) (hS : ∀ j, #(S j) ≤ μ) : #(⋃ j, S j) ≤ μ := by
  have hsup : (⨆ j, #(S j)) ≤ μ := ciSup_le' hS
  exact (mk_iUnion_le S).trans ((mul_le_mul' hJ hsup).trans_eq (mul_eq_self hμ))

theorem sparse_escape {μ δ : Cardinal.{u}} (hμ : μ.IsSingular)
    (A : (Order.succ μ).ord.ToType → SmallSubsets δ μ) (hA : Sparse A)
    (B : Set (SmallSubsets δ μ)) (hB : #B ≤ μ) : ∃ i, ∀ b ∈ B, ¬ A i ≤ b := by
  classical
  by_contra hnone
  let I := (Order.succ μ).ord.ToType
  let S (b : B) : Set I := {i | A i ≤ b.val}
  have hi (i : I) : ∃ b : B, i ∈ S b := by
    by_contra hn
    exact hnone ⟨i, fun b hb hle => hn ⟨⟨b, hb⟩, hle⟩⟩
  have he : (⋃ b : B, S b) = Set.univ := Set.eq_univ_of_forall (fun i => Set.mem_iUnion.mpr (hi i))
  have hU := union_bounded hμ.aleph0_le S hB (fun b => hA b.val)
  rw [he, mk_univ] at hU
  have hI : #I = Order.succ μ := mk_ord_toType _
  exact (Order.lt_succ μ).not_ge (hI.symm.trans_le hU)

set_option maxHeartbeats 1000000 in
theorem from_sparse {μ δ : Cardinal.{u}} (hμ : μ.IsSingular) (hω : ℵ₀ < μ.ord.cof)
    (hκ : μ.ord.cof < δ) (hδ : δ.IsRegular)
    (hs : IsStationary {α : Set.Iio μ.ord | ∃ γ : Cardinal.{u},
      γ.ord = α.val ∧ δ < γ ∧ Order.cof (SmallSubsets δ γ) ≤ Order.succ γ})
    (A : (Order.succ μ).ord.ToType → SmallSubsets δ μ) (hA : Sparse A) :
    Order.cof (SmallSubsets δ μ) ≤ Order.succ μ := by
  classical
  obtain ⟨C, hC, hCc⟩ := small_club hω
  let G : Set (Z μ) := {x | ∃ γ : Cardinal.{u}, γ.ord = x.toOrd.val ∧ δ < γ ∧
    Order.cof (SmallSubsets δ γ) ≤ Order.succ γ}
  have hG : IsStationary G := by
    apply stationarity_transfer
    simpa only [G, Set.preimage_ofPred_eq, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hs
  have hcof : Order.cof (Z μ) ≠ ℵ₀ := by rw [cof_toType]; exact hω.ne'
  let S := C ∩ G
  have hS : IsStationary S := by
    intro T hT
    obtain ⟨x, hx, hxC, hxT⟩ := hG (hC.inter hcof hT)
    exact ⟨x, ⟨hxC, hx⟩, hxT⟩
  have hSc : #S ≤ μ.ord.cof := (mk_le_mk_of_subset Set.inter_subset_left).trans hCc
  choose c hc hδc hcofc using fun x : S => x.prop.2
  have hcm (x : S) : c x < μ := ord_lt_ord.mp ((hc x).trans_lt x.val.toOrd.prop)
  choose D hD hDc using fun x : S => Order.exists_cof_eq (SmallSubsets δ (c x))
  have hEmb (x : S) : Nonempty (D x ↪ (Order.succ (c x)).ord.ToType) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_ord_toType, hDc]
    exact hcofc x
  let em (x : S) := (hEmb x).some
  let im (x : S) := includeOrd (hcm x).le
  let trace (x : S) (a : SmallSubsets δ μ) : SmallSubsets δ (c x) :=
    ⟨im x ⁻¹' a.val, (mk_le_of_injective
      (f := fun z : im x ⁻¹' a.val => (⟨im x z.val, z.prop⟩ : a.val))
      (fun _ _ h => Subtype.ext ((im x).injective (congrArg Subtype.val h)))).trans_lt a.prop⟩
  have hloc (x : S) (a : SmallSubsets δ μ) : ∃ b : D x, trace x a ≤ b.val := by
    obtain ⟨b, hb, hab⟩ := hD x (trace x a)
    exact ⟨⟨b, hb⟩, hab⟩
  choose loc hloc using hloc
  let rank (a : SmallSubsets δ μ) (x : S) := em x (loc x a)
  let extend (x : S) (b : D x) : SmallSubsets δ μ :=
    ⟨im x '' b.val.val, mk_image_le.trans_lt b.val.prop⟩
  have hext (x : S) (a : SmallSubsets δ μ) (y : Z μ) (hyx : y < x.val) (hy : y ∈ a.val) :
      y ∈ (extend x (loc x a)).val := by
    have hl : y.toOrd.val < (c x).ord := (point_lt.mpr hyx).trans_eq (hc x).symm
    obtain ⟨z, hz⟩ := includeOrd_exists (hcm x).le y hl
    exact ⟨z, hloc x a (show im x z ∈ a.val from hz.symm ▸ hy), hz⟩
  have lower (a : SmallSubsets δ μ) : ∃ B : Set (SmallSubsets δ μ), #B ≤ μ ∧
      ∀ p : SmallSubsets δ μ, IsStationary {x : Z μ | ∃ hx : x ∈ S,
        rank p ⟨x, hx⟩ ≤ rank a ⟨x, hx⟩} → ∃ b ∈ B, p ≤ b := by
    let e (x : S) := (interval_code (hδ.aleph0_le.trans (hδc x).le) (rank a x)).some.trans (im x)
    let code (x : S) (z : Z μ) : SmallSubsets δ μ := if h : ∃ b : D x, ∃ hb : rank a x ≥ em x b,
      e x ⟨em x b, hb⟩ = z then extend x h.choose else ⟨∅, by simp; exact (hω.trans hκ).pos⟩
    obtain ⟨B, hB, hCov⟩ := compress hμ hω hκ hδ hs S hSc code
    refine ⟨B, hB, ?_⟩
    intro p hp
    let R : Set S := {x | rank p x ≤ rank a x}
    let r (x : R) := e x.val ⟨rank p x.val, x.prop⟩
    apply hCov p R hp r
    · intro x
      apply point_lt.mp
      rw [← hc x.val]
      change (im x.val _).toOrd.val < _
      rw [includeOrd_apply]
      exact ((interval_code (hδ.aleph0_le.trans (hδc x.val).le) (rank a x.val)).some
        ⟨rank p x.val, x.prop⟩).toOrd.prop
    · intro x y hyx hy
      have hh : ∃ b : D x.val, ∃ hb : rank a x.val ≥ em x.val b,
          e x.val ⟨em x.val b, hb⟩ = r x := ⟨loc x.val p, x.prop, rfl⟩
      have he : hh.choose = loc x.val p := by
        apply (em x.val).injective
        exact congrArg Subtype.val ((e x.val).injective hh.choose_spec.choose_spec)
      simpa only [code, dif_pos hh, he] using hext x.val p y hyx hy
  choose B hB hCov using lower
  by_contra! hfail
  let BB := ⋃ i, B (A i)
  have hBB : #BB ≤ Order.succ μ := by
    refine (mk_iUnion_le _).trans ?_
    rw [mk_ord_toType]
    have h := (mul_le_mul' (le_refl (Order.succ μ)) (ciSup_le' (fun i => (hB (A i)).trans (Order.le_succ μ))))
    exact h.trans_eq (mul_eq_self (hμ.aleph0_le.trans (Order.le_succ μ)))
  have hnc : ¬ IsCofinal BB := fun h => hfail.not_ge ((Order.cof_le h).trans hBB)
  obtain ⟨p, hp⟩ : ∃ p : SmallSubsets δ μ, ∀ b ∈ BB, ¬ p ≤ b := by
    simpa [IsCofinal] using hnc
  have hother (i) : IsStationary {x : Z μ | ∃ hx : x ∈ S, rank (A i) ⟨x, hx⟩ ≤ rank p ⟨x, hx⟩} := by
    have hn : ¬ IsStationary {x : Z μ | ∃ hx : x ∈ S, rank p ⟨x, hx⟩ ≤ rank (A i) ⟨x, hx⟩} := by
      intro h
      obtain ⟨b, hb, hpb⟩ := hCov (A i) p h
      exact hp b (Set.mem_iUnion.mpr ⟨i, hb⟩) hpb
    obtain ⟨T, hT, hTn⟩ : ∃ T : Set (Z μ), IsClub T ∧ ¬ ({x : Z μ | ∃ hx : x ∈ S,
      rank p ⟨x, hx⟩ ≤ rank (A i) ⟨x, hx⟩} ∩ T).Nonempty := by simpa [IsStationary] using hn
    intro U hU
    obtain ⟨x, hx, hxT, hxU⟩ := hS (hT.inter hcof hU)
    refine ⟨x, ⟨hx, le_of_not_ge ?_⟩, hxU⟩
    exact fun h => hTn ⟨x, ⟨hx, h⟩, hxT⟩
  obtain ⟨i, hi⟩ := sparse_escape hμ A hA (B p) (hB p)
  obtain ⟨b, hb, hab⟩ := hCov p (A i) (hother i)
  exact hi b hb hab

set_option maxHeartbeats 500000 in
/-- A diagonal recursion dominates each earlier function and the pointwise
suprema along every coded prefix whose rank has already appeared. -/
theorem sparse_from_thin_ladders {μ δ : Cardinal.{u}} (hμ : μ.IsSingular)
    (hω : ℵ₀ < μ.ord.cof) (hd : δ.IsRegular) (hκ : μ.ord.cof < δ) (hdμ : δ < μ) :
    ∃ A : Z (Order.succ μ) → SmallSubsets δ μ, Sparse A := by
  classical
  have hwδ : ℵ₀ < δ := hω.trans hκ
  let ρ := Order.succ (Order.succ δ)
  have hρμ : ρ < μ := hμ.isSuccLimit.succ_lt (hμ.isSuccLimit.succ_lt hdμ)
  obtain ⟨Q, code, hQ, hthin⟩ := thin_ladders (isRegular_succ hμ.aleph0_le)
    (isRegular_succ (hd.aleph0_le.trans (Order.le_succ δ))) hd hwδ (Order.lt_succ _) 
    (hρμ.trans (Order.lt_succ μ))
  obtain ⟨C, hC, hCc⟩ := small_club hω
  letI : NoMaxOrder (Z μ) := cof_nonmax hω
  let T := Z (Order.succ μ)
  let κ (j : C) := Order.succ ((max j.val.toOrd.val δ.ord).card)
  have hκδ (j : C) : δ < κ j := by
    refine (show δ ≤ (max j.val.toOrd.val δ.ord).card from ?_).trans_lt (Order.lt_succ _)
    exact (card_ord δ).symm.trans_le (Ordinal.card_le_card (le_max_right _ _))
  have hκμ (j : C) : κ j < μ :=
    hμ.isSuccLimit.succ_lt (Cardinal.lt_ord.mp (max_lt j.val.toOrd.prop (ord_lt_ord.mpr hdμ)))
  have hreg (j : C) : (κ j).IsRegular := by
    apply isRegular_succ
    exact hd.aleph0_le.trans ((card_ord δ).symm.trans_le
      (Ordinal.card_le_card (le_max_right _ _)))
  let X (j : C) := Z (κ j)
  letI : ∀ j, LinearOrder (X j) := fun j => inferInstanceAs (LinearOrder (Z (κ j)))
  have hsize : #(Σ j, X j) ≤ μ := by
    rw [mk_sigma]
    refine (sum_le_lift_mk_mul_iSup _).trans ?_
    rw [Cardinal.lift_id]
    exact (mul_le_mul' (hCc.trans hμ.cof_ord_lt.le)
      (ciSup_le' (fun j => (mk_ord_toType (κ j)).trans_le (hκμ j).le))).trans_eq
      (mul_eq_self hμ.aleph0_le)
  have below_mu (a : T) : Nonempty (Set.Iio a ↪ Z μ) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_ord_toType]
    exact Order.lt_succ_iff.mp (initial_small a)
  let idx (a : T) := (below_mu a).some
  let Selected (a : T) (j : C) := {x : Set.Iio a // idx a x < j.val}
  have selectedCard (a : T) (j : C) : #(Selected a j) < κ j := by
    have le₁ : #(Selected a j) ≤ #((j.val.toOrd.val).ToType) := by
      let g (x : Selected a j) : j.val.toOrd.val.ToType :=
        Ordinal.ToType.mk ⟨(idx a x.val).toOrd.val, point_lt.mpr x.prop⟩
      apply mk_le_of_injective (f := g)
      intro x y he
      apply Subtype.ext
      apply (idx a).injective
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      exact congrArg (fun t : Set.Iio j.val.toOrd.val => t.val) (Ordinal.ToType.mk.injective he)
    rw [mk_toType] at le₁
    exact le₁.trans_lt ((Ordinal.card_le_card (le_max_left _ _)).trans_lt (Order.lt_succ _))
  let Prev (a : T) := ∀ b < a, (j : C) → X j
  let Member (a : T) (q : Q) := {x : Set.Iio a // x.val ∈ q.val}
  have hmem (a : T) (q : Q) : #(Member a q) < δ := by
    refine (mk_le_of_injective (f := fun x : Member a q => (⟨x.val.val,x.prop⟩ : q.val))
       (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : q.val => t.val) h)))).trans_lt (hQ q)
  let extra (a : T) (f : Prev a) (j : C) (x : Selected a j) : Ordinal :=
    if h : ∃ q : Q, code q = x.val.val then
      ⨆ z : Member a h.choose, (f z.val.val z.val.prop j).toOrd.val
    else 0
  have hextra (a : T) (f : Prev a) (j : C) (x : Selected a j) : extra a f j x < (κ j).ord := by
    dsimp [extra]
    split
    · rename_i h
      exact Ordinal.iSup_lt_of_lt_cof (by rw [(hreg j).cof_ord]; exact (hmem a h.choose).trans (hκδ j))
        (fun z => (f z.val.val z.val.prop j).toOrd.prop)
    · exact (hreg j).ord_pos
  let plan (a : T) (f : Prev a) (j : C) (x : Selected a j) :=
    max (f x.val.val x.val.prop j).toOrd.val (extra a f j x) + 1
  have hplan (a : T) (f : Prev a) (j : C) (x : Selected a j) : plan a f j x < (κ j).ord :=
    (Cardinal.isSuccLimit_ord (hreg j).aleph0_le).succ_lt
      (max_lt (f x.val.val x.val.prop j).toOrd.prop (hextra a f j x))
  let step (a : T) (f : Prev a) (j : C) : X j :=
    Ordinal.ToType.mk ⟨⨆ x, plan a f j x,
      Ordinal.iSup_lt_of_lt_cof (by rw [(hreg j).cof_ord]; exact selectedCard a j) (hplan a f j)⟩
  let F : T → (j : C) → X j := WellFounded.fix (inferInstance : WellFoundedLT T).wf step
  have hfix (a : T) : F a = step a (fun b _ => F b) := WellFounded.fix_eq _ _ _
  have hfSup (a : T) (j : C) (x : Selected a j) :
      plan a (fun b _ => F b) j x ≤ (F a j).toOrd.val := by
    rw [hfix a]
    change _ ≤ (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup _ x
  have eventual (a : T) (x : Set.Iio a) :
      ∃ j₀ : C, ∀ j ≥ j₀, idx a x < j.val := by
    obtain ⟨v, hv⟩ := exists_gt (idx a x)
    obtain ⟨y, hy, hvy⟩ := hC.isCofinal v
    exact ⟨⟨y, hy⟩, fun j hj => hv.trans_le (hvy.trans hj)⟩
  have hinc (a b : T) (hab : a < b) : ∃ j₀, ∀ j ≥ j₀, F a j < F b j := by
    obtain ⟨j₀, hJ⟩ := eventual b ⟨a, hab⟩
    refine ⟨j₀, fun j hj => point_lt.mp ?_⟩
    exact ((le_max_left _ _).trans_lt (Order.lt_succ _)).trans_le (hfSup b j ⟨⟨a, hab⟩, hJ j hj⟩)
  have hbound (a : T) (q : Q) (ha : code q < a) :
      ∃ j₀ : C, ∀ j ≥ j₀, ∀ x < a, x ∈ q.val → F x j < F a j := by
    obtain ⟨j₀, hj₀⟩ := eventual a ⟨code q, ha⟩
    refine ⟨j₀, fun j hj x hxa hxq => point_lt.mp ?_⟩
    let s : Selected a j := ⟨⟨code q, ha⟩, hj₀ j hj⟩
    have h : ∃ q' : Q, code q' = s.val.val := ⟨q, rfl⟩
    have eq : h.choose = q := code.injective h.choose_spec
    have hle : (F x j).toOrd.val ≤ extra a (fun b _ => F b) j s := by
      dsimp [extra]
      rw [dif_pos h]
      have hmem' : x ∈ h.choose.val := eq.symm ▸ hxq
      exact Ordinal.le_iSup _ (⟨⟨x, hxa⟩, hmem'⟩ : Member a h.choose)
    exact ((hle.trans (le_max_right _ _)).trans_lt (Order.lt_succ _)).trans_le (hfSup a j s)
  apply sparse_of_stationary_good_points hμ.aleph0_le hd (hCc.trans_lt hκ) X hsize F hinc
  intro D hD
  obtain ⟨b, ⟨E, hE, hEbelow, hEabove, hEcode⟩, hb⟩ := hthin hD
  have hprefix (i : Z δ) : ∃ a < b, ∃ j₀ : C, ∀ j ≥ j₀, ∀ k < i, F (E k) j < F a j := by
    obtain ⟨hq, hqc⟩ := hEcode i
    let q : Q := ⟨prefixRange E i, hq⟩
    obtain ⟨i', hi'⟩ := hEabove (max (code q) (E i)) (max_lt hqc (hEbelow i))
    obtain ⟨j₀, hj₀⟩ := hbound (E i') q ((le_max_left _ _).trans_lt hi')
    refine ⟨E i', hEbelow i', j₀, fun j hj k hk => hj₀ j hj (E k) ?_ ⟨⟨k, hk⟩, rfl⟩⟩
    exact (hE hk).trans ((le_max_right _ _).trans_lt hi')
  exact ⟨b, good_from_prefix_domination hd (hCc.trans_lt hκ) F hinc b E hE hEbelow hEabove hprefix, hb⟩

end Silver491586

theorem OMA.solution : type_of% @OMA.S_mo_491586.main := by
  intro μ hμ hω δ hδμ hδ hs
  by_cases h : δ ≤ μ.ord.cof
  · exact (Silver491586.bounded hμ h hs).trans (Order.le_succ μ)
  · have hκ : μ.ord.cof < δ := lt_of_not_ge h
    obtain ⟨A, hA⟩ := Silver491586.sparse_from_thin_ladders hμ hω hδ hκ hδμ
    exact Silver491586.from_sparse hμ hω hκ hδ hs A hA
