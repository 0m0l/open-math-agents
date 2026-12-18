import OMAStatements.S_mo_425717
import Mathlib

/-!
# Ordinary and club Ramsey relations for Erdős cardinals

Source: https://mathoverflow.net/questions/425717/
Trevor M. Wilson, arXiv:1807.02207, p. 2, gives the club definition.
Credit: @ihor-sokoliuk

For the first question, encode countably many finite tests in disjoint arities
and minimize the first member of a sequence satisfying those tests. Projection
to the club and regressive block values preserve the tests.
For the second, a maximum-point coloring and a power-set pair coloring exclude
the proposed club witnesses. Counting all decoded end-homogeneous sequences
yields the positive ordinary relation at the successor of the power set.
-/


namespace MaximumColor

variable {X A : Type*} [LinearOrder X]

/-- Finite subfamilies of equal size in H have equal colors. -/
def HomOn (f : Finset X → A) (H : Set X) : Prop :=
  ∀ a b : Finset X, ↑a ⊆ H → ↑b ⊆ H → a.card = b.card → f a = f b

def maximumColor (fallback : A) (h : X → Finset X → A) (s : Finset X) : A :=
  if hs : s.Nonempty then h (s.max' hs) (s.erase (s.max' hs)) else fallback

theorem maximumColor_insert (fallback : A) (h : X → Finset X → A)
    (y : X) (s : Finset X) (hlt : ∀ x ∈ s, x < y) :
    maximumColor fallback h (insert y s) = h y s := by
  have hy : y ∉ s := fun hys => (lt_irrefl y) (hlt y hys)
  have hne := Finset.insert_nonempty y s
  have hm : (insert y s).max' hne = y := by
    apply (Finset.max'_eq_iff _ _ _).2
    refine ⟨Finset.mem_insert_self .., ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact le_rfl
    · exact (hlt b hb).le
  simp [maximumColor, hne, hm, hy]

/-- Appending the last point recovers the homogeneous set for its local coloring. -/
theorem homogeneous_before_last (fallback : A) (h : X → Finset X → A)
    {H : Set X} {y : X} (hlt : H ⊆ Set.Iio y)
    (hh : HomOn (maximumColor fallback h) (insert y H)) : HomOn (h y) H := by
  intro a b ha hb hc
  have hla : ∀ x ∈ a, x < y := fun x hx => hlt (ha hx)
  have hlb : ∀ x ∈ b, x < y := fun x hx => hlt (hb hx)
  have hya : y ∉ a := fun hy => (lt_irrefl y) (hla y hy)
  have hyb : y ∉ b := fun hy => (lt_irrefl y) (hlb y hy)
  rw [← maximumColor_insert fallback h y a hla, ← maximumColor_insert fallback h y b hlb]
  apply hh
  · simpa using Set.insert_subset_insert (a := y) ha
  · simpa using Set.insert_subset_insert (a := y) hb
  · simp [Finset.card_insert_of_notMem, hya, hyb, hc]

theorem no_infinite_homogeneous_before_last (fallback : A) (h : X → Finset X → A)
    (bad : ∀ y H, H ⊆ Set.Iio y → H.Infinite → ¬ HomOn (h y) H) :
    ¬ ∃ (y : X) (H : Set X), H ⊆ Set.Iio y ∧ H.Infinite ∧
        HomOn (maximumColor fallback h) (insert y H) := by
  rintro ⟨y, H, hlt, hinf, hh⟩
  exact bad y H hlt hinf (homogeneous_before_last fallback h hlt hh)

end MaximumColor


namespace OMA.S_mo_425717

universe u

noncomputable section

/-- Regard an element of an ordinal as an element of its ordinal successor. -/
def intoSucc (β : Ordinal.{u}) : β.ToType ↪o (β + 1).ToType :=
  (Ordinal.ToType.mk.symm.toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono
      (fun x : Set.Iio β => (⟨x.val, lt_trans x.property (show β < β + 1 by simp)⟩ : Set.Iio (β + 1)))
      (fun _ _ h => h))).trans Ordinal.ToType.mk.toOrderEmbedding

def lastPoint (β : Ordinal.{u}) : (β + 1).ToType :=
  Ordinal.ToType.mk ⟨β, by simp⟩

theorem intoSucc_lt_last {β : Ordinal.{u}} (x : β.ToType) :
    intoSucc β x < lastPoint β := by
  apply (Ordinal.ToType.mk (o := β + 1)).strictMono
  exact x.toOrd.property

/-- An ordinary relation of successor length solves every family of local colorings:
at some last point ν the preceding β points are homogeneous for its chosen coloring. -/
theorem arrow_successor_family {ζ β : Ordinal.{u}} {α : Cardinal.{u}}
    (ha : Arrow ζ (β + 1) α) (base : α.ord.ToType)
    (localColor : ζ.ToType → Finset ζ.ToType → α.ord.ToType) :
    ∃ (ν : ζ.ToType) (e : β.ToType ↪o ζ.ToType),
      (∀ i, e i < ν) ∧ Homogeneous (localColor ν) e := by
  classical
  obtain ⟨d, hd⟩ := ha (MaximumColor.maximumColor base localColor)
  let j := intoSucc β
  let z := lastPoint β
  let e := j.trans d
  have hlt (i : β.ToType) : j i < z := intoSucc_lt_last i
  have hbefore (s : Finset β.ToType) : z ∉ s.map j.toEmbedding := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact (hlt i).ne hi
  have hlow (s : Finset β.ToType) : ∀ x ∈ s.map e.toEmbedding, x < d z := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact d.strictMono (hlt i)
  refine ⟨d z, e, fun i => d.strictMono (hlt i), ?_⟩
  intro a b hc
  have hi := hd (insert z (a.map j.toEmbedding)) (insert z (b.map j.toEmbedding))
    (by simp [Finset.card_insert_of_notMem, hbefore, hc])
  simp only [Finset.map_insert, Finset.map_map] at hi
  change MaximumColor.maximumColor base localColor (insert (d z) (a.map e.toEmbedding)) =
    MaximumColor.maximumColor base localColor (insert (d z) (b.map e.toEmbedding)) at hi
  rwa [MaximumColor.maximumColor_insert base localColor (d z) _ (hlow a),
    MaximumColor.maximumColor_insert base localColor (d z) _ (hlow b)] at hi

/-- Convert points strictly below ν in the original representation to ordinals below
the order rank of ν. -/
def belowPoint {ζ : Ordinal.{u}} (ν : ζ.ToType) :
    {x : ζ.ToType // x < ν} ↪o (ν : Ordinal).ToType :=
  (OrderEmbedding.ofStrictMono (fun x : {x : ζ.ToType // x < ν} =>
    (⟨(x.val : Ordinal), (Ordinal.ToType.mk (o := ζ)).symm.strictMono x.property⟩ :
      Set.Iio (ν : Ordinal))) (fun _ _ h =>
        (Ordinal.ToType.mk (o := ζ)).symm.strictMono h)).trans Ordinal.ToType.mk.toOrderEmbedding

def restrictBefore {ζ β : Ordinal.{u}} {ν : ζ.ToType} (e : β.ToType ↪o ζ.ToType)
    (hb : ∀ i, e i < ν) : β.ToType ↪o {x : ζ.ToType // x < ν} :=
  OrderEmbedding.ofStrictMono (fun i => ⟨e i, hb i⟩) (fun _ _ h => e.strictMono h)

theorem restrictBefore_map {ζ β : Ordinal.{u}} {ν : ζ.ToType} (e : β.ToType ↪o ζ.ToType)
    (hb : ∀ i, e i < ν) (a : Finset β.ToType) :
    ((a.map e.toEmbedding).subtype (· < ν)) = a.map (restrictBefore e hb).toEmbedding := by
  apply Finset.map_injective (Function.Embedding.subtype _)
  rw [Finset.subtype_map_of_mem, Finset.map_map]
  · rfl
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hb i

/-- Every ordinary relation of successor ordinal length reflects the preceding
partition relation into a proper initial segment, with the same color cardinal. -/
theorem arrow_successor_reflects {ζ β : Ordinal.{u}} {α : Cardinal.{u}}
    (ha : Arrow ζ (β + 1) α) (base : α.ord.ToType) :
    ∃ γ < ζ, Arrow γ β α := by
  classical
  by_contra! hbad
  have hex (ν : ζ.ToType) :
      ∃ f : Finset (ν : Ordinal).ToType → α.ord.ToType,
        ∀ d : β.ToType ↪o (ν : Ordinal).ToType, ¬ Homogeneous f d := by
    have hn := hbad (ν : Ordinal) ν.toOrd.property
    simpa [Arrow] using hn
  choose localColor bad using hex
  let extend (ν : ζ.ToType) (a : Finset ζ.ToType) :=
    localColor ν ((a.subtype (· < ν)).map (belowPoint ν).toEmbedding)
  obtain ⟨ν, e, hb, he⟩ := arrow_successor_family ha base extend
  apply bad ν ((restrictBefore e hb).trans (belowPoint ν))
  intro a b hc
  have hab := he a b hc
  simp only [extend, restrictBefore_map e hb, Finset.map_map] at hab
  exact hab

def ordinalIncl {β ζ : Ordinal.{u}} (h : β ≤ ζ) : β.ToType ↪o ζ.ToType :=
  (Ordinal.ToType.mk.symm.toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono
      (fun x : Set.Iio β => (⟨x.val, lt_of_lt_of_le x.property h⟩ : Set.Iio ζ))
      (fun _ _ hx => hx))).trans Ordinal.ToType.mk.toOrderEmbedding

/-- Every tail beginning with a point, in an ordinal representation, is club. -/
theorem iciClub {X : Type*} [LinearOrder X] (a : X) : IsClub (Set.Ici a) := by
  constructor
  · intro D hD hne _ x hx
    obtain ⟨d, hd⟩ := hne
    exact le_trans (hD hd) (hx.1 hd)
  · intro x
    exact ⟨max a x, le_max_left _ _, le_max_right _ _⟩

/-- A club-Erdős cardinal also satisfies the ordinary relation in any smaller
number of colors, with the same target ordinal. -/
theorem clubErdos_arrow {η α : Cardinal.{u}} {β : Ordinal.{u}}
    (hc : ClubErdos η β) (hα : α < η) : Arrow η.ord β α := by
  classical
  have ho := Cardinal.ord_lt_ord.mpr hα
  let cut : η.ord.ToType := Ordinal.ToType.mk ⟨α.ord, ho⟩
  let incl := ordinalIncl ho.le
  have hless (a : α.ord.ToType) : incl a < cut := by
    apply (Ordinal.ToType.mk (o := η.ord)).strictMono
    exact a.toOrd.property
  let C := Set.Ici cut
  let forget := OrderEmbedding.subtype (· ∈ C)
  intro f
  let g (a : Finset C) : η.ord.ToType := incl (f (a.map forget.toEmbedding))
  have hr (s : Finset C) (_ : ∀ x ∈ s, (0 : Ordinal) < (x.val : Ordinal)) :
      ∀ x ∈ s, g s < x.val := fun x _ => lt_of_lt_of_le (hless _) x.property
  obtain ⟨e, he⟩ := hc.2 C (iciClub cut) g hr
  refine ⟨e.trans forget, ?_⟩
  intro a b hab
  have hh := he a b hab
  apply incl.injective
  simp only [g, Finset.map_map] at hh
  exact hh

/-- A club-Erdős cardinal of successor length reflects the ordinary partition
relation of predecessor length to a strictly smaller ordinal. -/
theorem clubErdos_successor_reflects {η α : Cardinal.{u}} {β : Ordinal.{u}}
    (hc : ClubErdos η (β + 1)) (hα : α < η) (base : α.ord.ToType) :
    ∃ γ < η.ord, Arrow γ β α :=
  arrow_successor_reflects (clubErdos_arrow hc hα) base

/-- No cardinal at or below the least ordinal carrying the ordinary ω relation
can satisfy the club relation of length ω+1 in this number of colors. -/
theorem no_successor_club_below_least {η α : Cardinal.{u}} {κ : Ordinal.{u}}
    (hk : IsLeast {γ : Ordinal.{u} | Arrow γ Ordinal.omega0 α} κ)
    (hη : η.ord ≤ κ) (hα : α < η) (base : α.ord.ToType) :
    ¬ ClubErdos η (Ordinal.omega0 + 1) := by
  intro hc
  obtain ⟨γ, hγ, ha⟩ := clubErdos_successor_reflects hc hα base
  exact (not_lt_of_ge (hk.2 ha)) (lt_of_lt_of_le hγ hη)

end

end OMA.S_mo_425717


namespace OMA.S_mo_425717

universe u
noncomputable section

private def splitCoordinate {X I : Type*} (code : X ↪ Set I) (base : I)
    (x y : X) : I := by
  classical
  exact if h : ∃ i, ¬ (i ∈ code x ↔ i ∈ code y) then h.choose else base

private theorem splitCoordinate_spec {X I : Type*} (code : X ↪ Set I) (base : I)
    {x y : X} (hxy : x ≠ y) :
    ¬ (splitCoordinate code base x y ∈ code x ↔ splitCoordinate code base x y ∈ code y) := by
  classical
  have h : ∃ i, ¬ (i ∈ code x ↔ i ∈ code y) := by
    by_contra! hf
    exact hxy (code.injective (Set.ext hf))
  simpa only [splitCoordinate, dif_pos h] using h.choose_spec

private def pairColor {X I : Type*} [LinearOrder X] (code : X ↪ Set I) (base : I)
    (s : Finset X) : I :=
  if hs : s.Nonempty then splitCoordinate code base (s.min' hs) (s.max' hs) else base

private theorem pairColor_spec {X I : Type*} [LinearOrder X] (code : X ↪ Set I) (base : I)
    {x y : X} (h : x < y) :
    ¬ (pairColor code base {x, y} ∈ code x ↔ pairColor code base {x, y} ∈ code y) := by
  simpa [pairColor, Finset.min'_pair, Finset.max'_pair, min_eq_left h.le, max_eq_right h.le]
    using splitCoordinate_spec code base h.ne

/-- A well-order of size at most the power set of κ fails the ordinary ω
partition relation with κ colors. In fact the exhibited coloring has no
homogeneous three-point set. -/
theorem not_arrow_omega_of_card_le_power {γ : Ordinal.{u}} {κ : Cardinal.{u}}
    (base : κ.ord.ToType) (hcard : γ.card ≤ 2 ^ κ) : ¬ Arrow γ Ordinal.omega0 κ := by
  classical
  have hle : Cardinal.mk γ.ToType ≤ Cardinal.mk (Set κ.ord.ToType) := by
    simpa only [Cardinal.mk_toType, Cardinal.mk_set, Cardinal.card_ord] using hcard
  obtain ⟨code⟩ := (Cardinal.le_def _ _).mp hle
  let f := pairColor code base
  intro ha
  obtain ⟨e, he⟩ := ha f
  let point (n : ℕ) : Ordinal.omega0.ToType := Ordinal.ToType.mk ⟨n, Ordinal.natCast_lt_omega0 n⟩
  have hp {i j : ℕ} (h : i < j) : point i < point j :=
    Ordinal.ToType.mk.strictMono (show (i : Ordinal) < j by exact_mod_cast h)
  have h01 := hp (by decide : 0 < 1)
  have h12 := hp (by decide : 1 < 2)
  have h02 := h01.trans h12
  have hpair (i j : ℕ) (hij : i < j) :
      f {e (point i), e (point j)} = f {e (point 0), e (point 1)} := by
    have heq := he {point i, point j} {point 0, point 1}
      (by simp [Finset.card_pair (hp hij).ne, Finset.card_pair h01.ne])
    simpa using heq
  have d01 := pairColor_spec code base (e.strictMono h01)
  have d12 := pairColor_spec code base (e.strictMono h12)
  have d02 := pairColor_spec code base (e.strictMono h02)
  change ¬ (f _ ∈ _ ↔ f _ ∈ _) at d01 d12 d02
  rw [hpair 1 2 (by decide)] at d12
  rw [hpair 0 2 (by decide)] at d02
  tauto

/-- The full upper interval of the ω+1 counterexample. The pair coloring on
proper initial segments is the triple coloring with its largest point fixed. -/
theorem no_successor_club_upper {κ η : Cardinal.{u}} (base : κ.ord.ToType)
    (hlo : κ < η) (hhi : η ≤ Order.succ (2 ^ κ)) :
    ¬ ClubErdos η (Ordinal.omega0 + 1) := by
  intro hc
  obtain ⟨γ, hγ, hpart⟩ := clubErdos_successor_reflects hc hlo base
  have hcard := (Cardinal.lt_ord.mp hγ).trans_le hhi
  exact not_arrow_omega_of_card_le_power base (Order.lt_succ_iff.mp hcard) hpart

end
end OMA.S_mo_425717


namespace EndSequence

universe u
variable {I X A : Type u} [LinearOrder I] [WellFoundedLT I] [LinearOrder X] [WellFoundedLT X]

noncomputable section
open scoped Classical

private def fits (f : Finset X → A) {i : I} (prev : Set.Iio i → X)
    (q : Finset (Set.Iio i) → A) (y : X) : Prop :=
  (∀ j, prev j < y) ∧ ∀ s, f (insert y (s.image prev)) = q s

private def pick (f : Finset X → A) (base : X) {i : I} (prev : Set.Iio i → X)
    (q : Finset (Set.Iio i) → A) : X :=
  if h : ∃ y, fits f prev q y then wellFounded_lt.min {y | fits f prev q y} h else base

omit [WellFoundedLT I] in
private theorem pick_spec (f : Finset X → A) (base : X) {i : I} (prev : Set.Iio i → X)
    (q : Finset (Set.Iio i) → A) {y : X} (hy : fits f prev q y) :
    fits f prev q (pick f base prev q) ∧ pick f base prev q ≤ y := by
  simp only [pick, dif_pos (Exists.intro y hy)]
  exact ⟨wellFounded_lt.min_mem {z | fits f prev q z} _,
    le_of_not_gt (wellFounded_lt.not_lt_min {z | fits f prev q z} hy)⟩

private abbrev Profiles (I X A : Type u) [LinearOrder I] :=
  (i : I) → (Set.Iio i → X) → Finset (Set.Iio i) → A

private def branch (f : Finset X → A) (base : X) (p : Profiles I X A) : I → X :=
  wellFounded_lt.fix (fun i rec =>
    let prev := fun j : Set.Iio i => rec j.val j.property
    pick f base prev (p i prev))

private theorem branch_eq (f : Finset X → A) (base : X) (p : Profiles I X A) (i : I) :
    branch f base p i =
      pick f base (fun j : Set.Iio i => branch f base p j.val)
        (p i (fun j : Set.Iio i => branch f base p j.val)) := by
  change wellFounded_lt.fix _ i = _
  rw [WellFounded.fix_eq]
  rfl

private def decode (f : Finset X → A) (base : X) (q : Finset I → A) : I → X :=
  branch f base (fun _ _ s => q (s.image Subtype.val))

private def encode (f : Finset X → A) (base δ : X) : I → X :=
  branch f base (fun _ prev s => f (insert δ (s.image prev)))

/-- The realized sequence is one of at most |A|^|[I]^fin| decoded sequences. -/
private theorem encode_eq_decode (f : Finset X → A) (base δ : X) :
    let x : I → X := encode f base δ
    x = decode f base (fun s => f (insert δ (s.image x))) := by
  dsimp only
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    unfold encode decode at ih ⊢
    conv_lhs => rw [branch_eq]
    conv_rhs => rw [branch_eq]
    congr 1
    · funext j
      exact ih j j.property
    · funext s
      simp only [Finset.image_image]
      rfl

/-- In a well-order strictly larger than the number of branch entries, every finite
coloring has an end-homogeneous increasing sequence of order type I, with an endpoint. -/
theorem exists_endSequence (f : Finset X → A) (base : X)
    (hcard : Cardinal.mk ((Finset I → A) × I) < Cardinal.mk X) :
    ∃ (e : I ↪o X) (δ : X), (∀ i, e i < δ) ∧
      ∀ (i : I) (s : Finset (Set.Iio i)),
        f (insert (e i) (s.image fun j => e j.val)) =
        f (insert δ (s.image fun j => e j.val)) := by
  classical
  let entries (a : (Finset I → A) × I) := decode f base a.1 a.2
  have hn : ¬ Function.Surjective entries := fun h => (not_le_of_gt hcard) (Cardinal.mk_le_of_surjective h)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨δ, hδ⟩ := hn
  let x : I → X := encode f base δ
  have hmiss (i : I) : x i ≠ δ := by
    have hid := congrFun (encode_eq_decode (I := I) f base δ) i
    intro hi
    exact hδ ((fun s => f (insert δ (s.image x))), i) (hid.symm.trans hi)
  have hstep (i : I) (ih : ∀ j < i, x j < δ) :
      fits f (fun j : Set.Iio i => x j) (fun s => f (insert δ (s.image fun j => x j.val))) (x i) ∧
      x i ≤ δ := by
    have hy : fits f (fun j : Set.Iio i => x j) (fun s => f (insert δ (s.image fun j => x j.val))) δ :=
      ⟨fun j => ih j j.property, fun _ => rfl⟩
    have hxi : x i = pick f base (fun j : Set.Iio i => x j)
        (fun s => f (insert δ (s.image fun j => x j.val))) := branch_eq .. 
    rw [hxi]
    exact pick_spec _ _ _ _ hy
  have hlt (i : I) : x i < δ := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact lt_of_le_of_ne (hstep i ih).2 (hmiss i)
  have hs (i : I) := (hstep i fun j _ => hlt j).1
  exact ⟨OrderEmbedding.ofStrictMono x (fun j i hji => (hs i).1 ⟨j, hji⟩), δ, hlt,
    fun i => (hs i).2⟩

theorem exists_endSequence_finset (f : Finset X → A) (base : X)
    (hcard : Cardinal.mk ((Finset I → A) × I) < Cardinal.mk X) :
    ∃ (e : I ↪o X) (δ : X), (∀ i, e i < δ) ∧
      ∀ (i : I) (s : Finset I), (∀ j ∈ s, j < i) →
        f (insert (e i) (s.map e.toEmbedding)) = f (insert δ (s.map e.toEmbedding)) := by
  classical
  obtain ⟨e, δ, he, hf⟩ := exists_endSequence f base hcard
  refine ⟨e, δ, he, ?_⟩
  intro i s hs
  let t := s.subtype (· < i)
  have ht : t.map (Function.Embedding.subtype _) = s := Finset.subtype_map_of_mem hs
  have hmap : t.image (fun j => e j.val) = s.map e.toEmbedding := by
    rw [← ht, Finset.map_map, Finset.map_eq_image]
    rfl
  have heq := hf i t
  rw [← hmap]
  exact heq

end
end EndSequence


namespace OMA.S_mo_425717

universe u
noncomputable section
open scoped Classical

private def appendPoint {B X : Type u} [LinearOrder B] [LinearOrder X]
    (e : B ↪o X) (δ : X) (h : ∀ b, e b < δ) : WithTop B ↪o X :=
  OrderEmbedding.ofStrictMono (fun a => Option.elim a δ e) (by
    intro a b hab
    cases a <;> cases b
    · exact False.elim (not_lt_of_ge le_top hab)
    · exact False.elim (not_lt_of_ge le_top hab)
    · exact h _
    · exact e.strictMono (WithTop.coe_lt_coe.mp hab))

private def inWithTop (β : Ordinal.{u}) : (β + 1).ToType ↪o WithTop β.ToType :=
  OrderEmbedding.ofStrictMono (fun a =>
    if h : (a : Ordinal) < β then (↑(Ordinal.ToType.mk ⟨(a : Ordinal), h⟩ : β.ToType) : WithTop _)
    else ⊤) (by
    intro a b hab
    have hab' : (a : Ordinal) < (b : Ordinal) := (Ordinal.ToType.mk (o := β + 1)).symm.strictMono hab
    have hb : (b : Ordinal) ≤ β := Order.lt_succ_iff.mp b.toOrd.property
    simp only [dif_pos (hab'.trans_le hb)]
    split_ifs
    · exact WithTop.coe_lt_coe.mpr (Ordinal.ToType.mk.strictMono hab')
    · exact WithTop.coe_lt_top _)

private theorem homogeneous_append {I B X A : Type u} [LinearOrder I] [LinearOrder B] [LinearOrder X]
    (f : Finset X → A) (e : I ↪o X) (δ : X) (hδ : ∀ i, e i < δ)
    (hend : ∀ (i : I) (s : Finset I), (∀ j ∈ s, j < i) →
      f (insert (e i) (s.map e.toEmbedding)) = f (insert δ (s.map e.toEmbedding)))
    (d : B ↪o I) (hd : Homogeneous (fun s => f (insert δ (s.map e.toEmbedding))) d) :
    Homogeneous f (appendPoint (d.trans e) δ fun j => hδ (d j)) := by
  classical
  let b := d.trans e
  let k := appendPoint b δ (fun j => hδ (d j))
  let up : B ↪ WithTop B := ⟨(↑), WithTop.coe_injective⟩
  let g (t : Finset B) := f (insert δ (t.map b.toEmbedding))
  have hhom (t v : Finset B) (h : t.card = v.card) : g t = g v := by
    have hh := hd t v h
    simp only [Finset.map_map] at hh
    exact hh
  have recover (s : Finset (WithTop B)) (hs : s.Nonempty) :
      ∃ t : Finset B, t.card = s.card - 1 ∧ f (s.map k.toEmbedding) = g t := by
    let t := Finset.eraseNone (α := B) s
    have hmap : (t.map up).map k.toEmbedding = t.map b.toEmbedding := by
      rw [Finset.map_map]
      rfl
    have he : t.map up = s.erase (⊤ : WithTop B) := Finset.map_some_eraseNone s
    by_cases hit : (⊤ : WithTop B) ∈ s
    · refine ⟨t, Finset.card_eraseNone_of_mem hit, ?_⟩
      have hs' : insert (⊤ : WithTop B) (t.map up) = s := by
        rw [he, Finset.insert_erase hit]
      rw [← hs', Finset.map_insert, hmap]
      rfl
    · rw [Finset.erase_eq_of_notMem hit] at he
      have ht : t.card = s.card := Finset.card_eraseNone_of_not_mem hit
      have hn : t.Nonempty := Finset.card_pos.mp (ht ▸ Finset.card_pos.mpr hs)
      let m := t.max' hn
      have hm : m ∈ t := t.max'_mem hn
      let r := t.erase m
      have hr : insert m r = t := Finset.insert_erase hm
      have hlow (j : I) (hj : j ∈ r.map d.toEmbedding) : j < d m := by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨hne, hwin⟩ := Finset.mem_erase.mp hw
        exact d.strictMono (lt_of_le_of_ne (t.le_max' _ hwin) hne)
      refine ⟨r, (Finset.card_erase_of_mem hm).trans (by rw [ht]), ?_⟩
      have hh := hend (d m) (r.map d.toEmbedding) hlow
      simp only [Finset.map_map] at hh
      rw [← he, hmap, ← hr, Finset.map_insert]
      exact hh
  intro s t hst
  by_cases hs : s.Nonempty
  · have ht : t.Nonempty := Finset.card_pos.mp (hst ▸ Finset.card_pos.mpr hs)
    obtain ⟨a, ha, hfa⟩ := recover s hs
    obtain ⟨b', hb, hfb⟩ := recover t ht
    exact hfa.trans ((hhom a b' (by omega)).trans hfb.symm)
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have ht : t = ∅ := Finset.card_eq_zero.mp (by simpa [he] using hst.symm)
    simp [he, ht]

/-- Thinning an end-homogeneous sequence by the ordinary relation and appending
its endpoint yields the exact ordinal successor target. -/
theorem stepUp_arrow {κ ζ β : Ordinal.{u}} {α : Cardinal.{u}}
    (hκ : Arrow κ β α) (base : ζ.ToType)
    (hsize : Cardinal.mk ((Finset κ.ToType → α.ord.ToType) × κ.ToType) < ζ.card) :
    Arrow ζ (β + 1) α := by
  intro f
  obtain ⟨e, δ, hδ, hend⟩ := EndSequence.exists_endSequence_finset f base (by
    simpa only [Cardinal.mk_toType] using hsize)
  obtain ⟨d, hd⟩ := hκ (fun s => f (insert δ (s.map e.toEmbedding)))
  let k := appendPoint (d.trans e) δ (fun j => hδ (d j))
  have hk := homogeneous_append f e δ hδ hend d hd
  refine ⟨(inWithTop β).trans k, ?_⟩
  intro s t hst
  have hh := hk (s.map (inWithTop β).toEmbedding) (t.map (inWithTop β).toEmbedding) (by simpa using hst)
  simp only [Finset.map_map] at hh
  exact hh

end
end OMA.S_mo_425717


namespace OMA.S_mo_425717

universe u

/-- Full counterexample to Question 2, exactly the second conjunct of the project target. -/
theorem counterexample :
    (∃ κ : Cardinal.{u}, Arrow κ.ord Ordinal.omega0 2) →
      ∃ ζ : Ordinal.{u}, Arrow ζ (Ordinal.omega0 + 1) 2 ∧
        ¬ ∃ η : Cardinal.{u}, 2 < η ∧ η.ord ≤ ζ ∧ ClubErdos η (Ordinal.omega0 + 1) := by
  classical
  rintro ⟨initial, hwit⟩
  let S : Set Ordinal.{u} := {γ | Arrow γ Ordinal.omega0 2}
  have hS : S.Nonempty := ⟨initial.ord, hwit⟩
  let κ := wellFounded_lt.min S hS
  have hk : IsLeast S κ :=
    ⟨wellFounded_lt.min_mem S hS, fun _ h => le_of_not_gt (wellFounded_lt.not_lt_min S h)⟩
  obtain ⟨two⟩ := Cardinal.nonempty_ord_toType (c := (2 : Cardinal.{u})) (by norm_num)
  obtain ⟨e, _⟩ := hk.1 (fun _ => two)
  have hi : Cardinal.aleph0 ≤ κ.card := by
    simpa only [Cardinal.mk_toType, Ordinal.card_omega0] using e.toEmbedding.cardinal_le
  have : Infinite κ.ToType := Cardinal.aleph0_le_mk_iff.mp (by simpa only [Cardinal.mk_toType] using hi)
  have hκ0 : κ.card ≠ 0 := ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hi)
  let θ : Cardinal.{u} := 2 ^ κ.card
  let ζ := (Order.succ θ).ord
  have hkθ : κ.card < θ := Cardinal.cantor _
  have hsize : Cardinal.mk ((Finset κ.ToType → (2 : Cardinal.{u}).ord.ToType) × κ.ToType) < ζ.card := by
    simp only [ζ, Cardinal.card_ord, Cardinal.mk_prod, Cardinal.mk_arrow, Cardinal.lift_id,
      Cardinal.mk_finset_of_infinite, Cardinal.mk_toType]
    change θ * κ.card < Order.succ θ
    rw [Cardinal.mul_eq_left (hi.trans hkθ.le) hkθ.le hκ0]
    exact Order.lt_succ _
  obtain ⟨base⟩ := Cardinal.nonempty_ord_toType (c := Order.succ θ) (ne_of_gt <|
    lt_of_le_of_lt bot_le (Order.lt_succ θ))
  refine ⟨ζ, stepUp_arrow hk.1 base hsize, ?_⟩
  rintro ⟨η, htwo, hη, hc⟩
  by_cases hlo : η.ord ≤ κ
  · exact no_successor_club_below_least hk hlo htwo two hc
  · obtain ⟨i⟩ := Cardinal.nonempty_ord_toType hκ0
    exact no_successor_club_upper i (Cardinal.lt_ord.mp (lt_of_not_ge hlo))
      (Cardinal.ord_le_ord.mp hη) hc

end OMA.S_mo_425717


namespace OMA.S_mo_425717

universe u v
noncomputable section
open scoped Classical

def natOmega : ℕ ↪o Ordinal.omega0.{u}.ToType :=
  OrderEmbedding.ofStrictMono (fun n => Ordinal.ToType.mk ⟨n, Ordinal.natCast_lt_omega0 n⟩)
    (fun i j h => Ordinal.ToType.mk.strictMono (show (i : Ordinal) < j by exact_mod_cast h))

def natOmegaIso : ℕ ≃o Ordinal.omega0.{u}.ToType :=
  OrderIso.ofSurjective natOmega (by
    intro x
    obtain ⟨n, hn⟩ := (Ordinal.lt_omega0 (o := (x : Ordinal))).mp x.toOrd.property
    refine ⟨n, ?_⟩
    apply (Ordinal.ToType.mk (o := Ordinal.omega0)).symm.injective
    apply Subtype.ext
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩)).val = _
    rw [OrderIso.symm_apply_apply]
    exact hn.symm)

/-- A test on an infinite sequence that uses only a specified finite prefix. -/
structure PrefixTest (X : Type u) (A : Type v) where
  width : ℕ
  eval : (ℕ → X) → A
  ext_prefix : ∀ x y, (∀ i < width, x i = y i) → eval x = eval y

namespace PrefixTest
variable {X A : Type*} [LinearOrder X]

private def coded (tests : ℕ → PrefixTest X A) (base : X) (s : Finset X) : A :=
  (tests s.card.unpair.1).eval (fun i =>
    if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else base)

private def firstSet (x : ℕ ↪o X) (m : ℕ) : Finset X :=
  Finset.univ.map ((Fin.valOrderEmb m).trans x).toEmbedding

@[simp] private theorem firstSet_card (x : ℕ ↪o X) (m : ℕ) : (firstSet x m).card = m := by
  simp [firstSet]

private theorem firstSet_eval (tests : ℕ → PrefixTest X A) (base : X)
    (x : ℕ ↪o X) (n : ℕ) :
    coded tests base (firstSet x (Nat.pair n (tests n).width)) = (tests n).eval x := by
  let m := Nat.pair n (tests n).width
  let s := firstSet x m
  have hs : s.card = m := firstSet_card x m
  have hc : s.card.unpair.1 = n := by simp only [hs, m, Nat.unpair_pair]
  change (tests s.card.unpair.1).eval _ = _
  rw [hc]
  apply (tests n).ext_prefix
  intro i hi
  have him : i < m := hi.trans_le (Nat.right_le_pair _ _)
  have his : i < s.card := hs ▸ him
  change (if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else base) = x i
  simp only [dif_pos his]
  have he : ((Fin.valOrderEmb m).trans x) = s.orderEmbOfFin hs := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have which := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := s)
    (h := rfl) (h' := hs) (i := ⟨i,his⟩) (j := ⟨i,him⟩)).mpr rfl
  rw [which, ← he]
  rfl

/-- Countably many finite-prefix tests can be made simultaneously constant when
applied to arbitrary increasing subsequences. -/
theorem simultaneous {γ : Ordinal.{u}} {α : Cardinal.{u}} (hγ : Arrow γ Ordinal.omega0 α)
    (base : γ.ToType) (tests : ℕ → PrefixTest γ.ToType α.ord.ToType) :
    ∃ b : ℕ ↪o γ.ToType, ∀ n (p q : ℕ ↪o ℕ),
      (tests n).eval (fun i => b (p i)) = (tests n).eval (fun i => b (q i)) := by
  obtain ⟨e, he⟩ := hγ (coded tests base)
  let b := natOmega.trans e
  refine ⟨b, ?_⟩
  intro n p q
  let m := Nat.pair n (tests n).width
  have h := he (firstSet (p.trans natOmega) m) (firstSet (q.trans natOmega) m)
    (by rw [firstSet_card, firstSet_card])
  have hmap (r : ℕ ↪o ℕ) : (firstSet (r.trans natOmega) m).map e.toEmbedding =
      firstSet (r.trans b) m := by
    simp only [firstSet, Finset.map_map]
    rfl
  rw [hmap, hmap, firstSet_eval, firstSet_eval] at h
  exact h

end PrefixTest
end
end OMA.S_mo_425717


namespace OMA.S_mo_425717.PrefixTest

universe u
noncomputable section
open scoped Classical

variable {X A : Type*}

def block (g : PrefixTest X X) (x : ℕ → X) (i : ℕ) : X :=
  g.eval (fun j => x ((g.width + 1) * i + j))

private def preBlock (g : PrefixTest X X) (t : PrefixTest X A) : PrefixTest X A where
  width := (g.width + 1) * t.width
  eval x := t.eval (block g x)
  ext_prefix x y h := t.ext_prefix _ _ fun i hi =>
    g.ext_prefix _ _ fun j hj => h _ (by
      calc
        (g.width + 1) * i + j < (g.width + 1) * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ (g.width + 1) * t.width := Nat.mul_le_mul_left _ hi)

private def blockIndices (w : ℕ) (hw : 0 < w) (p : ℕ ↪o ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => w * p (n / w) + n % w) (by
    intro a b hab
    dsimp only
    have hdiv : a / w ≤ b / w := Nat.div_le_div_right (Nat.le_of_lt hab)
    rcases lt_or_eq_of_le hdiv with h | h
    · calc
        w * p (a / w) + a % w < w * (p (a / w) + 1) := by
          rw [Nat.mul_succ]
          exact Nat.add_lt_add_left (Nat.mod_lt _ hw) _
        _ ≤ w * p (b / w) := Nat.mul_le_mul_left _ (p.strictMono h)
        _ ≤ _ := Nat.le_add_right _ _
    · rw [h]
      apply Nat.add_lt_add_left
      have ha := Nat.div_add_mod a w
      have hb := Nat.div_add_mod b w
      rw [h] at ha
      omega)

private theorem block_comp (g : PrefixTest X X) (x : ℕ → X) (p : ℕ ↪o ℕ) :
    (fun i => (block g x) (p i)) =
      block g (fun i => x (blockIndices (g.width + 1) (by omega) p i)) := by
  funext i
  apply g.ext_prefix
  intro j hj
  congr 1
  change _ = (g.width + 1) * p (((g.width + 1) * i + j) / (g.width + 1)) +
    ((g.width + 1) * i + j) % (g.width + 1)
  simp [Nat.mul_comm (g.width + 1) i, Nat.add_comm _ j,
    Nat.add_mul_div_right, Nat.mod_eq_of_lt (show j < g.width + 1 by omega),
    Nat.div_eq_of_lt (show j < g.width + 1 by omega)]

def Good (ops : ℕ → PrefixTest X X) (tests : ℕ → PrefixTest X A) (x : ℕ → X) : Prop :=
  ∀ (l : List ℕ) (n : ℕ) (p q : ℕ ↪o ℕ),
    (l.foldr (fun i t => preBlock (ops i) t) (tests n)).eval (fun i => x (p i)) =
    (l.foldr (fun i t => preBlock (ops i) t) (tests n)).eval (fun i => x (q i))

theorem Good.base {ops : ℕ → PrefixTest X X} {tests : ℕ → PrefixTest X A} {x : ℕ → X}
    (h : Good ops tests x) (n : ℕ) (p q : ℕ ↪o ℕ) :
    (tests n).eval (fun i => x (p i)) = (tests n).eval (fun i => x (q i)) :=
  h [] n p q

theorem Good.block {ops : ℕ → PrefixTest X X} {tests : ℕ → PrefixTest X A} {x : ℕ → X}
    (h : Good ops tests x) (j : ℕ) : Good ops tests (PrefixTest.block (ops j) x) := by
  intro l n p q
  rw [block_comp, block_comp]
  exact h (j :: l) n _ _

theorem exists_good {γ : Ordinal.{u}} {α : Cardinal.{u}} (hγ : Arrow γ Ordinal.omega0 α)
    (base : γ.ToType) (ops : ℕ → PrefixTest γ.ToType γ.ToType)
    (tests : ℕ → PrefixTest γ.ToType α.ord.ToType) :
    ∃ b : ℕ ↪o γ.ToType, Good ops tests b := by
  let F (k : ℕ) : PrefixTest γ.ToType α.ord.ToType :=
    let t := (Encodable.decode (α := List ℕ × ℕ) k).getD ([],0)
    t.1.foldr (fun i a => preBlock (ops i) a) (tests t.2)
  obtain ⟨b, hb⟩ := simultaneous hγ base F
  refine ⟨b, ?_⟩
  intro l n p q
  simpa [F] using hb (Encodable.encode (l,n)) p q

end
end OMA.S_mo_425717.PrefixTest


namespace OMA.S_mo_425717
universe u
noncomputable section
open scoped Classical

/-- For target ω a purely set-theoretic injection of the ambient carrier suffices:
composition with the injection is thinned to a strictly increasing subsequence. -/
theorem transfer_omega {ζ ξ : Ordinal.{u}} {α : Cardinal.{u}}
    (h : Arrow ζ Ordinal.omega0 α) (j : ζ.ToType ↪ ξ.ToType) : Arrow ξ Ordinal.omega0 α := by
  intro f
  obtain ⟨b, hb⟩ := h (fun s => f (s.map j))
  let x := (natOmega.trans b).toEmbedding.trans j
  have hw : WellQuasiOrdered ((· ≤ ·) : ξ.ToType → ξ.ToType → Prop) := wellQuasiOrdered_le
  obtain ⟨p, hp⟩ := hw.exists_monotone_subseq x
  let d := OrderEmbedding.ofStrictMono (fun i => x (p i)) (by
    intro i k hik
    exact lt_of_le_of_ne (hp i k hik.le) (x.injective.ne (p.injective.ne hik.ne)))
  let a := natOmegaIso.symm.toOrderEmbedding.trans p
  refine ⟨natOmegaIso.symm.toOrderEmbedding.trans d, ?_⟩
  intro s t hst
  have hh := hb (s.map (a.trans natOmega).toEmbedding) (t.map (a.trans natOmega).toEmbedding)
    (by simpa using hst)
  simp only [Finset.map_map] at hh
  exact hh

theorem alpha_lt_of_arrow {α η : Cardinal.{u}} (ha : 2 ≤ α)
    (h : Arrow η.ord Ordinal.omega0 α) : α < η := by
  classical
  by_contra! hh
  have hα : α ≠ 0 := ne_of_gt ((show (0 : Cardinal) < 2 by norm_num).trans_le ha)
  obtain ⟨base⟩ := Cardinal.nonempty_ord_toType hα
  let j := ordinalIncl (Cardinal.ord_le_ord.mpr hh)
  let f (s : Finset η.ord.ToType) := if hne : s.Nonempty then j (s.min' hne) else base
  obtain ⟨e, he⟩ := h f
  have hneq : e (natOmega 0) ≠ e (natOmega 1) := e.injective.ne (natOmega.injective.ne (by decide))
  have heq := he {natOmega 0} {natOmega 1} (by simp)
  have hr : j (e (natOmega 0)) = j (e (natOmega 1)) := by simpa [f] using heq
  exact hneq (j.injective hr)

/-- Bad local colorings on the original carrier, usable without transporting finite
subsets through external bijections in the regressive argument. -/
theorem local_bad {α η : Cardinal.{u}}
    (hk : IsLeast {κ : Cardinal.{u} | Arrow κ.ord Ordinal.omega0 α} η) (ν : η.ord.ToType) :
    ∃ f : Finset η.ord.ToType → α.ord.ToType, ∀ b : ℕ ↪o η.ord.ToType,
      (∀ i, b i < ν) → ¬ Homogeneous f b := by
  classical
  let γ : Ordinal.{u} := ν
  have hcard : γ.card < η := Cardinal.lt_ord.mp ν.toOrd.property
  have hn : ¬ Arrow γ Ordinal.omega0 α := by
    intro h
    obtain ⟨j⟩ : Nonempty (γ.ToType ↪ γ.card.ord.ToType) :=
      (Cardinal.le_def _ _).mp (by simp)
    exact hcard.not_ge (hk.2 (transfer_omega h j))
  obtain ⟨f, hf⟩ : ∃ f : Finset γ.ToType → α.ord.ToType,
      ∀ e : Ordinal.omega0.ToType ↪o γ.ToType, ¬ Homogeneous f e := by
    simpa [Arrow] using hn
  let g (s : Finset η.ord.ToType) := f ((s.subtype (· < ν)).map (belowPoint ν).toEmbedding)
  refine ⟨g, ?_⟩
  intro b hbefore hb
  let e := natOmegaIso.symm.toOrderEmbedding.trans b
  have he (i) : e i < ν := hbefore _
  apply hf ((restrictBefore e he).trans (belowPoint ν))
  intro a c hac
  have hh := hb (a.map natOmegaIso.symm.toEmbedding) (c.map natOmegaIso.symm.toEmbedding) (by simpa using hac)
  simp only [Finset.map_map] at hh
  change g (a.map e.toEmbedding) = g (c.map e.toEmbedding) at hh
  simp only [g, restrictBefore_map e he, Finset.map_map] at hh
  exact hh

end
end OMA.S_mo_425717


namespace OMA.S_mo_425717.PrefixTest

noncomputable section
open scoped Classical
variable {X A : Type*}

def sample [DecidableEq X] (n : ℕ) (x : ℕ → X) : Finset X := (Finset.range n).image x

theorem sample_congr [DecidableEq X] {n : ℕ} {x y : ℕ → X} (h : ∀ i < n, x i = y i) :
    sample n x = sample n y :=
  Finset.image_congr (fun i hi => h i (Finset.mem_range.mp hi))

def enumerate (s : Finset ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i => if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩
    else s.sup id + i + 1) (by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact (s.orderEmbOfFin rfl).strictMono hab
    · have hle : s.orderEmbOfFin rfl ⟨a,ha⟩ ≤ s.sup id :=
        Finset.le_sup (f := id) (s.orderEmbOfFin_mem rfl _)
      omega
    · omega
    · omega)

theorem sample_enumerate (s : Finset ℕ) : sample s.card (enumerate s) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    have hn' := Finset.mem_range.mp hn
    change (if h : n < s.card then _ else _) ∈ s
    rw [dif_pos hn']
    exact s.orderEmbOfFin_mem rfl _
  · simp [sample, Finset.card_image_of_injective _ (enumerate s).injective]

theorem homogeneous_of_samples [LinearOrder X] (f : Finset X → A) (b : ℕ ↪o X)
    (h : ∀ n (p q : ℕ ↪o ℕ), f (sample n (fun i => b (p i))) =
      f (sample n (fun i => b (q i)))) : Homogeneous f b := by
  have hs (s : Finset ℕ) : sample s.card (fun i => b (enumerate s i)) = s.map b.toEmbedding := by
    conv_rhs => rw [← sample_enumerate s]
    simp only [sample, Finset.map_eq_image, Finset.image_image]
    rfl
  intro s t hst
  rw [← hs s, ← hs t, hst]
  exact h _ _ _

def splice (m k : ℕ) (p : ℕ ↪o ℕ) (hk : p m ≤ k) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => if n < m then p n else k + n + 1) (by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact p.strictMono hab
    · have h := (p.strictMono ha).le.trans hk
      omega
    · omega
    · omega)

def prepend (p : ℕ ↪o ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => n.casesOn 0 (fun j => p j + 1))
    (strictMono_nat_of_lt_succ (by
      intro n
      cases n with
      | zero => exact Nat.zero_lt_succ _
      | succ n => exact Nat.add_lt_add_right (p.strictMono (Nat.lt_succ_self n)) _))

def jump (j : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i => j+i) (fun _ _ h => Nat.add_lt_add_left h _)

def firstTwo (i j : ℕ) (hij : i < j) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => n.casesOn i (fun n => j+n))
    (strictMono_nat_of_lt_succ (by
      intro n
      cases n <;> simp_all))

/-- A test for an operation evaluated on its first two disjoint blocks. If the
outputs agree on every subsequence, its first-block value is independent of the
subsequence. Use a common tail after the two prescribed finite prefixes. -/
theorem equal_first_of_blocks (g : PrefixTest X X) (x : ℕ → X)
    (h : ∀ p : ℕ ↪o ℕ, block g (fun i => x (p i)) 0 = block g (fun i => x (p i)) 1)
    (p q : ℕ ↪o ℕ) : g.eval (fun i => x (p i)) = g.eval (fun i => x (q i)) := by
  let w := g.width + 1
  let k := max (p w) (q w)
  let a := splice w k p (le_max_left ..)
  let b := splice w k q (le_max_right ..)
  have ha : g.eval (fun i => x (p i)) = block g (fun i => x (a i)) 0 := by
    apply g.ext_prefix
    intro i hi
    change _ = x (if _ < w then _ else _)
    simp [w, Nat.lt_succ_of_lt hi]
  have hb : g.eval (fun i => x (q i)) = block g (fun i => x (b i)) 0 := by
    apply g.ext_prefix
    intro i hi
    change _ = x (if _ < w then _ else _)
    simp [w, Nat.lt_succ_of_lt hi]
  have hc : block g (fun i => x (a i)) 1 = block g (fun i => x (b i)) 1 := by
    apply g.ext_prefix
    intro i _
    change x (if _ < w then _ else _) = x (if _ < w then _ else _)
    simp [w, show ¬ g.width + 1 + i ≤ g.width by omega]
  exact ha.trans ((h a).trans (hc.trans ((h b).symm.trans hb.symm)))

end
end OMA.S_mo_425717.PrefixTest


namespace OMA.S_mo_425717
open PrefixTest
noncomputable section
open scoped Classical

structure PressData (X A : Type*) [LinearOrder X] where
  no : A
  yes : A
  different : no ≠ yes
  low : X
  club : Set X
  floor : X → X
  bound : X → X
  floor_le : ∀ x, floor x ≤ x
  floor_mem : ∀ x, floor x ≠ low → floor x ∈ club
  below_bound : ∀ x, x < bound (floor x)
  bad : X → Finset X → A
  no_local : ∀ v (b : ℕ ↪o X), (∀ i, b i < v) → ¬ Homogeneous (bad v) b
  f : Finset X → X
  regr : ∀ s, (∀ x ∈ s, x ∈ club ∧ x ≠ low) → ∀ x ∈ s, f s < x

namespace PressData
variable {X A : Type*} [LinearOrder X] (D : PressData X A)

private def tag (p : Prop) : A := if p then D.yes else D.no

private theorem tag_iff {P Q : Prop} : D.tag P = D.tag Q ↔ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [tag, hp, hq, D.different, D.different.symm]

private def unary (f : X → A) : PrefixTest X A :=
  ⟨1, fun x => f (x 0), fun _ _ h => congrArg _ (h 0 (by decide))⟩

private def pair (r : X → X → Prop) : PrefixTest X A :=
  ⟨2, fun x => D.tag (r (x 0) (x 1)), fun _ _ h => by rw [h 0 (by decide), h 1 (by decide)]⟩

private def op : ℕ → PrefixTest X X
  | 0 => ⟨1, fun x => D.floor (x 0), fun _ _ h => congrArg _ (h 0 (by decide))⟩
  | n + 1 => ⟨n, fun x => D.f (sample n x), fun _ _ h => congrArg _ (sample_congr h)⟩

private def test : ℕ → PrefixTest X A
  | 0 => D.pair (· = ·)
  | 1 => D.pair (· < ·)
  | 2 => unary (fun x => D.tag (x = D.low))
  | 3 => unary (fun x => D.tag (x ∈ D.club))
  | n + 4 => ⟨n + 1, fun x => D.bad (D.bound (D.floor (x 0))) (sample n (fun i => x (i+1))),
      fun x y h => by
        rw [h 0 (by omega)]
        exact congrArg _ (sample_congr fun i hi => h (i+1) (by omega))⟩

private abbrev IsGood (x : ℕ → X) := Good D.op D.test x

private theorem uniform_pair {x : ℕ → X} (hx : D.IsGood x) {a b i j : ℕ}
    (hab : a < b) (hij : i < j) :
    (x a = x b ↔ x i = x j) ∧ (x a < x b ↔ x i < x j) := by
  constructor
  · exact D.tag_iff.mp (hx.base 0 (firstTwo a b hab) (firstTwo i j hij))
  · exact D.tag_iff.mp (hx.base 1 (firstTwo a b hab) (firstTwo i j hij))

private theorem mono_or_constant [WellFoundedLT X] {x : ℕ → X} (hx : D.IsGood x) :
    StrictMono x ∨ ∀ i, x i = x 0 := by
  by_cases he : x 0 = x 1
  · right
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rfl
    · exact ((D.uniform_pair hx (by decide : 0 < 1) hi).1.mp he).symm
  by_cases hl : x 0 < x 1
  · exact Or.inl (fun _ _ h => (D.uniform_pair hx (by decide : 0 < 1) h).2.mp hl)
  · exfalso
    apply not_strictAnti_of_wellFoundedLT x
    intro i j hij
    have h := D.uniform_pair hx hij (by decide : 0 < 1)
    exact lt_of_le_of_ne (le_of_not_gt (fun hh => hl (h.2.mp hh))) (fun hh => he (h.1.mp hh.symm))

private theorem bad_bound {b : ℕ ↪o X} (hb : D.IsGood b)
    (hbound : ∀ i, b i < D.bound (D.floor (b 0))) : False := by
  let e := (jump 1).trans b
  apply D.no_local _ e (fun i => hbound _) 
  apply homogeneous_of_samples
  intro n p q
  have h := hb.base (n+4) (prepend p) (prepend q)
  change D.bad (D.bound (D.floor (b 0))) (sample n (fun i => b (p i + 1))) =
    D.bad (D.bound (D.floor (b 0))) (sample n (fun i => b (q i + 1))) at h
  simpa [e, jump, Nat.add_comm 1] using h

private theorem membership {b : ℕ ↪o X} (hb : D.IsGood b) (hzero : b 0 ∈ D.club) (i : ℕ) :
    b i ∈ D.club :=
  (D.tag_iff.mp (hb.base 3 (jump 0) (jump i))).mp (by simpa [jump] using hzero)

private theorem nonlow {b : ℕ ↪o X} (hb : D.IsGood b) (i : ℕ) : b i ≠ D.low := by
  intro hi
  have h (j : ℕ) : b j = D.low := by
    have he : D.tag (b (i+0) = D.low) = D.tag (b (j+0) = D.low) :=
      hb.base 2 (jump i) (jump j)
    simpa using (D.tag_iff.mp he).mp (by simpa using hi)
  exact (b.strictMono (Nat.lt_succ_self i)).ne ((h i).trans (h (i+1)).symm)

/-- Minimize the first member of a good increasing sequence. Regressive block
values would give a smaller good increasing sequence unless they are constant. -/
theorem press_down [WellFoundedLT X] (hex : ∃ b : ℕ ↪o X, D.IsGood b) :
    ∃ b : ℕ ↪o X, (∀ i, b i ∈ D.club) ∧ Homogeneous D.f b := by
  let S : Set X := {y | ∃ b : ℕ ↪o X, D.IsGood b ∧ b 0 = y}
  obtain ⟨initial, hi⟩ := hex
  have hS : S.Nonempty := ⟨_, initial, hi, rfl⟩
  obtain ⟨b, hb, hmin⟩ := wellFounded_lt.min_mem S hS
  have minimal (x : ℕ → X) (hx : D.IsGood x) (hm : StrictMono x) : b 0 ≤ x 0 := by
    rw [hmin]
    exact le_of_not_gt (wellFounded_lt.not_lt_min S (show x 0 ∈ S from
      ⟨OrderEmbedding.ofStrictMono x hm, hx, rfl⟩))
  have hp := hb.block 0
  have hfloor (i : ℕ) : block (D.op 0) b i = D.floor (b (2*i)) := by simp [op, block]
  have hf0 : D.floor (b 0) = b 0 := by
    rcases D.mono_or_constant hp with hmono | hconst
    · have h := minimal _ hp hmono
      rw [hfloor] at h
      simpa using le_antisymm (D.floor_le (b 0)) (by simpa using h)
    · exfalso
      apply D.bad_bound hb
      intro i
      have hh := hconst i
      simp only [hfloor, Nat.mul_zero] at hh
      have hu := D.below_bound (b (2*i))
      rw [hh] at hu
      exact lt_of_le_of_lt (b.monotone (by omega)) hu
  have hb0 : b 0 ∈ D.club := by
    have hm := D.floor_mem (b 0) (by rw [hf0]; exact D.nonlow hb 0)
    rwa [hf0] at hm
  have hall (i : ℕ) := D.membership hb hb0 i
  refine ⟨b, hall, homogeneous_of_samples D.f b ?_⟩
  intro n p q
  by_cases hz : n = 0
  · simp [hz, sample]
  let g := D.op (n+1)
  have hg : D.IsGood (block g b) := hb.block (n+1)
  have hconst : ∀ i, block g b i = block g b 0 := by
    rcases D.mono_or_constant hg with hmono | hc
    · exfalso
      have hmin' := minimal _ hg hmono
      have hraw : block g b 0 = D.f (sample n b) := by simp [g, op, block]
      rw [hraw] at hmin'
      apply (not_lt_of_ge hmin')
      apply D.regr
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨hall j, D.nonlow hb j⟩
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hz), rfl⟩
    · exact hc
  have hpair (r : ℕ ↪o ℕ) :
      block g (fun i => b (r i)) 0 = block g (fun i => b (r i)) 1 := by
    have hv := hb [n+1] 0 (RelEmbedding.refl _) r
    exact (D.tag_iff.mp hv).mp (hconst 1).symm
  exact equal_first_of_blocks g b hpair p q

theorem of_arrow {η : Ordinal} {α : Cardinal} (D : PressData η.ToType α.ord.ToType)
    (h : Arrow η Ordinal.omega0 α) (base : η.ToType) :
    ∃ b : ℕ ↪o η.ToType, (∀ i, b i ∈ D.club) ∧ Homogeneous D.f b :=
  D.press_down (PrefixTest.exists_good h base _ _)

end PressData
end
end OMA.S_mo_425717


namespace OMA.S_mo_425717

/-- Project down to the greatest club point at most x, using a supplied bottom
value when there is no such point. A fixed ordinal bound controls every fiber. -/
theorem club_floor {X : Type*} [LinearOrder X] [WellFoundedLT X] [NoMaxOrder X]
    (C : Set X) (hC : IsClub C) (low : X) (hlow : ∀ x, low ≤ x) :
    ∃ (floor bound : X → X), (∀ x, floor x ≤ x) ∧
      (∀ x, floor x ≠ low → floor x ∈ C) ∧ (∀ x, x < bound (floor x)) := by
  classical
  have hnext (x : X) : ∃ y ∈ C, x < y := by
    obtain ⟨z, hz⟩ := exists_gt x
    obtain ⟨y, hy, hzy⟩ := hC.isCofinal z
    exact ⟨y, hy, hz.trans_le hzy⟩
  choose bound hmem hbound using hnext
  let T (x : X) := C ∩ Set.Iic x
  have hupper (x : X) : x ∈ upperBounds (T x) := fun _ h => h.2
  let cap (x : X) := wellFounded_lt.min (upperBounds (T x)) ⟨x, hupper x⟩
  have hlub (x : X) : IsLUB (T x) (cap x) :=
    ⟨wellFounded_lt.min_mem _ _, fun _ h => le_of_not_gt (wellFounded_lt.not_lt_min _ h)⟩
  let floor (x : X) := if (T x).Nonempty then cap x else low
  refine ⟨floor, bound, ?_, ?_, ?_⟩
  · intro x
    dsimp [floor]
    split_ifs
    · exact (hlub x).2 (hupper x)
    · exact hlow x
  · intro x hne
    by_cases h : (T x).Nonempty
    · dsimp [floor]
      rw [if_pos h]
      exact hC.isLUB_mem Set.inter_subset_left h (hlub x)
    · exact False.elim (hne (if_neg h))
  · intro x
    by_contra! h
    have hin : bound (floor x) ∈ T x := ⟨hmem _, h⟩
    have hn : (T x).Nonempty := ⟨_, hin⟩
    have hfl : floor x = cap x := if_pos hn
    exact (not_lt_of_ge (((hlub x).1 hin).trans_eq hfl.symm)) (hbound _)

end OMA.S_mo_425717


namespace OMA.S_mo_425717
universe u

theorem firstQuestion :
    ∀ α η : Cardinal.{u}, 2 ≤ α →
      IsLeast {κ : Cardinal.{u} | Arrow κ.ord Ordinal.omega0 α} η →
      α < η ∧ ClubErdos η Ordinal.omega0 := by
  classical
  intro α η hα hk
  have hlt := alpha_lt_of_arrow hα hk.1
  have h_one : (1 : Ordinal.{u}) < α.ord := by
    simpa only [Cardinal.ord_one] using Cardinal.ord_lt_ord.mpr
      ((show (1 : Cardinal.{u}) < 2 by norm_num).trans_le hα)
  let no : α.ord.ToType := Ordinal.ToType.mk ⟨0, (show (0 : Ordinal) < 1 by simp).trans h_one⟩
  let yes : α.ord.ToType := Ordinal.ToType.mk ⟨1, h_one⟩
  have hdiff : no ≠ yes :=
    ((Ordinal.ToType.mk (o := α.ord)).strictMono (show (0 : Ordinal) < 1 by simp)).ne
  obtain ⟨e₀, _⟩ := hk.1 (fun _ => no)
  have hinf : Cardinal.aleph0 ≤ η := by
    simpa only [Cardinal.mk_toType, Ordinal.card_omega0, Cardinal.card_ord] using e₀.toEmbedding.cardinal_le
  have : NoMaxOrder η.ord.ToType := Cardinal.noMaxOrder hinf
  refine ⟨hlt, hinf, ?_⟩
  intro C hC f hreg
  have h0 : 0 < η.ord := (show (0 : Ordinal) < 1 by simp).trans (h_one.trans (Cardinal.ord_lt_ord.mpr hlt))
  let low : η.ord.ToType := Ordinal.ToType.mk ⟨0, h0⟩
  have hlow (x : η.ord.ToType) : low ≤ x := by
    apply (Ordinal.ToType.mk (o := η.ord)).symm.le_iff_le.mp
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨0,h0⟩)).val ≤ (x : Ordinal)
    rw [OrderIso.symm_apply_apply]
    exact bot_le
  have hpos (x : η.ord.ToType) (hx : x ≠ low) : (0 : Ordinal) < (x : Ordinal) := by
    have h := (Ordinal.ToType.mk (o := η.ord)).symm.strictMono (lt_of_le_of_ne (hlow x) hx.symm)
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨0,h0⟩)).val < (x : Ordinal) at h
    rwa [OrderIso.symm_apply_apply] at h
  obtain ⟨floor, bound, hfl, hmem, hbnd⟩ := club_floor C hC low hlow
  choose bad hbad using local_bad hk
  let F (s : Finset η.ord.ToType) := f (s.subtype (· ∈ C))
  have hF (s : Finset η.ord.ToType) (hs : ∀ x ∈ s, x ∈ C ∧ x ≠ low) :
      ∀ x ∈ s, F s < x := by
    intro x hx
    have h := hreg (s.subtype (· ∈ C)) (fun y hy => hpos y.val (hs _ (Finset.mem_subtype.mp hy)).2)
    exact h ⟨x, (hs x hx).1⟩ (Finset.mem_subtype.mpr hx)
  let D : PressData η.ord.ToType α.ord.ToType :=
    ⟨no, yes, hdiff, low, C, floor, bound, hfl, hmem, hbnd, bad, hbad, F, hF⟩
  obtain ⟨b, hbc, hhom⟩ := D.of_arrow hk.1 low
  let e : Ordinal.omega0.ToType ↪o η.ord.ToType := natOmegaIso.symm.toOrderEmbedding.trans b
  let d : Ordinal.omega0.ToType ↪o C :=
    OrderEmbedding.ofStrictMono (fun x => ⟨e x, hbc (natOmegaIso.symm x)⟩)
      (fun _ _ h => e.strictMono h)
  have hmap (s : Finset Ordinal.omega0.ToType) :
      (s.map e.toEmbedding).subtype (· ∈ C) = s.map d.toEmbedding := by
    apply Finset.map_injective (Function.Embedding.subtype _)
    rw [Finset.subtype_map_of_mem, Finset.map_map]
    · rfl
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      exact hbc _
  refine ⟨d, ?_⟩
  intro s t hst
  have hh := hhom (s.map natOmegaIso.symm.toEmbedding) (t.map natOmegaIso.symm.toEmbedding) (by simpa using hst)
  simp only [Finset.map_map] at hh
  change f ((s.map e.toEmbedding).subtype (· ∈ C)) = f ((t.map e.toEmbedding).subtype (· ∈ C)) at hh
  rwa [hmap, hmap] at hh

end OMA.S_mo_425717

theorem OMA.solution : type_of% @OMA.S_mo_425717.main := by
  exact ⟨OMA.S_mo_425717.firstQuestion, OMA.S_mo_425717.counterexample⟩
