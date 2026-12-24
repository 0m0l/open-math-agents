import OMAStatements.S_mo_515415
import Mathlib

open Cardinal
open scoped Cardinal

namespace OMA_H_S
open OMA.S_mo_515415

section basic
variable {D : Type} {E : Vote D} (hE : Ultra E)
include hE

lemma mono {A B : Test D} (h : ∀ s, A s → B s) (ha : E A) : E B := by
  have : (fun s => A s ∧ B s) = A := funext fun s => propext ⟨And.left, fun x => ⟨x, h s x⟩⟩
  exact ((hE.meet A B).1 (this.symm ▸ ha)).2

lemma both {A B : Test D} (ha : E A) (hb : E B) : E (fun s => A s ∧ B s) :=
  (hE.meet A B).2 ⟨ha, hb⟩

lemma cg {A B : Test D} (h : E (fun s => A s ↔ B s)) : E A ↔ E B :=
  ⟨fun ha => mono hE (fun s x => x.1.1 x.2) (both hE h ha),
   fun hb => mono hE (fun s x => x.1.2 x.2) (both hE h hb)⟩

lemma const (p : Prop) : E (fun _ => p) ↔ p := by
  by_cases hp : p
  · exact iff_of_true (mono hE (fun _ _ => hp) hE.top) hp
  · refine iff_of_false (fun h => ?_) hp
    exact (hE.neg (fun _ => True)).1 (mono hE (fun _ x => (hp x).elim) h) hE.top

lemma al {β : D → Type} {Φ : ∀ s, β s → Prop} (h : ∀ c : ∀ s, β s, E (fun s => Φ s (c s)))
    (ne : ∀ s, Nonempty (β s)) : E (fun s => ∀ x, Φ s x) := by
  classical
  by_contra hc
  have h1 := (hE.neg _).2 hc
  have : ∀ s, ∃ x : β s, (∃ y, ¬ Φ s y) → ¬ Φ s x := by
    intro s
    by_cases hh : ∃ y, ¬ Φ s y
    · obtain ⟨y, hy⟩ := hh
      exact ⟨y, fun _ => hy⟩
    · exact ⟨Classical.choice (ne s), fun h => (hh h).elim⟩
  choose c hc' using this
  have h2 : E (fun s => ¬ Φ s (c s)) := mono hE (fun s x => hc' s (not_forall.1 x)) h1
  exact (hE.neg _).1 h2 (h c)
end basic

section nf
variable {k : Cardinal.{0}} {J : Type} {E : Vote (Pt k J)} (hE : NF E)
include hE

lemma comp {T : Type} (ι : T ↪ J) (a : Set T) (ha : #a < k) (G : T → Test (Pt k J))
    (h : ∀ i ∈ a, E (G i)) : E (fun s => ∀ i ∈ a, G i s) := by
  have hu := hE.toUltra
  let a' : Pt k J := ⟨ι '' a, by rwa [mk_image_eq ι.injective]⟩
  let R : J → Test (Pt k J) := fun j s => ∀ i ∈ a, ι i = j → G i s
  have hR : ∀ j, E (R j) := by
    intro j
    by_cases hj : ∃ i ∈ a, ι i = j
    · obtain ⟨i, hi, e⟩ := hj
      refine mono hu (fun s x i' _ e' => ?_) (h i hi)
      have : i' = i := ι.injective (e'.trans e.symm)
      exact this ▸ x
    · exact mono hu (fun s _ i hi e => (hj ⟨i, hi, e⟩).elim) hu.top
  refine mono hu (fun s x i hi => ?_) (both hu (hE.cone a') (hE.diag R))
  exact x.2 (ι i) (x.1 ⟨i, hi, rfl⟩) (hR _) i hi rfl

lemma regr (G : J → Test (Pt k J)) (h : E (fun s => ∃ j ∈ s.val, G j s)) : ∃ j, E (G j) := by
  have hu := hE.toUltra
  by_contra hc
  have hR : ∀ j, E (fun s => ¬ G j s) := fun j => (hu.neg _).2 (fun x => hc ⟨j, x⟩)
  have := mono hu (B := fun _ => False) (fun s x => by
    obtain ⟨j, hj, g⟩ := x.1
    exact x.2 j hj (hR j) g) (both hu h (hE.diag (fun j s => ¬ G j s)))
  exact (const hu False).1 this

variable {I : Type} (ι : I ↪ J) (e : k.out ↪ I)

def pj (s : Pt k J) : Pt k I :=
  ⟨ι ⁻¹' s.val, lt_of_le_of_lt (mk_preimage_of_injective _ _ ι.injective) s.2⟩

def dd (x a : Pt k I) : Prop := a.val ⊆ x.val ∧ #a.val < #{c : k.out | e c ∈ x.val}

lemma fine (lim : ∀ m < k, Order.succ m < k) (a : Pt k I) : E (fun s => dd e (pj ι s) a) := by
  have hu := hE.toUltra
  have h1 : E (fun s => ∀ i ∈ a.val, ι i ∈ s.val) := by
    refine comp hE ι a.val a.2 (fun i s => ι i ∈ s.val) (fun i _ => ?_)
    refine mono hu (fun s x => x (Set.mem_singleton (ι i))) (hE.cone ⟨{ι i}, ?_⟩)
    rw [mk_singleton]
    have h0 : 0 < k := lt_of_le_of_lt zero_le a.2
    simpa using lim 0 h0
  have hs := lim _ a.2
  have : Order.succ #a.val ≤ #(k.out) := by rw [mk_out]; exact hs.le
  obtain ⟨S, hS⟩ := le_mk_iff_exists_set.1 this
  have h2 : E (fun s => ∀ c ∈ S, ι (e c) ∈ s.val) := by
    refine comp hE (e.trans ι) S (hS ▸ hs) (fun c s => ι (e c) ∈ s.val) (fun c _ => ?_)
    let y : Pt k J := ⟨{ι (e c)}, by
      rw [mk_singleton]
      have h0 : 0 < k := lt_of_le_of_lt zero_le a.2
      simpa using lim 0 h0⟩
    exact mono hu (fun s x => x (Set.mem_singleton (ι (e c)))) (hE.cone y)
  refine mono hu (fun s x => ?_) (both hu h1 h2)
  refine ⟨x.1, lt_of_lt_of_le (Order.lt_succ _) ?_⟩
  rw [← hS]
  exact mk_le_mk_of_subset (fun c hc => x.2 c hc)

lemma reg (f : Pt k J → Pt k I) (h : E (fun s => dd e (pj ι s) (f s))) :
    ∃ a, E (fun s => f s = a) := by
  classical
  have hu := hE.toUltra
  let a : Set I := {i | E (fun s => i ∈ (f s).val)}
  have ha : #a < k := by
    by_contra hc
    have : #(k.out) ≤ #a := by rw [mk_out]; exact not_lt.1 hc
    obtain ⟨g⟩ := this
    let R : J → Test (Pt k J) := fun j s => ∀ c, ι (e c) = j → (g c).1 ∈ (f s).val
    have hR : ∀ j, E (R j) := by
      intro j
      by_cases hj : ∃ c, ι (e c) = j
      · obtain ⟨c, hc⟩ := hj
        refine mono hu (fun s x c' hc' => ?_) (g c).2
        have : c' = c := e.injective (ι.injective (hc'.trans hc.symm))
        exact this ▸ x
      · exact mono hu (fun s _ c hc => (hj ⟨c, hc⟩).elim) hu.top
    have := mono hu (B := fun _ => False) (fun s x => by
      have inj : #{c : k.out | e c ∈ (pj ι s).val} ≤ #(f s).val := by
        refine mk_le_of_injective (f := fun c => (⟨(g c.1).1, x.2 _ c.2 (hR _) c.1 rfl⟩ : (f s).val)) ?_
        intro c c' hcc
        have := Subtype.mk.inj hcc
        exact Subtype.ext (g.injective (Subtype.ext this))
      exact absurd x.1.2 (not_lt.2 inj)) (both hu h (hE.diag R))
    exact (const hu False).1 this
  refine ⟨⟨a, ha⟩, ?_⟩
  have h1 : E (fun s => ∀ i ∈ a, i ∈ (f s).val) :=
    comp hE ι a ha (fun i s => i ∈ (f s).val) (fun i hi => hi)
  have h2 : E (fun s => (f s).val ⊆ a) := by
    by_contra hc
    have h3 := (hu.neg _).2 hc
    have h4 : E (fun s => ∃ j ∈ s.val, ∃ i, ι i = j ∧ i ∈ (f s).val ∧ i ∉ a) := by
      refine mono hu (fun s x => ?_) (both hu h h3)
      obtain ⟨i, hi, hn⟩ := Set.not_subset.1 x.2
      exact ⟨ι i, x.1.1 hi, i, rfl, hi, hn⟩
    obtain ⟨j, hj⟩ := regr hE (fun j s => ∃ i, ι i = j ∧ i ∈ (f s).val ∧ i ∉ a) h4
    by_cases hx : ∃ i, ι i = j ∧ i ∉ a
    · obtain ⟨i, hi, hn⟩ := hx
      apply hn
      refine mono hu (fun s x => ?_) hj
      obtain ⟨i', hi', m, _⟩ := x
      have : i' = i := ι.injective (hi'.trans hi.symm)
      exact this ▸ m
    · have := mono hu (B := fun _ => False) (fun s x => by
        obtain ⟨i, hi, _, hn⟩ := x
        exact hx ⟨i, hi, hn⟩) hj
      exact (const hu False).1 this
  refine mono hu (fun s x => ?_) (both hu h1 h2)
  exact Subtype.ext (Set.Subset.antisymm x.2 x.1)
end nf

lemma limit {k : Cardinal.{0}} (hk : Super k) : ∀ m < k, Order.succ m < k := by
  classical
  intro m hm
  by_contra hc
  have hks : k = Order.succ m := le_antisymm (not_lt.1 hc) (Order.succ_le_of_lt hm)
  have hinf : ℵ₀ ≤ m := by
    have := hk.1
    rw [hks] at this
    exact Order.lt_succ_iff.1 this
  let K := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨E, hE⟩ := hk.2 K
  have hu := hE.toUltra
  have hIic : ∀ c : K, #(Set.Iic c) ≤ m := by
    intro c
    have h1 : #(Set.Iio c) ≤ m := by
      have := Cardinal.mk_Iio_ord_toType c
      exact Order.lt_succ_iff.1 (hks ▸ this)
    rw [← Set.Iio_insert]
    refine le_trans mk_insert_le ?_
    refine le_trans (add_le_add h1 (one_le_aleph0.trans hinf)) ?_
    rw [add_eq_self hinf]
  have hcx : ∀ x : Pt k K, ∃ c : K, ∀ b ∈ x.val, b < c := by
    intro x
    have hx : #x.val ≤ m := Order.lt_succ_iff.1 (hks ▸ x.2)
    have hun : #(⋃ b ∈ x.val, Set.Iic b) ≤ m := by
      refine le_trans (mk_biUnion_le _ _) ?_
      refine le_trans (mul_le_mul' hx (ciSup_le' fun b => hIic b.1)) ?_
      rw [mul_eq_self hinf]
    have : (⋃ b ∈ x.val, Set.Iic b) ≠ Set.univ := by
      intro h
      rw [h, mk_univ, hK] at hun
      exact absurd hun (not_le.2 hm)
    obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 this
    refine ⟨c, fun b hb => ?_⟩
    by_contra h
    exact hc (Set.mem_biUnion hb (not_lt.1 h))
  choose cx hcx using hcx
  have hmk : m ≤ #K := by rw [hK]; exact hm.le
  have hφ : ∀ c : K, Nonempty (Set.Iio c ↪ m.out) := by
    intro c
    have : #(Set.Iio c) ≤ #(m.out) := by
      rw [mk_out]
      exact le_trans (mk_le_mk_of_subset Set.Iio_subset_Iic_self) (hIic c)
    exact this
  let φ := fun c => Classical.choice (hφ c)
  obtain ⟨ι⟩ : Nonempty (m.out ↪ K) := by
    have : #(m.out) ≤ #K := by rw [mk_out]; exact hmk
    exact this
  have key : ∀ b : K, ∃ z : m.out, E (fun x => ∃ h : b < cx x, φ (cx x) ⟨b, h⟩ = z) := by
    intro b
    by_contra hn
    have hb : E (fun x => b < cx x) := by
      have h1 : #({b} : Set K) < k := by
        rw [mk_singleton]
        exact lt_of_le_of_lt (one_le_aleph0) hk.1
      exact mono hu (fun x h => hcx x b (h (Set.mem_singleton b))) (hE.cone ⟨{b}, h1⟩)
    have hall := comp hE ι Set.univ (by rw [mk_univ, mk_out]; exact hm)
      (fun z x => ¬ ∃ h : b < cx x, φ (cx x) ⟨b, h⟩ = z)
      (fun z _ => (hu.neg _).2 (fun h => hn ⟨z, h⟩))
    have := mono hu (B := fun _ => False) (fun x h =>
      h.2 (φ (cx x) ⟨b, h.1⟩) (Set.mem_univ _) ⟨h.1, rfl⟩) (both hu hb hall)
    exact (const hu False).1 this
  choose z hz using key
  have inj : Function.Injective z := by
    intro b b' h
    by_contra hne
    have := mono hu (B := fun _ => False) (fun x hx => by
      obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := hx
      have := (φ (cx x)).injective (e1.trans (h.trans e2.symm))
      exact hne (Subtype.mk.inj this)) (both hu (hz b) (hz b'))
    exact (const hu False).1 this
  have := mk_le_of_injective inj
  rw [hK, mk_out] at this
  exact absurd this (not_le.2 hm)

variable {k : Cardinal.{0}} {I : Type} (e : k.out ↪ I)

def Inv (x : Pt k I) (V : Vote (Pt k I)) : Prop :=
  ∀ A B : Test (Pt k I), (∀ a, dd e x a → (A a ↔ B a)) → (V A ↔ V B)

structure Loc (x : Pt k I) (V : Vote (Pt k I)) : Prop where
  inv : Inv e x V
  top : V (fun _ => True)
  neg : ∀ A : Test (Pt k I), V (fun s => ¬ A s) ↔ ¬ V A
  meet : ∀ A B : Test (Pt k I), V (fun s => A s ∧ B s) ↔ V A ∧ V B
  cone : ∀ a, dd e x a → V (fun s => a.val ⊆ s.val)
  diag : ∀ R : I → Test (Pt k I), V (fun s => ∀ i ∈ s.val, V (R i) → R i s)

def LB (x : Pt k I) (V V' : Vote (Pt k I)) : Prop :=
  ∃ F : Pt k I → Vote (Pt k I), (∀ y, Inv e y (F y)) ∧ ∀ A, V A ↔ V' (fun y => F y A)

def Bad (x : Pt k I) (T : I → Vote (Pt k I)) : Prop :=
  (∀ i ∈ x.val, Loc e x (T i)) ∧ ∀ V', Loc e x V' → ∃ i ∈ x.val, ¬ LB e x (T i) V'

lemma dd_trans {x y a : Pt k I} (h : dd e x y) (h' : dd e y a) : dd e x a :=
  ⟨h'.1.trans h.1, lt_of_lt_of_le h'.2 (mk_le_mk_of_subset (fun c hc => h.1 hc))⟩

include e in
lemma above (hk : Super k) (U : I → MeasureNF k I) :
    ∃ W : MeasureNF k I, ∀ i, Below (U i).val W.val := by
  classical
  by_contra hbad
  have lim := limit hk
  let J := I ⊕ (Pt k I ⊕ Set (Pt k I))
  obtain ⟨E, hE⟩ := hk.2 J
  have hu := hE.toUltra
  let ι : I ↪ J := ⟨Sum.inl, Sum.inl_injective⟩
  have ptJ : ∀ j : J, E (fun s => j ∈ s.val) := by
    intro j
    have h1 : #({j} : Set J) < k := by
      rw [mk_singleton]
      exact lt_of_le_of_lt one_le_aleph0 hk.1
    exact mono hu (fun s h => h (Set.mem_singleton j)) (hE.cone ⟨{j}, h1⟩)
  have H : E (fun s => ∀ y, dd e (pj ι s) y → Sum.inr (Sum.inl y) ∈ s.val) := by
    refine al hu (β := fun _ => Pt k I)
      (Φ := fun s y => dd e (pj ι s) y → Sum.inr (Sum.inl y) ∈ s.val) (fun f => ?_)
      (fun s => ⟨pj ι s⟩)
    by_contra hc
    have h1 := (hu.neg _).2 hc
    have h2 : E (fun s => dd e (pj ι s) (f s)) := mono hu (fun s x => (Classical.not_imp.1 x).1) h1
    obtain ⟨a, ha⟩ := reg hE ι e f h2
    have := mono hu (B := fun _ => False) (fun s x => by
      apply (Classical.not_imp.1 x.1.1).2
      rw [x.1.2]; exact x.2) (both hu (both hu h1 ha) (ptJ (Sum.inr (Sum.inl a))))
    exact (const hu False).1 this
  have H2 : ∀ G : Pt k J → Pt k I → Prop,
      E (fun s => ∀ y, dd e (pj ι s) y → (G s y ↔ E (fun s' => G s' y))) := by
    intro G
    let R : J → Test (Pt k J) := fun j s =>
      ∀ y, j = Sum.inr (Sum.inl y) → (G s y ↔ E (fun s' => G s' y))
    have hR : ∀ j, E (R j) := by
      intro j
      by_cases hj : ∃ y : Pt k I, j = Sum.inr (Sum.inl y)
      · obtain ⟨y, rfl⟩ := hj
        have : E (fun s => G s y ↔ E (fun s' => G s' y)) := by
          by_cases h : E (fun s' => G s' y)
          · exact mono hu (fun s x => iff_of_true x h) h
          · exact mono hu (fun s x => iff_of_false x h) ((hu.neg _).2 h)
        refine mono hu (fun s x y' hy => ?_) this
        have : y = y' := Sum.inl_injective (Sum.inr_injective hy)
        exact this ▸ x
      · exact mono hu (fun s _ y hy => (hj ⟨y, hy⟩).elim) hu.top
    refine mono hu (fun s x y hy => ?_) (both hu H (hE.diag R))
    exact x.2 _ (x.1 y hy) (hR _) y rfl
  let loc : Pt k J → Vote (Pt k I) → Vote (Pt k I) := fun s V C =>
    ∃ B : Test (Pt k I), Sum.inr (Sum.inr B) ∈ s.val ∧ (∀ a, dd e (pj ι s) a → (B a ↔ C a)) ∧ V B
  have linv : ∀ s V, Inv e (pj ι s) (loc s V) := by
    intro s V A B h
    constructor
    · rintro ⟨C, h1, h2, h3⟩
      exact ⟨C, h1, fun a ha => (h2 a ha).trans (h a ha), h3⟩
    · rintro ⟨C, h1, h2, h3⟩
      exact ⟨C, h1, fun a ha => (h2 a ha).trans (h a ha).symm, h3⟩
  have L0 : E (fun s => ∀ p : Set (Pt k I) × Set (Pt k I), Sum.inr (Sum.inr p.1) ∈ s.val →
      Sum.inr (Sum.inr p.2) ∈ s.val → (∀ a, dd e (pj ι s) a → (p.1 a ↔ p.2 a)) → p.1 = p.2) := by
    refine al hu (β := fun _ => Set (Pt k I) × Set (Pt k I))
      (Φ := fun s p => Sum.inr (Sum.inr p.1) ∈ s.val →
      Sum.inr (Sum.inr p.2) ∈ s.val → (∀ a, dd e (pj ι s) a → (p.1 a ↔ p.2 a)) → p.1 = p.2)
      (fun p => ?_) (fun s => ⟨(∅, ∅)⟩)
    by_contra hc
    have h1 := (hu.neg _).2 hc
    simp only [Classical.not_imp] at h1
    have get : ∀ q : Pt k J → Set (Pt k I), E (fun s => Sum.inr (Sum.inr (q s)) ∈ s.val) →
        ∃ B, E (fun s => q s = B) := by
      intro q hq
      obtain ⟨j, hj⟩ := regr hE (fun j s => j = Sum.inr (Sum.inr (q s)))
        (mono hu (fun s x => ⟨_, x, rfl⟩) hq)
      by_cases h : ∃ B : Set (Pt k I), j = Sum.inr (Sum.inr B)
      · obtain ⟨B, rfl⟩ := h
        exact ⟨B, mono hu (fun s x => (Sum.inr_injective (Sum.inr_injective x)).symm) hj⟩
      · have := mono hu (B := fun _ => False) (fun s x => h ⟨_, x⟩) hj
        exact ((const hu False).1 this).elim
    obtain ⟨B, hB⟩ := get (fun s => (p s).1) (mono hu (fun s x => x.1) h1)
    obtain ⟨C, hC⟩ := get (fun s => (p s).2) (mono hu (fun s x => x.2.1) h1)
    by_cases hBC : B = C
    · have := mono hu (B := fun _ => False) (fun s x => by
        apply x.1.1.2.2.2
        rw [x.1.2, x.2, hBC]) (both hu (both hu h1 hB) hC)
      exact (const hu False).1 this
    · obtain ⟨a, ha⟩ : ∃ a, ¬ (B a ↔ C a) := by
        by_contra h
        push Not at h
        exact hBC (Set.ext h)
      have := mono hu (B := fun _ => False) (fun s x => by
        apply ha
        have := x.1.1.1.2.2.1 a x.2
        rwa [x.1.1.2, x.1.2] at this) (both hu (both hu (both hu h1 hB) hC) (fine hE ι e lim a))
      exact (const hu False).1 this
  have Los : ∀ (V : Vote (Pt k I)) (C : Pt k J → Test (Pt k I)),
      E (fun s => loc s V (C s) ↔ V (fun a => E (fun s' => C s' a))) := by
    intro V C
    let A : Test (Pt k I) := fun a => E (fun s' => C s' a)
    refine mono hu (fun s x => ?_) (both hu (both hu L0 (ptJ (Sum.inr (Sum.inr A))))
      (H2 (fun s a => C s a)))
    obtain ⟨⟨l0, mA⟩, hC⟩ := x
    have hAC : ∀ a, dd e (pj ι s) a → (A a ↔ C s a) := fun a ha => (hC a ha).symm
    constructor
    · rintro ⟨B, h1, h2, h3⟩
      have : B = A := l0 (B, A) h1 mA (fun a ha => (h2 a ha).trans (hAC a ha).symm)
      rw [this] at h3; exact h3
    · intro h
      exact ⟨A, mA, hAC, h⟩
  have Los' : ∀ (V : Vote (Pt k I)) (C : Pt k J → Test (Pt k I)),
      E (fun s => loc s V (C s)) ↔ V (fun a => E (fun s' => C s' a)) := fun V C =>
    (cg hu (Los V C)).trans (const hu _)
  have LosC : ∀ (V : Vote (Pt k I)) (C : Test (Pt k I)), E (fun s => loc s V C) ↔ V C := by
    intro V C
    have h := Los' V (fun _ => C)
    have : (fun a => E (fun _ => C a)) = C := funext fun a => propext (const hu _)
    rwa [this] at h
  have LOC : ∀ V : Vote (Pt k I), NF V → E (fun s => Loc e (pj ι s) (loc s V)) := by
    intro V hV
    have vu := hV.toUltra
    have htop : E (fun s => loc s V (fun _ => True)) := (LosC V _).2 vu.top
    have hneg : E (fun s => ∀ A : Test (Pt k I),
        loc s V (fun t => ¬ A t) ↔ ¬ loc s V A) := by
      refine al hu (β := fun _ => Test (Pt k I))
        (Φ := fun s A => loc s V (fun t => ¬ A t) ↔ ¬ loc s V A) (fun A => ?_)
        (fun _ => ⟨fun _ => True⟩)
      have h1 := Los V (fun s t => ¬ A s t)
      have h2 := Los V A
      have : (fun a => E (fun s' => ¬ A s' a)) = (fun a => ¬ E (fun s' => A s' a)) :=
        funext fun a => propext (hu.neg _)
      rw [this] at h1
      refine mono hu (fun s x => ?_) (both hu h1 h2)
      rw [x.1, x.2]
      exact vu.neg _
    have hmeet : E (fun s => ∀ p : Test (Pt k I) × Test (Pt k I),
        loc s V (fun t => p.1 t ∧ p.2 t) ↔ loc s V p.1 ∧ loc s V p.2) := by
      refine al hu (β := fun _ => Test (Pt k I) × Test (Pt k I))
        (Φ := fun s p => loc s V (fun t => p.1 t ∧ p.2 t) ↔ loc s V p.1 ∧ loc s V p.2)
        (fun p => ?_) (fun _ => ⟨(fun _ => True, fun _ => True)⟩)
      have h1 := Los V (fun s t => (p s).1 t ∧ (p s).2 t)
      have h2 := Los V (fun s => (p s).1)
      have h3 := Los V (fun s => (p s).2)
      have : (fun a => E (fun s' => (p s').1 a ∧ (p s').2 a)) =
          (fun a => E (fun s' => (p s').1 a) ∧ E (fun s' => (p s').2 a)) :=
        funext fun a => propext (hu.meet _ _)
      rw [this] at h1
      refine mono hu (fun s x => ?_) (both hu (both hu h1 h2) h3)
      rw [x.1.1, x.1.2, x.2]
      exact vu.meet _ _
    have hcone : E (fun s => ∀ a, dd e (pj ι s) a → loc s V (fun t => a.val ⊆ t.val)) := by
      refine al hu (β := fun _ => Pt k I)
        (Φ := fun s a => dd e (pj ι s) a → loc s V (fun t => a.val ⊆ t.val)) (fun f => ?_)
        (fun s => ⟨pj ι s⟩)
      by_contra hc
      have h1 := (hu.neg _).2 hc
      have h2 : E (fun s => dd e (pj ι s) (f s)) :=
        mono hu (fun s x => (Classical.not_imp.1 x).1) h1
      obtain ⟨a, ha⟩ := reg hE ι e f h2
      have h3 : E (fun s => loc s V (fun t => a.val ⊆ t.val)) := (LosC V _).2 (hV.cone a)
      have := mono hu (B := fun _ => False) (fun s x => by
        apply (Classical.not_imp.1 x.1.1).2
        rw [x.1.2]; exact x.2) (both hu (both hu h1 ha) h3)
      exact (const hu False).1 this
    have hdiag : E (fun s => ∀ R : I → Test (Pt k I),
        loc s V (fun t => ∀ i ∈ t.val, loc s V (R i) → R i t)) := by
      refine al hu (β := fun _ => I → Test (Pt k I))
        (Φ := fun s R => loc s V (fun t => ∀ i ∈ t.val, loc s V (R i) → R i t)) (fun R => ?_)
        (fun _ => ⟨fun _ _ => True⟩)
      rw [Los' V (fun s t => ∀ i ∈ t.val, loc s V (R s i) → R s i t)]
      let R' : I → Test (Pt k I) := fun i t => E (fun s => R s i t)
      refine mono vu (fun t x => ?_) (hV.diag R')
      have h1 := comp hE ι t.val t.2
        (fun i s => (loc s V (R s i) ↔ V (R' i)) ∧ (R s i t ↔ R' i t)) (fun i _ => by
          refine both hu (Los V (fun s => R s i)) ?_
          by_cases h : E (fun s => R s i t)
          · exact mono hu (fun s x => iff_of_true x h) h
          · exact mono hu (fun s x => iff_of_false x h) ((hu.neg _).2 h))
      refine mono hu (fun s y i hi hl => ?_) h1
      exact (y i hi).2.2 (x i hi ((y i hi).1.1 hl))
    refine mono hu (fun s x => ?_) (both hu htop (both hu hneg (both hu hmeet (both hu hcone hdiag))))
    obtain ⟨a, b, c, d, f⟩ := x
    exact ⟨linv s V, a, b, fun A B => c (A, B), d, f⟩
  have allI : E (fun s => ∀ i ∈ (pj ι s).val, Loc e (pj ι s) (loc s (U i).val)) := by
    let R : J → Test (Pt k J) := fun j s => ∀ i, j = Sum.inl i → Loc e (pj ι s) (loc s (U i).val)
    have hR : ∀ j, E (R j) := by
      intro j
      by_cases hj : ∃ i : I, j = Sum.inl i
      · obtain ⟨i, rfl⟩ := hj
        refine mono hu (fun s x i' hi => ?_) (LOC (U i).val (U i).2)
        have : i = i' := Sum.inl_injective hi
        exact this ▸ x
      · exact mono hu (fun s _ i hi => (hj ⟨i, hi⟩).elim) hu.top
    refine mono hu (fun s x i hi => ?_) (hE.diag R)
    exact x _ hi (hR _) i rfl
  have BAD : E (fun s => Bad e (pj ι s) (fun i => loc s (U i).val)) := by
    have second : E (fun s => ∀ V', Loc e (pj ι s) V' →
        ∃ i ∈ (pj ι s).val, ¬ LB e (pj ι s) (loc s (U i).val) V') := by
      by_contra hc
      have h1 := (hu.neg _).2 hc
      have ch : ∀ s : Pt k J, ∃ V' : Vote (Pt k I), (¬ ∀ V', Loc e (pj ι s) V' →
          ∃ i ∈ (pj ι s).val, ¬ LB e (pj ι s) (loc s (U i).val) V') →
          Loc e (pj ι s) V' ∧ ∀ i ∈ (pj ι s).val, LB e (pj ι s) (loc s (U i).val) V' := by
        intro s
        by_cases h : ∀ V', Loc e (pj ι s) V' →
            ∃ i ∈ (pj ι s).val, ¬ LB e (pj ι s) (loc s (U i).val) V'
        · exact ⟨fun _ => True, fun x => (x h).elim⟩
        · push Not at h
          obtain ⟨V', hV'⟩ := h
          exact ⟨V', fun _ => hV'⟩
      choose V' hV' using ch
      have h2 : E (fun s => Loc e (pj ι s) (V' s) ∧
          ∀ i ∈ (pj ι s).val, LB e (pj ι s) (loc s (U i).val) (V' s)) := mono hu (fun s x => hV' s x) h1
      let W' : Vote (Pt k I) := fun B => E (fun s => V' s B)
      have hW' : NF W' := by
        refine { top := ?_, neg := ?_, meet := ?_, cone := ?_, diag := ?_ }
        · exact mono hu (fun s x => x.1.top) h2
        · intro A
          refine (cg hu ?_).trans (hu.neg _)
          exact mono hu (fun s x => x.1.neg A) h2
        · intro A B
          refine (cg hu ?_).trans (hu.meet _ _)
          exact mono hu (fun s x => x.1.meet A B) h2
        · intro a
          exact mono hu (fun s x => x.1.1.cone a x.2) (both hu h2 (fine hE ι e lim a))
        · intro R
          change E (fun s => V' s (fun t => ∀ i ∈ t.val, W' (R i) → R i t))
          have h3 : E (fun s => ∀ i ∈ (pj ι s).val, (V' s (R i) ↔ W' (R i))) := by
            let Q : J → Test (Pt k J) := fun j s => ∀ i, j = Sum.inl i → (V' s (R i) ↔ W' (R i))
            have hQ : ∀ j, E (Q j) := by
              intro j
              by_cases hj : ∃ i : I, j = Sum.inl i
              · obtain ⟨i, rfl⟩ := hj
                have : E (fun s => V' s (R i) ↔ W' (R i)) := by
                  by_cases h : W' (R i)
                  · exact mono hu (fun s x => iff_of_true x h) h
                  · exact mono hu (fun s x => iff_of_false x h) ((hu.neg _).2 h)
                refine mono hu (fun s x i' hi => ?_) this
                have : i = i' := Sum.inl_injective hi
                exact this ▸ x
              · exact mono hu (fun s _ i hi => (hj ⟨i, hi⟩).elim) hu.top
            refine mono hu (fun s x i hi => ?_) (hE.diag Q)
            exact x _ hi (hQ _) i rfl
          refine mono hu (fun s x => ?_) (both hu h2 h3)
          obtain ⟨⟨hl, _⟩, h4⟩ := x
          refine (hl.inv _ _ (fun t ht => ?_)).1 (hl.diag R)
          exact forall₂_congr (fun i hi => by rw [h4 i (ht.1 hi)])
      apply hbad
      refine ⟨⟨W', hW'⟩, fun i => ?_⟩
      have ch2 : ∀ s : Pt k J, ∃ F : Pt k I → Vote (Pt k I), (∀ y, Inv e y (F y)) ∧
          (LB e (pj ι s) (loc s (U i).val) (V' s) →
            ∀ A, loc s (U i).val A ↔ V' s (fun y => F y A)) := by
        intro s
        by_cases h : LB e (pj ι s) (loc s (U i).val) (V' s)
        · obtain ⟨F, a, b⟩ := h
          exact ⟨F, a, fun _ => b⟩
        · exact ⟨fun _ _ => True, fun _ _ _ _ => Iff.rfl, fun x => (h x).elim⟩
      choose F hF1 hF2 using ch2
      refine ⟨dd e, fun y A => E (fun s => F s y A), ?_, ?_, ?_, ?_⟩
      · intro a
        exact fine hW' (Function.Embedding.refl I) e lim a
      · intro f hf
        exact reg hW' (Function.Embedding.refl I) e f hf
      · intro y A B h
        exact cg hu (mono hu (fun s _ => hF1 s y A B h) hu.top)
      · intro A
        change (U i).val A ↔ E (fun s => V' s (fun y => E (fun s' => F s' y A)))
        refine (LosC (U i).val A).symm.trans (cg hu ?_)
        refine mono hu (fun s x => ?_) (both hu (both hu h2 (ptJ (Sum.inl i))) (H2 (fun s y => F s y A)))
        obtain ⟨⟨⟨hl, hlb⟩, hi⟩, hG⟩ := x
        rw [hF2 s (hlb i hi) A]
        exact hl.inv _ _ (fun y hy => hG y hy)
    exact both hu allI second
  have exB : E (fun s => ∃ T, Bad e (pj ι s) T) := mono hu (fun s x => ⟨_, x⟩) BAD
  let T : Pt k I → I → Vote (Pt k I) := fun x i =>
    if h : (∃ T, Bad e x T) ∧ i ∈ x.val then h.1.choose i else fun _ => False
  have Tinv : ∀ x i, Inv e x (T x i) := by
    intro x i
    by_cases h : (∃ T, Bad e x T) ∧ i ∈ x.val
    · have : T x i = h.1.choose i := dif_pos h
      rw [this]
      exact (h.1.choose_spec.1 i h.2).inv
    · have : T x i = fun _ => False := dif_neg h
      rw [this]
      exact fun _ _ _ => Iff.rfl
  let W : Vote (Pt k I) := fun B => E (fun s => B (pj ι s))
  have hW : NF W := by
    refine { top := hu.top, neg := fun A => hu.neg _, meet := fun A B => hu.meet _ _,
             cone := ?_, diag := ?_ }
    · intro a
      exact mono hu (fun s x => x.1) (fine hE ι e lim a)
    · intro R
      let R' : J → Test (Pt k J) := fun j s => ∀ i, j = Sum.inl i → W (R i) → R i (pj ι s)
      have hR : ∀ j, E (R' j) := by
        intro j
        by_cases hj : ∃ i : I, j = Sum.inl i
        · obtain ⟨i, rfl⟩ := hj
          by_cases h : W (R i)
          · refine mono hu (fun s x i' hi _ => ?_) h
            have : i = i' := Sum.inl_injective hi
            exact this ▸ x
          · refine mono hu (fun s _ i' hi h' => ?_) hu.top
            have : i = i' := Sum.inl_injective hi
            exact (h (this ▸ h')).elim
        · exact mono hu (fun s _ i hi => (hj ⟨i, hi⟩).elim) hu.top
      refine mono hu (fun s x i hi hw => ?_) (hE.diag R')
      exact x _ hi (hR _) i rfl hw
  have NOT : E (fun s => ∃ j ∈ s.val, ∀ i, j = Sum.inl i →
      ¬ LB e (pj ι s) (T (pj ι s) i) (loc s W)) := by
    refine mono hu (fun s x => ?_) (both hu exB (LOC W hW))
    obtain ⟨h, hl⟩ := x
    obtain ⟨i, hi, hn⟩ := h.choose_spec.2 _ hl
    refine ⟨Sum.inl i, hi, fun i' hi' => ?_⟩
    have : i = i' := Sum.inl_injective hi'
    subst this
    have : T (pj ι s) i = h.choose i := dif_pos ⟨h, hi⟩
    rwa [this]
  obtain ⟨j, hj⟩ := regr hE (fun j s => ∀ i, j = Sum.inl i →
      ¬ LB e (pj ι s) (T (pj ι s) i) (loc s W)) NOT
  obtain ⟨j', hj'⟩ := regr hE (fun j' s => j' = j) (by
    refine mono hu (fun s x => ?_) (both hu (ptJ j) hj)
    exact ⟨j, x.1, rfl⟩)
  have hI : ∃ i : I, j = Sum.inl i := by
    have : E (fun s => ∃ j ∈ s.val, (∃ i : I, j = Sum.inl i) ∧ ∀ i, j = Sum.inl i →
        ¬ LB e (pj ι s) (T (pj ι s) i) (loc s W)) := by
      refine mono hu (fun s x => ?_) (both hu exB (LOC W hW))
      obtain ⟨h, hl⟩ := x
      obtain ⟨i, hi, hn⟩ := h.choose_spec.2 _ hl
      refine ⟨Sum.inl i, hi, ⟨i, rfl⟩, fun i' hi' => ?_⟩
      have : i = i' := Sum.inl_injective hi'
      subst this
      have : T (pj ι s) i = h.choose i := dif_pos ⟨h, hi⟩
      rwa [this]
    obtain ⟨j2, hj2⟩ := regr hE _ this
    by_cases h : ∃ i : I, j2 = Sum.inl i
    · obtain ⟨i, rfl⟩ := h
      have : E (fun s => ¬ LB e (pj ι s) (T (pj ι s) i) (loc s W)) :=
        mono hu (fun s x => x.2 i rfl) hj2
      exfalso
      apply (hu.neg _).1 this
      have key : E (fun s => ∀ C : Test (Pt k I),
          T (pj ι s) i C ↔ loc s W (fun y => T y i C)) := by
        refine al hu (β := fun _ => Test (Pt k I))
          (Φ := fun s C => T (pj ι s) i C ↔ loc s W (fun y => T y i C)) (fun C => ?_)
          (fun _ => ⟨fun _ => True⟩)
        let A : Test (Pt k I) := fun a => E (fun s => C s a)
        have h1 : E (fun s => loc s W (fun y => T y i A)) ↔ E (fun s => T (pj ι s) i A) :=
          LosC W _
        have h2 : E (fun s => T (pj ι s) i A ↔ loc s W (fun y => T y i A)) := by
          by_cases h : E (fun s => T (pj ι s) i A)
          · exact mono hu (fun s x => iff_of_true x.1 x.2) (both hu h (h1.2 h))
          · exact mono hu (fun s x => iff_of_false x.1 x.2)
              (both hu ((hu.neg _).2 h) ((hu.neg _).2 (fun y => h (h1.1 y))))
        refine mono hu (fun s x => ?_) (both hu h2 (H2 (fun s a => C s a)))
        obtain ⟨h3, h4⟩ := x
        have a1 : T (pj ι s) i (C s) ↔ T (pj ι s) i A := Tinv _ _ _ _ h4
        have a2 : loc s W (fun y => T y i (C s)) ↔ loc s W (fun y => T y i A) :=
          linv s W _ _ (fun y hy => Tinv y i _ _ (fun a ha => h4 a (dd_trans e hy ha)))
        exact a1.trans (h3.trans a2.symm)
      refine mono hu (fun s x => ?_) key
      exact ⟨fun y => T y i, fun y => Tinv y i, x⟩
    · have := mono hu (B := fun _ => False) (fun s x => h x.1) hj2
      exact ((const hu False).1 this).elim
  obtain ⟨i, rfl⟩ := hI
  have n1 : E (fun s => ¬ LB e (pj ι s) (T (pj ι s) i) (loc s W)) :=
    mono hu (fun s x => x i rfl) hj
  apply (hu.neg _).1 n1
  have key : E (fun s => ∀ C : Test (Pt k I),
      T (pj ι s) i C ↔ loc s W (fun y => T y i C)) := by
    refine al hu (β := fun _ => Test (Pt k I))
      (Φ := fun s C => T (pj ι s) i C ↔ loc s W (fun y => T y i C)) (fun C => ?_)
      (fun _ => ⟨fun _ => True⟩)
    let A : Test (Pt k I) := fun a => E (fun s => C s a)
    have h1 : E (fun s => loc s W (fun y => T y i A)) ↔ E (fun s => T (pj ι s) i A) := LosC W _
    have h2 : E (fun s => T (pj ι s) i A ↔ loc s W (fun y => T y i A)) := by
      by_cases h : E (fun s => T (pj ι s) i A)
      · exact mono hu (fun s x => iff_of_true x.1 x.2) (both hu h (h1.2 h))
      · exact mono hu (fun s x => iff_of_false x.1 x.2)
          (both hu ((hu.neg _).2 h) ((hu.neg _).2 (fun y => h (h1.1 y))))
    refine mono hu (fun s x => ?_) (both hu h2 (H2 (fun s a => C s a)))
    obtain ⟨h3, h4⟩ := x
    have a1 : T (pj ι s) i (C s) ↔ T (pj ι s) i A := Tinv _ _ _ _ h4
    have a2 : loc s W (fun y => T y i (C s)) ↔ loc s W (fun y => T y i A) :=
      linv s W _ _ (fun y hy => Tinv y i _ _ (fun a ha => h4 a (dd_trans e hy ha)))
    exact a1.trans (h3.trans a2.symm)
  refine mono hu (fun s x => ?_) key
  exact ⟨fun y => T y i, fun y => Tinv y i, x⟩

lemma main1 (k : Cardinal.{0}) (hk : Super k) : ¬ ∃ α : Ordinal.{0}, SettlesAt k α := by
  classical
  rintro ⟨α, b, hb⟩
  let I := k.out ⊕ (b.out ⊕ α.card.out)
  have h1 : b ≤ #I := by
    have := mk_le_of_injective (f := fun x : b.out => (Sum.inr (Sum.inl x) : I))
      (fun _ _ h => Sum.inl_injective (Sum.inr_injective h))
    rwa [mk_out] at this
  have h2 : α.card ≤ #I := by
    have := mk_le_of_injective (f := fun x : α.card.out => (Sum.inr (Sum.inr x) : I))
      (fun _ _ h => Sum.inr_injective (Sum.inr_injective h))
    rwa [mk_out] at this
  let e : k.out ↪ I := ⟨Sum.inl, Sum.inl_injective⟩
  obtain ⟨h, hh⟩ := hb I h1
  obtain ⟨U0, hU0⟩ := hk.2 I
  have key : ∀ β : Ordinal.{0}, β.card ≤ #I → ∃ U : MeasureNF k I, β ≤ (h.apply U).rank := by
    intro β
    induction β using Ordinal.induction with
    | h β ih =>
      intro hβ
      have : #(β.ToType) ≤ #I := by rwa [mk_toType]
      obtain ⟨f⟩ := this
      have ch : ∀ t : β.ToType, ∃ U : MeasureNF k I,
          (Ordinal.ToType.mk.symm t).1 ≤ (h.apply U).rank := by
        intro t
        have hlt : (Ordinal.ToType.mk.symm t).1 < β := (Ordinal.ToType.mk.symm t).2
        exact ih _ hlt (le_trans (Ordinal.card_le_card hlt.le) hβ)
      choose V hV using ch
      let U : I → MeasureNF k I := fun i =>
        if hi : ∃ t, f t = i then V hi.choose else ⟨U0, hU0⟩
      obtain ⟨W, hW⟩ := above e hk U
      refine ⟨W, le_of_forall_lt (fun γ hγ => ?_)⟩
      let t : β.ToType := Ordinal.ToType.mk ⟨γ, hγ⟩
      have ht : (Ordinal.ToType.mk.symm t).1 = γ := by simp [t]
      have hi : ∃ t', f t' = f t := ⟨t, rfl⟩
      have hU : U (f t) = V t := by
        have : U (f t) = V hi.choose := dif_pos hi
        rw [this, f.injective hi.choose_spec]
      have hr : Mitchell (V t) W := hU ▸ hW (f t)
      exact lt_of_le_of_lt (ht ▸ hV t) (Acc.rank_lt_of_rel (h.apply W) hr)
  obtain ⟨U, hU⟩ := key α h2
  have : Order.succ (h.apply U).rank ≤ α := by
    rw [← hh]
    exact le_ciSup (f := fun U : MeasureNF k I => Order.succ (h.apply U).rank)
      Ordinal.bddAbove_of_small U
  exact absurd (lt_of_lt_of_le (Order.lt_succ _) this) (not_lt.2 hU)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_515415.main :=
  ⟨OMA_H_S.main1, fun ⟨k, hk, _, h⟩ => OMA_H_S.main1 k hk ⟨2, h⟩⟩
