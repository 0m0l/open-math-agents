import OMAStatements.S_mo_298232
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finset.Max

open Cardinal OMA.S_mo_298232

namespace FatTree

abbrev W := (aleph.{0} 1).ord.ToType

lemma sizeW : #W = ℵ₁ := by
  rw [W, mk_toType, card_ord]

lemma colors (b : W) : Nonempty (Set.Iic b ↪ ℕ) := by
  apply (Cardinal.le_def _ _).mp
  rw [mk_nat, ← lt_aleph_one_iff]
  have h := mk_Iic_lt b (by rw [sizeW]; exact (Ordinal.type_toType _).symm)
    (by rw [sizeW]; exact aleph0_lt_aleph_one.le)
  rwa [sizeW] at h

structure Node where
  top : W
  tag : W
  lv : W
  bound : lv ≤ top

instance : PartialOrder Node where
  le x y := x.top = y.top ∧ x.tag = y.tag ∧ x.lv ≤ y.lv
  le_refl x := ⟨rfl, rfl, le_rfl⟩
  le_trans x y z h k := ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩
  le_antisymm x y h k := by
    obtain ⟨e, d, l⟩ := h
    have r := le_antisymm l k.2.2
    cases x
    cases y
    cases e
    cases d
    cases r
    rfl

lemma up (x y : Node) (h : x < y) : x.lv < y.lv :=
  lt_of_le_not_ge h.le.2.2 fun k => h.not_ge ⟨h.le.1.symm, h.le.2.1.symm, k⟩

lemma tree : IsSetTree Node := by
  intro t
  constructor
  · exact Subrelation.wf (fun {a b} h => up a.val b.val h)
      (InvImage.wf (fun a : {s : Node // s < t} => a.val.lv) wellFounded_lt)
  · intro a b ha hb
    have e := ha.le.1.trans hb.le.1.symm
    have d := ha.le.2.1.trans hb.le.2.1.symm
    exact (le_total a.lv b.lv).imp (fun h => ⟨e, d, h⟩) (fun h => ⟨e.symm, d.symm, h⟩)

lemma special : IsSpecial Node := by
  let f := fun b => Classical.choice (colors b)
  refine ⟨fun x => f x.top ⟨x.lv, x.bound⟩, ?_⟩
  rintro ⟨a, i, u, hu⟩ ⟨b, j, v, hv⟩ h
  have e : a = b := h.le.1
  subst b
  intro eq
  exact (up _ _ h).ne (congrArg Subtype.val ((f a).injective eq))

lemma below (t : Node) (g : W) (h : g < t.lv) : ∃ s : Node, s < t ∧ s.lv = g :=
  ⟨⟨t.top, t.tag, g, h.le.trans t.bound⟩,
    lt_of_le_not_ge ⟨rfl, rfl, h.le⟩ (fun k => h.not_ge k.2.2), rfl⟩

lemma fat (b : W) : ℵ₁ ≤ #{t : Node | t.lv = b} := by
  let f : W → {t : Node | t.lv = b} := fun i => ⟨⟨b, i, b, le_rfl⟩, rfl⟩
  exact sizeW.ge.trans (mk_le_of_injective (f := f) fun _ _ h =>
    congrArg (fun t => t.val.tag) h)

end FatTree

open FatTree

theorem OMA.solution : type_of% @OMA.S_mo_298232.main := by
  refine ⟨⟨?_, ?_⟩, ⟨Node, inferInstance, Node.lv, tree, special, up, below, fat⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro T inst
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun n => {x | f x = n}, fun x => ⟨f x, rfl⟩,
        fun n x hx y hy h => hf x y h (Eq.trans hx (Eq.symm hy))⟩
    · rintro ⟨A, cover, anti⟩
      choose f hf using cover
      refine ⟨f, fun x y h e => anti (f y) x ?_ y (hf y) h⟩
      rw [← e]
      exact hf x
  · rintro T inst ⟨f, hf⟩ ⟨C, hc, hsize⟩
    have inj : Function.Injective (fun x : C => f x.val) := by
      intro x y e
      apply Subtype.ext
      by_contra ne
      rcases hc x x.property y y.property with h | h
      · exact hf _ _ (lt_of_le_of_ne h ne) e
      · exact hf _ _ (lt_of_le_of_ne h (Ne.symm ne)) e.symm
    have h := hsize.trans (mk_le_of_injective inj)
    rw [mk_nat] at h
    exact aleph0_lt_aleph_one.not_ge h
  · intro T inst dec p hp t
    by_cases h : ∃ n, (t, n) ∈ p
    · exact ⟨p, hp, Finset.Subset.refl _, h⟩
    let m := p.sup Prod.snd + 1
    have fresh (x : T) (hx : (x, m) ∈ p) : False :=
      (Nat.lt_succ_self (p.sup Prod.snd)).not_ge (Finset.le_sup (f := Prod.snd) hx)
    refine ⟨insert (t, m) p, ⟨?_, ?_⟩, Finset.subset_insert _ _, m, Finset.mem_insert_self _ _⟩
    · intro x a b ha hb
      simp only [Finset.mem_insert, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩ | ha
      · rcases hb with ⟨_, e⟩ | hb
        · exact e.symm
        · exact (h ⟨_, hb⟩).elim
      · rcases hb with ⟨rfl, _⟩ | hb
        · exact (h ⟨_, ha⟩).elim
        · exact hp.1 _ _ _ ha hb
    · intro x y n hx hy
      simp only [Finset.mem_insert, Prod.mk.injEq] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | hx
      · rcases hy with ⟨rfl, _⟩ | hy
        · exact lt_irrefl _
        · exact (fresh _ hy).elim
      · rcases hy with ⟨_, rfl⟩ | hy
        · exact (fresh _ hx).elim
        · exact hp.2 _ _ _ hx hy
  · intro T inst dec G compat meet
    choose p hp h using meet
    choose f hf using h
    refine ⟨f, fun x y hxy e => (compat _ (hp x) _ (hp y)).2 x y (f x)
      (Finset.mem_union_left _ (hf x)) (Finset.mem_union_right _ ?_) hxy⟩
    rw [e]
    exact hf y
  · rintro T inst dec ⟨C, hc, hsize⟩
    let f : C → Finset (T × ℕ) := fun x => {(x.val, 0)}
    refine ⟨Set.range f, ?_, ?_, ?_⟩
    · refine hsize.trans (mk_le_of_injective (f := Set.rangeFactorization f) ?_)
      intro x y e
      have eq : f x = f y := congrArg Subtype.val e
      simpa [f, Subtype.ext_iff] using eq
    · rintro _ ⟨x, rfl⟩
      constructor
      · intro a n m hn hm
        simp only [f, Finset.mem_singleton, Prod.mk.injEq] at hn hm
        exact hn.2.trans hm.2.symm
      · intro a b n ha hb
        simp only [f, Finset.mem_singleton, Prod.mk.injEq] at ha hb
        exact (ha.1.trans hb.1.symm).not_lt
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne cond
      have diff : x.val ≠ y.val := fun e => ne (congrArg f (Subtype.ext e))
      have hx : (x.val, 0) ∈ f x ∪ f y := Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hy : (y.val, 0) ∈ f x ∪ f y := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases hc x x.property y y.property with h | h
      · exact cond.2 _ _ _ hx hy (lt_of_le_of_ne h diff)
      · exact cond.2 _ _ _ hy hx (lt_of_le_of_ne h diff.symm)
