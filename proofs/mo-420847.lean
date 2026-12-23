import OMAStatements.S_mo_420847
import Mathlib

open OMA.S_mo_420847

namespace PlaneCounterexample

structure Diagram where
  V : Type
  color : V → Bool
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  bip : ∀ {a b}, adj a b → color a ≠ color b
  square : ∀ {a b c d}, adj a c → adj b c → adj a d → adj b d → a = b ∨ c = d

def Full (A : Diagram) : Prop :=
  ∀ ⦃a b : A.V⦄, a ≠ b → A.color a = A.color b → ∃ c, A.adj a c ∧ A.adj b c

structure Map (A B : Diagram) where
  f : A.V → B.V
  inj : Function.Injective f
  col : ∀ a, B.color (f a) = A.color a
  rel : ∀ a b, B.adj (f a) (f b) ↔ A.adj a b

def Map.id (A : Diagram) : Map A A := ⟨fun x => x, fun _ _ h => h, fun _ => rfl, fun _ _ => Iff.rfl⟩

def Map.comp {A B C : Diagram} (g : Map B C) (f : Map A B) : Map A C :=
  ⟨g.f ∘ f.f, g.inj.comp f.inj, fun a => (g.col _).trans (f.col a),
    fun a b => (g.rel _ _).trans (f.rel a b)⟩

def Diagram.restrict (A : Diagram) (s : Set A.V) : Diagram where
  V := s
  color a := A.color a
  adj a b := A.adj a b
  symm := A.symm
  bip := A.bip
  square h₁ h₂ h₃ h₄ := (A.square h₁ h₂ h₃ h₄).imp Subtype.ext Subtype.ext

def Diagram.include (A : Diagram) (s : Set A.V) : Map (A.restrict s) A :=
  ⟨Subtype.val, Subtype.val_injective, fun _ => rfl, fun _ _ => Iff.rfl⟩

lemma range_full {A B : Diagram} (f : Map A B) (h : Full A) :
    Full (B.restrict (Set.range f.f)) := by
  rintro ⟨a, x, rfl⟩ ⟨b, y, rfl⟩ hn hc
  obtain ⟨z, hx, hy⟩ := h (fun e => hn (Subtype.ext (congrArg f.f e))) (by
    change B.color (f.f x) = B.color (f.f y) at hc
    simpa only [f.col] using hc)
  exact ⟨⟨f.f z, z, rfl⟩, (f.rel _ _).2 hx, (f.rel _ _).2 hy⟩

lemma closed {A : Diagram} {s : Set A.V} (h : Full (A.restrict s))
    {a b c : A.V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∉ s)
    (hac : A.adj a c) (hbc : A.adj b c) : a = b := by
  by_contra hn
  have he : A.color a = A.color b := by
    have h₁ := A.bip hac
    have h₂ := A.bip hbc
    cases ea : A.color a <;> cases eb : A.color b <;> cases ec : A.color c <;> simp_all
  obtain ⟨d, had, hbd⟩ := h (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (fun e => hn (congrArg Subtype.val e)) he
  rcases A.square hac hbc had hbd with e | e
  · exact hn e
  · exact hc (e ▸ d.property)

structure Chain where
  obj : ℕ → Diagram
  next : ∀ n, Map (obj n) (obj (n+1))

def Chain.move (C : Chain) (i j : ℕ) (h : i ≤ j) : Map (C.obj i) (C.obj j) :=
  Nat.leRecOn h (fun {k} f => (C.next k).comp f) (Map.id _)

lemma Chain.move_self (C : Chain) (i : ℕ) (x : (C.obj i).V) :
    (C.move i i (Nat.le_refl i)).f x = x := by
  simp [Chain.move, Nat.leRecOn, Map.id]

lemma Chain.move_succ (C : Chain) {i j : ℕ} (h : i ≤ j) (x : (C.obj i).V) :
    (C.move i (j+1) (by omega)).f x = (C.next j).f ((C.move i j h).f x) := by
  simp [Chain.move, Nat.leRecOn, h, Map.comp]

lemma Chain.move_comp (C : Chain) {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : (C.obj i).V) :
    (C.move j k g).f ((C.move i j h).f x) = (C.move i k (h.trans g)).f x := by
  induction g with
  | refl => rw [C.move_self]
  | @step k g ih =>
    rw [C.move_succ g, C.move_succ (h.trans g), ih]

abbrev Chain.Rep (C : Chain) := Σ n, (C.obj n).V

def Chain.same (C : Chain) (x y : C.Rep) : Prop :=
  ∃ (n : ℕ) (hx : x.1 ≤ n) (hy : y.1 ≤ n),
    (C.move _ _ hx).f x.2 = (C.move _ _ hy).f y.2

def Chain.setoid (C : Chain) : Setoid C.Rep where
  r := C.same
  iseqv := by
    constructor
    · intro x
      exact ⟨x.1, le_rfl, le_rfl, rfl⟩
    · rintro x y ⟨n, hx, hy, e⟩
      exact ⟨n, hy, hx, e.symm⟩
    · rintro x y z ⟨n, hx, hy, e⟩ ⟨m, hy', hz, e'⟩
      refine ⟨max n m, hx.trans (le_max_left ..), hz.trans (le_max_right ..), ?_⟩
      rw [← C.move_comp hx (le_max_left n m), ← C.move_comp hz (le_max_right n m),
        e, C.move_comp, C.move_comp, ← C.move_comp hy' (le_max_right n m), e', C.move_comp]

def Chain.Event (C : Chain) (x y : C.Rep) : Prop :=
  ∃ (n : ℕ) (hx : x.1 ≤ n) (hy : y.1 ≤ n),
    (C.obj n).adj ((C.move _ _ hx).f x.2) ((C.move _ _ hy).f y.2)

lemma Chain.event_at (C : Chain) (x y : C.Rep) (n : ℕ) (hx : x.1 ≤ n) (hy : y.1 ≤ n) :
    C.Event x y ↔ (C.obj n).adj ((C.move _ _ hx).f x.2) ((C.move _ _ hy).f y.2) := by
  refine ⟨?_, fun h => ⟨n, hx, hy, h⟩⟩
  rintro ⟨m, hx', hy', e⟩
  apply ((C.move n (max n m) (le_max_left ..)).rel _ _).1
  rw [C.move_comp, C.move_comp,
    ← C.move_comp hx' (le_max_right n m), ← C.move_comp hy' (le_max_right n m)]
  exact ((C.move m (max n m) (le_max_right ..)).rel _ _).2 e

def Chain.limit (C : Chain) : Diagram where
  V := Quotient C.setoid
  color := Quotient.lift (fun x => (C.obj x.1).color x.2) (by
    rintro x y ⟨n, hx, hy, e⟩
    rw [← (C.move _ _ hx).col, ← (C.move _ _ hy).col, e])
  adj := Quotient.lift₂ C.Event (by
    rintro a b a' b' ⟨n, ha, ha', e⟩ ⟨m, hb, hb', e'⟩
    have en := congrArg (C.move n (max n m) (le_max_left ..)).f e
    have em := congrArg (C.move m (max n m) (le_max_right ..)).f e'
    simp only [C.move_comp] at en em
    rw [propext (C.event_at a b _ (ha.trans (le_max_left ..)) (hb.trans (le_max_right ..))),
      propext (C.event_at a' b' _ (ha'.trans (le_max_left ..)) (hb'.trans (le_max_right ..))), en, em])
  symm := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    rintro x y ⟨n, hx, hy, h⟩
    exact ⟨n, hy, hx, (C.obj n).symm h⟩
  bip := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    rintro x y ⟨n, hx, hy, h⟩
    change (C.obj x.1).color x.2 ≠ (C.obj y.1).color y.2
    have he := (C.obj n).bip h
    simpa only [(C.move _ _ hx).col, (C.move _ _ hy).col] using he
  square := by
    intro a b c d
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.inductionOn₂ c d (fun z w => ?_))
    intro h₁ h₂ h₃ h₄
    let n := max (max x.1 y.1) (max z.1 w.1)
    have hx : x.1 ≤ n := by dsimp [n]; omega
    have hy : y.1 ≤ n := by dsimp [n]; omega
    have hz : z.1 ≤ n := by dsimp [n]; omega
    have hw : w.1 ≤ n := by dsimp [n]; omega
    exact ((C.obj n).square ((C.event_at x z n hx hz).1 h₁)
      ((C.event_at y z n hy hz).1 h₂) ((C.event_at x w n hx hw).1 h₃)
      ((C.event_at y w n hy hw).1 h₄)).imp
      (fun e => Quotient.sound ⟨n, hx, hy, e⟩) (fun e => Quotient.sound ⟨n, hz, hw, e⟩)

def Chain.into (C : Chain) (i : ℕ) : Map (C.obj i) C.limit where
  f x := Quotient.mk _ ⟨i, x⟩
  inj := by
    intro x y he
    obtain ⟨n, hi, _, h⟩ := Quotient.exact he
    exact (C.move i n hi).inj h
  col _ := rfl
  rel x y := by
    change C.Event ⟨i,x⟩ ⟨i,y⟩ ↔ _
    rw [C.event_at _ _ i le_rfl le_rfl]
    change (C.obj i).adj ((C.move i i le_rfl).f x) ((C.move i i le_rfl).f y) ↔ _
    rw [C.move_self, C.move_self]

lemma Chain.into_move (C : Chain) {i j : ℕ} (h : i ≤ j) (x : (C.obj i).V) :
    (C.into j).f ((C.move i j h).f x) = (C.into i).f x :=
  Quotient.sound ⟨j, le_rfl, h, C.move_self _ _⟩

lemma Chain.represent (C : Chain) (x : C.limit.V) : ∃ n a, (C.into n).f a = x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨n, a⟩
  exact ⟨n, a, rfl⟩


lemma bool_eq_of_ne {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

def Fresh (A : Diagram) :=
  {u : Set A.V × Bool //
    (∀ a ∈ u.1, A.color a ≠ u.2) ∧
    ∀ a ∈ u.1, ∀ b ∈ u.1, a ≠ b →
      u.1 = {a, b} ∧ ¬ ∃ c, A.adj a c ∧ A.adj b c}

lemma fresh_unique {A : Diagram} {x y : Fresh A} {a b : A.V} (h : a ≠ b)
    (hax : a ∈ x.val.1) (hbx : b ∈ x.val.1)
    (hay : a ∈ y.val.1) (hby : b ∈ y.val.1) : x = y := by
  apply Subtype.ext
  exact Prod.ext ((x.property.2 a hax b hbx h).1.trans (y.property.2 a hay b hby h).1.symm)
    (bool_eq_of_ne (Ne.symm (x.property.1 a hax)) (Ne.symm (y.property.1 a hay)))

lemma fresh_square {A : Diagram} {x y : Fresh A} {a b : A.V}
    (hax : a ∈ x.val.1) (hbx : b ∈ x.val.1)
    (hay : a ∈ y.val.1) (hby : b ∈ y.val.1) : a = b ∨ x = y := by
  by_cases h : a = b
  · exact Or.inl h
  · exact Or.inr (fresh_unique h hax hbx hay hby)

def stepAdj (A : Diagram) : A.V ⊕ Fresh A → A.V ⊕ Fresh A → Prop
  | .inl a, .inl b => A.adj a b
  | .inl a, .inr u => a ∈ u.val.1
  | .inr u, .inl a => a ∈ u.val.1
  | .inr _, .inr _ => False

lemma stepAux {A : Diagram} {a b c : A.V} {u : Fresh A}
    (h : A.adj a c) (k : A.adj b c) (hu : a ∈ u.val.1) (ku : b ∈ u.val.1) : a = b :=
  by_contra fun hn => (u.property.2 a hu b ku hn).2 ⟨c, h, k⟩

def expand (A : Diagram) : Diagram where
  V := A.V ⊕ Fresh A
  color := Sum.elim A.color (fun u => u.val.2)
  adj := stepAdj A
  symm := by
    rintro (a|a) (b|b) h
    · exact A.symm h
    · exact h
    · exact h
    · exact h
  bip := by
    rintro (a|a) (b|b) h
    · exact A.bip h
    · exact b.property.1 a h
    · exact Ne.symm (a.property.1 b h)
    · exact False.elim h
  square := by
    rintro (a|a) (b|b) (c|c) (d|d) h₁ h₂ h₃ h₄ <;> simp only [stepAdj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, or_false] at *
    case inl.inl.inl.inl => exact A.square h₁ h₂ h₃ h₄
    case inl.inl.inl.inr => exact stepAux h₁ h₂ h₃ h₄
    case inl.inl.inr.inl => exact stepAux h₃ h₄ h₁ h₂
    case inl.inl.inr.inr => exact fresh_square h₁ h₂ h₃ h₄
    case inl.inr.inl.inl => exact stepAux (A.symm h₁) (A.symm h₃) h₂ h₄
    case inr.inl.inl.inl => exact stepAux (A.symm h₂) (A.symm h₄) h₁ h₃
    case inr.inr.inl.inl => exact (fresh_square h₁ h₃ h₂ h₄).symm

def intoExpand (A : Diagram) : Map A (expand A) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => rfl, fun _ _ => Iff.rfl⟩

lemma expand_join (A : Diagram) {a b : A.V} (h : a ≠ b) (hc : A.color a = A.color b) :
    ∃ c, (expand A).adj (.inl a) c ∧ (expand A).adj (.inl b) c := by
  classical
  by_cases he : ∃ c, A.adj a c ∧ A.adj b c
  · obtain ⟨c, h₁, h₂⟩ := he
    exact ⟨.inl c, h₁, h₂⟩
  let u : Fresh A := ⟨({a, b}, !A.color a), by
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      change A.color x ≠ !A.color a
      rcases hx with hx | hx
      · rw [hx]
        cases A.color a <;> decide
      · rw [hx, ← hc]
        cases A.color a <;> decide
    · intro x hx y hy hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · contradiction
      · exact ⟨rfl, he⟩
      · exact ⟨Set.pair_comm _ _, fun ⟨c, h₁, h₂⟩ => he ⟨c, h₂, h₁⟩⟩
      · contradiction⟩
  exact ⟨.inr u, by change a ∈ ({a,b} : Set A.V); simp, by change b ∈ ({a,b} : Set A.V); simp⟩

def expandIter (A : Diagram) : ℕ → Diagram
  | 0 => A
  | n+1 => expand (expandIter A n)

def completionChain (A : Diagram) : Chain := ⟨expandIter A, fun _ => intoExpand _⟩

def complete (A : Diagram) : Diagram := (completionChain A).limit

def intoComplete (A : Diagram) : Map A (complete A) := (completionChain A).into 0

lemma Chain.pair_rep (C : Chain) (a b : C.limit.V) :
    ∃ n x y, (C.into n).f x = a ∧ (C.into n).f y = b := by
  obtain ⟨i, x, rfl⟩ := C.represent a
  obtain ⟨j, y, rfl⟩ := C.represent b
  exact ⟨max i j, _, _, C.into_move (le_max_left ..) x, C.into_move (le_max_right ..) y⟩

lemma complete_full (A : Diagram) : Full (complete A) := by
  let C := completionChain A
  intro a b hn hc
  obtain ⟨n, x, y, rfl, rfl⟩ := C.pair_rep a b
  have hn' : x ≠ y := fun e => hn (congrArg (C.into n).f e)
  have hc' : (C.obj n).color x = (C.obj n).color y :=
    ((C.into n).col x).symm.trans (hc.trans ((C.into n).col y))
  obtain ⟨z, h₁, h₂⟩ := expand_join (C.obj n) hn' hc'
  have aux (w : (C.obj n).V) : (C.into (n+1)).f (.inl w) = (C.into n).f w := by
    rw [← C.into_move (Nat.le_succ n) w, C.move_succ le_rfl, C.move_self]
    rfl
  exact ⟨(C.into (n+1)).f z, aux x ▸ ((C.into (n+1)).rel _ _).2 h₁,
    aux y ▸ ((C.into (n+1)).rel _ _).2 h₂⟩


structure Patch (A : Diagram) where
  dom : Set A.V
  map : Map (A.restrict dom) A
  full : Full (A.restrict dom)

abbrev Attached (A : Diagram) := A.V ⊕ (Σ p : Patch A, {a : A.V // a ∉ p.dom})

noncomputable def put {A : Diagram} (p : Patch A) (a : A.V) : Attached A := by
  classical
  exact if h : a ∈ p.dom then .inl (p.map.f ⟨a,h⟩) else .inr ⟨p,⟨a,h⟩⟩

lemma put_core {A : Diagram} (p : Patch A) {a : A.V} (h : a ∈ p.dom) :
    put p a = .inl (p.map.f ⟨a,h⟩) := by simp [put, h]

lemma put_extra {A : Diagram} (p : Patch A) {a : A.V} (h : a ∉ p.dom) :
    put p a = .inr ⟨p,⟨a,h⟩⟩ := by simp [put, h]

lemma put_inj {A : Diagram} (p : Patch A) : Function.Injective (put p) := by
  intro a b he
  by_cases ha : a ∈ p.dom <;> by_cases hb : b ∈ p.dom
  · rw [put_core p ha, put_core p hb] at he
    exact congrArg Subtype.val (p.map.inj (Sum.inl.inj he))
  · rw [put_core p ha, put_extra p hb] at he
    cases he
  · rw [put_extra p ha, put_core p hb] at he
    cases he
  · rw [put_extra p ha, put_extra p hb] at he
    exact congrArg (fun q : Σ p : Patch A, {a : A.V // a ∉ p.dom} => q.2.val) (Sum.inr.inj he)

def atColor {A : Diagram} : Attached A → Bool
  | .inl a => A.color a
  | .inr a => A.color a.2.val

lemma put_col {A : Diagram} (p : Patch A) (a : A.V) :
    atColor (put p a) = A.color a := by
  by_cases h : a ∈ p.dom
  · rw [put_core p h]
    exact p.map.col _
  · rw [put_extra p h]
    rfl

def atAdj {A : Diagram} (x y : Attached A) : Prop :=
  (∃ a b, x = .inl a ∧ y = .inl b ∧ A.adj a b) ∨
    ∃ (p : Patch A) (a b : A.V), x = put p a ∧ y = put p b ∧ A.adj a b

lemma atAdj_symm {A : Diagram} {x y : Attached A} (h : atAdj x y) : atAdj y x := by
  rcases h with ⟨a,b,rfl,rfl,h⟩ | ⟨p,a,b,rfl,rfl,h⟩
  · exact Or.inl ⟨b,a,rfl,rfl,A.symm h⟩
  · exact Or.inr ⟨p,b,a,rfl,rfl,A.symm h⟩

lemma atAdj_core {A : Diagram} {a b : A.V} : atAdj (.inl a) (.inl b) ↔ A.adj a b := by
  refine ⟨?_, fun h => Or.inl ⟨a,b,rfl,rfl,h⟩⟩
  rintro (⟨x,y,hx,hy,h⟩ | ⟨p,x,y,hx,hy,h⟩)
  · simpa only [Sum.inl.inj hx, Sum.inl.inj hy] using h
  · by_cases hxx : x ∈ p.dom
    swap
    · rw [put_extra p hxx] at hx
      cases hx
    by_cases hyy : y ∈ p.dom
    swap
    · rw [put_extra p hyy] at hy
      cases hy
    rw [put_core p hxx] at hx
    rw [put_core p hyy] at hy
    rw [Sum.inl.inj hx, Sum.inl.inj hy]
    exact (p.map.rel ⟨x,hxx⟩ ⟨y,hyy⟩).2 h

lemma extra_index {A : Diagram} {p q : Patch A} {x : {a : A.V // a ∉ p.dom}} {y : A.V}
    (h : (.inr ⟨p,x⟩ : Attached A) = put q y) : p = q := by
  by_cases hy : y ∈ q.dom
  · rw [put_core q hy] at h
    cases h
  · rw [put_extra q hy] at h
    exact congrArg Sigma.fst (Sum.inr.inj h)

lemma extra_adj {A : Diagram} {p : Patch A} {x : A.V} (hx : x ∉ p.dom) {y : Attached A}
    (h : atAdj (.inr ⟨p,⟨x,hx⟩⟩) y) : ∃ t, y = put p t ∧ A.adj x t := by
  rcases h with ⟨a,b,ha,hb,hab⟩ | ⟨q,a,b,ha,hb,hab⟩
  · cases ha
  · have he := extra_index ha
    subst q
    have e := put_inj p ((put_extra p hx).trans ha)
    subst a
    exact ⟨b,hb,hab⟩

lemma atAdj_put {A : Diagram} (p : Patch A) (a b : A.V) :
    atAdj (put p a) (put p b) ↔ A.adj a b := by
  refine ⟨?_, fun h => Or.inr ⟨p,a,b,rfl,rfl,h⟩⟩
  intro h
  by_cases ha : a ∈ p.dom
  · by_cases hb : b ∈ p.dom
    · rw [put_core p ha, put_core p hb, atAdj_core] at h
      exact (p.map.rel ⟨a,ha⟩ ⟨b,hb⟩).1 h
    · have h' := atAdj_symm h
      rw [put_extra p hb] at h'
      obtain ⟨t, ht, ht'⟩ := extra_adj hb h'
      rw [put_inj p ht]
      exact A.symm ht'
  · rw [put_extra p ha] at h
    obtain ⟨t, ht, ht'⟩ := extra_adj ha h
    rw [put_inj p ht]
    exact ht'

lemma extra_core_unique {A : Diagram} {p : Patch A} {x : {a : A.V // a ∉ p.dom}} {a b : A.V}
    (ha : atAdj (.inr ⟨p,x⟩) (.inl a)) (hb : atAdj (.inr ⟨p,x⟩) (.inl b)) : a = b := by
  obtain ⟨t, ht, h₁⟩ := extra_adj x.property ha
  obtain ⟨u, hu, h₂⟩ := extra_adj x.property hb
  have ht' : t ∈ p.dom := by
    by_contra hn
    rw [put_extra p hn] at ht
    cases ht
  have hu' : u ∈ p.dom := by
    by_contra hn
    rw [put_extra p hn] at hu
    cases hu
  have e := closed p.full ht' hu' x.property (A.symm h₁) (A.symm h₂)
  subst u
  exact Sum.inl.inj (ht.trans hu.symm)

lemma square_extra {A : Diagram} {p : Patch A} {x : {a : A.V // a ∉ p.dom}}
    {b c d : Attached A} (h₁ : atAdj (.inr ⟨p,x⟩) c) (h₂ : atAdj b c)
    (h₃ : atAdj (.inr ⟨p,x⟩) d) (h₄ : atAdj b d) : .inr ⟨p,x⟩ = b ∨ c = d := by
  obtain ⟨v, hv, e₁⟩ := extra_adj x.property h₁
  obtain ⟨w, hw, e₃⟩ := extra_adj x.property h₃
  have aux (t : A.V) (ht : b = put p t) : .inr ⟨p,x⟩ = b ∨ c = d := by
    rw [ht, hv, atAdj_put] at h₂
    rw [ht, hw, atAdj_put] at h₄
    exact (A.square e₁ h₂ e₃ h₄).imp
      (fun e => (put_extra p x.property).symm.trans ((congrArg (put p) e).trans ht.symm))
      (fun e => hv.trans ((congrArg (put p) e).trans hw.symm))
  by_cases hc : v ∈ p.dom <;> by_cases hd : w ∈ p.dom
  · rw [hv, put_core p hc, hw, put_core p hd]
    exact Or.inr (congrArg Sum.inl (extra_core_unique
      (by rw [← put_core p hc, ← hv]; exact h₁)
      (by rw [← put_core p hd, ← hw]; exact h₃)))
  · rw [hw, put_extra p hd] at h₄
    obtain ⟨t, ht, _⟩ := extra_adj hd (atAdj_symm h₄)
    exact aux t ht
  · rw [hv, put_extra p hc] at h₂
    obtain ⟨t, ht, _⟩ := extra_adj hc (atAdj_symm h₂)
    exact aux t ht
  · rw [hv, put_extra p hc] at h₂
    obtain ⟨t, ht, _⟩ := extra_adj hc (atAdj_symm h₂)
    exact aux t ht

def attach (A : Diagram) : Diagram where
  V := Attached A
  color := atColor
  adj := atAdj
  symm := atAdj_symm
  bip := by
    rintro a b (⟨x,y,rfl,rfl,h⟩ | ⟨p,x,y,rfl,rfl,h⟩)
    · exact A.bip h
    · rw [put_col, put_col]
      exact A.bip h
  square := by
    intro a b c d h₁ h₂ h₃ h₄
    cases a with
    | inr a => exact square_extra h₁ h₂ h₃ h₄
    | inl a =>
      cases b with
      | inr b => exact (square_extra h₂ h₁ h₄ h₃).imp Eq.symm id
      | inl b =>
        cases c with
        | inr c =>
          exact Or.inl (congrArg Sum.inl (extra_core_unique (atAdj_symm h₁) (atAdj_symm h₂)))
        | inl c =>
          cases d with
          | inr d =>
            exact Or.inl (congrArg Sum.inl (extra_core_unique (atAdj_symm h₃) (atAdj_symm h₄)))
          | inl d => exact (A.square (atAdj_core.1 h₁) (atAdj_core.1 h₂)
              (atAdj_core.1 h₃) (atAdj_core.1 h₄)).imp (congrArg Sum.inl) (congrArg Sum.inl)

def attachBase (A : Diagram) : Map A (attach A) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => rfl, fun _ _ => atAdj_core⟩

noncomputable def attachCopy {A : Diagram} (p : Patch A) : Map A (attach A) :=
  ⟨put p, put_inj p, put_col p, atAdj_put p⟩


noncomputable def Map.reversePatch {A B : Diagram} (f : Map A B) (g : Map A B) (h : Full A) :
    Patch B where
  dom := Set.range f.f
  map := by
    let e := Equiv.ofInjective f.f f.inj
    refine ⟨g.f ∘ e.symm, g.inj.comp e.symm.injective, ?_, ?_⟩
    · intro a
      change B.color (g.f (e.symm a)) = B.color a.val
      rw [g.col]
      exact (f.col (e.symm a)).symm.trans (congrArg B.color (congrArg Subtype.val (e.apply_symm_apply a)))
    · intro a b
      have ha : f.f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
      have hb : f.f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
      change B.adj (g.f (e.symm a)) (g.f (e.symm b)) ↔ B.adj a.val b.val
      rw [g.rel, ← f.rel, ha, hb]
  full := range_full f h

lemma Map.reversePatch_apply {A B : Diagram} (f g : Map A B) (h : Full A) (a : A.V) :
    (f.reversePatch g h).map.f ⟨f.f a, a, rfl⟩ = g.f a := by
  change g.f ((Equiv.ofInjective f.f f.inj).symm ((Equiv.ofInjective f.f f.inj) a)) = g.f a
  rw [Equiv.symm_apply_apply]

def round (A : Diagram) : Diagram := complete (attach A)

def roundBase (A : Diagram) : Map A (round A) := (intoComplete _).comp (attachBase A)

noncomputable def roundCopy {A : Diagram} (p : Patch A) : Map A (round A) :=
  (intoComplete _).comp (attachCopy p)

lemma round_agree {A : Diagram} (p : Patch A) (a : A.V) (ha : a ∈ p.dom) :
    (roundCopy p).f a = (roundBase A).f (p.map.f ⟨a,ha⟩) :=
  congrArg (intoComplete (attach A)).f (put_core p ha)

def rounds (A : Diagram) : ℕ → Diagram
  | 0 => complete A
  | n+1 => round (rounds A n)

def tower (A : Diagram) : Chain := ⟨rounds A, fun _ => roundBase _⟩

lemma tower_full (A : Diagram) (n : ℕ) : Full ((tower A).obj n) := by
  cases n
  · exact complete_full A
  · exact complete_full _

lemma tower_limit_full (A : Diagram) : Full (tower A).limit := by
  let C := tower A
  intro a b hn hc
  obtain ⟨n,x,y,rfl,rfl⟩ := C.pair_rep a b
  have hc' : (C.obj n).color x = (C.obj n).color y :=
    ((C.into n).col x).symm.trans (hc.trans ((C.into n).col y))
  obtain ⟨z,hx,hy⟩ := tower_full A n (fun he => hn (congrArg (C.into n).f he)) hc'
  exact ⟨(C.into n).f z, ((C.into n).rel _ _).2 hx, ((C.into n).rel _ _).2 hy⟩

noncomputable def zig (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) :
    (n : ℕ) → Map ((tower A).obj (s+n)) ((tower A).obj (s+n+1))
  | 0 => roundCopy p
  | n+1 => roundCopy ((zig A s p n).reversePatch ((tower A).next (s+n)) (tower_full A (s+n)))

lemma zig_step (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) (n : ℕ)
    (a : ((tower A).obj (s+n)).V) :
    (zig A s p (n+1)).f ((zig A s p n).f a) =
      ((tower A).next (s+n+1)).f (((tower A).next (s+n)).f a) := by
  rw [zig]
  have h : (zig A s p n).f a ∈ ((zig A s p n).reversePatch
      ((tower A).next (s+n)) (tower_full A (s+n))).dom := ⟨a, rfl⟩
  rw [round_agree _ _ h, Map.reversePatch_apply]
  rfl

lemma zig_slide (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) (n : ℕ)
    (a : ((tower A).obj (s+n)).V) :
    (zig A s p (n+2)).f (((tower A).next (s+n+1)).f (((tower A).next (s+n)).f a)) =
      ((tower A).next (s+n+2)).f (((tower A).next (s+n+1)).f ((zig A s p n).f a)) := by
  rw [← zig_step A s p n a]
  exact zig_step A s p (n+1) _

lemma Chain.into_next (C : Chain) (n : ℕ) (x : (C.obj n).V) :
    (C.into (n+1)).f ((C.next n).f x) = (C.into n).f x := by
  rw [← C.into_move (Nat.le_succ n) x, C.move_succ le_rfl, C.move_self]

noncomputable def evenMap (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) (n : ℕ) :
    Map ((tower A).obj (s+2*n)) (tower A).limit :=
  ((tower A).into (s+2*n+1)).comp (zig A s p (2*n))

lemma even_compat (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) {i j : ℕ}
    (h : i ≤ j) (x : ((tower A).obj (s+2*i)).V) :
    (evenMap A s p j).f (((tower A).move _ _ (by omega : s+2*i ≤ s+2*j)).f x) =
      (evenMap A s p i).f x := by
  let C := tower A
  induction j, h using Nat.le_induction with
  | base => rw [Chain.move_self]
  | succ j h ih =>
    change (evenMap A s p (j+1)).f ((C.move (s+2*i) (s+2*j+2) (by omega)).f x) = _
    rw [C.move_succ (by omega : s+2*i ≤ s+2*j+1),
      C.move_succ (by omega : s+2*i ≤ s+2*j)]
    change (C.into (s+2*j+2+1)).f ((zig A s p (2*j+2)).f
      ((C.next (s+2*j+1)).f ((C.next (s+2*j)).f ((C.move _ _ (by omega : s+2*i ≤ s+2*j)).f x)))) = _
    rw [zig_slide, C.into_next, C.into_next]
    exact ih

lemma even_represent (A : Diagram) (s : ℕ) (x : (tower A).limit.V) :
    ∃ n a, ((tower A).into (s+2*n)).f a = x := by
  obtain ⟨i,a,rfl⟩ := (tower A).represent x
  exact ⟨i, _, (tower A).into_move (by omega : i ≤ s+2*i) a⟩

noncomputable def limitFn (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s))
    (x : (tower A).limit.V) : (tower A).limit.V :=
  (evenMap A s p (Classical.choose (even_represent A s x))).f
    (Classical.choose (Classical.choose_spec (even_represent A s x)))

lemma limitFn_apply (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s))
    (n : ℕ) (x : ((tower A).obj (s+2*n)).V) :
    limitFn A s p (((tower A).into (s+2*n)).f x) = (evenMap A s p n).f x := by
  let C := tower A
  let u := (C.into (s+2*n)).f x
  let m := Classical.choose (even_represent A s u)
  let y := Classical.choose (Classical.choose_spec (even_represent A s u))
  have hy : (C.into (s+2*m)).f y = u :=
    Classical.choose_spec (Classical.choose_spec (even_represent A s u))
  change (evenMap A s p m).f y = (evenMap A s p n).f x
  rw [← even_compat A s p (le_max_left m n) y, ← even_compat A s p (le_max_right m n) x]
  congr 1
  apply (C.into (s+2*max m n)).inj
  rw [C.into_move, C.into_move, hy]

lemma even_pair (A : Diagram) (s : ℕ) (x y : (tower A).limit.V) :
    ∃ n a b, ((tower A).into (s+2*n)).f a = x ∧ ((tower A).into (s+2*n)).f b = y := by
  let C := tower A
  obtain ⟨i,a,ha⟩ := even_represent A s x
  obtain ⟨j,b,hb⟩ := even_represent A s y
  exact ⟨max i j, _, _, (C.into_move (by omega : s+2*i ≤ s+2*max i j) a).trans ha,
    (C.into_move (by omega : s+2*j ≤ s+2*max i j) b).trans hb⟩

noncomputable def limitMap (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) :
    Map (tower A).limit (tower A).limit where
  f := limitFn A s p
  inj := by
    intro x y he
    obtain ⟨n,a,b,rfl,rfl⟩ := even_pair A s x y
    rw [limitFn_apply, limitFn_apply] at he
    exact congrArg ((tower A).into (s+2*n)).f ((evenMap A s p n).inj he)
  col := by
    intro x
    obtain ⟨n,a,rfl⟩ := even_represent A s x
    rw [limitFn_apply, (evenMap A s p n).col, ((tower A).into (s+2*n)).col]
  rel := by
    intro x y
    obtain ⟨n,a,b,rfl,rfl⟩ := even_pair A s x y
    rw [limitFn_apply, limitFn_apply, (evenMap A s p n).rel, ((tower A).into (s+2*n)).rel]

lemma limitFn_surj (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s)) :
    Function.Surjective (limitFn A s p) := by
  let C := tower A
  intro x
  obtain ⟨i,a,rfl⟩ := C.represent x
  let b := (C.move i (s+2*i+1) (by omega)).f a
  refine ⟨(C.into (s+2*(i+1))).f ((zig A s p (2*i+1)).f b), ?_⟩
  rw [limitFn_apply]
  change (C.into (s+2*i+2+1)).f ((zig A s p (2*i+2)).f ((zig A s p (2*i+1)).f b)) = _
  rw [zig_step]
  change (C.into ((s+(2*i+1)+1)+1)).f ((C.next (s+(2*i+1)+1)).f ((C.next (s+(2*i+1))).f b)) = _
  rw [C.into_next, C.into_next]
  exact C.into_move (by omega : i ≤ s+2*i+1) a

lemma limit_agree (A : Diagram) (s : ℕ) (p : Patch ((tower A).obj s))
    (a : ((tower A).obj s).V) (ha : a ∈ p.dom) :
    (limitMap A s p).f (((tower A).into s).f a) =
      ((tower A).into s).f (p.map.f ⟨a,ha⟩) := by
  let C := tower A
  change limitFn A s p ((C.into (s+2*0)).f a) = _
  rw [limitFn_apply A s p 0]
  change (C.into (s+1)).f ((roundCopy p).f a) = _
  rw [round_agree p a ha]
  exact C.into_next s _


def flagColor (i : Fin 5) : Bool := decide (2 ≤ i.val)

def flagEdge (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 1 ∧ 2 ≤ j.val) ∨ (j = 1 ∧ 2 ≤ i.val)

instance (i j : Fin 5) : Decidable (flagEdge i j) := by
  unfold flagEdge
  infer_instance

abbrev flagShape : Diagram where
  V := Fin 5
  color := flagColor
  adj := flagEdge
  symm := by
    have h : ∀ i j : Fin 5, flagEdge i j → flagEdge j i := by decide
    intro a b
    exact h a b
  bip := by
    have h : ∀ i j : Fin 5, flagEdge i j → flagColor i ≠ flagColor j := by decide
    intro a b
    exact h a b
  square := by
    have h : ∀ a b c d : Fin 5, flagEdge a c → flagEdge b c → flagEdge a d → flagEdge b d →
        a = b ∨ c = d := by decide
    intro a b c d
    exact h a b c d

lemma flagShape_full : Full flagShape := by
  have h : ∀ a b : Fin 5, a ≠ b → flagColor a = flagColor b →
      ∃ c : Fin 5, flagEdge a c ∧ flagEdge b c := by decide
  exact h

def flagTable {X : Type} (p a t l k : X) (i : Fin 5) : X :=
  if i = 0 then p else if i = 1 then a else if i = 2 then t else if i = 3 then l else k

lemma flag_emb (A : Diagram) (h : Full A) (p t l : A.V)
    (hp : A.color p = false) (ht : A.color t = true) (hl : A.color l = true)
    (hn : l ≠ t) (hpt : ¬ A.adj p t) (hpl : ¬ A.adj p l) :
    ∃ f : Map flagShape A, f.f 0 = p ∧ f.f 2 = t ∧ f.f 3 = l := by
  obtain ⟨a, hla, hta⟩ := h hn (hl.trans ht.symm)
  have ha : A.color a = false := by
    have he := A.bip hla
    rw [hl] at he
    cases hc : A.color a <;> simp_all
  have hpa : p ≠ a := fun e => hpl (e ▸ A.symm hla)
  obtain ⟨k, hpk, hak⟩ := h hpa (hp.trans ha.symm)
  have hk : A.color k = true := by
    have he := A.bip hpk
    rw [hp] at he
    cases hc : A.color k <;> simp_all
  have hkt : k ≠ t := fun e => hpt (e ▸ hpk)
  have hkl : k ≠ l := fun e => hpl (e ▸ hpk)
  have hs (x y : A.V) : A.color x = A.color y → ¬ A.adj x y := fun e h => A.bip h e
  have same (x y : A.V) : x = y → A.color x = A.color y := congrArg A.color
  have tabInj : ∀ i j : Fin 5, flagTable p a t l k i = flagTable p a t l k j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [flagTable] <;> intro he
    all_goals first
      | exact hpa he
      | exact hpa he.symm
      | exact hn he
      | exact hn he.symm
      | exact hkt he
      | exact hkt he.symm
      | exact hkl he
      | exact hkl he.symm
      | have hc := same _ _ he; simp [hp,ha,ht,hl,hk] at hc
  have tabCol : ∀ i : Fin 5, A.color (flagTable p a t l k i) = flagColor i := by
    intro i
    fin_cases i <;> simp [flagTable, flagColor, hp, ha, ht, hl, hk]
  have tabRel : ∀ i j : Fin 5,
      A.adj (flagTable p a t l k i) (flagTable p a t l k j) ↔ flagEdge i j := by
    intro i j
    have htpl : ¬ A.adj l p := fun he => hpl (A.symm he)
    have htpt : ¬ A.adj t p := fun he => hpt (A.symm he)
    fin_cases i <;> fin_cases j <;>
      simp [flagTable, flagEdge, hpk, hak, hla, hta, A.symm hpk, A.symm hak, A.symm hla,
        A.symm hta, hpt, hpl, htpl, htpt, hs, hp, ha, ht, hl, hk]
  exact ⟨⟨flagTable p a t l k, fun i j => tabInj i j, tabCol, tabRel⟩, rfl, rfl, rfl⟩

def AffPoint (A : Diagram) (t : A.V) := {x : A.V // A.color x = false ∧ ¬ A.adj x t}
def AffLine (A : Diagram) (t : A.V) := {l : A.V // A.color l = true ∧ l ≠ t}
def affInc {A : Diagram} {t : A.V} (x : AffPoint A t) (l : AffLine A t) := A.adj x.val l.val

lemma Chain.five_rep (C : Chain) (p q t l m : C.limit.V) :
    ∃ n a b c d e, (C.into n).f a = p ∧ (C.into n).f b = q ∧ (C.into n).f c = t ∧
      (C.into n).f d = l ∧ (C.into n).f e = m := by
  obtain ⟨i,a,rfl⟩ := C.represent p
  obtain ⟨j,b,rfl⟩ := C.represent q
  obtain ⟨k,c,rfl⟩ := C.represent t
  obtain ⟨l,d,rfl⟩ := C.represent l
  obtain ⟨m,e,rfl⟩ := C.represent m
  let n := i+j+k+l+m
  have h₁ : i ≤ n := by dsimp [n]; omega
  have h₂ : j ≤ n := by dsimp [n]; omega
  have h₃ : k ≤ n := by dsimp [n]; omega
  have h₄ : l ≤ n := by dsimp [n]; omega
  have h₅ : m ≤ n := by dsimp [n]; omega
  exact ⟨n,_,_,_,_,_, C.into_move h₁ a, C.into_move h₂ b, C.into_move h₃ c,
    C.into_move h₄ d, C.into_move h₅ e⟩

lemma tower_trans (A : Diagram) (t : (tower A).limit.V) (ht : (tower A).limit.color t = true) :
    AntiflagTransitive (AffPoint (tower A).limit t) (AffLine (tower A).limit t) affInc := by
  let C := tower A
  intro p q l m hpl hqm
  obtain ⟨n,a,b,c,d,e,ha,hb,hc,hd,he⟩ := C.five_rep p.val q.val t l.val m.val
  let j := C.into n
  have ha' : (C.obj n).color a = false := (j.col a).symm.trans (ha ▸ p.property.1)
  have hb' : (C.obj n).color b = false := (j.col b).symm.trans (hb ▸ q.property.1)
  have hc' : (C.obj n).color c = true := (j.col c).symm.trans (hc ▸ ht)
  have hd' : (C.obj n).color d = true := (j.col d).symm.trans (hd ▸ l.property.1)
  have he' : (C.obj n).color e = true := (j.col e).symm.trans (he ▸ m.property.1)
  have hdc : d ≠ c := fun h => l.property.2 (hd.symm.trans ((congrArg j.f h).trans hc))
  have hec : e ≠ c := fun h => m.property.2 (he.symm.trans ((congrArg j.f h).trans hc))
  have nonedge {x y : (C.obj n).V} {u v : C.limit.V}
      (hu : j.f x = u) (hv : j.f y = v) (hn : ¬ C.limit.adj u v) : ¬ (C.obj n).adj x y :=
    fun h => hn (hu ▸ hv ▸ (j.rel _ _).2 h)
  obtain ⟨f, f₀, f₂, f₃⟩ := flag_emb (C.obj n) (tower_full A n) a c d ha' hc' hd' hdc
    (nonedge ha hc p.property.2) (nonedge ha hd hpl)
  obtain ⟨g, g₀, g₂, g₃⟩ := flag_emb (C.obj n) (tower_full A n) b c e hb' hc' he' hec
    (nonedge hb hc q.property.2) (nonedge hb he hqm)
  let patch := f.reversePatch g flagShape_full
  let F := limitMap A n patch
  have hF (i : Fin 5) : F.f (j.f (f.f i)) = j.f (g.f i) := by
    have hm : f.f i ∈ patch.dom := ⟨i,rfl⟩
    exact (limit_agree A n patch (f.f i) hm).trans
      (congrArg j.f (Map.reversePatch_apply f g flagShape_full i))
  change j.f a = p.val at ha
  change j.f b = q.val at hb
  change j.f c = t at hc
  change j.f d = l.val at hd
  change j.f e = m.val at he
  have Ft : F.f t = t := by simpa only [f₂, g₂, hc] using hF 2
  have Fp : F.f p.val = q.val := by simpa only [f₀, g₀, ha, hb] using hF 0
  have Fl : F.f l.val = m.val := by simpa only [f₃, g₃, hd, he] using hF 3
  let E := Equiv.ofBijective F.f ⟨F.inj, limitFn_surj A n patch⟩
  have point (x : C.limit.V) :
      (C.limit.color x = false ∧ ¬ C.limit.adj x t) ↔
      (C.limit.color (E x) = false ∧ ¬ C.limit.adj (E x) t) := by
    change (_ ∧ _) ↔ (C.limit.color (F.f x) = false ∧ ¬ C.limit.adj (F.f x) t)
    rw [F.col]
    exact and_congr_right (fun _ => not_congr ((F.rel x t).symm.trans (by rw [Ft])))
  have line (x : C.limit.V) :
      (C.limit.color x = true ∧ x ≠ t) ↔ (C.limit.color (E x) = true ∧ E x ≠ t) := by
    change (_ ∧ _) ↔ (C.limit.color (F.f x) = true ∧ F.f x ≠ t)
    rw [F.col]
    exact and_congr_right (fun _ => not_congr (F.inj.eq_iff.symm.trans (by rw [Ft])))
  refine ⟨E.subtypeEquiv point, E.subtypeEquiv line, Subtype.ext Fp, Subtype.ext Fl, ?_⟩
  intro x y
  exact (F.rel x.val y.val).symm


def leaf {A : Diagram} (a : A.V) : Fresh A := ⟨({a}, !A.color a), by
  constructor
  · intro x hx
    have e : x = a := hx
    subst x
    change A.color a ≠ !A.color a
    cases A.color a <;> decide
  · intro x hx y hy h
    have ex : x = a := hx
    have ey : y = a := hy
    exact False.elim (h (ex.trans ey.symm))⟩

lemma fresh_points (A : Diagram) {a b : A.V} (hn : a ≠ b) :
    ∃ x y : (complete A).V, x ≠ y ∧
      (complete A).adj x ((intoComplete A).f a) ∧ (complete A).adj y ((intoComplete A).f a) ∧
      ¬ (complete A).adj x ((intoComplete A).f b) ∧ ¬ (complete A).adj y ((intoComplete A).f b) := by
  let C := completionChain A
  let v : (C.obj 1).V := .inr (leaf a)
  let w : (C.obj 2).V := .inr (leaf (.inl a : (C.obj 1).V))
  have nx (x : (C.obj 0).V) : (C.into 1).f (.inl x) = (C.into 0).f x := C.into_next 0 x
  have ny (x : (C.obj 1).V) : (C.into 2).f (.inl x) = (C.into 1).f x := C.into_next 1 x
  change ∃ x y, x ≠ y ∧ C.limit.adj x ((C.into 0).f a) ∧ C.limit.adj y ((C.into 0).f a) ∧
      ¬ C.limit.adj x ((C.into 0).f b) ∧ ¬ C.limit.adj y ((C.into 0).f b)
  refine ⟨(C.into 1).f v, (C.into 2).f w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ny v]
    intro he
    have he' : Sum.inl v = w := (C.into 2).inj he
    change Sum.inl v = Sum.inr (leaf (A := C.obj 1) (.inl a : (C.obj 1).V)) at he'
    cases he'
  · rw [← nx a]
    exact ((C.into 1).rel v (.inl a)).2 rfl
  · rw [← nx a, ← ny (.inl a)]
    exact ((C.into 2).rel w (.inl (.inl a))).2 rfl
  · rw [← nx b]
    exact fun h => hn (((C.into 1).rel v (.inl b)).1 h).symm
  · rw [← nx b, ← ny (.inl b)]
    exact fun h => hn (Sum.inl.inj (((C.into 2).rel w (.inl (.inl b))).1 h)).symm

lemma tower_points (A : Diagram) (t : (tower A).limit.V) (l : AffLine (tower A).limit t) :
    ∃ p q : AffPoint (tower A).limit t, p ≠ q ∧ affInc p l ∧ affInc q l := by
  let C := tower A
  obtain ⟨n,a,b,ha,hb⟩ := C.pair_rep l.val t
  let B := attach (C.obj n)
  have hn : (Sum.inl a : B.V) ≠ .inl b :=
    fun e => l.property.2 (ha.symm.trans ((congrArg (C.into n).f (Sum.inl.inj e)).trans hb))
  obtain ⟨x,y,hxy,hxa,hya,hxb,hyb⟩ := fresh_points B hn
  let j := C.into (n+1)
  have ea : j.f ((intoComplete B).f (.inl a)) = l.val := (C.into_next n a).trans ha
  have eb : j.f ((intoComplete B).f (.inl b)) = t := (C.into_next n b).trans hb
  have px : C.limit.adj (j.f x) l.val := ea ▸ (j.rel _ _).2 hxa
  have py : C.limit.adj (j.f y) l.val := ea ▸ (j.rel _ _).2 hya
  have cx (v : C.limit.V) (hv : C.limit.adj v l.val) : C.limit.color v = false := by
    have h := C.limit.bip hv
    have h' := l.property.1
    change C.limit.color l.val = true at h'
    rw [h'] at h
    cases he : C.limit.color v <;> simp_all
  exact ⟨⟨j.f x, cx _ px, fun h => hxb ((j.rel _ _).1 (eb ▸ h))⟩,
    ⟨j.f y, cx _ py, fun h => hyb ((j.rel _ _).1 (eb ▸ h))⟩,
    fun e => hxy (j.inj (congrArg Subtype.val e)), px, py⟩

lemma aff_disjoint {A : Diagram} {t : A.V} {l m : AffLine A t} (hn : l ≠ m)
    {z : A.V} (hzt : A.adj z t) (hzl : A.adj z l.val) (hzm : A.adj z m.val) :
    ∀ q : AffPoint A t, ¬ (affInc q l ∧ affInc q m) := by
  rintro q ⟨hql,hqm⟩
  rcases A.square hzl hql hzm hqm with e | e
  · exact q.property.2 (e ▸ hzt)
  · exact hn (Subtype.ext e)

lemma aff_axioms (A : Diagram) (t : A.V) (ht : A.color t = true) (h : Full A)
    (hp : ∀ l : AffLine A t, ∃ p q : AffPoint A t, p ≠ q ∧ affInc p l ∧ affInc q l)
    (hq : ∃ p q r : AffPoint A t, ∀ l : AffLine A t, ¬ (affInc p l ∧ affInc q l ∧ affInc r l)) :
    AffinePlane (AffPoint A t) (AffLine A t) affInc where
  join p q hn := by
    have hne : p.val ≠ q.val := fun e => hn (Subtype.ext e)
    obtain ⟨l,hlp,hlq⟩ := h hne (p.property.1.trans q.property.1.symm)
    have hc : A.color l = true := bool_eq_of_ne (Ne.symm (A.bip hlp))
      (by rw [p.property.1]; decide)
    have hlt : l ≠ t := fun e => p.property.2 (e ▸ hlp)
    refine ⟨⟨l,hc,hlt⟩, ⟨hlp,hlq⟩, ?_⟩
    rintro m ⟨hmp,hmq⟩
    exact Subtype.ext ((A.square hmp hmq hlp hlq).resolve_left hne)
  parallel p l := by
    obtain ⟨z,hlz,htz⟩ := h l.property.2 (l.property.1.trans ht.symm)
    have hzc : A.color z = false := bool_eq_of_ne (Ne.symm (A.bip htz)) (by rw [ht]; decide)
    have hpz : p.val ≠ z := fun e => p.property.2 (e ▸ A.symm htz)
    obtain ⟨m,hpm,hzm⟩ := h hpz (p.property.1.trans hzc.symm)
    have hmc : A.color m = true := bool_eq_of_ne (Ne.symm (A.bip hpm)) (by rw [p.property.1]; decide)
    let M : AffLine A t := ⟨m,hmc,fun e => p.property.2 (e ▸ hpm)⟩
    have hex : M = l ∨ ∀ q : AffPoint A t, ¬ (affInc q M ∧ affInc q l) := by
      classical
      by_cases e : M = l
      · exact Or.inl e
      · exact Or.inr (aff_disjoint e (A.symm htz) hzm (A.symm hlz))
    refine ⟨M, ⟨hpm,hex⟩, ?_⟩
    rintro r ⟨hpr, he | hdis⟩
    · subst r
      exact Subtype.ext ((A.square hpr (A.symm hlz) hpm hzm).resolve_left hpz)
    · classical
      by_cases same : r = l
      · subst r
        exact Subtype.ext ((A.square hpr (A.symm hlz) hpm hzm).resolve_left hpz)
      have hrne : r.val ≠ l.val := fun e => same (Subtype.ext e)
      obtain ⟨u,hru,hlu⟩ := h hrne (r.property.1.trans l.property.1.symm)
      have huc : A.color u = false := bool_eq_of_ne (Ne.symm (A.bip hru)) (by rw [r.property.1]; decide)
      have hut : A.adj u t := by
        by_contra hn
        exact hdis ⟨u,huc,hn⟩ ⟨A.symm hru, A.symm hlu⟩
      have e' : u = z := (A.square (A.symm hlu) (A.symm hlz) hut (A.symm htz)).resolve_right
        l.property.2
      exact Subtype.ext ((A.square hpr (e' ▸ A.symm hru) hpm hzm).resolve_left hpz)
  linePoints := hp
  triangle := hq

def seedColor (i : ℕ) : Bool := decide (14 ≤ i ∧ i < 27)

def seedRow (l : ℕ) : List ℕ :=
  match l with
  | 14 => [8,9,10,11,12]
  | 15 => [0,1,8]
  | 16 => [2,3,8]
  | 17 => [0,2,9]
  | 18 => [1,3,9]
  | 19 => [0,3,10]
  | 20 => [1,2,10]
  | 21 => [4,5,11]
  | 22 => [6,7,11]
  | 23 => [4,6,12]
  | 24 => [5,7,12]
  | 25 => [4,7,13]
  | 26 => [5,6,13]
  | _ => []

def seedEdge (a b : ℕ) : Prop := a ∈ seedRow b ∨ b ∈ seedRow a

instance (a b : ℕ) : Decidable (seedEdge a b) := by unfold seedEdge; infer_instance

set_option maxHeartbeats 2500000 in
lemma seed_small_square : ∀ a b : Fin 27, a ≠ b →
    ((Finset.univ.filter (fun c : Fin 27 => seedEdge a.val c.val ∧ seedEdge b.val c.val)).card ≤ 1) := by
  decide

lemma seed_bound {a b : ℕ} (h : seedEdge a b) : a < 27 ∧ b < 27 := by
  have aux (a b : ℕ) (h : a ∈ seedRow b) : a < 27 ∧ b < 27 := by
    unfold seedRow at h
    split at h <;> simp_all <;> omega
  rcases h with h | h
  · exact aux a b h
  · exact (aux b a h).symm

abbrev seed : Diagram where
  V := ℕ
  color := seedColor
  adj := seedEdge
  symm := Or.symm
  bip := by
    intro a b h
    obtain ⟨ha,hb⟩ := seed_bound h
    have check : ∀ a b : Fin 27, seedEdge a.val b.val → seedColor a.val ≠ seedColor b.val := by decide
    exact check ⟨a,ha⟩ ⟨b,hb⟩ h
  square := by
    intro a b c d hac hbc had hbd
    by_cases h : a = b
    · exact Or.inl h
    obtain ⟨ha,hc⟩ := seed_bound hac
    obtain ⟨hb,_⟩ := seed_bound hbc
    obtain ⟨_,hd⟩ := seed_bound had
    have hs := seed_small_square ⟨a,ha⟩ ⟨b,hb⟩ (fun e => h (congrArg Fin.val e))
    exact Or.inr (congrArg Fin.val (Finset.card_le_one.mp hs
      ⟨c,hc⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac,hbc⟩)
      ⟨d,hd⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, had,hbd⟩)))

abbrev plane := (tower seed).limit

def seedMap : Map seed plane := ((tower seed).into 0).comp (intoComplete seed)

def infinity : plane.V := seedMap.f 14

lemma infinity_color : plane.color infinity = true := seedMap.col 14

abbrev Point := AffPoint plane infinity
abbrev Line := AffLine plane infinity

def point (i : ℕ) (hc : seedColor i = false) (hn : ¬ seedEdge i 14) : Point :=
  ⟨seedMap.f i, (seedMap.col i).trans hc, fun h => hn ((seedMap.rel i 14).1 h)⟩

def line (i : ℕ) (hc : seedColor i = true) (hn : i ≠ 14) : Line :=
  ⟨seedMap.f i, (seedMap.col i).trans hc, fun h => hn (seedMap.inj h)⟩

lemma seed_triangle : ∃ p q r : Point, ∀ l : Line, ¬ (affInc p l ∧ affInc q l ∧ affInc r l) := by
  let p := point 0 (by decide) (by decide)
  let q := point 1 (by decide) (by decide)
  let r := point 2 (by decide) (by decide)
  refine ⟨p,q,r,?_⟩
  rintro l ⟨hp,hq,hr⟩
  have h₁ : plane.adj p.val (seedMap.f 15) := (seedMap.rel 0 15).2 (by decide)
  have h₂ : plane.adj q.val (seedMap.f 15) := (seedMap.rel 1 15).2 (by decide)
  have hn : p.val ≠ q.val := fun e => (by decide : (0 : ℕ) ≠ 1) (seedMap.inj e)
  have he : l.val = seedMap.f 15 := (plane.square hp hq h₁ h₂).resolve_left hn
  exact (by decide : ¬seedEdge 2 15) ((seedMap.rel 2 15).1 (he ▸ hr))


section
variable {D : Type} [NonAssocRing D]

abbrev CoordLine (D : Type) := D ⊕ (D × D)

def lineEval : CoordLine D → ((D × D) →+ D)
  | .inl _ => ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
  | .inr (m,_) => ⟨⟨fun x => x.2 - x.1*m, by simp⟩,
      fun x y => by change x.2+y.2-(x.1+y.1)*m = (x.2-x.1*m)+(y.2-y.1*m); rw [add_mul]; abel⟩

def level : CoordLine D → D
  | .inl c => c
  | .inr (_,b) => b

lemma coord_iff (x : D × D) (l : CoordLine D) :
    coordinateIncidence D x l ↔ lineEval l x = level l := by
  rcases l with c | ⟨m,b⟩
  · rfl
  · change x.2 = x.1*m+b ↔ x.2-x.1*m=b
    rw [sub_eq_iff_eq_add, add_comm b]

lemma no_meet_eval (hd : IsAlternativeDivisionRing D) (l m : CoordLine D)
    (h : ¬ ∃ x : D × D, coordinateIncidence D x l ∧ coordinateIncidence D x m) :
    lineEval l = lineEval m := by
  rcases l with a | ⟨u,b⟩ <;> rcases m with c | ⟨v,d⟩
  · rfl
  · exact False.elim (h ⟨(a,a*v+d), rfl, rfl⟩)
  · exact False.elim (h ⟨(c,c*u+b), rfl, rfl⟩)
  · classical
    by_cases he : u = v
    · subst v
      rfl
    obtain ⟨x,hx⟩ := (hd.2 (u-v) (sub_ne_zero.mpr he)).2.surjective (d-b)
    change x*(u-v) = d-b at hx
    rw [mul_sub] at hx
    have e : x*u+b = x*v+d := by
      calc
        x*u+b = (x*u-x*v)+(x*v+b) := by abel
        _ = x*v+d := by rw [hx]; abel
    exact False.elim (h ⟨(x,x*u+b), rfl, e⟩)

def InterUnique (D : Type) [NonAssocRing D] : Prop :=
  ∀ ⦃l m : CoordLine D⦄, l ≠ m → ∀ ⦃x y : D × D⦄,
    coordinateIncidence D x l → coordinateIncidence D x m →
    coordinateIncidence D y l → coordinateIncidence D y m → x = y

lemma quad_sum (hd : IsAlternativeDivisionRing D) (hu : InterUnique D)
    {o a b c : D × D} {l₁ l₂ m₁ m₂ : CoordLine D}
    (h₁ : coordinateIncidence D o l₁) (h₂ : coordinateIncidence D a l₁)
    (h₃ : coordinateIncidence D b l₂) (h₄ : coordinateIncidence D c l₂)
    (h₅ : coordinateIncidence D o m₁) (h₆ : coordinateIncidence D b m₁)
    (h₇ : coordinateIncidence D a m₂) (h₈ : coordinateIncidence D c m₂)
    (hl : ¬ ∃ x, coordinateIncidence D x l₁ ∧ coordinateIncidence D x l₂)
    (hm : ¬ ∃ x, coordinateIncidence D x m₁ ∧ coordinateIncidence D x m₂)
    (hne : l₂ ≠ m₂) : c = a+b-o := by
  have ea : lineEval l₂ a = lineEval l₂ o := by
    rw [← no_meet_eval hd l₁ l₂ hl, (coord_iff a l₁).1 h₂, (coord_iff o l₁).1 h₁]
  have eb : lineEval m₂ b = lineEval m₂ o := by
    rw [← no_meet_eval hd m₁ m₂ hm, (coord_iff b m₁).1 h₆, (coord_iff o m₁).1 h₅]
  apply hu hne h₄ h₈
  · apply (coord_iff _ _).2
    rw [map_sub, map_add, ea, (coord_iff b l₂).1 h₃]
    abel
  · apply (coord_iff _ _).2
    rw [map_sub, map_add, eb, (coord_iff a m₂).1 h₇]
    abel

lemma double_parallel (hd : IsAlternativeDivisionRing D)
    {o a b c : D × D} {l m : CoordLine D} (h : c = a+b-o)
    (ho : coordinateIncidence D o l) (hc : coordinateIncidence D c l)
    (ha : coordinateIncidence D a m) (hb : coordinateIncidence D b m)
    (hna : ¬ coordinateIncidence D a l)
    (hp : ¬ ∃ x, coordinateIncidence D x l ∧ coordinateIncidence D x m) :
    (1 : D)+1 = 0 := by
  have eb : lineEval l b = lineEval l a := by
    rw [no_meet_eval hd l m hp, (coord_iff b m).1 hb, (coord_iff a m).1 ha]
  have ec : lineEval l c = lineEval l o := ((coord_iff c l).1 hc).trans ((coord_iff o l).1 ho).symm
  rw [h, map_sub, map_add, eb] at ec
  let z := lineEval l a - lineEval l o
  have hz : z+z = 0 := by
    change (lineEval l a - lineEval l o)+(lineEval l a - lineEval l o) = 0
    calc
      _ = (lineEval l a + lineEval l a - lineEval l o) - lineEval l o := by abel
      _ = 0 := by rw [ec, sub_self]
  by_contra ht
  have e : (1+1 : D)*z = (1+1 : D)*0 := by
    rw [add_mul, one_mul, mul_zero, hz]
  have ez := (hd.2 (1+1) ht).1.injective e
  have ea := sub_eq_zero.mp ez
  exact hna ((coord_iff a l).2 (ea.trans ((coord_iff o l).1 ho)))

lemma double_cross (hu : InterUnique D) {o a b c q : D × D} {l m : CoordLine D}
    (h : c = a+b-o) (hn : a ≠ b) (hnl : l ≠ m)
    (ho : coordinateIncidence D o l) (hc : coordinateIncidence D c l)
    (ha : coordinateIncidence D a m) (hb : coordinateIncidence D b m)
    (hql : coordinateIncidence D q l) (hqm : coordinateIncidence D q m) :
    (1 : D)+1 ≠ 0 := by
  intro ht
  have two_zero (x : D) : x+x = 0 := by
    calc
      x+x = (1+1 : D)*x := by rw [add_mul, one_mul]
      _ = 0 := by rw [ht, zero_mul]
  have two_pair (x : D × D) : x+x = 0 := Prod.ext (two_zero x.1) (two_zero x.2)
  have he : c-o = b-a := by
    apply sub_eq_zero.mp
    calc
      (c-o)-(b-a) = (a+a)-(o+o) := by rw [h]; abel
      _ = 0 := by rw [two_pair, two_pair, sub_self]
  have hl : lineEval l (b-a) = 0 := by
    rw [← he, map_sub, (coord_iff c l).1 hc, (coord_iff o l).1 ho, sub_self]
  have hm : lineEval m (b-a) = 0 := by
    rw [map_sub, (coord_iff b m).1 hb, (coord_iff a m).1 ha, sub_self]
  have h₁ : coordinateIncidence D (q+(b-a)) l := (coord_iff _ _).2
    (by rw [map_add, hl, add_zero, (coord_iff q l).1 hql])
  have h₂ : coordinateIncidence D (q+(b-a)) m := (coord_iff _ _).2
    (by rw [map_add, hm, add_zero, (coord_iff q m).1 hqm])
  have heq := hu hnl h₁ h₂ hql hqm
  have e : q+(b-a) = q+0 := by rw [add_zero, heq]
  exact hn (sub_eq_zero.mp (add_left_cancel e)).symm

end


def pointLabel (i : Fin 9) : ℕ := if i.val = 8 then 13 else i.val

def samplePoint (i : Fin 9) : Point :=
  point (pointLabel i)
    ((by decide : ∀ i : Fin 9, seedColor (pointLabel i) = false) i)
    ((by decide : ∀ i : Fin 9, ¬ seedEdge (pointLabel i) 14) i)

def sampleLine (i : Fin 12) : Line :=
  line (i.val+15)
    ((by decide : ∀ i : Fin 12, seedColor (i.val+15) = true) i)
    (by omega)

lemma point_ne {i j : Fin 9} (h : pointLabel i ≠ pointLabel j) :
    samplePoint i ≠ samplePoint j :=
  fun e => h (seedMap.inj (congrArg Subtype.val e))

lemma line_ne {i j : Fin 12} (h : i ≠ j) : sampleLine i ≠ sampleLine j :=
  fun e => h (Fin.ext (Nat.add_right_cancel (seedMap.inj (congrArg Subtype.val e))))

lemma seed_disjoint (i j : Fin 12) (k : ℕ) (hne : i ≠ j)
    (ht : seedEdge k 14) (hi : seedEdge k (i.val+15)) (hj : seedEdge k (j.val+15)) :
    ∀ q : Point, ¬ (affInc q (sampleLine i) ∧ affInc q (sampleLine j)) :=
  aff_disjoint (line_ne hne) ((seedMap.rel k 14).2 ht)
    ((seedMap.rel k (i.val+15)).2 hi) ((seedMap.rel k (j.val+15)).2 hj)

lemma point_infinite : Infinite Point := by
  let f (n : ℕ) : Point := point (27+n)
    (by simp [seedColor, show ¬ (27+n < 27) by omega])
    (fun h => by have h' := (seed_bound h).1; omega)
  exact Infinite.of_injective f (fun a b e =>
    Nat.add_left_cancel (seedMap.inj (congrArg Subtype.val e)))

lemma no_coordinates {D : Type} [NonAssocRing D] (hd : IsAlternativeDivisionRing D)
    (e : Point ≃ D × D) (f : Line ≃ CoordLine D)
    (h : ∀ p l, affInc p l ↔ coordinateIncidence D (e p) (f l)) : False := by
  have back (x : D × D) (l : Line) (hx : coordinateIncidence D x (f l)) : affInc (e.symm x) l :=
    (h _ _).2 (by simpa only [e.apply_symm_apply] using hx)
  have hu : InterUnique D := by
    intro l m hn x y hxl hxm hyl hym
    have non : (f.symm l).val ≠ (f.symm m).val := fun he => hn (f.symm.injective (Subtype.ext he))
    have ev := (plane.square
      (back x (f.symm l) (by simpa only [f.apply_symm_apply] using hxl))
      (back y (f.symm l) (by simpa only [f.apply_symm_apply] using hyl))
      (back x (f.symm m) (by simpa only [f.apply_symm_apply] using hxm))
      (back y (f.symm m) (by simpa only [f.apply_symm_apply] using hym))).resolve_right non
    have ee : e.symm x = e.symm y := Subtype.ext ev
    exact e.symm.injective ee
  let P (i : Fin 9) := e (samplePoint i)
  let L (i : Fin 12) := f (sampleLine i)
  have inc (i : Fin 9) (j : Fin 12) (he : seedEdge (pointLabel i) (j.val+15)) :
      coordinateIncidence D (P i) (L j) :=
    (h _ _).1 ((seedMap.rel _ _).2 he)
  have non (i : Fin 9) (j : Fin 12) (he : ¬ seedEdge (pointLabel i) (j.val+15)) :
      ¬ coordinateIncidence D (P i) (L j) := fun hc =>
    he ((seedMap.rel _ _).1 ((h _ _).2 hc))
  have par (i j : Fin 12) (k : ℕ) (hne : i ≠ j)
      (ht : seedEdge k 14) (hi : seedEdge k (i.val+15)) (hj : seedEdge k (j.val+15)) :
      ¬ ∃ x, coordinateIncidence D x (L i) ∧ coordinateIncidence D x (L j) := by
    rintro ⟨x, hxi, hxj⟩
    exact seed_disjoint i j k hne ht hi hj (e.symm x) ⟨back x _ hxi, back x _ hxj⟩
  have ln (i j : Fin 12) (hne : i ≠ j) : L i ≠ L j := fun he => line_ne hne (f.injective he)
  have h₁ := quad_sum hd hu (inc 0 0 (by decide)) (inc 1 0 (by decide))
    (inc 2 1 (by decide)) (inc 3 1 (by decide)) (inc 0 2 (by decide)) (inc 2 2 (by decide))
    (inc 1 3 (by decide)) (inc 3 3 (by decide))
    (par 0 1 8 (by decide) (by decide) (by decide) (by decide))
    (par 2 3 9 (by decide) (by decide) (by decide) (by decide)) (ln 1 3 (by decide))
  have h₂ := quad_sum hd hu (inc 4 6 (by decide)) (inc 5 6 (by decide))
    (inc 6 7 (by decide)) (inc 7 7 (by decide)) (inc 4 8 (by decide)) (inc 6 8 (by decide))
    (inc 5 9 (by decide)) (inc 7 9 (by decide))
    (par 6 7 11 (by decide) (by decide) (by decide) (by decide))
    (par 8 9 12 (by decide) (by decide) (by decide) (by decide)) (ln 7 9 (by decide))
  have ht := double_parallel hd h₁ (inc 0 4 (by decide)) (inc 3 4 (by decide))
    (inc 1 5 (by decide)) (inc 2 5 (by decide)) (non 1 4 (by decide))
    (par 4 5 10 (by decide) (by decide) (by decide) (by decide))
  have hn : P 5 ≠ P 6 := fun he => point_ne (by decide : pointLabel 5 ≠ pointLabel 6) (e.injective he)
  exact double_cross hu h₂ hn (ln 10 11 (by decide))
    (inc 4 10 (by decide)) (inc 7 10 (by decide)) (inc 5 11 (by decide)) (inc 6 11 (by decide))
    (inc 8 10 (by decide)) (inc 8 11 (by decide)) ht

end PlaneCounterexample

open PlaneCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420847.main) := by
  intro h
  letI : Infinite Point := point_infinite
  obtain ⟨D, r, nt, hd, e, f, he⟩ := h Point Line affInc
    (aff_axioms plane infinity infinity_color (tower_limit_full seed)
      (tower_points seed infinity) seed_triangle)
    (tower_trans seed infinity infinity_color)
  letI : NonAssocRing D := r
  letI : Nontrivial D := nt
  exact no_coordinates hd e f he
