import OMAStatements.S_mo_289876

/-
Crux. For every cardinal κ, every transitive subclass M of ZFSet, every
first-order elementary j : ZFSet → M that fixes all von Neumann ordinals
below κ.ord and moves κ.ord, every type β : Type u with Cardinal.mk β < κ,
every family p : β → κ.ord.ToType → Prop, and every s : M in j(κ.ord),
suppose that for every b : β the element s belongs to j(A_b), where A_b
contains exactly the von Neumann ordinals α < κ.ord whose index i in
κ.ord.ToType satisfies p b i. Then s belongs to j(A), where A contains
exactly the von Neumann ordinals α < κ.ord whose index i satisfies
p b i for every b : β.
-/

open OMA.S_mo_289876
open scoped Cardinal

universe u v

namespace EmbeddingProof

noncomputable section

private def weaken {b c : Cardinal.{u}} (h : b ≤ c) :
    {Γ : Type u} → Formula b Γ → Formula c Γ
  | _, .equal x y => .equal x y
  | _, .member x y => .member x y
  | _, .neg p => .neg (weaken h p)
  | _, .conj o ho ps => .conj o (ho.trans_le h) (fun i => weaken h (ps i))
  | _, .existsBlock o ho p => .existsBlock o (ho.trans_le h) (weaken h p)

private theorem sat_weaken {b c : Cardinal.{u}} (h : b ≤ c)
    {D : Type v} (r : D → D → Prop) {Γ : Type u} (p : Formula b Γ) (a : Γ → D) :
    (weaken h p).satisfies r a ↔ p.satisfies r a := by
  induction p with
  | equal | member => rfl
  | neg p ih => simp only [weaken, Formula.satisfies, ih]
  | conj o ho ps ih => simp only [weaken, Formula.satisfies, ih]
  | existsBlock o ho p ih => simp only [weaken, Formula.satisfies, ih]

private def ordinalEquiv (α : Type u) : (Cardinal.mk α).ord.ToType ≃ α :=
  Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord]))

private inductive FO : Type u → Type (u + 1) where
  | eq {Γ} (x y : Γ) : FO Γ
  | mem {Γ} (x y : Γ) : FO Γ
  | neg {Γ} (p : FO Γ) : FO Γ
  | conj {Γ} (p q : FO Γ) : FO Γ
  | ex {Γ} (p : FO (Option Γ)) : FO Γ

private def FO.sat {D : Type v} (r : D → D → Prop) :
    {Γ : Type u} → FO Γ → (Γ → D) → Prop
  | _, .eq x y, a => a x = a y
  | _, .mem x y, a => r (a x) (a y)
  | _, .neg p, a => ¬ p.sat r a
  | _, .conj p q, a => p.sat r a ∧ q.sat r a
  | _, .ex p, a => ∃ d, p.sat r (fun x => x.elim d a)

private abbrev Two : Type u := Sum PUnit.{u+1} PUnit.{u+1}

private theorem two_small : ((Cardinal.mk (Two.{u})).ord).card < Cardinal.aleph0 := by
  rw [Cardinal.card_ord]
  exact Cardinal.lt_aleph0_iff_finite.mpr inferInstance

private def FO.compile {Δ : Type u} :
    {Γ : Type u} → FO Γ → (Γ → Δ) → Formula Cardinal.aleph0 Δ
  | _, .eq x y, f => .equal (f x) (f y)
  | _, .mem x y, f => .member (f x) (f y)
  | _, .neg p, f => .neg (p.compile f)
  | _, .conj p q, f => .conj _ two_small fun i =>
      (ordinalEquiv Two i).elim (fun _ => p.compile f) (fun _ => q.compile f)
  | _, .ex p, f => .existsBlock 1 (by simp) (p.compile
      (fun x => x.elim (Sum.inr default) (Sum.inl ∘ f)))

private theorem FO.sat_compile {D : Type v} (r : D → D → Prop)
    {Γ Δ : Type u} (p : FO Γ) (f : Γ → Δ) (a : Δ → D) :
    (p.compile f).satisfies r a ↔ p.sat r (a ∘ f) := by
  induction p generalizing Δ with
  | eq | mem => rfl
  | neg p ih => simp only [FO.compile, Formula.satisfies, FO.sat, ih]
  | conj p q hp hq =>
    simp only [FO.compile, Formula.satisfies, FO.sat]
    let e := ordinalEquiv Two
    change (∀ i, ((e i).elim (fun _ => p.compile f) (fun _ => q.compile f)).satisfies r a) ↔ _
    constructor
    · intro h
      refine ⟨(hp f a).1 ?_, (hq f a).1 ?_⟩
      · simpa using h (e.symm (Sum.inl PUnit.unit))
      · simpa using h (e.symm (Sum.inr PUnit.unit))
    · rintro ⟨h₁, h₂⟩ i
      cases e i with
      | inl _ => exact (hp f a).2 h₁
      | inr _ => exact (hq f a).2 h₂
  | @ex Γ p ih =>
    have ha (w : (1 : Ordinal.{u}).ToType → D) :
        (Sum.elim a w ∘ (fun x : Option Γ => x.elim (Sum.inr default) (Sum.inl ∘ f))) =
          fun x : Option Γ => x.elim (w default) (a ∘ f) := by
      funext x
      cases x <;> rfl
    simp only [FO.compile, Formula.satisfies, FO.sat, ih, ha]
    exact ⟨fun ⟨w, hw⟩ => ⟨w default, hw⟩, fun ⟨d, hd⟩ => ⟨fun _ => d, hd⟩⟩

private theorem FO.transfer {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j) {Γ : Type u} [Finite Γ]
    (p : FO Γ) (a : Γ → ZFSet.{u}) :
    p.sat (· ∈ ·) a ↔ p.sat (fun x y : M => x.val ∈ y.val) (j ∘ a) := by
  let e := ordinalEquiv Γ
  have hs : (Cardinal.mk Γ).ord.card < Cardinal.aleph0 := by
    rw [Cardinal.card_ord]
    exact Cardinal.lt_aleph0_iff_finite.mpr inferInstance
  have ht := h _ hs (p.compile e.symm) (a ∘ e)
  rw [FO.sat_compile, FO.sat_compile] at ht
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using ht

private def FO.all {Γ : Type u} (p : FO (Option Γ)) : FO Γ :=
  .neg (.ex (.neg p))

private def FO.imp {Γ : Type u} (p q : FO Γ) : FO Γ :=
  .neg (.conj p (.neg q))

private def FO.iff {Γ : Type u} (p q : FO Γ) : FO Γ :=
  .conj (p.imp q) (q.imp p)

private def FO.disj {Γ : Type u} (p q : FO Γ) : FO Γ :=
  .neg (.conj (.neg p) (.neg q))

private theorem FO.sat_all {Γ : Type u} {D : Type v} (r : D → D → Prop)
    (p : FO (Option Γ)) (a : Γ → D) :
    (FO.all p).sat r a ↔ ∀ d, p.sat r (fun x => x.elim d a) := by
  simp [FO.all, FO.sat]

private theorem FO.sat_imp {Γ : Type u} {D : Type v} (r : D → D → Prop)
    (p q : FO Γ) (a : Γ → D) :
    (p.imp q).sat r a ↔ (p.sat r a → q.sat r a) := by
  classical
  simp [FO.imp, FO.sat]

private theorem FO.sat_iff {Γ : Type u} {D : Type v} (r : D → D → Prop)
    (p q : FO Γ) (a : Γ → D) :
    (p.iff q).sat r a ↔ (p.sat r a ↔ q.sat r a) := by
  simp only [FO.iff, FO.sat, FO.sat_imp, iff_iff_implies_and_implies]

private theorem FO.sat_disj {Γ : Type u} {D : Type v} (r : D → D → Prop)
    (p q : FO Γ) (a : Γ → D) :
    (p.disj q).sat r a ↔ (p.sat r a ∨ q.sat r a) := by
  classical
  simp only [FO.disj, FO.sat]
  tauto

private def FO.isPair {Γ : Type u} (p x y : Γ) : FO Γ :=
  FO.all ((FO.mem none (some p)).iff
    ((FO.eq none (some x)).disj (FO.eq none (some y))))

private def FO.graph {Γ : Type u} (g x y : Γ) : FO Γ :=
  let p : Option (Option (Option Γ)) := none
  let t : Option (Option (Option Γ)) := some none
  let s : Option (Option (Option Γ)) := some (some none)
  let x' := some (some (some x))
  let y' := some (some (some y))
  FO.ex (FO.ex (FO.ex
    (FO.conj (.mem p (some (some (some g))))
      (FO.conj (FO.isPair s x' x')
        (FO.conj (FO.isPair t x' y') (FO.isPair p s t))))))

private def IsPair {D : Type v} (r : D → D → Prop) (p x y : D) : Prop :=
  ∀ z, r z p ↔ z = x ∨ z = y

private def InGraph {D : Type v} (r : D → D → Prop) (g x y : D) : Prop :=
  ∃ s t p, r p g ∧ IsPair r s x x ∧ IsPair r t x y ∧ IsPair r p s t

private theorem FO.sat_graph_generic {Γ : Type u} {D : Type v} (r : D → D → Prop)
    (g x y : Γ) (a : Γ → D) :
    (FO.graph g x y).sat r a ↔ InGraph r (a g) (a x) (a y) := by
  simp only [FO.graph, FO.isPair, FO.sat_all, FO.sat_iff, FO.sat_disj,
    FO.sat, Option.elim_none, Option.elim_some, InGraph, IsPair]

private theorem isPair_iff (p x y : ZFSet.{u}) :
    IsPair (· ∈ ·) p x y ↔ p = {x, y} := by
  simp only [IsPair, ZFSet.ext_iff, ZFSet.mem_pair]

private theorem FO.sat_graph {Γ : Type u} (g x y : Γ) (a : Γ → ZFSet.{u}) :
    (FO.graph g x y).sat (· ∈ ·) a ↔ ZFSet.pair (a x) (a y) ∈ a g := by
  simp only [FO.sat_graph_generic, InGraph, isPair_iff, ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨s, t, p, hp, rfl, rfl, rfl⟩
    exact hp
  · intro h
    exact ⟨_, _, _, h, rfl, rfl, rfl⟩

private abbrev Vars (n : ℕ) : Type u := ULift.{u} (Fin n)

private def assignment {D : Type v} {n : ℕ} (a : Fin n → D) : Vars.{u} n → D :=
  a ∘ ULift.down

private theorem elem_mem {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j) (x y : ZFSet.{u}) :
    x ∈ y ↔ (j x).val ∈ (j y).val :=
  FO.transfer h (FO.mem (Γ := Vars 2) ⟨0⟩ ⟨1⟩) (assignment ![x, y])

private theorem elem_subset {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j)
    (ht : ∀ ⦃x y : ZFSet.{u}⦄, y ∈ M → x ∈ y → x ∈ M)
    {x y : ZFSet.{u}} (hxy : x ⊆ y) : (j x).val ⊆ (j y).val := by
  have H := FO.transfer h
    (FO.all ((FO.mem (Γ := Option (Vars 2)) none (some ⟨0⟩)).imp
      (.mem none (some ⟨1⟩)))) (assignment ![x, y])
  simp only [FO.sat_all, FO.sat_imp, FO.sat] at H
  intro z hz
  exact H.mp (fun _ hz => hxy hz) ⟨z, ht (j x).property hz⟩ hz

private def point (o : Ordinal.{u}) (i : o.ToType) : ZFSet.{u} :=
  i.toOrd.val.toZFSet

private theorem point_injective (o : Ordinal.{u}) : Function.Injective (point o) :=
  Ordinal.toZFSet_injective.comp (Subtype.val_injective.comp Ordinal.ToType.mk.symm.injective)

private theorem mem_ordinal_iff {o : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ o.toZFSet ↔ ∃ i, point o i = x := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Ordinal.ToType.mk ⟨a, ha⟩, by simp [point, Ordinal.ToType.toOrd]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, i.toOrd.property, rfl⟩

private def event (o : Ordinal.{u}) (p : o.ToType → Prop) : ZFSet.{u} :=
  ZFSet.range (fun i : {i // p i} => point o i.val)

private theorem mem_event {o : Ordinal.{u}} {p : o.ToType → Prop} {x : ZFSet.{u}} :
    x ∈ event o p ↔ ∃ i, p i ∧ point o i = x := by
  simp [event]

private theorem point_mem_event {o : Ordinal.{u}} (p : o.ToType → Prop) (i : o.ToType) :
    point o i ∈ event o p ↔ p i := by
  rw [mem_event]
  exact ⟨fun ⟨k, h, e⟩ => point_injective o e ▸ h, fun h => ⟨i, h, rfl⟩⟩

private theorem event_mono (o : Ordinal.{u}) {p q : o.ToType → Prop}
    (h : ∀ i, p i → q i) : event o p ⊆ event o q := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_event.mp hx
  exact mem_event.mpr ⟨i, h i hi, rfl⟩

private theorem event_true (o : Ordinal.{u}) : event o (fun _ => True) = o.toZFSet := by
  ext x
  simp only [mem_event, true_and, mem_ordinal_iff]

private theorem event_single (o : Ordinal.{u}) (i : o.ToType) :
    event o (fun k => k = i) = {point o i} := by
  ext x
  simp [mem_event, ZFSet.mem_singleton, eq_comm]

private theorem event_neg {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j) (o : Ordinal.{u}) (p : o.ToType → Prop)
    (s : M) (hs : s.val ∈ (j o.toZFSet).val) :
    s.val ∈ (j (event o (fun i => ¬ p i))).val ↔ s.val ∉ (j (event o p)).val := by
  have H := FO.transfer h
    (FO.all ((FO.mem (Γ := Option (Vars 3)) none (some ⟨0⟩)).imp
      ((FO.mem none (some ⟨1⟩)).iff (.neg (.mem none (some ⟨2⟩))))))
    (assignment ![o.toZFSet, event o (fun i => ¬ p i), event o p])
  simp only [FO.sat_all, FO.sat_imp, FO.sat_iff, FO.sat] at H
  apply H.mp _ s hs
  intro x hx
  obtain ⟨i, rfl⟩ := mem_ordinal_iff.mp hx
  exact (point_mem_event (fun k => ¬ p k) i).trans (not_congr (point_mem_event p i)).symm

private theorem elem_single {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j) (x : ZFSet.{u}) (s : M) :
    s.val ∈ (j {x}).val ↔ s = j x := by
  have H := FO.transfer h
    (FO.all ((FO.mem (Γ := Option (Vars 2)) none (some ⟨0⟩)).iff
      (.eq none (some ⟨1⟩)))) (assignment ![( {x} : ZFSet.{u}), x])
  simp only [FO.sat_all, FO.sat_iff, FO.sat] at H
  exact H.mp (fun _ => ZFSet.mem_singleton) s

private def FO.intersection : FO (Vars.{u} 4) :=
  FO.all ((FO.mem none (some ⟨0⟩)).imp
    ((FO.all ((FO.mem none (some (some ⟨1⟩))).imp
      (.ex ((FO.graph (some (some (some ⟨2⟩))) (some none) none).conj
        (.mem (some (some none)) none))))).imp
      (.mem none (some ⟨3⟩))))

private theorem event_all {κ : Cardinal.{u}} {M : Set ZFSet.{u}} {j : ZFSet.{u} → M}
    (h : IsElementary Cardinal.aleph0 M j) (hc : HasCriticalPoint κ M j)
    {β : Type u} (hb : Cardinal.mk β < κ) (p : β → κ.ord.ToType → Prop)
    (s : M) (hs : s.val ∈ (j κ.ord.toZFSet).val)
    (hp : ∀ b, s.val ∈ (j (event κ.ord (p b))).val) :
    s.val ∈ (j (event κ.ord (fun i => ∀ b, p b i))).val := by
  let o := (Cardinal.mk β).ord
  let e := ordinalEquiv β
  let g := ZFSet.range (fun i : o.ToType => ZFSet.pair (point o i) (event κ.ord (p (e i))))
  let a := assignment ![κ.ord.toZFSet, o.toZFSet, g, event κ.ord (fun i => ∀ b, p b i)]
  have HV : FO.intersection.sat (· ∈ ·) a := by
    simp only [FO.intersection, FO.sat_all, FO.sat_imp, FO.sat,
      Option.elim_none, Option.elim_some]
    intro x hx hfamily
    obtain ⟨i, hi⟩ := mem_ordinal_iff.mp hx
    apply mem_event.mpr
    refine ⟨i, fun b => (point_mem_event (p b) i).mp ?_, hi⟩
    obtain ⟨y, hy, hxy⟩ := hfamily (point o (e.symm b))
      (mem_ordinal_iff.mpr ⟨e.symm b, rfl⟩)
    have hy' : ZFSet.pair (point o (e.symm b)) y ∈ g := (FO.sat_graph _ _ _ _).mp hy
    obtain ⟨k, hk⟩ := ZFSet.mem_range.mp hy'
    obtain ⟨hk₁, hk₂⟩ := ZFSet.pair_inj.mp hk
    have he : e k = b := by rw [point_injective o hk₁, Equiv.apply_symm_apply]
    rwa [← he, hk₂, hi]
  have HM := (FO.transfer h FO.intersection a).mp HV
  simp only [FO.intersection, FO.sat_all, FO.sat_imp, FO.sat, FO.sat_graph_generic,
    Option.elim_none, Option.elim_some] at HM
  apply HM s hs
  intro i hi
  have ho : o < κ.ord := Cardinal.ord_strictMono hb
  have hfix := hc.2 o ho
  obtain ⟨k, hk⟩ := mem_ordinal_iff.mp (hfix ▸ hi)
  have hkfix : (j (point o k)).val = point o k := hc.2 _ (k.toOrd.property.trans ho)
  have hki : j (point o k) = i := Subtype.ext (hkfix.trans hk)
  refine ⟨j (event κ.ord (p (e k))), ?_, hp (e k)⟩
  have HG := FO.transfer h (FO.graph (Γ := Vars 3) ⟨0⟩ ⟨1⟩ ⟨2⟩)
    (assignment ![g, point o k, event κ.ord (p (e k))])
  have HG' := HG.mp ((FO.sat_graph _ _ _ _).mpr (ZFSet.mem_range_self k))
  rw [← hki]
  exact (FO.sat_graph_generic _ _ _ _ _).mp HG'

private structure Complete (κ : Cardinal.{u}) (I : Type u) where
  large : (I → Prop) → Prop
  top : large (fun _ => True)
  mono : ∀ {p q}, (∀ i, p i → q i) → large p → large q
  neg : ∀ p, large (fun i => ¬ p i) ↔ ¬ large p
  iInter : ∀ {β : Type u}, Cardinal.mk β < κ → ∀ p : β → I → Prop,
    large (fun i => ∀ b, p b i) ↔ ∀ b, large (p b)
  nonprincipal : ∀ i, ¬ large (fun k => k = i)

private theorem derived_complete {κ : Cardinal.{u}} {M : Set ZFSet.{u}}
    {j : ZFSet.{u} → M} (h : IsElementary Cardinal.aleph0 M j)
    (ht : ∀ ⦃x y : ZFSet.{u}⦄, y ∈ M → x ∈ y → x ∈ M)
    (hc : HasCriticalPoint κ M j) : Nonempty (Complete κ κ.ord.ToType) := by
  have hincl : κ.ord.toZFSet ⊆ (j κ.ord.toZFSet).val := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    simpa only [hc.2 a ha] using (elem_mem h a.toZFSet κ.ord.toZFSet).mp hx
  have hex : ∃ x, x ∈ (j κ.ord.toZFSet).val ∧ x ∉ κ.ord.toZFSet := by
    by_contra! hnot
    exact hc.1 (le_antisymm hnot hincl)
  obtain ⟨x, hx, hx'⟩ := hex
  let s : M := ⟨x, ht (j κ.ord.toZFSet).property hx⟩
  refine ⟨{
    large := fun p => x ∈ (j (event κ.ord p)).val
    top := by simpa only [event_true] using hx
    mono := fun hpq hA => elem_subset h ht (event_mono κ.ord hpq) hA
    neg := fun p => event_neg h κ.ord p s hx
    iInter := ?_
    nonprincipal := ?_
  }⟩
  · intro β hb p
    exact ⟨fun hp b => elem_subset h ht (event_mono _ (fun _ hi => hi b)) hp,
      event_all h hc hb p s hx⟩
  · intro i hi
    rw [event_single] at hi
    have he := congrArg Subtype.val ((elem_single h (point κ.ord i) s).mp hi)
    apply hx'
    change x = (j (point κ.ord i)).val at he
    rw [he, show (j (point κ.ord i)).val = point κ.ord i from hc.2 _ i.toOrd.property]
    exact mem_ordinal_iff.mpr ⟨i, rfl⟩

section Ultrapower

variable {κ : Cardinal.{u}} {I : Type u} (m : Complete κ I)

private theorem Complete.inter (hκ : Cardinal.aleph0 < κ) (p q : I → Prop) :
    m.large (fun i => p i ∧ q i) ↔ m.large p ∧ m.large q := by
  let f : Two.{u} → I → Prop := Sum.elim (fun _ => p) (fun _ => q)
  have hh : Cardinal.mk (Two.{u}) < κ :=
    (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite (Two.{u}))).trans hκ
  have h₁ (i : I) : (∀ b, f b i) ↔ p i ∧ q i := by
    exact ⟨fun h => ⟨h (.inl PUnit.unit), h (.inr PUnit.unit)⟩,
      fun h b => by cases b with | inl => exact h.1 | inr => exact h.2⟩
  have h₂ : (∀ b, m.large (f b)) ↔ m.large p ∧ m.large q := by
    exact ⟨fun h => ⟨h (.inl PUnit.unit), h (.inr PUnit.unit)⟩,
      fun h b => by cases b with | inl => exact h.1 | inr => exact h.2⟩
  simpa only [h₁, h₂] using m.iInter hh f

private theorem Complete.exists_point {p : I → Prop} (hp : m.large p) : ∃ i, p i := by
  by_contra! h
  exact (m.neg p).mp (m.mono (fun i _ => h i) m.top) hp

private theorem Complete.choose_large {A : Type v} [Nonempty A] {p : I → A → Prop}
    (h : m.large (fun i => ∃ a, p i a)) : ∃ f : I → A, m.large (fun i => p i (f i)) := by
  classical
  exact ⟨fun i => if h : ∃ a, p i a then h.choose else Classical.choice inferInstance,
    m.mono (fun i hi => by simp only [dif_pos hi]; exact hi.choose_spec) h⟩

private def upSetoid (hκ : Cardinal.aleph0 < κ) : Setoid (I → ZFSet.{u}) where
  r f g := m.large (fun i => f i = g i)
  iseqv :=
    ⟨fun _ => m.mono (fun _ _ => rfl) m.top,
      fun h => m.mono (fun _ h' => h'.symm) h,
      fun h h' => m.mono (fun _ hh => hh.1.trans hh.2) ((m.inter hκ _ _).mpr ⟨h, h'⟩)⟩

variable (hκ : Cardinal.aleph0 < κ)

private abbrev Up := Quotient (upSetoid m hκ)

private def qmk (f : I → ZFSet.{u}) : Up m hκ := Quotient.mk _ f

private theorem qmk_surj : Function.Surjective (qmk m hκ) := Quotient.exists_rep

private theorem qmk_eq (f g : I → ZFSet.{u}) :
    qmk m hκ f = qmk m hκ g ↔ m.large (fun i => f i = g i) :=
  ⟨Quotient.exact, @Quotient.sound _ (upSetoid m hκ) f g⟩

private def qmem : Up m hκ → Up m hκ → Prop :=
  fun x y => Quotient.liftOn₂' x y (fun f g => m.large (fun i => f i ∈ g i)) (by
    intro f g f' g' hf hg
    apply propext
    constructor <;> intro h
    · apply m.mono _ ((m.inter hκ _ _).mpr ⟨h, (m.inter hκ _ _).mpr ⟨hf, hg⟩⟩)
      rintro i ⟨hi, ei, ej⟩
      simpa only [← ei, ← ej] using hi
    · apply m.mono _ ((m.inter hκ _ _).mpr ⟨h, (m.inter hκ _ _).mpr ⟨hf, hg⟩⟩)
      rintro i ⟨hi, ei, ej⟩
      simpa only [ei, ej] using hi)

private theorem qmem_mk (f g : I → ZFSet.{u}) :
    qmem m hκ (qmk m hκ f) (qmk m hκ g) ↔ m.large (fun i => f i ∈ g i) := Iff.rfl

private theorem qmem_wf : WellFounded (qmem m hκ) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  choose g hg using fun n => qmk_surj m hκ (f n)
  have hsmall : Cardinal.mk (ULift.{u} ℕ) < κ := by simpa using hκ
  have hlarge := (m.iInter hsmall (fun n i => g (n.down + 1) i ∈ g n.down i)).mpr (by
    intro n
    exact (qmem_mk m hκ _ _).mp (by simpa only [hg] using hf n.down))
  obtain ⟨i, hi⟩ := m.exists_point hlarge
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).false
    ⟨fun n => g n i, fun n => hi ⟨n⟩⟩

private theorem qmem_ext (x y : Up m hκ)
    (h : ∀ z, qmem m hκ z x ↔ qmem m hκ z y) : x = y := by
  obtain ⟨f, rfl⟩ := qmk_surj m hκ x
  obtain ⟨g, rfl⟩ := qmk_surj m hκ y
  have sub (f g : I → ZFSet.{u})
      (H : ∀ k : I → ZFSet.{u}, m.large (fun i => k i ∈ f i) → m.large (fun i => k i ∈ g i)) :
      m.large (fun i => f i ⊆ g i) := by
    by_contra hn
    have hn' := (m.neg (fun i => f i ⊆ g i)).mpr hn
    have he : m.large (fun i => ∃ z, z ∈ f i ∧ z ∉ g i) := by
      apply m.mono _ hn'
      intro i hi
      have hnAll : ¬ (∀ z : ZFSet.{u}, z ∈ f i → z ∈ g i) := by
        intro hAll
        apply hi
        intro z hz
        exact hAll z hz
      obtain ⟨z, hz⟩ := not_forall.mp hnAll
      have hzf : z ∈ f i := by
        by_contra hnzf
        exact hz (fun hz' => (hnzf hz').elim)
      exact ⟨z, hzf, fun hzg => hz (fun _ => hzg)⟩
    obtain ⟨k, hk⟩ := m.choose_large he
    obtain ⟨hkf, hkg⟩ := (m.inter hκ _ _).mp hk
    exact (m.neg _).mp hkg (H k hkf)
  apply (qmk_eq m hκ f g).mpr
  refine m.mono (fun _ hh => le_antisymm hh.1 hh.2) ((m.inter hκ _ _).mpr ⟨?_, ?_⟩)
  · exact sub f g (fun k => (h (qmk m hκ k)).mp)
  · exact sub g f (fun k => (h (qmk m hκ k)).mpr)

private theorem qmem_small (x : Up m hκ) : Small.{u} {y // qmem m hκ y x} := by
  obtain ⟨f, rfl⟩ := qmk_surj m hκ x
  let cap (i : I) : ZFSet.{u} := insert ∅ (f i)
  let castFun (b : (i : I) → Shrink.{u} (cap i)) : I → ZFSet.{u} :=
    fun i => ((equivShrink (cap i)).symm (b i)).val
  let Packed : Type u := {b : (i : I) → Shrink.{u} (cap i) //
    qmem m hκ (qmk m hκ (castFun b)) (qmk m hκ f)}
  let liftPacked (b : Packed) : {y // qmem m hκ y (qmk m hκ f)} :=
    ⟨qmk m hκ (castFun b.val), b.property⟩
  apply small_of_surjective (f := liftPacked)
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := qmk_surj m hκ x
  classical
  let b (i : I) : Shrink.{u} (cap i) :=
    equivShrink (cap i) (if hi : g i ∈ f i then ⟨g i, ZFSet.mem_insert_of_mem _ hi⟩
      else ⟨∅, ZFSet.mem_insert _ _⟩)
  have hb : qmk m hκ (castFun b) = qmk m hκ g := by
    apply (qmk_eq m hκ _ _).mpr
    apply m.mono _ ((qmem_mk m hκ _ _).mp hx)
    intro i hi
    simp only [castFun, b, dif_pos hi, Equiv.symm_apply_apply]
  exact ⟨⟨b, hb.symm ▸ hx⟩, Subtype.ext hb⟩

end Ultrapower

section Collapse

variable {X : Type (u + 1)} {r : X → X → Prop}
    (wf : WellFounded r) (small : ∀ x, Small.{u} {y // r y x})

private def collapse (x : X) : ZFSet.{u} :=
  wf.fix (fun x rec =>
    letI := small x
    ZFSet.range (fun y : {y // r y x} => rec y.val y.property)) x

private theorem mem_collapse (x : X) (a : ZFSet.{u}) :
    a ∈ collapse wf small x ↔ ∃ y, r y x ∧ collapse wf small y = a := by
  unfold collapse
  rw [WellFounded.fix_eq]
  simp

private theorem collapse_inj (ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y) :
    Function.Injective (collapse wf small) := by
  intro x
  apply wf.induction x
  intro x ih y h
  apply ext
  intro z
  constructor
  · intro hz
    have hz' : collapse wf small z ∈ collapse wf small y := h ▸
      (mem_collapse wf small x _).mpr ⟨z, hz, rfl⟩
    obtain ⟨b, hb, he⟩ := (mem_collapse wf small y _).mp hz'
    exact ih z hz he.symm ▸ hb
  · intro hz
    have hz' : collapse wf small z ∈ collapse wf small x := h.symm ▸
      (mem_collapse wf small y _).mpr ⟨z, hz, rfl⟩
    obtain ⟨b, hb, he⟩ := (mem_collapse wf small x _).mp hz'
    exact ih b hb he ▸ hb

end Collapse

section Semantics

variable {κ : Cardinal.{u}} {I : Type u}
    (m : Complete κ I) (hκ : Cardinal.aleph0 < κ)

private abbrev cval (q : Up m hκ) : ZFSet.{u} :=
  collapse (qmem_wf m hκ) (qmem_small m hκ) q

private theorem cval_inj : Function.Injective (cval m hκ) :=
  collapse_inj _ _ (qmem_ext m hκ)

private theorem mem_cval (q : Up m hκ) (a : ZFSet.{u}) :
    a ∈ cval m hκ q ↔ ∃ p, qmem m hκ p q ∧ cval m hκ p = a :=
  mem_collapse _ _ _ _

private def Model : Set ZFSet.{u} := Set.range (cval m hκ)

private theorem model_trans {x y : ZFSet.{u}} (hy : y ∈ Model m hκ) (hxy : x ∈ y) :
    x ∈ Model m hκ := by
  obtain ⟨q, rfl⟩ := hy
  obtain ⟨p, _, hp⟩ := (mem_cval m hκ q x).mp hxy
  exact ⟨p, hp⟩

private def interpret (f : I → ZFSet.{u}) : Model m hκ :=
  ⟨cval m hκ (qmk m hκ f), ⟨_, rfl⟩⟩

private theorem interpret_surj : Function.Surjective (interpret m hκ) := by
  rintro ⟨x, ⟨q, rfl⟩⟩
  obtain ⟨f, rfl⟩ := qmk_surj m hκ q
  exact ⟨f, rfl⟩

private theorem interpret_eq (f g : I → ZFSet.{u}) :
    interpret m hκ f = interpret m hκ g ↔ m.large (fun i => f i = g i) := by
  rw [← qmk_eq m hκ]
  exact ⟨fun h => cval_inj m hκ (congrArg Subtype.val h), congrArg (fun q =>
    (⟨cval m hκ q, ⟨q, rfl⟩⟩ : Model m hκ))⟩

private theorem interpret_mem (f g : I → ZFSet.{u}) :
    (interpret m hκ f).val ∈ (interpret m hκ g).val ↔ m.large (fun i => f i ∈ g i) := by
  rw [← qmem_mk m hκ]
  change cval m hκ (qmk m hκ f) ∈ cval m hκ (qmk m hκ g) ↔ _
  rw [mem_cval]
  exact ⟨fun ⟨q, hq, he⟩ => cval_inj m hκ he ▸ hq, fun h => ⟨_, h, rfl⟩⟩

private theorem infinitary_los {Γ : Type u} (p : Formula κ Γ) (a : Γ → I → ZFSet.{u}) :
    m.large (fun i => p.satisfies (· ∈ ·) (fun x => a x i)) ↔
      p.satisfies (fun x y : Model m hκ => x.val ∈ y.val) (interpret m hκ ∘ a) := by
  induction p with
  | equal x y => exact (interpret_eq m hκ _ _).symm
  | member x y => exact (interpret_mem m hκ _ _).symm
  | neg p ih =>
    simp only [Formula.satisfies, m.neg, ih]
  | conj o ho ps ih =>
    have hs : Cardinal.mk o.ToType < κ := by simpa only [Cardinal.mk_toType] using ho
    simp only [Formula.satisfies, m.iInter hs, ih]
  | @existsBlock Γ o ho p ih =>
    simp only [Formula.satisfies]
    have step (w : I → o.ToType → ZFSet.{u}) :
        m.large (fun i => p.satisfies (· ∈ ·) (Sum.elim (fun x => a x i) (w i))) ↔
        p.satisfies (fun x y : Model m hκ => x.val ∈ y.val)
          (Sum.elim (interpret m hκ ∘ a) (fun j => interpret m hκ (fun i => w i j))) := by
      let b : Γ ⊕ o.ToType → I → ZFSet.{u} := Sum.elim a (fun j i => w i j)
      have hleft (i : I) : Sum.elim (fun x => a x i) (w i) = fun x => b x i := by
        funext x
        cases x <;> rfl
      have hright : Sum.elim (interpret m hκ ∘ a) (fun j => interpret m hκ (fun i => w i j)) =
          interpret m hκ ∘ b := by
        funext x
        cases x <;> rfl
      simpa only [hleft, hright] using ih b
    constructor
    · intro h
      obtain ⟨w, hw⟩ := m.choose_large h
      exact ⟨_, (step w).1 hw⟩
    · rintro ⟨w, hw⟩
      choose g hg using fun j => interpret_surj m hκ (w j)
      apply m.mono (fun i hi => ⟨_, hi⟩) ((step (fun i j => g j i)).2 ?_)
      simpa only [hg] using hw

private def constant (x : ZFSet.{u}) : Model m hκ := interpret m hκ (fun _ => x)

private theorem constant_elementary : IsElementary κ (Model m hκ) (constant m hκ) := by
  intro o ho p a
  refine Iff.trans ?_ (infinitary_los m hκ p (fun x _ => a x))
  exact ⟨fun h => m.mono (fun _ _ => h) m.top, fun h => (m.exists_point h).choose_spec⟩

include hκ in
private theorem qmem_const_small {o : Ordinal.{u}} (ho : o.card < κ)
    (f : I → ZFSet.{u}) (hf : m.large (fun i => f i ∈ o.toZFSet)) :
    ∃ j : o.ToType, m.large (fun i => f i = point o j) := by
  by_contra! h
  have ha := (m.iInter (by rwa [Cardinal.mk_toType])
    (fun j : o.ToType => fun i => f i ≠ point o j)).2 (fun j => (m.neg _).2 (h j))
  have hb := (m.inter hκ _ _).2 ⟨hf, ha⟩
  obtain ⟨i, hi, hi'⟩ := m.exists_point hb
  obtain ⟨j, hj⟩ := mem_ordinal_iff.mp hi
  exact hi' j hj.symm

private theorem constant_fixed (o : Ordinal.{u}) (ho : o < κ.ord) :
    (constant m hκ o.toZFSet).val = o.toZFSet := by
  induction o using Ordinal.lt_wf.induction with
  | h o ih =>
    ext x
    change x ∈ cval m hκ (qmk m hκ (fun _ => o.toZFSet)) ↔ _
    rw [mem_cval]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨f, rfl⟩ := qmk_surj m hκ q
      obtain ⟨i, hi⟩ := qmem_const_small m hκ (Cardinal.lt_ord.mp ho) f
        ((qmem_mk m hκ _ _).mp hq)
      rw [(qmk_eq m hκ _ _).mpr hi]
      change (constant m hκ i.toOrd.val.toZFSet).val ∈ o.toZFSet
      have hio : i.toOrd.val < o := i.toOrd.property
      rw [ih i.toOrd.val hio (hio.trans ho)]
      exact mem_ordinal_iff.mpr ⟨i, rfl⟩
    · intro hx
      obtain ⟨i, rfl⟩ := mem_ordinal_iff.mp hx
      refine ⟨qmk m hκ (fun _ => point o i), (qmem_mk m hκ _ _).mpr ?_, ?_⟩
      · exact m.mono (fun _ _ => hx) m.top
      · exact ih _ i.toOrd.property (i.toOrd.property.trans ho)

private theorem constant_critical (m : Complete κ κ.ord.ToType) :
    HasCriticalPoint κ (Model m hκ) (constant m hκ) := by
  refine ⟨?_, constant_fixed m hκ⟩
  intro h
  let f := point κ.ord
  have hf : m.large (fun i => f i ∈ κ.ord.toZFSet) :=
    m.mono (fun i _ => mem_ordinal_iff.mpr ⟨i, rfl⟩) m.top
  have hf' := (interpret_mem m hκ f (fun _ => κ.ord.toZFSet)).mpr hf
  change (interpret m hκ f).val ∈ (constant m hκ κ.ord.toZFSet).val at hf'
  rw [h] at hf'
  obtain ⟨i, hi⟩ := mem_ordinal_iff.mp hf'
  have hfix : (constant m hκ (f i)).val = f i := constant_fixed m hκ _ i.toOrd.property
  have he : interpret m hκ f = constant m hκ (f i) := Subtype.ext (hi.symm.trans hfix.symm)
  have hl := (interpret_eq m hκ _ _).mp he
  exact m.nonprincipal i (m.mono (fun _ hk => point_injective κ.ord hk) hl)

end Semantics

end

end EmbeddingProof

open EmbeddingProof in
theorem OMA.solution : type_of% @OMA.S_mo_289876.main := by
  rintro κ ⟨M, j, ht, hc, he⟩
  by_cases hκ : κ ≤ Cardinal.aleph0
  · refine ⟨M, j, ht, hc, fun o ho p a => ?_⟩
    exact (sat_weaken hκ _ p a).symm.trans
      ((he o (ho.trans_le hκ) (weaken hκ p) a).trans (sat_weaken hκ _ p (j ∘ a)))
  · have hlt : Cardinal.aleph0 < κ := lt_of_not_ge hκ
    obtain ⟨m⟩ := derived_complete he ht hc
    refine ⟨Model m hlt, constant m hlt, ?_, constant_critical hlt m, constant_elementary m hlt⟩
    intro x y hy hxy
    exact model_trans m hlt hy hxy
