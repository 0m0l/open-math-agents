import OMAStatements.S_mo_291007
import Mathlib

open FirstOrder

namespace OMA.S_mo_291007

universe u v w

variable {M : Type u} {α : Type v} {β : Type w} {r : M → M → Prop}

namespace FO

theorem congr {p q : (α → M) → Prop} (hp : FO r p) (h : ∀ v, p v ↔ q v) : FO r q := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ, fun v => (hφ v).trans (h v)⟩

theorem and {p q : (α → M) → Prop} (hp : FO r p) (hq : FO r q) :
    FO r (fun v => p v ∧ q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  let := memStructure r
  exact ⟨φ ⊓ ψ, fun v => by simp [hφ, hψ]⟩

theorem or {p q : (α → M) → Prop} (hp : FO r p) (hq : FO r q) :
    FO r (fun v => p v ∨ q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  let := memStructure r
  exact ⟨φ ⊔ ψ, fun v => by simp [hφ, hψ]⟩

theorem not {p : (α → M) → Prop} (hp : FO r p) : FO r (fun v => ¬ p v) := by
  obtain ⟨φ, hφ⟩ := hp
  let := memStructure r
  exact ⟨φ.not, fun v => by simp [hφ]⟩

theorem imp {p q : (α → M) → Prop} (hp : FO r p) (hq : FO r q) :
    FO r (fun v => p v → q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  let := memStructure r
  exact ⟨φ.imp ψ, fun v => by simp [hφ, hψ]⟩

theorem iff {p q : (α → M) → Prop} (hp : FO r p) (hq : FO r q) :
    FO r (fun v => p v ↔ q v) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  let := memStructure r
  exact ⟨φ.iff ψ, fun v => by simp [hφ, hψ]⟩

/-- Substitute each free variable by a parameter or by a free variable. -/
theorem subst {p : (α → M) → Prop} (hp : FO r p) (f : α → M ⊕ β) :
    FO r (fun v => p (value v ∘ f)) := by
  obtain ⟨φ, hφ⟩ := hp
  let := memStructure r
  refine ⟨φ.relabel (Sum.elim Sum.inl f), fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  have hv : value v ∘ Sum.elim Sum.inl f = value (value v ∘ f) := by
    funext i
    cases i <;> rfl
  rw [hv]
  exact hφ _

theorem relabel {p : (α → M) → Prop} (hp : FO r p) (f : α → β) :
    FO r (fun v => p (v ∘ f)) :=
  hp.subst (Sum.inr ∘ f)

private def bindIndex (i : M ⊕ (α ⊕ Unit)) : (M ⊕ α) ⊕ Unit :=
  match i with
  | .inl m => .inl (.inl m)
  | .inr (.inl a) => .inl (.inr a)
  | .inr (.inr k) => .inr k

private theorem bindIndex_value (v : α → M) (u : Unit → M) :
    Sum.elim (value v) u ∘ bindIndex = value (Sum.elim v u) := by
  funext i
  rcases i with m | (a | z) <;> rfl

theorem exists₁ {p : ((α ⊕ Unit) → M) → Prop} (hp : FO r p) :
    FO r (fun v => ∃ x : M, p (Sum.elim v (fun _ : Unit => x))) := by
  obtain ⟨φ, hφ⟩ := hp
  let := memStructure r
  refine ⟨(φ.relabel bindIndex).iExs Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iExs]
  simp only [Language.Formula.realize_relabel, bindIndex_value, hφ]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u (), ?_⟩
    have hEq : (fun _ : Unit => u ()) = u := by funext i; cases i; rfl
    rw [hEq]
    exact hu
  · rintro ⟨x, h⟩
    exact ⟨fun _ => x, h⟩

theorem forall₁ {p : ((α ⊕ Unit) → M) → Prop} (hp : FO r p) :
    FO r (fun v => ∀ x : M, p (Sum.elim v (fun _ : Unit => x))) := by
  obtain ⟨φ, hφ⟩ := hp
  let := memStructure r
  refine ⟨(φ.relabel bindIndex).iAlls Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  simp only [Language.Formula.realize_relabel, bindIndex_value, hφ]
  constructor
  · intro h x
    exact h (fun _ => x)
  · intro h u
    have hEq : (fun _ : Unit => u ()) = u := by funext i; cases i; rfl
    rw [← hEq]
    exact h (u ())

end FO

theorem fo_mem (r : M → M → Prop) (a b : M ⊕ α) :
    FO r (fun v => r (value v a) (value v b)) := by
  let := memStructure r
  refine ⟨memSymbol.formula₂ (.var a) (.var b), fun v => ?_⟩
  rw [Language.Formula.realize_rel₂]
  rfl

theorem fo_eq (r : M → M → Prop) (a b : M ⊕ α) :
    FO r (fun v => value v a = value v b) := by
  let := memStructure r
  refine ⟨(Language.Term.var a).equal (Language.Term.var b), fun v => ?_⟩
  simp

theorem fo_subset (r : M → M → Prop) (a b : M ⊕ α) :
    FO r (fun v => Subset r (value v a) (value v b)) := by
  let f : M ⊕ α → M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl
  exact (((fo_mem r (Sum.inr (Sum.inr ())) (f a)).imp
    (fo_mem r (Sum.inr (Sum.inr ())) (f b))).forall₁).congr (fun v => by
      cases a <;> cases b <;> rfl)

theorem fo_coext (r : M → M → Prop) (a b : M ⊕ α) :
    FO r (fun v => Coext r (value v a) (value v b)) := by
  let f : M ⊕ α → M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl
  exact (((fo_mem r (Sum.inr (Sum.inr ())) (f a)).iff
    (fo_mem r (Sum.inr (Sum.inr ())) (f b))).forall₁).congr (fun v => by
      cases a <;> cases b <;> rfl)

/-- Evaluate a binary membership formula at two arguments. The left free
variables in the Mathlib formula are interpreted as fixed parameters. -/
def realize₂ (r : M → M → Prop) (φ : MemLanguage.Formula (M ⊕ Fin 2)) (x y : M) : Prop :=
  letI : MemLanguage.Structure M := memStructure r
  φ.Realize (value ![x, y])

private theorem finTwo_eq_vector (v : Fin 2 → M) : v = ![v 0, v 1] := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- Quantifying only over the definable relations in the semantic form is
equivalent to checking every actual Mathlib formula instance. -/
theorem boundedReplacement_iff_formula (r : M → M → Prop) :
    BoundedReplacement r ↔
      ∀ (φ : MemLanguage.Formula (M ⊕ Fin 2)) (A : M),
        (∀ x, r x A → ∃ z, ∀ y, realize₂ r φ x y → Subset r y z) →
        ∃ B, ∀ y, r y B ↔ ∃ x, r x A ∧ realize₂ r φ x y := by
  constructor
  · intro h φ A hb
    have hd : Definable₂ r (realize₂ r φ) := ⟨φ, fun v => by
      let := memStructure r
      change φ.Realize (value v) ↔ φ.Realize (value ![v 0, v 1])
      rw [← finTwo_eq_vector v]⟩
    exact h _ hd A hb
  · intro h p hp A hb
    obtain ⟨φ, hφ⟩ := hp
    have hr (x y : M) : realize₂ r φ x y ↔ p x y := by
      exact hφ ![x, y]
    obtain ⟨B, hB⟩ := h φ A (fun x hx => by
      obtain ⟨z, hz⟩ := hb x hx
      exact ⟨z, fun y hy => hz y ((hr x y).mp hy)⟩)
    exact ⟨B, fun y => by simpa only [hr] using hB y⟩

theorem separation (h : BoundedReplacement r) {p : M → Prop} (hp : Definable₁ r p) (A : M) :
    ∃ B, ∀ y, r y B ↔ r y A ∧ p y := by
  have hdef : Definable₂ r (fun x y => y = x ∧ p x) :=
    (fo_eq r (α := Fin 2) (Sum.inr 1) (Sum.inr 0)).and
      (FO.subst hp (fun _ => Sum.inr 0))
  obtain ⟨B, hB⟩ := h _ hdef A (fun x _ => by
    refine ⟨x, ?_⟩
    rintro y ⟨rfl, _⟩
    exact fun _ hz => hz)
  refine ⟨B, fun y => (hB y).trans ?_⟩
  constructor
  · rintro ⟨x, hx, rfl, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hy, hp⟩
    exact ⟨y, hy, rfl, hp⟩

theorem coext_replacement (h : BoundedReplacement r) {p : M → M → Prop} (hp : Definable₂ r p)
    (A : M) (hfun : ∀ x, r x A → ∀ y z, p x y → p x z → Coext r y z) :
    ∃ B, ∀ y, r y B ↔ ∃ x, r x A ∧ p x y := by
  classical
  apply h p hp A
  intro x hx
  by_cases hex : ∃ y, p x y
  · obtain ⟨z, hz⟩ := hex
    exact ⟨z, fun y hy u hu => (hfun x hx y z hy hz u).mp hu⟩
  · exact ⟨x, fun y hy => (hex ⟨y, hy⟩).elim⟩

end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace RawClosure

variable {M : Type*} (r : M → M → Prop)

def Contained (a b : M) : Prop := ∀ z, r z a → r z b

def TransitiveSet (a : M) : Prop := ∀ x y, r x a → r y x → r y a

def InternallyFounded (a : M) : Prop :=
  ∀ s, Contained r s a → (∃ x, r x s) → ∃ x, r x s ∧ ∀ y, r y s → ¬r y x

def HasEnvelope (x : M) : Prop := ∃ t, TransitiveSet r t ∧ r x t

def Envelope (x t : M) : Prop :=
  r x t ∧ TransitiveSet r t ∧ ∀ u, TransitiveSet r u → r x u → Contained r t u

def FoundedPart (x : M) : Prop := ∃ t, TransitiveSet r t ∧ r x t ∧ InternallyFounded r t

variable {r}

theorem founded_downward {a x : M} (ha : FoundedPart r a) (hx : r x a) : FoundedPart r x := by
  obtain ⟨t, ht, hat, hwt⟩ := ha
  exact ⟨t, ht, ht a x hat hx, hwt⟩

theorem envelope_iff_members {x t z : M} (h : Envelope r x t) :
    r z t ↔ ∀ u, TransitiveSet r u → r x u → r z u := by
  constructor
  · intro hz u hu hxu
    exact h.2.2 u hu hxu z hz
  · exact fun hz ↦ hz t h.2.1 h.1

theorem envelope_coext {x s t : M} (hs : Envelope r x s) (ht : Envelope r x t) :
    ∀ z, r z s ↔ r z t := fun z ↦ (envelope_iff_members (z := z) hs).trans
      (envelope_iff_members (z := z) ht).symm

/-- A separation instance for the formula saying that an element lies in every
transitive container of x produces the canonical envelope. -/
theorem envelope_of_intersection {x t s : M} (ht : TransitiveSet r t) (hxt : r x t)
    (hs : ∀ z, r z s ↔ r z t ∧ ∀ u, TransitiveSet r u → r x u → r z u) :
    Envelope r x s := by
  refine ⟨(hs x).2 ⟨hxt, fun _ _ h ↦ h⟩, ?_, ?_⟩
  · intro a b has hba
    obtain ⟨hat, ha⟩ := (hs a).1 has
    exact (hs b).2 ⟨ht a b hat hba, fun u hu hxu ↦ hu a b (ha u hu hxu) hba⟩
  · intro u hu hxu z hz
    exact (hs z).1 hz |>.2 u hu hxu

theorem envelope_founded {x s : M} (hx : FoundedPart r x) (hs : Envelope r x s) :
    InternallyFounded r s := by
  obtain ⟨t, htrans, hxt, hfound⟩ := hx
  intro b hb hne
  exact hfound b (fun z hz ↦ hs.2.2 t htrans hxt z (hb z hz)) hne

/-- The foundational step for the definable inner universe. The collecting,
union, adjoin and intersection instances supplied here have to come from the
original first-order schema before this lemma can be used for that theory. -/
theorem founded_from_founded_members {a d u b : M}
    (hchildren : ∀ x, r x a → FoundedPart r x)
    (hcollect : ∀ t, r t d ↔ ∃ x, r x a ∧ Envelope r x t)
    (hcovered : ∀ x, r x a → ∃ t, Envelope r x t)
    (hunion : ∀ y, r y u ↔ ∃ t, r t d ∧ r y t)
    (hadjoin : ∀ y, r y b ↔ r y u ∨ y = a)
    (hinter : ∀ s t, ∃ k, ∀ z, r z k ↔ r z s ∧ r z t) : FoundedPart r a := by
  have hsub : Contained r a u := by
    intro x hx
    obtain ⟨t, ht⟩ := hcovered x hx
    exact (hunion x).2 ⟨t, (hcollect t).2 ⟨x, hx, ht⟩, ht.1⟩
  have htU : TransitiveSet r u := by
    intro x y hx hy
    obtain ⟨t, ht, hxt⟩ := (hunion x).1 hx
    obtain ⟨_, _, he⟩ := (hcollect t).1 ht
    exact (hunion y).2 ⟨t, ht, he.2.1 x y hxt hy⟩
  refine ⟨b, ?_, (hadjoin a).2 (Or.inr rfl), ?_⟩
  · intro x y hx hy
    refine (hadjoin y).2 (Or.inl ?_)
    rcases (hadjoin x).1 hx with h | rfl
    · exact htU x y h hy
    · exact hsub y hy
  · intro s hs hne
    by_cases hmeet : ∃ z, r z s ∧ r z u
    · obtain ⟨z, hzs, hzu⟩ := hmeet
      obtain ⟨t, htd, hzt⟩ := (hunion z).1 hzu
      obtain ⟨i, hia, he⟩ := (hcollect t).1 htd
      obtain ⟨k, hk⟩ := hinter s t
      obtain ⟨x, hx, hmin⟩ := envelope_founded (hchildren i hia) he k
        (fun y hy ↦ ((hk y).1 hy).2) ⟨z, (hk z).2 ⟨hzs, hzt⟩⟩
      obtain ⟨hxs, hxt⟩ := (hk x).1 hx
      refine ⟨x, hxs, fun y hys hyx ↦ ?_⟩
      have hyt := he.2.1 x y hxt hyx
      exact hmin y ((hk y).2 ⟨hys, hyt⟩) hyx
    · obtain ⟨x, hxs⟩ := hne
      obtain hxu | rfl := (hadjoin x).1 (hs x hxs)
      · exact (hmeet ⟨x, hxs, hxu⟩).elim
      · exact ⟨x, hxs, fun y hys hyx ↦ hmeet ⟨y, hys, hsub y hyx⟩⟩

end RawClosure
end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace RawClosure

variable {M : Type*} {α : Type*} (r : M → M → Prop)

private def older (a : M ⊕ α) : M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl a
private def fresh : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_older (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit ↦ x)) (older a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_fresh (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit ↦ x)) fresh = x := rfl

theorem fo_transitive (a : M ⊕ α) : FO r (fun v ↦ TransitiveSet r (value v a)) := by
  let x : M ⊕ (α ⊕ Unit) := fresh
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := fresh
  have h := (((fo_mem r (older x) (older (older a))).imp
    ((fo_mem r y (older x)).imp (fo_mem r y (older (older a))))).forall₁).forall₁
  exact h.congr (fun v ↦ by simpa [TransitiveSet, x, y] using
    (show (∀ x y : M, r x (value v a) → r y x → r y (value v a)) ↔
      (∀ x y : M, r x (value v a) → r y x → r y (value v a)) from Iff.rfl))

theorem fo_all_transitive_containers (a b : M ⊕ α) :
    FO r (fun v ↦ ∀ u, TransitiveSet r u → r (value v a) u → r (value v b) u) := by
  let u : M ⊕ (α ⊕ Unit) := fresh
  have h := ((fo_transitive r u).imp ((fo_mem r (older a) u).imp (fo_mem r (older b) u))).forall₁
  exact h.congr (fun v ↦ by simp [u])

theorem fo_envelope (a t : M ⊕ α) : FO r (fun v ↦ Envelope r (value v a) (value v t)) := by
  let u : M ⊕ (α ⊕ Unit) := fresh
  have hmin := ((fo_transitive r u).imp
    ((fo_mem r (older a) u).imp (fo_subset r (older t) u))).forall₁
  refine ((fo_mem r a t).and ((fo_transitive r t).and hmin)).congr (fun v ↦ ?_)
  simp [Envelope, Contained, Subset, u]

theorem fo_nonempty (s : M ⊕ α) : FO r (fun v ↦ ∃ x, r x (value v s)) := by
  exact (fo_mem r fresh (older s)).exists₁.congr (fun v ↦ by simp)

theorem fo_has_minimal (s : M ⊕ α) :
    FO r (fun v ↦ ∃ x, r x (value v s) ∧ ∀ y, r y (value v s) → ¬r y x) := by
  let x : M ⊕ (α ⊕ Unit) := fresh
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := fresh
  have hmin := ((fo_mem r y (older (older s))).imp (fo_mem r y (older x)).not).forall₁
  exact ((fo_mem r x (older s)).and hmin).exists₁.congr (fun v ↦ by simp [x, y])

theorem fo_internally_founded (t : M ⊕ α) :
    FO r (fun v ↦ InternallyFounded r (value v t)) := by
  let s : M ⊕ (α ⊕ Unit) := fresh
  have h := ((fo_subset r s (older t)).imp ((fo_nonempty r s).imp (fo_has_minimal r s))).forall₁
  exact h.congr (fun v ↦ by simp [InternallyFounded, Contained, Subset, s])

theorem fo_founded (a : M ⊕ α) : FO r (fun v ↦ FoundedPart r (value v a)) := by
  let t : M ⊕ (α ⊕ Unit) := fresh
  have h := ((fo_transitive r t).and ((fo_mem r (older a) t).and (fo_internally_founded r t))).exists₁
  exact h.congr (fun v ↦ by simp [FoundedPart, t])

variable {r}

theorem envelope_of_container (hr : BoundedReplacement r) {x : M} (hx : HasEnvelope r x) :
    ∃ s, Envelope r x s := by
  obtain ⟨t, ht, hxt⟩ := hx
  have hdef : Definable₁ r (fun z ↦ ∀ u, TransitiveSet r u → r x u → r z u) :=
    fo_all_transitive_containers r (α := Unit) (Sum.inl x) (Sum.inr ())
  obtain ⟨s, hs⟩ := separation hr hdef t
  exact ⟨s, envelope_of_intersection ht hxt hs⟩

theorem founded_set_closed (hr : BoundedReplacement r) (hi : Infinity r)
    (a : M) (hchildren : ∀ x, r x a → FoundedPart r x) : FoundedPart r a := by
  have hcovered (x : M) (hx : r x a) : ∃ t, Envelope r x t := by
    obtain ⟨t, ht, hxt, _⟩ := hchildren x hx
    exact envelope_of_container hr ⟨t, ht, hxt⟩
  have hdef : Definable₂ r (Envelope r) := fo_envelope r (Sum.inr 0) (Sum.inr 1)
  obtain ⟨d, hd⟩ := coext_replacement hr hdef a (fun _ _ _ _ h₁ h₂ ↦ envelope_coext h₁ h₂)
  have hUnionDef : Definable₂ r (fun t y ↦ r y t) := fo_mem r (Sum.inr 1) (Sum.inr 0)
  obtain ⟨u, hu⟩ := hr _ hUnionDef d (fun t htd ↦ by
    obtain ⟨_, _, ht⟩ := (hd t).1 htd
    exact ⟨t, fun y hyt z hzy ↦ ht.2.1 y z hyt hzy⟩)
  have hsub : Contained r a u := by
    intro x hx
    obtain ⟨t, ht⟩ := hcovered x hx
    exact (hu x).2 ⟨t, (hd t).2 ⟨x, hx, ht⟩, ht.1⟩
  have htU : TransitiveSet r u := by
    intro x y hx hy
    obtain ⟨t, ht, hxt⟩ := (hu x).1 hx
    obtain ⟨_, _, he⟩ := (hd t).1 ht
    exact (hu y).2 ⟨t, ht, he.2.1 x y hxt hy⟩
  obtain ⟨I, e, _, he, _⟩ := hi
  have hAdjoinDef : Definable₂ r (fun _ y ↦ r y u ∨ y = a) :=
    (fo_mem r (Sum.inr 1) (Sum.inl u)).or (fo_eq r (Sum.inr 1) (Sum.inl a))
  obtain ⟨b, hb⟩ := hr _ hAdjoinDef I (fun _ _ ↦
    ⟨u, fun y hy ↦ hy.elim (fun hy z hz ↦ htU y z hy hz) (fun hy ↦ hy ▸ hsub)⟩)
  have hb' (y : M) : r y b ↔ r y u ∨ y = a := (hb y).trans
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨e, he, h⟩⟩
  refine founded_from_founded_members hchildren hd hcovered hu hb' ?_
  intro s t
  exact separation hr (p := fun z : M ↦ r z t)
    (fo_mem r (α := Unit) (Sum.inr ()) (Sum.inl t)) s

end RawClosure
end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace RawGraphs

variable {M : Type*} {α : Type*} (r : M → M → Prop)

def PairObject (a b p : M) : Prop := ∀ z, r z p ↔ z = a ∨ z = b

def PowerObject (a p : M) : Prop := ∀ z, r z p ↔ Subset r z a

def PairCode (a b p : M) : Prop := ∃ s t,
  PairObject r a a s ∧ PairObject r a b t ∧ PairObject r s t p

def GraphRel (G a b : M) : Prop := ∃ p, r p G ∧ PairCode r a b p

private def older (a : M ⊕ α) : M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl a
private def fresh : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_older (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit ↦ x)) (older a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_fresh (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit ↦ x)) fresh = x := rfl

theorem fo_pair (a b p : M ⊕ α) : FO r (fun v ↦ PairObject r (value v a) (value v b) (value v p)) := by
  have h := ((fo_mem r fresh (older p)).iff
    ((fo_eq r fresh (older a)).or (fo_eq r fresh (older b)))).forall₁
  exact h.congr (fun v ↦ by simp [PairObject])

theorem fo_pair_code (a b p : M ⊕ α) : FO r (fun v ↦ PairCode r (value v a) (value v b) (value v p)) := by
  let s : M ⊕ (α ⊕ Unit) := fresh
  let t : M ⊕ ((α ⊕ Unit) ⊕ Unit) := fresh
  have h := ((fo_pair r (older (older a)) (older (older a)) (older s)).and
    ((fo_pair r (older (older a)) (older (older b)) t).and
      (fo_pair r (older s) t (older (older p))))).exists₁.exists₁
  exact h.congr (fun v ↦ by simp [PairCode, s, t])

theorem fo_graph (G a b : M ⊕ α) : FO r (fun v ↦ GraphRel r (value v G) (value v a) (value v b)) := by
  exact (((fo_mem r fresh (older G)).and (fo_pair_code r (older a) (older b) fresh)).exists₁).congr
    (fun v ↦ by simp [GraphRel])

variable {r}

theorem raw_pair (hr : BoundedReplacement r) (hi : Infinity r) (a b : M) :
    ∃ p, PairObject r a b p := by
  obtain ⟨I, e, he, hI, hsucc⟩ := hi
  obtain ⟨s, hsI, hs⟩ := hsucc e hI
  have hes : e ≠ s := by
    intro h
    have hmem : r e s := (hs e).2 (Or.inr rfl)
    exact he e (h.symm ▸ hmem)
  let P (x y : M) := x = e ∧ y = a ∨ x = s ∧ y = b
  have hdef : Definable₂ r P :=
    ((fo_eq r (Sum.inr 0) (Sum.inl e)).and (fo_eq r (Sum.inr 1) (Sum.inl a))).or
      ((fo_eq r (Sum.inr 0) (Sum.inl s)).and (fo_eq r (Sum.inr 1) (Sum.inl b)))
  have hfun (x : M) (_ : r x I) (y z : M) (hy : P x y) (hz : P x z) : Coext r y z := by
    have heq : y = z := by
      rcases hy with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hz with ⟨h', rfl⟩ | ⟨h', rfl⟩
      · rfl
      · exact (hes (h.symm.trans h')).elim
      · exact (hes (h'.symm.trans h)).elim
      · rfl
    rw [heq]
    exact fun _ ↦ Iff.rfl
  obtain ⟨p, hp⟩ := coext_replacement hr hdef I hfun
  refine ⟨p, fun z ↦ (hp z).trans ?_⟩
  constructor
  · rintro ⟨x, _, h⟩
    exact h.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  · rintro (rfl | rfl)
    · exact ⟨e, hI, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨s, hsI, Or.inr ⟨rfl, rfl⟩⟩

theorem raw_powerset (hr : BoundedReplacement r) (hi : Infinity r) (a : M) :
    ∃ p, PowerObject r a p := by
  obtain ⟨I, e, _, he, _⟩ := hi
  have hd : Definable₂ r (fun _ y ↦ Subset r y a) := fo_subset r (Sum.inr 1) (Sum.inl a)
  obtain ⟨p, hp⟩ := hr _ hd I (fun _ _ ↦ ⟨a, fun _ h ↦ h⟩)
  exact ⟨p, fun z ↦ (hp z).trans ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨e, he, h⟩⟩⟩

theorem pair_code_exists (hr : BoundedReplacement r) (hi : Infinity r) (a b : M) :
    ∃ p, PairCode r a b p := by
  obtain ⟨s, hs⟩ := raw_pair hr hi a a
  obtain ⟨t, ht⟩ := raw_pair hr hi a b
  obtain ⟨p, hp⟩ := raw_pair hr hi s t
  exact ⟨p, s, t, hs, ht, hp⟩

private theorem pair_code_inter {a b p z : M} (hp : PairCode r a b p) :
    (∀ q, r q p → r z q) ↔ z = a := by
  obtain ⟨s, t, hs, ht, hp⟩ := hp
  constructor
  · intro h
    exact ((hs z).1 (h s ((hp s).2 (Or.inl rfl)))).elim id id
  · rintro rfl q hq
    rcases (hp q).1 hq with h | h
    · rw [h]
      exact (hs _).2 (Or.inl rfl)
    · rw [h]
      exact (ht _).2 (Or.inl rfl)

private theorem pair_code_union {a b p z : M} (hp : PairCode r a b p) :
    (∃ q, r q p ∧ r z q) ↔ z = a ∨ z = b := by
  obtain ⟨s, t, hs, ht, hp⟩ := hp
  constructor
  · rintro ⟨q, hq, hz⟩
    rcases (hp q).1 hq with rfl | rfl
    · exact Or.inl (((hs z).1 hz).elim id id)
    · exact (ht z).1 hz
  · intro h
    exact ⟨t, (hp t).2 (Or.inr rfl), (ht z).2 h⟩

theorem pair_code_injective {p a b c d : M} (h : PairCode r a b p) (h' : PairCode r c d p) :
    a = c ∧ b = d := by
  have hac : a = c := (pair_code_inter (z := a) h').1 ((pair_code_inter h).2 rfl)
  subst c
  have hb := (pair_code_union (z := b) h').1 ((pair_code_union h).2 (Or.inr rfl))
  rcases hb with hba | hbd
  · have hd := (pair_code_union (z := d) h).1 ((pair_code_union h').2 (Or.inr rfl))
    exact ⟨rfl, hd.elim (fun hda ↦ hba.trans hda.symm) Eq.symm⟩
  · exact ⟨rfl, hbd⟩

private theorem fo_exists_codes (C : M) {P : M → M → Prop} (hP : Definable₂ r P) :
    Definable₁ r (fun p ↦ ∃ a b, r a C ∧ r b C ∧ P a b ∧ PairCode r a b p) := by
  let p : M ⊕ Unit := Sum.inr ()
  let a : M ⊕ (Unit ⊕ Unit) := fresh
  let b : M ⊕ ((Unit ⊕ Unit) ⊕ Unit) := fresh
  let f : Fin 2 → M ⊕ ((Unit ⊕ Unit) ⊕ Unit) := fun i ↦ if i = 0 then older a else b
  have h := ((fo_mem r (older a) (Sum.inl C)).and ((fo_mem r b (Sum.inl C)).and
    ((hP.subst f).and (fo_pair_code r (older a) b (older (older p)))))).exists₁.exists₁
  exact h.congr (fun v ↦ by simp [f, a, b, p,
    show ∀ (v : ((Unit ⊕ Unit) ⊕ Unit) → M), value v (Sum.inl C) = C from fun _ ↦ rfl,
    show ∀ (v : Unit → M), value v (Sum.inr ()) = v () from fun _ ↦ rfl])

theorem raw_graph (hr : BoundedReplacement r) (hi : Infinity r) (C : M)
    {P : M → M → Prop} (hP : Definable₂ r P)
    (hC : ∀ a b, P a b → r a C ∧ r b C) : ∃ G, ∀ a b, GraphRel r G a b ↔ P a b := by
  obtain ⟨c₁, hc₁⟩ := raw_powerset hr hi C
  obtain ⟨c₂, hc₂⟩ := raw_powerset hr hi c₁
  obtain ⟨G, hG⟩ := separation hr (fo_exists_codes C hP) c₂
  refine ⟨G, fun a b ↦ ?_⟩
  constructor
  · rintro ⟨p, hp, hcode⟩
    obtain ⟨_, c, d, _, _, hcd, hcode'⟩ := (hG p).1 hp
    obtain ⟨rfl, rfl⟩ := pair_code_injective hcode' hcode
    exact hcd
  · intro hab
    obtain ⟨p, s, t, hs, ht, hp⟩ := pair_code_exists hr hi a b
    obtain ⟨ha, hb⟩ := hC a b hab
    have hsc : r s c₁ := (hc₁ s).2 (fun z hz ↦ by
      rcases (hs z).1 hz with rfl | rfl <;> exact ha)
    have htc : r t c₁ := (hc₁ t).2 (fun z hz ↦ by
      rcases (ht z).1 hz with rfl | rfl
      · exact ha
      · exact hb)
    have hpc : r p c₂ := (hc₂ p).2 (fun z hz ↦ by
      rcases (hp z).1 hz with rfl | rfl
      · exact hsc
      · exact htc)
    have h : PairCode r a b p := ⟨s, t, hs, ht, hp⟩
    exact ⟨p, (hG p).2 ⟨hpc, a, b, ha, hb, hab, h⟩, h⟩

end RawGraphs
end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace RawClosure

variable {M : Type*} (r : M → M → Prop)

/-- Membership in a saturated object is invariant under coextensionality of the member. -/
def Saturated (a : M) : Prop :=
  ∀ x y, r x a → Coext r x y → r y a

/-- A pure object belongs to the founded part and has a least transitive envelope
whose members are all saturated. -/
def Pure (a : M) : Prop :=
  FoundedPart r a ∧ ∃ t, Envelope r a t ∧ ∀ z, r z t → Saturated r z

private def pureLift {α : Type*} (a : M ⊕ α) : M ⊕ (α ⊕ Unit) :=
  Sum.map id Sum.inl a

private def pureFresh {α : Type*} : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_pureLift {α : Type*} (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit ↦ x)) (pureLift a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_pureFresh {α : Type*} (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit ↦ x)) pureFresh = x := rfl

theorem fo_saturated {α : Type*} (a : M ⊕ α) :
    FO r (fun v ↦ Saturated r (value v a)) := by
  let x : M ⊕ (α ⊕ Unit) := pureFresh
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := pureFresh
  let A := pureLift (pureLift a)
  exact ((((fo_mem r (pureLift x) A).imp
    ((fo_coext r (pureLift x) y).imp (fo_mem r y A))).forall₁).forall₁).congr
    (fun v ↦ by simp [Saturated, x, y, A])

theorem fo_pure {α : Type*} (a : M ⊕ α) : FO r (fun v ↦ Pure r (value v a)) := by
  let t : M ⊕ (α ⊕ Unit) := pureFresh
  let z : M ⊕ ((α ⊕ Unit) ⊕ Unit) := pureFresh
  have hall := ((fo_mem r z (pureLift t)).imp (fo_saturated r z)).forall₁
  exact ((fo_founded r a).and (((fo_envelope r (pureLift a) t).and hall).exists₁)).congr
    (fun v ↦ by simp [Pure, t, z])

private theorem fo_root_or_below_child {α : Type*} (a z : M ⊕ α) :
    FO r (fun v ↦ value v z = value v a ∨ ∃ x, r x (value v a) ∧
      ∀ u, TransitiveSet r u → r x u → r (value v z) u) := by
  let x : M ⊕ (α ⊕ Unit) := pureFresh
  have hbelow := ((fo_mem r x (pureLift a)).and
    (fo_all_transitive_containers r x (pureLift z))).exists₁
  exact ((fo_eq r z a).or hbelow).congr (fun v ↦ by simp [x])

variable {r}

theorem saturated_coext {a b : M} (ha : Saturated r a) (hab : Coext r a b) :
    Saturated r b := fun x y hxb hxy ↦ (hab y).mp (ha x y ((hab x).mpr hxb) hxy)

theorem pure_saturated {a : M} (ha : Pure r a) : Saturated r a := by
  obtain ⟨_, t, ht, hsat⟩ := ha
  exact hsat a ht.1

theorem pure_downward (hr : BoundedReplacement r) {a x : M}
    (ha : Pure r a) (hxa : r x a) : Pure r x := by
  obtain ⟨hfa, t, ht, hsat⟩ := ha
  have hxt : r x t := ht.2.1 a x ht.1 hxa
  obtain ⟨s, hs⟩ := envelope_of_container hr ⟨t, ht.2.1, hxt⟩
  exact ⟨founded_downward hfa hxa, s, hs,
    fun z hzs ↦ hsat z (hs.2.2 t ht.2.1 hxt z hzs)⟩

/-- The least transitive envelope consists of the root and the points contained
in every transitive envelope of some immediate member of the root. -/
theorem envelope_members_iff_root_or (hr : BoundedReplacement r) {a t z : M}
    (ht : Envelope r a t) : r z t ↔ z = a ∨
      ∃ x, r x a ∧ ∀ u, TransitiveSet r u → r x u → r z u := by
  constructor
  · intro hzt
    have hdef : Definable₁ r (fun z ↦ z = a ∨ ∃ x, r x a ∧
        ∀ u, TransitiveSet r u → r x u → r z u) :=
      fo_root_or_below_child r (Sum.inl a) (Sum.inr ())
    obtain ⟨s, hs⟩ := separation hr hdef t
    have has : r a s := (hs a).mpr ⟨ht.1, Or.inl rfl⟩
    have hts : TransitiveSet r s := by
      intro x y hxs hyx
      obtain ⟨hxt, hx⟩ := (hs x).mp hxs
      refine (hs y).mpr ⟨ht.2.1 x y hxt hyx, Or.inr ?_⟩
      rcases hx with rfl | ⟨w, hwa, hall⟩
      · exact ⟨y, hyx, fun _ _ hy ↦ hy⟩
      · exact ⟨w, hwa, fun u hu hwu ↦ hu x y (hall u hu hwu) hyx⟩
    exact ((hs z).mp (ht.2.2 s hts has z hzt)).2
  · rintro (rfl | ⟨x, hxa, hall⟩)
    · exact ht.1
    · exact hall t ht.2.1 (ht.2.1 a x ht.1 hxa)

theorem pure_set_closed (hr : BoundedReplacement r) (hi : Infinity r) {a : M}
    (hsa : Saturated r a) (hchildren : ∀ x, r x a → Pure r x) : Pure r a := by
  have hfa : FoundedPart r a := founded_set_closed hr hi a (fun x hx ↦ (hchildren x hx).1)
  have hca : HasEnvelope r a := by
    obtain ⟨t, htrans, hat, _⟩ := hfa
    exact ⟨t, htrans, hat⟩
  obtain ⟨t, ht⟩ := envelope_of_container hr hca
  refine ⟨hfa, t, ht, fun z hzt ↦ ?_⟩
  rcases (envelope_members_iff_root_or hr ht).mp hzt with rfl | ⟨x, hxa, hall⟩
  · exact hsa
  · obtain ⟨_, v, hv, hs⟩ := hchildren x hxa
    exact hs z (hall v hv.2.1 hv.1)

theorem pure_coext (hr : BoundedReplacement r) (hi : Infinity r) {a b : M}
    (ha : Pure r a) (hab : Coext r a b) : Pure r b :=
  pure_set_closed hr hi (saturated_coext (pure_saturated ha) hab)
    (fun x hxb ↦ pure_downward hr ha ((hab x).mpr hxb))

/-- The interpreted equality of pure objects is extensional on the interpreted domain. -/
theorem pure_extensionality (hr : BoundedReplacement r) {a b : M}
    (ha : Pure r a) (hb : Pure r b) :
    (∀ z, Pure r z → (r z a ↔ r z b)) ↔ Coext r a b := by
  constructor
  · intro h z
    constructor
    · intro hza
      exact (h z (pure_downward hr ha hza)).mp hza
    · intro hzb
      exact (h z (pure_downward hr hb hzb)).mpr hzb
  · exact fun h z _ ↦ h z

theorem pure_mem_congr {x y a b : M}
    (ha : Pure r a) (hxy : Coext r x y) (hab : Coext r a b) :
    r x a ↔ r y b := by
  have hs := pure_saturated ha
  exact ⟨fun hx ↦ (hab y).mp (hs x y hx hxy),
    fun hy ↦ hs y x ((hab y).mpr hy) (fun z ↦ (hxy z).symm)⟩

theorem pure_empty (hr : BoundedReplacement r) (hi : Infinity r) :
    ∃ e, Pure r e ∧ EmptyObject r e := by
  have hi' := hi
  obtain ⟨I, e, he, _, _⟩ := hi'
  refine ⟨e, pure_set_closed hr hi ?_ ?_, he⟩
  · exact fun x _ hx _ ↦ (he x hx).elim
  · exact fun x hx ↦ (he x hx).elim

theorem pure_pairing (hr : BoundedReplacement r) (hi : Infinity r) {p q : M}
    (hp : Pure r p) (hq : Pure r q) :
    ∃ b, Pure r b ∧ ∀ y, r y b ↔ Coext r y p ∨ Coext r y q := by
  classical
  have hi' := hi
  obtain ⟨I, e, hempty, heI, hsucc⟩ := hi'
  obtain ⟨s, hsI, hs⟩ := hsucc e heI
  have hes : e ≠ s := by
    intro h
    have hes' : r e s := (hs e).mpr (Or.inr rfl)
    exact hempty e (h.symm ▸ hes')
  let φ (x y : M) := (x = e ∧ Coext r y p) ∨ (x = s ∧ Coext r y q)
  have hd : Definable₂ r φ :=
    ((fo_eq r (Sum.inr 0) (Sum.inl e)).and (fo_coext r (Sum.inr 1) (Sum.inl p))).or
      ((fo_eq r (Sum.inr 0) (Sum.inl s)).and (fo_coext r (Sum.inr 1) (Sum.inl q)))
  have hbound (x : M) (_ : r x I) : ∃ z, ∀ y, φ x y → Subset r y z := by
    by_cases hx : x = e
    · subst x
      refine ⟨p, fun y hy z hz ↦ ?_⟩
      rcases hy with ⟨_, hy⟩ | ⟨h, _⟩
      · exact (hy z).mp hz
      · exact (hes h).elim
    · refine ⟨q, fun y hy z hz ↦ ?_⟩
      rcases hy with ⟨h, _⟩ | ⟨_, hy⟩
      · exact (hx h).elim
      · exact (hy z).mp hz
  obtain ⟨b, hb⟩ := hr φ hd I hbound
  have hb' (y : M) : r y b ↔ Coext r y p ∨ Coext r y q := (hb y).trans (by
    constructor
    · rintro ⟨x, _, hx⟩
      exact hx.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    · rintro (hy | hy)
      · exact ⟨e, heI, Or.inl ⟨rfl, hy⟩⟩
      · exact ⟨s, hsI, Or.inr ⟨rfl, hy⟩⟩)
  refine ⟨b, pure_set_closed hr hi ?_ ?_, hb'⟩
  · intro x y hx hxy
    apply (hb' y).mpr
    exact ((hb' x).mp hx).elim
      (fun h ↦ Or.inl (fun z ↦ (hxy z).symm.trans (h z)))
      (fun h ↦ Or.inr (fun z ↦ (hxy z).symm.trans (h z)))
  · intro x hx
    rcases (hb' x).mp hx with h | h
    · exact pure_coext hr hi hp (fun z ↦ (h z).symm)
    · exact pure_coext hr hi hq (fun z ↦ (h z).symm)

theorem pure_union (hr : BoundedReplacement r) (hi : Infinity r) {a : M} (ha : Pure r a) :
    ∃ b, Pure r b ∧ ∀ y, r y b ↔ ∃ x, r x a ∧ r y x := by
  have hdef : Definable₂ r (fun x y ↦ r y x) := fo_mem r (Sum.inr 1) (Sum.inr 0)
  have hchild (x : M) (hx : r x a) : Pure r x := pure_downward hr ha hx
  obtain ⟨b, hb⟩ := hr _ hdef a (fun x hx ↦ by
    obtain ⟨_, t, ht, _⟩ := hchild x hx
    exact ⟨t, fun y hy z hz ↦ ht.2.1 y z (ht.2.1 x y ht.1 hy) hz⟩)
  refine ⟨b, pure_set_closed hr hi ?_ ?_, hb⟩
  · intro x y hx hxy
    obtain ⟨z, hza, hxz⟩ := (hb x).mp hx
    exact (hb y).mpr ⟨z, hza, pure_saturated (hchild z hza) x y hxz hxy⟩
  · intro y hy
    obtain ⟨x, hxa, hyx⟩ := (hb y).mp hy
    exact pure_downward hr (hchild x hxa) hyx

theorem pure_power (hr : BoundedReplacement r) (hi : Infinity r) (a : M) :
    ∃ b, Pure r b ∧ ∀ y, r y b ↔ Pure r y ∧ Subset r y a := by
  have hi' := hi
  obtain ⟨I, e, _, heI, _⟩ := hi'
  have hdef : Definable₂ r (fun _ y ↦ Pure r y ∧ Subset r y a) :=
    (fo_pure r (Sum.inr 1)).and (fo_subset r (Sum.inr 1) (Sum.inl a))
  obtain ⟨b, hb⟩ := hr _ hdef I (fun _ _ ↦ ⟨a, fun _ hy ↦ hy.2⟩)
  have hb' (y : M) : r y b ↔ Pure r y ∧ Subset r y a := (hb y).trans
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨e, heI, h⟩⟩
  refine ⟨b, pure_set_closed hr hi ?_ (fun y hy ↦ ((hb' y).mp hy).1), hb'⟩
  intro x y hxb hxy
  obtain ⟨hx, hsub⟩ := (hb' x).mp hxb
  exact (hb' y).mpr ⟨pure_coext hr hi hx hxy, fun z hz ↦ hsub z ((hxy z).mpr hz)⟩

theorem pure_separation (hr : BoundedReplacement r) (hi : Infinity r) {a : M}
    (ha : Pure r a) {p : M → Prop} (hdef : Definable₁ r p)
    (hcongr : ∀ x y, Pure r x → Pure r y → Coext r x y → p x → p y) :
    ∃ b, Pure r b ∧ ∀ y, r y b ↔ r y a ∧ p y := by
  obtain ⟨b, hb⟩ := separation hr hdef a
  refine ⟨b, pure_set_closed hr hi ?_ (fun y hy ↦ pure_downward hr ha ((hb y).mp hy).1), hb⟩
  intro x y hx hxy
  obtain ⟨hxa, hpx⟩ := (hb x).mp hx
  have hya := pure_saturated ha x y hxa hxy
  exact (hb y).mpr ⟨hya, hcongr x y (pure_downward hr ha hxa) (pure_downward hr ha hya) hxy hpx⟩

theorem pure_replacement (hr : BoundedReplacement r) (hi : Infinity r) {a : M}
    (ha : Pure r a) {p : M → M → Prop} (hdef : Definable₂ r p)
    (hcongr : ∀ x y z, Pure r x → Pure r y → Pure r z → Coext r y z → p x y → p x z)
    (hfun : ∀ x, r x a → ∀ y z, Pure r y → Pure r z → p x y → p x z → Coext r y z) :
    ∃ b, Pure r b ∧ ∀ y, r y b ↔ ∃ x, r x a ∧ Pure r y ∧ p x y := by
  have hdef' : Definable₂ r (fun x y ↦ Pure r y ∧ p x y) := (fo_pure r (Sum.inr 1)).and hdef
  obtain ⟨b, hb⟩ := coext_replacement hr hdef' a (fun x hx y z hy hz ↦
    hfun x hx y z hy.1 hz.1 hy.2 hz.2)
  refine ⟨b, pure_set_closed hr hi ?_ ?_, hb⟩
  · intro y z hy hco
    obtain ⟨x, hxa, hpy, hrel⟩ := (hb y).mp hy
    have hpz := pure_coext hr hi hpy hco
    exact (hb z).mpr ⟨x, hxa, hpz, hcongr x y z (pure_downward hr ha hxa) hpy hpz hco hrel⟩
  · intro y hy
    obtain ⟨_, _, hpy, _⟩ := (hb y).mp hy
    exact hpy

theorem pure_foundation (hr : BoundedReplacement r) {a : M}
    (ha : Pure r a) (hne : ∃ x, r x a) :
    ∃ x, Pure r x ∧ r x a ∧ ∀ y, r y a → ¬r y x := by
  obtain ⟨t, ht, hat, hw⟩ := ha.1
  obtain ⟨x, hxa, hmin⟩ := hw a (fun z hz ↦ ht a z hat hz) hne
  exact ⟨x, pure_downward hr ha hxa, hxa, hmin⟩

end RawClosure
end OMA.S_mo_291007

open FirstOrder

namespace OMA.S_mo_291007
namespace UniformFormula

universe u v

variable {M : Type u} {α : Type v}

def eval (r : M → M → Prop) (φ : MemLanguage.Formula α) (v : α → M) : Prop :=
  letI := memStructure r
  φ.Realize v

private def atom (a b : α) : MemLanguage.Formula α :=
  memSymbol.formula₂ (.var a) (.var b)

@[simp] private theorem eval_atom (r : M → M → Prop) (v : α → M) (a b : α) :
    eval r (atom a b) v ↔ r (v a) (v b) := by
  let := memStructure r
  change (atom a b).Realize v ↔ _
  rw [atom, Language.Formula.realize_rel₂]
  rfl

@[simp] private theorem eval_not (r : M → M → Prop) (v : α → M) (φ : MemLanguage.Formula α) :
    eval r φ.not v ↔ ¬eval r φ v := Iff.rfl

@[simp] private theorem eval_and (r : M → M → Prop) (v : α → M)
    (φ ψ : MemLanguage.Formula α) :
    eval r (φ ⊓ ψ) v ↔ eval r φ v ∧ eval r ψ v := by
  let := memStructure r
  exact Language.Formula.realize_inf

@[simp] private theorem eval_imp (r : M → M → Prop) (v : α → M)
    (φ ψ : MemLanguage.Formula α) :
    eval r (φ.imp ψ) v ↔ (eval r φ v → eval r ψ v) := by
  let := memStructure r
  exact Language.Formula.realize_imp

@[simp] private theorem eval_iff (r : M → M → Prop) (v : α → M)
    (φ ψ : MemLanguage.Formula α) :
    eval r (φ.iff ψ) v ↔ (eval r φ v ↔ eval r ψ v) := by
  let := memStructure r
  exact Language.Formula.realize_iff

private noncomputable def all₁ (φ : MemLanguage.Formula (α ⊕ Unit)) : MemLanguage.Formula α :=
  φ.iAlls Unit

private noncomputable def ex₁ (φ : MemLanguage.Formula (α ⊕ Unit)) : MemLanguage.Formula α :=
  φ.iExs Unit

private theorem unit_valuation (w : Unit → M) : (fun _ : Unit => w ()) = w := by
  funext i
  cases i
  rfl

@[simp] private theorem eval_all₁ (r : M → M → Prop) (v : α → M)
    (φ : MemLanguage.Formula (α ⊕ Unit)) :
    eval r (all₁ φ) v ↔ ∀ x : M, eval r φ (Sum.elim v (fun _ : Unit => x)) := by
  let := memStructure r
  change (φ.iAlls Unit).Realize v ↔ _
  rw [Language.Formula.realize_iAlls]
  constructor
  · exact fun h x => h (fun _ => x)
  · intro h w
    rw [← unit_valuation w]
    exact h (w ())

@[simp] private theorem eval_ex₁ (r : M → M → Prop) (v : α → M)
    (φ : MemLanguage.Formula (α ⊕ Unit)) :
    eval r (ex₁ φ) v ↔ ∃ x : M, eval r φ (Sum.elim v (fun _ : Unit => x)) := by
  let := memStructure r
  change (φ.iExs Unit).Realize v ↔ _
  rw [Language.Formula.realize_iExs]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w (), ?_⟩
    rw [unit_valuation w]
    exact hw
  · rintro ⟨x, h⟩
    exact ⟨fun _ => x, h⟩

private abbrev old (a : α) : α ⊕ Unit := Sum.inl a
private abbrev new : α ⊕ Unit := Sum.inr ()

private noncomputable def subset (a b : α) : MemLanguage.Formula α :=
  all₁ ((atom new (old a)).imp (atom new (old b)))

@[simp] private theorem eval_subset (r : M → M → Prop) (v : α → M) (a b : α) :
    eval r (subset a b) v ↔ RawClosure.Contained r (v a) (v b) := by
  simp [subset, RawClosure.Contained]

/-- This formula defines coextensional equality in every membership structure.
Its two inputs are free variable names. -/
noncomputable def coext (a b : α) : MemLanguage.Formula α :=
  all₁ ((atom new (old a)).iff (atom new (old b)))

@[simp] theorem eval_coext (r : M → M → Prop) (v : α → M) (a b : α) :
    eval r (coext a b) v ↔ Coext r (v a) (v b) := by
  simp [coext, Coext]

private noncomputable def transitive (a : α) : MemLanguage.Formula α :=
  all₁ (all₁ ((atom (old new) (old (old a))).imp
    ((atom new (old new)).imp (atom new (old (old a))))))

@[simp] private theorem eval_transitive (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (transitive a) v ↔ RawClosure.TransitiveSet r (v a) := by
  simp [transitive, RawClosure.TransitiveSet]

private noncomputable def nonempty (a : α) : MemLanguage.Formula α :=
  ex₁ (atom new (old a))

@[simp] private theorem eval_nonempty (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (nonempty a) v ↔ ∃ x, r x (v a) := by
  simp [nonempty]

private noncomputable def minimum (a : α) : MemLanguage.Formula α :=
  ex₁ ((atom new (old a)) ⊓ all₁ ((atom new (old (old a))).imp
    (atom new (old new)).not))

@[simp] private theorem eval_minimum (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (minimum a) v ↔ ∃ x, r x (v a) ∧ ∀ y, r y (v a) → ¬r y x := by
  simp [minimum]

private noncomputable def internallyFounded (a : α) : MemLanguage.Formula α :=
  all₁ ((subset new (old a)).imp ((nonempty new).imp (minimum new)))

@[simp] private theorem eval_internallyFounded (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (internallyFounded a) v ↔ RawClosure.InternallyFounded r (v a) := by
  simp [internallyFounded, RawClosure.InternallyFounded]

private noncomputable def founded (a : α) : MemLanguage.Formula α :=
  ex₁ (transitive new ⊓ (atom (old a) new ⊓ internallyFounded new))

@[simp] private theorem eval_founded (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (founded a) v ↔ RawClosure.FoundedPart r (v a) := by
  simp [founded, RawClosure.FoundedPart]

private noncomputable def envelope (a t : α) : MemLanguage.Formula α :=
  atom a t ⊓ (transitive t ⊓
    all₁ ((transitive new).imp ((atom (old a) new).imp (subset (old t) new))))

@[simp] private theorem eval_envelope (r : M → M → Prop) (v : α → M) (a t : α) :
    eval r (envelope a t) v ↔ RawClosure.Envelope r (v a) (v t) := by
  simp [envelope, RawClosure.Envelope]

private noncomputable def saturated (a : α) : MemLanguage.Formula α :=
  all₁ (all₁ ((atom (old new) (old (old a))).imp
    ((coext (old new) new).imp (atom new (old (old a))))))

@[simp] private theorem eval_saturated (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (saturated a) v ↔ RawClosure.Saturated r (v a) := by
  simp [saturated, RawClosure.Saturated]

/-- A single formula, with no parameters, defines the pure founded
interpretation domain in every membership structure. -/
noncomputable def pure (a : α) : MemLanguage.Formula α :=
  founded a ⊓ ex₁ (envelope (old a) new ⊓
    all₁ ((atom new (old new)).imp (saturated new)))

@[simp] theorem eval_pure (r : M → M → Prop) (v : α → M) (a : α) :
    eval r (pure a) v ↔ RawClosure.Pure r (v a) := by
  simp [pure, RawClosure.Pure]

end UniformFormula
end OMA.S_mo_291007

namespace OMA.S_mo_291007.OrdinalIsoUniqueness

variable {M : Type*}

def Coext (r : M → M → Prop) (a b : M) : Prop := ∀ z, r z a ↔ r z b

namespace Coext

variable {r : M → M → Prop} {a b c : M}

theorem symm (h : Coext r a b) : Coext r b a := fun z ↦ (h z).symm

theorem trans (h₁ : Coext r a b) (h₂ : Coext r b c) : Coext r a c :=
  fun z ↦ (h₁ z).trans (h₂ z)

end Coext

def Saturated (r : M → M → Prop) (a : M) : Prop :=
  ∀ x y, Coext r x y → r x a → r y a

/-- The order is the original membership relation on the raw elements of a.
Foundation here quantifies only over subsets represented by objects of M. -/
structure RawOrdinal (r : M → M → Prop) (a : M) : Prop where
  transitive : ∀ x y, r x a → r y x → r y a
  irreflexive : ∀ x, r x a → ¬r x x
  comparable : ∀ x y, r x a → r y a → r x y ∨ x = y ∨ r y x
  orderTrans : ∀ x y z, r x a → r y a → r z a → r x y → r y z → r x z
  founded : ∀ s, (∀ x, r x s → r x a) → (∃ x, r x s) →
    ∃ x, r x s ∧ ∀ y, r y s → ¬r y x

/-- Ambient properties of a pure ordinal used for uniqueness. Membership on its
members descends to their coextension classes because those members are saturated. -/
structure SaturatedOrdinal (r : M → M → Prop) (a : M) : Prop where
  transitive : ∀ x y, r x a → r y x → r y a
  saturated : Saturated r a
  membersSaturated : ∀ x, r x a → Saturated r x
  irreflexive : ∀ x, r x a → ¬r x x
  comparable : ∀ x y, r x a → r y a → r x y ∨ Coext r x y ∨ r y x
  orderTrans : ∀ x y z, r x a → r y a → r z a → r x y → r y z → r x z

/-- A relation that gives a function from raw a to the coextension classes of b,
onto the classes and respecting and reflecting original membership. The graph
is represented by a first-order encoded set when used in the Infinity argument. -/
structure OrdinalIso (r : M → M → Prop) (a b : M) (f : M → M → Prop) : Prop where
  typed : ∀ {x y}, f x y → r x a ∧ r y b
  total : ∀ x, r x a → ∃ y, f x y
  onto : ∀ y, r y b → ∃ x z, f x z ∧ Coext r z y
  functional : ∀ {x y z}, f x y → f x z → Coext r y z
  orderIff : ∀ {x x' y y'}, f x y → f x' y' → (r x x' ↔ r y y')

variable {r : M → M → Prop} {a b c : M} {F G : M → M → Prop}

private theorem transfer_member (hb : SaturatedOrdinal r b) (hc : SaturatedOrdinal r c)
    (hF : OrdinalIso r a b F) (hG : OrdinalIso r a c G) {i y z : M}
    (hy : F i y) (hz : G i z)
    (hprevious : ∀ j p q, r j i → F j p → G j q → Coext r p q)
    {w : M} (hw : r w y) : r w z := by
  obtain ⟨j, p, hf, hp⟩ := hF.onto w (hb.transitive y w (hF.typed hy).2 hw)
  have hpy : r p y := hb.membersSaturated y (hF.typed hy).2 w p hp.symm hw
  have hji : r j i := (hF.orderIff hf hy).2 hpy
  obtain ⟨q, hq⟩ := hG.total j (hF.typed hf).1
  have hqz : r q z := (hG.orderIff hq hz).1 hji
  have hqw : Coext r q w := (hprevious j p q hji hf hq).symm.trans hp
  exact hc.membersSaturated z (hG.typed hz).2 q w hqw hqz

/-- The well-foundedness proof uses exactly one available separation instance,
whose object contains the raw points where the two images are not coextensive. -/
theorem agree_at_every_point (ha : RawOrdinal r a) (hb : SaturatedOrdinal r b)
    (hc : SaturatedOrdinal r c) (hF : OrdinalIso r a b F) (hG : OrdinalIso r a c G)
    {bad : M} (hbad : ∀ i, r i bad ↔
      r i a ∧ ∃ y z, F i y ∧ G i z ∧ ¬Coext r y z) :
    ∀ i y z, F i y → G i z → Coext r y z := by
  classical
  have hno : ∀ i, ¬r i bad := by
    intro j hj
    obtain ⟨i, hi, hmin⟩ := ha.founded bad (fun p hp ↦ ((hbad p).1 hp).1) ⟨j, hj⟩
    obtain ⟨_, y, z, hy, hz, hneq⟩ := (hbad i).1 hi
    have hprevious (j p q : M) (hji : r j i) (hf : F j p) (hg : G j q) : Coext r p q := by
      by_contra hpq
      have hjbad : r j bad := (hbad j).2 ⟨(hF.typed hf).1, p, q, hf, hg, hpq⟩
      exact hmin j hjbad hji
    apply hneq
    intro w
    exact ⟨transfer_member hb hc hF hG hy hz hprevious,
      transfer_member hc hb hG hF hz hy
        (fun i p q hpi hp hq ↦ (hprevious i q p hpi hq hp).symm)⟩
  intro i y z hy hz
  by_contra hne
  exact hno i ((hbad i).2 ⟨(hF.typed hy).1, y, z, hy, hz, hne⟩)

theorem targets_coextensive (ha : RawOrdinal r a) (hb : SaturatedOrdinal r b)
    (hc : SaturatedOrdinal r c) (hF : OrdinalIso r a b F) (hG : OrdinalIso r a c G)
    {bad : M} (hbad : ∀ i, r i bad ↔
      r i a ∧ ∃ y z, F i y ∧ G i z ∧ ¬Coext r y z) : Coext r b c := by
  have hagree := agree_at_every_point ha hb hc hF hG hbad
  intro w
  constructor
  · intro hw
    obtain ⟨i, y, hy, he⟩ := hF.onto w hw
    obtain ⟨z, hz⟩ := hG.total i (hF.typed hy).1
    exact hc.saturated z w ((hagree i y z hy hz).symm.trans he) (hG.typed hz).2
  · intro hw
    obtain ⟨i, z, hz, he⟩ := hG.onto w hw
    obtain ⟨y, hy⟩ := hF.total i (hG.typed hz).1
    exact hb.saturated y w ((hagree i y z hy hz).trans he) (hF.typed hy).2

end OMA.S_mo_291007.OrdinalIsoUniqueness

open FirstOrder

namespace OMA.S_mo_291007

universe u v w

variable {M : Type u} {α : Type v} {N : Type w}
variable {r : M → M → Prop} {D : M → Prop} {E : M → M → Prop}

def termIndex {β : Type*} : MemLanguage.Term β → β
  | .var i => i
  | .func f _ => Empty.elim (show Empty from f)

private theorem termIndex_realize {β : Type*} {K : Type*} (s : K → K → Prop)
    (t : MemLanguage.Term β) (v : β → K) :
    letI := memStructure s
    t.realize v = v (termIndex t) := by
  cases t with
  | var => rfl
  | func f _ => exact Empty.elim (show Empty from f)

/-- Semantics of the standard domain-and-equivalence interpretation of
pure membership. The source language and target language each have exactly
one binary relation. -/
def Relativized (r : M → M → Prop) (D : M → Prop) (E : M → M → Prop) :
    {n : ℕ} → MemLanguage.BoundedFormula α n → (α → M) → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal a b, v, w => E (Sum.elim v w (termIndex a)) (Sum.elim v w (termIndex b))
  | _, .rel .mem ts, v, w =>
      r (Sum.elim v w (termIndex (ts 0))) (Sum.elim v w (termIndex (ts 1)))
  | _, .imp h k, v, w => Relativized r D E h v w → Relativized r D E k v w
  | _, .all h, v, w => ∀ x, D x → Relativized r D E h v (Fin.snoc w x)

private def insertBoundVar {n : ℕ} : (α ⊕ Fin (n+1)) → ((α ⊕ Fin n) ⊕ Unit) :=
  Sum.elim (Sum.inl ∘ Sum.inl)
    (Fin.lastCases (Sum.inr ()) (Sum.inl ∘ Sum.inr))

private theorem extend_assignment {n : ℕ} (v : α ⊕ Fin n → M) (x : M) :
    Sum.elim v (fun _ : Unit => x) ∘ (insertBoundVar : α ⊕ Fin (n+1) → _) =
      Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x) := by
  funext i
  rcases i with a | k
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [insertBoundVar]
    · simp [insertBoundVar]

/-- Relativizing quantifiers to a definable domain and equality to a
definable equivalence stays first-order definable. -/
theorem relativized_fo (hD : Definable₁ r D) (hE : Definable₂ r E)
    {n : ℕ} (φ : MemLanguage.BoundedFormula α n) :
    FO r (fun v : α ⊕ Fin n → M => Relativized r D E φ (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  induction φ with
  | falsum =>
      exact ⟨⊥, fun _ => Iff.rfl⟩
  | equal a b =>
      let f (i : Fin 2) := if i = 0 then termIndex a else termIndex b
      refine (FO.relabel hE f).congr (fun v => ?_)
      have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
        funext i
        cases i <;> rfl
      simp [f, hv, Relativized]
  | rel R ts =>
      cases R
      refine (fo_mem r (Sum.inr (termIndex (ts 0))) (Sum.inr (termIndex (ts 1)))).congr
        (fun v => ?_)
      have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
        funext i
        cases i <;> rfl
      simp [hv, Relativized, value]
  | imp _ _ ih₁ ih₂ =>
      exact ih₁.imp ih₂
  | all h ih =>
      refine ((FO.subst hD (fun _ => Sum.inr (Sum.inr ()))).imp
        (ih.relabel insertBoundVar)).forall₁.congr (fun v => ?_)
      simp only [Relativized, extend_assignment]
      apply forall_congr'
      intro x
      have ha : Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x) ∘ Sum.inl =
          v ∘ Sum.inl := rfl
      have hb : Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) x) ∘ Sum.inr =
          Fin.snoc (v ∘ Sum.inr) x := rfl
      rw [ha, hb]
      rfl

private theorem map_assignment {A B β γ : Type*} (q : A → B)
    (v : β → A) (w : γ → A) :
    Sum.elim (q ∘ v) (q ∘ w) = q ∘ Sum.elim v w := by
  funext i
  cases i <;> rfl

/-- Formula truth is preserved across a surjective quotient map when
identity and membership descend as prescribed. -/
theorem relativized_iff_realize {s : N → N → Prop}
    (q : {x // D x} → N) (hq : Function.Surjective q)
    (hEq : ∀ x y : {x // D x}, q x = q y ↔ E x.val y.val)
    (hMem : ∀ x y : {x // D x}, s (q x) (q y) ↔ r x.val y.val)
    {n : ℕ} (φ : MemLanguage.BoundedFormula α n)
    (v : α → {x // D x}) (w : Fin n → {x // D x}) :
    letI := memStructure s
    φ.Realize (q ∘ v) (q ∘ w) ↔ Relativized r D E φ (Subtype.val ∘ v) (Subtype.val ∘ w) := by
  let := memStructure s
  induction φ with
  | falsum => rfl
  | equal a b =>
      simp only [Language.BoundedFormula.Realize, Relativized, termIndex_realize,
        map_assignment, Function.comp_apply]
      exact hEq _ _
  | rel R args =>
      cases R
      simp only [Language.BoundedFormula.Realize, Relativized, termIndex_realize,
        map_assignment, Function.comp_apply]
      exact hMem _ _
  | imp _ _ ih₁ ih₂ =>
      simp only [Language.BoundedFormula.realize_imp, Relativized, ih₁, ih₂]
  | all ψ ih =>
      rw [Language.BoundedFormula.realize_all]
      change (∀ y : N, ψ.Realize (q ∘ v) (Fin.snoc (q ∘ w) y)) ↔
        (∀ x : M, D x → Relativized r D E ψ (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ w) x))
      have hsnoc (x : {x // D x}) :
          Fin.snoc (q ∘ w) (q x) = q ∘ Fin.snoc w x := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      have hsnoc' (x : {x // D x}) :
          Fin.snoc (Subtype.val ∘ w) x.val = Subtype.val ∘ Fin.snoc w x := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      constructor
      · intro h x hx
        rw [hsnoc' ⟨x, hx⟩]
        apply (ih (Fin.snoc w ⟨x, hx⟩)).mp
        simpa only [hsnoc] using h (q ⟨x, hx⟩)
      · intro h y
        obtain ⟨x, rfl⟩ := hq y
        rw [hsnoc]
        apply (ih (Fin.snoc w x)).mpr
        simpa only [hsnoc'] using h x x.property

/-- Every definable relation on the interpreted quotient has a first-order
lift to the ambient structure on tuples belonging to the interpreted domain. -/
theorem lift_fo_quotient {s : N → N → Prop}
    (hD : Definable₁ r D) (hE : Definable₂ r E)
    (q : {x // D x} → N) (hq : Function.Surjective q)
    (hEq : ∀ x y : {x // D x}, q x = q y ↔ E x.val y.val)
    (hMem : ∀ x y : {x // D x}, s (q x) (q y) ↔ r x.val y.val)
    {p : (α → N) → Prop} (hp : FO s p) :
    ∃ p' : (α → M) → Prop, FO r p' ∧
      ∀ v : α → {x // D x}, p' (Subtype.val ∘ v) ↔ p (q ∘ v) := by
  obtain ⟨φ, hφ⟩ := hp
  classical
  let lift (a : N) := Classical.choose (hq a)
  let f : ((N ⊕ α) ⊕ Fin 0) → M ⊕ α :=
    Sum.elim (Sum.elim (Sum.inl ∘ Subtype.val ∘ lift) Sum.inr) Fin.elim0
  refine ⟨_, (relativized_fo hD hE φ).subst f, fun v => ?_⟩
  have hfree : (value (Subtype.val ∘ v) ∘ f) ∘ Sum.inl =
      Subtype.val ∘ Sum.elim lift v := by
    funext i
    cases i <;> rfl
  have hbound : (value (Subtype.val ∘ v) ∘ f) ∘ Sum.inr =
      Subtype.val ∘ (Fin.elim0 : Fin 0 → {x // D x}) := by
    funext i
    exact i.elim0
  rw [hfree, hbound, ← relativized_iff_realize q hq hEq hMem φ]
  let := memStructure s
  have hdefault : q ∘ (Fin.elim0 : Fin 0 → {x // D x}) = (default : Fin 0 → N) :=
    Subsingleton.elim _ _
  rw [hdefault]
  change φ.Realize (q ∘ Sum.elim lift v) ↔ p (q ∘ v)
  have hvals : q ∘ Sum.elim lift v = value (q ∘ v) := by
    funext i
    cases i with
    | inl a => exact Classical.choose_spec (hq a)
    | inr a => rfl
  rw [hvals]
  exact hφ _

end OMA.S_mo_291007

open FirstOrder

namespace OMA.S_mo_291007

namespace UniformFormula

universe u v w

variable {M : Type u} {α : Type v} {N : Type w}

/-- The fixed interpretation of formulas in the stipulated two-axiom
membership theory. Equality uses the coextension formula. Quantifiers
are restricted by the parameter-free pure founded domain formula. -/
noncomputable def interpretSyntax :
    {n : ℕ} → MemLanguage.BoundedFormula α n → MemLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal a b =>
      Language.BoundedFormula.relabel (fun i : Fin 2 => if i = 0 then termIndex a else termIndex b)
        (coext (0 : Fin 2) 1)
  | _, .rel k ts => .rel k ts
  | _, .imp f g => (interpretSyntax f).imp (interpretSyntax g)
  | n, .all f =>
      .all ((Language.BoundedFormula.relabel (fun _ : Unit => Sum.inr (Fin.last n)) (pure ())).imp
        (interpretSyntax f))

private theorem eval_imported (r : M → M → Prop) {β : Type*} {n : ℕ}
    (f : β → α ⊕ Fin n) (φ : MemLanguage.Formula β) (v : α → M) (w : Fin n → M) :
    letI := memStructure r
    (Language.BoundedFormula.relabel f φ).Realize v w ↔ eval r φ (Sum.elim v w ∘ f) := by
  let := memStructure r
  rw [Language.BoundedFormula.realize_relabel]
  have hw : w ∘ Fin.castAdd 0 = w := by
    funext i
    exact congrArg w (Fin.ext rfl)
  rw [hw]
  have hlast : w ∘ Fin.natAdd n = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [hlast]
  rfl

/-- The syntax-level interpretation realizes exactly the relativized
semantics, uniformly in the ambient membership structure. -/
theorem interpretSyntax_realize (r : M → M → Prop)
    {n : ℕ} (φ : MemLanguage.BoundedFormula α n) (v : α → M) (w : Fin n → M) :
    letI := memStructure r
    (interpretSyntax φ).Realize v w ↔ Relativized r (RawClosure.Pure r) (Coext r) φ v w := by
  let := memStructure r
  induction φ with
  | falsum => rfl
  | equal a b =>
      rw [interpretSyntax, eval_imported r, eval_coext]
      simp [Relativized]
  | rel R args =>
      cases R
      simp only [interpretSyntax, Language.BoundedFormula.Realize, Relativized, termIndex_realize]
      rfl
  | imp _ _ ih₁ ih₂ =>
      simp only [interpretSyntax, Relativized, Language.BoundedFormula.realize_imp, ih₁, ih₂]
  | @all n f ih =>
      simp only [interpretSyntax, Relativized, Language.BoundedFormula.realize_all]
      refine forall_congr' (fun x => ?_)
      simp only [Language.BoundedFormula.realize_imp, eval_imported r, eval_pure,
        ih (Fin.snoc w x), Function.comp_apply, Sum.elim_inr, Fin.snoc_last]

/-- The canonical projection to the quotient preserves truth of every
formula under the fixed syntactic interpretation. -/
theorem interpretation_truth (r : M → M → Prop) (s : N → N → Prop)
    (q : {x // RawClosure.Pure r x} → N) (hq : Function.Surjective q)
    (hEq : ∀ x y : {x // RawClosure.Pure r x}, q x = q y ↔ Coext r x.val y.val)
    (hMem : ∀ x y : {x // RawClosure.Pure r x}, s (q x) (q y) ↔ r x.val y.val)
    {n : ℕ} (φ : MemLanguage.BoundedFormula α n)
    (v : α → {x // RawClosure.Pure r x}) (w : Fin n → {x // RawClosure.Pure r x}) :
    (letI := memStructure s; φ.Realize (q ∘ v) (q ∘ w)) ↔
      (letI := memStructure r; (interpretSyntax φ).Realize (Subtype.val ∘ v) (Subtype.val ∘ w)) :=
  (relativized_iff_realize q hq hEq hMem φ v w).trans
    (interpretSyntax_realize r φ (Subtype.val ∘ v) (Subtype.val ∘ w)).symm

end UniformFormula
end OMA.S_mo_291007

namespace OMA.S_mo_291007.OrdinalIsoUniqueness

variable {M : Type*} {r : M → M → Prop}

private theorem coext_self (x : M) : Coext r x x := fun _ ↦ Iff.rfl

/-- Raw successors preserve the original membership well-order. The only
separation instance used takes the intersection of a represented subset with
its old ordinal domain. -/
theorem rawOrdinal_successor {a s : M} (ha : RawOrdinal r a)
    (hs : ∀ z, r z s ↔ r z a ∨ z = a)
    (hinter : ∀ k, ∃ l, ∀ z, r z l ↔ r z k ∧ r z a) : RawOrdinal r s := by
  have hself : ¬r a a := fun h ↦ ha.irreflexive a h h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    rcases (hs x).1 hx with hx | rfl
    · exact (hs y).2 (Or.inl (ha.transitive x y hx hy))
    · exact (hs y).2 (Or.inl hy)
  · intro x hx
    rcases (hs x).1 hx with hx | rfl
    · exact ha.irreflexive x hx
    · exact hself
  · intro x y hx hy
    rcases (hs x).1 hx with hx | rfl <;> rcases (hs y).1 hy with hy | rfl
    · exact ha.comparable x y hx hy
    · exact Or.inl hx
    · exact Or.inr (Or.inr hy)
    · exact Or.inr (Or.inl rfl)
  · intro x y z _ _ hz hxy hyz
    rcases (hs z).1 hz with hz | rfl
    · have hy : r y a := ha.transitive z y hz hyz
      have hx : r x a := ha.transitive y x hy hxy
      exact ha.orderTrans x y z hx hy hz hxy hyz
    · exact ha.transitive y x hyz hxy
  · intro k hk hnonempty
    obtain ⟨l, hl⟩ := hinter k
    classical
    by_cases hn : ∃ x, r x l
    · obtain ⟨x, hx, hmin⟩ := ha.founded l (fun y hy ↦ ((hl y).1 hy).2) hn
      obtain ⟨hxk, hxa⟩ := (hl x).1 hx
      exact ⟨x, hxk, fun y hy hyx ↦ hmin y ((hl y).2 ⟨hy, ha.transitive x y hxa hyx⟩) hyx⟩
    · obtain ⟨x, hx⟩ := hnonempty
      have eq_of_mem (y : M) (hy : r y k) : y = a := by
        rcases (hs y).1 (hk y hy) with hya | hya
        · exact (hn ⟨y, (hl y).2 ⟨hy, hya⟩⟩).elim
        · exact hya
      exact ⟨x, hx, fun y hy hr ↦ hself (by simpa [eq_of_mem x hx, eq_of_mem y hy] using hr)⟩

/-- A successor in the saturated interpretation adds the whole coextension
class of its old ordinal. The class is the greatest class in the new order. -/
theorem saturatedOrdinal_successor {b t : M} (hb : SaturatedOrdinal r b)
    (ht : ∀ z, r z t ↔ r z b ∨ Coext r z b) : SaturatedOrdinal r t := by
  have hself : ¬r b b := fun h ↦ hb.irreflexive b h h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    apply (ht y).2
    rcases (ht x).1 hx with hx | hx
    · exact Or.inl (hb.transitive x y hx hy)
    · exact Or.inl ((hx y).1 hy)
  · intro x y hxy hx
    apply (ht y).2
    rcases (ht x).1 hx with hx | hx
    · exact Or.inl (hb.saturated x y hxy hx)
    · exact Or.inr (hxy.symm.trans hx)
  · intro x hx
    rcases (ht x).1 hx with hx | hx
    · exact hb.membersSaturated x hx
    · intro y z hyz hy
      exact (hx z).2 (hb.saturated y z hyz ((hx y).1 hy))
  · intro x hx
    rcases (ht x).1 hx with hx | hx
    · exact hb.irreflexive x hx
    · intro hxx
      exact hself (hb.saturated x b hx ((hx x).1 hxx))
  · intro x y hx hy
    rcases (ht x).1 hx with hx | hx <;> rcases (ht y).1 hy with hy | hy
    · exact hb.comparable x y hx hy
    · exact Or.inl ((hy x).2 hx)
    · exact Or.inr (Or.inr ((hx y).2 hy))
    · exact Or.inr (Or.inl (hx.trans hy.symm))
  · intro x y z _ _ hz hxy hyz
    rcases (ht z).1 hz with hz | hz
    · have hy := hb.transitive z y hz hyz
      have hx := hb.transitive y x hy hxy
      exact hb.orderTrans x y z hx hy hz hxy hyz
    · have hy := (hz y).1 hyz
      have hx := hb.transitive y x hy hxy
      exact (hz x).2 hx

/-- Extend an old graph by assigning the raw new vertex to the entire new
coextension class. This relational statement also applies to an encoded graph:
a graph for the displayed relation can be produced by bounded separation in
an iteration of the powerset of a common transitive container. -/
theorem ordinalIso_successor {a s b t : M} {F : M → M → Prop}
    (ha : RawOrdinal r a) (hb : SaturatedOrdinal r b) (hF : OrdinalIso r a b F)
    (hs : ∀ z, r z s ↔ r z a ∨ z = a)
    (ht : ∀ z, r z t ↔ r z b ∨ Coext r z b) :
    OrdinalIso r s t (fun x y ↦ F x y ∨ x = a ∧ Coext r y b) := by
  have hselfa : ¬r a a := fun h ↦ ha.irreflexive a h h
  have hselfb : ¬r b b := fun h ↦ hb.irreflexive b h h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases h with h | ⟨hx, hy⟩
    · exact ⟨(hs x).2 (Or.inl (hF.typed h).1), (ht y).2 (Or.inl (hF.typed h).2)⟩
    · exact ⟨(hs x).2 (Or.inr hx), (ht y).2 (Or.inr hy)⟩
  · intro x hx
    rcases (hs x).1 hx with hx | rfl
    · obtain ⟨y, hy⟩ := hF.total x hx
      exact ⟨y, Or.inl hy⟩
    · exact ⟨b, Or.inr ⟨rfl, coext_self b⟩⟩
  · intro y hy
    rcases (ht y).1 hy with hy | hy
    · obtain ⟨x, z, hx, hz⟩ := hF.onto y hy
      exact ⟨x, z, Or.inl hx, hz⟩
    · exact ⟨a, y, Or.inr ⟨rfl, hy⟩, coext_self y⟩
  · intro x y z hy hz
    rcases hy with hy | ⟨he, hy⟩ <;> rcases hz with hz | ⟨he', hz⟩
    · exact hF.functional hy hz
    · exact (hselfa (by simpa only [he'] using (hF.typed hy).1)).elim
    · exact (hselfa (by simpa only [he] using (hF.typed hz).1)).elim
    · exact hy.trans hz.symm
  · intro x x' y y' hy hy'
    rcases hy with hy | ⟨he, hy⟩ <;> rcases hy' with hy' | ⟨he', hy'⟩
    · exact hF.orderIff hy hy'
    · exact ⟨fun _ ↦ (hy' y).2 (hF.typed hy).2,
        fun _ ↦ by simpa only [he'] using (hF.typed hy).1⟩
    · constructor
      · intro h
        have hax : r a x' := by simpa only [he] using h
        exact (hselfa (ha.transitive x' a (hF.typed hy').1 hax)).elim
      · intro h
        have hyb : r y b := hb.transitive y' y (hF.typed hy').2 h
        exact (hselfb (hb.saturated y b hy hyb)).elim
    · constructor
      · intro h
        exact (hselfa (by simpa only [he, he'] using h)).elim
      · intro h
        exact (hselfb (hb.saturated y b hy ((hy' y).1 h))).elim

/-- The semantic relation may be replaced by the pointwise equivalent relation
represented by its actual graph code. -/
theorem ordinalIso_of_pointwise_iff {a b : M} {F G : M → M → Prop}
    (hF : OrdinalIso r a b F) (he : ∀ x y, F x y ↔ G x y) : OrdinalIso r a b G := by
  have hFG : F = G := funext (fun x ↦ funext (fun y ↦ propext (he x y)))
  exact hFG ▸ hF

theorem rawOrdinal_empty {a : M} (he : ∀ x, ¬r x a) : RawOrdinal r a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _ hx
    exact (he x hx).elim
  · intro x hx
    exact (he x hx).elim
  · intro x _ hx
    exact (he x hx).elim
  · intro x _ _ hx
    exact (he x hx).elim
  · rintro s hs ⟨x, hx⟩
    exact (he x (hs x hx)).elim

theorem saturatedOrdinal_empty {b : M} (he : ∀ x, ¬r x b) : SaturatedOrdinal r b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ hx
    exact (he x hx).elim
  · intro x _ _ hx
    exact (he x hx).elim
  · intro x hx
    exact (he x hx).elim
  · intro x hx
    exact (he x hx).elim
  · intro x _ hx
    exact (he x hx).elim
  · intro x _ _ hx
    exact (he x hx).elim

theorem ordinalIso_empty {a b : M} (ha : ∀ x, ¬r x a) (hb : ∀ x, ¬r x b) :
    OrdinalIso r a b (fun _ _ ↦ False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h
    exact h.elim
  · intro x hx
    exact (ha x hx).elim
  · intro y hy
    exact (hb y hy).elim
  · intro _ _ _ h
    exact h.elim
  · intro _ _ _ _ h
    exact h.elim

end OMA.S_mo_291007.OrdinalIsoUniqueness

namespace OMA.S_mo_291007
namespace OrdinalIsoUniqueness

variable {M : Type*} {α : Type*} (r : M → M → Prop)

private def prior (a : M ⊕ α) : M ⊕ (α ⊕ Unit) :=
  Sum.map id Sum.inl a

private def recent : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_prior (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit => x)) (prior a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_recent (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit => x)) recent = x := rfl

private theorem fo_ord_irreflexive (a : M ⊕ α) :
    FO r (fun v => ∀ x, r x (value v a) → ¬r x x) :=
  ((fo_mem r recent (prior a)).imp (fo_mem r recent recent).not).forall₁.congr (fun _ => by
    simp only [value_prior, value_recent])

private theorem fo_ord_orderTrans (a : M ⊕ α) :
    FO r (fun v => ∀ x y z, r x (value v a) → r y (value v a) → r z (value v a) →
      r x y → r y z → r x z) := by
  let x : M ⊕ (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) := prior (prior recent)
  let y : M ⊕ (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) := prior recent
  let z : M ⊕ (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) := recent
  let c := prior (prior (prior a))
  have h := (fo_mem r x c).imp ((fo_mem r y c).imp ((fo_mem r z c).imp
    ((fo_mem r x y).imp ((fo_mem r y z).imp (fo_mem r x z)))))
  exact h.forall₁.forall₁.forall₁.congr (fun _ => by
    simp only [x, y, z, c, value_prior, value_recent])

private theorem fo_rawComparable (a : M ⊕ α) :
    FO r (fun v => ∀ x y, r x (value v a) → r y (value v a) → r x y ∨ x = y ∨ r y x) := by
  let x : M ⊕ ((α ⊕ Unit) ⊕ Unit) := prior recent
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := recent
  let c := prior (prior a)
  have h := (fo_mem r x c).imp ((fo_mem r y c).imp
    ((fo_mem r x y).or ((fo_eq r x y).or (fo_mem r y x))))
  exact h.forall₁.forall₁.congr (fun _ => by simp only [x, y, c, value_prior, value_recent])

private theorem fo_saturatedComparable (a : M ⊕ α) :
    FO r (fun v => ∀ x y, r x (value v a) → r y (value v a) →
      r x y ∨ Coext r x y ∨ r y x) := by
  let x : M ⊕ ((α ⊕ Unit) ⊕ Unit) := prior recent
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := recent
  let c := prior (prior a)
  have h := (fo_mem r x c).imp ((fo_mem r y c).imp
    ((fo_mem r x y).or ((fo_coext r x y).or (fo_mem r y x))))
  exact h.forall₁.forall₁.congr (fun _ => by
    simp only [x, y, c, value_prior, value_recent]; rfl)

private theorem fo_ord_saturated (a : M ⊕ α) :
    FO r (fun v => Saturated r (value v a)) := by
  exact (RawClosure.fo_saturated r a).congr (fun _ =>
    ⟨fun h x y hxy hx => h x y hx hxy, fun h x y hx hxy => h x y hxy hx⟩)

private theorem fo_ord_membersSaturated (a : M ⊕ α) :
    FO r (fun v => ∀ x, r x (value v a) → Saturated r x) :=
  ((fo_mem r recent (prior a)).imp (fo_ord_saturated r recent)).forall₁.congr (fun _ => by
    simp only [value_prior, value_recent])

theorem fo_rawOrdinal (a : M ⊕ α) :
    FO r (fun v => RawOrdinal r (value v a)) := by
  have h := (RawClosure.fo_transitive r a).and ((fo_ord_irreflexive r a).and
    ((fo_rawComparable r a).and ((fo_ord_orderTrans r a).and (RawClosure.fo_internally_founded r a))))
  refine h.congr (fun v => ?_)
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩,
    fun hA => ⟨hA.transitive, hA.irreflexive, hA.comparable, hA.orderTrans, hA.founded⟩⟩

theorem fo_saturatedOrdinal (a : M ⊕ α) :
    FO r (fun v => SaturatedOrdinal r (value v a)) := by
  have h := (RawClosure.fo_transitive r a).and ((fo_ord_saturated r a).and
    ((fo_ord_membersSaturated r a).and ((fo_ord_irreflexive r a).and
      ((fo_saturatedComparable r a).and (fo_ord_orderTrans r a)))))
  refine h.congr (fun v => ?_)
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
    fun hA => ⟨hA.transitive, hA.saturated, hA.membersSaturated, hA.irreflexive,
      hA.comparable, hA.orderTrans⟩⟩

end OrdinalIsoUniqueness
end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace EncodedIso

open RawGraphs OrdinalIsoUniqueness

variable {M : Type*} {α : Type*} (r : M → M → Prop)

private def older (a : M ⊕ α) : M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl a
private def fresh : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_older (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit ↦ x)) (older a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_fresh (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit ↦ x)) fresh = x := rfl

abbrev Encoded (a b g : M) : Prop := OrdinalIso r a b (GraphRel r g)

theorem fo_encoded (a b g : M ⊕ α) :
    FO r (fun v ↦ Encoded r (value v a) (value v b) (value v g)) := by
  let x : M ⊕ (α ⊕ Unit) := fresh
  let y : M ⊕ ((α ⊕ Unit) ⊕ Unit) := fresh
  let z : M ⊕ (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let w : M ⊕ ((((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) := fresh
  let A := older (older a)
  let B := older (older b)
  let G := older (older g)
  have hTyped := ((fo_graph r G (older x) y).imp
    ((fo_mem r (older x) A).and (fo_mem r y B))).forall₁.forall₁
  have hTotal := ((fo_mem r x (older a)).imp (fo_graph r G (older x) y).exists₁).forall₁
  have hOnto := ((fo_mem r x (older b)).imp
    ((fo_graph r (older G) (older y) z).and (fo_coext r z (older (older x)))).exists₁.exists₁).forall₁
  have hFunction := ((fo_graph r (older G) (older (older x)) (older y)).imp
    ((fo_graph r (older G) (older (older x)) z).imp (fo_coext r (older y) z))).forall₁.forall₁.forall₁
  have hOrderStep := ((fo_graph r (older (older G)) (older (older (older x))) (older (older y))).imp
    ((fo_graph r (older (older G)) (older z) w).imp
      ((fo_mem r (older (older (older x))) (older z)).iff (fo_mem r (older (older y)) w))))
  have hOrdered := hOrderStep.forall₁.forall₁.forall₁.forall₁
  refine (hTyped.and (hTotal.and (hOnto.and (hFunction.and hOrdered)))).congr ?_
  intro v
  simp only [x, y, z, w, A, B, G, value_older, value_fresh]
  constructor
  · rintro ⟨ht, hto, hsurj, hfun, hord⟩
    exact ⟨fun {_ _} h ↦ ht _ _ h, hto, hsurj, fun {_ _ _} h h' ↦ hfun _ _ _ h h',
      fun {_ _ _ _} h h' ↦ hord _ _ _ _ h h'⟩
  · intro h
    exact ⟨fun _ _ ↦ h.typed, h.total, h.onto, fun _ _ _ ↦ h.functional, fun _ _ _ _ ↦ h.orderIff⟩

private theorem fo_discrepancy (g h : M) :
    Definable₁ r (fun a ↦ ∃ y z, GraphRel r g a y ∧ GraphRel r h a z ∧ ¬OMA.S_mo_291007.Coext r y z) := by
  let a : M ⊕ Unit := Sum.inr ()
  let y : M ⊕ (Unit ⊕ Unit) := fresh
  let z : M ⊕ ((Unit ⊕ Unit) ⊕ Unit) := fresh
  have h := ((fo_graph r (Sum.inl g) (older (older a)) (older y)).and
    ((fo_graph r (Sum.inl h) (older (older a)) z).and (fo_coext r (older y) z).not)).exists₁.exists₁
  exact h.congr (fun v ↦ by simp [y, z, a,
    show ∀ (v : ((Unit ⊕ Unit) ⊕ Unit) → M) (m : M), value v (Sum.inl m) = m from fun _ _ ↦ rfl,
    show ∀ (v : Unit → M), value v (Sum.inr ()) = v () from fun _ ↦ rfl])

theorem encoded_targets_coextensive {r : M → M → Prop} (hr : BoundedReplacement r)
    {a b c g h : M} (ha : RawOrdinal r a) (hb : SaturatedOrdinal r b) (hc : SaturatedOrdinal r c)
    (hg : Encoded r a b g) (hh : Encoded r a c h) : OMA.S_mo_291007.Coext r b c := by
  obtain ⟨bad, hd⟩ := separation hr (fo_discrepancy r g h) a
  exact targets_coextensive ha hb hc hg hh hd

end EncodedIso
end OMA.S_mo_291007

namespace OMA.S_mo_291007
namespace PureInfinityProof

open RawClosure RawGraphs OrdinalIsoUniqueness EncodedIso

variable {M : Type*} {α : Type*} (r : M → M → Prop)

private def older (a : M ⊕ α) : M ⊕ (α ⊕ Unit) := Sum.map id Sum.inl a
private def fresh : M ⊕ (α ⊕ Unit) := Sum.inr (Sum.inr ())

@[simp] private theorem value_older (v : α → M) (x : M) (a : M ⊕ α) :
    value (Sum.elim v (fun _ : Unit ↦ x)) (older a) = value v a := by
  cases a <;> rfl

@[simp] private theorem value_fresh (v : α → M) (x : M) :
    value (Sum.elim v (fun _ : Unit ↦ x)) fresh = x := rfl

def Match (a b : M) : Prop :=
  RawOrdinal r a ∧ Pure r b ∧ SaturatedOrdinal r b ∧ ∃ g, Encoded r a b g

private theorem fo_match (a b : M ⊕ α) : FO r (fun v ↦ Match r (value v a) (value v b)) := by
  have hgraph := (fo_encoded r (older a) (older b) fresh).exists₁
  exact ((fo_rawOrdinal r a).and ((fo_pure r b).and ((fo_saturatedOrdinal r b).and hgraph))).congr
    (fun v ↦ by simp [Match])

private theorem match_coext {r : M → M → Prop} (hr : BoundedReplacement r) (hi : Infinity r)
    {a b c : M} (h : Match r a b) (he : OMA.S_mo_291007.Coext r b c) : Match r a c := by
  obtain ⟨ha, hp, hb, g, hg⟩ := h
  refine ⟨ha, pure_coext hr hi hp he, ?_, g, ?_⟩
  · exact ⟨fun x y hx hy ↦ (he y).1 (hb.transitive x y ((he x).2 hx) hy),
      (fun x y hxy hx ↦ (he y).1 (hb.saturated x y hxy ((he x).2 hx))),
      (fun x hx ↦ hb.membersSaturated x ((he x).2 hx)),
      (fun x hx ↦ hb.irreflexive x ((he x).2 hx)),
      (fun x y hx hy ↦ hb.comparable x y ((he x).2 hx) ((he y).2 hy)),
      fun x y z hx hy hz hxy hyz ↦
        hb.orderTrans x y z ((he x).2 hx) ((he y).2 hy) ((he z).2 hz) hxy hyz⟩
  · exact ⟨fun h ↦ ⟨(hg.typed h).1, (he _).1 (hg.typed h).2⟩,
      hg.total, fun x hx ↦ hg.onto x ((he x).2 hx), hg.functional, hg.orderIff⟩

private theorem raw_transitive_union {r : M → M → Prop} (hr : BoundedReplacement r) (hi : Infinity r)
    {s t : M} (hs : TransitiveSet r s) (ht : TransitiveSet r t) :
    ∃ u, ∀ x, r x u ↔ r x s ∨ r x t := by
  obtain ⟨p, hp⟩ := raw_pair hr hi s t
  have hd : Definable₂ r (fun x y ↦ r y x) := fo_mem r (Sum.inr 1) (Sum.inr 0)
  obtain ⟨u, hu⟩ := hr _ hd p (fun a ha ↦ by
    refine ⟨a, fun y hy z hz ↦ ?_⟩
    rcases (hp a).1 ha with h | h
    · rw [h] at hy ⊢
      exact hs y z hy hz
    · rw [h] at hy ⊢
      exact ht y z hy hz)
  refine ⟨u, fun x ↦ (hu x).trans ?_⟩
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases (hp a).1 ha with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨s, (hp s).2 (Or.inl rfl), hx⟩
    · exact ⟨t, (hp t).2 (Or.inr rfl), hx⟩

private theorem pure_successor_object {r : M → M → Prop} (hr : BoundedReplacement r) (hi : Infinity r)
    {b : M} (hp : Pure r b) (hb : SaturatedOrdinal r b) : ∃ c, Pure r c ∧
      SaturatedOrdinal r c ∧ (∀ y, r y c ↔ r y b ∨ OMA.S_mo_291007.Coext r y b) := by
  have hiCopy := hi
  obtain ⟨I, e, _, he, _⟩ := hiCopy
  have hd : Definable₂ r (fun _ y ↦ r y b ∨ OMA.S_mo_291007.Coext r y b) :=
    (fo_mem r (Sum.inr 1) (Sum.inl b)).or (fo_coext r (Sum.inr 1) (Sum.inl b))
  obtain ⟨c, hc⟩ := hr _ hd I (fun _ _ ↦ ⟨b, by
    intro y h z hz
    rcases h with hy | hy
    · exact hb.transitive y z hy hz
    · exact (hy z).1 hz⟩)
  have hsucc (y : M) : r y c ↔ r y b ∨ OMA.S_mo_291007.Coext r y b :=
    (hc y).trans ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨e, he, h⟩⟩
  have hOrd := saturatedOrdinal_successor hb hsucc
  refine ⟨c, pure_set_closed hr hi (fun x y hx hxy ↦ hOrd.saturated x y hxy hx) ?_, hOrd, hsucc⟩
  intro x hx
  rcases (hsucc x).1 hx with h | h
  · exact pure_downward hr hp h
  · exact pure_coext hr hi hp (fun z ↦ (h z).symm)

private theorem match_succ {r : M → M → Prop} (hr : BoundedReplacement r) (hi : Infinity r)
    {a a' b : M} (h : Match r a b) (hs : IsSuccessor r a a') :
    ∃ c, Match r a' c ∧ ∀ y, r y c ↔ r y b ∨ OMA.S_mo_291007.Coext r y b := by
  obtain ⟨ha, hp, hb, g, hg⟩ := h
  have ha' := rawOrdinal_successor ha hs (fun s ↦
    separation hr (p := fun z : M ↦ r z a) (fo_mem r (Sum.inr ()) (Sum.inl a)) s)
  obtain ⟨c, hpc, hc, hcs⟩ := pure_successor_object hr hi hp hb
  have hIso := ordinalIso_successor ha hb hg hs hcs
  obtain ⟨u, hu⟩ := raw_transitive_union hr hi ha'.transitive hc.transitive
  have hd : Definable₂ r (fun x y ↦ GraphRel r g x y ∨ x = a ∧ OMA.S_mo_291007.Coext r y b) :=
    (fo_graph r (Sum.inl g) (Sum.inr 0) (Sum.inr 1)).or
      ((fo_eq r (Sum.inr 0) (Sum.inl a)).and (fo_coext r (Sum.inr 1) (Sum.inl b)))
  obtain ⟨k, hk⟩ := raw_graph hr hi u hd (fun _ _ h ↦ by
    obtain ⟨hx, hy⟩ := hIso.typed h
    exact ⟨(hu _).2 (Or.inl hx), (hu _).2 (Or.inr hy)⟩)
  exact ⟨c, ⟨ha', hpc, hc, k, ordinalIso_of_pointwise_iff hIso (fun x y ↦ (hk x y).symm)⟩, hcs⟩

theorem pure_infinity {r : M → M → Prop} (hr : BoundedReplacement r) (hi : Infinity r) :
    ∃ I e, Pure r I ∧ Pure r e ∧ EmptyObject r e ∧ r e I ∧
      ∀ x, r x I → ∃ y, Pure r y ∧ r y I ∧ ∀ z, r z y ↔ r z x ∨ OMA.S_mo_291007.Coext r z x := by
  have hiCopy := hi
  obtain ⟨I, e, he, heI, hsucc⟩ := hiCopy
  have hdef : Definable₂ r (Match r) := fo_match r (Sum.inr 0) (Sum.inr 1)
  obtain ⟨w, hw⟩ := coext_replacement hr hdef I (fun a _ b c hb hc ↦ by
    obtain ⟨ha, _, hb, g, hg⟩ := hb
    obtain ⟨_, _, hc, h, hh⟩ := hc
    exact encoded_targets_coextensive hr ha hb hc hg hh)
  have hclosed (x : M) (hx : r x w) : Pure r x := by
    obtain ⟨_, _, h⟩ := (hw x).1 hx
    exact h.2.1
  have hpw := pure_set_closed hr hi (a := w) (fun x y hx heq ↦ by
    obtain ⟨a, ha, h⟩ := (hw x).1 hx
    exact (hw y).2 ⟨a, ha, match_coext hr hi h heq⟩) hclosed
  have hpe := pure_set_closed hr hi (a := e) (fun x _ hx _ ↦ (he x hx).elim)
    (fun x hx ↦ (he x hx).elim)
  have hEmptyGraph (x y : M) : GraphRel r e x y ↔ False :=
    ⟨fun ⟨z, hz, _⟩ ↦ he z hz, False.elim⟩
  have hmatch : Match r e e := ⟨rawOrdinal_empty he, hpe, saturatedOrdinal_empty he, e,
    ordinalIso_of_pointwise_iff (ordinalIso_empty he he) (fun x y ↦ (hEmptyGraph x y).symm)⟩
  refine ⟨w, e, hpw, hpe, he, (hw e).2 ⟨e, heI, hmatch⟩, ?_⟩
  intro b hb
  obtain ⟨a, ha, h⟩ := (hw b).1 hb
  obtain ⟨a', ha', hs⟩ := hsucc a ha
  obtain ⟨c, hc, hbc⟩ := match_succ hr hi h hs
  exact ⟨c, hc.2.1, (hw c).2 ⟨a', ha', hc⟩, hbc⟩

end PureInfinityProof
end OMA.S_mo_291007

namespace OMA.S_mo_291007

namespace RawClosure

variable {M : Type*} (r : M → M → Prop)

abbrev PureCarrier := {x : M // Pure r x}

def pureEquiv : Setoid (PureCarrier r) where
  r a b := Coext r a.val b.val
  iseqv := ⟨fun _ _ ↦ Iff.rfl, fun h z ↦ (h z).symm, fun h₁ h₂ z ↦ (h₁ z).trans (h₂ z)⟩

abbrev PureQuotient := Quotient (pureEquiv r)

def pureClass (a : PureCarrier r) : PureQuotient r := Quotient.mk _ a

theorem pureClass_surj : Function.Surjective (pureClass r) := Quotient.exists_rep

@[simp] theorem pureClass_eq_iff (a b : PureCarrier r) :
    pureClass r a = pureClass r b ↔ Coext r a.val b.val :=
  ⟨Quotient.exact (s := pureEquiv r),
    fun h ↦ @Quotient.sound (PureCarrier r) (pureEquiv r) a b h⟩

/-- The actual membership relation on the Scott quotient. -/
def pureMem : PureQuotient r → PureQuotient r → Prop :=
  Quotient.lift₂ (fun a b : PureCarrier r ↦ r a.val b.val) (fun _ b _ _ h₁ h₂ ↦
    propext (pure_mem_congr b.property h₁ h₂))

@[simp] theorem pureMem_class (a b : PureCarrier r) :
    pureMem r (pureClass r a) (pureClass r b) ↔ r a.val b.val := Iff.rfl

/-- An inductive object in the pure domain, using coextensional successors. -/
def PureInfinity : Prop := ∃ i e, Pure r i ∧ Pure r e ∧ EmptyObject r e ∧ r e i ∧
  ∀ x, r x i → ∃ y, Pure r y ∧ r y i ∧ ∀ z, r z y ↔ r z x ∨ Coext r z x

variable {r}

private theorem exists_class {p : PureQuotient r → Prop} :
    (∃ x : PureCarrier r, p (pureClass r x)) ↔ ∃ x, p x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨pureClass r x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := pureClass_surj r x
    exact ⟨y, hx⟩

private theorem forall_class {p : PureQuotient r → Prop} :
    (∀ x : PureCarrier r, p (pureClass r x)) ↔ ∀ x, p x := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := pureClass_surj r x
    exact h y
  · exact fun h x ↦ h (pureClass r x)

private theorem pureQuotient_infinity (h : PureInfinity r) : Infinity (pureMem r) := by
  obtain ⟨I, e, hI, he, hempty, heI, hsucc⟩ := h
  refine ⟨pureClass r ⟨I, hI⟩, pureClass r ⟨e, he⟩,
    forall_class.mp (fun x hx ↦ hempty x.val ((pureMem_class r _ _).mp hx)),
    (pureMem_class r _ _).mpr heI, ?_⟩
  intro x hx
  obtain ⟨X, rfl⟩ := pureClass_surj r x
  obtain ⟨y, hy, hyI, hsy⟩ := hsucc X.val ((pureMem_class r _ _).mp hx)
  refine ⟨pureClass r ⟨y, hy⟩, (pureMem_class r _ _).mpr hyI, ?_⟩
  intro z
  obtain ⟨Z, rfl⟩ := pureClass_surj r z
  simpa only [pureMem_class, pureClass_eq_iff] using hsy Z.val

private theorem pureQuotient_separation (hr : BoundedReplacement r) (hi : Infinity r)
    (p : PureQuotient r → Prop) (hp : Definable₁ (pureMem r) p) (a : PureCarrier r) :
    ∃ b, ∀ x, pureMem r x b ↔ pureMem r x (pureClass r a) ∧ p x := by
  obtain ⟨p', hdef, hl⟩ := lift_fo_quotient (fo_pure r (α := Unit) (Sum.inr ()))
    (fo_coext r (α := Fin 2) (Sum.inr 0) (Sum.inr 1)) (pureClass r) (pureClass_surj r)
    (pureClass_eq_iff r) (pureMem_class r) hp
  let p₀ (x : M) := p' (fun _ ↦ x)
  have hdef₀ : Definable₁ r p₀ := hdef.congr (fun v ↦ by
    have hv : (fun _ : Unit ↦ v ()) = v := by funext i; cases i; rfl
    change p' v ↔ p' (fun _ ↦ v ())
    rw [hv])
  have hLift (x : PureCarrier r) : p₀ x.val ↔ p (pureClass r x) := hl fun _ ↦ x
  have hc (x y : M) (hx : Pure r x) (hy : Pure r y) (hxy : Coext r x y) (hpx : p₀ x) : p₀ y := by
    apply (hLift ⟨y, hy⟩).mpr
    rw [← (pureClass_eq_iff r ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy]
    exact (hLift ⟨x, hx⟩).mp hpx
  obtain ⟨b, hb, hmem⟩ := pure_separation hr hi a.property hdef₀ hc
  refine ⟨pureClass r ⟨b, hb⟩, forall_class.mp ?_⟩
  intro x
  simpa only [pureMem_class, hLift x] using hmem x.val

private theorem pureQuotient_replacement (hr : BoundedReplacement r) (hi : Infinity r)
    (p : PureQuotient r → PureQuotient r → Prop) (hp : Definable₂ (pureMem r) p)
    (a : PureCarrier r)
    (hfun : ∀ x, pureMem r x (pureClass r a) → ∃! y, p x y) :
    ∃ b, ∀ y, pureMem r y b ↔ ∃ x, pureMem r x (pureClass r a) ∧ p x y := by
  obtain ⟨p', hdef, hl⟩ := lift_fo_quotient (fo_pure r (α := Unit) (Sum.inr ()))
    (fo_coext r (α := Fin 2) (Sum.inr 0) (Sum.inr 1)) (pureClass r) (pureClass_surj r)
    (pureClass_eq_iff r) (pureMem_class r) hp
  let p₀ (x y : M) := p' ![x, y]
  have hdef₀ : Definable₂ r p₀ := hdef.congr (fun v ↦ by
    change p' v ↔ p' ![v 0, v 1]
    have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    exact Iff.of_eq (congrArg p' hv))
  have hLift (x y : PureCarrier r) : p₀ x.val y.val ↔ p (pureClass r x) (pureClass r y) := by
    have hv : Subtype.val ∘ (![x, y] : Fin 2 → PureCarrier r) = ![x.val, y.val] := by
      funext i
      fin_cases i <;> rfl
    have h := hl ![x, y]
    rwa [hv] at h
  have hc (x y z : M) (hx : Pure r x) (hy : Pure r y) (hz : Pure r z) (hco : Coext r y z)
      (hxy : p₀ x y) : p₀ x z := by
    apply (hLift ⟨x, hx⟩ ⟨z, hz⟩).mpr
    rw [← (pureClass_eq_iff r ⟨y, hy⟩ ⟨z, hz⟩).mpr hco]
    exact (hLift ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
  have hf (x : M) (hxa : r x a.val) (y z : M) (hy : Pure r y) (hz : Pure r z)
      (hxy : p₀ x y) (hxz : p₀ x z) : Coext r y z := by
    let X : PureCarrier r := ⟨x, pure_downward hr a.property hxa⟩
    obtain ⟨u, _, hu⟩ := hfun (pureClass r X) ((pureMem_class r X a).mpr hxa)
    apply (pureClass_eq_iff r ⟨y, hy⟩ ⟨z, hz⟩).mp
    exact (hu _ ((hLift X ⟨y, hy⟩).mp hxy)).trans (hu _ ((hLift X ⟨z, hz⟩).mp hxz)).symm
  obtain ⟨b, hb, hmem⟩ := pure_replacement hr hi a.property hdef₀ hc hf
  refine ⟨pureClass r ⟨b, hb⟩, forall_class.mp ?_⟩
  intro y
  rw [pureMem_class, hmem]
  constructor
  · rintro ⟨x, hxa, _, hxy⟩
    let X : PureCarrier r := ⟨x, pure_downward hr a.property hxa⟩
    exact ⟨pureClass r X, (pureMem_class r X a).mpr hxa, (hLift X y).mp hxy⟩
  · rintro ⟨x, hxa, hxy⟩
    obtain ⟨X, rfl⟩ := pureClass_surj r x
    exact ⟨X.val, (pureMem_class r X a).mp hxa, y.property, (hLift X y).mpr hxy⟩

/-- The quotient satisfies the complete ZF axiom list once the pure inductive
object has been constructed in the source theory. -/
theorem pureQuotient_models_zf (hr : BoundedReplacement r) (hi : Infinity r)
    (hInfinity : PureInfinity r) : IsZFModel (pureMem r) := by
  constructor
  · intro a b hab
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    obtain ⟨B, rfl⟩ := pureClass_surj r b
    refine (pureClass_eq_iff r A B).mpr ((pure_extensionality hr A.property B.property).mp ?_)
    intro z hz
    simpa only [pureMem_class] using hab (pureClass r ⟨z, hz⟩)
  · obtain ⟨e, he, hempty⟩ := pure_empty hr hi
    exact ⟨pureClass r ⟨e, he⟩, forall_class.mp (fun z hz ↦ hempty z.val ((pureMem_class r _ _).mp hz))⟩
  · intro a b
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    obtain ⟨B, rfl⟩ := pureClass_surj r b
    obtain ⟨p, hp, hmem⟩ := pure_pairing hr hi A.property B.property
    exact ⟨pureClass r ⟨p, hp⟩, forall_class.mp (fun z ↦ by
      simpa only [pureMem_class, pureClass_eq_iff] using hmem z.val)⟩
  · intro a
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    obtain ⟨b, hb, hmem⟩ := pure_union hr hi A.property
    refine ⟨pureClass r ⟨b, hb⟩, forall_class.mp ?_⟩
    intro x
    rw [pureMem_class, hmem]
    constructor
    · rintro ⟨y, hya, hxy⟩
      let Y : PureCarrier r := ⟨y, pure_downward hr A.property hya⟩
      exact ⟨pureClass r Y, (pureMem_class r Y A).mpr hya, (pureMem_class r x Y).mpr hxy⟩
    · rintro ⟨y, hya, hxy⟩
      obtain ⟨Y, rfl⟩ := pureClass_surj r y
      exact ⟨Y.val, (pureMem_class r Y A).mp hya, (pureMem_class r x Y).mp hxy⟩
  · intro a
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    obtain ⟨b, hb, hmem⟩ := pure_power hr hi A.val
    refine ⟨pureClass r ⟨b, hb⟩, forall_class.mp ?_⟩
    intro x
    rw [pureMem_class, hmem]
    constructor
    · rintro ⟨_, hs⟩
      intro z hz
      obtain ⟨Z, rfl⟩ := pureClass_surj r z
      exact (pureMem_class r Z A).mpr (hs Z.val ((pureMem_class r Z x).mp hz))
    · intro h
      refine ⟨x.property, fun z hzx ↦ ?_⟩
      let Z : PureCarrier r := ⟨z, pure_downward hr x.property hzx⟩
      exact (pureMem_class r Z A).mp (h (pureClass r Z) ((pureMem_class r Z x).mpr hzx))
  · exact pureQuotient_infinity hInfinity
  · intro p hp a
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    exact pureQuotient_separation hr hi p hp A
  · intro p hp a hfun
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    exact pureQuotient_replacement hr hi p hp A hfun
  · intro a hne
    obtain ⟨A, rfl⟩ := pureClass_surj r a
    obtain ⟨X, hX⟩ := exists_class.mpr hne
    obtain ⟨x, hx, hxa, hmin⟩ := pure_foundation hr A.property
      ⟨X.val, (pureMem_class r X A).mp hX⟩
    let Y : PureCarrier r := ⟨x, hx⟩
    refine ⟨pureClass r Y, (pureMem_class r Y A).mpr hxa, forall_class.mp ?_⟩
    intro z hza hzy
    exact hmin z.val ((pureMem_class r z A).mp hza) ((pureMem_class r z Y).mp hzy)

end RawClosure
end OMA.S_mo_291007

namespace OMA.S_mo_291007

open FirstOrder RawClosure UniformFormula

universe u

/-- The same formulas and syntactic translation work in every source model. -/
theorem uniform_interpretation_proof :
    ∃ (domain : MemLanguage.Formula Unit) (equality : MemLanguage.Formula (Fin 2))
      (translate : (k n : ℕ) → MemLanguage.BoundedFormula (Fin k) n →
        MemLanguage.BoundedFormula (Fin k) n),
      UniformInterpretation.{u} domain equality translate := by
  refine ⟨UniformFormula.pure (), UniformFormula.coext (0 : Fin 2) 1,
    fun _ _ φ ↦ interpretSyntax φ, ?_⟩
  intro M r hr hi
  let D : M → Prop := fun a ↦ Holds r (UniformFormula.pure ()) (fun _ ↦ a)
  have hD (a : M) : D a ↔ Pure r a := eval_pure r (fun _ : Unit ↦ a) ()
  let intoPure : Subtype D → PureCarrier r := fun x ↦ ⟨x.val, (hD x.val).1 x.property⟩
  let q : Subtype D → PureQuotient r := pureClass r ∘ intoPure
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := pureClass_surj r y
    exact ⟨⟨x.val, (hD x.val).2 x.property⟩, rfl⟩
  have hModel : IsZFModel (pureMem r) := pureQuotient_models_zf hr hi (PureInfinityProof.pure_infinity hr hi)
  refine ⟨PureQuotient r, pureMem r, hModel, q, hq, ?_, ?_, ?_⟩
  · intro x y
    exact (pureClass_eq_iff r (intoPure x) (intoPure y)).trans
      (eval_coext r ![x.val, y.val] (0 : Fin 2) 1).symm
  · intro x y
    exact pureMem_class r (intoPure x) (intoPure y)
  · intro k n φ v w
    exact interpretation_truth r (pureMem r) (pureClass r) (pureClass_surj r)
      (pureClass_eq_iff r) (pureMem_class r) φ (intoPure ∘ v) (intoPure ∘ w)

end OMA.S_mo_291007

open OMA.S_mo_291007

theorem OMA.solution : type_of% @OMA.S_mo_291007.main := uniform_interpretation_proof
