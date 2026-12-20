import OMAStatements.S_mo_442311

namespace OMA.S_mo_442311

universe u v w

/-! ### Section 1: Choiceless Classical Logic & Functional Relation Algebra -/

private lemma dne (hLEM : ∀ P : Prop, P ∨ ¬ P) {P : Prop} (h : ¬ ¬ P) : P :=
  (hLEM P).elim id (fun hn => False.elim (h hn))

private def relComp {α : Type u} {β : Type v} {γ : Type w}
    (R : α → β → Prop) (S : β → γ → Prop) : α → γ → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

private lemma isFunRel_eq (α : Type u) : IsFunRel (Eq : α → α → Prop) :=
  fun a => ⟨a, rfl, fun _ h => h.symm⟩

private lemma isInjRel_eq (α : Type u) : IsInjRel (Eq : α → α → Prop) :=
  ⟨isFunRel_eq α, fun _ _ _ h₁ h₂ => h₁.trans h₂.symm⟩

private lemma isFunRel_of_fun {α : Type u} {β : Type v} (f : α → β) :
    IsFunRel (fun a b => f a = b) :=
  fun a => ⟨f a, rfl, fun _ h => h.symm⟩

private lemma isInjRel_of_inj {α : Type u} {β : Type v} {f : α → β}
    (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    IsInjRel (fun a b => f a = b) :=
  ⟨isFunRel_of_fun f, fun _ _ _ h₁ h₂ => hf _ _ (h₁.trans h₂.symm)⟩

private lemma isFunRel_comp {α : Type u} {β : Type v} {γ : Type w}
    {R : α → β → Prop} {S : β → γ → Prop}
    (hR : IsFunRel R) (hS : IsFunRel S) : IsFunRel (relComp R S) := by
  intro a
  rcases hR a with ⟨b, hab, hbu⟩
  rcases hS b with ⟨c, hbc, hcu⟩
  refine ⟨c, ⟨b, hab, hbc⟩, ?_⟩
  intro c' ⟨b', hab', hb'c'⟩
  have hb : b' = b := hbu b' hab'
  subst hb
  exact hcu c' hb'c'

private lemma isInjRel_comp {α : Type u} {β : Type v} {γ : Type w}
    {R : α → β → Prop} {S : β → γ → Prop}
    (hR : IsInjRel R) (hS : IsInjRel S) : IsInjRel (relComp R S) := by
  refine ⟨isFunRel_comp hR.1 hS.1, ?_⟩
  intro a₁ a₂ c ⟨b₁, h1, h2⟩ ⟨b₂, h3, h4⟩
  have hb : b₁ = b₂ := hS.2 b₁ b₂ c h2 h4
  subst hb
  exact hR.2 a₁ a₂ b₁ h1 h3

private lemma isSurjRel_comp {α : Type u} {β : Type v} {γ : Type w}
    {R : α → β → Prop} {S : β → γ → Prop}
    (hR : IsSurjRel R) (hS : IsSurjRel S) : IsSurjRel (relComp R S) := by
  refine ⟨isFunRel_comp hR.1 hS.1, ?_⟩
  intro c
  rcases hS.2 c with ⟨b, hbc⟩
  rcases hR.2 b with ⟨a, hab⟩
  exact ⟨a, b, hab, hbc⟩

private lemma isBijRel_symm {α : Type u} {β : Type v} {R : α → β → Prop}
    (hR : IsBijRel R) : IsBijRel (fun b a => R a b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    rcases hR.2 b with ⟨a, hab⟩
    exact ⟨a, hab, fun a' ha' => hR.1.2 a' a b ha' hab⟩
  · intro b₁ b₂ a h1 h2
    rcases hR.1.1 a with ⟨b, _, hbu⟩
    exact (hbu b₁ h1).trans (hbu b₂ h2).symm
  · intro a
    rcases hR.1.1 a with ⟨b, hab, _⟩
    exact ⟨b, hab⟩

private lemma cardLe_refl (A : Type u) : CardLe A A :=
  ⟨Eq, isInjRel_eq A⟩

private lemma cardLe_trans {A : Type u} {B : Type v} {C : Type w}
    (h₁ : CardLe A B) (h₂ : CardLe B C) : CardLe A C := by
  rcases h₁ with ⟨R, hR⟩
  rcases h₂ with ⟨S, hS⟩
  exact ⟨relComp R S, isInjRel_comp hR hS⟩

private lemma cardLe_of_inj {A : Type u} {B : Type v} (f : A → B)
    (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) : CardLe A B :=
  ⟨fun a b => f a = b, isInjRel_of_inj hf⟩

private lemma cardLe_of_cardEq {A : Type u} {B : Type v} (h : CardEq A B) : CardLe A B := by
  rcases h with ⟨R, hR⟩
  exact ⟨R, hR.1⟩

private lemma cardEq_symm {A : Type u} {B : Type v} (h : CardEq A B) : CardEq B A := by
  rcases h with ⟨R, hR⟩
  exact ⟨fun b a => R a b, isBijRel_symm hR⟩

private lemma dualCardLe_trans {A : Type u} {B : Type v} {C : Type w}
    (h₁ : DualCardLe A B) (h₂ : DualCardLe B C) : DualCardLe A C := by
  rcases h₁ with hA | ⟨R, hR⟩
  · exact Or.inl hA
  · rcases h₂ with hB | ⟨S, hS⟩
    · exact Or.inl (fun a => by rcases hR.2 a with ⟨b, _⟩; exact hB b)
    · exact Or.inr ⟨relComp S R, isSurjRel_comp hS hR⟩

private lemma cardLe_to_dualCardLe (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {A : Type u} {B : Type v} (h : CardLe A B) : DualCardLe A B := by
  rcases hLEM (Nonempty A) with hneA | hne
  · rcases hneA with ⟨a₀⟩
    rcases h with ⟨R, hR⟩
    refine Or.inr ⟨fun b a => R a b ∨ ((∀ a', ¬ R a' b) ∧ a = a₀), ⟨?_, ?_⟩⟩
    · intro b
      rcases hLEM (∃ a, R a b) with ⟨a, hab⟩ | hno
      · refine ⟨a, Or.inl hab, ?_⟩
        intro a' h'
        rcases h' with ha' | ⟨hnone, _⟩
        · exact hR.2 a' a b ha' hab
        · exact False.elim (hnone a hab)
      · have hnone : ∀ a', ¬ R a' b := fun a' ha' => hno ⟨a', ha'⟩
        refine ⟨a₀, Or.inr ⟨hnone, rfl⟩, ?_⟩
        intro a' h'
        rcases h' with ha' | ⟨_, rfl⟩
        · exact False.elim (hnone a' ha')
        · rfl
    · intro a
      rcases hR.1 a with ⟨b, hab, _⟩
      exact ⟨b, Or.inl hab⟩
  · exact Or.inl (fun a => hne ⟨a⟩)

private lemma cardLe_sum_mono {A₁ A₂ B₁ B₂ : Type u}
    (h₁ : CardLe A₁ B₁) (h₂ : CardLe A₂ B₂) : CardLe (A₁ ⊕ A₂) (B₁ ⊕ B₂) := by
  rcases h₁ with ⟨R₁, hR₁⟩
  rcases h₂ with ⟨R₂, hR₂⟩
  refine ⟨fun x y =>
    (∃ a b, x = Sum.inl a ∧ y = Sum.inl b ∧ R₁ a b) ∨
    (∃ a b, x = Sum.inr a ∧ y = Sum.inr b ∧ R₂ a b), ⟨?_, ?_⟩⟩
  · intro x
    cases x with
    | inl a =>
        rcases hR₁.1 a with ⟨b, hab, hbu⟩
        refine ⟨Sum.inl b, Or.inl ⟨a, b, rfl, rfl, hab⟩, ?_⟩
        intro y hy
        rcases hy with ⟨a', b', h1, rfl, h2⟩ | ⟨_, _, h1, _, _⟩
        · cases h1; exact congrArg Sum.inl (hbu b' h2)
        · cases h1
    | inr a =>
        rcases hR₂.1 a with ⟨b, hab, hbu⟩
        refine ⟨Sum.inr b, Or.inr ⟨a, b, rfl, rfl, hab⟩, ?_⟩
        intro y hy
        rcases hy with ⟨_, _, h1, _, _⟩ | ⟨a', b', h1, rfl, h2⟩
        · cases h1
        · cases h1; exact congrArg Sum.inr (hbu b' h2)
  · intro x₁ x₂ y h1 h2
    rcases h1 with ⟨a₁, b₁, rfl, rfl, hr₁⟩ | ⟨a₁, b₁, rfl, rfl, hr₁⟩
    · rcases h2 with ⟨a₂, b₂, rfl, hb, hr₂⟩ | ⟨_, _, _, hb, _⟩
      · cases hb; exact congrArg Sum.inl (hR₁.2 a₁ a₂ b₁ hr₁ hr₂)
      · cases hb
    · rcases h2 with ⟨_, _, _, hb, _⟩ | ⟨a₂, b₂, rfl, hb, hr₂⟩
      · cases hb
      · cases hb; exact congrArg Sum.inr (hR₂.2 a₁ a₂ b₁ hr₁ hr₂)

private lemma cardLe_prod_right {B W₁ W₂ : Type u}
    (h : CardLe W₁ W₂) : CardLe (B × W₁) (B × W₂) := by
  rcases h with ⟨R, hR⟩
  refine ⟨fun p q => p.1 = q.1 ∧ R p.2 q.2, ⟨?_, ?_⟩⟩
  · intro ⟨b, w⟩
    rcases hR.1 w with ⟨w', hww', hwu⟩
    exact ⟨(b, w'), ⟨rfl, hww'⟩, fun ⟨b', w''⟩ ⟨hb, hw⟩ =>
      by cases hb; exact congrArg (Prod.mk b) (hwu w'' hw)⟩
  · intro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ ⟨b, w⟩ ⟨hb₁, hw₁⟩ ⟨hb₂, hw₂⟩
    cases hb₁; cases hb₂
    exact congrArg (Prod.mk b₁) (hR.2 w₁ w₂ w hw₁ hw₂)

private lemma dualCardLe_prod_right {B W₁ W₂ : Type u}
    (h : DualCardLe W₁ W₂) : DualCardLe (B × W₁) (B × W₂) := by
  rcases h with hW₁ | ⟨R, hR⟩
  · exact Or.inl (fun p => hW₁ p.2)
  · refine Or.inr ⟨fun q p => q.1 = p.1 ∧ R q.2 p.2, ⟨?_, ?_⟩⟩
    · intro ⟨b, w₂⟩
      rcases hR.1 w₂ with ⟨w₁, hw, hwu⟩
      exact ⟨(b, w₁), ⟨rfl, hw⟩, fun ⟨b', w₁'⟩ ⟨hb, hw'⟩ =>
        by cases hb; exact congrArg (Prod.mk b) (hwu w₁' hw')⟩
    · intro ⟨b, w₁⟩
      rcases hR.2 w₁ with ⟨w₂, hw⟩
      exact ⟨(b, w₂), ⟨rfl, hw⟩⟩

private lemma cantor_not_cardLe (α : Type u) : ¬ CardLe (α → Prop) α := by
  rintro ⟨R, hR⟩
  let D : α → Prop := fun a => ∃ S : α → Prop, R S a ∧ ¬ S a
  rcases hR.1 D with ⟨a, hDa, _⟩
  have hiff : D a ↔ ¬ D a := by
    constructor
    · intro ⟨S, hSa, hnSa⟩
      have hSD : S = D := hR.2 S D a hSa hDa
      subst hSD
      exact hnSa
    · intro hnDa
      exact ⟨D, hDa, hnDa⟩
  have hnDa : ¬ D a := fun hDa' => hiff.mp hDa' hDa'
  exact hnDa (hiff.mpr hnDa)

private def quotLift₂ {α : Type u} {β : Type v} {γ : Sort w}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β → γ)
    (h₂ : ∀ a b₁ b₂, r₂ b₁ b₂ → f a b₁ = f a b₂)
    (h₁ : ∀ a₁ a₂ b, r₁ a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r₁ → Quot r₂ → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h₂ a))
    (fun a₁ a₂ ha => funext (fun q => by induction q using Quot.ind with | _ b => exact h₁ a₁ a₂ b ha))

private lemma quot_eq_of_equiv {α : Type u} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (r a) (fun x y hxy =>
    propext ⟨fun hax => htrans a x y hax hxy, fun hay => htrans a y x hay (hsymm x y hxy)⟩)
  have hf : f (Quot.mk r a) = f (Quot.mk r b) := congrArg f h
  exact hf.mp (hrefl a)

private lemma wellOrder_punit : IsWellOrder PUnit.{u + 1} (fun _ _ => False) where
  irrefl _ h := h
  trans _ _ _ h := False.elim h
  trichot a b := by cases a; cases b; exact Or.inr (Or.inl rfl)
  wf := ⟨fun _ => Acc.intro _ (fun _ h => False.elim h)⟩

private lemma wellOrder_pullback {α : Type u} {β : Type v}
    {R : α → β → Prop} (hR : IsInjRel R)
    {rB : β → β → Prop} (hB : IsWellOrder β rB) :
    IsWellOrder α (fun a₁ a₂ => ∃ b₁ b₂, R a₁ b₁ ∧ R a₂ b₂ ∧ rB b₁ b₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ⟨b₁, b₂, h1, h2, hlt⟩
    rcases hR.1 a with ⟨b, _, hbu⟩
    have hb1 := hbu b₁ h1
    have hb2 := hbu b₂ h2
    rw [hb1, hb2] at hlt
    exact hB.irrefl b hlt
  · intro a₁ a₂ a₃ ⟨b₁, b₂, h1, h2, hlt1⟩ ⟨b₂', b₃, h2', h3, hlt2⟩
    rcases hR.1 a₂ with ⟨b, _, hbu⟩
    have hb1 := hbu b₂ h2
    have hb2 := hbu b₂' h2'
    rw [hb1] at hlt1; rw [hb2] at hlt2
    exact ⟨b₁, b₃, h1, h3, hB.trans b₁ b b₃ hlt1 hlt2⟩
  · intro a₁ a₂
    rcases hR.1 a₁ with ⟨b₁, h1, _⟩
    rcases hR.1 a₂ with ⟨b₂, h2, _⟩
    rcases hB.trichot b₁ b₂ with hlt | heq | hgt
    · exact Or.inl ⟨b₁, b₂, h1, h2, hlt⟩
    · subst heq; exact Or.inr (Or.inl (hR.2 a₁ a₂ b₁ h1 h2))
    · exact Or.inr (Or.inr ⟨b₂, b₁, h2, h1, hgt⟩)
  · refine ⟨fun a => ?_⟩
    rcases hR.1 a with ⟨b, hab, _⟩
    have hacc : ∀ b : β, ∀ a : α, R a b →
        Acc (fun a₁ a₂ => ∃ b₁ b₂, R a₁ b₁ ∧ R a₂ b₂ ∧ rB b₁ b₂) a := by
      intro b0
      induction b0 using hB.wf.induction with
      | _ b ih =>
      intro a hab
      refine Acc.intro _ (fun a' ⟨b₁, b₂, h1, h2, hlt⟩ => ?_)
      rcases hR.1 a with ⟨b0', _, hbu⟩
      have hb2 : b₂ = b := (hbu b₂ h2).trans (hbu b hab).symm
      subst hb2
      exact ih b₁ hlt a' h1
    exact hacc b a hab

/-! ### Section 2: Well-Order Theory (Minima, Isomorphisms, Comparability) -/

private lemma wo_exists_min (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α : Type u} {r : α → α → Prop} (hW : IsWellOrder α r)
    (P : α → Prop) (hne : ∃ a, P a) :
    ∃ m, P m ∧ ∀ x, P x → m = x ∨ r m x := by
  rcases hne with ⟨a0, ha0⟩
  have hrec : ∀ a : α, P a → ∃ m, P m ∧ ∀ x, P x → m = x ∨ r m x := by
    intro a
    induction a using hW.wf.induction with
    | _ a ih =>
    intro ha
    rcases hLEM (∃ b, r b a ∧ P b) with ⟨b, hba, hb⟩ | hno
    · exact ih b hba hb
    · refine ⟨a, ha, fun x hx => ?_⟩
      rcases hW.trichot a x with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl heq
      · exact False.elim (hno ⟨x, hgt, hx⟩)
  exact hrec a0 ha0

private def IsOrderIso {α : Type u} {β : Type v}
    (r₁ : α → α → Prop) (r₂ : β → β → Prop) (R : α → β → Prop) : Prop :=
  IsBijRel R ∧ ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → (r₁ a₁ a₂ ↔ r₂ b₁ b₂)

private lemma orderIso_refl {α : Type u} (r : α → α → Prop) :
    IsOrderIso r r Eq :=
  ⟨⟨isInjRel_eq α, fun a => ⟨a, rfl⟩⟩, fun _ _ _ _ h1 h2 => by subst h1; subst h2; exact Iff.rfl⟩

private lemma orderIso_symm {α : Type u} {β : Type v}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop} {R : α → β → Prop}
    (h : IsOrderIso r₁ r₂ R) : IsOrderIso r₂ r₁ (fun b a => R a b) :=
  ⟨isBijRel_symm h.1, fun b₁ b₂ a₁ a₂ h1 h2 => (h.2 a₁ a₂ b₁ b₂ h1 h2).symm⟩

private lemma orderIso_trans {α : Type u} {β : Type v} {γ : Type w}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop} {r₃ : γ → γ → Prop}
    {R : α → β → Prop} {S : β → γ → Prop}
    (hR : IsOrderIso r₁ r₂ R) (hS : IsOrderIso r₂ r₃ S) :
    IsOrderIso r₁ r₃ (relComp R S) := by
  refine ⟨⟨isInjRel_comp hR.1.1 hS.1.1, ?_⟩, ?_⟩
  · intro c
    rcases hS.1.2 c with ⟨b, hbc⟩
    rcases hR.1.2 b with ⟨a, hab⟩
    exact ⟨a, b, hab, hbc⟩
  · intro a₁ a₂ c₁ c₂ ⟨b₁, h1, h2⟩ ⟨b₂, h3, h4⟩
    exact (hR.2 a₁ a₂ b₁ b₂ h1 h3).trans (hS.2 b₁ b₂ c₁ c₂ h2 h4)

private def InitSeg {α : Type u} (r : α → α → Prop) (a : α) : Type u :=
  { x : α // r x a }

private def segRel {α : Type u} (r : α → α → Prop) (a : α) :
    InitSeg r a → InitSeg r a → Prop :=
  fun x y => r x.1 y.1

private lemma isWellOrder_initSeg {α : Type u} {r : α → α → Prop}
    (hW : IsWellOrder α r) (a : α) : IsWellOrder (InitSeg r a) (segRel r a) where
  irrefl x := hW.irrefl x.1
  trans x y z := hW.trans x.1 y.1 z.1
  trichot x y := by
    rcases hW.trichot x.1 y.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf Subtype.val hW.wf

private lemma wo_no_strict_mono_lt {α : Type u} {r : α → α → Prop}
    (hW : IsWellOrder α r) {R : α → α → Prop}
    (hFun : IsFunRel R)
    (hMono : ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₂ → r a₁ a₂ → r b₁ b₂) :
    ∀ a b, R a b → ¬ r b a := by
  intro a
  induction a using hW.wf.induction with
  | _ a ih =>
  intro b hab hba
  rcases hFun b with ⟨c, hbc, _⟩
  exact ih b hba c hbc (hMono b a c b hbc hab hba)

private lemma wo_no_iso_initSeg {α : Type u} {r : α → α → Prop}
    (hW : IsWellOrder α r) (a : α) {R : α → InitSeg r a → Prop}
    (hIso : IsOrderIso r (segRel r a) R) : False := by
  let R' : α → α → Prop := fun x y => ∃ h : r y a, R x ⟨y, h⟩
  have hFun : IsFunRel R' := by
    intro x
    rcases hIso.1.1.1 x with ⟨⟨y, hy⟩, hxy, hyu⟩
    refine ⟨y, ⟨hy, hxy⟩, fun y' ⟨hy', hxy'⟩ => ?_⟩
    exact congrArg Subtype.val (hyu ⟨y', hy'⟩ hxy')
  have hMono : ∀ x₁ x₂ y₁ y₂, R' x₁ y₁ → R' x₂ y₂ → r x₁ x₂ → r y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ ⟨h1, hr1⟩ ⟨h2, hr2⟩ hlt
    exact (hIso.2 x₁ x₂ ⟨y₁, h1⟩ ⟨y₂, h2⟩ hr1 hr2).mp hlt
  rcases hFun a with ⟨y, ⟨hya, hra⟩, _⟩
  exact wo_no_strict_mono_lt hW hFun hMono a y ⟨hya, hra⟩ hya

private lemma wo_seg_iso_eq {α : Type u} {r : α → α → Prop}
    (hW : IsWellOrder α r) {a₁ a₂ : α}
    {R : InitSeg r a₁ → InitSeg r a₂ → Prop}
    (hIso : IsOrderIso (segRel r a₁) (segRel r a₂) R) : a₁ = a₂ := by
  rcases hW.trichot a₁ a₂ with hlt | heq | hgt
  · exfalso
    let S : InitSeg r a₂ → InitSeg (segRel r a₂) ⟨a₁, hlt⟩ → Prop :=
      fun y z => R ⟨z.1.1, z.2⟩ y
    have hS : IsOrderIso (segRel r a₂) (segRel (segRel r a₂) ⟨a₁, hlt⟩) S := by
      have hsym := orderIso_symm hIso
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro y
        rcases hsym.1.1.1 y with ⟨⟨x, hx⟩, hxy, hxu⟩
        refine ⟨⟨⟨x, hW.trans x a₁ a₂ hx hlt⟩, hx⟩, hxy, ?_⟩
        intro ⟨⟨x', hx'2⟩, hx'1⟩ hxy'
        have heq' : (⟨x', hx'1⟩ : InitSeg r a₁) = ⟨x, hx⟩ := hxu ⟨x', hx'1⟩ hxy'
        cases heq'
        rfl
      · intro y₁ y₂ ⟨⟨x, hx2⟩, hx1⟩ h1 h2
        exact hsym.1.1.2 y₁ y₂ ⟨x, hx1⟩ h1 h2
      · intro ⟨⟨x, hx2⟩, hx1⟩
        rcases hIso.1.1.1 ⟨x, hx1⟩ with ⟨y, hxy, _⟩
        exact ⟨y, hxy⟩
      · intro y₁ y₂ ⟨⟨x₁, hx₁2⟩, hx₁1⟩ ⟨⟨x₂, hx₂2⟩, hx₂1⟩ h1 h2
        exact hsym.2 y₁ y₂ ⟨x₁, hx₁1⟩ ⟨x₂, hx₂1⟩ h1 h2
    exact wo_no_iso_initSeg (isWellOrder_initSeg hW a₂) ⟨a₁, hlt⟩ hS
  · exact heq
  · exfalso
    have hsym := orderIso_symm hIso
    let S : InitSeg r a₁ → InitSeg (segRel r a₁) ⟨a₂, hgt⟩ → Prop :=
      fun y z => (fun b a => R a b) ⟨z.1.1, z.2⟩ y
    have hS : IsOrderIso (segRel r a₁) (segRel (segRel r a₁) ⟨a₂, hgt⟩) S := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro y
        rcases hIso.1.1.1 y with ⟨⟨x, hx⟩, hxy, hxu⟩
        refine ⟨⟨⟨x, hW.trans x a₂ a₁ hx hgt⟩, hx⟩, hxy, ?_⟩
        intro ⟨⟨x', hx'2⟩, hx'1⟩ hxy'
        have heq' : (⟨x', hx'1⟩ : InitSeg r a₂) = ⟨x, hx⟩ := hxu ⟨x', hx'1⟩ hxy'
        cases heq'
        rfl
      · intro y₁ y₂ ⟨⟨x, hx2⟩, hx1⟩ h1 h2
        exact hIso.1.1.2 y₁ y₂ ⟨x, hx1⟩ h1 h2
      · intro ⟨⟨x, hx2⟩, hx1⟩
        rcases hsym.1.1.1 ⟨x, hx1⟩ with ⟨y, hxy, _⟩
        exact ⟨y, hxy⟩
      · intro y₁ y₂ ⟨⟨x₁, hx₁2⟩, hx₁1⟩ ⟨⟨x₂, hx₂2⟩, hx₂1⟩ h1 h2
        exact hIso.2 y₁ y₂ ⟨x₁, hx₁1⟩ ⟨x₂, hx₂1⟩ h1 h2
    exact wo_no_iso_initSeg (isWellOrder_initSeg hW a₁) ⟨a₂, hgt⟩ hS

private lemma orderIso_restrict_seg {α : Type u} {β : Type v}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    {R : α → β → Prop} (hIso : IsOrderIso r₁ r₂ R)
    {a : α} {b : β} (hab : R a b) :
    ∃ S, IsOrderIso (segRel r₁ a) (segRel r₂ b) S := by
  refine ⟨fun x y => R x.1 y.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro ⟨x, hxa⟩
    rcases hIso.1.1.1 x with ⟨y, hxy, hyu⟩
    have hyb : r₂ y b := (hIso.2 x a y b hxy hab).mp hxa
    exact ⟨⟨y, hyb⟩, hxy, fun ⟨y', _⟩ hxy' => Subtype.ext (hyu y' hxy')⟩
  · intro ⟨x₁, _⟩ ⟨x₂, _⟩ ⟨y, _⟩ h1 h2
    exact Subtype.ext (hIso.1.1.2 x₁ x₂ y h1 h2)
  · intro ⟨y, hyb⟩
    rcases hIso.1.2 y with ⟨x, hxy⟩
    have hxa : r₁ x a := (hIso.2 x a y b hxy hab).mpr hyb
    exact ⟨⟨x, hxa⟩, hxy⟩
  · intro ⟨x₁, _⟩ ⟨x₂, _⟩ ⟨y₁, _⟩ ⟨y₂, _⟩ h1 h2
    exact hIso.2 x₁ x₂ y₁ y₂ h1 h2

private lemma wo_comparable (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α : Type u} {β : Type v}
    {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (h₁ : IsWellOrder α r₁) (h₂ : IsWellOrder β r₂) :
    (∃ R, IsOrderIso r₁ r₂ R) ∨
    (∃ b : β, ∃ R, IsOrderIso r₁ (segRel r₂ b) R) ∨
    (∃ a : α, ∃ R, IsOrderIso (segRel r₁ a) r₂ R) := by
  let Iso : α → β → Prop := fun a b => ∃ R, IsOrderIso (segRel r₁ a) (segRel r₂ b) R
  have hIso_uniq_r : ∀ a b₁ b₂, Iso a b₁ → Iso a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩
    exact wo_seg_iso_eq h₂ (orderIso_trans (orderIso_symm hR₁) hR₂)
  have hIso_uniq_l : ∀ a₁ a₂ b, Iso a₁ b → Iso a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩
    exact wo_seg_iso_eq h₁ (orderIso_trans hR₁ (orderIso_symm hR₂))
  have hIso_down_l : ∀ a a' b, Iso a b → r₁ a' a → ∃ b', r₂ b' b ∧ Iso a' b' := by
    intro a a' b ⟨R, hR⟩ ha'a
    rcases hR.1.1.1 ⟨a', ha'a⟩ with ⟨⟨b', hb'b⟩, hrab, _⟩
    rcases orderIso_restrict_seg hR hrab with ⟨S, hS⟩
    refine ⟨b', hb'b, fun x y => S ⟨⟨x.1, h₁.trans x.1 a' a x.2 ha'a⟩, x.2⟩
      ⟨⟨y.1, h₂.trans y.1 b' b y.2 hb'b⟩, y.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro ⟨x, hxa'⟩
      rcases hS.1.1.1 ⟨⟨x, h₁.trans x a' a hxa' ha'a⟩, hxa'⟩ with ⟨⟨⟨y, _⟩, hyb'⟩, hs, hsu⟩
      refine ⟨⟨y, hyb'⟩, hs, fun ⟨y', hy'b'⟩ hs' => ?_⟩
      have heq := hsu ⟨⟨y', h₂.trans y' b' b hy'b' hb'b⟩, hy'b'⟩ hs'
      exact Subtype.ext (congrArg (fun z => z.1.1) heq)
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y, hy⟩ h1 h2
      have heq := hS.1.1.2 ⟨⟨x₁, h₁.trans x₁ a' a hx₁ ha'a⟩, hx₁⟩
        ⟨⟨x₂, h₁.trans x₂ a' a hx₂ ha'a⟩, hx₂⟩ ⟨⟨y, h₂.trans y b' b hy hb'b⟩, hy⟩ h1 h2
      exact Subtype.ext (congrArg (fun z => z.1.1) heq)
    · intro ⟨y, hyb'⟩
      rcases hS.1.2 ⟨⟨y, h₂.trans y b' b hyb' hb'b⟩, hyb'⟩ with ⟨⟨⟨x, _⟩, hxa'⟩, hs⟩
      exact ⟨⟨x, hxa'⟩, hs⟩
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h1 h2
      exact hS.2 ⟨⟨x₁, h₁.trans x₁ a' a hx₁ ha'a⟩, hx₁⟩
        ⟨⟨x₂, h₁.trans x₂ a' a hx₂ ha'a⟩, hx₂⟩
        ⟨⟨y₁, h₂.trans y₁ b' b hy₁ hb'b⟩, hy₁⟩
        ⟨⟨y₂, h₂.trans y₂ b' b hy₂ hb'b⟩, hy₂⟩ h1 h2
  have hIso_down_r : ∀ a b b', Iso a b → r₂ b' b → ∃ a', r₁ a' a ∧ Iso a' b' := by
    intro a b b' ⟨R, hR⟩ hb'b
    rcases hR.1.2 ⟨b', hb'b⟩ with ⟨⟨a', ha'a⟩, hrab⟩
    rcases orderIso_restrict_seg hR hrab with ⟨S, hS⟩
    refine ⟨a', ha'a, fun x y => S ⟨⟨x.1, h₁.trans x.1 a' a x.2 ha'a⟩, x.2⟩
      ⟨⟨y.1, h₂.trans y.1 b' b y.2 hb'b⟩, y.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro ⟨x, hxa'⟩
      rcases hS.1.1.1 ⟨⟨x, h₁.trans x a' a hxa' ha'a⟩, hxa'⟩ with ⟨⟨⟨y, _⟩, hyb'⟩, hs, hsu⟩
      refine ⟨⟨y, hyb'⟩, hs, fun ⟨y', hy'b'⟩ hs' => ?_⟩
      have heq := hsu ⟨⟨y', h₂.trans y' b' b hy'b' hb'b⟩, hy'b'⟩ hs'
      exact Subtype.ext (congrArg (fun z => z.1.1) heq)
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y, hy⟩ h1 h2
      have heq := hS.1.1.2 ⟨⟨x₁, h₁.trans x₁ a' a hx₁ ha'a⟩, hx₁⟩
        ⟨⟨x₂, h₁.trans x₂ a' a hx₂ ha'a⟩, hx₂⟩ ⟨⟨y, h₂.trans y b' b hy hb'b⟩, hy⟩ h1 h2
      exact Subtype.ext (congrArg (fun z => z.1.1) heq)
    · intro ⟨y, hyb'⟩
      rcases hS.1.2 ⟨⟨y, h₂.trans y b' b hyb' hb'b⟩, hyb'⟩ with ⟨⟨⟨x, _⟩, hxa'⟩, hs⟩
      exact ⟨⟨x, hxa'⟩, hs⟩
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h1 h2
      exact hS.2 ⟨⟨x₁, h₁.trans x₁ a' a hx₁ ha'a⟩, hx₁⟩
        ⟨⟨x₂, h₁.trans x₂ a' a hx₂ ha'a⟩, hx₂⟩
        ⟨⟨y₁, h₂.trans y₁ b' b hy₁ hb'b⟩, hy₁⟩
        ⟨⟨y₂, h₂.trans y₂ b' b hy₂ hb'b⟩, hy₂⟩ h1 h2
  have hIso_ord : ∀ a₁ a₂ b₁ b₂, Iso a₁ b₁ → Iso a₂ b₂ → (r₁ a₁ a₂ ↔ r₂ b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ hi1 hi2
    constructor
    · intro hlt
      rcases hIso_down_l a₂ a₁ b₂ hi2 hlt with ⟨b', hb'2, hib'⟩
      have heq : b₁ = b' := hIso_uniq_r a₁ b₁ b' hi1 hib'
      subst heq; exact hb'2
    · intro hlt
      rcases hIso_down_r a₂ b₂ b₁ hi2 hlt with ⟨a', ha'2, hia'⟩
      have heq : a₁ = a' := hIso_uniq_l a₁ a' b₁ hi1 hia'
      subst heq; exact ha'2
  rcases hLEM (∃ a, ¬ ∃ b, Iso a b) with hDom | hDomAll
  · rcases wo_exists_min hLEM h₁ (fun a => ¬ ∃ b, Iso a b) hDom with ⟨a₀, ha₀_not, ha₀_min⟩
    have hlt_a₀ : ∀ a, r₁ a a₀ → ∃ b, Iso a b := by
      intro a ha
      exact dne hLEM (fun hno => by
        rcases ha₀_min a hno with heq | hgt
        · rw [heq] at ha; exact h₁.irrefl a ha
        · exact h₁.irrefl a (h₁.trans a a₀ a ha hgt))
    rcases hLEM (∃ b, ¬ ∃ a, Iso a b) with hRan | hRanAll
    · rcases wo_exists_min hLEM h₂ (fun b => ¬ ∃ a, Iso a b) hRan with ⟨b₀, hb₀_not, hb₀_min⟩
      have hlt_b₀ : ∀ b, r₂ b b₀ → ∃ a, Iso a b := by
        intro b hb
        exact dne hLEM (fun hno => by
          rcases hb₀_min b hno with heq | hgt
          · rw [heq] at hb; exact h₂.irrefl b hb
          · exact h₂.irrefl b (h₂.trans b b₀ b hb hgt))
      exfalso
      apply ha₀_not
      refine ⟨b₀, fun x y => Iso x.1 y.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro ⟨a, ha⟩
        rcases hlt_a₀ a ha with ⟨b, hab⟩
        have hb : r₂ b b₀ := by
          rcases h₂.trichot b b₀ with hlt | heq | hgt
          · exact hlt
          · subst heq; exact False.elim (hb₀_not ⟨a, hab⟩)
          · rcases hIso_down_r a b b₀ hab hgt with ⟨a', _, ha'⟩
            exact False.elim (hb₀_not ⟨a', ha'⟩)
        exact ⟨⟨b, hb⟩, hab, fun ⟨b', _⟩ hab' => Subtype.ext (hIso_uniq_r a b' b hab' hab)⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨b, _⟩ h1 h2
        exact Subtype.ext (hIso_uniq_l a₁ a₂ b h1 h2)
      · intro ⟨b, hb⟩
        rcases hlt_b₀ b hb with ⟨a, hab⟩
        have ha : r₁ a a₀ := by
          rcases h₁.trichot a a₀ with hlt | heq | hgt
          · exact hlt
          · subst heq; exact False.elim (ha₀_not ⟨b, hab⟩)
          · rcases hIso_down_l a a₀ b hab hgt with ⟨b', _, hb'⟩
            exact False.elim (ha₀_not ⟨b', hb'⟩)
        exact ⟨⟨a, ha⟩, hab⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨b₁, _⟩ ⟨b₂, _⟩ h1 h2
        exact hIso_ord a₁ a₂ b₁ b₂ h1 h2
    · refine Or.inr (Or.inr ⟨a₀, fun x b => Iso x.1 b, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩)
      · intro ⟨a, ha⟩
        rcases hlt_a₀ a ha with ⟨b, hab⟩
        exact ⟨b, hab, fun b' hab' => hIso_uniq_r a b' b hab' hab⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ b h1 h2
        exact Subtype.ext (hIso_uniq_l a₁ a₂ b h1 h2)
      · intro b
        have ⟨a, hab⟩ := dne hLEM (fun hno => hRanAll ⟨b, hno⟩)
        have ha : r₁ a a₀ := by
          rcases h₁.trichot a a₀ with hlt | heq | hgt
          · exact hlt
          · subst heq; exact False.elim (ha₀_not ⟨b, hab⟩)
          · rcases hIso_down_l a a₀ b hab hgt with ⟨b', _, hb'⟩
            exact False.elim (ha₀_not ⟨b', hb'⟩)
        exact ⟨⟨a, ha⟩, hab⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ b₁ b₂ h1 h2
        exact hIso_ord a₁ a₂ b₁ b₂ h1 h2
  · have hAll_a : ∀ a, ∃ b, Iso a b := fun a => dne hLEM (fun hno => hDomAll ⟨a, hno⟩)
    rcases hLEM (∃ b, ¬ ∃ a, Iso a b) with hRan | hRanAll
    · rcases wo_exists_min hLEM h₂ (fun b => ¬ ∃ a, Iso a b) hRan with ⟨b₀, hb₀_not, hb₀_min⟩
      have hlt_b₀ : ∀ b, r₂ b b₀ → ∃ a, Iso a b := by
        intro b hb
        exact dne hLEM (fun hno => by
          rcases hb₀_min b hno with heq | hgt
          · rw [heq] at hb; exact h₂.irrefl b hb
          · exact h₂.irrefl b (h₂.trans b b₀ b hb hgt))
      refine Or.inr (Or.inl ⟨b₀, fun a y => Iso a y.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩)
      · intro a
        rcases hAll_a a with ⟨b, hab⟩
        have hb : r₂ b b₀ := by
          rcases h₂.trichot b b₀ with hlt | heq | hgt
          · exact hlt
          · subst heq; exact False.elim (hb₀_not ⟨a, hab⟩)
          · rcases hIso_down_r a b b₀ hab hgt with ⟨a', _, ha'⟩
            exact False.elim (hb₀_not ⟨a', ha'⟩)
        exact ⟨⟨b, hb⟩, hab, fun ⟨b', _⟩ hab' => Subtype.ext (hIso_uniq_r a b' b hab' hab)⟩
      · intro a₁ a₂ ⟨b, _⟩ h1 h2
        exact hIso_uniq_l a₁ a₂ b h1 h2
      · intro ⟨b, hb⟩
        exact hlt_b₀ b hb
      · intro a₁ a₂ ⟨b₁, _⟩ ⟨b₂, _⟩ h1 h2
        exact hIso_ord a₁ a₂ b₁ b₂ h1 h2
    · refine Or.inl ⟨Iso, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro a
        rcases hAll_a a with ⟨b, hab⟩
        exact ⟨b, hab, fun b' hab' => hIso_uniq_r a b' b hab' hab⟩
      · exact hIso_uniq_l
      · intro b
        exact dne hLEM (fun hno => hRanAll ⟨b, hno⟩)
      · exact hIso_ord

private lemma wo_cardComp (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α β : Type u} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (h₁ : IsWellOrder α r₁) (h₂ : IsWellOrder β r₂) : CardComp α β := by
  rcases wo_comparable hLEM h₁ h₂ with ⟨R, hR⟩ | ⟨b, R, hR⟩ | ⟨a, R, hR⟩
  · exact Or.inl ⟨R, hR.1.1⟩
  · exact Or.inl (cardLe_trans ⟨R, hR.1.1⟩ (cardLe_of_inj Subtype.val (fun _ _ h => Subtype.ext h)))
  · exact Or.inr (cardLe_trans ⟨fun y x => R x y, (isBijRel_symm hR.1).1⟩
      (cardLe_of_inj Subtype.val (fun _ _ h => Subtype.ext h)))

private lemma wo_dualCardComp (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α β : Type u} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (h₁ : IsWellOrder α r₁) (h₂ : IsWellOrder β r₂) : DualCardComp α β := by
  rcases wo_cardComp hLEM h₁ h₂ with h | h
  · exact Or.inl (cardLe_to_dualCardLe hLEM h)
  · exact Or.inr (cardLe_to_dualCardLe hLEM h)

/-! ### Section 3: Hartogs Number in Type u -/

private def SubWO (A : Type u) : Type u :=
  { p : (A → Prop) × (A → A → Prop) // IsWellOrder { a : A // p.1 a } (fun x y => p.2 x.1 y.1) }

private def SubElem {A : Type u} (p : SubWO A) : Type u :=
  { a : A // p.1.1 a }

private def subRel {A : Type u} (p : SubWO A) : SubElem p → SubElem p → Prop :=
  fun x y => p.1.2 x.1 y.1

private def subWOEquiv {A : Type u} (p q : SubWO A) : Prop :=
  ∃ R, IsOrderIso (subRel p) (subRel q) R

private def Hartogs (A : Type u) : Type u :=
  Quot (subWOEquiv (A := A))

private def subWOLt {A : Type u} (p q : SubWO A) : Prop :=
  ∃ b : SubElem q, ∃ R, IsOrderIso (subRel p) (segRel (subRel q) b) R

private lemma subWOLt_congr {A : Type u} {p₁ p₂ q₁ q₂ : SubWO A}
    (hp : subWOEquiv p₁ p₂) (hq : subWOEquiv q₁ q₂) :
    subWOLt p₁ q₁ = subWOLt p₂ q₂ := by
  apply propext
  constructor
  · rintro ⟨b₁, R, hR⟩
    rcases hp with ⟨Rp, hRp⟩
    rcases hq with ⟨Rq, hRq⟩
    rcases hRq.1.1.1 b₁ with ⟨b₂, hb, _⟩
    rcases orderIso_restrict_seg hRq hb with ⟨S, hS⟩
    exact ⟨b₂, relComp (relComp (fun x y => Rp y x) R) S,
      orderIso_trans (orderIso_trans (orderIso_symm hRp) hR) hS⟩
  · rintro ⟨b₂, R, hR⟩
    rcases hp with ⟨Rp, hRp⟩
    rcases hq with ⟨Rq, hRq⟩
    have hRq' := orderIso_symm hRq
    rcases hRq'.1.1.1 b₂ with ⟨b₁, hb, _⟩
    rcases orderIso_restrict_seg hRq' hb with ⟨S, hS⟩
    exact ⟨b₁, relComp (relComp Rp R) S,
      orderIso_trans (orderIso_trans hRp hR) hS⟩

private def hartogsLt {A : Type u} : Hartogs A → Hartogs A → Prop :=
  quotLift₂ subWOLt
    (fun _ _ _ hq => subWOLt_congr ⟨Eq, orderIso_refl _⟩ hq)
    (fun _ _ _ hp => subWOLt_congr hp ⟨Eq, orderIso_refl _⟩)

private def initSubWO {A : Type u} (p : SubWO A) (b : SubElem p) : SubWO A :=
  ⟨⟨fun a => p.1.1 a ∧ p.1.2 a b.1, p.1.2⟩,
    { irrefl := fun x => p.2.irrefl ⟨x.1, x.2.1⟩
      trans := fun x y z => p.2.trans ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩
      trichot := fun x y => by
        rcases p.2.trichot ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Subtype.ext (congrArg (Subtype.val : SubElem p → A) h)))
        · exact Or.inr (Or.inr h)
      wf := InvImage.wf (fun x : { a : A // p.1.1 a ∧ p.1.2 a b.1 } => (⟨x.1, x.2.1⟩ : SubElem p)) p.2.wf }⟩

private lemma initSubWO_iso_seg {A : Type u} (p : SubWO A) (b : SubElem p) :
    ∃ R, IsOrderIso (subRel (initSubWO p b)) (segRel (subRel p) b) R := by
  refine ⟨fun x y => x.1 = y.1.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro ⟨a, ha1, ha2⟩
    exact ⟨⟨⟨a, ha1⟩, ha2⟩, rfl, fun ⟨⟨a', _⟩, _⟩ h => Subtype.ext (Subtype.ext h.symm)⟩
  · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨⟨a, _⟩, _⟩ h1 h2
    exact Subtype.ext (h1.trans h2.symm)
  · intro ⟨⟨a, ha1⟩, ha2⟩
    exact ⟨⟨a, ha1, ha2⟩, rfl⟩
  · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨⟨a₁', _⟩, _⟩ ⟨⟨a₂', _⟩, _⟩ h1 h2
    subst h1; subst h2; exact Iff.rfl

private lemma isWellOrder_hartogs (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) :
    IsWellOrder (Hartogs A) hartogsLt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ p =>
    rintro ⟨b, R, hR⟩
    exact wo_no_iso_initSeg p.2 b hR
  · intro x y z
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    induction z using Quot.ind with
    | _ s =>
    intro hpq hqs
    rcases hpq with ⟨b₁, R₁, hR₁⟩
    rcases hqs with ⟨b₂, R₂, hR₂⟩
    rcases hR₂.1.1.1 b₁ with ⟨⟨c, hc⟩, hbc, _⟩
    rcases orderIso_restrict_seg hR₂ hbc with ⟨S, hS⟩
    refine ⟨c, fun u v => ∃ w : InitSeg (subRel q) b₁, R₁ u w ∧
      S w ⟨⟨v.1, s.2.trans v.1 c b₂ v.2 hc⟩, v.2⟩,
      ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro u
      rcases hR₁.1.1.1 u with ⟨w, huw, hwu⟩
      rcases hS.1.1.1 w with ⟨⟨⟨v, hv1⟩, hv2⟩, hws, hsu⟩
      refine ⟨⟨v, hv2⟩, ⟨w, huw, hws⟩, ?_⟩
      intro ⟨v', hv'2⟩ ⟨w', huw', hws'⟩
      have hw : w' = w := hwu w' huw'
      subst hw
      have hv := hsu ⟨⟨v', s.2.trans v' c b₂ hv'2 hc⟩, hv'2⟩ hws'
      exact Subtype.ext (congrArg (fun z => z.1.1) hv)
    · intro u₁ u₂ ⟨v, hv2⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
      have hw : w₁ = w₂ := hS.1.1.2 w₁ w₂ ⟨⟨v, s.2.trans v c b₂ hv2 hc⟩, hv2⟩ h2 h4
      subst hw
      exact hR₁.1.1.2 u₁ u₂ w₁ h1 h3
    · intro ⟨v, hv2⟩
      rcases hS.1.2 ⟨⟨v, s.2.trans v c b₂ hv2 hc⟩, hv2⟩ with ⟨w, hws⟩
      rcases hR₁.1.2 w with ⟨u, huw⟩
      exact ⟨u, w, huw, hws⟩
    · intro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
      exact (hR₁.2 u₁ u₂ w₁ w₂ h1 h3).trans
        (hS.2 w₁ w₂ ⟨⟨v₁, s.2.trans v₁ c b₂ hv₁ hc⟩, hv₁⟩
          ⟨⟨v₂, s.2.trans v₂ c b₂ hv₂ hc⟩, hv₂⟩ h2 h4)
  · intro x y
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    rcases wo_comparable hLEM p.2 q.2 with ⟨R, hR⟩ | ⟨b, R, hR⟩ | ⟨a, R, hR⟩
    · exact Or.inr (Or.inl (Quot.sound ⟨R, hR⟩))
    · exact Or.inl ⟨b, R, hR⟩
    · exact Or.inr (Or.inr ⟨a, fun x y => R y x, orderIso_symm hR⟩)
  · refine ⟨fun x => ?_⟩
    induction x using Quot.ind with
    | _ p =>
    have hinit : ∀ b : SubElem p, Acc hartogsLt (Quot.mk _ (initSubWO p b)) := by
      intro b
      induction b using p.2.wf.induction with
      | _ b ih =>
      refine Acc.intro _ (fun y hy => ?_)
      revert hy
      induction y using Quot.ind with
      | _ q =>
      intro hq
      rcases hq with ⟨⟨c, hc1, hc2⟩, R, hR⟩
      have heq : Quot.mk (subWOEquiv (A := A)) q = Quot.mk _ (initSubWO p ⟨c, hc1⟩) := by
        apply Quot.sound
        rcases initSubWO_iso_seg p ⟨c, hc1⟩ with ⟨S, hS⟩
        refine ⟨fun u v => ∃ w : InitSeg (subRel (initSubWO p b)) ⟨c, hc1, hc2⟩,
          R u w ∧ S v ⟨⟨w.1.1, w.1.2.1⟩, w.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · intro u
          rcases hR.1.1.1 u with ⟨w, huw, hwu⟩
          rcases hS.1.2 ⟨⟨w.1.1, w.1.2.1⟩, w.2⟩ with ⟨v, hvs⟩
          refine ⟨v, ⟨w, huw, hvs⟩, ?_⟩
          intro v' ⟨w', huw', hvs'⟩
          have hw : w' = w := hwu w' huw'
          cases hw
          exact hS.1.1.2 v' v ⟨⟨w.1.1, w.1.2.1⟩, w.2⟩ hvs' hvs
        · intro u₁ u₂ v ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
          rcases hS.1.1.1 v with ⟨t, _, htu⟩
          have ht1 := htu ⟨⟨w₁.1.1, w₁.1.2.1⟩, w₁.2⟩ h2
          have ht2 := htu ⟨⟨w₂.1.1, w₂.1.2.1⟩, w₂.2⟩ h4
          have hw : w₁ = w₂ := Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) (ht1.trans ht2.symm)))
          subst hw
          exact hR.1.1.2 u₁ u₂ w₁ h1 h3
        · intro v
          rcases hS.1.1.1 v with ⟨⟨⟨a, ha1⟩, ha2⟩, hvs, _⟩
          have hab : p.1.2 a b.1 := p.2.trans ⟨a, ha1⟩ ⟨c, hc1⟩ b ha2 hc2
          rcases hR.1.2 ⟨⟨a, ha1, hab⟩, ha2⟩ with ⟨u, hur⟩
          exact ⟨u, ⟨⟨a, ha1, hab⟩, ha2⟩, hur, hvs⟩
        · intro u₁ u₂ v₁ v₂ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
          exact (hR.2 u₁ u₂ w₁ w₂ h1 h3).trans (hS.2 v₁ v₂ ⟨⟨w₁.1.1, w₁.1.2.1⟩, w₁.2⟩
            ⟨⟨w₂.1.1, w₂.1.2.1⟩, w₂.2⟩ h2 h4).symm
      rw [heq]
      exact ih ⟨c, hc1⟩ hc2
    refine Acc.intro _ (fun y hy => ?_)
    revert hy
    induction y using Quot.ind with
    | _ q =>
    intro hq
    rcases hq with ⟨b, R, hR⟩
    rcases initSubWO_iso_seg p b with ⟨S, hS⟩
    have heq : Quot.mk (subWOEquiv (A := A)) q = Quot.mk _ (initSubWO p b) :=
      Quot.sound ⟨relComp R (fun x y => S y x), orderIso_trans hR (orderIso_symm hS)⟩
    rw [heq]
    exact hinit b

private lemma hartogs_initSeg_iso {A : Type u} (p : SubWO A) :
    ∃ R, IsOrderIso (subRel p) (segRel hartogsLt (Quot.mk _ p)) R := by
  let f : SubElem p → InitSeg (hartogsLt (A := A)) (Quot.mk _ p) :=
    fun b => ⟨Quot.mk _ (initSubWO p b), ⟨b, initSubWO_iso_seg p b⟩⟩
  have hf_ord : ∀ b₁ b₂ : SubElem p, subRel p b₁ b₂ ↔ hartogsLt (f b₁).1 (f b₂).1 := by
    intro b₁ b₂
    constructor
    · intro hlt
      refine ⟨⟨b₁.1, b₁.2, hlt⟩, fun x y => x.1 = y.1.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro ⟨a, ha1, ha2⟩
        exact ⟨⟨⟨a, ha1, p.2.trans ⟨a, ha1⟩ b₁ b₂ ha2 hlt⟩, ha2⟩, rfl,
          fun ⟨⟨a', _⟩, _⟩ h => Subtype.ext (Subtype.ext h.symm)⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨⟨a, _⟩, _⟩ h1 h2
        exact Subtype.ext (h1.trans h2.symm)
      · intro ⟨⟨a, ha1, _⟩, ha2⟩
        exact ⟨⟨a, ha1, ha2⟩, rfl⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨⟨a₁', _⟩, _⟩ ⟨⟨a₂', _⟩, _⟩ h1 h2
        subst h1; subst h2; exact Iff.rfl
    · intro hlt
      rcases hlt with ⟨⟨c, hc1, hc2⟩, R, hR⟩
      rcases initSubWO_iso_seg p b₁ with ⟨S₁, hS₁⟩
      have hseg : ∃ T, IsOrderIso (segRel (subRel p) b₁) (segRel (subRel p) ⟨c, hc1⟩) T := by
        refine ⟨fun x y => ∃ u : SubElem (initSubWO p b₁), S₁ u x ∧
          ∃ w : InitSeg (subRel (initSubWO p b₂)) ⟨c, hc1, hc2⟩, R u w ∧ w.1.1 = y.1.1,
          ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · intro x
          rcases hS₁.1.2 x with ⟨u, hux⟩
          rcases hR.1.1.1 u with ⟨w, huw, hwu⟩
          refine ⟨⟨⟨w.1.1, w.1.2.1⟩, w.2⟩, ⟨u, hux, w, huw, rfl⟩, ?_⟩
          intro ⟨⟨a', _⟩, _⟩ ⟨u', hu'x, w', hu'w', hw'a'⟩
          have hu : u' = u := hS₁.1.1.2 u' u x hu'x hux
          subst hu
          have hw : w' = w := hwu w' hu'w'
          subst hw
          exact Subtype.ext (Subtype.ext hw'a'.symm)
        · intro x₁ x₂ y ⟨u₁, h1, w₁, h2, h3⟩ ⟨u₂, h4, w₂, h5, h6⟩
          have hw : w₁ = w₂ := Subtype.ext (Subtype.ext (h3.trans h6.symm))
          subst hw
          have hu : u₁ = u₂ := hR.1.1.2 u₁ u₂ w₁ h2 h5
          subst hu
          rcases hS₁.1.1.1 u₁ with ⟨x, _, hxu⟩
          exact (hxu x₁ h1).trans (hxu x₂ h4).symm
        · intro ⟨⟨a, ha1⟩, ha2⟩
          have hab : p.1.2 a b₂.1 := p.2.trans ⟨a, ha1⟩ ⟨c, hc1⟩ b₂ ha2 hc2
          rcases hR.1.2 ⟨⟨a, ha1, hab⟩, ha2⟩ with ⟨u, hur⟩
          rcases hS₁.1.1.1 u with ⟨x, hux, _⟩
          exact ⟨x, u, hux, ⟨⟨a, ha1, hab⟩, ha2⟩, hur, rfl⟩
        · intro x₁ x₂ y₁ y₂ ⟨u₁, h1, w₁, h2, h3⟩ ⟨u₂, h4, w₂, h5, h6⟩
          have h12 := (hS₁.2 u₁ u₂ x₁ x₂ h1 h4).symm.trans (hR.2 u₁ u₂ w₁ w₂ h2 h5)
          change p.1.2 x₁.1.1 x₂.1.1 ↔ p.1.2 y₁.1.1 y₂.1.1
          rw [← h3, ← h6]
          exact h12
      rcases hseg with ⟨T, hT⟩
      have heq : b₁ = ⟨c, hc1⟩ := wo_seg_iso_eq p.2 hT
      rw [heq]; exact hc2
  refine ⟨fun b y => f b = y, ⟨⟨⟨isFunRel_of_fun f, ?_⟩, ?_⟩, ?_⟩⟩
  · intro b₁ b₂ y h1 h2
    have hfeq : f b₁ = f b₂ := h1.trans h2.symm
    rcases p.2.trichot b₁ b₂ with hlt | heq | hgt
    · have hlt' := (hf_ord b₁ b₂).mp hlt
      rw [hfeq] at hlt'
      rcases hlt' with ⟨c, R, hR⟩
      exact False.elim (wo_no_iso_initSeg (initSubWO p b₂).2 c hR)
    · exact heq
    · have hgt' := (hf_ord b₂ b₁).mp hgt
      rw [hfeq] at hgt'
      rcases hgt' with ⟨c, R, hR⟩
      exact False.elim (wo_no_iso_initSeg (initSubWO p b₂).2 c hR)
  · intro ⟨y, hy⟩
    revert hy
    induction y using Quot.ind with
    | _ q =>
    intro hq
    rcases hq with ⟨b, R, hR⟩
    rcases initSubWO_iso_seg p b with ⟨S, hS⟩
    refine ⟨b, Subtype.ext (Quot.sound ⟨relComp S (fun u v => R v u),
      orderIso_trans hS (orderIso_symm hR)⟩)⟩
  · intro b₁ b₂ y₁ y₂ h1 h2
    subst h1; subst h2
    exact hf_ord b₁ b₂

private lemma hartogs_not_cardLe (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) :
    ¬ CardLe (Hartogs A) A := by
  rintro ⟨R, hR⟩
  have hH := isWellOrder_hartogs hLEM A
  let S : A → Prop := fun a => ∃ α : Hartogs A, R α a
  let rA : A → A → Prop := fun a₁ a₂ => ∃ α₁ α₂, R α₁ a₁ ∧ R α₂ a₂ ∧ hartogsLt α₁ α₂
  let R' : Hartogs A → { a : A // S a } → Prop := fun α x => R α x.1
  have hIso' : IsOrderIso hartogsLt (fun x y : { a : A // S a } => rA x.1 y.1) R' := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro α
      rcases hR.1 α with ⟨a, ha, hau⟩
      exact ⟨⟨a, ⟨α, ha⟩⟩, ha, fun ⟨a', _⟩ ha' => Subtype.ext (hau a' ha')⟩
    · intro α₁ α₂ ⟨a, _⟩ h1 h2
      exact hR.2 α₁ α₂ a h1 h2
    · intro ⟨a, α, ha⟩
      exact ⟨α, ha⟩
    · intro α₁ α₂ ⟨a₁, _⟩ ⟨a₂, _⟩ h1 h2
      constructor
      · intro hlt; exact ⟨α₁, α₂, h1, h2, hlt⟩
      · rintro ⟨β₁, β₂, hb1, hb2, hlt⟩
        have e1 : β₁ = α₁ := hR.2 β₁ α₁ a₁ hb1 h1
        have e2 : β₂ = α₂ := hR.2 β₂ α₂ a₂ hb2 h2
        subst e1; subst e2; exact hlt
  have hWO : IsWellOrder { a : A // S a } (fun x y => rA x.1 y.1) := by
    have hsym := orderIso_symm hIso'
    have hpb := wellOrder_pullback hsym.1.1 hH
    have heq : (fun x y : { a : A // S a } => rA x.1 y.1) =
        (fun x y : { a : A // S a } => ∃ α₁ α₂, R' α₁ x ∧ R' α₂ y ∧ hartogsLt α₁ α₂) := rfl
    rw [heq]; exact hpb
  let p₀ : SubWO A := ⟨⟨S, rA⟩, hWO⟩
  rcases hartogs_initSeg_iso p₀ with ⟨T, hT⟩
  exact wo_no_iso_initSeg hH (Quot.mk _ p₀) (orderIso_trans hIso' hT)

private lemma wo_cardLe_hartogs_sum {W : Type u} {r : W → W → Prop}
    (hW : IsWellOrder W r) (A : Type u) :
    CardLe W (Hartogs (W ⊕ A)) := by
  let emb : W → SubWO (W ⊕ A) := fun w =>
    ⟨⟨fun x => ∃ w', x = Sum.inl w' ∧ r w' w,
      fun x y => ∃ w₁ w₂, x = Sum.inl w₁ ∧ y = Sum.inl w₂ ∧ r w₁ w₂⟩,
     { irrefl := fun ⟨x, w', hx, _⟩ ⟨w₁, w₂, h1, h2, hlt⟩ => by
         subst hx; cases h1; cases h2; exact hW.irrefl w' hlt
       trans := fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ ⟨w₁, w₂, h1, h2, hlt1⟩ ⟨w₂', w₃, h2', h3, hlt2⟩ => by
         subst h1; subst h2; cases h2'; subst h3; exact ⟨w₁, w₃, rfl, rfl, hW.trans w₁ w₂ w₃ hlt1 hlt2⟩
       trichot := fun ⟨x, w₁, hx, _⟩ ⟨y, w₂, hy, _⟩ => by
         subst hx; subst hy
         rcases hW.trichot w₁ w₂ with h | h | h
         · exact Or.inl ⟨w₁, w₂, rfl, rfl, h⟩
         · subst h; exact Or.inr (Or.inl rfl)
         · exact Or.inr (Or.inr ⟨w₂, w₁, rfl, rfl, h⟩)
       wf := by
         refine ⟨fun ⟨x, w', hx, _⟩ => ?_⟩
         have hacc : ∀ w₀ : W, ∀ hw : r w₀ w,
             Acc (fun a b : { x : W ⊕ A // ∃ w', x = Sum.inl w' ∧ r w' w } =>
               ∃ w₁ w₂, a.1 = Sum.inl w₁ ∧ b.1 = Sum.inl w₂ ∧ r w₁ w₂) ⟨Sum.inl w₀, w₀, rfl, hw⟩ := by
           intro w₀
           induction w₀ using hW.wf.induction with
           | _ w₀ ih =>
           intro hw
           refine Acc.intro _ (fun ⟨y, wy, hy, hwy⟩ ⟨w₁, w₂, h1, h2, hlt⟩ => ?_)
           cases h2
           have hy1 : y = Sum.inl w₁ := h1
           have heq : (⟨y, wy, hy, hwy⟩ : { x : W ⊕ A // ∃ w', x = Sum.inl w' ∧ r w' w }) =
               ⟨Sum.inl w₁, w₁, rfl, hW.trans w₁ w₀ w hlt hw⟩ := Subtype.ext hy1
           rw [heq]
           exact ih w₁ hlt (hW.trans w₁ w₀ w hlt hw)
         subst hx
         exact hacc w' ‹_› }⟩
  have hemb_iso : ∀ w : W, ∃ R, IsOrderIso (subRel (emb w)) (segRel r w) R := by
    intro w
    refine ⟨fun x y => x.1 = Sum.inl y.1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro ⟨x, w', hx, hw'⟩
      subst hx
      exact ⟨⟨w', hw'⟩, rfl, fun ⟨w'', _⟩ h => by cases h; rfl⟩
    · intro ⟨x₁, _⟩ ⟨x₂, _⟩ ⟨w', _⟩ h1 h2
      exact Subtype.ext (h1.trans h2.symm)
    · intro ⟨w', hw'⟩
      exact ⟨⟨Sum.inl w', w', rfl, hw'⟩, rfl⟩
    · intro ⟨x₁, _⟩ ⟨x₂, _⟩ ⟨w₁, _⟩ ⟨w₂, _⟩ h1 h2
      subst h1; subst h2
      constructor
      · rintro ⟨a, b, ha, hb, hlt⟩; cases ha; cases hb; exact hlt
      · intro hlt; exact ⟨w₁, w₂, rfl, rfl, hlt⟩
  apply cardLe_of_inj (fun w => Quot.mk (subWOEquiv (A := W ⊕ A)) (emb w))
  intro w₁ w₂ heq
  have hrel : subWOEquiv (emb w₁) (emb w₂) :=
    quot_eq_of_equiv
      (fun _ => ⟨Eq, orderIso_refl _⟩)
      (fun _ _ ⟨R, hR⟩ => ⟨fun y x => R x y, orderIso_symm hR⟩)
      (fun _ _ _ ⟨R1, hR1⟩ ⟨R2, hR2⟩ => ⟨relComp R1 R2, orderIso_trans hR1 hR2⟩)
      heq
  rcases hrel with ⟨R, hR⟩
  rcases hemb_iso w₁ with ⟨R₁, hR₁⟩
  rcases hemb_iso w₂ with ⟨R₂, hR₂⟩
  exact wo_seg_iso_eq hW (orderIso_trans (orderIso_symm hR₁) (orderIso_trans hR hR₂))

/-! ### Section 4: Dual Hartogs (Lindenbaum) Number via Sub-Prewellorderings in Type u -/

private structure IsPreWellOrder (α : Type u) (r : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ a b c, r a b → r b c → r a c
  neg_trans : ∀ a b c, ¬ r a b → ¬ r b c → ¬ r a c
  wf : WellFounded r

private def indiff {α : Type u} (r : α → α → Prop) (a b : α) : Prop :=
  ¬ r a b ∧ ¬ r b a

private def PWOQuot {α : Type u} (r : α → α → Prop) : Type u :=
  Quot (indiff r)

private lemma pwo_congr (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α : Type u} {r : α → α → Prop} (hP : IsPreWellOrder α r)
    {a₁ a₂ b₁ b₂ : α} (ha : indiff r a₁ a₂) (hb : indiff r b₁ b₂) :
    r a₁ b₁ = r a₂ b₂ := by
  apply propext
  constructor
  · intro h1
    have h2 : r a₂ b₁ := dne hLEM (fun hn => hP.neg_trans a₁ a₂ b₁ ha.1 hn h1)
    exact dne hLEM (fun hn => hP.neg_trans a₂ b₂ b₁ hn hb.2 h2)
  · intro h2
    have h1 : r a₁ b₂ := dne hLEM (fun hn => hP.neg_trans a₂ a₁ b₂ ha.2 hn h2)
    exact dne hLEM (fun hn => hP.neg_trans a₁ b₁ b₂ hn hb.1 h1)

private def pwoRel (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α : Type u} {r : α → α → Prop} (hP : IsPreWellOrder α r) :
    PWOQuot r → PWOQuot r → Prop :=
  quotLift₂ r
    (fun a _ _ hb => pwo_congr hLEM hP ⟨hP.irrefl a, hP.irrefl a⟩ hb)
    (fun _ _ b ha => pwo_congr hLEM hP ha ⟨hP.irrefl b, hP.irrefl b⟩)

private lemma isWellOrder_pwoQuot (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {α : Type u} {r : α → α → Prop} (hP : IsPreWellOrder α r) :
    IsWellOrder (PWOQuot r) (pwoRel hLEM hP) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; induction x using Quot.ind with | _ a => exact hP.irrefl a
  · intro x y z
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact hP.trans a b c
  · intro x y
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rcases hLEM (r a b) with h1 | hn1
    · exact Or.inl h1
    · rcases hLEM (r b a) with h2 | hn2
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (Quot.sound ⟨hn1, hn2⟩))
  · refine ⟨fun x => ?_⟩
    have hacc : ∀ a : α, Acc (pwoRel hLEM hP) (Quot.mk _ a) := by
      intro a
      induction a using hP.wf.induction with
      | _ a ih =>
      refine Acc.intro _ (fun y hy => ?_)
      revert hy
      induction y using Quot.ind with | _ b =>
      intro hb
      exact ih b hb
    exact Quot.ind hacc x

private def PreWOSub (A : Type u) : Type u :=
  { p : (A → Prop) × (A → A → Prop) //
      IsPreWellOrder { a : A // p.1 a } (fun x y => p.2 x.1 y.1) }

private def PWOElem {A : Type u} (p : PreWOSub A) : Type u :=
  PWOQuot (fun x y : { a : A // p.1.1 a } => p.1.2 x.1 y.1)

private def pwoSubRel (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} (p : PreWOSub A) :
    PWOElem p → PWOElem p → Prop :=
  pwoRel hLEM p.2

private def preWOSubEquiv (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} (p q : PreWOSub A) : Prop :=
  ∃ R, IsOrderIso (pwoSubRel hLEM p) (pwoSubRel hLEM q) R

private def DualHartogs (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) : Type u :=
  Quot (preWOSubEquiv hLEM (A := A))

private def preWOSubLt (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} (p q : PreWOSub A) : Prop :=
  ∃ b : PWOElem q, ∃ R, IsOrderIso (pwoSubRel hLEM p) (segRel (pwoSubRel hLEM q) b) R

private lemma preWOSubLt_congr (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {A : Type u} {p₁ p₂ q₁ q₂ : PreWOSub A}
    (hp : preWOSubEquiv hLEM p₁ p₂) (hq : preWOSubEquiv hLEM q₁ q₂) :
    preWOSubLt hLEM p₁ q₁ = preWOSubLt hLEM p₂ q₂ := by
  apply propext
  constructor
  · rintro ⟨b₁, R, hR⟩
    rcases hp with ⟨Rp, hRp⟩
    rcases hq with ⟨Rq, hRq⟩
    rcases hRq.1.1.1 b₁ with ⟨b₂, hb, _⟩
    rcases orderIso_restrict_seg hRq hb with ⟨S, hS⟩
    exact ⟨b₂, relComp (relComp (fun x y => Rp y x) R) S,
      orderIso_trans (orderIso_trans (orderIso_symm hRp) hR) hS⟩
  · rintro ⟨b₂, R, hR⟩
    rcases hp with ⟨Rp, hRp⟩
    rcases hq with ⟨Rq, hRq⟩
    have hRq' := orderIso_symm hRq
    rcases hRq'.1.1.1 b₂ with ⟨b₁, hb, _⟩
    rcases orderIso_restrict_seg hRq' hb with ⟨S, hS⟩
    exact ⟨b₁, relComp (relComp Rp R) S,
      orderIso_trans (orderIso_trans hRp hR) hS⟩

private def dualHartogsLt (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} :
    DualHartogs hLEM A → DualHartogs hLEM A → Prop :=
  quotLift₂ (preWOSubLt hLEM)
    (fun _ _ _ hq => preWOSubLt_congr hLEM ⟨Eq, orderIso_refl _⟩ hq)
    (fun _ _ _ hp => preWOSubLt_congr hLEM hp ⟨Eq, orderIso_refl _⟩)

private def initPreWOSub (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} (p : PreWOSub A)
    (b : PWOElem p) : PreWOSub A :=
  ⟨⟨fun a => ∃ ha : p.1.1 a, pwoSubRel hLEM p (Quot.mk _ ⟨a, ha⟩) b, p.1.2⟩,
   { irrefl := fun x => p.2.irrefl ⟨x.1, x.2.1⟩
     trans := fun x y z => p.2.trans ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩
     neg_trans := fun x y z => p.2.neg_trans ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩
     wf := InvImage.wf (fun x : { a : A // ∃ ha : p.1.1 a, pwoSubRel hLEM p (Quot.mk _ ⟨a, ha⟩) b } =>
       (⟨x.1, x.2.1⟩ : { a : A // p.1.1 a })) p.2.wf }⟩

private lemma initPreWOSub_iso_seg (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u}
    (p : PreWOSub A) (b : PWOElem p) :
    ∃ R, IsOrderIso (pwoSubRel hLEM (initPreWOSub hLEM p b))
      (segRel (pwoSubRel hLEM p) b) R := by
  let f : PWOElem (initPreWOSub hLEM p b) → InitSeg (pwoSubRel hLEM p) b :=
    Quot.lift (fun x => ⟨Quot.mk _ ⟨x.1, x.2.1⟩, x.2.2⟩) (fun x y hxy => by
      exact Subtype.ext (Quot.sound hxy))
  have hf_ord : ∀ x y : PWOElem (initPreWOSub hLEM p b),
      pwoSubRel hLEM (initPreWOSub hLEM p b) x y ↔
      segRel (pwoSubRel hLEM p) b (f x) (f y) := by
    intro x y
    induction x using Quot.ind with | _ _ =>
    induction y using Quot.ind with | _ _ =>
    exact Iff.rfl
  have hWO_init := isWellOrder_pwoQuot hLEM (initPreWOSub hLEM p b).2
  have hWO_seg := isWellOrder_initSeg (isWellOrder_pwoQuot hLEM p.2) b
  refine ⟨fun x y => f x = y, ⟨⟨⟨isFunRel_of_fun f, ?_⟩, ?_⟩, ?_⟩⟩
  · intro x₁ x₂ y h1 h2
    have hfeq : f x₁ = f x₂ := h1.trans h2.symm
    rcases hWO_init.trichot x₁ x₂ with hlt | heq | hgt
    · have h := (hf_ord x₁ x₂).mp hlt
      rw [hfeq] at h
      exact False.elim (hWO_seg.irrefl (f x₂) h)
    · exact heq
    · have h := (hf_ord x₂ x₁).mp hgt
      rw [hfeq] at h
      exact False.elim (hWO_seg.irrefl (f x₂) h)
  · intro ⟨y, hy⟩
    revert hy
    induction y using Quot.ind with | _ u =>
    rcases u with ⟨a, ha⟩
    intro hya
    exact ⟨Quot.mk _ ⟨a, ha, hya⟩, rfl⟩
  · intro x₁ x₂ y₁ y₂ h1 h2
    subst h1; subst h2
    exact hf_ord x₁ x₂

private lemma isWellOrder_dualHartogs (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) :
    IsWellOrder (DualHartogs hLEM A) (dualHartogsLt hLEM) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ p =>
    rintro ⟨b, R, hR⟩
    exact wo_no_iso_initSeg (isWellOrder_pwoQuot hLEM p.2) b hR
  · intro x y z
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    induction z using Quot.ind with
    | _ s =>
    intro hpq hqs
    have hWs := isWellOrder_pwoQuot hLEM s.2
    rcases hpq with ⟨b₁, R₁, hR₁⟩
    rcases hqs with ⟨b₂, R₂, hR₂⟩
    rcases hR₂.1.1.1 b₁ with ⟨⟨c, hc⟩, hbc, _⟩
    rcases orderIso_restrict_seg hR₂ hbc with ⟨S, hS⟩
    refine ⟨c, fun u v => ∃ w : InitSeg (pwoSubRel hLEM q) b₁, R₁ u w ∧
      S w ⟨⟨v.1, hWs.trans v.1 c b₂ v.2 hc⟩, v.2⟩,
      ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro u
      rcases hR₁.1.1.1 u with ⟨w, huw, hwu⟩
      rcases hS.1.1.1 w with ⟨⟨⟨v, _⟩, hv2⟩, hws, hsu⟩
      refine ⟨⟨v, hv2⟩, ⟨w, huw, hws⟩, ?_⟩
      intro ⟨v', hv'2⟩ ⟨w', huw', hws'⟩
      have hw : w' = w := hwu w' huw'
      subst hw
      have hv := hsu ⟨⟨v', hWs.trans v' c b₂ hv'2 hc⟩, hv'2⟩ hws'
      exact Subtype.ext (congrArg (fun z => z.1.1) hv)
    · intro u₁ u₂ ⟨v, hv2⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
      have hw : w₁ = w₂ := hS.1.1.2 w₁ w₂ ⟨⟨v, hWs.trans v c b₂ hv2 hc⟩, hv2⟩ h2 h4
      subst hw
      exact hR₁.1.1.2 u₁ u₂ w₁ h1 h3
    · intro ⟨v, hv2⟩
      rcases hS.1.2 ⟨⟨v, hWs.trans v c b₂ hv2 hc⟩, hv2⟩ with ⟨w, hws⟩
      rcases hR₁.1.2 w with ⟨u, huw⟩
      exact ⟨u, w, huw, hws⟩
    · intro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
      exact (hR₁.2 u₁ u₂ w₁ w₂ h1 h3).trans
        (hS.2 w₁ w₂ ⟨⟨v₁, hWs.trans v₁ c b₂ hv₁ hc⟩, hv₁⟩
          ⟨⟨v₂, hWs.trans v₂ c b₂ hv₂ hc⟩, hv₂⟩ h2 h4)
  · intro x y
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    rcases wo_comparable hLEM (isWellOrder_pwoQuot hLEM p.2) (isWellOrder_pwoQuot hLEM q.2) with
      ⟨R, hR⟩ | ⟨b, R, hR⟩ | ⟨a, R, hR⟩
    · exact Or.inr (Or.inl (Quot.sound ⟨R, hR⟩))
    · exact Or.inl ⟨b, R, hR⟩
    · exact Or.inr (Or.inr ⟨a, fun x y => R y x, orderIso_symm hR⟩)
  · refine ⟨fun x => ?_⟩
    induction x using Quot.ind with
    | _ p =>
    have hWp := isWellOrder_pwoQuot hLEM p.2
    have hseg : ∀ b : PWOElem p, ∀ q : PreWOSub A,
        (∃ R, IsOrderIso (pwoSubRel hLEM q) (segRel (pwoSubRel hLEM p) b) R) →
        Acc (dualHartogsLt hLEM) (Quot.mk _ q) := by
      intro b
      induction b using hWp.wf.induction with
      | _ b ih =>
      intro q ⟨R, hR⟩
      refine Acc.intro _ (fun y hy => ?_)
      revert hy
      induction y using Quot.ind with | _ s =>
      intro hs
      rcases hs with ⟨c, S, hS⟩
      rcases hR.1.1.1 c with ⟨⟨b', hb'⟩, hcb', _⟩
      rcases orderIso_restrict_seg hR hcb' with ⟨T, hT⟩
      refine ih b' hb' s ⟨fun u v => ∃ w : InitSeg (pwoSubRel hLEM q) c, S u w ∧
        T w ⟨⟨v.1, hWp.trans v.1 b' b v.2 hb'⟩, v.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro u
        rcases hS.1.1.1 u with ⟨w, huw, hwu⟩
        rcases hT.1.1.1 w with ⟨⟨⟨v, _⟩, hv2⟩, hwt, htu⟩
        refine ⟨⟨v, hv2⟩, ⟨w, huw, hwt⟩, ?_⟩
        intro ⟨v', hv'2⟩ ⟨w', huw', hwt'⟩
        have hw : w' = w := hwu w' huw'
        cases hw
        have hv := htu ⟨⟨v', hWp.trans v' b' b hv'2 hb'⟩, hv'2⟩ hwt'
        exact Subtype.ext (congrArg (fun z => z.1.1) hv)
      · intro u₁ u₂ ⟨v, hv2⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
        have hw : w₁ = w₂ := hT.1.1.2 w₁ w₂ ⟨⟨v, hWp.trans v b' b hv2 hb'⟩, hv2⟩ h2 h4
        subst hw
        exact hS.1.1.2 u₁ u₂ w₁ h1 h3
      · intro ⟨v, hv2⟩
        rcases hT.1.2 ⟨⟨v, hWp.trans v b' b hv2 hb'⟩, hv2⟩ with ⟨w, hwt⟩
        rcases hS.1.2 w with ⟨u, huw⟩
        exact ⟨u, w, huw, hwt⟩
      · intro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
        exact (hS.2 u₁ u₂ w₁ w₂ h1 h3).trans
          (hT.2 w₁ w₂ ⟨⟨v₁, hWp.trans v₁ b' b hv₁ hb'⟩, hv₁⟩
            ⟨⟨v₂, hWp.trans v₂ b' b hv₂ hb'⟩, hv₂⟩ h2 h4)
    refine Acc.intro _ (fun y hy => ?_)
    revert hy
    induction y using Quot.ind with | _ q =>
    rintro ⟨b, R, hR⟩
    exact hseg b q ⟨R, hR⟩

private lemma dualHartogs_initSeg_iso (hLEM : ∀ P : Prop, P ∨ ¬ P) {A : Type u} (p : PreWOSub A) :
    ∃ R, IsOrderIso (pwoSubRel hLEM p) (segRel (dualHartogsLt hLEM) (Quot.mk _ p)) R := by
  have hWp := isWellOrder_pwoQuot hLEM p.2
  let f : PWOElem p → InitSeg (dualHartogsLt hLEM (A := A)) (Quot.mk _ p) :=
    fun b => ⟨Quot.mk _ (initPreWOSub hLEM p b), ⟨b, initPreWOSub_iso_seg hLEM p b⟩⟩
  have hf_ord : ∀ b₁ b₂ : PWOElem p, pwoSubRel hLEM p b₁ b₂ ↔ dualHartogsLt hLEM (f b₁).1 (f b₂).1 := by
    intro b₁ b₂
    constructor
    · intro hlt
      rcases initPreWOSub_iso_seg hLEM p b₁ with ⟨S₁, hS₁⟩
      rcases initPreWOSub_iso_seg hLEM p b₂ with ⟨S₂, hS₂⟩
      rcases hS₂.1.2 ⟨b₁, hlt⟩ with ⟨c, hc⟩
      rcases orderIso_restrict_seg hS₂ hc with ⟨T, hT⟩
      refine ⟨c, fun u v => ∃ w : InitSeg (pwoSubRel hLEM p) b₁, S₁ u w ∧
        T v ⟨⟨w.1, hWp.trans w.1 b₁ b₂ w.2 hlt⟩, w.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro u
        rcases hS₁.1.1.1 u with ⟨w, huw, hwu⟩
        rcases hT.1.2 ⟨⟨w.1, hWp.trans w.1 b₁ b₂ w.2 hlt⟩, w.2⟩ with ⟨v, hvt⟩
        refine ⟨v, ⟨w, huw, hvt⟩, ?_⟩
        intro v' ⟨w', huw', hvt'⟩
        have hw : w' = w := hwu w' huw'
        cases hw
        exact hT.1.1.2 v' v ⟨⟨w.1, hWp.trans w.1 b₁ b₂ w.2 hlt⟩, w.2⟩ hvt' hvt
      · intro u₁ u₂ v ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
        rcases hT.1.1.1 v with ⟨t, _, htu⟩
        have ht1 := htu ⟨⟨w₁.1, hWp.trans w₁.1 b₁ b₂ w₁.2 hlt⟩, w₁.2⟩ h2
        have ht2 := htu ⟨⟨w₂.1, hWp.trans w₂.1 b₁ b₂ w₂.2 hlt⟩, w₂.2⟩ h4
        have hw : w₁ = w₂ := Subtype.ext (congrArg (fun z => z.1.1) (ht1.trans ht2.symm))
        subst hw
        exact hS₁.1.1.2 u₁ u₂ w₁ h1 h3
      · intro v
        rcases hT.1.1.1 v with ⟨⟨⟨w, _⟩, hw2⟩, hvt, _⟩
        rcases hS₁.1.2 ⟨w, hw2⟩ with ⟨u, huw⟩
        exact ⟨u, ⟨w, hw2⟩, huw, hvt⟩
      · intro u₁ u₂ v₁ v₂ ⟨w₁, h1, h2⟩ ⟨w₂, h3, h4⟩
        exact (hS₁.2 u₁ u₂ w₁ w₂ h1 h3).trans
          (hT.2 v₁ v₂ ⟨⟨w₁.1, hWp.trans w₁.1 b₁ b₂ w₁.2 hlt⟩, w₁.2⟩
            ⟨⟨w₂.1, hWp.trans w₂.1 b₁ b₂ w₂.2 hlt⟩, w₂.2⟩ h2 h4).symm
    · intro hlt
      rcases hlt with ⟨c, R, hR⟩
      rcases initPreWOSub_iso_seg hLEM p b₁ with ⟨S₁, hS₁⟩
      rcases initPreWOSub_iso_seg hLEM p b₂ with ⟨S₂, hS₂⟩
      rcases hS₂.1.1.1 c with ⟨⟨b', hb'⟩, hcb', _⟩
      rcases orderIso_restrict_seg hS₂ hcb' with ⟨T, hT⟩
      have hseg : ∃ U, IsOrderIso (segRel (pwoSubRel hLEM p) b₁) (segRel (pwoSubRel hLEM p) b') U := by
        refine ⟨fun x y => ∃ u, S₁ u x ∧ ∃ w, R u w ∧
          T w ⟨⟨y.1, hWp.trans y.1 b' b₂ y.2 hb'⟩, y.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · intro x
          rcases hS₁.1.2 x with ⟨u, hux⟩
          rcases hR.1.1.1 u with ⟨w, huw, hwu⟩
          rcases hT.1.1.1 w with ⟨⟨⟨y, _⟩, hy2⟩, hwt, htu⟩
          refine ⟨⟨y, hy2⟩, ⟨u, hux, w, huw, hwt⟩, ?_⟩
          intro ⟨y', hy'2⟩ ⟨u', hu'x, w', hu'w', hwt'⟩
          have hu : u' = u := hS₁.1.1.2 u' u x hu'x hux
          subst hu
          have hw : w' = w := hwu w' hu'w'
          subst hw
          have hy := htu ⟨⟨y', hWp.trans y' b' b₂ hy'2 hb'⟩, hy'2⟩ hwt'
          exact Subtype.ext (congrArg (fun z => z.1.1) hy)
        · intro x₁ x₂ ⟨y, hy2⟩ ⟨u₁, h1, w₁, h2, h3⟩ ⟨u₂, h4, w₂, h5, h6⟩
          have hw : w₁ = w₂ := hT.1.1.2 w₁ w₂ ⟨⟨y, hWp.trans y b' b₂ hy2 hb'⟩, hy2⟩ h3 h6
          subst hw
          have hu : u₁ = u₂ := hR.1.1.2 u₁ u₂ w₁ h2 h5
          subst hu
          rcases hS₁.1.1.1 u₁ with ⟨x, _, hxu⟩
          exact (hxu x₁ h1).trans (hxu x₂ h4).symm
        · intro ⟨y, hy2⟩
          rcases hT.1.2 ⟨⟨y, hWp.trans y b' b₂ hy2 hb'⟩, hy2⟩ with ⟨w, hwt⟩
          rcases hR.1.2 w with ⟨u, huw⟩
          rcases hS₁.1.1.1 u with ⟨x, hux, _⟩
          exact ⟨x, u, hux, w, huw, hwt⟩
        · intro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ⟨u₁, h1, w₁, h2, h3⟩ ⟨u₂, h4, w₂, h5, h6⟩
          exact (hS₁.2 u₁ u₂ x₁ x₂ h1 h4).symm.trans
            ((hR.2 u₁ u₂ w₁ w₂ h2 h5).trans
              (hT.2 w₁ w₂ ⟨⟨y₁, hWp.trans y₁ b' b₂ hy₁ hb'⟩, hy₁⟩
                ⟨⟨y₂, hWp.trans y₂ b' b₂ hy₂ hb'⟩, hy₂⟩ h3 h6))
      rcases hseg with ⟨U, hU⟩
      have heq : b₁ = b' := wo_seg_iso_eq hWp hU
      rw [heq]; exact hb'
  have hWD := isWellOrder_dualHartogs hLEM A
  refine ⟨fun b y => f b = y, ⟨⟨⟨isFunRel_of_fun f, ?_⟩, ?_⟩, ?_⟩⟩
  · intro b₁ b₂ y h1 h2
    have hfeq : f b₁ = f b₂ := h1.trans h2.symm
    rcases hWp.trichot b₁ b₂ with hlt | heq | hgt
    · have hlt' := (hf_ord b₁ b₂).mp hlt
      rw [hfeq] at hlt'
      exact False.elim (hWD.irrefl (f b₂).1 hlt')
    · exact heq
    · have hgt' := (hf_ord b₂ b₁).mp hgt
      rw [hfeq] at hgt'
      exact False.elim (hWD.irrefl (f b₂).1 hgt')
  · intro ⟨y, hy⟩
    revert hy
    induction y using Quot.ind with
    | _ q =>
    intro hq
    rcases hq with ⟨b, R, hR⟩
    rcases initPreWOSub_iso_seg hLEM p b with ⟨S, hS⟩
    refine ⟨b, Subtype.ext (Quot.sound ⟨relComp S (fun u v => R v u),
      orderIso_trans hS (orderIso_symm hR)⟩)⟩
  · intro b₁ b₂ y₁ y₂ h1 h2
    subst h1; subst h2
    exact hf_ord b₁ b₂

private def dualHartogs_nonempty (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) :
    DualHartogs hLEM A :=
  Quot.mk _ ⟨⟨fun _ => False, fun _ _ => False⟩,
    { irrefl := fun ⟨_, h⟩ => False.elim h
      trans := fun ⟨_, h⟩ _ _ => False.elim h
      neg_trans := fun ⟨_, h⟩ _ _ => False.elim h
      wf := ⟨fun ⟨_, h⟩ => False.elim h⟩ }⟩

private lemma dualHartogs_not_dualCardLe (hLEM : ∀ P : Prop, P ∨ ¬ P) (A : Type u) :
    ¬ DualCardLe (DualHartogs hLEM A) A := by
  rintro (hEmpty | ⟨Q, hQ⟩)
  · exact hEmpty (dualHartogs_nonempty hLEM A)
  · have hD := isWellOrder_dualHartogs hLEM A
    let rA : A → A → Prop := fun a₁ a₂ =>
      ∃ α₁ α₂, Q a₁ α₁ ∧ Q a₂ α₂ ∧ dualHartogsLt hLEM α₁ α₂
    have hPWO : IsPreWellOrder { a : A // True } (fun x y => rA x.1 y.1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ⟨a, _⟩ ⟨α₁, α₂, h1, h2, hlt⟩
        rcases hQ.1 a with ⟨α, _, hαu⟩
        have e1 := hαu α₁ h1
        have e2 := hαu α₂ h2
        rw [e1, e2] at hlt
        exact hD.irrefl α hlt
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨a₃, _⟩ ⟨α₁, α₂, h1, h2, hlt1⟩ ⟨α₂', α₃, h2', h3, hlt2⟩
        rcases hQ.1 a₂ with ⟨α, _, hαu⟩
        have e1 := hαu α₂ h2
        have e2 := hαu α₂' h2'
        rw [e1] at hlt1; rw [e2] at hlt2
        exact ⟨α₁, α₃, h1, h3, hD.trans α₁ α α₃ hlt1 hlt2⟩
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ ⟨a₃, _⟩ hn12 hn23 ⟨α₁, α₃, h1, h3, hlt13⟩
        rcases hQ.1 a₂ with ⟨α₂, h2, _⟩
        rcases hD.trichot α₁ α₂ with hlt | heq | hgt
        · exact hn12 ⟨α₁, α₂, h1, h2, hlt⟩
        · subst heq; exact hn23 ⟨α₁, α₃, h2, h3, hlt13⟩
        · exact hn23 ⟨α₂, α₃, h2, h3, hD.trans α₂ α₁ α₃ hgt hlt13⟩
      · refine ⟨fun ⟨a, _⟩ => ?_⟩
        rcases hQ.1 a with ⟨α, ha, _⟩
        have hacc : ∀ α : DualHartogs hLEM A, ∀ a : A, Q a α →
            Acc (fun x y : { a : A // True } => rA x.1 y.1) ⟨a, trivial⟩ := by
          intro α0
          induction α0 using hD.wf.induction with
          | _ α ih =>
          intro a ha
          refine Acc.intro _ (fun ⟨a', _⟩ ⟨α₁, α₂, h1, h2, hlt⟩ => ?_)
          rcases hQ.1 a with ⟨α', _, hαu⟩
          have e2 : α₂ = α := (hαu α₂ h2).trans (hαu α ha).symm
          subst e2
          exact ih α₁ hlt a' h1
        exact hacc α a ha
    let p₀ : PreWOSub A := ⟨⟨fun _ => True, rA⟩, hPWO⟩
    let R' : DualHartogs hLEM A → PWOElem p₀ → Prop :=
      fun α x => ∃ a : A, Q a α ∧ x = Quot.mk _ ⟨a, trivial⟩
    have hIso' : IsOrderIso (dualHartogsLt hLEM) (pwoSubRel hLEM p₀) R' := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro α
        rcases hQ.2 α with ⟨a, ha⟩
        refine ⟨Quot.mk _ ⟨a, trivial⟩, ⟨a, ha, rfl⟩, ?_⟩
        intro x ⟨a', ha', hx⟩
        subst hx
        apply Quot.sound
        constructor
        · rintro ⟨α₁, α₂, h1, h2, hlt⟩
          rcases hQ.1 a' with ⟨_, _, hu1⟩
          rcases hQ.1 a with ⟨_, _, hu2⟩
          have e1 : α₁ = α := (hu1 α₁ h1).trans (hu1 α ha').symm
          have e2 : α₂ = α := (hu2 α₂ h2).trans (hu2 α ha).symm
          rw [e1, e2] at hlt; exact hD.irrefl α hlt
        · rintro ⟨α₁, α₂, h1, h2, hlt⟩
          rcases hQ.1 a with ⟨_, _, hu1⟩
          rcases hQ.1 a' with ⟨_, _, hu2⟩
          have e1 : α₁ = α := (hu1 α₁ h1).trans (hu1 α ha).symm
          have e2 : α₂ = α := (hu2 α₂ h2).trans (hu2 α ha').symm
          rw [e1, e2] at hlt; exact hD.irrefl α hlt
      · rintro α₁ α₂ x ⟨a₁, h1, hx1⟩ ⟨a₂, h2, hx2⟩
        have hq : Quot.mk (indiff (fun u v : { a : A // True } => rA u.1 v.1)) ⟨a₁, trivial⟩ =
            Quot.mk _ ⟨a₂, trivial⟩ := hx1.symm.trans hx2
        rcases hD.trichot α₁ α₂ with hlt | heq | hgt
        · have hlt' : pwoSubRel hLEM p₀ (Quot.mk _ ⟨a₁, trivial⟩) (Quot.mk _ ⟨a₂, trivial⟩) :=
            ⟨α₁, α₂, h1, h2, hlt⟩
          rw [hq] at hlt'
          exact False.elim ((isWellOrder_pwoQuot hLEM p₀.2).irrefl _ hlt')
        · exact heq
        · have hgt' : pwoSubRel hLEM p₀ (Quot.mk _ ⟨a₂, trivial⟩) (Quot.mk _ ⟨a₁, trivial⟩) :=
            ⟨α₂, α₁, h2, h1, hgt⟩
          rw [hq] at hgt'
          exact False.elim ((isWellOrder_pwoQuot hLEM p₀.2).irrefl _ hgt')
      · intro x
        induction x using Quot.ind with | _ u =>
        rcases u with ⟨a, _⟩
        rcases hQ.1 a with ⟨α, ha, _⟩
        exact ⟨α, a, ha, rfl⟩
      · intro α₁ α₂ x₁ x₂ ⟨a₁, h1, hx1⟩ ⟨a₂, h2, hx2⟩
        subst hx1; subst hx2
        constructor
        · intro hlt; exact ⟨α₁, α₂, h1, h2, hlt⟩
        · rintro ⟨β₁, β₂, hb1, hb2, hlt⟩
          rcases hQ.1 a₁ with ⟨_, _, hu1⟩
          rcases hQ.1 a₂ with ⟨_, _, hu2⟩
          have e1 : β₁ = α₁ := (hu1 β₁ hb1).trans (hu1 α₁ h1).symm
          have e2 : β₂ = α₂ := (hu2 β₂ hb2).trans (hu2 α₂ h2).symm
          subst e1; subst e2; exact hlt
    rcases dualHartogs_initSeg_iso hLEM p₀ with ⟨T, hT⟩
    exact wo_no_iso_initSeg hD (Quot.mk _ p₀) (orderIso_trans hIso' hT)

private lemma wo_cardLe_dualHartogs_sum (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {W : Type u} {r : W → W → Prop} (hW : IsWellOrder W r) (A : Type u) :
    CardLe W (DualHartogs hLEM (W ⊕ A)) := by
  let emb : W → PreWOSub (W ⊕ A) := fun w =>
    ⟨⟨fun x => ∃ w', x = Sum.inl w' ∧ r w' w,
      fun x y => ∃ w₁ w₂, x = Sum.inl w₁ ∧ y = Sum.inl w₂ ∧ r w₁ w₂⟩,
     { irrefl := fun ⟨x, w', hx, _⟩ ⟨w₁, w₂, h1, h2, hlt⟩ => by
         subst hx; cases h1; cases h2; exact hW.irrefl w' hlt
       trans := fun ⟨x, _⟩ ⟨y, _⟩ ⟨z, _⟩ ⟨w₁, w₂, h1, h2, hlt1⟩ ⟨w₂', w₃, h2', h3, hlt2⟩ => by
         subst h1; subst h2; cases h2'; subst h3; exact ⟨w₁, w₃, rfl, rfl, hW.trans w₁ w₂ w₃ hlt1 hlt2⟩
       neg_trans := fun ⟨x, w₁, hx, _⟩ ⟨y, w₂, hy, _⟩ ⟨z, w₃, hz, _⟩ hn12 hn23 ⟨a, b, ha, hb, hlt⟩ => by
         subst hx; subst hy; subst hz; cases ha; cases hb
         rcases hW.trichot w₁ w₂ with h1 | heq | h2
         · exact hn12 ⟨w₁, w₂, rfl, rfl, h1⟩
         · subst heq; exact hn23 ⟨w₁, w₃, rfl, rfl, hlt⟩
         · exact hn23 ⟨w₂, w₃, rfl, rfl, hW.trans w₂ w₁ w₃ h2 hlt⟩
       wf := by
         refine ⟨fun ⟨x, w', hx, _⟩ => ?_⟩
         have hacc : ∀ w₀ : W, ∀ hw : r w₀ w,
             Acc (fun a b : { x : W ⊕ A // ∃ w', x = Sum.inl w' ∧ r w' w } =>
               ∃ w₁ w₂, a.1 = Sum.inl w₁ ∧ b.1 = Sum.inl w₂ ∧ r w₁ w₂) ⟨Sum.inl w₀, w₀, rfl, hw⟩ := by
           intro w₀
           induction w₀ using hW.wf.induction with
           | _ w₀ ih =>
           intro hw
           refine Acc.intro _ (fun ⟨y, wy, hy, hwy⟩ ⟨w₁, w₂, h1, h2, hlt⟩ => ?_)
           cases h2
           have hy1 : y = Sum.inl w₁ := h1
           have heq : (⟨y, wy, hy, hwy⟩ : { x : W ⊕ A // ∃ w', x = Sum.inl w' ∧ r w' w }) =
               ⟨Sum.inl w₁, w₁, rfl, hW.trans w₁ w₀ w hlt hw⟩ := Subtype.ext hy1
           rw [heq]
           exact ih w₁ hlt (hW.trans w₁ w₀ w hlt hw)
         subst hx
         exact hacc w' ‹_› }⟩
  have hemb_iso : ∀ w : W, ∃ R, IsOrderIso (pwoSubRel hLEM (emb w)) (segRel r w) R := by
    intro w
    refine ⟨fun x y => x = Quot.mk _ ⟨Sum.inl y.1, y.1, rfl, y.2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · intro x
      induction x using Quot.ind with | _ u =>
      rcases u with ⟨a, w', ha, hw'⟩
      subst ha
      refine ⟨⟨w', hw'⟩, rfl, fun ⟨w'', hw''⟩ h => ?_⟩
      rcases hW.trichot w'' w' with hlt | heq | hgt
      · have hlt' : pwoSubRel hLEM (emb w) (Quot.mk _ ⟨Sum.inl w'', w'', rfl, hw''⟩)
            (Quot.mk _ ⟨Sum.inl w', w', rfl, hw'⟩) := ⟨w'', w', rfl, rfl, hlt⟩
        rw [← h] at hlt'
        exact False.elim ((isWellOrder_pwoQuot hLEM (emb w).2).irrefl _ hlt')
      · exact Subtype.ext heq
      · have hgt' : pwoSubRel hLEM (emb w) (Quot.mk _ ⟨Sum.inl w', w', rfl, hw'⟩)
            (Quot.mk _ ⟨Sum.inl w'', w'', rfl, hw''⟩) := ⟨w', w'', rfl, rfl, hgt⟩
        rw [← h] at hgt'
        exact False.elim ((isWellOrder_pwoQuot hLEM (emb w).2).irrefl _ hgt')
    · intro x₁ x₂ y h1 h2
      exact h1.trans h2.symm
    · intro ⟨w', hw'⟩
      exact ⟨Quot.mk _ ⟨Sum.inl w', w', rfl, hw'⟩, rfl⟩
    · intro x₁ x₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h1 h2
      subst h1; subst h2
      constructor
      · rintro ⟨a, b, ha, hb, hlt⟩; cases ha; cases hb; exact hlt
      · intro hlt; exact ⟨w₁, w₂, rfl, rfl, hlt⟩
  apply cardLe_of_inj (fun w => Quot.mk (preWOSubEquiv hLEM (A := W ⊕ A)) (emb w))
  intro w₁ w₂ heq
  have hrel : preWOSubEquiv hLEM (emb w₁) (emb w₂) :=
    quot_eq_of_equiv
      (fun _ => ⟨Eq, orderIso_refl _⟩)
      (fun _ _ ⟨R, hR⟩ => ⟨fun y x => R x y, orderIso_symm hR⟩)
      (fun _ _ _ ⟨R1, hR1⟩ ⟨R2, hR2⟩ => ⟨relComp R1 R2, orderIso_trans hR1 hR2⟩)
      heq
  rcases hrel with ⟨R, hR⟩
  rcases hemb_iso w₁ with ⟨R₁, hR₁⟩
  rcases hemb_iso w₂ with ⟨R₂, hR₂⟩
  exact wo_seg_iso_eq hW (orderIso_trans (orderIso_symm hR₁) (orderIso_trans hR hR₂))

/-! ### Section 5: Cantor Diagonal Injections & Main Theorems -/

private lemma cantor_diag_inj {X B Z : Type u}
    (h : CardLe (X × (Z → Prop)) (B ⊕ Z)) : CardLe X B := by
  rcases h with ⟨R, hR⟩
  let D : X → Z → Prop := fun x z => ∃ S : Z → Prop, R (x, S) (Sum.inr z) ∧ ¬ S z
  refine ⟨fun x b => R (x, D x) (Sum.inl b), ⟨?_, ?_⟩⟩
  · intro x
    rcases hR.1 (x, D x) with ⟨y, hxy, hyu⟩
    cases y with
    | inl b =>
        refine ⟨b, hxy, fun b' hb' => ?_⟩
        have heq := hyu (Sum.inl b') hb'
        cases heq; rfl
    | inr z =>
        exfalso
        have hiff : D x z ↔ ¬ D x z := by
          constructor
          · intro ⟨S, hS, hnSz⟩
            have heq := hR.2 (x, S) (x, D x) (Sum.inr z) hS hxy
            cases heq
            exact hnSz
          · intro hnDz
            exact ⟨D x, hxy, hnDz⟩
        have hn : ¬ D x z := fun hDz => hiff.mp hDz hDz
        exact hn (hiff.mpr hn)
  · intro x₁ x₂ b h1 h2
    have heq := hR.2 (x₁, D x₁) (x₂, D x₂) (Sum.inl b) h1 h2
    cases heq
    rfl

private lemma dual_cantor_diag_inj (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {X B Z : Type u} {rB : B → B → Prop} (hB : IsWellOrder B rB)
    (h : DualCardLe (X × (Z → Prop)) (B ⊕ Z)) : CardLe X B := by
  rcases h with hEmpty | ⟨Q, hQ⟩
  · refine ⟨fun x _ => False.elim (hEmpty (x, fun _ => False)), ⟨?_, ?_⟩⟩
    · intro x; exact False.elim (hEmpty (x, fun _ => False))
    · intro x; exact False.elim (hEmpty (x, fun _ => False))
  · let D : X → Z → Prop := fun x z =>
      ∃ S : Z → Prop, Q (Sum.inr z) (x, S) ∧ ¬ S z
    let H : X → B → Prop := fun x b =>
      Q (Sum.inl b) (x, D x) ∧ ∀ b' : B, Q (Sum.inl b') (x, D x) → b = b' ∨ rB b b'
    refine ⟨H, ⟨?_, ?_⟩⟩
    · intro x
      have hne : ∃ b : B, Q (Sum.inl b) (x, D x) := by
        rcases hQ.2 (x, D x) with ⟨u, hu⟩
        cases u with
        | inl b => exact ⟨b, hu⟩
        | inr z =>
            exfalso
            have hiff : D x z ↔ ¬ D x z := by
              constructor
              · intro ⟨S, hS, hnSz⟩
                rcases hQ.1 (Sum.inr z) with ⟨p, _, hpu⟩
                have heq : (x, S) = (x, D x) := (hpu (x, S) hS).trans (hpu (x, D x) hu).symm
                cases heq
                exact hnSz
              · intro hnDz
                exact ⟨D x, hu, hnDz⟩
            have hn : ¬ D x z := fun hDz => hiff.mp hDz hDz
            exact hn (hiff.mpr hn)
      rcases wo_exists_min hLEM hB (fun b => Q (Sum.inl b) (x, D x)) hne with ⟨b, hb, hmin⟩
      refine ⟨b, ⟨hb, hmin⟩, fun b' ⟨hb', hmin'⟩ => ?_⟩
      rcases hmin b' hb' with heq | hlt
      · exact heq.symm
      · rcases hmin' b hb with heq | hgt
        · exact heq
        · exact False.elim (hB.irrefl b (hB.trans b b' b hlt hgt))
    · intro x₁ x₂ b ⟨h1, _⟩ ⟨h2, _⟩
      rcases hQ.1 (Sum.inl b) with ⟨p, _, hpu⟩
      have heq : (x₁, D x₁) = (x₂, D x₂) := (hpu (x₁, D x₁) h1).trans (hpu (x₂, D x₂) h2).symm
      cases heq
      rfl

private def iterZ (X : Type u) : Nat → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => iterZ X k ⊕ (X × (iterZ X k → Prop))

private lemma iterZ_le_succ (X : Type u) (k : Nat) : CardLe (iterZ X k) (iterZ X (k + 1)) :=
  cardLe_of_inj Sum.inl (fun _ _ h => by cases h; rfl)

private lemma iterZ_mono (X : Type u) {i j : Nat} (hij : i ≤ j) :
    CardLe (iterZ X i) (iterZ X j) := by
  induction hij with
  | refl => exact cardLe_refl _
  | @step m _ ih => exact cardLe_trans ih (iterZ_le_succ X m)

private lemma iterZ_prod_le (X : Type u) {i j : Nat} (hij : i < j) :
    CardLe (X × (iterZ X i → Prop)) (iterZ X j) :=
  cardLe_trans (cardLe_of_inj Sum.inr (fun _ _ h => by cases h; rfl))
    (iterZ_mono X hij)

private def iterBeta (Ztop : Type u) : Nat → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => Hartogs (iterBeta Ztop k ⊕ Ztop)

private lemma iterBeta_wo (hLEM : ∀ P : Prop, P ∨ ¬ P) (Ztop : Type u) :
    ∀ k : Nat, ∃ r, IsWellOrder (iterBeta Ztop k) r
  | 0 => ⟨fun _ _ => False, wellOrder_punit⟩
  | _ + 1 => ⟨hartogsLt, isWellOrder_hartogs hLEM _⟩

private lemma iterBeta_mono (hLEM : ∀ P : Prop, P ∨ ¬ P) (Ztop : Type u) {a b : Nat} (hab : a ≤ b) :
    CardLe (iterBeta Ztop a) (iterBeta Ztop b) := by
  induction hab with
  | refl => exact cardLe_refl _
  | @step m _ ih =>
      rcases iterBeta_wo hLEM Ztop m with ⟨r, hr⟩
      exact cardLe_trans ih (wo_cardLe_hartogs_sum hr Ztop)

private lemma finTrichotomy_imp_wop (hLEM : ∀ P : Prop, P ∨ ¬ P)
    (n : Nat) (hn : 2 ≤ n) (hT : FinTrichotomy.{u} n) : WOP.{u} := by
  intro X
  let Ztop := iterZ X (n - 1)
  let Y : Fin n → Type u := fun k => iterBeta Ztop (n - 1 - k.1) ⊕ iterZ X k.1
  rcases hT Y with ⟨i, j, hij, hcomp⟩
  have hcase : ∀ (a b : Fin n), a.1 < b.1 → CardComp (Y a) (Y b) →
      ∃ r : X → X → Prop, IsWellOrder X r := by
    intro a b hab hc
    rcases hc with hab_le | hba_le
    · exfalso
      have h1 : CardLe (iterBeta Ztop (n - 1 - a.1)) (Y a) :=
        cardLe_of_inj Sum.inl (fun _ _ h => by cases h; rfl)
      have hsub_eq : n - 1 - a.1 = (n - 1 - (a.1 + 1)) + 1 := by omega
      have hb_le_a1 : n - 1 - b.1 ≤ n - 1 - (a.1 + 1) := by omega
      have hbeta_le : CardLe (iterBeta Ztop (n - 1 - b.1)) (iterBeta Ztop (n - 1 - (a.1 + 1))) :=
        iterBeta_mono hLEM Ztop hb_le_a1
      have hz_le : CardLe (iterZ X b.1) Ztop := iterZ_mono X (by omega)
      have hYb : CardLe (Y b) (iterBeta Ztop (n - 1 - (a.1 + 1)) ⊕ Ztop) :=
        cardLe_sum_mono hbeta_le hz_le
      have hbad : CardLe (iterBeta Ztop (n - 1 - a.1)) (iterBeta Ztop (n - 1 - (a.1 + 1)) ⊕ Ztop) :=
        cardLe_trans h1 (cardLe_trans hab_le hYb)
      rw [hsub_eq] at hbad
      exact hartogs_not_cardLe hLEM _ hbad
    · have hprod : CardLe (X × (iterZ X a.1 → Prop)) (Y b) :=
        cardLe_trans (iterZ_prod_le X hab) (cardLe_of_inj Sum.inr (fun _ _ h => by cases h; rfl))
      have hdiag : CardLe X (iterBeta Ztop (n - 1 - a.1)) :=
        cantor_diag_inj (cardLe_trans hprod hba_le)
      rcases hdiag with ⟨R, hR⟩
      rcases iterBeta_wo hLEM Ztop (n - 1 - a.1) with ⟨rB, hrB⟩
      exact ⟨_, wellOrder_pullback hR hrB⟩
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hcase i j hlt hcomp
  · exact False.elim (hij (Fin.ext heq))
  · exact hcase j i hgt (hcomp.elim Or.inr Or.inl)

private def iterDualBeta (hLEM : ∀ P : Prop, P ∨ ¬ P) (Ztop : Type u) : Nat → Type u
  | 0 => PUnit.{u + 1}
  | k + 1 => DualHartogs hLEM (iterDualBeta hLEM Ztop k ⊕ Ztop)

private lemma iterDualBeta_wo (hLEM : ∀ P : Prop, P ∨ ¬ P) (Ztop : Type u) :
    ∀ k : Nat, ∃ r, IsWellOrder (iterDualBeta hLEM Ztop k) r
  | 0 => ⟨fun _ _ => False, wellOrder_punit⟩
  | _ + 1 => ⟨dualHartogsLt hLEM, isWellOrder_dualHartogs hLEM _⟩

private lemma iterDualBeta_mono (hLEM : ∀ P : Prop, P ∨ ¬ P) (Ztop : Type u) {a b : Nat} (hab : a ≤ b) :
    CardLe (iterDualBeta hLEM Ztop a) (iterDualBeta hLEM Ztop b) := by
  induction hab with
  | refl => exact cardLe_refl _
  | @step m _ ih =>
      rcases iterDualBeta_wo hLEM Ztop m with ⟨r, hr⟩
      exact cardLe_trans ih (wo_cardLe_dualHartogs_sum hLEM hr Ztop)

private lemma dualFinTrichotomy_imp_wop (hLEM : ∀ P : Prop, P ∨ ¬ P)
    (n : Nat) (hn : 2 ≤ n) (hT : DualFinTrichotomy.{u} n) : WOP.{u} := by
  intro X
  let Ztop := iterZ X (n - 1)
  let Y : Fin n → Type u := fun k => iterDualBeta hLEM Ztop (n - 1 - k.1) ⊕ iterZ X k.1
  rcases hT Y with ⟨i, j, hij, hcomp⟩
  have hcase : ∀ (a b : Fin n), a.1 < b.1 → DualCardComp (Y a) (Y b) →
      ∃ r : X → X → Prop, IsWellOrder X r := by
    intro a b hab hc
    rcases hc with hab_le | hba_le
    · exfalso
      have h1 : DualCardLe (iterDualBeta hLEM Ztop (n - 1 - a.1)) (Y a) :=
        cardLe_to_dualCardLe hLEM (cardLe_of_inj Sum.inl (fun _ _ h => by cases h; rfl))
      have hsub_eq : n - 1 - a.1 = (n - 1 - (a.1 + 1)) + 1 := by omega
      have hb_le_a1 : n - 1 - b.1 ≤ n - 1 - (a.1 + 1) := by omega
      have hbeta_le : CardLe (iterDualBeta hLEM Ztop (n - 1 - b.1))
          (iterDualBeta hLEM Ztop (n - 1 - (a.1 + 1))) :=
        iterDualBeta_mono hLEM Ztop hb_le_a1
      have hz_le : CardLe (iterZ X b.1) Ztop := iterZ_mono X (by omega)
      have hYb : DualCardLe (Y b) (iterDualBeta hLEM Ztop (n - 1 - (a.1 + 1)) ⊕ Ztop) :=
        cardLe_to_dualCardLe hLEM (cardLe_sum_mono hbeta_le hz_le)
      have hbad : DualCardLe (iterDualBeta hLEM Ztop (n - 1 - a.1))
          (iterDualBeta hLEM Ztop (n - 1 - (a.1 + 1)) ⊕ Ztop) :=
        dualCardLe_trans h1 (dualCardLe_trans hab_le hYb)
      rw [hsub_eq] at hbad
      exact dualHartogs_not_dualCardLe hLEM _ hbad
    · have hprod : DualCardLe (X × (iterZ X a.1 → Prop)) (Y b) :=
        cardLe_to_dualCardLe hLEM
          (cardLe_trans (iterZ_prod_le X hab) (cardLe_of_inj Sum.inr (fun _ _ h => by cases h; rfl)))
      rcases iterDualBeta_wo hLEM Ztop (n - 1 - a.1) with ⟨rB, hrB⟩
      have hdiag : CardLe X (iterDualBeta hLEM Ztop (n - 1 - a.1)) :=
        dual_cantor_diag_inj hLEM hrB (dualCardLe_trans hprod hba_le)
      rcases hdiag with ⟨R, hR⟩
      exact ⟨_, wellOrder_pullback hR hrB⟩
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hcase i j hlt hcomp
  · exact False.elim (hij (Fin.ext heq))
  · exact hcase j i hgt (hcomp.elim Or.inr Or.inl)

private lemma wop_imp_cardComp (hLEM : ∀ P : Prop, P ∨ ¬ P) (hW : WOP.{u}) :
    ∀ A B : Type u, CardComp A B := by
  intro A B
  rcases hW A with ⟨rA, hrA⟩
  rcases hW B with ⟨rB, hrB⟩
  exact wo_cardComp hLEM hrA hrB

private lemma wop_imp_dualCardComp (hLEM : ∀ P : Prop, P ∨ ¬ P) (hW : WOP.{u}) :
    ∀ A B : Type u, DualCardComp A B := by
  intro A B
  rcases hW A with ⟨rA, hrA⟩
  rcases hW B with ⟨rB, hrB⟩
  exact wo_dualCardComp hLEM hrA hrB

private lemma cardComp_imp_wop (hLEM : ∀ P : Prop, P ∨ ¬ P)
    (hC : ∀ A B : Type u, CardComp A B) : WOP.{u} := by
  intro A
  rcases hC A (Hartogs A) with hle | hge
  · rcases hle with ⟨R, hR⟩
    exact ⟨_, wellOrder_pullback hR (isWellOrder_hartogs hLEM A)⟩
  · exact False.elim (hartogs_not_cardLe hLEM A hge)

private lemma dualCardComp_imp_wop (hLEM : ∀ P : Prop, P ∨ ¬ P)
    (hC : ∀ A B : Type u, DualCardComp A B) : WOP.{u} := by
  intro A
  have hT2 : DualFinTrichotomy.{u} 2 := by
    intro F
    exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, hC _ _⟩
  exact dualFinTrichotomy_imp_wop hLEM 2 (Nat.le_refl 2) hT2 A

private lemma genTrichotomy_mono {κ₁ κ₂ : Type u} (h : CardLe κ₁ κ₂) :
    (GenTrichotomy κ₁ → GenTrichotomy κ₂) ∧
    (DualGenTrichotomy κ₁ → DualGenTrichotomy κ₂) := by
  rcases h with ⟨R, hR⟩
  constructor
  · intro hT F
    let F' : κ₁ → Type u := fun i => Σ j : κ₂, PLift (R i j) × F j
    have hEq : ∀ i j, R i j → CardEq (F' i) (F j) := by
      intro i j hij
      refine ⟨fun x y => ∃ h : x.1 = j, Eq.mp (congrArg F h) x.2.2 = y, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro ⟨j', ⟨⟨h'⟩, y⟩⟩
        have hj' : j' = j := by
          rcases hR.1 i with ⟨j0, _, hju⟩
          exact (hju j' h').trans (hju j hij).symm
        subst hj'
        refine ⟨y, ⟨rfl, rfl⟩, fun y' ⟨_, hy'⟩ => hy'.symm⟩
      · intro ⟨j₁, ⟨⟨h₁⟩, y₁⟩⟩ ⟨j₂, ⟨⟨h₂⟩, y₂⟩⟩ y ⟨hj₁, hy₁⟩ ⟨hj₂, hy₂⟩
        cases hj₁; cases hj₂
        have hy : y₁ = y₂ := hy₁.trans hy₂.symm
        cases hy
        rfl
      · intro y
        exact ⟨⟨j, ⟨⟨hij⟩, y⟩⟩, ⟨rfl, rfl⟩⟩
    rcases hT F' with ⟨i₁, i₂, hi, hcomp⟩
    rcases hR.1 i₁ with ⟨j₁, hj₁, _⟩
    rcases hR.1 i₂ with ⟨j₂, hj₂, _⟩
    have hj : j₁ ≠ j₂ := fun heq => hi (hR.2 i₁ i₂ j₁ hj₁ (heq ▸ hj₂))
    refine ⟨j₁, j₂, hj, ?_⟩
    rcases hcomp with h12 | h21
    · exact Or.inl (cardLe_trans (cardLe_of_cardEq (cardEq_symm (hEq i₁ j₁ hj₁)))
        (cardLe_trans h12 (cardLe_of_cardEq (hEq i₂ j₂ hj₂))))
    · exact Or.inr (cardLe_trans (cardLe_of_cardEq (cardEq_symm (hEq i₂ j₂ hj₂)))
        (cardLe_trans h21 (cardLe_of_cardEq (hEq i₁ j₁ hj₁))))
  · intro hT F
    let F' : κ₁ → Type u := fun i => Σ j : κ₂, PLift (R i j) × F j
    have hEq : ∀ i j, R i j → CardEq (F' i) (F j) := by
      intro i j hij
      refine ⟨fun x y => ∃ h : x.1 = j, Eq.mp (congrArg F h) x.2.2 = y, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · intro ⟨j', ⟨⟨h'⟩, y⟩⟩
        have hj' : j' = j := by
          rcases hR.1 i with ⟨j0, _, hju⟩
          exact (hju j' h').trans (hju j hij).symm
        subst hj'
        refine ⟨y, ⟨rfl, rfl⟩, fun y' ⟨_, hy'⟩ => hy'.symm⟩
      · intro ⟨j₁, ⟨⟨h₁⟩, y₁⟩⟩ ⟨j₂, ⟨⟨h₂⟩, y₂⟩⟩ y ⟨hj₁, hy₁⟩ ⟨hj₂, hy₂⟩
        cases hj₁; cases hj₂
        have hy : y₁ = y₂ := hy₁.trans hy₂.symm
        cases hy
        rfl
      · intro y
        exact ⟨⟨j, ⟨⟨hij⟩, y⟩⟩, ⟨rfl, rfl⟩⟩
    have cardEq_to_dualCardLe : ∀ {A B : Type u}, CardEq A B → DualCardLe A B := by
      intro A B ⟨S, hS⟩
      exact Or.inr ⟨fun b a => S a b, (isBijRel_symm hS).1.1, (isBijRel_symm hS).2⟩
    rcases hT F' with ⟨i₁, i₂, hi, hcomp⟩
    rcases hR.1 i₁ with ⟨j₁, hj₁, _⟩
    rcases hR.1 i₂ with ⟨j₂, hj₂, _⟩
    have hj : j₁ ≠ j₂ := fun heq => hi (hR.2 i₁ i₂ j₁ hj₁ (heq ▸ hj₂))
    refine ⟨j₁, j₂, hj, ?_⟩
    rcases hcomp with h12 | h21
    · exact Or.inl (dualCardLe_trans (cardEq_to_dualCardLe (cardEq_symm (hEq i₁ j₁ hj₁)))
        (dualCardLe_trans h12 (cardEq_to_dualCardLe (hEq i₂ j₂ hj₂))))
    · exact Or.inr (dualCardLe_trans (cardEq_to_dualCardLe (cardEq_symm (hEq i₂ j₂ hj₂)))
        (dualCardLe_trans h21 (cardEq_to_dualCardLe (hEq i₁ j₁ hj₁))))

private lemma boundedBaseChoice_imp_trichotomy (hLEM : ∀ P : Prop, P ∨ ¬ P)
    {ι : Type u} {B : ι → Type u} (hBBC : BoundedBaseChoice ι B)
    (κ : Type u) (hnot : ¬ CardLe κ ι) :
    GenTrichotomy κ ∧ DualGenTrichotomy κ := by
  rcases hBBC with ⟨⟨rι, hrι⟩, hrep⟩
  have hpair : ∀ F : κ → Type u,
      ∃ i j : κ, i ≠ j ∧ CardComp (F i) (F j) ∧ DualCardComp (F i) (F j) := by
    intro F
    let P : κ → ι → Prop := fun i c =>
      ∃ W : Type u, (∃ rW : W → W → Prop, IsWellOrder W rW) ∧ CardEq (F i) (B c × W)
    let R : κ → ι → Prop := fun i c =>
      P i c ∧ ∀ c' : ι, P i c' → c = c' ∨ rι c c'
    have hFun : IsFunRel R := by
      intro i
      rcases hrep (F i) with ⟨c0, W0, hW0, hEq0⟩
      rcases wo_exists_min hLEM hrι (P i) ⟨c0, W0, hW0, hEq0⟩ with ⟨c, hc, hmin⟩
      refine ⟨c, ⟨hc, hmin⟩, fun c' ⟨hc', hmin'⟩ => ?_⟩
      rcases hmin c' hc' with heq | hlt
      · exact heq.symm
      · rcases hmin' c hc with heq | hgt
        · exact heq
        · exact False.elim (hrι.irrefl c (hrι.trans c c' c hlt hgt))
    have hnotInj : ¬ (∀ i₁ i₂ c, R i₁ c → R i₂ c → i₁ = i₂) :=
      fun hinj => hnot ⟨R, hFun, hinj⟩
    have hex : ∃ i₁ i₂ c, R i₁ c ∧ R i₂ c ∧ i₁ ≠ i₂ := by
      apply dne hLEM
      intro hno
      apply hnotInj
      intro i₁ i₂ c h1 h2
      exact dne hLEM (fun hne => hno ⟨i₁, i₂, c, h1, h2, hne⟩)
    rcases hex with ⟨i₁, i₂, c, ⟨⟨W₁, ⟨r₁, hr₁⟩, hEq₁⟩, _⟩, ⟨⟨W₂, ⟨r₂, hr₂⟩, hEq₂⟩, _⟩, hne⟩
    refine ⟨i₁, i₂, hne, ?_, ?_⟩
    · rcases wo_cardComp hLEM hr₁ hr₂ with h12 | h21
      · exact Or.inl (cardLe_trans (cardLe_of_cardEq hEq₁)
          (cardLe_trans (cardLe_prod_right h12) (cardLe_of_cardEq (cardEq_symm hEq₂))))
      · exact Or.inr (cardLe_trans (cardLe_of_cardEq hEq₂)
          (cardLe_trans (cardLe_prod_right h21) (cardLe_of_cardEq (cardEq_symm hEq₁))))
    · rcases wo_dualCardComp hLEM hr₁ hr₂ with h12 | h21
      · exact Or.inl (dualCardLe_trans (cardLe_to_dualCardLe hLEM (cardLe_of_cardEq hEq₁))
          (dualCardLe_trans (dualCardLe_prod_right h12)
            (cardLe_to_dualCardLe hLEM (cardLe_of_cardEq (cardEq_symm hEq₂)))))
      · exact Or.inr (dualCardLe_trans (cardLe_to_dualCardLe hLEM (cardLe_of_cardEq hEq₂))
          (dualCardLe_trans (dualCardLe_prod_right h21)
            (cardLe_to_dualCardLe hLEM (cardLe_of_cardEq (cardEq_symm hEq₁)))))
  exact ⟨fun F => by rcases hpair F with ⟨i, j, hij, hc, _⟩; exact ⟨i, j, hij, hc⟩,
         fun F => by rcases hpair F with ⟨i, j, hij, _, hd⟩; exact ⟨i, j, hij, hd⟩⟩

end OMA.S_mo_442311

open OMA.S_mo_442311 in
theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro hLEM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨wop_imp_cardComp hLEM, cardComp_imp_wop hLEM⟩
  · exact ⟨wop_imp_dualCardComp hLEM, dualCardComp_imp_wop hLEM⟩
  · intro n hn
    refine ⟨finTrichotomy_imp_wop hLEM n hn, fun hW F => ?_⟩
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    exact ⟨⟨0, h0⟩, ⟨1, h1⟩, (fun h => Nat.zero_ne_one (congrArg Fin.val h)), wop_imp_cardComp hLEM hW _ _⟩
  · intro n hn
    refine ⟨dualFinTrichotomy_imp_wop hLEM n hn, fun hW F => ?_⟩
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    exact ⟨⟨0, h0⟩, ⟨1, h1⟩, (fun h => Nat.zero_ne_one (congrArg Fin.val h)), wop_imp_dualCardComp hLEM hW _ _⟩
  · intro κ₁ κ₂ hle
    exact genTrichotomy_mono hle
  · intro ι B hBBC
    exact ⟨boundedBaseChoice_imp_trichotomy hLEM hBBC,
      boundedBaseChoice_imp_trichotomy hLEM hBBC (ι → Prop) (cantor_not_cardLe ι)⟩
