import OMAStatements.S_mo_369270

open CategoryTheory OMA.S_mo_369270

namespace OMA.X_mo_369270

universe u

private def Flat (A : Type u) := A

private instance (A : Type u) : PartialOrder (Flat A) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private def addPoints (A B : PartOrd.{u}) : A ⟶ PartOrd.of (A ⊕ Flat B) :=
  PartOrd.ofHom ⟨Sum.inl,Sum.inl_mono⟩

private theorem addPoints_llp (A B : PartOrd.{u}) : surjections.llp (addPoints A B) := by
  intro X Y p hp
  constructor
  intro f g sq
  let d (z : A ⊕ Flat B) : X :=
    match z with
    | .inl a => f a
    | .inr b => (hp (g (.inr b))).choose
  have hmono : Monotone d := by
    intro a b h
    change Sum.LiftRel (· ≤ ·) (· ≤ ·) a b at h
    cases h with
    | inl h => exact f.hom.monotone h
    | inr h => exact le_of_eq (congrArg (fun t => d (Sum.inr t)) h)
  refine ⟨⟨⟨PartOrd.ofHom ⟨d,hmono⟩,rfl,?_⟩⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  cases x with
  | inl x => exact ConcreteCategory.congr_hom sq.w x
  | inr x => exact (hp (g (.inr x))).choose_spec

private theorem addPoints_factor : MorphismProperty.HasFactorization surjections.{u}.llp surjections.{u} := by
  constructor
  intro A B f
  let p : A ⊕ Flat B → B := Sum.elim f (fun b => b)
  have hm : Monotone p := by
    intro a b h
    change Sum.LiftRel (· ≤ ·) (· ≤ ·) a b at h
    cases h with
    | inl h => exact f.hom.monotone h
    | inr h => exact le_of_eq h
  exact ⟨⟨PartOrd.of (A ⊕ Flat B), addPoints A B, PartOrd.ofHom ⟨p,hm⟩, rfl,
    addPoints_llp A B, fun b => ⟨.inr b,rfl⟩⟩⟩

private theorem image_factor : MorphismProperty.HasFactorization surjections.{u} orderEmbeddings.{u} := by
  constructor
  intro A B f
  let Z : PartOrd := PartOrd.of (Set.range f)
  let e : A ⟶ Z :=
    PartOrd.ofHom ⟨fun a => ⟨f a,Set.mem_range_self a⟩, fun _ _ h => f.hom.monotone h⟩
  let m : Z ⟶ B := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
  refine ⟨⟨Z,e,m,rfl,?_,fun {_ _} h => h⟩⟩
  rintro ⟨b,⟨a,rfl⟩⟩
  exact ⟨a,rfl⟩

private theorem surjective_retract : surjections.{u}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    intro b
    obtain ⟨x,hx⟩ := hg (h.i.right b)
    refine ⟨h.r.left x,?_⟩
    have h₁ := ConcreteCategory.congr_hom h.r_w x
    have h₂ := ConcreteCategory.congr_hom h.retract_right b
    change f (h.r.left x) = h.r.right (g x) at h₁
    change h.r.right (h.i.right b) = b at h₂
    exact h₁.trans (hx ▸ h₂)

private theorem embedding_retract : orderEmbeddings.{u}.IsStableUnderRetracts where
  of_retract {A B X Y f g} h hg := by
    intro a a' ha
    have h₁ (x : A) : g (h.i.left x) = h.i.right (f x) :=
      ConcreteCategory.congr_hom h.i_w x
    have h₂ (x : A) : h.r.left (h.i.left x) = x :=
      ConcreteCategory.congr_hom h.retract_left x
    have hh : g (h.i.left a) ≤ g (h.i.left a') := by
      rw [h₁,h₁]
      exact h.i.right.hom.monotone ha
    simpa only [h₂] using h.r.left.hom.monotone (hg hh)

private theorem orth {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m)
    {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f e m g) :
    ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  let p (b : B) : A := (he b).choose
  have hp (b : B) : e (p b) = b := (he b).choose_spec
  have hw (a : A) : m (f a) = g (e a) := ConcreteCategory.congr_hom sq.w a
  have hright (b : B) : m (f (p b)) = g b := (hw (p b)).trans (congrArg g (hp b))
  let d : B ⟶ X := PartOrd.ofHom ⟨fun b => f (p b), fun b b' h => by
    apply hm
    rw [hright,hright]
    exact g.hom.monotone h⟩
  have hleft : e ≫ d = f := by
    apply ConcreteCategory.hom_ext
    intro a
    change f (p (e a)) = f a
    have hEq : m (f (p (e a))) = m (f a) := (hright (e a)).trans (hw a).symm
    exact le_antisymm (hm (le_of_eq hEq)) (hm (le_of_eq hEq.symm))
  refine ⟨d,⟨hleft,ConcreteCategory.hom_ext _ _ hright⟩,?_⟩
  intro d' hd'
  apply ConcreteCategory.hom_ext
  intro b
  obtain ⟨a,rfl⟩ := he b
  exact (ConcreteCategory.congr_hom hd'.1 a).trans (ConcreteCategory.congr_hom hleft a).symm

end OMA.X_mo_369270

open OMA.X_mo_369270

theorem OMA.solution : type_of% @OMA.S_mo_369270.main := by
  letI := surjective_retract
  letI := embedding_retract
  letI := addPoints_factor
  letI := image_factor
  refine ⟨MorphismProperty.IsWeakFactorizationSystem.mk' surjections.llp surjections (fun _ p hi hp => hi p hp),?_,?_⟩
  · apply MorphismProperty.IsWeakFactorizationSystem.mk'
    intro A B X Y e m he hm
    constructor
    intro f g sq
    obtain ⟨d,hd,_⟩ := orth he hm sq
    exact ⟨⟨⟨d,hd.1,hd.2⟩⟩⟩
  · intro A B X Y e m he hm f g sq
    exact orth he hm sq
