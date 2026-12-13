import OMAStatements.S_mo_390881

open OMA.S_mo_390881

namespace OMA.P_mo_390881

/-!
# Proof of MO 390881: Hierarchy of bicategorical sameness notions

Purely constructive proof (zero `Classical.choice`) of all 6 collapses, the complete
implication preorder, and all 6 strict separations and incomparabilities.
-/

/-! ## Section 1: 2-cell invertibility and equivalence-1-cell reflection -/

private def HasLeftInv {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp β α = B.id2 f

private def HasRightInv {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp α β = B.id2 g

private lemma isIso_of_left_right_inv {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    {α : B.TwoCell f g} (hl : HasLeftInv α) (hr : HasRightInv α) : TwoCell.IsIso α := by
  rcases hl with ⟨βL, hL⟩
  rcases hr with ⟨βR, hR⟩
  have hEq : βL = βR := by
    calc
      βL = B.vcomp βL (B.id2 g) := (B.vcomp_id_right βL).symm
      _ = B.vcomp βL (B.vcomp α βR) := by rw [hR]
      _ = B.vcomp (B.vcomp βL α) βR := (B.vcomp_assoc βL α βR).symm
      _ = B.vcomp (B.id2 f) βR := by rw [hL]
      _ = βR := B.vcomp_id_left βR
  exact ⟨βL, hL, hEq ▸ hR⟩

private lemma isIso_id2 {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.id2 f) :=
  ⟨B.id2 f, B.vcomp_id_left _, B.vcomp_id_left _⟩

private lemma isIso_eqToTwoCell {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (h : f = g) : TwoCell.IsIso (eqToTwoCell h) := by
  subst h
  exact isIso_id2 f

private lemma eqToTwoCell_vcomp {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    (h1 : f = g) (h2 : g = h) :
    B.vcomp (eqToTwoCell h2) (eqToTwoCell h1) = eqToTwoCell (h1.trans h2) := by
  subst h1
  subst h2
  exact B.vcomp_id_left _

private lemma isIso_vcomp {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hβ : TwoCell.IsIso β) (hα : TwoCell.IsIso α) : TwoCell.IsIso (B.vcomp β α) := by
  rcases hβ with ⟨β', hβL, hβR⟩
  rcases hα with ⟨α', hαL, hαR⟩
  refine ⟨B.vcomp α' β', ?_, ?_⟩
  · rw [B.vcomp_assoc, ← B.vcomp_assoc β', hβL, B.vcomp_id_left, hαL]
  · rw [B.vcomp_assoc, ← B.vcomp_assoc α, hαR, B.vcomp_id_left, hβR]

private lemma isIso_hcomp {B : Bicategory} {X Y Z : B.Obj}
    {g g' : B.Hom Y Z} {f f' : B.Hom X Y}
    {β : B.TwoCell g g'} {α : B.TwoCell f f'}
    (hβ : TwoCell.IsIso β) (hα : TwoCell.IsIso α) : TwoCell.IsIso (B.hcomp β α) := by
  rcases hβ with ⟨β', hβL, hβR⟩
  rcases hα with ⟨α', hαL, hαR⟩
  refine ⟨B.hcomp β' α', ?_, ?_⟩
  · rw [B.interchange, hβL, hαL, B.hcomp_id]
  · rw [B.interchange, hβR, hαR, B.hcomp_id]

private lemma isIso_map2 {B C : Bicategory} (F : LaxFunctor B C)
    {X Y : B.Obj} {f g : B.Hom X Y} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) : TwoCell.IsIso (F.map2 α) := by
  rcases hα with ⟨β, hL, hR⟩
  refine ⟨F.map2 β, ?_, ?_⟩
  · rw [← F.map2_vcomp, hL, F.map2_id]
  · rw [← F.map2_vcomp, hR, F.map2_id]

private lemma isIso_assoc {B : Bicategory} {W X Y Z : B.Obj}
    (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) :
    TwoCell.IsIso (B.assoc h g f) :=
  ⟨B.assocInv h g f, B.assoc_inv_left h g f, B.assoc_inv_right h g f⟩

private lemma isIso_assocInv {B : Bicategory} {W X Y Z : B.Obj}
    (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) :
    TwoCell.IsIso (B.assocInv h g f) :=
  ⟨B.assoc h g f, B.assoc_inv_right h g f, B.assoc_inv_left h g f⟩

private lemma isIso_leftUnitor {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.leftUnitor f) :=
  ⟨B.leftUnitorInv f, B.leftUnitor_inv_left f, B.leftUnitor_inv_right f⟩

private lemma isIso_leftUnitorInv {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.leftUnitorInv f) :=
  ⟨B.leftUnitor f, B.leftUnitor_inv_right f, B.leftUnitor_inv_left f⟩

private lemma isIso_rightUnitor {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.rightUnitor f) :=
  ⟨B.rightUnitorInv f, B.rightUnitor_inv_left f, B.rightUnitor_inv_right f⟩

private lemma isIso_rightUnitorInv {B : Bicategory} {X Y : B.Obj} (f : B.Hom X Y) :
    TwoCell.IsIso (B.rightUnitorInv f) :=
  ⟨B.rightUnitor f, B.rightUnitor_inv_right f, B.rightUnitor_inv_left f⟩

private lemma isIso_symm {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    {α : B.TwoCell f g} {β : B.TwoCell g f}
    (hL : B.vcomp β α = B.id2 f) (hR : B.vcomp α β = B.id2 g) : TwoCell.IsIso β :=
  ⟨α, hR, hL⟩

private lemma hasLeftInv_of_vcomp_isIso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g} (hIso : TwoCell.IsIso (B.vcomp β α)) :
    HasLeftInv α := by
  rcases hIso with ⟨γ, hL, _⟩
  exact ⟨B.vcomp γ β, by rw [B.vcomp_assoc, hL]⟩

private lemma hasRightInv_of_vcomp_isIso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g} (hIso : TwoCell.IsIso (B.vcomp β α)) :
    HasRightInv β := by
  rcases hIso with ⟨γ, _, hR⟩
  exact ⟨B.vcomp α γ, by rw [← B.vcomp_assoc, hR]⟩

private lemma isIso_of_vcomp_left_iso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hβ : TwoCell.IsIso β) (hβα : TwoCell.IsIso (B.vcomp β α)) : TwoCell.IsIso α := by
  rcases hβ with ⟨β', hβL, hβR⟩
  have h1 : α = B.vcomp β' (B.vcomp β α) := by
    rw [← B.vcomp_assoc, hβL, B.vcomp_id_left]
  rw [h1]
  exact isIso_vcomp (isIso_symm hβL hβR) hβα

private lemma isIso_of_vcomp_right_iso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) (hβα : TwoCell.IsIso (B.vcomp β α)) : TwoCell.IsIso β := by
  rcases hα with ⟨α', hαL, hαR⟩
  have h1 : β = B.vcomp (B.vcomp β α) α' := by
    rw [B.vcomp_assoc, hαR, B.vcomp_id_right]
  rw [h1]
  exact isIso_vcomp hβα (isIso_symm hαL hαR)

private lemma hasLeftInv_vcomp_right_iso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (hα : TwoCell.IsIso α) (h : HasLeftInv (B.vcomp β α)) : HasLeftInv β := by
  rcases h with ⟨γ, hγ⟩
  rcases hα with ⟨α', _, hαR⟩
  refine ⟨B.vcomp α γ, ?_⟩
  calc
    B.vcomp (B.vcomp α γ) β
      = B.vcomp (B.vcomp α γ) (B.vcomp β (B.vcomp α α')) := by rw [hαR, B.vcomp_id_right]
    _ = B.vcomp α (B.vcomp (B.vcomp γ (B.vcomp β α)) α') := by
        simp only [B.vcomp_assoc]
    _ = B.vcomp α (B.vcomp (B.id2 f) α') := by rw [hγ]
    _ = B.id2 g := by rw [B.vcomp_id_left, hαR]

private lemma hasRightInv_vcomp_right_iso {B : Bicategory} {X Y : B.Obj} {f g h : B.Hom X Y}
    {β : B.TwoCell g h} {α : B.TwoCell f g}
    (h : HasRightInv (B.vcomp β α)) : HasRightInv β := by
  rcases h with ⟨γ, hγ⟩
  exact ⟨B.vcomp α γ, by rw [← B.vcomp_assoc, hγ]⟩

/-- Left-whiskering by a 1-cell `e` with a left quasi-inverse `e'` is conjugate to `α`. -/
private lemma left_whisker_conjugate {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} (α : B.TwoCell f g) :
    ∃ (u : B.TwoCell (B.comp1 e' (B.comp1 e f)) f)
      (v : B.TwoCell (B.comp1 e' (B.comp1 e g)) g),
      TwoCell.IsIso u ∧ TwoCell.IsIso v ∧
      B.vcomp v (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) = B.vcomp α u := by
  refine ⟨B.vcomp (B.leftUnitor f) (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f)),
          B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp m (B.id2 g)) (B.assocInv e' e g)),
          isIso_vcomp (isIso_leftUnitor f)
            (isIso_vcomp (isIso_hcomp hm (isIso_id2 f)) (isIso_assocInv e' e f)),
          isIso_vcomp (isIso_leftUnitor g)
            (isIso_vcomp (isIso_hcomp hm (isIso_id2 g)) (isIso_assocInv e' e g)), ?_⟩
  have ha : B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) =
      B.vcomp (B.hcomp (B.id2 (B.comp1 e' e)) α) (B.assocInv e' e f) := by
    have h := B.assoc_nat (B.id2 e') (B.id2 e) α
    rw [B.hcomp_id] at h
    calc
      B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))
        = B.vcomp (B.assocInv e' e g)
            (B.vcomp (B.vcomp (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) (B.assoc e' e f))
              (B.assocInv e' e f)) := by
          rw [B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
      _ = B.vcomp (B.assocInv e' e g)
            (B.vcomp (B.vcomp (B.assoc e' e g) (B.hcomp (B.id2 (B.comp1 e' e)) α))
              (B.assocInv e' e f)) := by
          rw [← h]
      _ = B.vcomp (B.hcomp (B.id2 (B.comp1 e' e)) α) (B.assocInv e' e f) := by
          rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
  have hmid : B.vcomp (B.hcomp m (B.id2 g)) (B.hcomp (B.id2 (B.comp1 e' e)) α) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.hcomp m (B.id2 f)) := by
    rw [B.interchange, B.interchange, B.vcomp_id_right, B.vcomp_id_left,
      B.vcomp_id_left, B.vcomp_id_right]
  calc
    B.vcomp (B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp m (B.id2 g)) (B.assocInv e' e g)))
        (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))
      = B.vcomp (B.leftUnitor g)
          (B.vcomp (B.hcomp m (B.id2 g))
            (B.vcomp (B.assocInv e' e g) (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)))) := by
        rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.leftUnitor g)
          (B.vcomp (B.vcomp (B.hcomp m (B.id2 g)) (B.hcomp (B.id2 (B.comp1 e' e)) α))
            (B.assocInv e' e f)) := by
        rw [ha, ← B.vcomp_assoc (B.hcomp m (B.id2 g))]
    _ = B.vcomp (B.vcomp (B.leftUnitor g) (B.hcomp (B.id2 (B.id1 Y)) α))
          (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f)) := by
        rw [hmid, B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitor g)]
    _ = B.vcomp α (B.vcomp (B.leftUnitor f) (B.vcomp (B.hcomp m (B.id2 f)) (B.assocInv e' e f))) := by
        rw [B.leftUnitor_nat, B.vcomp_assoc]

/-- Right-whiskering by a 1-cell `e` with a right quasi-inverse `e'` is conjugate to `α`. -/
private lemma right_whisker_conjugate {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} (α : B.TwoCell f g) :
    ∃ (u : B.TwoCell (B.comp1 (B.comp1 f e) e') f)
      (v : B.TwoCell (B.comp1 (B.comp1 g e) e') g),
      TwoCell.IsIso u ∧ TwoCell.IsIso v ∧
      B.vcomp v (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) = B.vcomp α u := by
  refine ⟨B.vcomp (B.rightUnitor f) (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e')),
          B.vcomp (B.rightUnitor g) (B.vcomp (B.hcomp (B.id2 g) n) (B.assoc g e e')),
          isIso_vcomp (isIso_rightUnitor f)
            (isIso_vcomp (isIso_hcomp (isIso_id2 f) hn) (isIso_assoc f e e')),
          isIso_vcomp (isIso_rightUnitor g)
            (isIso_vcomp (isIso_hcomp (isIso_id2 g) hn) (isIso_assoc g e e')), ?_⟩
  have ha := B.assoc_nat α (B.id2 e) (B.id2 e')
  rw [B.hcomp_id] at ha
  have hmid : B.vcomp (B.hcomp (B.id2 g) n) (B.hcomp α (B.id2 (B.comp1 e e'))) =
      B.vcomp (B.hcomp α (B.id2 (B.id1 Y))) (B.hcomp (B.id2 f) n) := by
    rw [B.interchange, B.interchange, B.vcomp_id_left, B.vcomp_id_right,
      B.vcomp_id_right, B.vcomp_id_left]
  calc
    B.vcomp (B.vcomp (B.rightUnitor g) (B.vcomp (B.hcomp (B.id2 g) n) (B.assoc g e e')))
        (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e'))
      = B.vcomp (B.rightUnitor g)
          (B.vcomp (B.hcomp (B.id2 g) n)
            (B.vcomp (B.assoc g e e') (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')))) := by
        rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.rightUnitor g)
          (B.vcomp (B.vcomp (B.hcomp (B.id2 g) n) (B.hcomp α (B.id2 (B.comp1 e e'))))
            (B.assoc f e e')) := by
        rw [ha, ← B.vcomp_assoc (B.hcomp (B.id2 g) n)]
    _ = B.vcomp (B.vcomp (B.rightUnitor g) (B.hcomp α (B.id2 (B.id1 Y))))
          (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e')) := by
        rw [hmid, B.vcomp_assoc, ← B.vcomp_assoc (B.rightUnitor g)]
    _ = B.vcomp α (B.vcomp (B.rightUnitor f) (B.vcomp (B.hcomp (B.id2 f) n) (B.assoc f e e'))) := by
        rw [B.rightUnitor_nat, B.vcomp_assoc]

private lemma reflect_hasRightInv_left {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} {α : B.TwoCell f g}
    (h : HasRightInv (B.hcomp (B.id2 e) α)) : HasRightInv α := by
  rcases h with ⟨β, hβ⟩
  have h1 : HasRightInv (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) :=
    ⟨B.hcomp (B.id2 e') β, by rw [B.interchange, B.vcomp_id_left, hβ, B.hcomp_id]⟩
  rcases left_whisker_conjugate e e' m hm α with ⟨u, v, _, hv, hEq⟩
  have h2 : HasRightInv (B.vcomp v (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α))) := by
    rcases hv with ⟨v', _, hvR⟩
    rcases h1 with ⟨γ, hγ⟩
    exact ⟨B.vcomp γ v', by rw [B.vcomp_assoc, ← B.vcomp_assoc _ γ, hγ, B.vcomp_id_left, hvR]⟩
  rw [hEq] at h2
  exact hasRightInv_vcomp_right_iso h2

private lemma reflect_isIso_left {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom Y Z) (e' : B.Hom Z Y) (m : B.TwoCell (B.comp1 e' e) (B.id1 Y))
    (hm : TwoCell.IsIso m) {f g : B.Hom X Y} {α : B.TwoCell f g}
    (h : TwoCell.IsIso (B.hcomp (B.id2 e) α)) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso (B.hcomp (B.id2 e') (B.hcomp (B.id2 e) α)) :=
    isIso_hcomp (isIso_id2 e') h
  rcases left_whisker_conjugate e e' m hm α with ⟨u, v, hu, hv, hEq⟩
  have h2 : TwoCell.IsIso (B.vcomp α u) := hEq ▸ isIso_vcomp hv h1
  exact isIso_of_vcomp_right_iso hu h2

private lemma reflect_hasLeftInv_right {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} {α : B.TwoCell f g}
    (h : HasLeftInv (B.hcomp α (B.id2 e))) : HasLeftInv α := by
  rcases h with ⟨β, hβ⟩
  have h1 : HasLeftInv (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) :=
    ⟨B.hcomp β (B.id2 e'), by rw [B.interchange, B.vcomp_id_left, hβ, B.hcomp_id]⟩
  rcases right_whisker_conjugate e e' n hn α with ⟨u, v, hu, hv, hEq⟩
  have h2 : HasLeftInv (B.vcomp v (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e'))) := by
    rcases hv with ⟨v', hvL, _⟩
    rcases h1 with ⟨γ, hγ⟩
    exact ⟨B.vcomp γ v', by rw [B.vcomp_assoc, ← B.vcomp_assoc v', hvL, B.vcomp_id_left, hγ]⟩
  rw [hEq] at h2
  exact hasLeftInv_vcomp_right_iso hu h2

private lemma reflect_isIso_right {B : Bicategory} {X Y Z : B.Obj}
    (e : B.Hom X Y) (e' : B.Hom Y X) (n : B.TwoCell (B.comp1 e e') (B.id1 Y))
    (hn : TwoCell.IsIso n) {f g : B.Hom Y Z} {α : B.TwoCell f g}
    (h : TwoCell.IsIso (B.hcomp α (B.id2 e))) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso (B.hcomp (B.hcomp α (B.id2 e)) (B.id2 e')) :=
    isIso_hcomp h (isIso_id2 e')
  rcases right_whisker_conjugate e e' n hn α with ⟨u, v, hu, hv, hEq⟩
  have h2 : TwoCell.IsIso (B.vcomp α u) := hEq ▸ isIso_vcomp hv h1
  exact isIso_of_vcomp_right_iso hu h2

/-! ## Section 2: Part 1 — The 6 Collapses -/

private lemma idLax_isStrict (B : Bicategory) : (idLax B).IsStrict :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private lemma idLax_isPseudo (B : Bicategory) : (idLax B).IsPseudo :=
  ⟨fun g f => isIso_id2 (B.comp1 g f), fun X => isIso_id2 (B.id1 X)⟩

private lemma laxFunctor_isStrict_imp_isPseudo {B C : Bicategory} {F : LaxFunctor B C}
    (h : F.IsStrict) : F.IsPseudo :=
  ⟨fun g f => by rcases h.1 g f with ⟨heq, hcomp⟩; rw [hcomp]; exact isIso_eqToTwoCell heq,
   fun X => by rcases h.2 X with ⟨heq, hid⟩; rw [hid]; exact isIso_eqToTwoCell heq⟩

private lemma laxTrans_isStrict_imp_isPseudo {B C : Bicategory} {F G : LaxFunctor B C}
    {α : LaxTrans F G} (h : α.IsStrict) : α.IsPseudo :=
  fun f => by rcases h f with ⟨heq, hnat⟩; rw [hnat]; exact isIso_eqToTwoCell heq

private lemma hasRightInv_of_map2_compLax_eq_id {B C : Bicategory}
    {F : LaxFunctor B C} {G : LaxFunctor C B} (hGF : compLax G F = idLax B)
    {X Y : B.Obj} {u v : B.Hom X Y} {α : B.TwoCell u v}
    (h : HasRightInv (F.map2 α)) : HasRightInv α := by
  have h1 : HasRightInv ((compLax G F).map2 α) := by
    rcases h with ⟨β, hβ⟩
    refine ⟨G.map2 β, ?_⟩
    change B.vcomp (G.map2 (F.map2 α)) (G.map2 β) = B.id2 (G.map1 (F.map1 v))
    rw [← G.map2_vcomp, hβ, G.map2_id]
  have hGen : ∀ (H : LaxFunctor B B), H = idLax B → HasRightInv (H.map2 α) → HasRightInv α := by
    intro H hH hR
    subst hH
    exact hR
  exact hGen (compLax G F) hGF h1

private lemma isIso_of_map2_compLax_eq_id {B C : Bicategory}
    {F : LaxFunctor B C} {G : LaxFunctor C B} (hGF : compLax G F = idLax B)
    {X Y : B.Obj} {u v : B.Hom X Y} {α : B.TwoCell u v}
    (h : TwoCell.IsIso (F.map2 α)) : TwoCell.IsIso α := by
  have h1 : TwoCell.IsIso ((compLax G F).map2 α) := by
    rcases h with ⟨β, hL, hR⟩
    refine ⟨G.map2 β, ?_, ?_⟩
    · change B.vcomp (G.map2 β) (G.map2 (F.map2 α)) = B.id2 (G.map1 (F.map1 u))
      rw [← G.map2_vcomp, hL, G.map2_id]
    · change B.vcomp (G.map2 (F.map2 α)) (G.map2 β) = B.id2 (G.map1 (F.map1 v))
      rw [← G.map2_vcomp, hR, G.map2_id]
  have hGen : ∀ (H : LaxFunctor B B), H = idLax B → TwoCell.IsIso (H.map2 α) → TwoCell.IsIso α := by
    intro H hH hI
    subst hH
    exact hI
  exact hGen (compLax G F) hGF h1

private lemma laxIso_isPseudo_left {B C : Bicategory}
    (F : LaxFunctor B C) (G : LaxFunctor C B)
    (hGF : compLax G F = idLax B) (hFG : compLax F G = idLax C) : F.IsPseudo := by
  have hGF_ps : (compLax G F).IsPseudo := hGF ▸ idLax_isPseudo B
  have hFG_ps : (compLax F G).IsPseudo := hFG ▸ idLax_isPseudo C
  refine ⟨fun {X Y Z} g f => ?_, fun X => ?_⟩
  · have h1 : TwoCell.IsIso (B.vcomp (G.map2 (F.comp g f)) (G.comp (F.map1 g) (F.map1 f))) :=
      hGF_ps.1 g f
    have h2 : TwoCell.IsIso
        (C.vcomp (F.map2 (G.comp (F.map1 g) (F.map1 f)))
          (F.comp (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))) :=
      hFG_ps.1 (F.map1 g) (F.map1 f)
    have hL : HasLeftInv (G.comp (F.map1 g) (F.map1 f)) := hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (G.comp (F.map1 g) (F.map1 f)) :=
      hasRightInv_of_map2_compLax_eq_id hGF (hasRightInv_of_vcomp_isIso h2)
    have hGcomp : TwoCell.IsIso (G.comp (F.map1 g) (F.map1 f)) :=
      isIso_of_left_right_inv hL hR
    have hGFcomp : TwoCell.IsIso (G.map2 (F.comp g f)) :=
      isIso_of_vcomp_right_iso hGcomp h1
    exact isIso_of_map2_compLax_eq_id hFG hGFcomp
  · have h1 : TwoCell.IsIso (B.vcomp (G.map2 (F.id X)) (G.id (F.obj X))) := hGF_ps.2 X
    have h2 : TwoCell.IsIso (C.vcomp (F.map2 (G.id (F.obj X))) (F.id (G.obj (F.obj X)))) :=
      hFG_ps.2 (F.obj X)
    have hL : HasLeftInv (G.id (F.obj X)) := hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (G.id (F.obj X)) :=
      hasRightInv_of_map2_compLax_eq_id hGF (hasRightInv_of_vcomp_isIso h2)
    have hGid : TwoCell.IsIso (G.id (F.obj X)) := isIso_of_left_right_inv hL hR
    have hGFid : TwoCell.IsIso (G.map2 (F.id X)) := isIso_of_vcomp_right_iso hGid h1
    exact isIso_of_map2_compLax_eq_id hFG hGFid

private lemma isoRel_lax_iff_pseudo (B C : Bicategory) :
    IsoRel .lax B C ↔ IsoRel .pseudo B C := by
  constructor
  · rintro ⟨F, G, _, _, hGF, hFG⟩
    exact ⟨F, G, laxIso_isPseudo_left F G hGF hFG, laxIso_isPseudo_left G F hFG hGF, hGF, hFG⟩
  · rintro ⟨F, G, _, _, hGF, hFG⟩
    exact ⟨F, G, trivial, trivial, hGF, hFG⟩

/-- Any lax natural transformation that is an equivalence (via `CompIdMod`) is pseudonatural. -/
private lemma compIdMod_isPseudo_left {B C : Bicategory} {F G : LaxFunctor B C}
    (α : LaxTrans F G) (β : LaxTrans G F)
    (m : CompIdMod β α) (n : CompIdMod α β) : α.IsPseudo := by
  intro X Y f
  have hRHS_m : TwoCell.IsIso
      (C.vcomp (C.hcomp (m.app Y) (C.id2 (F.map1 f)))
        (C.vcomp (C.assocInv (β.app Y) (α.app Y) (F.map1 f))
          (C.vcomp (C.hcomp (C.id2 (β.app Y)) (α.nat f))
            (C.vcomp (C.assoc (β.app Y) (G.map1 f) (α.app X))
              (C.vcomp (C.hcomp (β.nat f) (C.id2 (α.app X)))
                (C.assocInv (F.map1 f) (β.app X) (α.app X))))))) := by
    rw [← m.nat f]
    exact isIso_vcomp
      (isIso_vcomp (isIso_leftUnitorInv (F.map1 f)) (isIso_rightUnitor (F.map1 f)))
      (isIso_hcomp (isIso_id2 (F.map1 f)) (m.isIso X))
  have hm1 := isIso_of_vcomp_left_iso (isIso_hcomp (m.isIso Y) (isIso_id2 (F.map1 f))) hRHS_m
  have hm2 := isIso_of_vcomp_left_iso (isIso_assocInv (β.app Y) (α.app Y) (F.map1 f)) hm1
  have hR_wh : HasRightInv (C.hcomp (C.id2 (β.app Y)) (α.nat f)) :=
    hasRightInv_of_vcomp_isIso hm2
  have hR : HasRightInv (α.nat f) :=
    reflect_hasRightInv_left (β.app Y) (α.app Y) (n.app Y) (n.isIso Y) hR_wh
  have hRHS_n : TwoCell.IsIso
      (C.vcomp (C.hcomp (n.app Y) (C.id2 (G.map1 f)))
        (C.vcomp (C.assocInv (α.app Y) (β.app Y) (G.map1 f))
          (C.vcomp (C.hcomp (C.id2 (α.app Y)) (β.nat f))
            (C.vcomp (C.assoc (α.app Y) (F.map1 f) (β.app X))
              (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
                (C.assocInv (G.map1 f) (α.app X) (β.app X))))))) := by
    rw [← n.nat f]
    exact isIso_vcomp
      (isIso_vcomp (isIso_leftUnitorInv (G.map1 f)) (isIso_rightUnitor (G.map1 f)))
      (isIso_hcomp (isIso_id2 (G.map1 f)) (n.isIso X))
  have hn1 : HasLeftInv (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
      (C.assocInv (G.map1 f) (α.app X) (β.app X))) := by
    have hA : TwoCell.IsIso
        (C.vcomp
          (C.vcomp (C.hcomp (n.app Y) (C.id2 (G.map1 f)))
            (C.vcomp (C.assocInv (α.app Y) (β.app Y) (G.map1 f))
              (C.vcomp (C.hcomp (C.id2 (α.app Y)) (β.nat f))
                (C.assoc (α.app Y) (F.map1 f) (β.app X)))))
          (C.vcomp (C.hcomp (α.nat f) (C.id2 (β.app X)))
            (C.assocInv (G.map1 f) (α.app X) (β.app X)))) := by
      simpa [C.vcomp_assoc] using hRHS_n
    exact hasLeftInv_of_vcomp_isIso hA
  have hL_wh : HasLeftInv (C.hcomp (α.nat f) (C.id2 (β.app X))) :=
    hasLeftInv_vcomp_right_iso (isIso_assocInv (G.map1 f) (α.app X) (β.app X)) hn1
  have hL : HasLeftInv (α.nat f) :=
    reflect_hasLeftInv_right (β.app X) (α.app X) (m.app X) (m.isIso X) hL_wh
  exact isIso_of_left_right_inv hL hR

private lemma equivRel_lax_trans_iff_pseudo (fFl : Flavor) (B C : Bicategory) :
    EquivRel fFl .lax B C ↔ EquivRel fFl .pseudo B C := by
  constructor
  · rintro ⟨e, ⟨hL, hR, _, _⟩, _, _⟩
    exact ⟨e, ⟨hL, hR,
      compIdMod_isPseudo_left e.unit e.unitInv e.unitLeft e.unitRight,
      compIdMod_isPseudo_left e.counit e.counitInv e.counitLeft e.counitRight⟩,
      compIdMod_isPseudo_left e.unitInv e.unit e.unitRight e.unitLeft,
      compIdMod_isPseudo_left e.counitInv e.counit e.counitRight e.counitLeft⟩
  · rintro ⟨e, ⟨hL, hR, _, _⟩, _, _⟩
    exact ⟨e, ⟨hL, hR, trivial, trivial⟩, trivial, trivial⟩

/-- A lax endofunctor equivalent to `idLax B` is automatically a pseudofunctor
    and reflects `HasRightInv` and `TwoCell.IsIso` on 2-cells. -/
private lemma laxEndo_equiv_id_isPseudo {B : Bicategory} (T : LaxFunctor B B)
    (α : LaxTrans (idLax B) T) (β : LaxTrans T (idLax B))
    (m : CompIdMod β α) (n : CompIdMod α β) :
    T.IsPseudo ∧
    (∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      HasRightInv (T.map2 μ) → HasRightInv μ) ∧
    (∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      TwoCell.IsIso (T.map2 μ) → TwoCell.IsIso μ) := by
  have hα : α.IsPseudo := compIdMod_isPseudo_left α β m n
  refine ⟨⟨fun {X Y Z} g f => ?_, fun X => ?_⟩, fun {X Y u v} μ hR => ?_,
    fun {X Y u v} μ hI => ?_⟩
  · have hEq := α.nat_comp g f
    have hRHS : TwoCell.IsIso
        (B.vcomp (B.hcomp (B.id2 (α.app Z)) ((idLax B).comp g f))
          (B.vcomp (B.assoc (α.app Z) ((idLax B).map1 g) ((idLax B).map1 f))
            (B.vcomp (B.hcomp (α.nat g) (B.id2 ((idLax B).map1 f)))
              (B.vcomp (B.assocInv (T.map1 g) (α.app Y) ((idLax B).map1 f))
                (B.vcomp (B.hcomp (B.id2 (T.map1 g)) (α.nat f))
                  (B.assoc (T.map1 g) (T.map1 f) (α.app X))))))) :=
      isIso_vcomp (isIso_hcomp (isIso_id2 _) (isIso_id2 _))
        (isIso_vcomp (isIso_assoc _ _ _)
          (isIso_vcomp (isIso_hcomp (hα g) (isIso_id2 _))
            (isIso_vcomp (isIso_assocInv _ _ _)
              (isIso_vcomp (isIso_hcomp (isIso_id2 _) (hα f)) (isIso_assoc _ _ _)))))
    rw [← hEq] at hRHS
    have hWh : TwoCell.IsIso (B.hcomp (T.comp g f) (B.id2 (α.app X))) :=
      isIso_of_vcomp_left_iso (hα (B.comp1 g f)) hRHS
    exact reflect_isIso_right (α.app X) (β.app X) (n.app X) (n.isIso X) hWh
  · have hEq := α.nat_id X
    have hRHS : TwoCell.IsIso
        (B.vcomp (B.hcomp (B.id2 (α.app X)) ((idLax B).id X))
          (B.vcomp (B.rightUnitorInv (α.app X)) (B.leftUnitor (α.app X)))) :=
      isIso_vcomp (isIso_hcomp (isIso_id2 _) (isIso_id2 _))
        (isIso_vcomp (isIso_rightUnitorInv _) (isIso_leftUnitor _))
    rw [← hEq] at hRHS
    have hWh : TwoCell.IsIso (B.hcomp (T.id X) (B.id2 (α.app X))) :=
      isIso_of_vcomp_left_iso (hα (B.id1 X)) hRHS
    exact reflect_isIso_right (α.app X) (β.app X) (n.app X) (n.isIso X) hWh
  · have hEq := α.nat_twoCell μ
    have h1 : HasRightInv (B.hcomp (T.map2 μ) (B.id2 (α.app X))) := by
      rcases hR with ⟨γ, hγ⟩
      exact ⟨B.hcomp γ (B.id2 (α.app X)), by rw [B.interchange, hγ, B.vcomp_id_left, B.hcomp_id]⟩
    have h2 : HasRightInv (B.vcomp (α.nat v) (B.hcomp (T.map2 μ) (B.id2 (α.app X)))) := by
      rcases hα v with ⟨invV, _, hVR⟩
      rcases h1 with ⟨γ, hγ⟩
      exact ⟨B.vcomp γ invV, by rw [B.vcomp_assoc, ← B.vcomp_assoc _ γ, hγ, B.vcomp_id_left, hVR]⟩
    rw [hEq] at h2
    have h3 : HasRightInv (B.hcomp (B.id2 (α.app Y)) μ) :=
      hasRightInv_vcomp_right_iso h2
    exact reflect_hasRightInv_left (α.app Y) (β.app Y) (m.app Y) (m.isIso Y) h3
  · have hEq := α.nat_twoCell μ
    have h1 : TwoCell.IsIso (B.vcomp (α.nat v) (B.hcomp (T.map2 μ) (B.id2 (α.app X)))) :=
      isIso_vcomp (hα v) (isIso_hcomp hI (isIso_id2 _))
    rw [hEq] at h1
    have h2 : TwoCell.IsIso (B.hcomp (B.id2 (α.app Y)) μ) :=
      isIso_of_vcomp_right_iso (hα u) h1
    exact reflect_isIso_left (α.app Y) (β.app Y) (m.app Y) (m.isIso Y) h2

private lemma biEquiv_fun_isPseudo {B C : Bicategory} (e : BiEquivData B C) :
    e.leftAdj.IsPseudo ∧ e.rightAdj.IsPseudo := by
  have hGF := laxEndo_equiv_id_isPseudo (compLax e.rightAdj e.leftAdj)
    e.unit e.unitInv e.unitLeft e.unitRight
  have hFG := laxEndo_equiv_id_isPseudo (compLax e.leftAdj e.rightAdj)
    e.counitInv e.counit e.counitRight e.counitLeft
  have hF_reflR : ∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      HasRightInv (e.leftAdj.map2 μ) → HasRightInv μ := by
    intro X Y u v μ hR
    apply hGF.2.1 μ
    rcases hR with ⟨γ, hγ⟩
    refine ⟨e.rightAdj.map2 γ, ?_⟩
    change B.vcomp (e.rightAdj.map2 (e.leftAdj.map2 μ)) (e.rightAdj.map2 γ) =
      B.id2 (e.rightAdj.map1 (e.leftAdj.map1 v))
    rw [← e.rightAdj.map2_vcomp, hγ, e.rightAdj.map2_id]
  have hG_reflI : ∀ {X Y : C.Obj} {u v : C.Hom X Y} (μ : C.TwoCell u v),
      TwoCell.IsIso (e.rightAdj.map2 μ) → TwoCell.IsIso μ := by
    intro X Y u v μ hI
    apply hFG.2.2 μ
    rcases hI with ⟨γ, hL, hR⟩
    refine ⟨e.leftAdj.map2 γ, ?_, ?_⟩
    · change C.vcomp (e.leftAdj.map2 γ) (e.leftAdj.map2 (e.rightAdj.map2 μ)) =
        C.id2 (e.leftAdj.map1 (e.rightAdj.map1 u))
      rw [← e.leftAdj.map2_vcomp, hL, e.leftAdj.map2_id]
    · change C.vcomp (e.leftAdj.map2 (e.rightAdj.map2 μ)) (e.leftAdj.map2 γ) =
        C.id2 (e.leftAdj.map1 (e.rightAdj.map1 v))
      rw [← e.leftAdj.map2_vcomp, hR, e.leftAdj.map2_id]
  have hG_reflR : ∀ {X Y : C.Obj} {u v : C.Hom X Y} (μ : C.TwoCell u v),
      HasRightInv (e.rightAdj.map2 μ) → HasRightInv μ := by
    intro X Y u v μ hR
    apply hFG.2.1 μ
    rcases hR with ⟨γ, hγ⟩
    refine ⟨e.leftAdj.map2 γ, ?_⟩
    change C.vcomp (e.leftAdj.map2 (e.rightAdj.map2 μ)) (e.leftAdj.map2 γ) =
      C.id2 (e.leftAdj.map1 (e.rightAdj.map1 v))
    rw [← e.leftAdj.map2_vcomp, hγ, e.leftAdj.map2_id]
  have hF_reflI : ∀ {X Y : B.Obj} {u v : B.Hom X Y} (μ : B.TwoCell u v),
      TwoCell.IsIso (e.leftAdj.map2 μ) → TwoCell.IsIso μ := by
    intro X Y u v μ hI
    apply hGF.2.2 μ
    rcases hI with ⟨γ, hL, hR⟩
    refine ⟨e.rightAdj.map2 γ, ?_, ?_⟩
    · change B.vcomp (e.rightAdj.map2 γ) (e.rightAdj.map2 (e.leftAdj.map2 μ)) =
        B.id2 (e.rightAdj.map1 (e.leftAdj.map1 u))
      rw [← e.rightAdj.map2_vcomp, hL, e.rightAdj.map2_id]
    · change B.vcomp (e.rightAdj.map2 (e.leftAdj.map2 μ)) (e.rightAdj.map2 γ) =
        B.id2 (e.rightAdj.map1 (e.leftAdj.map1 v))
      rw [← e.rightAdj.map2_vcomp, hR, e.rightAdj.map2_id]
  refine ⟨⟨fun {X Y Z} g f => ?_, fun X => ?_⟩, ⟨fun {X Y Z} g f => ?_, fun X => ?_⟩⟩
  · have h1 := hGF.1.1 g f
    have h2 := hFG.1.1 (e.leftAdj.map1 g) (e.leftAdj.map1 f)
    have hL : HasLeftInv (e.rightAdj.comp (e.leftAdj.map1 g) (e.leftAdj.map1 f)) :=
      hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (e.rightAdj.comp (e.leftAdj.map1 g) (e.leftAdj.map1 f)) :=
      hF_reflR _ (hasRightInv_of_vcomp_isIso h2)
    have hGcomp := isIso_of_left_right_inv hL hR
    exact hG_reflI _ (isIso_of_vcomp_right_iso hGcomp h1)
  · have h1 := hGF.1.2 X
    have h2 := hFG.1.2 (e.leftAdj.obj X)
    have hL : HasLeftInv (e.rightAdj.id (e.leftAdj.obj X)) := hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (e.rightAdj.id (e.leftAdj.obj X)) :=
      hF_reflR _ (hasRightInv_of_vcomp_isIso h2)
    have hGid := isIso_of_left_right_inv hL hR
    exact hG_reflI _ (isIso_of_vcomp_right_iso hGid h1)
  · have h1 := hFG.1.1 g f
    have h2 := hGF.1.1 (e.rightAdj.map1 g) (e.rightAdj.map1 f)
    have hL : HasLeftInv (e.leftAdj.comp (e.rightAdj.map1 g) (e.rightAdj.map1 f)) :=
      hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (e.leftAdj.comp (e.rightAdj.map1 g) (e.rightAdj.map1 f)) :=
      hG_reflR _ (hasRightInv_of_vcomp_isIso h2)
    have hFcomp := isIso_of_left_right_inv hL hR
    exact hF_reflI _ (isIso_of_vcomp_right_iso hFcomp h1)
  · have h1 := hFG.1.2 X
    have h2 := hGF.1.2 (e.rightAdj.obj X)
    have hL : HasLeftInv (e.leftAdj.id (e.rightAdj.obj X)) := hasLeftInv_of_vcomp_isIso h1
    have hR : HasRightInv (e.leftAdj.id (e.rightAdj.obj X)) :=
      hG_reflR _ (hasRightInv_of_vcomp_isIso h2)
    have hFid := isIso_of_left_right_inv hL hR
    exact hF_reflI _ (isIso_of_vcomp_right_iso hFid h1)

private lemma equivRel_lax_fun_iff_pseudo (tFl : Flavor) (B C : Bicategory) :
    EquivRel .lax tFl B C ↔ EquivRel .pseudo tFl B C := by
  constructor
  · rintro ⟨e, ⟨_, _, hU, hC⟩, hUi, hCi⟩
    have hP := biEquiv_fun_isPseudo e
    exact ⟨e, ⟨hP.1, hP.2, hU, hC⟩, hUi, hCi⟩
  · rintro ⟨e, ⟨_, _, hU, hC⟩, hUi, hCi⟩
    exact ⟨e, ⟨trivial, trivial, hU, hC⟩, hUi, hCi⟩

/-! ## Section 3: Part 2 — Complete Implication Hierarchy -/

private lemma laxFunctor_hasFlavor_mono {B C : Bicategory} {F : LaxFunctor B C}
    {f1 f2 : Flavor} (hle : Flavor.le f1 f2) (h : F.HasFlavor f1) : F.HasFlavor f2 := by
  cases f1 <;> cases f2
  · exact h
  · exact laxFunctor_isStrict_imp_isPseudo h
  · exact trivial
  · exact False.elim hle
  · exact h
  · exact trivial
  · exact False.elim hle
  · exact False.elim hle
  · exact trivial

private lemma laxTrans_hasFlavor_mono {B C : Bicategory} {F G : LaxFunctor B C}
    {α : LaxTrans F G} {t1 t2 : Flavor} (hle : Flavor.le t1 t2) (h : α.HasFlavor t1) :
    α.HasFlavor t2 := by
  cases t1 <;> cases t2
  · exact h
  · exact laxTrans_isStrict_imp_isPseudo h
  · exact trivial
  · exact False.elim hle
  · exact h
  · exact trivial
  · exact False.elim hle
  · exact False.elim hle
  · exact trivial

private lemma compLax_id_id (B : Bicategory) : compLax (idLax B) (idLax B) = idLax B := by
  cases B with
  | mk Obj Hom TwoCell id1 comp1 id2 vcomp hcomp vcomp_id_left vcomp_id_right vcomp_assoc
       hcomp_id interchange assoc assocInv assoc_inv_left assoc_inv_right assoc_nat
       leftUnitor leftUnitorInv leftUnitor_inv_left leftUnitor_inv_right leftUnitor_nat
       rightUnitor rightUnitorInv rightUnitor_inv_left rightUnitor_inv_right rightUnitor_nat
       pentagon triangle =>
    unfold compLax idLax
    simp only [vcomp_id_left]

private lemma eq_imp_strictIso (B C : Bicategory) (h : B = C) : IsoRel .strict B C := by
  subst h
  exact ⟨idLax B, idLax B, idLax_isStrict B, idLax_isStrict B, compLax_id_id B, compLax_id_id B⟩

/-- Kelly's coherence lemma: `leftUnitor (g ∘ f) • assoc (id1 Z) g f = leftUnitor g * id2 f`. -/
private lemma leftUnitor_comp {B : Bicategory} {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f) =
      B.hcomp (B.leftUnitor g) (B.id2 f) := by
  have hCancelL : ∀ {u v : B.Hom X Z} (α β : B.TwoCell u v),
      B.hcomp (B.id2 (B.id1 Z)) α = B.hcomp (B.id2 (B.id1 Z)) β → α = β := by
    intro u v α β heq
    have h1 := congrArg (B.vcomp (B.leftUnitor v)) heq
    rw [B.leftUnitor_nat, B.leftUnitor_nat] at h1
    have h2 := congrArg (fun t => B.vcomp t (B.leftUnitorInv u)) h1
    simpa [B.vcomp_assoc, B.leftUnitor_inv_right, B.vcomp_id_right] using h2
  apply hCancelL
  have hStep :
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
          (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.hcomp (B.leftUnitor g) (B.id2 f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
          (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
    have hSplit : B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)) =
        B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
          (B.hcomp (B.id2 (B.id1 Z)) (B.assoc (B.id1 Z) g f)) := by
      rw [B.interchange, B.vcomp_id_left]
    calc
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f)))
          (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
            (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)))
        = B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
            (B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.assoc (B.id1 Z) g f))
              (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
                (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)))) := by
          rw [hSplit, B.vcomp_assoc]
      _ = B.vcomp (B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor (B.comp1 g f)))
            (B.assoc (B.id1 Z) (B.id1 Z) (B.comp1 g f)))
            (B.assoc (B.comp1 (B.id1 Z) (B.id1 Z)) g f) := by
          rw [B.pentagon, ← B.vcomp_assoc]
      _ = B.vcomp (B.hcomp (B.rightUnitor (B.id1 Z)) (B.id2 (B.comp1 g f)))
            (B.assoc (B.comp1 (B.id1 Z) (B.id1 Z)) g f) := by
          rw [B.triangle]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.hcomp (B.hcomp (B.rightUnitor (B.id1 Z)) (B.id2 g)) (B.id2 f)) := by
          have ha := B.assoc_nat (B.rightUnitor (B.id1 Z)) (B.id2 g) (B.id2 f)
          rw [B.hcomp_id] at ha
          exact ha.symm
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor g)) (B.id2 f))
              (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
          rw [← B.triangle (B.id1 Z) g, B.interchange, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.assoc (B.id1 Z) g f)
            (B.hcomp (B.hcomp (B.id2 (B.id1 Z)) (B.leftUnitor g)) (B.id2 f)))
            (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)) := by
          rw [B.vcomp_assoc]
      _ = B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.hcomp (B.leftUnitor g) (B.id2 f)))
            (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
              (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
          rw [B.assoc_nat, B.vcomp_assoc]
  have hInv : TwoCell.IsIso
      (B.vcomp (B.assoc (B.id1 Z) (B.comp1 (B.id1 Z) g) f)
        (B.hcomp (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) :=
    isIso_vcomp (isIso_assoc _ _ _) (isIso_hcomp (isIso_assoc _ _ _) (isIso_id2 _))
  rcases hInv with ⟨γ, _, hR⟩
  have h2 := congrArg (fun t => B.vcomp t γ) hStep
  rw [B.vcomp_assoc, hR, B.vcomp_id_right, B.vcomp_assoc, hR, B.vcomp_id_right] at h2
  exact h2

/-- Kelly's coherence lemma: `rightUnitor (g ∘ f) = (id2 g * rightUnitor f) • assoc g f (id1 X)`. -/
private lemma rightUnitor_comp {B : Bicategory} {X Y Z : B.Obj}
    (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)) =
      B.rightUnitor (B.comp1 g f) := by
  have hCancelR : ∀ {u v : B.Hom X Z} (α β : B.TwoCell u v),
      B.hcomp α (B.id2 (B.id1 X)) = B.hcomp β (B.id2 (B.id1 X)) → α = β := by
    intro u v α β heq
    have h1 := congrArg (B.vcomp (B.rightUnitor v)) heq
    rw [B.rightUnitor_nat, B.rightUnitor_nat] at h1
    have h2 := congrArg (fun t => B.vcomp t (B.rightUnitorInv u)) h1
    simpa [B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right] using h2
  apply hCancelR
  have hStep :
      B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))
          (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
      B.vcomp (B.hcomp (B.rightUnitor (B.comp1 g f)) (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) := by
    have hTri1 : B.vcomp (B.hcomp (B.rightUnitor (B.comp1 g f)) (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
        B.hcomp (B.id2 (B.comp1 g f)) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hTri2 : B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
        (B.assocInv f (B.id1 X) (B.id1 X)) =
        B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    rw [hTri1]
    have hPent :
        B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
          (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)) =
        B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
          (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
            (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
      have hp := B.pentagon g f (B.id1 X) (B.id1 X)
      calc
        B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
            (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))
          = B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
              (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                (B.vcomp
                  (B.vcomp (B.hcomp (B.id2 g) (B.assoc f (B.id1 X) (B.id1 X)))
                    (B.vcomp (B.assoc g (B.comp1 f (B.id1 X)) (B.id1 X))
                      (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))))
                  (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X)))) := by
            rw [← B.vcomp_assoc (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))),
              ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))),
              B.interchange, B.vcomp_id_left, B.assoc_inv_left, B.hcomp_id, B.vcomp_id_left,
              ← B.vcomp_assoc (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)),
              ← B.vcomp_assoc (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)),
              B.assoc_inv_left, B.vcomp_id_left]
        _ = B.vcomp (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
              (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
            rw [hp, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    calc
      B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))
          (B.id2 (B.id1 X)))
        (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))
        = B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
            (B.vcomp (B.hcomp (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
              (B.assocInv (B.comp1 g f) (B.id1 X) (B.id1 X))) := by
          rw [← B.vcomp_assoc, B.interchange, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
            (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)))
            (B.vcomp (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          rw [hPent, ← B.vcomp_assoc]
      _ = B.vcomp (B.assocInv g f (B.id1 X))
            (B.vcomp (B.vcomp (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X))))
                (B.hcomp (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          have ha : B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
              (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X)) =
              B.vcomp (B.assocInv g f (B.id1 X))
                (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))) := by
            have h0 := B.assoc_nat (B.id2 g) (B.rightUnitor f) (B.id2 (B.id1 X))
            calc
              B.vcomp (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                  (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))
                = B.vcomp (B.assocInv g f (B.id1 X))
                    (B.vcomp (B.vcomp (B.assoc g f (B.id1 X))
                        (B.hcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.id2 (B.id1 X))))
                      (B.assocInv g (B.comp1 f (B.id1 X)) (B.id1 X))) := by
                  rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
              _ = B.vcomp (B.assocInv g f (B.id1 X))
                    (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))) := by
                  rw [h0, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
          rw [ha, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.hcomp (B.rightUnitor f) _))]
      _ = B.vcomp (B.assocInv g f (B.id1 X))
            (B.vcomp (B.hcomp (B.id2 g) (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X))))
              (B.assoc g f (B.comp1 (B.id1 X) (B.id1 X)))) := by
          rw [B.interchange, B.vcomp_id_left, hTri2]
      _ = B.hcomp (B.id2 (B.comp1 g f)) (B.leftUnitor (B.id1 X)) := by
          have h0 := B.assoc_nat (B.id2 g) (B.id2 f) (B.leftUnitor (B.id1 X))
          rw [B.hcomp_id] at h0
          rw [← h0, ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
  have h2 := congrArg (fun t => B.vcomp t (B.assoc (B.comp1 g f) (B.id1 X) (B.id1 X))) hStep
  simpa [B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_right] using h2

/-- Kelly's coherence lemma: `leftUnitor (id1 X) = rightUnitor (id1 X)`. -/
private lemma leftUnitor_eq_rightUnitor_id1 {B : Bicategory} (X : B.Obj) :
    B.leftUnitor (B.id1 X) = B.rightUnitor (B.id1 X) := by
  have h1 : B.hcomp (B.id2 (B.id1 X)) (B.leftUnitor (B.id1 X)) =
      B.leftUnitor (B.comp1 (B.id1 X) (B.id1 X)) := by
    have hnat := B.leftUnitor_nat (B.leftUnitor (B.id1 X))
    have h2 := congrArg (B.vcomp (B.leftUnitorInv (B.id1 X))) hnat
    simpa [← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left] using h2
  have h2 : B.hcomp (B.leftUnitor (B.id1 X)) (B.id2 (B.id1 X)) =
      B.hcomp (B.rightUnitor (B.id1 X)) (B.id2 (B.id1 X)) := by
    rw [← leftUnitor_comp (B.id1 X) (B.id1 X), ← h1, B.triangle]
  have h3 := congrArg (B.vcomp (B.rightUnitor (B.id1 X))) h2
  rw [B.rightUnitor_nat, B.rightUnitor_nat] at h3
  have h4 := congrArg (fun t => B.vcomp t (B.rightUnitorInv (B.comp1 (B.id1 X) (B.id1 X)))) h3
  simpa [B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right] using h4

/-- Identity lax transformation on `idLax B`. -/
private def idTransId (B : Bicategory) : LaxTrans (idLax B) (idLax B) where
  app := fun X => B.id1 X
  nat := fun f => B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)
  nat_twoCell := fun {X Y} {f g} α => by
    change B.vcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.hcomp α (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
    rw [B.vcomp_assoc, B.rightUnitor_nat, ← B.vcomp_assoc]
    have hL : B.vcomp (B.leftUnitorInv g) α =
        B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f) := by
      calc
        B.vcomp (B.leftUnitorInv g) α
          = B.vcomp (B.leftUnitorInv g)
              (B.vcomp (B.vcomp α (B.leftUnitor f)) (B.leftUnitorInv f)) := by
            rw [B.vcomp_assoc, B.leftUnitor_inv_right, B.vcomp_id_right]
        _ = B.vcomp (B.leftUnitorInv g)
              (B.vcomp (B.vcomp (B.leftUnitor g) (B.hcomp (B.id2 (B.id1 Y)) α))
                (B.leftUnitorInv f)) := by
            rw [← B.leftUnitor_nat]
        _ = B.vcomp (B.hcomp (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f) := by
            rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
    rw [hL, B.vcomp_assoc]
  nat_comp := fun {X Y Z} g f => by
    change B.vcomp (B.vcomp (B.leftUnitorInv (B.comp1 g f)) (B.rightUnitor (B.comp1 g f)))
        (B.hcomp (B.id2 (B.comp1 g f)) (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 Z)) (B.id2 (B.comp1 g f)))
        (B.vcomp (B.assoc (B.id1 Z) g f)
          (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.id2 f))
            (B.vcomp (B.assocInv g (B.id1 Y) f)
              (B.vcomp (B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                (B.assoc g f (B.id1 X))))))
    rw [B.hcomp_id, B.hcomp_id, B.vcomp_id_left, B.vcomp_id_right]
    have hLUinv : B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f)) =
        B.leftUnitorInv (B.comp1 g f) := by
      have h1 := leftUnitor_comp g f
      calc
        B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f))
          = B.vcomp (B.leftUnitorInv (B.comp1 g f))
              (B.vcomp (B.vcomp (B.leftUnitor (B.comp1 g f)) (B.assoc (B.id1 Z) g f))
                (B.hcomp (B.leftUnitorInv g) (B.id2 f))) := by
            rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
        _ = B.leftUnitorInv (B.comp1 g f) := by
            rw [h1, B.interchange, B.leftUnitor_inv_right, B.vcomp_id_left,
              B.hcomp_id, B.vcomp_id_right]
    have hTri : B.vcomp (B.hcomp (B.rightUnitor g) (B.id2 f)) (B.assocInv g (B.id1 Y) f) =
        B.hcomp (B.id2 g) (B.leftUnitor f) := by
      rw [← B.triangle g f, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hInt2 : B.vcomp (B.hcomp (B.id2 g) (B.leftUnitorInv f))
        (B.hcomp (B.id2 g) (B.rightUnitor f)) =
        B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) := by
      rw [B.interchange, B.vcomp_id_left]
    calc
      B.vcomp (B.leftUnitorInv (B.comp1 g f)) (B.rightUnitor (B.comp1 g f))
        = B.vcomp (B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp (B.leftUnitorInv g) (B.id2 f)))
            (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X))) := by
          rw [hLUinv, rightUnitor_comp]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.leftUnitorInv g) (B.id2 f))
              (B.vcomp (B.hcomp (B.id2 g) (B.leftUnitor f))
                (B.vcomp (B.hcomp (B.id2 g) (B.leftUnitorInv f))
                  (B.vcomp (B.hcomp (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)))))) := by
          rw [← B.vcomp_assoc (B.hcomp (B.id2 g) (B.leftUnitor f)), B.interchange,
            B.vcomp_id_left, B.leftUnitor_inv_right, B.hcomp_id, B.vcomp_id_left, B.vcomp_assoc]
      _ = B.vcomp (B.assoc (B.id1 Z) g f)
            (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv g) (B.rightUnitor g)) (B.id2 f))
              (B.vcomp (B.assocInv g (B.id1 Y) f)
                (B.vcomp (B.hcomp (B.id2 g) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                  (B.assoc g f (B.id1 X))))) := by
          rw [← hTri, ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv g) (B.id2 f)),
            ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv g) (B.id2 f)), B.interchange,
            B.vcomp_id_left, B.vcomp_assoc,
            ← B.vcomp_assoc (B.hcomp (B.id2 g) (B.leftUnitorInv f)), hInt2]
  nat_id := fun X => by
    change B.vcomp (B.vcomp (B.leftUnitorInv (B.id1 X)) (B.rightUnitor (B.id1 X)))
        (B.hcomp (B.id2 (B.id1 X)) (B.id2 (B.id1 X))) =
      B.vcomp (B.hcomp (B.id2 (B.id1 X)) (B.id2 (B.id1 X)))
        (B.vcomp (B.rightUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)))
    rw [B.hcomp_id, B.vcomp_id_right, B.vcomp_id_left, ← leftUnitor_eq_rightUnitor_id1 X]
    have hL : B.vcomp (B.leftUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)) =
        B.id2 (B.comp1 (B.id1 X) (B.id1 X)) := B.leftUnitor_inv_left _
    have hR : B.vcomp (B.rightUnitorInv (B.id1 X)) (B.leftUnitor (B.id1 X)) =
        B.id2 (B.comp1 (B.id1 X) (B.id1 X)) := by
      rw [leftUnitor_eq_rightUnitor_id1 X, B.rightUnitor_inv_left]
    rw [hL, hR]

private lemma idTransId_isPseudo (B : Bicategory) : (idTransId B).IsPseudo :=
  fun f => isIso_vcomp (isIso_leftUnitorInv f) (isIso_rightUnitor f)

private lemma idTransId_isStrict {B : Bicategory} (hB : B.IsStrictlyUnital) :
    (idTransId B).IsStrict := by
  intro X Y f
  rcases hB.1 f with ⟨hL, hLU⟩
  rcases hB.2 f with ⟨hR, hRU⟩
  have hLUinv : B.leftUnitorInv f = eqToTwoCell hL.symm := by
    have h2 : B.vcomp (B.leftUnitor f) (eqToTwoCell hL.symm) = B.id2 f := by
      rw [hLU, eqToTwoCell_vcomp]
      rfl
    calc
      B.leftUnitorInv f = B.vcomp (B.leftUnitorInv f) (B.id2 f) := (B.vcomp_id_right _).symm
      _ = B.vcomp (B.leftUnitorInv f) (B.vcomp (B.leftUnitor f) (eqToTwoCell hL.symm)) := by
          rw [h2]
      _ = eqToTwoCell hL.symm := by rw [← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
  refine ⟨hR.trans hL.symm, ?_⟩
  change B.vcomp (B.leftUnitorInv f) (B.rightUnitor f) = eqToTwoCell (hR.trans hL.symm)
  rw [hLUinv, hRU, eqToTwoCell_vcomp]

/-- The canonical invertible modification `idTransId B ∘ idTransId B ≅ idTransId B`. -/
private def idCompIdMod (B : Bicategory) : CompIdMod (idTransId B) (idTransId B) where
  app := fun X => B.leftUnitor (B.id1 X)
  isIso := fun X => isIso_leftUnitor (B.id1 X)
  nat := fun {X Y} f => by
    change B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
        (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X))) =
      B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
        (B.vcomp (B.assocInv (B.id1 Y) (B.id1 Y) f)
          (B.vcomp (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
            (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
              (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                (B.assocInv f (B.id1 X) (B.id1 X))))))
    have hLUinv : B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
        (B.assocInv (B.id1 Y) (B.id1 Y) f) = B.leftUnitor (B.comp1 (B.id1 Y) f) := by
      rw [← leftUnitor_comp (B.id1 Y) f, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hTriX : B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
        (B.assocInv f (B.id1 X) (B.id1 X)) = B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle f (B.id1 X), B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hRU : B.vcomp (B.leftUnitor (B.comp1 f (B.id1 X))) (B.assoc (B.id1 Y) f (B.id1 X)) =
        B.hcomp (B.leftUnitor f) (B.id2 (B.id1 X)) := leftUnitor_comp f (B.id1 X)
    calc
      B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
          (B.hcomp (B.id2 f) (B.leftUnitor (B.id1 X)))
        = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.hcomp (B.rightUnitor f) (B.id2 (B.id1 X)))
              (B.assocInv f (B.id1 X) (B.id1 X))) := by
          rw [hTriX]
      _ = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.vcomp (B.hcomp (B.leftUnitor f) (B.id2 (B.id1 X)))
                (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X))))
              (B.assocInv f (B.id1 X) (B.id1 X))) := by
          rw [B.interchange, B.vcomp_id_left, ← B.vcomp_assoc (B.leftUnitor f),
            B.leftUnitor_inv_right, B.vcomp_id_left]
      _ = B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
            (B.vcomp (B.leftUnitor (B.comp1 f (B.id1 X)))
              (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
                (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                  (B.assocInv f (B.id1 X) (B.id1 X))))) := by
          rw [← hRU, B.vcomp_assoc (B.leftUnitor _), B.vcomp_assoc (B.leftUnitor _),
            B.vcomp_assoc (B.assoc _ _ _)]
      _ = B.vcomp (B.vcomp (B.leftUnitor (B.comp1 (B.id1 Y) f))
              (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))))
            (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
              (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                (B.assocInv f (B.id1 X) (B.id1 X)))) := by
          rw [← B.vcomp_assoc, B.leftUnitor_nat]
      _ = B.vcomp (B.hcomp (B.leftUnitor (B.id1 Y)) (B.id2 f))
            (B.vcomp (B.assocInv (B.id1 Y) (B.id1 Y) f)
              (B.vcomp (B.hcomp (B.id2 (B.id1 Y)) (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)))
                (B.vcomp (B.assoc (B.id1 Y) f (B.id1 X))
                  (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.id2 (B.id1 X)))
                    (B.assocInv f (B.id1 X) (B.id1 X)))))) := by
          rw [← hLUinv, B.vcomp_assoc, B.vcomp_assoc]

private def transportTwoCell {C : Bicategory} {X1 X2 Y1 Y2 : C.Obj}
    (hX : X1 = X2) (hY : Y1 = Y2)
    {f1 g1 : C.Hom X1 Y1} {f2 g2 : C.Hom X2 Y2}
    (hf : HEq f1 f2) (hg : HEq g1 g2)
    (α : C.TwoCell f1 g1) : C.TwoCell f2 g2 := by
  subst hX; subst hY
  have hf' : f1 = f2 := eq_of_heq hf
  have hg' : g1 = g2 := eq_of_heq hg
  subst hf'; subst hg'
  exact α

private lemma isIso_transportTwoCell {C : Bicategory} {X1 X2 Y1 Y2 : C.Obj}
    (hX : X1 = X2) (hY : Y1 = Y2)
    {f1 g1 : C.Hom X1 Y1} {f2 g2 : C.Hom X2 Y2}
    (hf : HEq f1 f2) (hg : HEq g1 g2)
    {α : C.TwoCell f1 g1} (hα : TwoCell.IsIso α) :
    TwoCell.IsIso (transportTwoCell hX hY hf hg α) := by
  subst hX; subst hY
  have hf' : f1 = f2 := eq_of_heq hf
  have hg' : g1 = g2 := eq_of_heq hg
  subst hf'; subst hg'
  exact hα

/-- Constructive inverse of `F.id X` for a bicategory isomorphism `(F, G)`. -/
private lemma isoRel_imp_equivRel_general {B C : Bicategory} {fFl tFl : Flavor}
    (hIso : IsoRel fFl B C)
    (htB : (idTransId B).HasFlavor tFl) (htC : (idTransId C).HasFlavor tFl) :
    EquivRel fFl tFl B C := by
  rcases hIso with ⟨F, G, hF, hG, hGF, hFG⟩
  have hGp : G.IsPseudo := laxIso_isPseudo_left G F hFG hGF
  have hFp : F.IsPseudo := laxIso_isPseudo_left F G hGF hFG
  have hObjB : ∀ X : B.Obj, G.obj (F.obj X) = X := fun X =>
    congrFun (congrArg LaxFunctor.obj hGF) X
  have hObjC : ∀ Y : C.Obj, F.obj (G.obj Y) = Y := fun Y =>
    congrFun (congrArg LaxFunctor.obj hFG) Y
  -- Pack unit, counit, inverses, modifications, and triangle isos via transport
  have hBuild : ∀ (T1 : LaxFunctor B B) (T2 : LaxFunctor C C),
      T1 = idLax B → T2 = idLax C →
      ∃ (u : LaxTrans (idLax B) T1) (ui : LaxTrans T1 (idLax B))
        (c : LaxTrans T2 (idLax C)) (ci : LaxTrans (idLax C) T2)
        (_ : CompIdMod ui u) (_ : CompIdMod u ui)
        (_ : CompIdMod ci c) (_ : CompIdMod c ci)
        (tL : ∀ (X : B.Obj) (hL : F.obj (T1.obj X) = T2.obj (F.obj X)),
          C.TwoCell (C.comp1 (c.app (F.obj X)) (hL ▸ F.map1 (u.app X))) (C.id1 (F.obj X)))
        (tR : ∀ (Y : C.Obj) (hR : T1.obj (G.obj Y) = G.obj (T2.obj Y)),
          B.TwoCell (B.comp1 (G.map1 (c.app Y)) (hR ▸ u.app (G.obj Y))) (B.id1 (G.obj Y))),
        u.HasFlavor tFl ∧ ui.HasFlavor tFl ∧ c.HasFlavor tFl ∧ ci.HasFlavor tFl ∧
        (∀ X hL, TwoCell.IsIso (tL X hL)) ∧ (∀ Y hR, TwoCell.IsIso (tR Y hR)) := by
    intro T1 T2 h1 h2
    subst h1
    subst h2
    let invFid : ∀ X : B.Obj, C.TwoCell (F.map1 (B.id1 X)) (C.id1 (F.obj X)) := fun X =>
      transportTwoCell (hObjC (F.obj X)) (hObjC (F.obj X))
        (by
          have hGen : ∀ (X' : B.Obj), X' = X → HEq (F.map1 (B.id1 X')) (F.map1 (B.id1 X)) := by
            intro X' hX; subst hX; rfl
          exact hGen (G.obj (F.obj X)) (hObjB X))
        (by
          have hGen : ∀ (H : LaxFunctor C C), H = idLax C →
              HEq (H.map1 (C.id1 (F.obj X))) (C.id1 (F.obj X)) := by
            intro H hH; subst hH; rfl
          exact hGen (compLax F G) hFG)
        (F.map2 (G.id (F.obj X)))
    let invGid : ∀ Y : C.Obj, B.TwoCell (G.map1 (C.id1 Y)) (B.id1 (G.obj Y)) := fun Y =>
      transportTwoCell (hObjB (G.obj Y)) (hObjB (G.obj Y))
        (by
          have hGen : ∀ (Y' : C.Obj), Y' = Y → HEq (G.map1 (C.id1 Y')) (G.map1 (C.id1 Y)) := by
            intro Y' hY; subst hY; rfl
          exact hGen (F.obj (G.obj Y)) (hObjC Y))
        (by
          have hGen : ∀ (H : LaxFunctor B B), H = idLax B →
              HEq (H.map1 (B.id1 (G.obj Y))) (B.id1 (G.obj Y)) := by
            intro H hH; subst hH; rfl
          exact hGen (compLax G F) hGF)
        (G.map2 (F.id (G.obj Y)))
    refine ⟨idTransId B, idTransId B, idTransId C, idTransId C,
      idCompIdMod B, idCompIdMod B, idCompIdMod C, idCompIdMod C,
      fun X _ => C.vcomp (C.leftUnitor (C.id1 (F.obj X)))
        (C.hcomp (C.id2 (C.id1 (F.obj X))) (invFid X)),
      fun Y _ => B.vcomp (B.rightUnitor (B.id1 (G.obj Y)))
        (B.hcomp (invGid Y) (B.id2 (B.id1 (G.obj Y)))),
      htB, htB, htC, htC,
      fun X _ => isIso_vcomp (isIso_leftUnitor _)
        (isIso_hcomp (isIso_id2 _)
          (isIso_transportTwoCell _ _ _ _ (isIso_map2 F (hGp.2 (F.obj X))))),
      fun Y _ => isIso_vcomp (isIso_rightUnitor _)
        (isIso_hcomp
          (isIso_transportTwoCell _ _ _ _ (isIso_map2 G (hFp.2 (G.obj Y))))
          (isIso_id2 _))⟩
  rcases hBuild (compLax G F) (compLax F G) hGF hFG with
    ⟨u, ui, c, ci, uL, uR, cL, cR, tL, tR, hu, hui, hc, hci, htL, htR⟩
  exact ⟨{
    leftAdj := F
    rightAdj := G
    unit := u
    counit := c
    triLeft := fun X => tL X rfl
    triLeftIso := fun X => htL X rfl
    triRight := fun Y => tR Y rfl
    triRightIso := fun Y => htR Y rfl
    unitInv := ui
    counitInv := ci
    unitLeft := uL
    unitRight := uR
    counitLeft := cL
    counitRight := cR
  }, ⟨hF, hG, hu, hc⟩, hui, hci⟩

/-! ## Section 4: Part 3 — Concrete Separating Bicategories & Incomparabilities -/

/-! ### 4a. `StrictIso` does not imply `Eq` -/

private def Arr01Hom : Bool → Bool → Type
  | false, false => PUnit
  | false, true => PUnit
  | true, false => Empty
  | true, true => PUnit

private def Arr01Comp : {X Y Z : Bool} → Arr01Hom Y Z → Arr01Hom X Y → Arr01Hom X Z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, _, _ => PUnit.unit
  | false, true, false, e, _ => Empty.elim e
  | false, true, true, _, _ => PUnit.unit
  | true, false, false, _, e => Empty.elim e
  | true, false, true, _, e => Empty.elim e
  | true, true, false, e, _ => Empty.elim e
  | true, true, true, _, _ => PUnit.unit

private def Arr01Id : (X : Bool) → Arr01Hom X X
  | false => PUnit.unit
  | true => PUnit.unit

private lemma Arr01Hom_subsingleton {X Y : Bool} (f g : Arr01Hom X Y) : f = g := by
  cases X <;> cases Y
  · cases f; cases g; rfl
  · cases f; cases g; rfl
  · exact Empty.elim f
  · cases f; cases g; rfl

/-- The walking arrow bicategory `false → true` (strict, locally discrete). -/
private def B_arr01 : Bicategory where
  Obj := Bool
  Hom := Arr01Hom
  TwoCell := fun f g => PLift (f = g)
  id1 := Arr01Id
  comp1 := Arr01Comp
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  hcomp := fun β α => ⟨by rw [α.down, β.down]⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨Arr01Hom_subsingleton _ _⟩
  assocInv := fun h g f => ⟨Arr01Hom_subsingleton _ _⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨Arr01Hom_subsingleton _ _⟩
  leftUnitorInv := fun f => ⟨Arr01Hom_subsingleton _ _⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨Arr01Hom_subsingleton _ _⟩
  rightUnitorInv := fun f => ⟨Arr01Hom_subsingleton _ _⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma plift_eq_ext {P : Prop} (a b : PLift P) : a = b := by
  cases a; cases b; rfl

private lemma laxFunctor_ext {B C : Bicategory} (F G : LaxFunctor B C)
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap1 : ∀ {X Y} (f : B.Hom X Y), HEq (F.map1 f) (G.map1 f))
    (hmap2 : ∀ {X Y} {f g : B.Hom X Y} (α : B.TwoCell f g), HEq (F.map2 α) (G.map2 α))
    (hcomp : ∀ {X Y Z} (g : B.Hom Y Z) (f : B.Hom X Y), HEq (F.comp g f) (G.comp g f))
    (hid : ∀ X, HEq (F.id X) (G.id X)) : F = G := by
  cases F with | mk obj1 map1_1 map2_1 comp1 id1 _ _ _ _ _ _ =>
  cases G with | mk obj2 map1_2 map2_2 comp2 id2 _ _ _ _ _ _ =>
  have ho : obj1 = obj2 := funext hobj
  subst ho
  have hm1 : @map1_1 = @map1_2 := funext fun _ => funext fun _ => funext fun f => eq_of_heq (hmap1 f)
  subst hm1
  have hm2 : @map2_1 = @map2_2 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun α => eq_of_heq (hmap2 α)
  subst hm2
  have hc : @comp1 = @comp2 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun g => funext fun f => eq_of_heq (hcomp g f)
  subst hc
  have hi : id1 = id2 := funext fun X => eq_of_heq (hid X)
  subst hi
  rfl

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma B_arr01_strictlyUnital : B_arr01.IsStrictlyUnital :=
  ⟨fun _ => ⟨Arr01Hom_subsingleton _ _, plift_eq_ext _ _⟩,
   fun _ => ⟨Arr01Hom_subsingleton _ _, plift_eq_ext _ _⟩⟩

private def Arr10Hom : Bool → Bool → Type
  | false, false => PUnit
  | false, true => Empty
  | true, false => PUnit
  | true, true => PUnit

private def Arr10Comp : {X Y Z : Bool} → Arr10Hom Y Z → Arr10Hom X Y → Arr10Hom X Z
  | false, false, false, _, _ => PUnit.unit
  | false, false, true, e, _ => Empty.elim e
  | false, true, false, _, e => Empty.elim e
  | false, true, true, _, e => Empty.elim e
  | true, false, false, _, _ => PUnit.unit
  | true, false, true, e, _ => Empty.elim e
  | true, true, false, _, _ => PUnit.unit
  | true, true, true, _, _ => PUnit.unit

private def Arr10Id : (X : Bool) → Arr10Hom X X
  | false => PUnit.unit
  | true => PUnit.unit

private lemma Arr10Hom_subsingleton {X Y : Bool} (f g : Arr10Hom X Y) : f = g := by
  cases X <;> cases Y
  · cases f; cases g; rfl
  · exact Empty.elim f
  · cases f; cases g; rfl
  · cases f; cases g; rfl

/-- The walking arrow bicategory `true → false` (strictly isomorphic to `B_arr01`, not equal). -/
private def B_arr10 : Bicategory where
  Obj := Bool
  Hom := Arr10Hom
  TwoCell := fun f g => PLift (f = g)
  id1 := Arr10Id
  comp1 := Arr10Comp
  id2 := fun _ => ⟨rfl⟩
  vcomp := fun β α => ⟨α.down.trans β.down⟩
  hcomp := fun β α => ⟨by rw [α.down, β.down]⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨Arr10Hom_subsingleton _ _⟩
  assocInv := fun h g f => ⟨Arr10Hom_subsingleton _ _⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨Arr10Hom_subsingleton _ _⟩
  leftUnitorInv := fun f => ⟨Arr10Hom_subsingleton _ _⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨Arr10Hom_subsingleton _ _⟩
  rightUnitorInv := fun f => ⟨Arr10Hom_subsingleton _ _⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private def swap01 : {X Y : Bool} → Arr01Hom X Y → Arr10Hom (!X) (!Y)
  | false, false, _ => PUnit.unit
  | false, true, _ => PUnit.unit
  | true, false, e => Empty.elim e
  | true, true, _ => PUnit.unit

private def swap10 : {X Y : Bool} → Arr10Hom X Y → Arr01Hom (!X) (!Y)
  | false, false, _ => PUnit.unit
  | false, true, e => Empty.elim e
  | true, false, _ => PUnit.unit
  | true, true, _ => PUnit.unit

private def F_arr01_10 : LaxFunctor B_arr01 B_arr10 where
  obj := fun b => !b
  map1 := swap01
  map2 := fun α => ⟨by rw [α.down]⟩
  comp := fun g f => ⟨Arr10Hom_subsingleton _ _⟩
  id := fun X => ⟨Arr10Hom_subsingleton _ _⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun _ _ => rfl
  comp_assoc := fun _ _ _ => rfl
  comp_left_unit := fun _ => rfl
  comp_right_unit := fun _ => rfl

private def G_arr10_01 : LaxFunctor B_arr10 B_arr01 where
  obj := fun b => !b
  map1 := swap10
  map2 := fun α => ⟨by rw [α.down]⟩
  comp := fun g f => ⟨Arr01Hom_subsingleton _ _⟩
  id := fun X => ⟨Arr01Hom_subsingleton _ _⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun _ _ => rfl
  comp_assoc := fun _ _ _ => rfl
  comp_left_unit := fun _ => rfl
  comp_right_unit := fun _ => rfl

private lemma sep_strictIso_neq : ∃ B C, IsoRel .strict B C ∧ B ≠ C := by
  refine ⟨B_arr01, B_arr10, ⟨F_arr01_10, G_arr10_01, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ _ => ⟨Arr10Hom_subsingleton _ _, plift_eq_ext _ _⟩,
      fun _ => ⟨Arr10Hom_subsingleton _ _, plift_eq_ext _ _⟩⟩
  · exact ⟨fun _ _ => ⟨Arr01Hom_subsingleton _ _, plift_eq_ext _ _⟩,
      fun _ => ⟨Arr01Hom_subsingleton _ _, plift_eq_ext _ _⟩⟩
  · refine laxFunctor_ext (compLax G_arr10_01 F_arr01_10) (idLax B_arr01)
      (fun b => by cases b <;> rfl)
      (fun {X Y} f => by cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; rfl))
      (fun {X Y} {f g} α => by
        cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; cases g; cases α; rfl))
      (fun {X Y Z} g f => by
        cases X <;> cases Y <;> cases Z <;>
          first | exact Empty.elim f | exact Empty.elim g | (cases f; cases g; rfl))
      (fun X => by cases X <;> rfl)
  · refine laxFunctor_ext (compLax F_arr01_10 G_arr10_01) (idLax B_arr10)
      (fun b => by cases b <;> rfl)
      (fun {X Y} f => by cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; rfl))
      (fun {X Y} {f g} α => by
        cases X <;> cases Y <;> first | exact Empty.elim f | (cases f; cases g; cases α; rfl))
      (fun {X Y Z} g f => by
        cases X <;> cases Y <;> cases Z <;>
          first | exact Empty.elim f | exact Empty.elim g | (cases f; cases g; rfl))
      (fun X => by cases X <;> rfl)
  · intro hEq
    have hProp : ∀ B : Bicategory,
        (∀ h : B.Obj = Bool, Nonempty (B.Hom (h.symm ▸ false) (h.symm ▸ true))) →
        B = B_arr10 → False := by
      intro B hB hBeq
      subst hBeq
      rcases hB rfl with ⟨e⟩
      exact Empty.elim e
    exact hProp B_arr01 (fun _ => ⟨PUnit.unit⟩) hEq

/-! ### 4b. `PseudoIso` does not imply `(Strict, Lax)-Adj` (in either direction) -/

/-- Normalized 2-cochain `φ : Fin 3 × Fin 3 → Bool` with `φ 1 1 = true`, else `false`. -/
private def phiZ3 (a b : Fin 3) : Bool := (a == 1) && (b == 1)

/-- Coboundary 3-cocycle `α = dφ : Fin 3 × Fin 3 × Fin 3 → Bool`. -/
private def alphaZ3 (a b c : Fin 3) : Bool :=
  xor (xor (phiZ3 b c) (phiZ3 (a + b) c)) (xor (phiZ3 a (b + c)) (phiZ3 a b))

private lemma alphaZ3_pentagon (k h g f : Fin 3) :
    xor (alphaZ3 h g f) (xor (alphaZ3 k (h + g) f) (alphaZ3 k h g)) =
      xor (alphaZ3 k h (g + f)) (alphaZ3 (k + h) g f) := by
  revert k h g f
  refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> rfl

private lemma alphaZ3_triangle (g f : Fin 3) : alphaZ3 g 0 f = false := by
  revert g f
  refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> rfl

private lemma xor_assoc_bool (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma xor_comm_bool (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private lemma xor_self_bool (a : Bool) : xor a a = false := by
  cases a <;> rfl

private lemma xor_false_left (a : Bool) : xor false a = a := by
  cases a <;> rfl

private lemma xor_false_right (a : Bool) : xor a false = a := by
  cases a <;> rfl

private lemma fin3_add_assoc (a b c : Fin 3) : (a + b) + c = a + (b + c) := by
  revert a b c
  refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
    refine fin3_forall ?_ ?_ ?_ <;> rfl

private lemma fin3_zero_add (a : Fin 3) : 0 + a = a := by
  revert a; refine fin3_forall rfl rfl rfl

private lemma fin3_add_zero (a : Fin 3) : a + 0 = a := by
  revert a; refine fin3_forall rfl rfl rfl

/-- One-object bicategory graded by `Fin 3` with 2-cell group `Bool` (`ℤ/2`) and associator `α`. -/
private def B_Z3 (α : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hPent : ∀ k h g f, xor (α h g f) (xor (α k (h + g) f) (α k h g)) =
      xor (α k h (g + f)) (α (k + h) g f))
    (hTri : ∀ g f, α g 0 f = false) : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Fin 3
  TwoCell := fun a b => PLift (a = b) × Bool
  id1 := fun _ => 0
  comp1 := fun a b => a + b
  id2 := fun _ => (⟨rfl⟩, false)
  vcomp := fun β α => (⟨α.1.down.trans β.1.down⟩, xor β.2 α.2)
  hcomp := fun β α => (⟨by rw [α.1.down, β.1.down]⟩, xor β.2 α.2)
  vcomp_id_left := fun ⟨⟨h⟩, b⟩ => by cases h; apply Prod.ext; rfl; exact xor_false_left b
  vcomp_id_right := fun ⟨⟨h⟩, b⟩ => by cases h; apply Prod.ext; rfl; exact xor_false_right b
  vcomp_assoc := fun ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ ⟨⟨h3⟩, b3⟩ => by
    cases h1; cases h2; cases h3; apply Prod.ext; rfl; exact xor_assoc_bool b1 b2 b3
  hcomp_id := fun _ _ => rfl
  interchange := fun ⟨⟨_⟩, b2⟩ ⟨⟨_⟩, b1⟩ ⟨⟨_⟩, a2⟩ ⟨⟨_⟩, a1⟩ => by
    apply Prod.ext
    · rfl
    · cases b2 <;> cases b1 <;> cases a2 <;> cases a1 <;> rfl
  assoc := fun h g f => (⟨fin3_add_assoc h g f⟩, α h g f)
  assocInv := fun h g f => (⟨(fin3_add_assoc h g f).symm⟩, α h g f)
  assoc_inv_left := fun h g f => by apply Prod.ext; rfl; exact xor_self_bool _
  assoc_inv_right := fun h g f => by apply Prod.ext; rfl; exact xor_self_bool _
  assoc_nat := fun {W X Y Z} {h h' g g' f f'} ⟨⟨hh⟩, bh⟩ ⟨⟨hg⟩, bg⟩ ⟨⟨hf⟩, bf⟩ => by
    subst hh; subst hg; subst hf
    apply Prod.ext
    · rfl
    · cases α h g f <;> cases bh <;> cases bg <;> cases bf <;> rfl
  leftUnitor := fun f => (⟨fin3_zero_add f⟩, false)
  leftUnitorInv := fun f => (⟨(fin3_zero_add f).symm⟩, false)
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun ⟨⟨_⟩, b⟩ => by apply Prod.ext; rfl; cases b <;> rfl
  rightUnitor := fun f => (⟨fin3_add_zero f⟩, false)
  rightUnitorInv := fun f => (⟨(fin3_add_zero f).symm⟩, false)
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun ⟨⟨_⟩, b⟩ => by apply Prod.ext; rfl; cases b <;> rfl
  pentagon := fun k h g f => by
    apply Prod.ext
    · rfl
    · simp only [xor_false_left, xor_false_right]
      exact hPent k h g f
  triangle := fun g f => by
    apply Prod.ext
    · rfl
    · simp only [xor_false_left, xor_false_right]
      exact hTri g f

private def B_Z3_triv : Bicategory :=
  B_Z3 (fun _ _ _ => false) (fun _ _ _ _ => rfl) (fun _ _ => rfl)

private def B_Z3_twist : Bicategory :=
  B_Z3 alphaZ3 alphaZ3_pentagon alphaZ3_triangle

private lemma B_Z3_eqToTwoCell {α : Fin 3 → Fin 3 → Fin 3 → Bool}
    {hP hT} {a b : Fin 3} (h : a = b) :
    (⟨h⟩, false) = eqToTwoCell (B := B_Z3 α hP hT) (X := PUnit.unit) (Y := PUnit.unit) h := by
  subst h; rfl

private lemma B_Z3_strictlyUnital (α : Fin 3 → Fin 3 → Fin 3 → Bool)
    (hP : ∀ k h g f, xor (α h g f) (xor (α k (h + g) f) (α k h g)) =
      xor (α k h (g + f)) (α (k + h) g f))
    (hT : ∀ g f, α g 0 f = false) : (B_Z3 α hP hT).IsStrictlyUnital :=
  ⟨fun f => ⟨fin3_zero_add f, B_Z3_eqToTwoCell _⟩,
   fun f => ⟨fin3_add_zero f, B_Z3_eqToTwoCell _⟩⟩

private def F_Z3_triv_twist : LaxFunctor B_Z3_triv B_Z3_twist where
  obj := fun _ => PUnit.unit
  map1 := fun a => a
  map2 := fun μ => μ
  comp := fun a b => (⟨rfl⟩, phiZ3 a b)
  id := fun _ => (⟨rfl⟩, false)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun {X Y Z} {g g' f f'} ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ => by
    subst h1; subst h2; apply Prod.ext; rfl
    change xor (xor b1 b2) (phiZ3 g f) = xor (phiZ3 g f) (xor b1 b2)
    cases phiZ3 g f <;> cases b1 <;> cases b2 <;> rfl
  comp_assoc := fun (h g f : Fin 3) => by
    apply Prod.ext
    · rfl
    · change xor false (xor (phiZ3 (h + g) f) (xor (phiZ3 h g) false)) =
        xor (phiZ3 h (g + f)) (xor (xor false (phiZ3 g f)) (alphaZ3 h g f))
      revert h g f
      refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
        refine fin3_forall ?_ ?_ ?_ <;> rfl
  comp_left_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine fin3_forall rfl rfl rfl
  comp_right_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine fin3_forall rfl rfl rfl

private def G_Z3_twist_triv : LaxFunctor B_Z3_twist B_Z3_triv where
  obj := fun _ => PUnit.unit
  map1 := fun a => a
  map2 := fun μ => μ
  comp := fun a b => (⟨rfl⟩, phiZ3 a b)
  id := fun _ => (⟨rfl⟩, false)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun {X Y Z} {g g' f f'} ⟨⟨h1⟩, b1⟩ ⟨⟨h2⟩, b2⟩ => by
    subst h1; subst h2; apply Prod.ext; rfl
    change xor (xor b1 b2) (phiZ3 g f) = xor (phiZ3 g f) (xor b1 b2)
    cases phiZ3 g f <;> cases b1 <;> cases b2 <;> rfl
  comp_assoc := fun (h g f : Fin 3) => by
    apply Prod.ext
    · rfl
    · change xor (alphaZ3 h g f) (xor (phiZ3 (h + g) f) (xor (phiZ3 h g) false)) =
        xor (phiZ3 h (g + f)) (xor (xor false (phiZ3 g f)) false)
      revert h g f
      refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;>
        refine fin3_forall ?_ ?_ ?_ <;> rfl
  comp_left_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine fin3_forall rfl rfl rfl
  comp_right_unit := fun f => by
    apply Prod.ext; rfl; revert f; refine fin3_forall rfl rfl rfl

private lemma eqToTwoCell_B_Z3_snd {α : Fin 3 → Fin 3 → Fin 3 → Bool}
    {hP hT} {a b : Fin 3} (h : a = b) :
    (eqToTwoCell (B := B_Z3 α hP hT) (X := PUnit.unit) (Y := PUnit.unit) h).2 = false := by
  subst h; rfl

/-- Any strict functor `H : B_Z3_triv → B_Z3_twist` must map every 1-cell to `0`. -/
private lemma strict_Z3_triv_to_twist_zero (H : LaxFunctor B_Z3_triv B_Z3_twist)
    (hS : H.IsStrict) : ∀ a : Fin 3,
      @Eq (Fin 3) (H.map1 (X := PUnit.unit) (Y := PUnit.unit) a) 0 := by
  let m : Fin 3 → Fin 3 := fun a => H.map1 (X := PUnit.unit) (Y := PUnit.unit) a
  have hId0 : m 0 = 0 := by
    rcases hS.2 PUnit.unit with ⟨h0, _⟩
    exact h0.symm
  have hAdd : ∀ a b : Fin 3, m (a + b) = m a + m b := fun a b => by
    rcases hS.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b with ⟨h, _⟩
    exact h.symm
  have hCompSnd : ∀ a b : Fin 3, (H.comp (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b).2 = false :=
    fun a b => by
      rcases hS.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) a b with ⟨h, hEq⟩
      rw [hEq]
      exact eqToTwoCell_B_Z3_snd h
  have hAssocEq : ∀ h g f : Fin 3, alphaZ3 (m h) (m g) (m f) = false := by
    intro h g f
    have hEq := congrArg Prod.snd
      (H.comp_assoc (W := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) h g f)
    have hMapId : (H.map2 (B_Z3_triv.assoc (W := PUnit.unit) (X := PUnit.unit)
        (Y := PUnit.unit) (Z := PUnit.unit) h g f)).2 = false := by
      have hA : B_Z3_triv.assoc (W := PUnit.unit) (X := PUnit.unit)
          (Y := PUnit.unit) (Z := PUnit.unit) h g f =
          eqToTwoCell (B := B_Z3_triv) (X := PUnit.unit) (Y := PUnit.unit) (fin3_add_assoc h g f) :=
        B_Z3_eqToTwoCell (fin3_add_assoc h g f)
      rw [hA]
      have hGen : ∀ {u v : Fin 3} (heq : u = v),
          (H.map2 (eqToTwoCell (B := B_Z3_triv) (X := PUnit.unit) (Y := PUnit.unit) heq)).2 = false := by
        intro u v heq; subst heq
        exact congrArg Prod.snd (H.map2_id (X := PUnit.unit) (Y := PUnit.unit) u)
      exact hGen (fin3_add_assoc h g f)
    change xor (H.map2 (B_Z3_triv.assoc h g f)).2
        (xor (H.comp (h + g) f).2 (xor (H.comp h g).2 false)) =
      xor (H.comp h (g + f)).2
        (xor (xor false (H.comp g f).2) (alphaZ3 (m h) (m g) (m f))) at hEq
    rw [hMapId, hCompSnd, hCompSnd, hCompSnd, hCompSnd] at hEq
    simpa [xor_false_left, xor_false_right] using hEq.symm
  have h1_zero : m 1 = 0 := by
    have h1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by
      rcases m 1 with ⟨val, hlt⟩
      match val with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
    rcases h1 with h0 | h1 | h2
    · exact h0
    · have h2v : m 2 = 2 := by
        have := hAdd 1 1
        rw [h1] at this
        exact this
      have ha := hAssocEq 1 1 2
      rw [h1, h2v] at ha
      exact absurd ha (by decide)
    · have h2v : m 2 = 1 := by
        have := hAdd 1 1
        rw [h2] at this
        exact this
      have ha := hAssocEq 1 1 2
      rw [h2, h2v] at ha
      exact absurd ha (by decide)
  change ∀ a : Fin 3, m a = 0
  refine fin3_forall hId0 h1_zero ?_
  have := hAdd 1 1
  rw [h1_zero] at this
  exact this

private lemma sep_pseudoIso_not_strictLaxAdj :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      IsoRel .pseudo B C ∧ ¬ AdjRel .strict .lax B C ∧ ¬ AdjRel .strict .lax C B := by
  refine ⟨B_Z3_triv, B_Z3_twist,
    B_Z3_strictlyUnital _ _ _, B_Z3_strictlyUnital _ _ _,
    ⟨F_Z3_triv_twist, G_Z3_twist_triv, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun a b => ⟨(⟨rfl⟩, phiZ3 a b), ?_, ?_⟩, fun _ => isIso_id2 _⟩
    · apply Prod.ext; rfl; exact xor_self_bool _
    · apply Prod.ext; rfl; exact xor_self_bool _
  · refine ⟨fun a b => ⟨(⟨rfl⟩, phiZ3 a b), ?_, ?_⟩, fun _ => isIso_id2 _⟩
    · apply Prod.ext; rfl; exact xor_self_bool _
    · apply Prod.ext; rfl; exact xor_self_bool _
  · unfold compLax idLax F_Z3_triv_twist G_Z3_twist_triv
    congr 1
    funext X Y Z g f
    apply Prod.ext; rfl; exact xor_self_bool _
  · unfold compLax idLax F_Z3_triv_twist G_Z3_twist_triv
    congr 1
    funext X Y Z g f
    apply Prod.ext; rfl; exact xor_self_bool _
  · rintro ⟨a, hL, hR, _, _⟩
    have hF0 := strict_Z3_triv_to_twist_zero a.leftAdj hL
    have hG0 : @Eq (Fin 3) (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 3)) 0 := by
      rcases hR.2 PUnit.unit with ⟨h0, _⟩
      exact h0.symm
    let e : Fin 3 := a.unit.app PUnit.unit
    let fl1 : Fin 3 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)
    let rfl1 : Fin 3 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1
    have hNat1 : rfl1 + e = e + 1 :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)).1.down
    have hR0 : rfl1 = 0 := by
      have hfl : fl1 = 0 := hF0 1
      change @Eq (Fin 3) (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1) 0
      rw [hfl]
      exact hG0
    rw [hR0, fin3_zero_add] at hNat1
    exact fin3_forall (P := fun x => x = x + 1 → False)
      (by decide) (by decide) (by decide) e hNat1
  · rintro ⟨a, _, hR, _, _⟩
    have hG0 := strict_Z3_triv_to_twist_zero a.rightAdj hR
    let e : Fin 3 := a.unit.app PUnit.unit
    let fl1 : Fin 3 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)
    let rfl1 : Fin 3 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) fl1
    have hNat1 : rfl1 + e = e + 1 :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 3)).1.down
    have hR0 : rfl1 = 0 := hG0 fl1
    rw [hR0, fin3_zero_add] at hNat1
    exact fin3_forall (P := fun x => x = x + 1 → False)
      (by decide) (by decide) (by decide) e hNat1

/-! ### 4c. `(Strict, Strict)-Adj` does not imply `(Lax, Lax)-Equiv` -/

/-- The terminal bicategory `1`. -/
private def B_one : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  TwoCell := fun _ _ => PUnit
  id1 := fun _ => PUnit.unit
  comp1 := fun _ _ => PUnit.unit
  id2 := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => PUnit.unit
  assocInv := fun _ _ _ => PUnit.unit
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ => PUnit.unit
  leftUnitorInv := fun _ => PUnit.unit
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ => PUnit.unit
  rightUnitorInv := fun _ => PUnit.unit
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma B_one_strictlyUnital : B_one.IsStrictlyUnital :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

private lemma sep_strictStrictAdj_not_laxLaxEquiv :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .strict B C ∧ ¬ EquivRel .lax .lax B C := by
  let L : LaxFunctor B_one B_arr01 := {
    obj := fun _ => false
    map1 := fun _ => PUnit.unit
    map2 := fun _ => ⟨rfl⟩
    comp := fun _ _ => ⟨rfl⟩
    id := fun _ => ⟨rfl⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor B_arr01 B_one := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax B_one) (compLax R L) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax B_arr01) := {
    app := fun b => match b with | false => PUnit.unit | true => PUnit.unit
    nat := fun _ => ⟨Arr01Hom_subsingleton _ _⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨B_one, B_arr01, B_one_strictlyUnital, B_arr01_strictlyUnital,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => ⟨rfl⟩
      triLeftIso := fun _ => isIso_id2 _
      triRight := fun _ => PUnit.unit
      triRightIso := fun _ => isIso_id2 _
    }, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨Arr01Hom_subsingleton _ _, plift_eq_ext _ _⟩⟩, ?_⟩
  rintro ⟨e, _⟩
  have h1 : e.rightAdj.obj true = PUnit.unit := rfl
  have h0 : e.rightAdj.obj false = PUnit.unit := rfl
  have hx : e.leftAdj.obj PUnit.unit = false ∨ e.leftAdj.obj PUnit.unit = true := by
    cases e.leftAdj.obj PUnit.unit
    · left; rfl
    · right; rfl
  rcases hx with hF | hT
  · have hm : B_arr01.Hom true (e.leftAdj.obj (e.rightAdj.obj true)) := e.counitInv.app true
    rw [h1, hF] at hm
    exact Empty.elim hm
  · have hm : B_arr01.Hom (e.leftAdj.obj (e.rightAdj.obj false)) false := e.counit.app false
    rw [h0, hT] at hm
    exact Empty.elim hm

/-! ### 4d. `(Strict, Pseudo)-Equiv` does not imply `(Lax, Strict)-Adj` (in either direction) -/

/-- One-object bicategory with chaotic groupoid on `Fin 2` (addition mod 2). -/
private def B_Z2_chaotic : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Fin 2
  TwoCell := fun _ _ => PUnit
  id1 := fun _ => 0
  comp1 := fun a b => a + b
  id2 := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun _ _ _ => PUnit.unit
  assocInv := fun _ _ _ => PUnit.unit
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ => PUnit.unit
  leftUnitorInv := fun _ => PUnit.unit
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ => PUnit.unit
  rightUnitorInv := fun _ => PUnit.unit
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma B_Z2_chaotic_strictlyUnital : B_Z2_chaotic.IsStrictlyUnital :=
  ⟨fun f => ⟨by revert f; refine fin2_forall rfl rfl, rfl⟩,
   fun f => ⟨by revert f; refine fin2_forall rfl rfl, rfl⟩⟩

private lemma sep_strictPseudoEquiv_not_laxStrictAdj :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      EquivRel .strict .pseudo B C ∧
      ¬ AdjRel .lax .strict B C ∧ ¬ AdjRel .lax .strict C B := by
  let L : LaxFunctor B_one B_Z2_chaotic := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => (0 : Fin 2)
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor B_Z2_chaotic B_one := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax B_one) (compLax R L) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let ui : LaxTrans (compLax R L) (idLax B_one) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax B_Z2_chaotic) := {
    app := fun _ => (0 : Fin 2)
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let ci : LaxTrans (idLax B_Z2_chaotic) (compLax L R) := {
    app := fun _ => (0 : Fin 2)
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨B_one, B_Z2_chaotic, B_one_strictlyUnital, B_Z2_chaotic_strictlyUnital,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => PUnit.unit
      triLeftIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      triRight := fun _ => PUnit.unit
      triRightIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      unitInv := ui
      counitInv := ci
      unitLeft := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                    nat := fun _ => rfl }
      unitRight := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                     nat := fun _ => rfl }
      counitLeft := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                      nat := fun _ => rfl }
      counitRight := { app := fun _ => PUnit.unit, isIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩,
                       nat := fun _ => rfl }
    }, ⟨⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
        ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
        fun _ => ⟨PUnit.unit, rfl, rfl⟩,
        fun _ => ⟨PUnit.unit, rfl, rfl⟩⟩,
       fun _ => ⟨PUnit.unit, rfl, rfl⟩,
       fun _ => ⟨PUnit.unit, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨a, _, _, _, hcS⟩
    let e : Fin 2 := a.counit.app PUnit.unit
    let lr0 : Fin 2 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2))
    let lr1 : Fin 2 := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2))
    rcases hcS (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2) with ⟨h0, _⟩
    rcases hcS (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2) with ⟨h1, _⟩
    have h0' : (0 : Fin 2) + e = e + lr0 := h0
    have h1' : (1 : Fin 2) + e = e + lr1 := h1
    have hEqR : lr0 = lr1 := rfl
    rw [hEqR] at h0'
    have h01 : (0 : Fin 2) + e = (1 : Fin 2) + e := h0'.trans h1'.symm
    exact fin2_forall (P := fun x => (0 : Fin 2) + x = 1 + x → False)
      (by decide) (by decide) e h01
  · rintro ⟨a, _, _, huS, _⟩
    let e : Fin 2 := a.unit.app PUnit.unit
    let rl0 : Fin 2 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2))
    let rl1 : Fin 2 := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit)
      (a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2))
    rcases huS (X := PUnit.unit) (Y := PUnit.unit) (0 : Fin 2) with ⟨h0, _⟩
    rcases huS (X := PUnit.unit) (Y := PUnit.unit) (1 : Fin 2) with ⟨h1, _⟩
    have h0' : rl0 + e = e + (0 : Fin 2) := h0
    have h1' : rl1 + e = e + (1 : Fin 2) := h1
    have hEqL : rl0 = rl1 := rfl
    rw [hEqL] at h0'
    have h01 : e + (0 : Fin 2) = e + (1 : Fin 2) := h0'.symm.trans h1'
    exact fin2_forall (P := fun x => x + (0 : Fin 2) = x + 1 → False)
      (by decide) (by decide) e h01

/-! ### 4e. `(Strict, Lax)-Adj` does not imply `(Lax, Pseudo)-Adj` (in either direction) -/

/-- One-object monoidal poset `(Nat, +, ≤)`. -/
private def B_Nat : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Nat
  TwoCell := fun m n => PLift (m ≤ n)
  id1 := fun _ => 0
  comp1 := fun m n => m + n
  id2 := fun _ => ⟨Nat.le_refl _⟩
  vcomp := fun β α => ⟨Nat.le_trans α.down β.down⟩
  hcomp := fun β α => ⟨Nat.add_le_add β.down α.down⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨Nat.le_of_eq (Nat.add_assoc h g f)⟩
  assocInv := fun h g f => ⟨Nat.le_of_eq (Nat.add_assoc h g f).symm⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨Nat.le_of_eq (Nat.zero_add f)⟩
  leftUnitorInv := fun f => ⟨Nat.le_of_eq (Nat.zero_add f).symm⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨Nat.le_of_eq (Nat.add_zero f)⟩
  rightUnitorInv := fun f => ⟨Nat.le_of_eq (Nat.add_zero f).symm⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma B_Nat_strictlyUnital : B_Nat.IsStrictlyUnital :=
  ⟨fun f => ⟨Nat.zero_add f, rfl⟩, fun f => ⟨Nat.add_zero f, rfl⟩⟩

private lemma sep_strictLaxAdj_not_laxPseudoAdj :
    ∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .lax B C ∧
      ¬ AdjRel .lax .pseudo B C ∧ ¬ AdjRel .lax .pseudo C B := by
  let L : LaxFunctor B_Nat B_one := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => PUnit.unit
    map2 := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id := fun _ => PUnit.unit
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor B_one B_Nat := {
    obj := fun _ => PUnit.unit
    map1 := fun _ => (0 : Nat)
    map2 := fun _ => ⟨Nat.le_refl 0⟩
    comp := fun _ _ => ⟨Nat.le_refl 0⟩
    id := fun _ => ⟨Nat.le_refl 0⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax B_Nat) (compLax R L) := {
    app := fun _ => (0 : Nat)
    nat := fun (n : Nat) => ⟨Nat.zero_le (0 + n)⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax B_one) := {
    app := fun _ => PUnit.unit
    nat := fun _ => PUnit.unit
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  refine ⟨B_Nat, B_one, B_Nat_strictlyUnital, B_one_strictlyUnital,
    ⟨{
      leftAdj := L
      rightAdj := R
      unit := u
      counit := c
      triLeft := fun _ => PUnit.unit
      triLeftIso := fun _ => ⟨PUnit.unit, rfl, rfl⟩
      triRight := fun _ => ⟨Nat.le_refl _⟩
      triRightIso := fun _ => ⟨⟨Nat.le_refl _⟩, rfl, rfl⟩
    }, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
       trivial, trivial⟩, ?_, ?_⟩
  · rintro ⟨a, _, _, huP, _⟩
    let c0 : Nat := a.rightAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit
    let e0 : Nat := a.unit.app PUnit.unit
    have hLe : c0 + e0 ≤ e0 + (c0 + 1) :=
      (a.unit.nat (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1)).down
    rcases huP (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1) with ⟨inv, _, _⟩
    have hGe : e0 + (c0 + 1) ≤ c0 + e0 := inv.down
    have hEq : e0 + (c0 + 1) = e0 + c0 := by
      have := Nat.le_antisymm hGe hLe
      rw [Nat.add_comm c0 e0] at this
      exact this
    have h1 : c0 + 1 = c0 := Nat.add_left_cancel hEq
    exact Nat.succ_ne_self c0 h1
  · rintro ⟨a, _, _, _, hcP⟩
    let c0 : Nat := a.leftAdj.map1 (X := PUnit.unit) (Y := PUnit.unit) PUnit.unit
    let e0 : Nat := a.counit.app PUnit.unit
    have hLe : (c0 + 1) + e0 ≤ e0 + c0 :=
      (a.counit.nat (X := PUnit.unit) (Y := PUnit.unit) (c0 + 1)).down
    rw [Nat.add_comm e0 c0, Nat.add_assoc, Nat.add_comm 1 e0, ← Nat.add_assoc] at hLe
    exact Nat.not_succ_le_self (c0 + e0) hLe

/-! ### 4f. Structural non-collapse of lax functors in `(Lax, Lax)-Adj` -/

/-- One-object monoidal poset `(Bool × Bool, ∨, ≤)` (subsets of a 2-element set under union). -/
private def P2Le (x y : Bool × Bool) : Prop :=
  (x.1 = true → y.1 = true) ∧ (x.2 = true → y.2 = true)

private def P2Comp (x y : Bool × Bool) : Bool × Bool :=
  (x.1 || y.1, x.2 || y.2)

private lemma P2Le_refl (x : Bool × Bool) : P2Le x x := ⟨id, id⟩

private lemma P2Le_trans {x y z : Bool × Bool} (h1 : P2Le x y) (h2 : P2Le y z) : P2Le x z :=
  ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩

private lemma P2Le_hcomp {x1 x2 y1 y2 : Bool × Bool} (hx : P2Le x1 x2) (hy : P2Le y1 y2) :
    P2Le (P2Comp x1 y1) (P2Comp x2 y2) := by
  rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩; rcases y1 with ⟨c1, d1⟩; rcases y2 with ⟨c2, d2⟩
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
    simp_all [P2Le, P2Comp]

private def B_P2 : Bicategory where
  Obj := PUnit
  Hom := fun _ _ => Bool × Bool
  TwoCell := fun x y => PLift (P2Le x y)
  id1 := fun _ => (false, false)
  comp1 := P2Comp
  id2 := fun x => ⟨P2Le_refl x⟩
  vcomp := fun β α => ⟨P2Le_trans α.down β.down⟩
  hcomp := fun β α => ⟨P2Le_hcomp β.down α.down⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  assoc := fun h g f => ⟨by
    rcases h with ⟨h1, h2⟩; rcases g with ⟨g1, g2⟩; rcases f with ⟨f1, f2⟩
    cases h1 <;> cases h2 <;> cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;>
      simp [P2Le, P2Comp]⟩
  assocInv := fun h g f => ⟨by
    rcases h with ⟨h1, h2⟩; rcases g with ⟨g1, g2⟩; rcases f with ⟨f1, f2⟩
    cases h1 <;> cases h2 <;> cases g1 <;> cases g2 <;> cases f1 <;> cases f2 <;>
      simp [P2Le, P2Comp]⟩
  assoc_inv_left := fun _ _ _ => rfl
  assoc_inv_right := fun _ _ _ => rfl
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [P2Le, P2Comp]⟩
  leftUnitorInv := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [P2Le, P2Comp]⟩
  leftUnitor_inv_left := fun _ => rfl
  leftUnitor_inv_right := fun _ => rfl
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [P2Le, P2Comp]⟩
  rightUnitorInv := fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> simp [P2Le, P2Comp]⟩
  rightUnitor_inv_left := fun _ => rfl
  rightUnitor_inv_right := fun _ => rfl
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

private lemma B_P2_strictlyUnital : B_P2.IsStrictlyUnital :=
  ⟨fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl, rfl⟩,
   fun f => ⟨by rcases f with ⟨a, b⟩; cases a <;> cases b <;> rfl, rfl⟩⟩

private lemma sep_laxLaxAdj_nonPseudoFun :
    ∃ (B C : Bicategory) (a : BiAdjData B C),
      B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      a.HasFlavor .lax .lax ∧ ¬ a.leftAdj.IsPseudo := by
  let L : LaxFunctor B_P2 B_P2 := {
    obj := fun _ => PUnit.unit
    map1 := fun x => (x.1 && x.2, x.1 && x.2)
    map2 := fun {X Y} {x y} α => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases α with ⟨⟨h1, h2⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [P2Le]⟩
    comp := fun x y => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [B_P2, P2Le, P2Comp]⟩
    id := fun _ => ⟨P2Le_refl _⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let R : LaxFunctor B_P2 B_P2 := {
    obj := fun _ => PUnit.unit
    map1 := fun x => (x.1 || x.2, x.1 || x.2)
    map2 := fun {X Y} {x y} α => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases α with ⟨⟨h1, h2⟩⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [P2Le]⟩
    comp := fun x y => ⟨by
      rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [B_P2, P2Le, P2Comp]⟩
    id := fun _ => ⟨P2Le_refl _⟩
    map2_id := fun _ => rfl
    map2_vcomp := fun _ _ => rfl
    comp_nat := fun _ _ => rfl
    comp_assoc := fun _ _ _ => rfl
    comp_left_unit := fun _ => rfl
    comp_right_unit := fun _ => rfl
  }
  let u : LaxTrans (idLax B_P2) (compLax R L) := {
    app := fun _ => (false, false)
    nat := fun x => ⟨by rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [B_P2, P2Le, P2Comp, compLax, idLax, L, R]⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let c : LaxTrans (compLax L R) (idLax B_P2) := {
    app := fun _ => (false, false)
    nat := fun x => ⟨by rcases x with ⟨a, b⟩; cases a <;> cases b <;> simp [B_P2, P2Le, P2Comp, compLax, idLax, L, R]⟩
    nat_twoCell := fun _ => rfl
    nat_comp := fun _ _ => rfl
    nat_id := fun _ => rfl
  }
  let a : BiAdjData B_P2 B_P2 := {
    leftAdj := L
    rightAdj := R
    unit := u
    counit := c
    triLeft := fun _ => ⟨P2Le_refl _⟩
    triLeftIso := fun _ => ⟨⟨P2Le_refl _⟩, rfl, rfl⟩
    triRight := fun _ => ⟨P2Le_refl _⟩
    triRightIso := fun _ => ⟨⟨P2Le_refl _⟩, rfl, rfl⟩
  }
  refine ⟨B_P2, B_P2, a, B_P2_strictlyUnital, B_P2_strictlyUnital,
    ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
  intro hP
  rcases hP.1 (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit) (true, false) (false, true) with
    ⟨inv, _, _⟩
  have hFalse : false = true := inv.down.1 rfl
  exact Bool.noConfusion hFalse

end OMA.P_mo_390881

/-- Solution to MO 390881. -/
theorem OMA.solution : type_of% @OMA.S_mo_390881.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_390881.isoRel_lax_iff_pseudo
  · exact OMA.P_mo_390881.equivRel_lax_trans_iff_pseudo
  · exact OMA.P_mo_390881.equivRel_lax_fun_iff_pseudo
  · exact OMA.P_mo_390881.eq_imp_strictIso
  · intro f1 f2 B C hle ⟨F, G, hF, hG, hGF, hFG⟩
    exact ⟨F, G, OMA.P_mo_390881.laxFunctor_hasFlavor_mono hle hF,
      OMA.P_mo_390881.laxFunctor_hasFlavor_mono hle hG, hGF, hFG⟩
  · intro fFl B C hIso
    exact OMA.P_mo_390881.isoRel_imp_equivRel_general hIso
      (OMA.P_mo_390881.idTransId_isPseudo B) (OMA.P_mo_390881.idTransId_isPseudo C)
  · intro fFl B C hB hC hIso
    exact OMA.P_mo_390881.isoRel_imp_equivRel_general hIso
      (OMA.P_mo_390881.idTransId_isStrict hB) (OMA.P_mo_390881.idTransId_isStrict hC)
  · intro f1 f2 t1 t2 B C hf ht ⟨e, ⟨hL, hR, hU, hC⟩, hUi, hCi⟩
    exact ⟨e, ⟨OMA.P_mo_390881.laxFunctor_hasFlavor_mono hf hL,
      OMA.P_mo_390881.laxFunctor_hasFlavor_mono hf hR,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hU,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hC⟩,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hUi,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hCi⟩
  · intro fFl tFl B C ⟨e, hAdj, _, _⟩
    exact ⟨e.toBiAdjData, hAdj⟩
  · intro f1 f2 t1 t2 B C hf ht ⟨a, hL, hR, hU, hC⟩
    exact ⟨a, OMA.P_mo_390881.laxFunctor_hasFlavor_mono hf hL,
      OMA.P_mo_390881.laxFunctor_hasFlavor_mono hf hR,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hU,
      OMA.P_mo_390881.laxTrans_hasFlavor_mono ht hC⟩
  · exact OMA.P_mo_390881.sep_strictIso_neq
  · exact OMA.P_mo_390881.sep_pseudoIso_not_strictLaxAdj
  · exact OMA.P_mo_390881.sep_strictStrictAdj_not_laxLaxEquiv
  · exact OMA.P_mo_390881.sep_strictPseudoEquiv_not_laxStrictAdj
  · exact OMA.P_mo_390881.sep_strictLaxAdj_not_laxPseudoAdj
  · exact OMA.P_mo_390881.sep_laxLaxAdj_nonPseudoFun
