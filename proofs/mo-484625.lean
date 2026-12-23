import OMAStatements.S_mo_484625

open CategoryTheory MonoidalCategory OMA.S_mo_484625

namespace ChipFiringLines

private structure Line (A : Type) [AddCommGroup A] (P : AddSubgroup A) where
  divisor : A

variable {A : Type} [AddCommGroup A] {P : AddSubgroup A}

private def degree (X : Line A P) : A ⧸ P := X.divisor

private def scalars (X Y : Line A P) : AddSubgroup ℤ where
  carrier := {a | degree X ≠ degree Y → a = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun ha hb h => by rw [ha h, hb h, zero_add]
  neg_mem' := fun ha h => by rw [ha h, neg_zero]

private instance : Category (Line A P) where
  Hom X Y := scalars X Y
  id X := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.val * g.val, by
    intro hxz
    by_cases hxy : degree X = degree Y
    · rw [g.property (fun hyz => hxz (hxy.trans hyz)), mul_zero]
    · rw [f.property hxy, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

private instance : Preadditive (Line A P) where
  homGroup X Y := (scalars X Y).toAddCommGroup
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

private def degreeIso {X Y : Line A P} (h : degree X = degree Y) : X ≅ Y where
  hom := ⟨1, fun hn => (hn h).elim⟩
  inv := ⟨1, fun hn => (hn h.symm).elim⟩
  hom_inv_id := Subtype.ext (one_mul _)
  inv_hom_id := Subtype.ext (one_mul _)

private def tensor (X Y : Line A P) : Line A P := ⟨X.divisor + Y.divisor⟩

private lemma deg_add (X Y : Line A P) : degree (tensor X Y) = degree X + degree Y := rfl

private def leftMap (X : Line A P) {Y Z : Line A P} (f : Y ⟶ Z) :
    tensor X Y ⟶ tensor X Z :=
  ⟨f.val, fun h => f.property (fun hyz => h (by simp [deg_add, hyz]))⟩

private def rightMap {X Y : Line A P} (f : X ⟶ Y) (Z : Line A P) :
    tensor X Z ⟶ tensor Y Z :=
  ⟨f.val, fun h => f.property (fun hxy => h (by simp [deg_add, hxy]))⟩

private instance : MonoidalCategory (Line A P) where
  tensorObj := tensor
  whiskerLeft := leftMap
  whiskerRight := rightMap
  tensorUnit := ⟨0⟩
  associator X Y Z := degreeIso (by simp [deg_add, add_assoc])
  leftUnitor X := degreeIso (by simp [degree, tensor])
  rightUnitor X := degreeIso (by simp [degree, tensor])
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; exact Subtype.ext (one_mul _)
  tensorHom_comp_tensorHom f g h i := Subtype.ext (mul_mul_mul_comm f.1 h.1 g.1 i.1).symm
  whiskerLeft_id := by intros; rfl
  id_whiskerRight := by intros; rfl
  associator_naturality := by
    intro X Y Z U V W f g h
    apply Subtype.ext
    change (f.val * g.val * h.val) * 1 = 1 * (f.val * (g.val * h.val))
    ring
  leftUnitor_naturality := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  rightUnitor_naturality := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  pentagon := by intros; rfl
  triangle := by intros; rfl

private instance : MonoidalPreadditive (Line A P) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

private instance : SymmetricCategory (Line A P) where
  braiding X Y := degreeIso (by change degree (tensor X Y) = degree (tensor Y X); simp [deg_add, add_comm])
  braiding_naturality_right := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  braiding_naturality_left := by intros; exact Subtype.ext ((mul_one _).trans (one_mul _).symm)
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl
  symmetry := by intros; rfl

private lemma realize (A : Type) [AddCommGroup A] (P : AddSubgroup A) : HasPicardPresentation A P := by
  refine ⟨Line A P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a => ⟨a⟩, ⟨Iso.refl _⟩, fun a b => ⟨Iso.refl _⟩, ?_, fun X => ⟨X.divisor, ⟨Iso.refl _⟩⟩⟩
  intro a b
  constructor
  · rintro ⟨e⟩
    have h : degree (Line.mk a : Line A P) = degree (Line.mk b : Line A P) := by
      by_contra hn
      have hu := congrArg Subtype.val e.hom_inv_id
      change e.hom.val * e.inv.val = 1 at hu
      simp [e.hom.property hn] at hu
    exact (QuotientAddGroup.eq_iff_sub_mem).1 h
  · intro hab
    exact ⟨degreeIso ((QuotientAddGroup.eq_iff_sub_mem).2 hab)⟩

end ChipFiringLines

open ChipFiringLines in
theorem OMA.solution : type_of% @OMA.S_mo_484625.main :=
  fun _ _ _ => ⟨realize _ _, realize _ _⟩
