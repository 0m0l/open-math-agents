import Mathlib

/-!
# Refined Duskin Nerve

Source: https://mathoverflow.net/questions/450893

The Duskin nerve sends a 2-category `C` to the simplicial set whose `n`-th term is the set of
normal lax 2-functors `[n] -> C`, which correspond to strict 2-functors `O_n -> C` from the
2-truncation `O_n` of the `n`-th oriental. The question asks whether the assignment
`O_n |-> Fun(O_n, C)` gives a full embedding of the category `Cat_2` of strict 2-categories and
strict 2-functors into presheaves on the full subcategory of `Cat_2` spanned by `O_n`, `n >= 0`.

Translation choices:
* `Cat₂` is the category of small strict 2-categories (types in universe `0` equipped with
  `Bicategory.{0, 0}` and `Bicategory.Strict`) and strict 2-functors (`StrictPseudofunctor`).
* `Oriental n` is the 2-truncation of Street's `n`-th oriental: its objects are vertices
  `0, ..., n` (`Fin (n + 1)`), a 1-morphism `i -> j` is a subset `S : Finset (Fin (n + 1))`
  containing `i` and `j` with every element in the interval `[i, j]` (representing the formal
  composite along the elements of `S`), horizontal composition is union of subsets, identity is
  the singleton `{i}`, and there is a unique 2-morphism `S -> T` if and only if `T ⊆ S`.
* `OrientalSubcat` is the full subcategory of `Cat₂` spanned by `oriental n` for `n : ℕ`,
  constructed via `ObjectProperty.FullSubcategory`.
* `refinedDuskinNerve : Cat₂ ⥤ (OrientalSubcatᵒᵖ ⥤ Type 0)` is the restricted Yoneda functor
  `O_n |-> (O_n ⟶ C)`.
* `main` asks whether `refinedDuskinNerve` is fully faithful (`Full` and `Faithful`).
-/

namespace OMA.S_mo_450893

open CategoryTheory Bicategory Opposite

/-- A small strict 2-category (a type in universe `0` with a strict bicategory structure). -/
structure Cat₂ : Type 1 where
  /-- The underlying type of objects. -/
  α : Type 0
  /-- The bicategory structure. -/
  str : Bicategory.{0, 0} α
  /-- Strictness of the bicategory structure. -/
  strict : @Bicategory.Strict α str

instance (C : Cat₂) : Bicategory.{0, 0} C.α := C.str
instance (C : Cat₂) : Bicategory.Strict C.α := C.strict

instance : CoeSort Cat₂ (Type 0) := ⟨Cat₂.α⟩

/-- `Cat₂` is a category with strict 2-functors (`StrictPseudofunctor`) as morphisms. -/
instance : Category.{0} Cat₂ where
  Hom B C := StrictPseudofunctor B C
  id B := StrictPseudofunctor.id B
  comp F G := StrictPseudofunctor.comp F G
  id_comp _ := by
    have ext : ∀ {B C : Cat₂} {P Q : StrictPseudofunctor B C},
        P.obj = Q.obj →
        (∀ {a b : B} (f : a ⟶ b), HEq (P.map f) (Q.map f)) →
        (∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) →
        P = Q := by
      intro B C P Q hobj hmap hmap₂
      cases P with | mk P _ hP_comp =>
      cases Q with | mk Q _ hQ_comp =>
      cases P with | mk P _ hP_id =>
      cases Q with | mk Q _ hQ_id =>
      cases P with | mk P P_id P_comp _ _ _ _ _ =>
      cases Q with | mk Q Q_id Q_comp _ _ _ _ _ =>
      cases P with | mk P _ _ =>
      cases Q with | mk Q _ _ =>
      cases P with | mk P Pmap₂ =>
      cases Q with | mk Q Qmap₂ =>
      cases P with | mk Pobj Pmap =>
      cases Q with | mk Qobj Qmap =>
      dsimp at hobj hmap hmap₂
      subst hobj
      have hm : @Pmap = @Qmap := by funext a b f; exact eq_of_heq (hmap f)
      subst hm
      have hm₂ : @Pmap₂ = @Qmap₂ := by funext a b f g η; exact eq_of_heq (hmap₂ η)
      subst hm₂
      have hid : P_id = Q_id := by funext x; exact (hP_id x).trans (hQ_id x).symm
      subst hid
      have hcomp : @P_comp = @Q_comp := by
        funext a b c f g; exact (hP_comp f g).trans (hQ_comp f g).symm
      subst hcomp
      rfl
    exact ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  comp_id _ := by
    have ext : ∀ {B C : Cat₂} {P Q : StrictPseudofunctor B C},
        P.obj = Q.obj →
        (∀ {a b : B} (f : a ⟶ b), HEq (P.map f) (Q.map f)) →
        (∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) →
        P = Q := by
      intro B C P Q hobj hmap hmap₂
      cases P with | mk P _ hP_comp =>
      cases Q with | mk Q _ hQ_comp =>
      cases P with | mk P _ hP_id =>
      cases Q with | mk Q _ hQ_id =>
      cases P with | mk P P_id P_comp _ _ _ _ _ =>
      cases Q with | mk Q Q_id Q_comp _ _ _ _ _ =>
      cases P with | mk P _ _ =>
      cases Q with | mk Q _ _ =>
      cases P with | mk P Pmap₂ =>
      cases Q with | mk Q Qmap₂ =>
      cases P with | mk Pobj Pmap =>
      cases Q with | mk Qobj Qmap =>
      dsimp at hobj hmap hmap₂
      subst hobj
      have hm : @Pmap = @Qmap := by funext a b f; exact eq_of_heq (hmap f)
      subst hm
      have hm₂ : @Pmap₂ = @Qmap₂ := by funext a b f g η; exact eq_of_heq (hmap₂ η)
      subst hm₂
      have hid : P_id = Q_id := by funext x; exact (hP_id x).trans (hQ_id x).symm
      subst hid
      have hcomp : @P_comp = @Q_comp := by
        funext a b c f g; exact (hP_comp f g).trans (hQ_comp f g).symm
      subst hcomp
      rfl
    exact ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  assoc _ _ _ := by
    have ext : ∀ {B C : Cat₂} {P Q : StrictPseudofunctor B C},
        P.obj = Q.obj →
        (∀ {a b : B} (f : a ⟶ b), HEq (P.map f) (Q.map f)) →
        (∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) →
        P = Q := by
      intro B C P Q hobj hmap hmap₂
      cases P with | mk P _ hP_comp =>
      cases Q with | mk Q _ hQ_comp =>
      cases P with | mk P _ hP_id =>
      cases Q with | mk Q _ hQ_id =>
      cases P with | mk P P_id P_comp _ _ _ _ _ =>
      cases Q with | mk Q Q_id Q_comp _ _ _ _ _ =>
      cases P with | mk P _ _ =>
      cases Q with | mk Q _ _ =>
      cases P with | mk P Pmap₂ =>
      cases Q with | mk Q Qmap₂ =>
      cases P with | mk Pobj Pmap =>
      cases Q with | mk Qobj Qmap =>
      dsimp at hobj hmap hmap₂
      subst hobj
      have hm : @Pmap = @Qmap := by funext a b f; exact eq_of_heq (hmap f)
      subst hm
      have hm₂ : @Pmap₂ = @Qmap₂ := by funext a b f g η; exact eq_of_heq (hmap₂ η)
      subst hm₂
      have hid : P_id = Q_id := by funext x; exact (hP_id x).trans (hQ_id x).symm
      subst hid
      have hcomp : @P_comp = @Q_comp := by
        funext a b c f g; exact (hP_comp f g).trans (hQ_comp f g).symm
      subst hcomp
      rfl
    exact ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- The underlying type of objects of the 2-truncation of the `n`-th oriental `O_n`. -/
structure Oriental (n : ℕ) : Type 0 where
  /-- The vertex in `{0, ..., n}`. -/
  val : Fin (n + 1)

/-- A 1-morphism from `i` to `j` in `Oriental n` is a subset `S` of `{0, ..., n}` containing
`i` and `j` whose elements all lie in `[i, j]`. -/
structure OrientalHom {n : ℕ} (i j : Oriental n) : Type 0 where
  /-- The underlying finite set of vertices. -/
  val : Finset (Fin (n + 1))
  /-- The source vertex belongs to the set. -/
  mem_left : i.val ∈ val
  /-- The target vertex belongs to the set. -/
  mem_right : j.val ∈ val
  /-- Every vertex in the set lies between `i` and `j`. -/
  mem_range : ∀ x ∈ val, i.val ≤ x ∧ x ≤ j.val

/-- A 2-morphism `S -> T` in `Oriental n` exists uniquely when `T ⊆ S` (reverse inclusion). -/
instance orientalHomCategory {n : ℕ} (i j : Oriental n) : Category.{0} (OrientalHom i j) where
  Hom S T := PLift (T.val ⊆ S.val)
  id S := ⟨Finset.Subset.refl S.val⟩
  comp f g := ⟨g.down.trans f.down⟩

instance {n : ℕ} {i j : Oriental n} (S T : OrientalHom i j) : Subsingleton (S ⟶ T) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The identity 1-morphism at `i` in `Oriental n` is the singleton `{i}`. -/
def orientalId {n : ℕ} (i : Oriental n) : OrientalHom i i where
  val := {i.val}
  mem_left := Finset.mem_singleton_self i.val
  mem_right := Finset.mem_singleton_self i.val
  mem_range x hx := by
    rw [Finset.mem_singleton.mp hx]
    exact ⟨le_rfl, le_rfl⟩

/-- Horizontal composition of 1-morphisms in `Oriental n` is union of subsets. -/
def orientalComp {n : ℕ} {i j k : Oriental n}
    (S : OrientalHom i j) (T : OrientalHom j k) : OrientalHom i k where
  val := S.val ∪ T.val
  mem_left := Finset.mem_union_left T.val S.mem_left
  mem_right := Finset.mem_union_right S.val T.mem_right
  mem_range x hx := by
    have hij : i.val ≤ j.val := (S.mem_range j.val S.mem_right).1
    have hjk : j.val ≤ k.val := (T.mem_range j.val T.mem_left).2
    rcases Finset.mem_union.mp hx with hS | hT
    · exact ⟨(S.mem_range x hS).1, (S.mem_range x hS).2.trans hjk⟩
    · exact ⟨hij.trans (T.mem_range x hT).1, (T.mem_range x hT).2⟩

/-- The strict 2-category (bicategory) structure on the 2-truncation of the `n`-th oriental. -/
instance orientalBicategory (n : ℕ) : Bicategory.{0, 0} (Oriental n) where
  Hom i j := OrientalHom i j
  id i := orientalId i
  comp S T := orientalComp S T
  homCategory i j := orientalHomCategory i j
  whiskerLeft S _ _ η := ⟨Finset.union_subset_union_right η.down⟩
  whiskerRight η T := ⟨Finset.union_subset_union_left η.down⟩
  associator S T U := eqToIso (by
    cases S; cases T; cases U
    dsimp [orientalComp]
    congr 1
    exact Finset.union_assoc _ _ _)
  leftUnitor S := eqToIso (by
    cases S with | mk val ml mr mrg =>
    dsimp [orientalComp, orientalId]
    congr 1
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr ml))
  rightUnitor S := eqToIso (by
    cases S with | mk val ml mr mrg =>
    dsimp [orientalComp, orientalId]
    congr 1
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr mr))
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

instance orientalStrict (n : ℕ) : Bicategory.Strict (Oriental n) where
  id_comp S := by
    change OrientalHom _ _ at S
    cases S with | mk val ml mr mrg =>
    change orientalComp (orientalId _) _ = _
    dsimp [orientalComp, orientalId]
    congr 1
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr ml)
  comp_id S := by
    change OrientalHom _ _ at S
    cases S with | mk val ml mr mrg =>
    change orientalComp _ (orientalId _) = _
    dsimp [orientalComp, orientalId]
    congr 1
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr mr)
  assoc S T U := by
    change OrientalHom _ _ at S
    change OrientalHom _ _ at T
    change OrientalHom _ _ at U
    cases S; cases T; cases U
    change orientalComp (orientalComp _ _) _ = orientalComp _ (orientalComp _ _)
    dsimp [orientalComp]
    congr 1
    exact Finset.union_assoc _ _ _
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 2-truncation of the `n`-th oriental as an object of `Cat₂`. -/
abbrev oriental (n : ℕ) : Cat₂ := ⟨Oriental n, inferInstance, inferInstance⟩

/-- The object property on `Cat₂` characterizing the 2-truncated orientals `O_n` (`n ≥ 0`). -/
def isOriental : ObjectProperty Cat₂ :=
  fun C => ∃ n : ℕ, C = oriental n

/-- The full subcategory of `Cat₂` spanned by the 2-truncated orientals `O_n` (`n ≥ 0`). -/
abbrev OrientalSubcat : Type 1 :=
  isOriental.FullSubcategory

/-- The refined Duskin nerve sending a strict 2-category `C` to the presheaf
`O_n |-> Fun(O_n, C)` on the full subcategory of `Cat₂` spanned by `O_n` (`n ≥ 0`). -/
def refinedDuskinNerve : Cat₂ ⥤ (OrientalSubcatᵒᵖ ⥤ Type 0) :=
  yoneda ⋙ (Functor.whiskeringLeft OrientalSubcatᵒᵖ Cat₂ᵒᵖ (Type 0)).obj isOriental.ι.op

theorem main : refinedDuskinNerve.Full ∧ refinedDuskinNerve.Faithful := by
  sorry

end OMA.S_mo_450893
