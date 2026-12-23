import OMAStatements.S_mo_260168

open CategoryTheory CategoryTheory.Limits OMA.S_mo_260168

namespace OMA.P_mo_260168

abbrev ix (n x : ℕ) (h : x ≤ n) : Fin (n+1) := ⟨x, by omega⟩

abbrev inc {n m : ℕ} (h : n ≤ m) : Fin (n+1) ⥤ Fin (m+1) where
  obj x := ix m x.val (by have := x.isLt; omega)
  map f := homOfLE (leOfHom f)

abbrev emb (n : ℕ) : Fin (n+1) ⥤ ℕ where
  obj x := x.val
  map f := homOfLE (leOfHom f)

abbrev F : ℕ ⥤ Cat.{0,0} where
  obj n := Cat.of (Fin (n+1))
  map f := (inc (leOfHom f)).toCatHom
  map_id n := by
    apply Cat.ext
    change inc (leOfHom (𝟙 n)) = 𝟭 (Fin (n+1))
    apply Functor.hext
    · intro x; cases x; rfl
    · intro x y f
      cases x; cases y
      exact heq_of_eq (Subsingleton.elim _ _)
  map_comp f g := by
    apply Cat.ext
    change inc (leOfHom (f ≫ g)) = inc (leOfHom f) ⋙ inc (leOfHom g)
    apply Functor.hext
    · intro x; rfl
    · intro x y f; exact heq_of_eq (Subsingleton.elim _ _)

abbrev C : Cocone F where
  pt := Cat.of ℕ
  ι :=
    { app := fun n => (emb n).toCatHom
      naturality := by
        intro n m f
        apply Cat.ext
        change inc (leOfHom f) ⋙ emb m = emb n
        apply Functor.hext
        · intro x; rfl
        · intro x y g; exact heq_of_eq (Subsingleton.elim _ _) }

abbrev leg (s : Cocone F) (n : ℕ) : Fin (n+1) ⥤ s.pt := (s.ι.app n).toFunctor

theorem compat (s : Cocone F) {n m : ℕ} (h : n ≤ m) :
    inc h ⋙ leg s m = leg s n :=
  congrArg Cat.Hom.toFunctor (s.w (homOfLE h))

abbrev ob (s : Cocone F) (x : ℕ) : s.pt := (leg s x).obj (ix x x le_rfl)

theorem ob_eq (s : Cocone F) {x n : ℕ} (h : x ≤ n) :
    ob s x = (leg s n).obj (ix n x h) :=
  (Functor.congr_obj (compat s h) (ix x x le_rfl)).symm

abbrev smap (s : Cocone F) {x y n : ℕ} (h : x ≤ y) (k : y ≤ n) :
    (leg s n).obj (ix n x (h.trans k)) ⟶ (leg s n).obj (ix n y k) :=
  (leg s n).map (homOfLE h)

theorem smap_eq (s : Cocone F) {x y n : ℕ} (h : x ≤ y) (k : y ≤ n) :
    HEq (smap s h (le_rfl : y ≤ y)) (smap s h k) := by
  exact (Functor.hcongr_hom (compat s k) (homOfLE h :
    ix y x h ⟶ ix y y le_rfl)).symm

def mp (s : Cocone F) {x y : ℕ} (f : x ⟶ y) : ob s x ⟶ ob s y :=
  eqToHom (ob_eq s (leOfHom f)) ≫ smap s (leOfHom f) le_rfl

theorem mp_heq (s : Cocone F) {x y n : ℕ} (f : x ⟶ y) (k : y ≤ n) :
    HEq (mp s f) (smap s (leOfHom f) k) := by
  unfold mp
  exact (eqToHom_comp_heq ..).trans (smap_eq s (leOfHom f) k)

def desc (s : Cocone F) : ℕ ⥤ s.pt where
  obj := ob s
  map := mp s
  map_id x := by
    apply eq_of_heq
    refine (mp_heq s (𝟙 x) le_rfl).trans ?_
    have hh : (homOfLE (leOfHom (𝟙 x)) :
        ix x x le_rfl ⟶ ix x x le_rfl) = 𝟙 _ := Subsingleton.elim _ _
    change HEq ((leg s x).map (homOfLE (leOfHom (𝟙 x)))) (𝟙 (ob s x))
    rw [hh, (leg s x).map_id]
  map_comp {x y z} f g := by
    apply eq_of_heq
    refine (mp_heq s (f ≫ g) le_rfl).trans ?_
    have hcomp : smap s (leOfHom (f ≫ g)) le_rfl =
        smap s (leOfHom f) (leOfHom g) ≫ smap s (leOfHom g) le_rfl := by
      change (leg s z).map _ = (leg s z).map _ ≫ (leg s z).map _
      rw [← (leg s z).map_comp]
      congr 1
    rw [hcomp]
    exact (heq_comp (ob_eq s ((leOfHom f).trans (leOfHom g)))
      (ob_eq s (leOfHom g)) (ob_eq s (le_rfl : z ≤ z))
      (mp_heq s f (leOfHom g)) (mp_heq s g le_rfl)).symm

theorem desc_fac (s : Cocone F) (n : ℕ) :
    emb n ⋙ desc s = leg s n := by
  apply Functor.hext
  · intro x
    exact ob_eq s (show x.val ≤ n from by have := x.isLt; omega)
  · intro x y f
    change HEq (mp s ((emb n).map f)) (leg s n |>.map f)
    have k : y.val ≤ n := by have := y.isLt; omega
    exact (mp_heq s (homOfLE (leOfHom f) : x.val ⟶ y.val) k).trans
      (by cases x; cases y; rfl)

def cIsColimit : IsColimit C where
  desc s := ⟨desc s⟩
  fac s n := Cat.ext (desc_fac s n)
  uniq s m h := by
    apply Cat.ext
    apply Functor.hext
    · intro x
      exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (h x)) (ix x x le_rfl)
    · intro x y f
      have q := Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (h y))
        (homOfLE (leOfHom f) : ix y x (leOfHom f) ⟶ ix y y le_rfl)
      exact q.trans (mp_heq s f le_rfl).symm

end OMA.P_mo_260168

open OMA.P_mo_260168

theorem OMA.solution : type_of% @OMA.S_mo_260168.main := by
  refine ⟨F, C, ⟨cIsColimit⟩, ?_, ?_, ?_⟩
  · intro n
    change HasColimits (Fin (n+1))
    infer_instance
  · intro n m h
    change (inc (leOfHom h)).Full ∧ (inc (leOfHom h)).Faithful ∧
      Function.Injective (inc (leOfHom h)).obj
    refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
    · intro X Y f
      exact ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩
    · intro X Y f g _
      exact Subsingleton.elim _ _
    · intro x y e
      exact Fin.ext (congrArg (fun a : Fin (m+1) => a.val) e)
  · intro h
    letI : HasColimitsOfShape (Discrete ℕ) ℕ := h
    let D := Discrete.functor (fun n : ℕ => n)
    let z := colimit D
    have e : z+1 ≤ z := leOfHom (colimit.ι D ⟨z+1⟩)
    omega
