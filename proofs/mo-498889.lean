import OMAStatements.S_mo_498889
import Mathlib
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

private lemma arlift {C : Type*} [Category C] {a b : Arrow C} (f : a ⟶ b) (g : a.right ⟶ b.right) : IsHomLift Arrow.rightFunc g f ↔ g = f.right := by
  constructor
  · intro h
    exact @CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc a b g f h
  · rintro rfl
    exact Functor.IsHomLift.map f

private lemma lifts {C : Type*} [Category C] {a b : Arrow C} (f : a ⟶ b) [IsStronglyCartesian Arrow.rightFunc f.right f] {T : C} (x : T ⟶ b.left) (y : T ⟶ a.right) (w : x ≫ b.hom = y ≫ f.right) : ∃! l : T ⟶ a.left, l ≫ f.left = x ∧ l ≫ a.hom = y := by
  let t := Arrow.mk (𝟙 T)
  let q : t ⟶ b := Arrow.homMk x (y ≫ f.right) (by simpa [t] using w)
  have H : IsHomLift Arrow.rightFunc (y ≫ f.right) q := (arlift _ _).2 rfl
  obtain ⟨k, ⟨hk, e⟩, u⟩ := @IsStronglyCartesian.universal_property' _ _ _ _ Arrow.rightFunc _ _ a b f.right f inferInstance t y q H
  have r := (arlift _ _).1 hk
  refine ⟨k.left, ⟨congrArg Arrow.Hom.left e, ?_⟩, ?_⟩
  · simpa [t, r] using Arrow.w k
  · intro m hm
    let z : t ⟶ a := Arrow.homMk m y (by simpa [t] using hm.2)
    exact congrArg Arrow.Hom.left (u z ⟨(arlift _ _).2 rfl, Arrow.hom_ext _ _ hm.1 rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  constructor
  · intro E B _ _ p a b c f g hg
    rw [p.map_comp]
    constructor
    · intro hf
      infer_instance
    · intro h
      exact IsStronglyCartesian.of_comp p (g := p.map g) (ψ := g)
  · intro C _ a b f
    constructor
    · intro h
      apply IsPullback.mk' (Arrow.w f)
      · intro T m n h₁ h₂
        obtain ⟨k, _, u⟩ := lifts f (m ≫ f.left) (m ≫ a.hom) (by simp [Category.assoc, Arrow.w])
        exact (u m ⟨rfl,rfl⟩).trans (u n ⟨h₁.symm,h₂.symm⟩).symm
      · intro T x y w
        exact (lifts f x y w).exists
    · intro h
      haveI : IsHomLift Arrow.rightFunc f.right f := (arlift _ _).2 rfl
      apply IsStronglyCartesian.mk
      intro t g q hq
      change t.right ⟶ a.right at g
      have e := (arlift _ _).1 hq
      have w : q.left ≫ b.hom = (t.hom ≫ g) ≫ f.right := by
        rw [Category.assoc]
        exact (Arrow.w q).trans (congrArg (fun j : t.right ⟶ b.right => t.hom ≫ j) e.symm)
      let k : t ⟶ a := Arrow.homMk (h.lift _ _ w) g (by simp)
      refine ⟨k, ⟨(arlift _ _).2 rfl, Arrow.hom_ext _ _ (h.lift_fst _ _ w) e⟩, ?_⟩
      intro z hz
      have r := (arlift _ _).1 hz.1
      apply Arrow.hom_ext _ _ _ r.symm
      apply h.hom_ext
      · exact (congrArg Arrow.Hom.left hz.2).trans (h.lift_fst _ _ w).symm
      · exact (Arrow.w z).trans (by rw [← r]; exact (h.lift_snd _ _ w).symm)
