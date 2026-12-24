import OMAStatements.S_mo_365271

open OMA.S_mo_365271
open CategoryTheory CategoryTheory.Functor CategoryTheory.Idempotents Opposite

namespace OMA.P_mo_365271

abbrev C := SingleObj ℕ

abbrev K := Karoubi C

def z : K := ⟨SingleObj.star ℕ, (0 : ℕ), by change (0 : ℕ) * 0 = 0; simp⟩

lemma eq_zero {A : K} (g : A ⟶ z) : g.f = (0 : ℕ) := by
  have h := Karoubi.comp_p g
  change (0 : ℕ) * g.f = g.f at h
  simpa only [zero_mul] using h.symm

lemma bad (e : Copresheaves K ≌ Copresheaves C)
    (he : e.functor = pullback (toKaroubi C)) :
    ¬ IsPullback e.inverse := by
  rintro ⟨f, ⟨i⟩⟩
  let A := (toKaroubi C).obj (f.obj z)
  let G : Copresheaves K := coyoneda.obj (op A)
  have u : G ≅ e.inverse.obj (e.functor.obj G) := e.unitIso.app G
  have v := u ≪≫ i.app (e.functor.obj G)
  have w := v.app z
  have ww : (A ⟶ z) ≅ (A ⟶ A) := by
    change (G.obj z) ≅ ((pullback f).obj (e.functor.obj G)).obj z at w
    rw [he] at w
    exact w
  let g₀ : A ⟶ A := ⟨(0 : ℕ), by change (1 : ℕ) * (0 * 1) = 0; simp⟩
  let g₁ : A ⟶ A := 𝟙 A
  have h : ww.toEquiv.symm g₀ = ww.toEquiv.symm g₁ := by
    apply Karoubi.hom_ext
    rw [eq_zero, eq_zero]
  have hh := ww.toEquiv.symm.injective h
  have hh' := congrArg Karoubi.Hom.f hh
  change (0 : ℕ) = 1 at hh'
  exact Nat.zero_ne_one hh'

lemma praEquiv {X Y : Type} [SmallCategory X] [SmallCategory Y]
    (e : Copresheaves X ≌ Copresheaves Y) : IsPra e.functor := by
  letI : e.functor.IsRightAdjoint := e.symm.isRightAdjoint_inverse
  unfold IsPra
  infer_instance

lemma intrinsicEquiv (P : Classification) (h : Intrinsic P)
    {X Y : Type} [SmallCategory X] [SmallCategory Y]
    (e : Copresheaves X ≌ Copresheaves Y) :
    P X X (𝟭 _) ↔ P X Y e.functor := by
  exact h X X X Y (CategoryTheory.Equivalence.refl) e (𝟭 _) e.functor
    (praEquiv (CategoryTheory.Equivalence.refl)) (praEquiv e)
    ⟨(leftUnitor e.functor).symm ≪≫ (leftUnitor (𝟭 _ ⋙ e.functor)).symm⟩

lemma pullId (X : Type) [SmallCategory X] : IsPullback (𝟭 (Copresheaves X)) := by
  exact ⟨𝟭 X, ⟨(whiskeringLeftObjIdIso (C := X) (E := Type 0)).symm⟩⟩

lemma kanId (X : Type) [SmallCategory X] : IsRightKan (𝟭 (Copresheaves X)) := by
  exact ⟨𝟭 X, ⟨Adjunction.id.ofNatIsoLeft (whiskeringLeftObjIdIso (C := X) (E := Type 0)).symm⟩⟩

end OMA.P_mo_365271

open OMA.P_mo_365271

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365271.main) := by
  letI : IsIdempotentComplete (Type 0) :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2 (by intros; infer_instance)
  let R := pullback (toKaroubi C)
  letI : R.IsEquivalence := by
    dsimp [R, pullback]
    infer_instance
  let e := R.asEquivalence
  have hb : ¬ IsPullback e.inverse := bad e rfl
  rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
  · apply hb
    apply (h C K e.inverse (praEquiv e.symm)).1
    apply (intrinsicEquiv P hP e.symm).1
    exact (h C C (𝟭 _) (praEquiv (CategoryTheory.Equivalence.refl))).2 (pullId C)
  · have hr : IsRightKan e.functor := by
      apply (h K C e.functor (praEquiv e)).1
      apply (intrinsicEquiv P hP e).1
      exact (h K K (𝟭 _) (praEquiv (CategoryTheory.Equivalence.refl))).2 (kanId K)
    obtain ⟨f, ⟨a⟩⟩ := hr
    exact hb ⟨f, ⟨e.symm.toAdjunction.leftAdjointUniq a⟩⟩
