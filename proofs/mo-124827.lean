import OMAStatements.S_mo_124827
import Mathlib

open CategoryTheory Opposite
open OMA.S_mo_124827

theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  constructor
  · rintro ⟨e, hu, hn, hd⟩
    have ex : ∀ a b c (h : (F.obj a).obj b ⟶ c),
        ∃ k : b ⟶ (R.obj (op a)).obj c, (F.obj a).map k ≫ e a c = h :=
      fun a b c h => (hu a c b h).exists
    choose K hK using ex
    have uniq : ∀ a b c (h : (F.obj a).obj b ⟶ c) (k : b ⟶ (R.obj (op a)).obj c),
        (F.obj a).map k ≫ e a c = h → K a b c h = k :=
      fun a b c h k hk => (hu a c b h).unique (hK a b c h) hk
    let E : ∀ a b c, ((F.obj a).obj b ⟶ c) ≃ (b ⟶ (R.obj (op a)).obj c) :=
      fun a b c =>
        { toFun := fun h => K a b c h
          invFun := fun k => (F.obj a).map k ≫ e a c
          left_inv := fun h => hK a b c h
          right_inv := fun k => uniq a b c _ k rfl }
    refine ⟨E, ?_, ?_, ?_⟩
    · intro a b b' c k h
      show K a b' c ((F.obj a).map k ≫ h) = k ≫ K a b c h
      apply uniq
      rw [Functor.map_comp, Category.assoc, hK]
    · intro a b c c' g h
      show K a b c' (h ≫ g) = K a b c h ≫ (R.obj (op a)).map g
      apply uniq
      rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc, hK]
    · intro a a' f b c h
      show K a b c ((F.map f).app b ≫ h) = K a' b c h ≫ (R.map f.op).app c
      apply uniq
      rw [Functor.map_comp, Category.assoc, ← hd a a' f c, ← Category.assoc,
        (F.map f).naturality, Category.assoc, hK]
  · rintro ⟨E, h1, h2, h3⟩
    let e : ∀ a c, (F.obj a).obj ((R.obj (op a)).obj c) ⟶ c :=
      fun a c => (E a ((R.obj (op a)).obj c) c).symm (𝟙 _)
    have he : ∀ a c, E a _ c (e a c) = 𝟙 _ :=
      fun a c => Equiv.apply_symm_apply _ _
    have key : ∀ a b c (k : b ⟶ (R.obj (op a)).obj c),
        E a b c ((F.obj a).map k ≫ e a c) = k := by
      intro a b c k
      rw [h1, he, Category.comp_id]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro a c b h
      refine ⟨E a b c h, ?_, ?_⟩
      · apply (E a b c).injective
        exact key a b c _
      · intro k hk
        rw [← hk]
        exact (key a b c k).symm
    · intro a c c' g
      apply (E a _ c').injective
      rw [key, h2, he, Category.id_comp]
    · intro a a' f c
      apply (E a _ c).injective
      rw [key, h3, he, Category.id_comp]
