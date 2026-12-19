import OMAStatements.S_mo_124827
import Mathlib

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  constructor
  · rintro ⟨e, h1, h2, h3⟩
    have spec : ∀ a c b (h : (F.obj a).obj b ⟶ c),
        (F.obj a).map (h1 a c b h).exists.choose ≫ e a c = h :=
      fun a c b h => (h1 a c b h).exists.choose_spec
    have key : ∀ a c b (h : (F.obj a).obj b ⟶ c) (k : b ⟶ (R.obj (op a)).obj c),
        (F.obj a).map k ≫ e a c = h → (h1 a c b h).exists.choose = k :=
      fun a c b h k hk => (h1 a c b h).unique (h1 a c b h).exists.choose_spec hk
    refine ⟨fun a b c =>
      { toFun := fun h => (h1 a c b h).exists.choose
        invFun := fun k => (F.obj a).map k ≫ e a c
        left_inv := fun h => spec a c b h
        right_inv := fun k => key a c b _ k rfl }, ?_, ?_, ?_⟩
    · intro a b b' c k h
      apply key
      dsimp only [Equiv.coe_fn_mk]
      rw [Functor.map_comp, Category.assoc, spec]
    · intro a b c c' g h
      apply key
      dsimp only [Equiv.coe_fn_mk]
      rw [Functor.map_comp, Category.assoc, h2, ← Category.assoc, spec]
    · intro a a' f b c h
      apply key
      dsimp only [Equiv.coe_fn_mk]
      rw [Functor.map_comp, Category.assoc, ← h3, ← Category.assoc,
        (F.map f).naturality, Category.assoc, spec]
  · rintro ⟨E, n1, n2, n3⟩
    have L : ∀ a b c (k : b ⟶ (R.obj (op a)).obj c),
        (F.obj a).map k ≫ (E a _ c).symm (𝟙 _) = (E a b c).symm k := by
      intro a b c k
      apply (E a b c).injective
      rw [Equiv.apply_symm_apply, n1, Equiv.apply_symm_apply, Category.comp_id]
    refine ⟨fun a c => (E a _ c).symm (𝟙 _), ?_, ?_, ?_⟩
    · intro a c b h
      refine ⟨E a b c h, ?_, ?_⟩
      · show (F.obj a).map _ ≫ (E a _ c).symm (𝟙 _) = h
        rw [L, Equiv.symm_apply_apply]
      · intro y hy
        change (F.obj a).map y ≫ (E a _ c).symm (𝟙 _) = h at hy
        rw [L] at hy
        rw [← hy, Equiv.apply_symm_apply]
    · intro a c c' g
      show (F.obj a).map _ ≫ (E a _ c').symm (𝟙 _) = (E a _ c).symm (𝟙 _) ≫ g
      rw [L]
      apply (E a _ c').injective
      rw [Equiv.apply_symm_apply, n2, Equiv.apply_symm_apply, Category.id_comp]
    · intro a a' f c
      show (F.map f).app _ ≫ (E a' _ c).symm (𝟙 _) = (F.obj a).map _ ≫ (E a _ c).symm (𝟙 _)
      rw [L]
      apply (E a _ c).injective
      rw [Equiv.apply_symm_apply, n3, Equiv.apply_symm_apply, Category.id_comp]
