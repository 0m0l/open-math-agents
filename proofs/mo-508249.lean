import OMAStatements.S_mo_508249
import Mathlib

-- Problem: mo-508249
-- Upstream: https://mathoverflow.net/questions/508249
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open CategoryTheory MonoidalCategory DerivedCategory


theorem OMA.solution : type_of% @OMA.S_mo_508249.main := by
  intro C _ J _ _ _ _ _ _ ι st F G H φ p q
  let f : ∀ (α : OMA.S_mo_508249.hyper J F p) (β : OMA.S_mo_508249.hyper J G q),
      OMA.S_mo_508249.hyper J H (p + q) := fun α β =>
    ι.hom ≫ (λ_ (𝟙_ _)).inv ≫ (ι.inv ⊗ₘ ι.inv) ≫ (α ⊗ₘ β) ≫
      (st (DerivedCategory.Q.obj F) (DerivedCategory.Q.obj G) p q).hom ≫
        (shiftFunctor _ (p + q)).map
          (Functor.LaxMonoidal.μ DerivedCategory.Q F G ≫ DerivedCategory.Q.map φ)
  have h1 : ∀ a b β, f (a + b) β = f a β + f b β := by
    intro a b β
    simp only [f, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  have h2 : ∀ α a b, f α (a + b) = f α a + f α b := by
    intro α a b
    simp only [f, MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add]
  let g1 : ∀ β, OMA.S_mo_508249.hyper J F p →+ OMA.S_mo_508249.hyper J H (p + q) :=
    fun β => AddMonoidHom.mk' (fun a => f a β) (fun a b => h1 a b β)
  let g2 : ∀ α, OMA.S_mo_508249.hyper J G q →+ OMA.S_mo_508249.hyper J H (p + q) :=
    fun α => AddMonoidHom.mk' (fun b => f α b) (fun a b => h2 α a b)
  let B := LinearMap.mk₂ ℤ f h1 (fun c a β => map_zsmul (g1 β) c a) h2
    (fun c α b => map_zsmul (g2 α) c b)
  refine ⟨TensorProduct.lift B, fun α β => rfl, ?_⟩
  intro y hy
  apply TensorProduct.ext'
  intro α β
  exact (hy α β).trans rfl
