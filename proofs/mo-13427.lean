import OMAStatements.S_mo_13427
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.BilinearMap

namespace OMA.ContextProof

open S_mo_13427

noncomputable section

variable {A : Type} (L : FreeMonoid A → ℝ)

private abbrev Ambient (A : Type) := FreeMonoid A × FreeMonoid A → ℝ

private theorem span_contextVecMem :
    Submodule.span ℝ (Set.range (contextVecMem L)) = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.injective_subtype (contextSpace L))
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  rfl

private theorem ext_context {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f g : contextSpace L →ₗ[ℝ] M}
    (h : ∀ x, f (contextVecMem L x) = g (contextVecMem L x)) : f = g := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top f g (span_contextVecMem L)).2
  rintro ⟨_, ⟨x, rfl⟩⟩
  exact h x

private theorem ext_context₂ {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {f g : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] M}
    (h : ∀ x y, f (contextVecMem L x) (contextVecMem L y) =
      g (contextVecMem L x) (contextVecMem L y)) : f = g := by
  apply ext_context L
  intro x
  exact ext_context L (h x)

private def reindex (f : FreeMonoid A × FreeMonoid A → FreeMonoid A × FreeMonoid A)
    (h : ∀ x, (fun p => contextVec L x (f p)) ∈ Set.range (contextVec L)) :
    contextSpace L →ₗ[ℝ] contextSpace L := by
  let T : Ambient A →ₗ[ℝ] Ambient A :=
    { toFun := fun u p => u (f p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : contextSpace L ≤ (contextSpace L).comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span (h x)
  exact ((T.comp (contextSpace L).subtype).codRestrict (contextSpace L)) fun u => hT u.property

private def leftShift (x : FreeMonoid A) : contextSpace L →ₗ[ℝ] contextSpace L :=
  reindex L (fun p => (p.1 * x, p.2)) fun y =>
    ⟨x * y, by
      funext p
      simp [contextVec, mul_assoc]⟩

private def rightShift (y : FreeMonoid A) : contextSpace L →ₗ[ℝ] contextSpace L :=
  reindex L (fun p => (p.1, y * p.2)) fun x =>
    ⟨x * y, by
      funext p
      simp [contextVec, mul_assoc]⟩

private theorem leftShift_gen (x y : FreeMonoid A) :
    leftShift L x (contextVecMem L y) = contextVecMem L (x * y) := by
  apply Subtype.ext
  funext p
  change L (p.1 * x * y * p.2) = L (p.1 * (x * y) * p.2)
  rw [mul_assoc p.1 x y]

private theorem rightShift_gen (x y : FreeMonoid A) :
    rightShift L y (contextVecMem L x) = contextVecMem L (x * y) := by
  apply Subtype.ext
  funext p
  change L (p.1 * x * (y * p.2)) = L (p.1 * (x * y) * p.2)
  simp only [mul_assoc]

private def words : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] contextSpace L :=
  Finsupp.linearCombination ℝ (contextVecMem L)

private def shifts :
    (FreeMonoid A →₀ ℝ) →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L :=
  Finsupp.linearCombination ℝ (leftShift L)

private theorem words_surjective : Function.Surjective (words L) := by
  apply LinearMap.range_eq_top.mp
  rw [words, Finsupp.range_linearCombination, span_contextVecMem]

private theorem shifts_zero (a : FreeMonoid A →₀ ℝ) (ha : words L a = 0) :
    shifts L a = 0 := by
  apply ext_context L
  intro y
  have h :
      (LinearMap.applyₗ (contextVecMem L y)).comp (shifts L) =
        (rightShift L y).comp (words L) := by
    apply Finsupp.lhom_ext
    intro x c
    change shifts L (Finsupp.single x c) (contextVecMem L y) =
      rightShift L y (words L (Finsupp.single x c))
    simp [shifts, words, Finsupp.linearCombination_single, leftShift_gen, rightShift_gen]
  have hy := LinearMap.congr_fun h a
  change shifts L a (contextVecMem L y) = rightShift L y (words L a) at hy
  rw [hy, ha, map_zero, LinearMap.zero_apply]

section

variable {V W X : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
  [Module ℝ V] [Module ℝ W] [Module ℝ X]
  (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] X)
  (hf : Function.Surjective f) (h : ∀ a, f a = 0 → g a = 0)

include h in
private theorem ker_le : LinearMap.ker f ≤ LinearMap.ker g :=
  fun a ha => LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))

private def descend : W →ₗ[ℝ] X :=
  (Submodule.liftQ (LinearMap.ker f) g (ker_le f g h)).comp
    (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap

private theorem descend_apply (a : V) :
    descend f g hf h (f a) = g a := by
  change Submodule.liftQ (LinearMap.ker f) g (ker_le f g h)
    ((LinearMap.quotKerEquivOfSurjective f hf).symm (f a)) = g a
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

end

private def product : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L :=
  descend (X := contextSpace L →ₗ[ℝ] contextSpace L)
    (words L) (shifts L) (words_surjective L) (shifts_zero L)

private theorem product_leftShift (x : FreeMonoid A) :
    product L (contextVecMem L x) = leftShift L x := by
  have h : words L (Finsupp.single x 1) = contextVecMem L x := by
    simp [words, Finsupp.linearCombination_single]
  rw [← h, product, descend_apply]
  simp [shifts, Finsupp.linearCombination_single]

private theorem product_gen (x y : FreeMonoid A) :
    product L (contextVecMem L x) (contextVecMem L y) = contextVecMem L (x * y) := by
  rw [product_leftShift, leftShift_gen]

private theorem product_assoc (u v w : contextSpace L) :
    product L (product L u v) w = product L u (product L v w) := by
  let C := contextSpace L
  have h :
      (LinearMap.compRight ℝ (product L)).comp (product L) =
        ((LinearMap.llcomp ℝ C C C).comp (product L)).compl₂ (product L) := by
    apply ext_context₂ L
    intro x y
    change product L (product L (contextVecMem L x) (contextVecMem L y)) =
      (product L (contextVecMem L x)).comp (product L (contextVecMem L y))
    rw [product_gen]
    simp only [product_leftShift]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    change (a : Ambient A) (p.1 * (x * y), p.2) =
      (a : Ambient A) (p.1 * x * y, p.2)
    rw [mul_assoc p.1 x y]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h u) v) w

end

end OMA.ContextProof

open OMA.S_mo_13427 OMA.ContextProof in
theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  refine ⟨product L, ⟨product_gen L, product_assoc L, ?_, ?_⟩, ?_⟩
  · have h : product L (contextVecMem L 1) = LinearMap.id := by
      apply ext_context L
      intro x
      simp only [product_gen, one_mul, LinearMap.id_apply]
    intro u
    exact LinearMap.congr_fun h u
  · have h : (product L).flip (contextVecMem L 1) = LinearMap.id := by
      apply ext_context L
      intro x
      simp only [LinearMap.flip_apply, product_gen, mul_one, LinearMap.id_apply]
    intro u
    exact LinearMap.congr_fun h u
  · intro m hm
    exact ext_context₂ L fun x y => (hm.1 x y).trans (product_gen L x y).symm
