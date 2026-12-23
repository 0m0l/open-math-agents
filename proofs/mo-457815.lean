import OMAStatements.S_mo_457815

/-!
# Proof of `OMA.S_mo_457815.main`: `Rep(G)` characterizes discreteness of `G`

We construct an explicit, purely categorical property `HasGeneratingFrobCoalg` of a symmetric
monoidal `†`-category `C`: there exists a nonzero object `H` and a morphism `Δ : H → H ⊗ H` making
`H` a special (`Δ† ∘ Δ = id`), coassociative, cocommutative `†`-Frobenius coalgebra whose
`H`-module morphisms `H → H ⊗ V` jointly separate every morphism `f : H ⊗ V → W`.

1. **Equivalence invariance**: `HasGeneratingFrobCoalg` uses only categorical structure (`id`,
   `comp`, `dagger`, `tensorObj`, `tensorHom`, `associator`, `braiding`, zero objects/morphisms)
   and is invariant under any `SymMonDaggerEquiv`.
2. **Discrete `G` ⇒ `HasGeneratingFrobCoalg (Rep G)`**: Take the left regular representation on
   `ℓ²(G)` with diagonal comultiplication `Δ(δ_g) = δ_g ⊗ δ_g`. For any `V ∈ Rep(G)` and `v ∈ V`,
   `φ_v(δ_g) = δ_g ⊗ ρ_V(g) v` is an `H`-module morphism, and `{φ_v}` separates all `f : H ⊗ V → W`.
3. **`HasGeneratingFrobCoalg (Rep G)` ⇒ discrete `G`**:
   - Setting `L_x y := Δ†(x ⊗ y)` yields a commuting normal family satisfying the Hilbert–Schmidt
     identity `∑' i, ‖L_x (b i)‖^2 = ‖x‖^2`.
   - For `x₀ ≠ 0`, `T = L_{x₀}† L_{x₀}` attains `λ = ‖L_{x₀}‖^2 > 0` on a nonzero finite-dimensional
     eigenspace `E`, invariant under all `L_y`.
   - Simultaneous diagonalization on `E` produces a rank-1 normal idempotent `p` with `‖p‖ = 1`
     and `L_p y = ⟪p, y⟫ • p`.
   - Equivariance implies `ρ_H(g) p = p` or `‖ρ_H(g) p - p‖ = √2`, so the stabilizer `U` of `p` is
     an open subgroup of `G`.
   - If `u ∈ U` with `u ≠ 1`, the left regular representation on the closure `V` of `C_c(G, ℂ)` in
     `L²(G, μ_Haar)` admits `w₀ = w - ρ_V(u⁻¹) w ≠ 0` orthogonal to all `u`-invariant vectors, so
     `p ⊗ w₀` is orthogonal to the range of every `H`-module morphism `H → H ⊗ V`. Projecting onto
     the orthogonal complement contradicts the separating property. Thus `U = {1}` is open, so `G`
     is discrete.
-/

open scoped TensorProduct Topology Pointwise
open OMA.S_mo_457815

namespace OMA.P_mo_457815

private noncomputable abbrev RepCat := S_mo_457815.Rep

/-! ### Section 0: Helper lemmas for `HilbTensor` and `RepHom` -/

section HilbTensorHelpers

variable {H₁ H₂ H₃ H₁' H₂' : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']

private lemma denseRange_toHilbTensorL :
    DenseRange (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
  UniformSpace.Completion.denseRange_coe

private lemma isUniformInducing_toHilbTensorL :
    IsUniformInducing (toHilbTensorL (H₁ := H₁) (H₂ := H₂)) :=
  toHilbTensorₗᵢ.isometry.isUniformInducing

private lemma hilbTensor_induction_on {p : HilbTensor H₁ H₂ → Prop} (z : HilbTensor H₁ H₂)
    (hp : IsClosed {a : HilbTensor H₁ H₂ | p a})
    (ih : ∀ t : H₁ ⊗[ℂ] H₂, p (toHilbTensorL t)) : p z :=
  UniformSpace.Completion.induction_on z hp ih

private lemma inner_toHilbTensorL (t₁ t₂ : H₁ ⊗[ℂ] H₂) :
    inner ℂ (toHilbTensorL t₁) (toHilbTensorL t₂) = inner ℂ t₁ t₂ :=
  UniformSpace.Completion.inner_coe t₁ t₂

private lemma norm_toHilbTensorL (t : H₁ ⊗[ℂ] H₂) :
    ‖toHilbTensorL t‖ = ‖t‖ :=
  toHilbTensorₗᵢ.norm_map t

private lemma pureTensorL_apply (x : H₁) (y : H₂) : pureTensorL x y = pureTensor x y := rfl

private lemma inner_pureTensor (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    inner ℂ (pureTensor x₁ y₁) (pureTensor x₂ y₂) = inner ℂ x₁ x₂ * inner ℂ y₁ y₂ := by
  rw [pureTensor, pureTensor, inner_toHilbTensorL, TensorProduct.inner_tmul]

private lemma norm_pureTensor (x : H₁) (y : H₂) :
    ‖pureTensor x y‖ = ‖x‖ * ‖y‖ := by
  rw [pureTensor, norm_toHilbTensorL, TensorProduct.norm_tmul]

private lemma pureTensor_add_left (x₁ x₂ : H₁) (y : H₂) :
    pureTensor (x₁ + x₂) y = pureTensor x₁ y + pureTensor x₂ y := by
  rw [pureTensor, TensorProduct.add_tmul, map_add]; rfl

private lemma pureTensor_add_right (x : H₁) (y₁ y₂ : H₂) :
    pureTensor x (y₁ + y₂) = pureTensor x y₁ + pureTensor x y₂ := by
  rw [pureTensor, TensorProduct.tmul_add, map_add]; rfl

private lemma pureTensor_smul_left (c : ℂ) (x : H₁) (y : H₂) :
    pureTensor (c • x) y = c • pureTensor x y := by
  rw [pureTensor, ← TensorProduct.smul_tmul', map_smul]; rfl

private lemma pureTensor_smul_right (c : ℂ) (x : H₁) (y : H₂) :
    pureTensor x (c • y) = c • pureTensor x y := by
  rw [pureTensor, TensorProduct.tmul_smul, map_smul]; rfl

private lemma pureTensor_zero_left (y : H₂) : pureTensor (0 : H₁) y = 0 := by
  rw [pureTensor, TensorProduct.zero_tmul, map_zero]

private lemma pureTensor_zero_right (x : H₁) : pureTensor x (0 : H₂) = 0 := by
  rw [pureTensor, TensorProduct.tmul_zero, map_zero]

private lemma ext_pureTensor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : HilbTensor H₁ H₂ →L[ℂ] F}
    (h : ∀ (x : H₁) (y : H₂), f (pureTensor x y) = g (pureTensor x y)) : f = g := by
  ext z
  refine hilbTensor_induction_on z (isClosed_eq f.continuous g.continuous) fun u => ?_
  refine TensorProduct.induction_on u ?_ h ?_
  · simp only [map_zero]
  · intro u₁ u₂ h₁ h₂
    simp only [map_add, h₁, h₂]

private lemma ext_triplePureTensorL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : HilbTensor (HilbTensor H₁ H₂) H₃ →L[ℂ] F}
    (h : ∀ (x : H₁) (y : H₂) (z : H₃),
      f (pureTensor (pureTensor x y) z) = g (pureTensor (pureTensor x y) z)) : f = g := by
  refine ext_pureTensor fun u z => ?_
  have hclm : f.comp (pureTensorL.flip z) = g.comp (pureTensorL.flip z) :=
    ext_pureTensor fun x y => h x y z
  exact DFunLike.congr_fun hclm u

private lemma ext_triplePureTensorR {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : HilbTensor H₁ (HilbTensor H₂ H₃) →L[ℂ] F}
    (h : ∀ (x : H₁) (y : H₂) (z : H₃),
      f (pureTensor x (pureTensor y z)) = g (pureTensor x (pureTensor y z))) : f = g := by
  refine ext_pureTensor fun x v => ?_
  have hclm : f.comp (pureTensorL x) = g.comp (pureTensorL x) :=
    ext_pureTensor fun y z => h x y z
  exact DFunLike.congr_fun hclm v

private lemma hilbTensorMap_toHilbTensorL (f : H₁ →L[ℂ] H₁') (g : H₂ →L[ℂ] H₂') (t : H₁ ⊗[ℂ] H₂) :
    hilbTensorMap f g (toHilbTensorL t) = toHilbTensorL (TensorProduct.mapL f g t) :=
  ContinuousLinearMap.extend_eq (toHilbTensorL.comp (TensorProduct.mapL f g))
    denseRange_toHilbTensorL isUniformInducing_toHilbTensorL t

private lemma hilbTensorMap_pureTensor (f : H₁ →L[ℂ] H₁') (g : H₂ →L[ℂ] H₂') (x : H₁) (y : H₂) :
    hilbTensorMap f g (pureTensor x y) = pureTensor (f x) (g y) := by
  rw [pureTensor, hilbTensorMap_toHilbTensorL, TensorProduct.mapL_tmul]; rfl

private lemma hilbTensorMap_adjoint
    [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₁'] [CompleteSpace H₂']
    (f : H₁ →L[ℂ] H₁') (g : H₂ →L[ℂ] H₂') :
    (hilbTensorMap f g).adjoint = hilbTensorMap f.adjoint g.adjoint := by
  refine ext_pureTensor fun x' y' => ?_
  refine ext_inner_left ℂ fun u => ?_
  have hlin : (innerSL ℂ (pureTensor x' y')).comp (hilbTensorMap f g) =
      innerSL ℂ (hilbTensorMap f.adjoint g.adjoint (pureTensor x' y')) := by
    refine ext_pureTensor fun x y => ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      hilbTensorMap_pureTensor, inner_pureTensor, ContinuousLinearMap.adjoint_inner_left]
  have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlin u)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right] using h

private lemma embTripleL_tmul (x : H₁) (y : H₂) (z : H₃) :
    embTripleL ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = pureTensor (pureTensor x y) z := rfl

private lemma embTripleR_tmul (x : H₁) (y : H₂) (z : H₃) :
    embTripleR (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = pureTensor x (pureTensor y z) := rfl

private lemma denseRange_embTripleL :
    DenseRange (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
  rw [denseRange_iff_closure_range]
  set R₀ : Submodule ℂ (HilbTensor (HilbTensor H₁ H₂) H₃) :=
    LinearMap.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
  have hS_eq : (R₀.topologicalClosure : Set (HilbTensor (HilbTensor H₁ H₂) H₃)) =
      closure (Set.range (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
  rw [← hS_eq]
  ext v
  simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
  refine hilbTensor_induction_on v R₀.isClosed_topologicalClosure fun w => ?_
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · rw [map_zero]; exact R₀.topologicalClosure.zero_mem
  · intro u z
    change pureTensor u z ∈ R₀.topologicalClosure
    have hpre : IsClosed {u' : HilbTensor H₁ H₂ | pureTensor u' z ∈ R₀.topologicalClosure} :=
      R₀.isClosed_topologicalClosure.preimage (pureTensorL.flip z).continuous
    refine hilbTensor_induction_on u hpre fun t => ?_
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, pureTensor_zero_left]; exact R₀.topologicalClosure.zero_mem
    · intro x y
      exact subset_closure ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z, embTripleL_tmul x y z⟩
    · intro t₁ t₂ h₁ h₂
      change pureTensor (toHilbTensorL (t₁ + t₂)) z ∈ R₀.topologicalClosure
      rw [map_add, pureTensor_add_left]
      exact R₀.topologicalClosure.add_mem h₁ h₂
  · intro w₁ w₂ h₁ h₂
    rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂

private lemma denseRange_embTripleR :
    DenseRange (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap := by
  rw [denseRange_iff_closure_range]
  set R₀ : Submodule ℂ (HilbTensor H₁ (HilbTensor H₂ H₃)) :=
    LinearMap.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toLinearMap
  have hS_eq : (R₀.topologicalClosure : Set (HilbTensor H₁ (HilbTensor H₂ H₃))) =
      closure (Set.range (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap) := rfl
  rw [← hS_eq]
  ext v
  simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
  refine hilbTensor_induction_on v R₀.isClosed_topologicalClosure fun w => ?_
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · rw [map_zero]; exact R₀.topologicalClosure.zero_mem
  · intro x u
    change pureTensor x u ∈ R₀.topologicalClosure
    have hpre : IsClosed {u' : HilbTensor H₂ H₃ | pureTensor x u' ∈ R₀.topologicalClosure} :=
      R₀.isClosed_topologicalClosure.preimage (pureTensorL x).continuous
    refine hilbTensor_induction_on u hpre fun t => ?_
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, pureTensor_zero_right]; exact R₀.topologicalClosure.zero_mem
    · intro y z
      exact subset_closure ⟨x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z), embTripleR_tmul x y z⟩
    · intro t₁ t₂ h₁ h₂
      change pureTensor x (toHilbTensorL (t₁ + t₂)) ∈ R₀.topologicalClosure
      rw [map_add, pureTensor_add_right]
      exact R₀.topologicalClosure.add_mem h₁ h₂
  · intro w₁ w₂ h₁ h₂
    rw [map_add]; exact R₀.topologicalClosure.add_mem h₁ h₂

private lemma hilbAssoc_pureTensor (x : H₁) (y : H₂) (z : H₃) :
    hilbAssoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := by
  have h := ContinuousLinearMap.extend_eq
    ((embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap.comp
      (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).toLinearIsometry.toContinuousLinearMap)
    (denseRange_embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃))
    (embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).isometry.isUniformInducing
    ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
  simpa [hilbAssoc, embTripleL_tmul, embTripleR_tmul] using h

private lemma hilbAssocInv_pureTensor (x : H₁) (y : H₂) (z : H₃) :
    hilbAssocInv (pureTensor x (pureTensor y z)) = pureTensor (pureTensor x y) z := by
  have h := ContinuousLinearMap.extend_eq
    ((embTripleL (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).toContinuousLinearMap.comp
      (TensorProduct.assocIsometry ℂ H₁ H₂ H₃).symm.toLinearIsometry.toContinuousLinearMap)
    (denseRange_embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃))
    (embTripleR (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).isometry.isUniformInducing
    (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))
  simpa [hilbAssocInv, embTripleL_tmul, embTripleR_tmul] using h

private lemma hilbAssoc_adjoint :
    (hilbAssoc (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)).adjoint =
      hilbAssocInv (H₁ := H₁) (H₂ := H₂) (H₃ := H₃) := by
  refine ext_triplePureTensorR fun x' y' z' => ?_
  refine ext_inner_left ℂ fun u => ?_
  have hlin : (innerSL ℂ (pureTensor x' (pureTensor y' z'))).comp
      (hilbAssoc (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)) =
      innerSL ℂ (hilbAssocInv (pureTensor x' (pureTensor y' z'))) := by
    refine ext_triplePureTensorL fun x y z => ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      hilbAssoc_pureTensor, hilbAssocInv_pureTensor, inner_pureTensor, mul_assoc]
  have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlin u)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right] using h

private lemma hilbBraid_pureTensor (x : H₁) (y : H₂) :
    hilbBraid (pureTensor x y) = pureTensor y x := by
  have h := ContinuousLinearMap.extend_eq
    (toHilbTensorL.comp
      (TensorProduct.commIsometry ℂ H₁ H₂).toLinearIsometry.toContinuousLinearMap)
    denseRange_toHilbTensorL isUniformInducing_toHilbTensorL (x ⊗ₜ[ℂ] y)
  simpa [hilbBraid, pureTensor] using h

private lemma hilbBraid_adjoint :
    (hilbBraid (H₁ := H₁) (H₂ := H₂)).adjoint = hilbBraid (H₁ := H₂) (H₂ := H₁) := by
  refine ext_pureTensor fun y' x' => ?_
  refine ext_inner_left ℂ fun u => ?_
  have hlin : (innerSL ℂ (pureTensor y' x')).comp (hilbBraid (H₁ := H₁) (H₂ := H₂)) =
      innerSL ℂ (hilbBraid (pureTensor y' x')) := by
    refine ext_pureTensor fun x y => ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      hilbBraid_pureTensor, inner_pureTensor, mul_comm]
  have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlin u)
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right] using h

private lemma hilbTensorIso_pureTensor (u₁ : H₁ ≃ₗᵢ[ℂ] H₁') (u₂ : H₂ ≃ₗᵢ[ℂ] H₂')
    (x : H₁) (y : H₂) :
    hilbTensorIso u₁ u₂ (pureTensor x y) = pureTensor (u₁ x) (u₂ y) :=
  hilbTensorMap_pureTensor _ _ x y

private lemma RepHom.ext (G : Type) [Group G] [TopologicalSpace G]
    {X Y : UnitaryRep G} {f g : RepHom G X Y} (h : f.toCLM = g.toCLM) : f = g := by
  cases f; cases g; cases h; rfl

end HilbTensorHelpers

/-! ### Section 1: Purely categorical property and equivalence invariance -/

/-- A zero object in a `SymMonDaggerCat`: both initial and terminal. -/
private def IsZeroObj (C : SymMonDaggerCat) (Z : C.Obj) : Prop :=
  (∀ X : C.Obj, Nonempty (Unique (C.Hom Z X))) ∧
  (∀ X : C.Obj, Nonempty (Unique (C.Hom X Z)))

/-- A zero morphism in a `SymMonDaggerCat`: factors through a zero object. -/
private def IsZeroMor (C : SymMonDaggerCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ (Z : C.Obj), IsZeroObj C Z ∧ ∃ (a : C.Hom X Z) (b : C.Hom Z Y), f = C.comp b a

/-- `φ : H → H ⊗ V` is a left `H`-module morphism for the multiplication `μ = Δ†`. -/
private def IsHModMor (C : SymMonDaggerCat) (H : C.Obj) (Δ : C.Hom H (C.tensorObj H H))
    (V : C.Obj) (φ : C.Hom H (C.tensorObj H V)) : Prop :=
  C.comp φ (C.dagger Δ) =
    C.comp (C.tensorHom (C.dagger Δ) (C.id V))
      (C.comp (C.dagger (C.associator H H V)) (C.tensorHom (C.id H) φ))

/-- `(H, Δ)` is a nonzero special cocommutative coassociative `†`-Frobenius coalgebra. -/
private def IsSpecialCommFrobCoalg (C : SymMonDaggerCat) (H : C.Obj)
    (Δ : C.Hom H (C.tensorObj H H)) : Prop :=
  ¬ IsZeroObj C H ∧
  C.comp (C.dagger Δ) Δ = C.id H ∧
  C.comp (C.associator H H H) (C.comp (C.tensorHom Δ (C.id H)) Δ) =
    C.comp (C.tensorHom (C.id H) Δ) Δ ∧
  C.comp (C.braiding H H) Δ = Δ ∧
  C.comp (C.tensorHom (C.id H) (C.dagger Δ))
      (C.comp (C.associator H H H) (C.tensorHom Δ (C.id H))) =
    C.comp Δ (C.dagger Δ)

/-- The categorical property characterizing discreteness of `G` via `Rep(G)`. -/
private def HasGeneratingFrobCoalg (C : SymMonDaggerCat) : Prop :=
  ∃ (H : C.Obj) (Δ : C.Hom H (C.tensorObj H H)),
    IsSpecialCommFrobCoalg C H Δ ∧
    ∀ (V W : C.Obj) (f : C.Hom (C.tensorObj H V) W),
      (∀ φ : C.Hom H (C.tensorObj H V), IsHModMor C H Δ V φ → IsZeroMor C (C.comp f φ)) →
      IsZeroMor C f

private lemma isZeroMor_comp_left {C : SymMonDaggerCat} {X Y Z : C.Obj}
    (g : C.Hom Y Z) {f : C.Hom X Y} (hf : IsZeroMor C f) :
    IsZeroMor C (C.comp g f) := by
  rcases hf with ⟨W, hW, a, b, rfl⟩
  exact ⟨W, hW, a, C.comp g b, (C.comp_assoc g b a).symm⟩

private lemma isZeroMor_comp_right {C : SymMonDaggerCat} {X Y Z : C.Obj}
    {g : C.Hom Y Z} (hg : IsZeroMor C g) (f : C.Hom X Y) :
    IsZeroMor C (C.comp g f) := by
  rcases hg with ⟨W, hW, a, b, rfl⟩
  exact ⟨W, hW, C.comp a f, b, C.comp_assoc b a f⟩

private lemma isZeroObj_of_unitary {C : SymMonDaggerCat} {X Y : C.Obj}
    (u : C.Hom X Y) (huL : C.comp (C.dagger u) u = C.id X)
    (huR : C.comp u (C.dagger u) = C.id Y) :
    IsZeroObj C X ↔ IsZeroObj C Y := by
  have fwd : ∀ {A B : C.Obj} (v : C.Hom A B),
      C.comp (C.dagger v) v = C.id A → C.comp v (C.dagger v) = C.id B →
      IsZeroObj C A → IsZeroObj C B := by
    intro A B v hvL hvR hA
    refine ⟨fun W => ?_, fun W => ?_⟩
    · rcases hA.1 W with ⟨hU⟩
      refine ⟨⟨⟨C.comp hU.default (C.dagger v)⟩, fun f => ?_⟩⟩
      have heq : C.comp f v = hU.default := hU.uniq _
      calc f = C.comp f (C.id B) := (C.comp_id f).symm
        _ = C.comp f (C.comp v (C.dagger v)) := by rw [hvR]
        _ = C.comp (C.comp f v) (C.dagger v) := (C.comp_assoc f v (C.dagger v)).symm
        _ = C.comp hU.default (C.dagger v) := by rw [heq]
    · rcases hA.2 W with ⟨hU⟩
      refine ⟨⟨⟨C.comp v hU.default⟩, fun f => ?_⟩⟩
      have heq : C.comp (C.dagger v) f = hU.default := hU.uniq _
      calc f = C.comp (C.id B) f := (C.id_comp f).symm
        _ = C.comp (C.comp v (C.dagger v)) f := by rw [hvR]
        _ = C.comp v (C.comp (C.dagger v) f) := C.comp_assoc v (C.dagger v) f
        _ = C.comp v hU.default := by rw [heq]
  exact ⟨fwd u huL huR, fwd (C.dagger u) (by rw [C.dagger_dagger]; exact huR)
    (by rw [C.dagger_dagger]; exact huL)⟩

private lemma isZeroObj_iff_of_equiv {C D : SymMonDaggerCat} (e : SymMonDaggerEquiv C D)
    (X : C.Obj) : IsZeroObj C X ↔ IsZeroObj D (e.functor.obj X) := by
  set F := e.functor
  constructor
  · intro hX
    refine ⟨fun Y => ?_, fun Y => ?_⟩
    · obtain ⟨W, u, huL, huR⟩ := e.ess_surj_unitary Y
      rcases hX.1 W with ⟨hU⟩
      refine ⟨⟨⟨D.comp u (F.map hU.default)⟩, fun f => ?_⟩⟩
      obtain ⟨g, hg⟩ := (e.fully_faithful X W).2 (D.comp (D.dagger u) f)
      have hge : g = hU.default := hU.uniq g
      calc f = D.comp (D.id Y) f := (D.id_comp f).symm
        _ = D.comp (D.comp u (D.dagger u)) f := by rw [huR]
        _ = D.comp u (D.comp (D.dagger u) f) := D.comp_assoc _ _ _
        _ = D.comp u (F.map g) := by rw [hg]
        _ = D.comp u (F.map hU.default) := by rw [hge]
    · obtain ⟨W, u, huL, huR⟩ := e.ess_surj_unitary Y
      rcases hX.2 W with ⟨hU⟩
      refine ⟨⟨⟨D.comp (F.map hU.default) (D.dagger u)⟩, fun f => ?_⟩⟩
      obtain ⟨g, hg⟩ := (e.fully_faithful W X).2 (D.comp f u)
      have hge : g = hU.default := hU.uniq g
      calc f = D.comp f (D.id Y) := (D.comp_id f).symm
        _ = D.comp f (D.comp u (D.dagger u)) := by rw [huR]
        _ = D.comp (D.comp f u) (D.dagger u) := (D.comp_assoc _ _ _).symm
        _ = D.comp (F.map g) (D.dagger u) := by rw [hg]
        _ = D.comp (F.map hU.default) (D.dagger u) := by rw [hge]
  · intro hFX
    refine ⟨fun W => ?_, fun W => ?_⟩
    · rcases hFX.1 (F.obj W) with ⟨hU⟩
      obtain ⟨d, hd⟩ := (e.fully_faithful X W).2 hU.default
      refine ⟨⟨⟨d⟩, fun f => (e.fully_faithful X W).1 ?_⟩⟩
      change e.functor.map f = e.functor.map d
      rw [hd, hU.uniq (F.map f)]
    · rcases hFX.2 (F.obj W) with ⟨hU⟩
      obtain ⟨d, hd⟩ := (e.fully_faithful W X).2 hU.default
      refine ⟨⟨⟨d⟩, fun f => (e.fully_faithful W X).1 ?_⟩⟩
      change e.functor.map f = e.functor.map d
      rw [hd, hU.uniq (F.map f)]

private lemma isZeroMor_iff_of_equiv {C D : SymMonDaggerCat} (e : SymMonDaggerEquiv C D)
    {X Y : C.Obj} (f : C.Hom X Y) :
    IsZeroMor C f ↔ IsZeroMor D (e.functor.map f) := by
  set F := e.functor
  constructor
  · rintro ⟨Z, hZ, a, b, rfl⟩
    exact ⟨F.obj Z, (isZeroObj_iff_of_equiv e Z).mp hZ, F.map a, F.map b, F.map_comp b a⟩
  · rintro ⟨Z', hZ', a', b', hf'⟩
    obtain ⟨Z, u, huL, huR⟩ := e.ess_surj_unitary Z'
    have hZ : IsZeroObj C Z :=
      (isZeroObj_iff_of_equiv e Z).mpr ((isZeroObj_of_unitary u huL huR).mpr hZ')
    obtain ⟨a, ha⟩ := (e.fully_faithful X Z).2 (D.comp (D.dagger u) a')
    obtain ⟨b, hb⟩ := (e.fully_faithful Z Y).2 (D.comp b' u)
    refine ⟨Z, hZ, a, b, (e.fully_faithful X Y).1 ?_⟩
    rw [F.map_comp, ha, hb, D.comp_assoc, ← D.comp_assoc u (D.dagger u) a', huR, D.id_comp, hf']

private lemma F_tensorHom_conj {C D : SymMonDaggerCat} (F : SymMonDaggerFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    D.comp (D.tensorHom (F.map f) (F.map g)) (D.dagger (F.μ X₁ X₂)) =
      D.comp (D.dagger (F.μ Y₁ Y₂)) (F.map (C.tensorHom f g)) := by
  calc D.comp (D.tensorHom (F.map f) (F.map g)) (D.dagger (F.μ X₁ X₂))
      = D.comp (D.id _) (D.comp (D.tensorHom (F.map f) (F.map g)) (D.dagger (F.μ X₁ X₂))) :=
        (D.id_comp _).symm
    _ = D.comp (D.comp (D.dagger (F.μ Y₁ Y₂)) (F.μ Y₁ Y₂))
          (D.comp (D.tensorHom (F.map f) (F.map g)) (D.dagger (F.μ X₁ X₂))) := by
        rw [F.μ_unitary_left]
    _ = D.comp (D.dagger (F.μ Y₁ Y₂))
          (D.comp (D.comp (F.μ Y₁ Y₂) (D.tensorHom (F.map f) (F.map g))) (D.dagger (F.μ X₁ X₂))) := by
        rw [D.comp_assoc, ← D.comp_assoc (F.μ Y₁ Y₂)]
    _ = D.comp (D.dagger (F.μ Y₁ Y₂))
          (D.comp (D.comp (F.map (C.tensorHom f g)) (F.μ X₁ X₂)) (D.dagger (F.μ X₁ X₂))) := by
        rw [← F.μ_natural]
    _ = D.comp (D.dagger (F.μ Y₁ Y₂)) (F.map (C.tensorHom f g)) := by
        rw [D.comp_assoc (F.map _), F.μ_unitary_right, D.comp_id]

private lemma F_braid_conj {C D : SymMonDaggerCat} (F : SymMonDaggerFunctor C D)
    (X Y : C.Obj) :
    D.comp (D.braiding (F.obj X) (F.obj Y)) (D.dagger (F.μ X Y)) =
      D.comp (D.dagger (F.μ Y X)) (F.map (C.braiding X Y)) := by
  calc D.comp (D.braiding (F.obj X) (F.obj Y)) (D.dagger (F.μ X Y))
      = D.comp (D.comp (D.dagger (F.μ Y X)) (F.μ Y X))
          (D.comp (D.braiding (F.obj X) (F.obj Y)) (D.dagger (F.μ X Y))) := by
        rw [F.μ_unitary_left, D.id_comp]
    _ = D.comp (D.dagger (F.μ Y X))
          (D.comp (D.comp (F.μ Y X) (D.braiding (F.obj X) (F.obj Y))) (D.dagger (F.μ X Y))) := by
        rw [D.comp_assoc, ← D.comp_assoc (F.μ Y X)]
    _ = D.comp (D.dagger (F.μ Y X))
          (D.comp (D.comp (F.map (C.braiding X Y)) (F.μ X Y)) (D.dagger (F.μ X Y))) := by
        rw [← F.braiding_compat]
    _ = D.comp (D.dagger (F.μ Y X)) (F.map (C.braiding X Y)) := by
        rw [D.comp_assoc (F.map _), F.μ_unitary_right, D.comp_id]

private lemma F_assoc_conj {C D : SymMonDaggerCat} (F : SymMonDaggerFunctor C D)
    (X Y Z : C.Obj) :
    D.comp (D.associator (F.obj X) (F.obj Y) (F.obj Z))
      (D.comp (D.tensorHom (D.dagger (F.μ X Y)) (D.id (F.obj Z)))
        (D.dagger (F.μ (C.tensorObj X Y) Z))) =
    D.comp (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))
      (D.comp (D.dagger (F.μ X (C.tensorObj Y Z))) (F.map (C.associator X Y Z))) := by
  set U := D.comp (F.μ (C.tensorObj X Y) Z) (D.tensorHom (F.μ X Y) (D.id (F.obj Z)))
  set V := D.comp (F.μ X (C.tensorObj Y Z)) (D.tensorHom (D.id (F.obj X)) (F.μ Y Z))
  have hUd : D.dagger U =
      D.comp (D.tensorHom (D.dagger (F.μ X Y)) (D.id (F.obj Z)))
        (D.dagger (F.μ (C.tensorObj X Y) Z)) := by
    simp only [U, D.dagger_comp, D.dagger_tensorHom, D.dagger_id]
  have hVd : D.dagger V =
      D.comp (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))
        (D.dagger (F.μ X (C.tensorObj Y Z))) := by
    simp only [V, D.dagger_comp, D.dagger_tensorHom, D.dagger_id]
  have hUUd : D.comp U (D.dagger U) = D.id _ := by
    rw [hUd]
    calc D.comp (D.comp (F.μ (C.tensorObj X Y) Z) (D.tensorHom (F.μ X Y) (D.id (F.obj Z))))
          (D.comp (D.tensorHom (D.dagger (F.μ X Y)) (D.id (F.obj Z)))
            (D.dagger (F.μ (C.tensorObj X Y) Z)))
        = D.comp (F.μ (C.tensorObj X Y) Z)
            (D.comp (D.comp (D.tensorHom (F.μ X Y) (D.id (F.obj Z)))
              (D.tensorHom (D.dagger (F.μ X Y)) (D.id (F.obj Z))))
              (D.dagger (F.μ (C.tensorObj X Y) Z))) := by
          rw [D.comp_assoc, ← D.comp_assoc (D.tensorHom (F.μ X Y) _)]
      _ = D.comp (F.μ (C.tensorObj X Y) Z) (D.dagger (F.μ (C.tensorObj X Y) Z)) := by
          rw [← D.tensorHom_comp, F.μ_unitary_right, D.id_comp, D.tensorHom_id, D.id_comp]
      _ = D.id _ := F.μ_unitary_right _ _
  have hVdV : D.comp (D.dagger V) V = D.id _ := by
    rw [hVd]
    calc D.comp (D.comp (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))
            (D.dagger (F.μ X (C.tensorObj Y Z))))
          (D.comp (F.μ X (C.tensorObj Y Z)) (D.tensorHom (D.id (F.obj X)) (F.μ Y Z)))
        = D.comp (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))
            (D.comp (D.comp (D.dagger (F.μ X (C.tensorObj Y Z))) (F.μ X (C.tensorObj Y Z)))
              (D.tensorHom (D.id (F.obj X)) (F.μ Y Z))) := by
          rw [D.comp_assoc, ← D.comp_assoc (D.dagger (F.μ X _))]
      _ = D.comp (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))
            (D.tensorHom (D.id (F.obj X)) (F.μ Y Z)) := by
          rw [F.μ_unitary_left, D.id_comp]
      _ = D.id _ := by rw [← D.tensorHom_comp, D.id_comp, F.μ_unitary_left, D.tensorHom_id]
  have hassoc : D.comp (F.map (C.associator X Y Z)) U =
      D.comp V (D.associator (F.obj X) (F.obj Y) (F.obj Z)) := by
    simpa only [U, V, D.comp_assoc] using F.associativity X Y Z
  rw [← hUd, ← D.comp_assoc, ← hVd]
  calc D.comp (D.associator (F.obj X) (F.obj Y) (F.obj Z)) (D.dagger U)
      = D.comp (D.comp (D.dagger V) V)
          (D.comp (D.associator (F.obj X) (F.obj Y) (F.obj Z)) (D.dagger U)) := by
        rw [hVdV, D.id_comp]
    _ = D.comp (D.dagger V)
          (D.comp (D.comp V (D.associator (F.obj X) (F.obj Y) (F.obj Z))) (D.dagger U)) := by
        rw [D.comp_assoc, ← D.comp_assoc V]
    _ = D.comp (D.dagger V)
          (D.comp (D.comp (F.map (C.associator X Y Z)) U) (D.dagger U)) := by rw [← hassoc]
    _ = D.comp (D.dagger V) (F.map (C.associator X Y Z)) := by
        rw [D.comp_assoc (F.map _), hUUd, D.comp_id]

private lemma F_assoc_dagger_conj {C D : SymMonDaggerCat} (F : SymMonDaggerFunctor C D)
    (X Y Z : C.Obj) :
    D.comp (D.tensorHom (F.μ X Y) (D.id (F.obj Z)))
      (D.comp (D.dagger (D.associator (F.obj X) (F.obj Y) (F.obj Z)))
        (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))) =
    D.comp (D.dagger (F.μ (C.tensorObj X Y) Z))
      (D.comp (F.map (C.dagger (C.associator X Y Z))) (F.μ X (C.tensorObj Y Z))) := by
  have h := congrArg D.dagger (F_assoc_conj F X Y Z)
  simp only [D.dagger_comp, D.dagger_tensorHom, D.dagger_dagger, D.dagger_id, ← F.map_dagger] at h
  have h1 := congrArg (fun k => D.comp (D.dagger (F.μ (C.tensorObj X Y) Z))
    (D.comp k (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z))))) h
  have hL : D.comp (D.dagger (F.μ (C.tensorObj X Y) Z))
      (D.comp (D.comp (D.comp (F.μ (C.tensorObj X Y) Z)
        (D.tensorHom (F.μ X Y) (D.id (F.obj Z))))
        (D.dagger (D.associator (F.obj X) (F.obj Y) (F.obj Z))))
        (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))) =
      D.comp (D.tensorHom (F.μ X Y) (D.id (F.obj Z)))
        (D.comp (D.dagger (D.associator (F.obj X) (F.obj Y) (F.obj Z)))
          (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))) := by
    simp only [D.comp_assoc]
    rw [← D.comp_assoc (D.dagger (F.μ (C.tensorObj X Y) Z)), F.μ_unitary_left, D.id_comp]
  have hR : D.comp (D.dagger (F.μ (C.tensorObj X Y) Z))
      (D.comp (D.comp (D.comp (F.map (C.dagger (C.associator X Y Z)))
        (F.μ X (C.tensorObj Y Z)))
        (D.tensorHom (D.id (F.obj X)) (F.μ Y Z)))
        (D.tensorHom (D.id (F.obj X)) (D.dagger (F.μ Y Z)))) =
      D.comp (D.dagger (F.μ (C.tensorObj X Y) Z))
        (D.comp (F.map (C.dagger (C.associator X Y Z))) (F.μ X (C.tensorObj Y Z))) := by
    rw [D.comp_assoc (D.comp (F.map _) _), ← D.tensorHom_comp, D.id_comp, F.μ_unitary_right,
      D.tensorHom_id, D.comp_id]
  rw [← hL, ← hR]
  simpa only [D.comp_assoc] using h1

private lemma isSpecialCommFrobCoalg_iff_push {C D : SymMonDaggerCat}
    (e : SymMonDaggerEquiv C D) (H : C.Obj) (Δ : C.Hom H (C.tensorObj H H)) :
    IsSpecialCommFrobCoalg C H Δ ↔
      IsSpecialCommFrobCoalg D (e.functor.obj H)
        (D.comp (D.dagger (e.functor.μ H H)) (e.functor.map Δ)) := by
  set F := e.functor
  set Δ' := D.comp (D.dagger (F.μ H H)) (F.map Δ)
  have hΔ'd : D.dagger Δ' = D.comp (F.map (C.dagger Δ)) (F.μ H H) := by
    simp only [Δ', D.dagger_comp, D.dagger_dagger, F.map_dagger]
  have h0 : ¬ IsZeroObj C H ↔ ¬ IsZeroObj D (F.obj H) :=
    not_congr (isZeroObj_iff_of_equiv e H)
  have h1 : C.comp (C.dagger Δ) Δ = C.id H ↔ D.comp (D.dagger Δ') Δ' = D.id (F.obj H) := by
    have hEq : D.comp (D.dagger Δ') Δ' = F.map (C.comp (C.dagger Δ) Δ) := by
      rw [hΔ'd, F.map_comp]
      simp only [Δ', D.comp_assoc]
      rw [← D.comp_assoc (F.μ H H), F.μ_unitary_right, D.id_comp]
    rw [hEq, ← F.map_id H]
    exact ⟨fun h => by rw [h], fun h => (e.fully_faithful H H).1 h⟩
  have h2 : C.comp (C.associator H H H) (C.comp (C.tensorHom Δ (C.id H)) Δ) =
      C.comp (C.tensorHom (C.id H) Δ) Δ ↔
      D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
        (D.comp (D.tensorHom Δ' (D.id (F.obj H))) Δ') =
      D.comp (D.tensorHom (D.id (F.obj H)) Δ') Δ' := by
    have hL : D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
        (D.comp (D.tensorHom Δ' (D.id (F.obj H))) Δ') =
        D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H H)))
          (D.comp (D.dagger (F.μ H (C.tensorObj H H)))
            (F.map (C.comp (C.associator H H H) (C.comp (C.tensorHom Δ (C.id H)) Δ)))) := by
      have ht : D.tensorHom Δ' (D.id (F.obj H)) =
          D.comp (D.tensorHom (D.dagger (F.μ H H)) (D.id (F.obj H)))
            (D.tensorHom (F.map Δ) (F.map (C.id H))) := by
        rw [← D.tensorHom_comp, D.id_comp, F.map_id]
      rw [ht]
      simp only [Δ', D.comp_assoc]
      rw [← D.comp_assoc (D.tensorHom (F.map Δ) (F.map (C.id H))), F_tensorHom_conj F Δ (C.id H)]
      simp only [← D.comp_assoc]
      have hA := F_assoc_conj F H H H
      simp only [← D.comp_assoc] at hA
      rw [hA]
      simp only [F.map_comp, D.comp_assoc]
    have hR : D.comp (D.tensorHom (D.id (F.obj H)) Δ') Δ' =
        D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H H)))
          (D.comp (D.dagger (F.μ H (C.tensorObj H H)))
            (F.map (C.comp (C.tensorHom (C.id H) Δ) Δ))) := by
      have ht : D.tensorHom (D.id (F.obj H)) Δ' =
          D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H H)))
            (D.tensorHom (F.map (C.id H)) (F.map Δ)) := by
        rw [← D.tensorHom_comp, D.id_comp, F.map_id]
      rw [ht]
      simp only [Δ', D.comp_assoc]
      rw [← D.comp_assoc (D.tensorHom (F.map (C.id H)) (F.map Δ)), F_tensorHom_conj F (C.id H) Δ]
      simp only [F.map_comp, D.comp_assoc]
    rw [hL, hR]
    constructor
    · intro h; rw [h]
    · intro h
      have h' := congrArg (fun k => D.comp (F.μ H (C.tensorObj H H))
        (D.comp (D.tensorHom (D.id (F.obj H)) (F.μ H H)) k)) h
      have hcancel :
          D.comp (D.comp (D.comp (F.μ H (C.tensorObj H H))
            (D.tensorHom (D.id (F.obj H)) (F.μ H H)))
            (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H H))))
            (D.dagger (F.μ H (C.tensorObj H H))) = D.id _ := by
        rw [D.comp_assoc (F.μ H _), ← D.tensorHom_comp, D.id_comp, F.μ_unitary_right,
          D.tensorHom_id, D.comp_id, F.μ_unitary_right]
      simp only [← D.comp_assoc] at h'
      rw [hcancel, D.id_comp, D.id_comp] at h'
      exact (e.fully_faithful _ _).1 h'
  have h3 : C.comp (C.braiding H H) Δ = Δ ↔
      D.comp (D.braiding (F.obj H) (F.obj H)) Δ' = Δ' := by
    have hL : D.comp (D.braiding (F.obj H) (F.obj H)) Δ' =
        D.comp (D.dagger (F.μ H H)) (F.map (C.comp (C.braiding H H) Δ)) := by
      dsimp only [Δ']
      rw [← D.comp_assoc, F_braid_conj F H H, D.comp_assoc, ← F.map_comp]
    rw [hL]
    constructor
    · intro h; rw [h]
    · intro h
      have h' := congrArg (D.comp (F.μ H H)) h
      simp only [Δ', ← D.comp_assoc, F.μ_unitary_right, D.id_comp] at h'
      exact (e.fully_faithful _ _).1 h'
  have h4 : C.comp (C.tensorHom (C.id H) (C.dagger Δ))
        (C.comp (C.associator H H H) (C.tensorHom Δ (C.id H))) = C.comp Δ (C.dagger Δ) ↔
      D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger Δ'))
        (D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
          (D.tensorHom Δ' (D.id (F.obj H)))) = D.comp Δ' (D.dagger Δ') := by
    have hL : D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger Δ'))
        (D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
          (D.tensorHom Δ' (D.id (F.obj H)))) =
        D.comp (D.dagger (F.μ H H))
          (D.comp (F.map (C.comp (C.tensorHom (C.id H) (C.dagger Δ))
            (C.comp (C.associator H H H) (C.tensorHom Δ (C.id H))))) (F.μ H H)) := by
      have ht1 : D.tensorHom (D.id (F.obj H)) (D.dagger Δ') =
          D.comp (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ)))
            (D.tensorHom (D.id (F.obj H)) (F.μ H H)) := by
        rw [← D.tensorHom_comp, F.map_id, D.id_comp, hΔ'd]
      have ht2 : D.tensorHom Δ' (D.id (F.obj H)) =
          D.comp (D.tensorHom (D.dagger (F.μ H H)) (D.id (F.obj H)))
            (D.tensorHom (F.map Δ) (F.map (C.id H))) := by
        rw [← D.tensorHom_comp, D.id_comp, F.map_id]
      have hμt : D.tensorHom (F.map Δ) (F.map (C.id H)) =
          D.comp (D.dagger (F.μ (C.tensorObj H H) H))
            (D.comp (F.map (C.tensorHom Δ (C.id H))) (F.μ H H)) := by
        rw [← D.comp_assoc, ← F_tensorHom_conj F Δ (C.id H), D.comp_assoc, F.μ_unitary_left,
          D.comp_id]
      rw [ht1, ht2, hμt]
      calc D.comp (D.comp (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ)))
              (D.tensorHom (D.id (F.obj H)) (F.μ H H)))
            (D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
              (D.comp (D.tensorHom (D.dagger (F.μ H H)) (D.id (F.obj H)))
                (D.comp (D.dagger (F.μ (C.tensorObj H H) H))
                  (D.comp (F.map (C.tensorHom Δ (C.id H))) (F.μ H H)))))
          = D.comp (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ)))
              (D.comp (D.tensorHom (D.id (F.obj H)) (F.μ H H))
                (D.comp (D.comp (D.associator (F.obj H) (F.obj H) (F.obj H))
                  (D.comp (D.tensorHom (D.dagger (F.μ H H)) (D.id (F.obj H)))
                    (D.dagger (F.μ (C.tensorObj H H) H))))
                  (D.comp (F.map (C.tensorHom Δ (C.id H))) (F.μ H H)))) := by
            simp only [D.comp_assoc]
        _ = D.comp (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ)))
              (D.comp (D.tensorHom (D.id (F.obj H)) (F.μ H H))
                (D.comp (D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H H)))
                  (D.comp (D.dagger (F.μ H (C.tensorObj H H))) (F.map (C.associator H H H))))
                  (D.comp (F.map (C.tensorHom Δ (C.id H))) (F.μ H H)))) := by
            rw [F_assoc_conj F H H H]
        _ = D.comp (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ)))
              (D.comp (D.dagger (F.μ H (C.tensorObj H H)))
                (D.comp (F.map (C.associator H H H))
                  (D.comp (F.map (C.tensorHom Δ (C.id H))) (F.μ H H)))) := by
            rw [← D.comp_assoc (D.tensorHom (D.id (F.obj H)) (F.μ H H)),
              ← D.comp_assoc (D.tensorHom (D.id (F.obj H)) (F.μ H H)),
              ← D.tensorHom_comp, D.id_comp, F.μ_unitary_right, D.tensorHom_id, D.id_comp]
            simp only [D.comp_assoc]
        _ = D.comp (D.dagger (F.μ H H))
              (D.comp (F.map (C.comp (C.tensorHom (C.id H) (C.dagger Δ))
                (C.comp (C.associator H H H) (C.tensorHom Δ (C.id H))))) (F.μ H H)) := by
            rw [← D.comp_assoc (D.tensorHom (F.map (C.id H)) (F.map (C.dagger Δ))),
              F_tensorHom_conj F (C.id H) (C.dagger Δ)]
            simp only [F.map_comp, D.comp_assoc]
    have hR : D.comp Δ' (D.dagger Δ') =
        D.comp (D.dagger (F.μ H H)) (D.comp (F.map (C.comp Δ (C.dagger Δ))) (F.μ H H)) := by
      simp only [Δ', hΔ'd, F.map_comp, D.comp_assoc]
    rw [hL, hR]
    constructor
    · intro h; rw [h]
    · intro h
      have h' := congrArg (fun k => D.comp (F.μ H H) (D.comp k (D.dagger (F.μ H H)))) h
      simp only [D.comp_assoc] at h'
      rw [← D.comp_assoc (F.μ H H), F.μ_unitary_right, D.id_comp,
        ← D.comp_assoc (F.μ H H), F.μ_unitary_right, D.id_comp] at h'
      rw [D.comp_id, D.comp_id] at h'
      exact (e.fully_faithful _ _).1 h'
  exact ⟨fun ⟨a, b, c, d, f⟩ => ⟨h0.mp a, h1.mp b, h2.mp c, h3.mp d, h4.mp f⟩,
    fun ⟨a, b, c, d, f⟩ => ⟨h0.mpr a, h1.mpr b, h2.mpr c, h3.mpr d, h4.mpr f⟩⟩

private lemma isHModMor_iff_push {C D : SymMonDaggerCat} (e : SymMonDaggerEquiv C D)
    (H : C.Obj) (Δ : C.Hom H (C.tensorObj H H)) (V : C.Obj)
    (φ : C.Hom H (C.tensorObj H V)) :
    IsHModMor C H Δ V φ ↔
      IsHModMor D (e.functor.obj H)
        (D.comp (D.dagger (e.functor.μ H H)) (e.functor.map Δ))
        (e.functor.obj V)
        (D.comp (D.dagger (e.functor.μ H V)) (e.functor.map φ)) := by
  set F := e.functor
  set Δ' := D.comp (D.dagger (F.μ H H)) (F.map Δ)
  set φ' := D.comp (D.dagger (F.μ H V)) (F.map φ)
  have hΔ'd : D.dagger Δ' = D.comp (F.map (C.dagger Δ)) (F.μ H H) := by
    simp only [Δ', D.dagger_comp, D.dagger_dagger, F.map_dagger]
  have hL : D.comp φ' (D.dagger Δ') =
      D.comp (D.dagger (F.μ H V)) (D.comp (F.map (C.comp φ (C.dagger Δ))) (F.μ H H)) := by
    simp only [φ', hΔ'd, F.map_comp, D.comp_assoc]
  have hR : D.comp (D.tensorHom (D.dagger Δ') (D.id (F.obj V)))
      (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) (F.obj V)))
        (D.tensorHom (D.id (F.obj H)) φ')) =
      D.comp (D.dagger (F.μ H V))
        (D.comp (F.map (C.comp (C.tensorHom (C.dagger Δ) (C.id V))
          (C.comp (C.dagger (C.associator H H V)) (C.tensorHom (C.id H) φ)))) (F.μ H H)) := by
    have ht1 : D.tensorHom (D.dagger Δ') (D.id (F.obj V)) =
        D.comp (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V)))
          (D.tensorHom (F.μ H H) (D.id (F.obj V))) := by
      rw [← D.tensorHom_comp, F.map_id, D.id_comp, hΔ'd]
    have ht2 : D.tensorHom (D.id (F.obj H)) φ' =
        D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H V)))
          (D.tensorHom (F.map (C.id H)) (F.map φ)) := by
      rw [← D.tensorHom_comp, F.map_id, D.id_comp]
    have hμt : D.tensorHom (F.map (C.id H)) (F.map φ) =
        D.comp (D.dagger (F.μ H (C.tensorObj H V)))
          (D.comp (F.map (C.tensorHom (C.id H) φ)) (F.μ H H)) := by
      rw [← D.comp_assoc, ← F_tensorHom_conj F (C.id H) φ, D.comp_assoc, F.μ_unitary_left,
        D.comp_id]
    rw [ht1, ht2, hμt]
    calc D.comp (D.comp (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V)))
            (D.tensorHom (F.μ H H) (D.id (F.obj V))))
          (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) (F.obj V)))
            (D.comp (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H V)))
              (D.comp (D.dagger (F.μ H (C.tensorObj H V)))
                (D.comp (F.map (C.tensorHom (C.id H) φ)) (F.μ H H)))))
        = D.comp (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V)))
            (D.comp (D.comp (D.tensorHom (F.μ H H) (D.id (F.obj V)))
              (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) (F.obj V)))
                (D.tensorHom (D.id (F.obj H)) (D.dagger (F.μ H V)))))
              (D.comp (D.dagger (F.μ H (C.tensorObj H V)))
                (D.comp (F.map (C.tensorHom (C.id H) φ)) (F.μ H H)))) := by
          simp only [D.comp_assoc]
      _ = D.comp (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V)))
            (D.comp (D.comp (D.dagger (F.μ (C.tensorObj H H) V))
              (D.comp (F.map (C.dagger (C.associator H H V))) (F.μ H (C.tensorObj H V))))
              (D.comp (D.dagger (F.μ H (C.tensorObj H V)))
                (D.comp (F.map (C.tensorHom (C.id H) φ)) (F.μ H H)))) := by
          rw [F_assoc_dagger_conj F H H V]
      _ = D.comp (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V)))
            (D.comp (D.dagger (F.μ (C.tensorObj H H) V))
              (D.comp (F.map (C.dagger (C.associator H H V)))
                (D.comp (F.map (C.tensorHom (C.id H) φ)) (F.μ H H)))) := by
          simp only [D.comp_assoc]
          rw [← D.comp_assoc (F.μ H (C.tensorObj H V)), F.μ_unitary_right, D.id_comp]
      _ = D.comp (D.dagger (F.μ H V))
            (D.comp (F.map (C.comp (C.tensorHom (C.dagger Δ) (C.id V))
              (C.comp (C.dagger (C.associator H H V)) (C.tensorHom (C.id H) φ)))) (F.μ H H)) := by
          rw [← D.comp_assoc (D.tensorHom (F.map (C.dagger Δ)) (F.map (C.id V))),
            F_tensorHom_conj F (C.dagger Δ) (C.id V)]
          simp only [F.map_comp, D.comp_assoc]
  unfold IsHModMor
  rw [hL, hR]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg (fun k => D.comp (F.μ H V) (D.comp k (D.dagger (F.μ H H)))) h
    simp only [D.comp_assoc] at h'
    rw [← D.comp_assoc (F.μ H V), ← D.comp_assoc (F.μ H V), F.μ_unitary_right H V,
      D.id_comp, D.id_comp] at h'
    rw [F.μ_unitary_right H H, D.comp_id, D.comp_id] at h'
    exact (e.fully_faithful _ _).1 h'

private lemma frob_transport_unitary {D : SymMonDaggerCat} {H₀ H : D.Obj}
    (u : D.Hom H₀ H) (huL : D.comp (D.dagger u) u = D.id H₀)
    (huR : D.comp u (D.dagger u) = D.id H)
    (Δ : D.Hom H (D.tensorObj H H))
    (hFrob : IsSpecialCommFrobCoalg D H Δ)
    (hSep : ∀ (V W : D.Obj) (f : D.Hom (D.tensorObj H V) W),
      (∀ φ : D.Hom H (D.tensorObj H V), IsHModMor D H Δ V φ → IsZeroMor D (D.comp f φ)) →
      IsZeroMor D f) :
    let Δ₀ := D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u)
    IsSpecialCommFrobCoalg D H₀ Δ₀ ∧
    ∀ (V W : D.Obj) (f : D.Hom (D.tensorObj H₀ V) W),
      (∀ φ : D.Hom H₀ (D.tensorObj H₀ V), IsHModMor D H₀ Δ₀ V φ → IsZeroMor D (D.comp f φ)) →
      IsZeroMor D f := by
  intro Δ₀
  have hΔ₀d : D.dagger Δ₀ = D.comp (D.dagger u) (D.comp (D.dagger Δ) (D.tensorHom u u)) := by
    simp only [Δ₀, D.dagger_comp, D.dagger_tensorHom, D.dagger_dagger, D.comp_assoc]
  have htu : D.comp (D.tensorHom u u) (D.tensorHom (D.dagger u) (D.dagger u)) = D.id _ := by
    rw [← D.tensorHom_comp, huR, D.tensorHom_id]
  rcases hFrob with ⟨hH0, hSpec, hCoass, hCocom, hFr⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (not_congr (isZeroObj_of_unitary u huL huR)).mpr hH0
  · calc D.comp (D.dagger Δ₀) Δ₀
        = D.comp (D.dagger u) (D.comp (D.dagger Δ)
            (D.comp (D.comp (D.tensorHom u u) (D.tensorHom (D.dagger u) (D.dagger u)))
              (D.comp Δ u))) := by simp only [Δ₀, hΔ₀d, D.comp_assoc]
      _ = D.comp (D.dagger u) (D.comp (D.comp (D.dagger Δ) Δ) u) := by
          rw [htu, D.id_comp, D.comp_assoc]
      _ = D.id H₀ := by rw [hSpec, D.id_comp, huL]
  · have hL : D.comp (D.associator H₀ H₀ H₀) (D.comp (D.tensorHom Δ₀ (D.id H₀)) Δ₀) =
        D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.dagger u)))
          (D.comp (D.associator H H H) (D.comp (D.tensorHom Δ (D.id H)) (D.comp Δ u))) := by
      have ht : D.comp (D.tensorHom Δ₀ (D.id H₀)) Δ₀ =
          D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))
            (D.comp (D.tensorHom Δ (D.id H)) (D.comp Δ u)) := by
        simp only [Δ₀]
        calc D.comp (D.tensorHom (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u)) (D.id H₀))
              (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u))
            = D.comp (D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.id H₀))
                (D.tensorHom (D.comp Δ u) (D.id H₀)))
                (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u)) := by
              rw [← D.tensorHom_comp, D.id_comp]
          _ = D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.id H₀))
                (D.comp (D.tensorHom Δ (D.dagger u)) (D.comp Δ u)) := by
              simp only [D.comp_assoc]
              rw [← D.comp_assoc (D.tensorHom (D.comp Δ u) (D.id H₀)),
                ← D.tensorHom_comp, D.comp_assoc, huR, D.comp_id, D.id_comp]
          _ = D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))
                (D.comp (D.tensorHom Δ (D.id H)) (D.comp Δ u)) := by
              rw [← D.comp_assoc, ← D.tensorHom_comp, D.id_comp]
              have hsplit : D.tensorHom (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) Δ) (D.dagger u) =
                  D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))
                    (D.tensorHom Δ (D.id H)) := by
                rw [← D.tensorHom_comp, D.comp_id]
              rw [hsplit, D.comp_assoc]
      rw [ht, ← D.comp_assoc, D.associator_natural, D.comp_assoc]
    have hR : D.comp (D.tensorHom (D.id H₀) Δ₀) Δ₀ =
        D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.dagger u)))
          (D.comp (D.tensorHom (D.id H) Δ) (D.comp Δ u)) := by
      simp only [Δ₀]
      calc D.comp (D.tensorHom (D.id H₀) (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u)))
            (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u))
          = D.comp (D.comp (D.tensorHom (D.id H₀) (D.tensorHom (D.dagger u) (D.dagger u)))
              (D.tensorHom (D.id H₀) (D.comp Δ u)))
              (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ u)) := by
            rw [← D.tensorHom_comp, D.id_comp]
        _ = D.comp (D.tensorHom (D.id H₀) (D.tensorHom (D.dagger u) (D.dagger u)))
              (D.comp (D.tensorHom (D.dagger u) Δ) (D.comp Δ u)) := by
            simp only [D.comp_assoc]
            rw [← D.comp_assoc (D.tensorHom (D.id H₀) (D.comp Δ u)),
              ← D.tensorHom_comp, D.id_comp, D.comp_assoc, huR, D.comp_id]
        _ = D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.dagger u)))
              (D.comp (D.tensorHom (D.id H) Δ) (D.comp Δ u)) := by
            rw [← D.comp_assoc, ← D.tensorHom_comp, D.id_comp]
            have hsplit : D.tensorHom (D.dagger u) (D.comp (D.tensorHom (D.dagger u) (D.dagger u)) Δ) =
                D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.dagger u)))
                  (D.tensorHom (D.id H) Δ) := by
              rw [← D.tensorHom_comp, D.comp_id]
            rw [hsplit, D.comp_assoc]
    rw [hL, hR]
    have hCoass' : D.comp (D.associator H H H) (D.comp (D.tensorHom Δ (D.id H)) (D.comp Δ u)) =
        D.comp (D.tensorHom (D.id H) Δ) (D.comp Δ u) := by
      simp only [← D.comp_assoc]
      have h1 : D.comp (D.comp (D.associator H H H) (D.tensorHom Δ (D.id H))) Δ =
          D.comp (D.tensorHom (D.id H) Δ) Δ := by simpa only [D.comp_assoc] using hCoass
      rw [h1]
    rw [hCoass']
  · calc D.comp (D.braiding H₀ H₀) Δ₀
        = D.comp (D.comp (D.braiding H₀ H₀) (D.tensorHom (D.dagger u) (D.dagger u)))
            (D.comp Δ u) := by simp only [Δ₀, D.comp_assoc]
      _ = D.comp (D.tensorHom (D.dagger u) (D.dagger u))
            (D.comp (D.comp (D.braiding H H) Δ) u) := by
          rw [D.braiding_natural, D.comp_assoc, D.comp_assoc]
      _ = Δ₀ := by rw [hCocom]
  · have ht1 : D.tensorHom (D.id H₀) (D.dagger Δ₀) =
        D.comp (D.tensorHom (D.dagger u) (D.dagger u))
          (D.comp (D.tensorHom (D.id H) (D.dagger Δ)) (D.tensorHom u (D.tensorHom u u))) := by
      rw [← D.tensorHom_comp, ← D.tensorHom_comp, D.id_comp, huL, hΔ₀d]
    have ht2 : D.tensorHom Δ₀ (D.id H₀) =
        D.comp (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))
          (D.comp (D.tensorHom Δ (D.id H)) (D.tensorHom u u)) := by
      rw [← D.tensorHom_comp, ← D.tensorHom_comp, D.id_comp, huL]
    have hmid : D.comp (D.tensorHom u (D.tensorHom u u))
        (D.comp (D.associator H₀ H₀ H₀)
          (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))) =
        D.associator H H H := by
      rw [← D.comp_assoc, ← D.associator_natural, D.comp_assoc,
        ← D.tensorHom_comp, ← D.tensorHom_comp, huR, D.tensorHom_id, D.tensorHom_id, D.comp_id]
    calc D.comp (D.tensorHom (D.id H₀) (D.dagger Δ₀))
          (D.comp (D.associator H₀ H₀ H₀) (D.tensorHom Δ₀ (D.id H₀)))
        = D.comp (D.tensorHom (D.dagger u) (D.dagger u))
            (D.comp (D.tensorHom (D.id H) (D.dagger Δ))
              (D.comp (D.comp (D.tensorHom u (D.tensorHom u u))
                (D.comp (D.associator H₀ H₀ H₀)
                  (D.tensorHom (D.tensorHom (D.dagger u) (D.dagger u)) (D.dagger u))))
                (D.comp (D.tensorHom Δ (D.id H)) (D.tensorHom u u)))) := by
          rw [ht1, ht2]; simp only [D.comp_assoc]
      _ = D.comp (D.tensorHom (D.dagger u) (D.dagger u))
            (D.comp (D.comp (D.tensorHom (D.id H) (D.dagger Δ))
              (D.comp (D.associator H H H) (D.tensorHom Δ (D.id H))))
              (D.tensorHom u u)) := by
          rw [hmid]; simp only [D.comp_assoc]
      _ = D.comp (D.tensorHom (D.dagger u) (D.dagger u))
            (D.comp (D.comp Δ (D.dagger Δ)) (D.tensorHom u u)) := by rw [hFr]
      _ = D.comp Δ₀ (D.dagger Δ₀) := by
          simp only [Δ₀, hΔ₀d, D.comp_assoc]
          rw [← D.comp_assoc u (D.dagger u), huR, D.id_comp]
  · intro V W f hf
    set f' : D.Hom (D.tensorObj H V) W := D.comp f (D.tensorHom (D.dagger u) (D.id V))
    have hf' : IsZeroMor D f' := by
      apply hSep V W f'
      intro φ' hφ'
      set φ : D.Hom H₀ (D.tensorObj H₀ V) :=
        D.comp (D.tensorHom (D.dagger u) (D.id V)) (D.comp φ' u)
      have hφ : IsHModMor D H₀ Δ₀ V φ := by
        unfold IsHModMor at hφ' ⊢
        have hL : D.comp φ (D.dagger Δ₀) =
            D.comp (D.tensorHom (D.dagger u) (D.id V))
              (D.comp (D.comp φ' (D.dagger Δ)) (D.tensorHom u u)) := by
          simp only [φ, hΔ₀d, D.comp_assoc]
          rw [← D.comp_assoc u (D.dagger u), huR, D.id_comp]
        have hR : D.comp (D.tensorHom (D.dagger Δ₀) (D.id V))
            (D.comp (D.dagger (D.associator H₀ H₀ V)) (D.tensorHom (D.id H₀) φ)) =
            D.comp (D.tensorHom (D.dagger u) (D.id V))
              (D.comp (D.comp (D.tensorHom (D.dagger Δ) (D.id V))
                (D.comp (D.dagger (D.associator H H V)) (D.tensorHom (D.id H) φ')))
                (D.tensorHom u u)) := by
          have ha1 : D.tensorHom (D.dagger Δ₀) (D.id V) =
              D.comp (D.tensorHom (D.dagger u) (D.id V))
                (D.comp (D.tensorHom (D.dagger Δ) (D.id V))
                  (D.tensorHom (D.tensorHom u u) (D.id V))) := by
            rw [← D.tensorHom_comp, ← D.tensorHom_comp, D.id_comp, D.id_comp, hΔ₀d]
          have ha2 : D.tensorHom (D.id H₀) φ =
              D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.id V)))
                (D.comp (D.tensorHom (D.id H) φ') (D.tensorHom u u)) := by
            rw [← D.tensorHom_comp, ← D.tensorHom_comp, D.id_comp, huL]
          have hmid : D.comp (D.tensorHom (D.tensorHom u u) (D.id V))
              (D.comp (D.dagger (D.associator H₀ H₀ V))
                (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.id V)))) =
              D.dagger (D.associator H H V) := by
            have hnat := congrArg D.dagger (D.associator_natural (D.dagger u) (D.dagger u) (D.id V))
            simp only [D.dagger_comp, D.dagger_tensorHom, D.dagger_dagger, D.dagger_id] at hnat
            rw [← D.comp_assoc, hnat, D.comp_assoc, ← D.tensorHom_comp, ← D.tensorHom_comp,
              huR, D.id_comp, D.tensorHom_id, D.tensorHom_id, D.comp_id]
          rw [ha1, ha2]
          simp only [D.comp_assoc]
          have hmid' : D.comp (D.tensorHom (D.tensorHom u u) (D.id V))
              (D.comp (D.dagger (D.associator H₀ H₀ V))
                (D.comp (D.tensorHom (D.dagger u) (D.tensorHom (D.dagger u) (D.id V)))
                  (D.comp (D.tensorHom (D.id H) φ') (D.tensorHom u u)))) =
              D.comp (D.dagger (D.associator H H V))
                (D.comp (D.tensorHom (D.id H) φ') (D.tensorHom u u)) := by
            rw [← D.comp_assoc (D.dagger (D.associator H₀ H₀ V)),
              ← D.comp_assoc (D.tensorHom (D.tensorHom u u) (D.id V)), hmid]
          rw [hmid']
        rw [hL, hR, hφ']
      have hz := hf φ hφ
      have hcomp : D.comp f' φ' = D.comp (D.comp f φ) (D.dagger u) := by
        simp only [f', φ, D.comp_assoc]
        rw [huR, D.comp_id]
      rw [hcomp]
      exact isZeroMor_comp_right hz (D.dagger u)
    have hfeq : f = D.comp f' (D.tensorHom u (D.id V)) := by
      simp only [f', D.comp_assoc, ← D.tensorHom_comp, huL, D.id_comp, D.tensorHom_id, D.comp_id]
    rw [hfeq]
    exact isZeroMor_comp_right hf' _

private lemma hasGeneratingFrobCoalg_iff_of_equiv {C D : SymMonDaggerCat}
    (hEquiv : Nonempty (SymMonDaggerEquiv C D)) :
    HasGeneratingFrobCoalg C ↔ HasGeneratingFrobCoalg D := by
  rcases hEquiv with ⟨e⟩
  set F := e.functor
  constructor
  · rintro ⟨H, Δ, hFrob, hSep⟩
    refine ⟨F.obj H, D.comp (D.dagger (F.μ H H)) (F.map Δ),
      (isSpecialCommFrobCoalg_iff_push e H Δ).mp hFrob, ?_⟩
    intro V' W' f' hf'
    obtain ⟨V, uV, huVL, huVR⟩ := e.ess_surj_unitary V'
    obtain ⟨W, uW, huWL, huWR⟩ := e.ess_surj_unitary W'
    set gD : D.Hom (F.obj (C.tensorObj H V)) (F.obj W) :=
      D.comp (D.dagger uW) (D.comp f' (D.comp (D.tensorHom (D.id (F.obj H)) uV) (D.dagger (F.μ H V))))
    obtain ⟨g, hg⟩ := (e.fully_faithful (C.tensorObj H V) W).2 gD
    have hg0 : IsZeroMor C g := by
      apply hSep V W g
      intro φ hφ
      set φ' : D.Hom (F.obj H) (D.tensorObj (F.obj H) V') :=
        D.comp (D.tensorHom (D.id (F.obj H)) uV) (D.comp (D.dagger (F.μ H V)) (F.map φ))
      have hφ' : IsHModMor D (F.obj H) (D.comp (D.dagger (F.μ H H)) (F.map Δ)) V' φ' := by
        have h0 := (isHModMor_iff_push e H Δ V φ).mp hφ
        unfold IsHModMor at h0 ⊢
        calc D.comp φ' (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ)))
            = D.comp (D.tensorHom (D.id (F.obj H)) uV)
                (D.comp (D.comp (D.dagger (F.μ H V)) (F.map φ))
                  (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ)))) := by
              simp only [φ', D.comp_assoc]
          _ = D.comp (D.tensorHom (D.id (F.obj H)) uV)
                (D.comp (D.tensorHom (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ))) (D.id (F.obj V)))
                  (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) (F.obj V)))
                    (D.tensorHom (D.id (F.obj H)) (D.comp (D.dagger (F.μ H V)) (F.map φ))))) := by
              rw [h0]
          _ = D.comp (D.tensorHom (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ))) (D.id V'))
                (D.comp (D.tensorHom (D.tensorHom (D.id (F.obj H)) (D.id (F.obj H))) uV)
                  (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) (F.obj V)))
                    (D.tensorHom (D.id (F.obj H)) (D.comp (D.dagger (F.μ H V)) (F.map φ))))) := by
              rw [← D.comp_assoc, ← D.tensorHom_comp, D.id_comp, D.comp_id]
              have hsplit : D.tensorHom (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ))) uV =
                  D.comp (D.tensorHom (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ))) (D.id V'))
                    (D.tensorHom (D.tensorHom (D.id (F.obj H)) (D.id (F.obj H))) uV) := by
                rw [← D.tensorHom_comp, D.tensorHom_id, D.comp_id, D.id_comp]
              rw [hsplit, D.comp_assoc]
          _ = D.comp (D.tensorHom (D.dagger (D.comp (D.dagger (F.μ H H)) (F.map Δ))) (D.id V'))
                (D.comp (D.dagger (D.associator (F.obj H) (F.obj H) V'))
                  (D.tensorHom (D.id (F.obj H)) φ')) := by
              have hnat := congrArg D.dagger
                (D.associator_natural (D.id (F.obj H)) (D.id (F.obj H)) (D.dagger uV))
              simp only [D.dagger_comp, D.dagger_tensorHom, D.dagger_dagger, D.dagger_id] at hnat
              rw [← D.comp_assoc (D.tensorHom (D.tensorHom _ _) uV), hnat, D.comp_assoc,
                ← D.tensorHom_comp, D.id_comp]
      have hz' := hf' φ' hφ'
      rw [isZeroMor_iff_of_equiv e, F.map_comp, hg]
      have hcomp : D.comp gD (F.map φ) = D.comp (D.dagger uW) (D.comp f' φ') := by
        simp only [gD, φ', D.comp_assoc]
      rw [hcomp]
      exact isZeroMor_comp_left (D.dagger uW) hz'
    have hgD0 : IsZeroMor D gD := by
      rw [← hg]; exact (isZeroMor_iff_of_equiv e g).mp hg0
    have hf'_eq : f' =
        D.comp uW (D.comp gD (D.comp (F.μ H V) (D.tensorHom (D.id (F.obj H)) (D.dagger uV)))) := by
      simp only [gD, D.comp_assoc]
      rw [← D.comp_assoc (D.dagger (F.μ H V)), F.μ_unitary_left, D.id_comp,
        ← D.tensorHom_comp, D.id_comp, huVR, D.tensorHom_id, D.comp_id,
        ← D.comp_assoc uW, huWR, D.id_comp]
    rw [hf'_eq]
    exact isZeroMor_comp_left uW (isZeroMor_comp_right hgD0 _)
  · rintro ⟨H', Δ', hFrob', hSep'⟩
    obtain ⟨H, u, huL, huR⟩ := e.ess_surj_unitary H'
    obtain ⟨hFrob0, hSep0⟩ := frob_transport_unitary u huL huR Δ' hFrob' hSep'
    set Δ₀ := D.comp (D.tensorHom (D.dagger u) (D.dagger u)) (D.comp Δ' u)
    obtain ⟨Δ, hΔ⟩ := (e.fully_faithful H (C.tensorObj H H)).2 (D.comp (F.μ H H) Δ₀)
    have hΔ₀ : Δ₀ = D.comp (D.dagger (F.μ H H)) (F.map Δ) := by
      rw [hΔ, ← D.comp_assoc, F.μ_unitary_left, D.id_comp]
    rw [hΔ₀] at hFrob0 hSep0
    refine ⟨H, Δ, (isSpecialCommFrobCoalg_iff_push e H Δ).mpr hFrob0, ?_⟩
    intro V W f hf
    set f' : D.Hom (D.tensorObj (F.obj H) (F.obj V)) (F.obj W) := D.comp (F.map f) (F.μ H V)
    have hf'0 : IsZeroMor D f' := by
      apply hSep0 (F.obj V) (F.obj W) f'
      intro φ' hφ'
      obtain ⟨φ, hφ_eq⟩ := (e.fully_faithful H (C.tensorObj H V)).2 (D.comp (F.μ H V) φ')
      have hφ'_eq : φ' = D.comp (D.dagger (F.μ H V)) (F.map φ) := by
        rw [hφ_eq, ← D.comp_assoc, F.μ_unitary_left, D.id_comp]
      rw [hφ'_eq] at hφ' ⊢
      have hφC : IsHModMor C H Δ V φ := (isHModMor_iff_push e H Δ V φ).mpr hφ'
      have hz := (isZeroMor_iff_of_equiv e (C.comp f φ)).mp (hf φ hφC)
      have hcomp : D.comp f' (D.comp (D.dagger (F.μ H V)) (F.map φ)) = F.map (C.comp f φ) := by
        simp only [f', F.map_comp, D.comp_assoc]
        rw [← D.comp_assoc (F.μ H V), F.μ_unitary_right, D.id_comp]
      rw [hcomp]
      exact hz
    rw [isZeroMor_iff_of_equiv e]
    have hfeq : F.map f = D.comp f' (D.dagger (F.μ H V)) := by
      simp only [f', D.comp_assoc, F.μ_unitary_right, D.comp_id]
    rw [hfeq]
    exact isZeroMor_comp_right hf'0 (D.dagger (F.μ H V))

/-! ### Section 2: Zero objects/morphisms in `Rep(G)` and the forward direction -/

section RepZeroAndForward

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The zero unitary representation of `G` on `EuclideanSpace ℂ (Fin 0)`. -/
private noncomputable def zeroRep : UnitaryRep G where
  H := EuclideanSpace ℂ (Fin 0)
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  ρ := 1
  strongly_continuous := fun _ => continuous_const

private lemma isZeroObj_Rep_iff (X : UnitaryRep G) :
    IsZeroObj (RepCat G) X ↔ Subsingleton X.H := by
  constructor
  · intro hX
    rcases hX.1 X with ⟨hU⟩
    have h0 : (⟨0, fun _ _ => by simp⟩ : RepHom G X X) = (RepCat G).id X :=
      (hU.uniq _).trans (hU.uniq _).symm
    have hclm : (0 : X.H →L[ℂ] X.H) = ContinuousLinearMap.id ℂ X.H := congrArg RepHom.toCLM h0
    refine ⟨fun a b => ?_⟩
    have ha : (0 : X.H) = a := DFunLike.congr_fun hclm a
    have hb : (0 : X.H) = b := DFunLike.congr_fun hclm b
    exact ha.symm.trans hb
  · intro hSub
    refine ⟨fun (Y : UnitaryRep G) => ?_, fun (Y : UnitaryRep G) => ?_⟩
    · refine ⟨⟨⟨⟨0, fun _ _ => by simp⟩⟩, fun f => RepHom.ext G ?_⟩⟩
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    · refine ⟨⟨⟨⟨0, fun _ _ => by simp⟩⟩, fun f => RepHom.ext G ?_⟩⟩
      ext x
      exact Subsingleton.elim _ _

private lemma isZeroMor_Rep_iff {X Y : UnitaryRep G} (f : RepHom G X Y) :
    IsZeroMor (RepCat G) f ↔ f.toCLM = 0 := by
  constructor
  · rintro ⟨(Z : UnitaryRep G), hZ, a, b, rfl⟩
    have hSub : Subsingleton Z.H := (isZeroObj_Rep_iff G Z).mp hZ
    ext x
    change b.toCLM (a.toCLM x) = 0
    rw [Subsingleton.elim (a.toCLM x) 0, map_zero]
  · intro hf
    have hSub0 : Subsingleton (zeroRep G).H :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))
    refine ⟨zeroRep G, (isZeroObj_Rep_iff G (zeroRep G)).mpr hSub0,
      ⟨0, fun _ _ => by simp⟩, ⟨0, fun _ _ => by simp⟩, RepHom.ext G ?_⟩
    change f.toCLM = (0 : (zeroRep G).H →L[ℂ] Y.H).comp (0 : X.H →L[ℂ] (zeroRep G).H)
    simpa using hf

/-- Standard orthonormal basis vector `δ_i` in `ℓ²(ι, ℂ)`. -/
private noncomputable def lpDelta {ι : Type*} (i : ι) :
    lp (fun _ : ι => ℂ) 2 := by
  classical
  exact lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ)

/-- Linear isometry `ℓ²(ι, ℂ) →ₗᵢ[ℂ] E` induced by any orthonormal family `v : ι → E`. -/
private noncomputable def orthoLinearIsometry {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → E) (hv : Orthonormal ℂ v) : lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] E :=
  have hOrth : OrthogonalFamily ℂ (fun _ : ι => ℂ)
      (fun i => LinearIsometry.toSpanSingleton ℂ E (hv.1 i)) := by
    intro i j hij c₁ c₂
    simp only [LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
      hv.2 hij, mul_zero]
  hOrth.linearIsometry

private lemma orthoLinearIsometry_single {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → E) (hv : Orthonormal ℂ v) (i : ι) :
    orthoLinearIsometry v hv (lpDelta i) = v i := by
  classical
  have hOrth : OrthogonalFamily ℂ (fun _ : ι => ℂ)
      (fun j => LinearIsometry.toSpanSingleton ℂ E (hv.1 j)) := by
    intro j k hjk c₁ c₂
    simp only [LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
      hv.2 hjk, mul_zero]
  simpa only [orthoLinearIsometry, lpDelta, LinearIsometry.toSpanSingleton_apply, one_smul] using
    hOrth.linearIsometry_apply_single (i := i) (1 : ℂ)

/-- Two continuous linear maps out of `ℓ²(ι, ℂ)` agree if they agree on all basis vectors `δ_i`. -/
private lemma lp_ext_single {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : lp (fun _ : ι => ℂ) 2 →L[ℂ] E}
    (h : ∀ i : ι, f (lpDelta i) = g (lpDelta i)) : f = g := by
  classical
  ext ξ
  have hsum := lp.hasSum_single (E := fun _ : ι => ℂ) (p := 2) (by norm_num) ξ
  have hf : HasSum (fun i => f (lp.single (E := fun _ : ι => ℂ) 2 i (ξ i))) (f ξ) :=
    hsum.map f.toLinearMap f.continuous
  have hg : HasSum (fun i => g (lp.single (E := fun _ : ι => ℂ) 2 i (ξ i))) (g ξ) :=
    hsum.map g.toLinearMap g.continuous
  have heq : (fun i => f (lp.single (E := fun _ : ι => ℂ) 2 i (ξ i))) =
      fun i => g (lp.single (E := fun _ : ι => ℂ) 2 i (ξ i)) := by
    ext i
    have hsm : lp.single (E := fun _ : ι => ℂ) 2 i (ξ i) = ξ i • lpDelta i := by
      rw [lpDelta, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, h i]
  rw [heq] at hf
  exact hf.unique hg

private lemma inner_lpDelta {ι : Type*} [DecidableEq ι] (i j : ι) :
    inner ℂ (lpDelta i) (lpDelta j) = if i = j then (1 : ℂ) else 0 := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (lpDelta i) (lpDelta j)
  have hsingle : (fun k : ι => inner ℂ (lpDelta i k) (lpDelta j k)) =
      fun k => if k = i then (if i = j then (1 : ℂ) else 0) else 0 := by
    ext k
    simp only [lpDelta, lp.coeFn_single, Pi.single_apply]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j <;> simp [hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  rw [hsingle] at h
  exact h.unique (hasSum_ite_eq i (if i = j then (1 : ℂ) else 0))

/-- Left translation unitary on `ℓ²(G, ℂ)`. -/
private noncomputable def leftShiftL2 (g : G) :
    lp (fun _ : G => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2 := by
  classical
  have hOr : Orthonormal ℂ (fun x : G => lpDelta (g * x)) := by
    rw [orthonormal_iff_ite]
    intro x y
    simp only [inner_lpDelta, mul_right_inj]
  have hOrInv : Orthonormal ℂ (fun x : G => lpDelta (g⁻¹ * x)) := by
    rw [orthonormal_iff_ite]
    intro x y
    simp only [inner_lpDelta, mul_right_inj]
  set fwd : lp (fun _ : G => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2 :=
    orthoLinearIsometry _ hOr
  set bwd : lp (fun _ : G => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G => ℂ) 2 :=
    orthoLinearIsometry _ hOrInv
  refine LinearIsometryEquiv.ofBounds
    { toLinearMap := fwd.toLinearMap
      invFun := bwd
      left_inv := fun ξ => by
        have h : bwd.toContinuousLinearMap.comp fwd.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ _ :=
          lp_ext_single fun x => by
            simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
              ContinuousLinearMap.id_apply, fwd, bwd, orthoLinearIsometry_single, inv_mul_cancel_left]
        exact DFunLike.congr_fun h ξ
      right_inv := fun ξ => by
        have h : fwd.toContinuousLinearMap.comp bwd.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ _ :=
          lp_ext_single fun x => by
            simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
              ContinuousLinearMap.id_apply, fwd, bwd, orthoLinearIsometry_single, mul_inv_cancel_left]
        exact DFunLike.congr_fun h ξ }
    (fun ξ => le_of_eq (fwd.norm_map ξ))
    (fun ξ => le_of_eq (bwd.norm_map ξ))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma leftShiftL2_single (g x : G) :
    leftShiftL2 G g (lpDelta x) = lpDelta (g * x) := by
  classical
  exact orthoLinearIsometry_single (fun y : G => lpDelta (g * y))
    (by rw [orthonormal_iff_ite]; intro a b; simp only [inner_lpDelta, mul_right_inj]) x

/-- Left regular representation of a discrete group `G` on `ℓ²(G, ℂ)`. -/
private noncomputable def discreteRegRep [DiscreteTopology G] : UnitaryRep G where
  H := lp (fun _ : G => ℂ) 2
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  completeSpace := inferInstance
  ρ :=
    { toFun := leftShiftL2 G
      map_one' := by
        classical
        refine LinearIsometryEquiv.ext fun ξ => ?_
        have h : (leftShiftL2 G 1).toLinearIsometry.toContinuousLinearMap =
            ContinuousLinearMap.id ℂ _ :=
          lp_ext_single fun x => by
            simp only [LinearIsometry.coe_toContinuousLinearMap,
              LinearIsometryEquiv.coe_toLinearIsometry, leftShiftL2_single, one_mul,
              ContinuousLinearMap.id_apply]
        exact DFunLike.congr_fun h ξ
      map_mul' := fun g₁ g₂ => by
        classical
        refine LinearIsometryEquiv.ext fun ξ => ?_
        have h : (leftShiftL2 G (g₁ * g₂)).toLinearIsometry.toContinuousLinearMap =
            (leftShiftL2 G g₁).toLinearIsometry.toContinuousLinearMap.comp
              (leftShiftL2 G g₂).toLinearIsometry.toContinuousLinearMap :=
          lp_ext_single fun x => by
            simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
              LinearIsometryEquiv.coe_toLinearIsometry, leftShiftL2_single, mul_assoc]
        exact DFunLike.congr_fun h ξ }
  strongly_continuous := fun _ => continuous_of_discreteTopology

private lemma forward_discrete [DiscreteTopology G] :
    HasGeneratingFrobCoalg (RepCat G) := by
  classical
  set H := discreteRegRep G
  let δ : G → H.H := fun x => lpDelta x
  have hδ_inner : ∀ x y : G, inner ℂ (δ x) (δ y) = if x = y then (1 : ℂ) else 0 := fun x y =>
    inner_lpDelta x y
  have hOrDiag : Orthonormal ℂ (fun x : G => pureTensor (δ x) (δ x)) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [inner_pureTensor, hδ_inner]
    split_ifs <;> simp
  set Δclm : H.H →L[ℂ] HilbTensor H.H H.H :=
    (orthoLinearIsometry (fun x : G => pureTensor (δ x) (δ x)) hOrDiag).toContinuousLinearMap
  have hΔ_single : ∀ x : G, Δclm (δ x) = pureTensor (δ x) (δ x) := fun x =>
    orthoLinearIsometry_single _ hOrDiag x
  have hΔ_adj : ∀ x y : G, Δclm.adjoint (pureTensor (δ x) (δ y)) = if x = y then δ x else 0 := by
    intro x y
    refine ext_inner_left ℂ fun z => ?_
    have hclm : innerSL ℂ (Δclm.adjoint (pureTensor (δ x) (δ y))) =
        innerSL ℂ (if x = y then δ x else 0) := by
      refine lp_ext_single fun w => ?_
      change inner ℂ (Δclm.adjoint (pureTensor (δ x) (δ y))) (δ w) =
        inner ℂ (if x = y then δ x else 0) (δ w)
      rw [ContinuousLinearMap.adjoint_inner_left, hΔ_single, inner_pureTensor,
        hδ_inner, hδ_inner]
      by_cases hxy : x = y
      · subst hxy; rw [if_pos rfl, hδ_inner]; by_cases hxw : x = w <;> simp [hxw]
      · rw [if_neg hxy, inner_zero_left]
        by_cases hxw : x = w
        · subst hxw; simp [Ne.symm hxy]
        · simp [hxw]
    have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hclm z)
    simpa only [innerSL_apply_apply, inner_conj_symm] using h
  set Δ : RepHom G H (tensorRep G H H) :=
    ⟨Δclm, fun g v => by
      have h : Δclm.comp (H.ρ g).toLinearIsometry.toContinuousLinearMap =
          (hilbTensorMap (H.ρ g).toLinearIsometry.toContinuousLinearMap
            (H.ρ g).toLinearIsometry.toContinuousLinearMap).comp Δclm :=
        lp_ext_single fun x => by
          change Δclm (leftShiftL2 G g (lpDelta x)) =
            hilbTensorMap (H.ρ g).toLinearIsometry.toContinuousLinearMap
              (H.ρ g).toLinearIsometry.toContinuousLinearMap (Δclm (lpDelta x))
          rw [leftShiftL2_single, hΔ_single, hΔ_single, hilbTensorMap_pureTensor]
          change pureTensor (lpDelta (g * x)) (lpDelta (g * x)) =
            pureTensor (leftShiftL2 G g (lpDelta x)) (leftShiftL2 G g (lpDelta x))
          rw [leftShiftL2_single]
      exact DFunLike.congr_fun h v⟩
  refine ⟨H, Δ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- ¬ IsZeroObj (RepCat G) H
    rw [isZeroObj_Rep_iff]
    intro hSub
    have h1 : δ (1 : G) = 0 := Subsingleton.elim _ _
    have h2 : (1 : ℂ) = 0 := by
      have := congrArg (fun ξ : lp (fun _ : G => ℂ) 2 => ξ (1 : G)) h1
      change lpDelta (1 : G) (1 : G) = (0 : lp (fun _ : G => ℂ) 2) (1 : G) at this
      simp only [lpDelta, lp.coeFn_single, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] at this
      exact this
    exact one_ne_zero h2
  · -- Δ† ∘ Δ = id H
    refine RepHom.ext G (lp_ext_single fun x => ?_)
    change Δclm.adjoint (Δclm (δ x)) = δ x
    rw [hΔ_single, hΔ_adj, if_pos rfl]
  · -- Coassociativity
    refine RepHom.ext G ?_
    change hilbAssoc.comp ((hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H)).comp Δclm) =
      (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm).comp Δclm
    refine lp_ext_single fun x => ?_
    change hilbAssoc (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H) (Δclm (δ x))) =
      hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm (Δclm (δ x))
    rw [hΔ_single, hilbTensorMap_pureTensor, hilbTensorMap_pureTensor,
      ContinuousLinearMap.id_apply, hΔ_single, hilbAssoc_pureTensor]
  · -- Cocommutativity
    refine RepHom.ext G ?_
    change hilbBraid.comp Δclm = Δclm
    refine lp_ext_single fun x => ?_
    change hilbBraid (Δclm (δ x)) = Δclm (δ x)
    rw [hΔ_single, hilbBraid_pureTensor]
  · -- Frobenius law
    refine RepHom.ext G ?_
    change (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm.adjoint).comp
        (hilbAssoc.comp (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H))) =
      Δclm.comp Δclm.adjoint
    refine ext_pureTensor fun u v => ?_
    have h1 : ∀ x : G,
        ((hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm.adjoint).comp
          (hilbAssoc.comp (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H)))).comp
          (pureTensorL (δ x)) =
        (Δclm.comp Δclm.adjoint).comp (pureTensorL (δ x)) := fun x =>
      lp_ext_single fun y => by
        change hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm.adjoint
            (hilbAssoc (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H) (pureTensor (δ x) (δ y)))) =
          Δclm (Δclm.adjoint (pureTensor (δ x) (δ y)))
        rw [hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply, hΔ_single,
          hilbAssoc_pureTensor, hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply,
          hΔ_adj]
        split_ifs
        · rw [hΔ_single]
        · rw [pureTensor_zero_right, map_zero]
    have h2 : (((hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm.adjoint).comp
          (hilbAssoc.comp (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H)))).comp
          (pureTensorL.flip v)) =
        ((Δclm.comp Δclm.adjoint).comp (pureTensorL.flip v)) :=
      lp_ext_single fun x => DFunLike.congr_fun (h1 x) v
    exact DFunLike.congr_fun h2 u
  · -- Separating property
    intro (V : UnitaryRep G) (W : UnitaryRep G) (f : RepHom G (tensorRep G H V) W) hf
    refine (isZeroMor_Rep_iff G f).mpr ?_
    let fclm : HilbTensor H.H V.H →L[ℂ] W.H := f.toCLM
    -- For every w : V.H, construct φ_w (δ x) = pureTensor (δ x) (V.ρ x w)
    have hkill : ∀ (x : G) (u : V.H), fclm (pureTensor (δ x) u) = 0 := by
      intro x u
      by_cases hu : u = 0
      · rw [hu, pureTensor_zero_right, map_zero]
      · set w : V.H := V.ρ x⁻¹ u
        have hw : ‖w‖ ≠ 0 := by
          rw [LinearIsometryEquiv.norm_map]; exact norm_ne_zero_iff.mpr hu
        have hOrW : Orthonormal ℂ (fun y : G => pureTensor (δ y) ((‖w‖⁻¹ : ℂ) • V.ρ y w)) := by
          rw [orthonormal_iff_ite]
          intro y₁ y₂
          rw [inner_pureTensor, hδ_inner]
          split_ifs with h12
          · subst h12
            rw [inner_smul_left, inner_smul_right, (V.ρ y₁).inner_map_map,
              inner_self_eq_norm_sq_to_K]
            simp only [RCLike.conj_inv, Complex.conj_ofReal]
            have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
            field_simp [hnw]
            rfl
          · simp
        set φclm : H.H →L[ℂ] HilbTensor H.H V.H :=
          (‖w‖ : ℂ) • (orthoLinearIsometry _ hOrW).toContinuousLinearMap
        have hφ_single : ∀ y : G, φclm (δ y) = pureTensor (δ y) (V.ρ y w) := by
          intro y
          change (‖w‖ : ℂ) • (orthoLinearIsometry _ hOrW (lpDelta y)) = _
          rw [orthoLinearIsometry_single, ← pureTensor_smul_right, smul_smul]
          have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
          rw [mul_inv_cancel₀ hnw, one_smul]
        set φ : RepHom G H (tensorRep G H V) :=
          ⟨φclm, fun g z => by
            have h : φclm.comp (H.ρ g).toLinearIsometry.toContinuousLinearMap =
                (hilbTensorMap (H.ρ g).toLinearIsometry.toContinuousLinearMap
                  (V.ρ g).toLinearIsometry.toContinuousLinearMap).comp φclm :=
              lp_ext_single fun y => by
                change φclm (leftShiftL2 G g (lpDelta y)) =
                  hilbTensorMap (H.ρ g).toLinearIsometry.toContinuousLinearMap
                    (V.ρ g).toLinearIsometry.toContinuousLinearMap (φclm (lpDelta y))
                rw [leftShiftL2_single, hφ_single, hφ_single, hilbTensorMap_pureTensor]
                change pureTensor (lpDelta (g * y)) (V.ρ (g * y) w) =
                  pureTensor (leftShiftL2 G g (lpDelta y)) (V.ρ g (V.ρ y w))
                rw [leftShiftL2_single, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
            exact DFunLike.congr_fun h z⟩
        have hφmod : IsHModMor (RepCat G) H Δ V φ := by
          refine RepHom.ext G ?_
          change φclm.comp Δclm.adjoint =
            (hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)).comp
              ((hilbAssoc (H₁ := H.H) (H₂ := H.H) (H₃ := V.H)).adjoint.comp
                (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm))
          refine ext_pureTensor fun a b => ?_
          have h1 : ∀ y : G,
              (φclm.comp Δclm.adjoint).comp (pureTensorL (δ y)) =
              ((hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)).comp
                ((hilbAssoc (H₁ := H.H) (H₂ := H.H) (H₃ := V.H)).adjoint.comp
                  (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm))).comp
                (pureTensorL (δ y)) := fun y =>
            lp_ext_single fun z => by
              change φclm (Δclm.adjoint (pureTensor (δ y) (δ z))) =
                hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)
                  (hilbAssoc.adjoint (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm
                    (pureTensor (δ y) (δ z))))
              rw [hΔ_adj, hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply, hφ_single,
                hilbAssoc_adjoint, hilbAssocInv_pureTensor, hilbTensorMap_pureTensor,
                ContinuousLinearMap.id_apply, hΔ_adj]
              split_ifs with hyz
              · subst hyz; rw [hφ_single]
              · rw [map_zero, pureTensor_zero_left]
          have h2 : (φclm.comp Δclm.adjoint).comp (pureTensorL.flip b) =
              ((hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)).comp
                ((hilbAssoc (H₁ := H.H) (H₂ := H.H) (H₃ := V.H)).adjoint.comp
                  (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm))).comp
                (pureTensorL.flip b) :=
            lp_ext_single fun y => DFunLike.congr_fun (h1 y) b
          exact DFunLike.congr_fun h2 a
        have hzero : fclm.comp φclm = 0 := (isZeroMor_Rep_iff G _).mp (hf φ hφmod)
        have hval := DFunLike.congr_fun hzero (δ x)
        simp only [ContinuousLinearMap.comp_apply, zero_apply, hφ_single] at hval
        have hxu : V.ρ x w = u := by
          change (V.ρ x * V.ρ x⁻¹) u = u
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        rwa [hxu] at hval
    change fclm = 0
    refine ext_pureTensor fun a u => ?_
    have h2 : fclm.comp ((pureTensorL (H₁ := H.H) (H₂ := V.H)).flip u) = 0 :=
      lp_ext_single (ι := G) (E := W.H)
        (f := fclm.comp ((pureTensorL (H₁ := H.H) (H₂ := V.H)).flip u)) (g := 0) fun x => by
          change fclm (pureTensor (δ x) u) = 0
          exact hkill x u
    exact DFunLike.congr_fun h2 a

end RepZeroAndForward

/-! ### Section 3: Converse direction — Hilbert–Schmidt algebra and minimal idempotent -/

section ConverseAlgebra

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Tensor product of a Hilbert basis `b : HilbertBasis ι ℂ E` with itself. -/
private noncomputable def hilbTensorBasis {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) : HilbertBasis (ι × ι) ℂ (HilbTensor E E) := by
  classical
  have hv : Orthonormal ℂ (fun p : ι × ι => pureTensor (b p.1) (b p.2)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [inner_pureTensor, orthonormal_iff_ite.mp b.orthonormal i₁ i₂,
      orthonormal_iff_ite.mp b.orthonormal j₁ j₂]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  refine HilbertBasis.mkOfOrthogonalEqBot hv ?_
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  have horth_pure : ∀ (x y : E), inner ℂ (pureTensor x y) z = 0 := by
    have hbasis : ∀ i j : ι, inner ℂ (pureTensor (b i) (b j)) z = 0 := fun i j => by
      have hmem : pureTensor (b i) (b j) ∈
          Submodule.span ℂ (Set.range (fun p : ι × ι => pureTensor (b p.1) (b p.2))) :=
        Submodule.subset_span ⟨(i, j), rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hmem hz
    have h1 : ∀ (i : ι) (y : E), inner ℂ (pureTensor (b i) y) z = 0 := by
      intro i y
      have hclm : (innerSL ℂ z).comp (pureTensorL (b i)) = 0 := by
        have hzero : ∀ j : ι, ((innerSL ℂ z).comp (pureTensorL (b i))) (b j) = 0 := fun j => by
          simp only [ContinuousLinearMap.comp_apply, pureTensorL_apply, innerSL_apply_apply]
          rw [← inner_conj_symm, hbasis i j, map_zero]
        ext w
        have hsum := (b.hasSum_repr w).map ((innerSL ℂ z).comp (pureTensorL (b i))).toLinearMap
          ((innerSL ℂ z).comp (pureTensorL (b i))).continuous
        dsimp only [Function.comp_def] at hsum
        simp only [ContinuousLinearMap.coe_coe] at hsum
        have hfn : (fun j => ((innerSL ℂ z).comp (pureTensorL (b i))) (b.repr w j • b j)) =
            fun _ => (0 : ℂ) := by
          ext j; rw [map_smul, hzero j, smul_zero]
        change ((innerSL ℂ z).comp (pureTensorL (b i))) w = 0
        rw [hfn] at hsum
        exact (hasSum_zero.unique hsum).symm
      have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hclm y)
      simpa only [ContinuousLinearMap.comp_apply, pureTensorL_apply, innerSL_apply_apply,
        inner_conj_symm, zero_apply, map_zero] using h
    intro x y
    have hclm : (innerSL ℂ z).comp (pureTensorL.flip y) = 0 := by
      have hzero : ∀ i : ι, ((innerSL ℂ z).comp (pureTensorL.flip y)) (b i) = 0 := fun i => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          pureTensorL_apply, innerSL_apply_apply]
        rw [← inner_conj_symm, h1 i y, map_zero]
      ext w
      have hsum := (b.hasSum_repr w).map ((innerSL ℂ z).comp (pureTensorL.flip y)).toLinearMap
        ((innerSL ℂ z).comp (pureTensorL.flip y)).continuous
      dsimp only [Function.comp_def] at hsum
      simp only [ContinuousLinearMap.coe_coe] at hsum
      have hfn : (fun i => ((innerSL ℂ z).comp (pureTensorL.flip y)) (b.repr w i • b i)) =
          fun _ => (0 : ℂ) := by
        ext i; rw [map_smul, hzero i, smul_zero]
      change ((innerSL ℂ z).comp (pureTensorL.flip y)) w = 0
      rw [hfn] at hsum
      exact (hasSum_zero.unique hsum).symm
    have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hclm x)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      pureTensorL_apply, innerSL_apply_apply, inner_conj_symm, zero_apply, map_zero] using h
  have hclm : innerSL ℂ z = 0 :=
    ext_pureTensor fun x y => by
      simp only [innerSL_apply_apply, zero_apply]
      rw [← inner_conj_symm, horth_pure x y, map_zero]
  have hzz : inner ℂ z z = 0 := DFunLike.congr_fun hclm z
  exact inner_self_eq_zero.mp hzz

private lemma hilbTensorBasis_apply {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) (p : ι × ι) :
    hilbTensorBasis b p = pureTensor (b p.1) (b p.2) := by
  classical
  simp only [hilbTensorBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- A commuting family of endomorphisms on a nonzero finite-dimensional complex vector space has a
common eigenvector. -/
private lemma exists_common_eigenvector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (A : ι → Module.End ℂ E)
    (hcomm : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i) :
    ∀ (n : ℕ) (S : Submodule ℂ E),
      0 < Module.finrank ℂ S → Module.finrank ℂ S ≤ n →
      (∀ i (u : E), u ∈ S → A i u ∈ S) →
      ∃ v : E, v ∈ S ∧ v ≠ 0 ∧ ∃ χ : ι → ℂ, ∀ i, A i v = χ i • v := by
  intro n
  induction n with
  | zero =>
    intro S hpos hle _
    omega
  | succ n ih =>
    intro S hpos hle hinv
    by_cases hscal : ∀ i : ι, ∃ c : ℂ, ∀ u ∈ S, A i u = c • u
    · have hne : S ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hvS, hv0, fun i => (hscal i).choose, fun i => (hscal i).choose_spec v hvS⟩
    · push Not at hscal
      obtain ⟨i₀, hi₀⟩ := hscal
      have : Nontrivial S := Module.nontrivial_of_finrank_pos hpos
      set A₀ : Module.End ℂ S := (A i₀).restrict (fun u hu => hinv i₀ u hu)
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue A₀
      have hne_eig : Module.End.eigenspace A₀ c₀ ≠ ⊥ := hc₀
      obtain ⟨⟨u₀, hu₀S⟩, hu₀eig, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_eig
      set S' : Submodule ℂ E :=
        { carrier := {u : E | u ∈ S ∧ A i₀ u = c₀ • u}
          zero_mem' := ⟨S.zero_mem, by simp⟩
          add_mem' := fun ⟨haS, ha⟩ ⟨hbS, hb⟩ => ⟨S.add_mem haS hbS, by simp [ha, hb]⟩
          smul_mem' := fun c _ ⟨haS, ha⟩ =>
            ⟨S.smul_mem c haS, by rw [map_smul, ha, smul_comm]⟩ }
      have hS'le : S' ≤ S := fun _ hu => hu.1
      have hS'lt : S' < S := by
        refine lt_of_le_of_ne hS'le fun heq => ?_
        obtain ⟨u, huS, huNe⟩ := hi₀ c₀
        have huS' : u ∈ S' := heq.symm ▸ huS
        exact huNe huS'.2
      have hfin_lt : Module.finrank ℂ S' < Module.finrank ℂ S :=
        Submodule.finrank_lt_finrank_of_lt hS'lt
      have hS'pos : 0 < Module.finrank ℂ S' := by
        have hmem : u₀ ∈ S' := by
          refine ⟨hu₀S, ?_⟩
          have h1 : A₀ ⟨u₀, hu₀S⟩ = c₀ • ⟨u₀, hu₀S⟩ :=
            Module.End.mem_eigenspace_iff.mp hu₀eig
          exact congrArg Subtype.val h1
        have hu₀0 : u₀ ≠ 0 := fun h => hu₀ne (Subtype.ext h)
        have hne : S' ≠ ⊥ := fun hbot => hu₀0 (by rw [hbot, Submodule.mem_bot] at hmem; exact hmem)
        have : Nontrivial S' := ⟨⟨⟨u₀, hmem⟩, 0, fun h => hu₀0 (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hS'inv : ∀ i (u : E), u ∈ S' → A i u ∈ S' := by
        intro i u ⟨huS, huEq⟩
        refine ⟨hinv i u huS, ?_⟩
        have hc := LinearMap.congr_fun (hcomm i₀ i) u
        simp only [LinearMap.comp_apply] at hc
        rw [hc, huEq, map_smul]
      obtain ⟨v, hvS', hv0, χ, hχ⟩ := ih S' hS'pos (by omega) hS'inv
      exact ⟨v, hS'le hvS', hv0, χ, hχ⟩

/-- Complex inner product expansion of `‖a - b‖ ^ 2`. -/
private lemma hilb_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * Complex.re (inner ℂ a b) + ‖b‖ ^ 2 := by
  have h : inner ℂ (a - b) (a - b) =
      inner ℂ a a - inner ℂ a b - inner ℂ b a + inner ℂ b b := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hre := congrArg (RCLike.re (K := ℂ)) h
  simp only [map_add, map_sub, inner_self_eq_norm_sq] at hre
  have hba : RCLike.re (K := ℂ) (inner ℂ b a) = RCLike.re (K := ℂ) (inner ℂ a b) := by
    rw [← inner_conj_symm a b, RCLike.re_to_complex, RCLike.re_to_complex, Complex.conj_re]
  rw [hba, RCLike.re_to_complex] at hre
  linarith

/-- A nonzero Hilbert–Schmidt operator `A` on a complex Hilbert space `E` admits a unit
eigenvector for `A† ∘ A` with eigenvalue `‖A‖^2`. -/
private lemma hilbertSchmidt_exists_max_eigenvector {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) (A : E →L[ℂ] E) (C : ℝ)
    (hHS : HasSum (fun i : ι => ‖A (b i)‖ ^ 2) C) (hA_pos : 0 < ‖A‖) :
    ∃ v₀ : E, ‖v₀‖ = 1 ∧ (A.adjoint.comp A) v₀ = ((‖A‖ ^ 2 : ℝ) : ℂ) • v₀ := by
  classical
  set T : E →L[ℂ] E := A.adjoint.comp A
  set lam : ℝ := ‖A‖ ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos hA_pos
  have hT_bound : ∀ v : E, ‖T v‖ ≤ lam * ‖v‖ := fun v =>
    calc ‖A.adjoint (A v)‖ ≤ ‖A.adjoint‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖A‖ * ‖A v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * (‖A‖ * ‖v‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = lam * ‖v‖ := by ring
  -- Tail bound for A on vectors orthogonal to F
  have htail : ∀ (F : Finset ι) (w : E), (∀ i ∈ F, inner ℂ (b i) w = 0) →
      ‖A w‖ ≤ ‖w‖ * Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := by
    intro F w hw
    have hsum_w := (b.hasSum_repr w).map A.toLinearMap A.continuous
    dsimp only [Function.comp_def] at hsum_w
    simp only [ContinuousLinearMap.coe_coe] at hsum_w
    have hle_sum : ∀ s : Finset ι,
        ‖∑ i ∈ s, A (b.repr w i • b i)‖ ≤
          ‖w‖ * Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := by
      intro s
      have hsplit : ∑ i ∈ s, A (b.repr w i • b i) =
          ∑ i ∈ s \ F, b.repr w i • A (b i) := by
        rw [← Finset.sum_subset Finset.sdiff_subset]
        · refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
        · intro i his hiNot
          have hiF : i ∈ F := by
            by_contra hniF; exact hiNot (Finset.mem_sdiff.mpr ⟨his, hniF⟩)
          rw [map_smul, b.repr_apply_apply, hw i hiF, zero_smul]
      rw [hsplit]
      have htri : ‖∑ i ∈ s \ F, b.repr w i • A (b i)‖ ≤
          ∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖ := by
        calc ‖∑ i ∈ s \ F, b.repr w i • A (b i)‖
            ≤ ∑ i ∈ s \ F, ‖b.repr w i • A (b i)‖ := norm_sum_le _ _
          _ = ∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖ := by simp [norm_smul]
      have hcs : (∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖) ^ 2 ≤
          (∑ i ∈ s \ F, ‖b.repr w i‖ ^ 2) * (∑ i ∈ s \ F, ‖A (b i)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (s \ F) (fun i => ‖b.repr w i‖) (fun i => ‖A (b i)‖)
      have hb1 : ∑ i ∈ s \ F, ‖b.repr w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have h := b.orthonormal.sum_inner_products_le (s := s \ F) w
        simpa only [b.repr_apply_apply] using h
      have hb2 : ∑ i ∈ s \ F, ‖A (b i)‖ ^ 2 ≤ C - ∑ i ∈ F, ‖A (b i)‖ ^ 2 := by
        have hdisj : Disjoint (s \ F) F := Finset.sdiff_disjoint
        have hunion : ∑ i ∈ (s \ F) ∪ F, ‖A (b i)‖ ^ 2 ≤ C := by
          have hs := hHS.summable
          calc ∑ i ∈ (s \ F) ∪ F, ‖A (b i)‖ ^ 2
              ≤ ∑' i : ι, ‖A (b i)‖ ^ 2 :=
                hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
            _ = C := hHS.tsum_eq
        rw [Finset.sum_union hdisj] at hunion
        linarith
      have hsub_nn : 0 ≤ C - ∑ i ∈ F, ‖A (b i)‖ ^ 2 := by
        have hs := hHS.summable
        have := hs.sum_le_tsum F (fun _ _ => sq_nonneg _)
        rw [hHS.tsum_eq] at this; linarith
      have hcs2 : ∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖ ≤
          ‖w‖ * Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := by
        have hsq : (∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖) ^ 2 ≤
            (‖w‖ * Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsub_nn]
          calc (∑ i ∈ s \ F, ‖b.repr w i‖ * ‖A (b i)‖) ^ 2
              ≤ (∑ i ∈ s \ F, ‖b.repr w i‖ ^ 2) * (∑ i ∈ s \ F, ‖A (b i)‖ ^ 2) := hcs
            _ ≤ ‖w‖ ^ 2 * (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := by gcongr
        exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq
      exact htri.trans hcs2
    exact le_of_tendsto hsum_w.norm (Filter.Eventually.of_forall hle_sum)
  -- Pick maximizing sequence v_n with ‖v_n‖ = 1 and ‖A (v_n)‖ → ‖A‖
  have hex_seq : ∀ n : ℕ, ∃ v : E, ‖v‖ = 1 ∧ ‖A‖ - ((n : ℝ) + 1)⁻¹ < ‖A v‖ := by
    intro n
    have hlt : ‖A‖ - ((n : ℝ) + 1)⁻¹ < ‖A‖ := by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    by_contra h
    push Not at h
    have hle : ‖A‖ ≤ max 0 (‖A‖ - ((n : ℝ) + 1)⁻¹) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun u => ?_
      by_cases hu : u = 0
      · simp [hu]
      · have hunit : ‖(‖u‖⁻¹ : ℂ) • u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
        have h1 := h ((‖u‖⁻¹ : ℂ) • u) hunit
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg u)] at h1
        have h2 : ‖A u‖ ≤ (‖A‖ - ((n : ℝ) + 1)⁻¹) * ‖u‖ := by
          have := mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
          rwa [mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul] at this
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
    rcases max_cases (0 : ℝ) (‖A‖ - ((n : ℝ) + 1)⁻¹) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hle; linarith
    · rw [hm] at hle; linarith
  choose vn hvn_norm hvn_lb using hex_seq
  have hvn_tendsto : Filter.Tendsto (fun n => ‖A (vn n)‖) Filter.atTop (nhds ‖A‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ => ‖A‖ - ((n : ℝ) + 1)⁻¹) (h := fun _ => ‖A‖) ?_ tendsto_const_nhds
      (fun n => (hvn_lb n).le) (fun n => by
        simpa [hvn_norm n] using ContinuousLinearMap.le_opNorm A (vn n))
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  have hT_approx : Filter.Tendsto (fun n => T (vn n) - (lam : ℂ) • vn n) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_le : ∀ n : ℕ, ‖T (vn n) - (lam : ℂ) • vn n‖ ^ 2 ≤
        2 * lam * (lam - ‖A (vn n)‖ ^ 2) := by
      intro n
      have hexp : ‖T (vn n) - (lam : ℂ) • vn n‖ ^ 2 =
          ‖T (vn n)‖ ^ 2 - 2 * Complex.re (inner ℂ (T (vn n)) ((lam : ℂ) • vn n)) +
            ‖(lam : ℂ) • vn n‖ ^ 2 := hilb_norm_sub_sq _ _
      have hin : Complex.re (inner ℂ (T (vn n)) ((lam : ℂ) • vn n)) =
          lam * ‖A (vn n)‖ ^ 2 := by
        rw [inner_smul_right]
        have h1 : inner ℂ (T (vn n)) (vn n) = inner ℂ (A (vn n)) (A (vn n)) :=
          ContinuousLinearMap.adjoint_inner_left A (vn n) (A (vn n))
        rw [h1, inner_self_eq_norm_sq_to_K]
        simp [sq]
      have hTn : ‖T (vn n)‖ ^ 2 ≤ lam ^ 2 := by
        have h1 := hT_bound (vn n); rw [hvn_norm n, mul_one] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hln : ‖(lam : ℂ) • vn n‖ ^ 2 = lam ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, hvn_norm n, mul_one]
      rw [hexp, hin, hln]
      linarith
    have hsq_tend : Filter.Tendsto (fun n => ‖T (vn n) - (lam : ℂ) • vn n‖ ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) hsq_le ?_
      have h1 : Filter.Tendsto (fun n => 2 * lam * (lam - ‖A (vn n)‖ ^ 2))
          Filter.atTop (nhds (2 * lam * (lam - ‖A‖ ^ 2))) :=
        (tendsto_const_nhds.sub (hvn_tendsto.pow 2)).const_mul _
      simpa [lam] using h1
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  -- Countable support K = ⋃ k, F_k for compactness of A on {vn}
  have hex_F : ∀ k : ℕ, ∃ F : Finset ι,
      C - ∑ i ∈ F, ‖A (b i)‖ ^ 2 < ((k : ℝ) + 1)⁻¹ ^ 2 := by
    intro k
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ ^ 2 := by positivity
    have hev := (Metric.tendsto_nhds.mp hHS) (((k : ℝ) + 1)⁻¹ ^ 2) hpos
    rcases hev.exists with ⟨F, hF⟩
    rw [Real.dist_eq, abs_lt] at hF
    exact ⟨F, by linarith⟩
  choose Fk hFk using hex_F
  set K : Set ι := ⋃ k : ℕ, (Fk k : Set ι)
  have : Countable K := (Set.countable_iUnion fun k => (Fk k).countable_toSet).to_subtype
  let coords : ℕ → (K → ℂ) := fun n i => inner ℂ (b i.1) (vn n)
  have hmem_pi : ∀ n : ℕ, coords n ∈ Set.univ.pi (fun _ : K => Metric.closedBall (0 : ℂ) 1) := by
    intro n i _
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖inner ℂ (b i.1) (vn n)‖ ≤ ‖b i.1‖ * ‖vn n‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [b.orthonormal.1 i.1, hvn_norm n, mul_one]
  have hcomp_pi : IsCompact (Set.univ.pi (fun _ : K => Metric.closedBall (0 : ℂ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  obtain ⟨c, _, φ, hφ_mono, hφ_tend⟩ := hcomp_pi.isSeqCompact hmem_pi
  have hcauchy : CauchySeq (fun n => A (vn (φ n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (6 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_inv : ((k : ℝ) + 1)⁻¹ < ε / 6 := by
      have h1 : 6 / ε < (k : ℝ) + 1 := by linarith
      rw [inv_lt_comm₀ hk_pos (by positivity), inv_div]
      exact h1
    set F := Fk k
    have hP_cauchy : CauchySeq (fun n =>
        A (∑ i ∈ F, inner ℂ (b i) (vn (φ n)) • b i)) := by
      let cF : ι → ℂ := fun i => if hi : i ∈ F then c ⟨i, Set.mem_iUnion.mpr ⟨k, hi⟩⟩ else 0
      have hconv : Filter.Tendsto (fun n => A (∑ i ∈ F, inner ℂ (b i) (vn (φ n)) • b i))
          Filter.atTop (nhds (A (∑ i ∈ F, cF i • b i))) := by
        refine A.continuous.tendsto _ |>.comp ?_
        refine tendsto_finsetSum F fun i hi => ?_
        have hci : cF i = c ⟨i, Set.mem_iUnion.mpr ⟨k, hi⟩⟩ := dif_pos hi
        rw [hci]
        exact ((continuous_apply ⟨i, Set.mem_iUnion.mpr ⟨k, hi⟩⟩).tendsto c |>.comp hφ_tend).smul_const (b i)
      exact hconv.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hP_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    set u := vn (φ m) - vn (φ n)
    set pF : E → E := fun w => ∑ i ∈ F, inner ℂ (b i) w • b i
    have hbi_one : ∀ i : ι, inner ℂ (b i) (b i) = 1 := fun i => by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have hu_orth : ∀ i ∈ F, inner ℂ (b i) (u - pF u) = 0 := by
      intro i hi
      rw [inner_sub_right, inner_sum]
      have hsum_single : ∑ j ∈ F, inner ℂ (b i) (inner ℂ (b j) u • b j) = inner ℂ (b i) u := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, hbi_one i, mul_one]
        · intro j _ hji
          rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
        · intro hni; exact absurd hi hni
      rw [hsum_single, sub_self]
    have hu_rem_norm : ‖u - pF u‖ ≤ ‖u‖ := by
      have hsq : ‖u - pF u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have hpyth : ‖u - pF u‖ ^ 2 = ‖u‖ ^ 2 - ∑ i ∈ F, ‖inner ℂ (b i) u‖ ^ 2 := by
          rw [hilb_norm_sub_sq]
          have h1 : inner ℂ u (pF u) = ∑ i ∈ F, ((‖inner ℂ (b i) u‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_smul_right, ← inner_conj_symm u (b i), RCLike.mul_conj]
            simp [sq]
          have h2 : ‖pF u‖ ^ 2 = ∑ i ∈ F, ‖inner ℂ (b i) u‖ ^ 2 := by
            have hin : inner ℂ (pF u) (pF u) = ∑ i ∈ F, ((‖inner ℂ (b i) u‖ ^ 2 : ℝ) : ℂ) := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [inner_smul_left, inner_smul_right, hbi_one i, mul_one, RCLike.conj_mul]
                simp [sq]
              · intro j _ hji
                rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
              · intro hni; exact absurd hi hni
            have hre := congrArg Complex.re hin
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.re_sum] at hre
            simpa only [Complex.ofReal_re] using hre
          rw [h1, h2, Complex.re_sum]
          simp only [Complex.ofReal_re]; ring
        rw [hpyth]
        have : 0 ≤ ∑ i ∈ F, ‖inner ℂ (b i) u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hu_norm_le : ‖u‖ ≤ 2 := by
      calc ‖vn (φ m) - vn (φ n)‖ ≤ ‖vn (φ m)‖ + ‖vn (φ n)‖ := norm_sub_le _ _
        _ = 2 := by rw [hvn_norm, hvn_norm]; norm_num
    have htail_u : ‖A (u - pF u)‖ ≤ ε / 3 := by
      have ht := htail F (u - pF u) hu_orth
      have hsqrt : Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) ≤ ((k : ℝ) + 1)⁻¹ :=
        Real.sqrt_le_iff.mpr ⟨by positivity, (hFk k).le⟩
      calc ‖A (u - pF u)‖
          ≤ ‖u - pF u‖ * Real.sqrt (C - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := ht
        _ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
            have := hu_rem_norm.trans hu_norm_le
            exact mul_le_mul this hsqrt (Real.sqrt_nonneg _) (by positivity)
        _ ≤ 2 * (ε / 6) := by linarith
        _ = ε / 3 := by ring
    have hP_diff : ‖A (pF u)‖ < ε / 3 := by
      have hpF_sub : pF u = pF (vn (φ m)) - pF (vn (φ n)) := by
        simp only [pF, u, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
      rw [hpF_sub, map_sub, ← dist_eq_norm]
      exact hN m hm n hn
    rw [dist_eq_norm, ← map_sub]
    have hdecomp : A u = A (pF u) + A (u - pF u) := by rw [← map_add, add_sub_cancel]
    rw [hdecomp]
    calc ‖A (pF u) + A (u - pF u)‖
        ≤ ‖A (pF u)‖ + ‖A (u - pF u)‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith
  obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hT_lim : Filter.Tendsto (fun n => T (vn (φ n))) Filter.atTop (nhds (A.adjoint y_lim)) :=
    (A.adjoint.continuous.tendsto y_lim).comp hy_lim
  have hdiff_lim : Filter.Tendsto (fun n => T (vn (φ n)) - (lam : ℂ) • vn (φ n))
      Filter.atTop (nhds 0) := hT_approx.comp hφ_mono.tendsto_atTop
  set v₀ : E := (lam⁻¹ : ℂ) • A.adjoint y_lim
  have hv_lim : Filter.Tendsto (fun n => vn (φ n)) Filter.atTop (nhds v₀) := by
    have h1 : Filter.Tendsto (fun n => (lam : ℂ) • vn (φ n))
        Filter.atTop (nhds (A.adjoint y_lim)) := by
      have hsub := hT_lim.sub hdiff_lim
      simpa only [sub_sub_cancel, sub_zero] using hsub
    have h2 := h1.const_smul (lam⁻¹ : ℂ)
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    simpa only [smul_smul, inv_mul_cancel₀ hlamC, one_smul] using h2
  have hv₀_norm : ‖v₀‖ = 1 := by
    have h1 : Filter.Tendsto (fun n => ‖vn (φ n)‖) Filter.atTop (nhds ‖v₀‖) := hv_lim.norm
    have h2 : (fun n => ‖vn (φ n)‖) = fun _ => (1 : ℝ) := funext fun n => hvn_norm (φ n)
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hv₀_eig : T v₀ = (lam : ℂ) • v₀ := by
    have h1 : Filter.Tendsto (fun n => T (vn (φ n))) Filter.atTop (nhds (T v₀)) :=
      (T.continuous.tendsto v₀).comp hv_lim
    have h2 : Filter.Tendsto (fun n => (lam : ℂ) • vn (φ n))
        Filter.atTop (nhds ((lam : ℂ) • v₀)) := hv_lim.const_smul (lam : ℂ)
    have h3 : Filter.Tendsto (fun n => T (vn (φ n)) - (lam : ℂ) • vn (φ n))
        Filter.atTop (nhds (T v₀ - (lam : ℂ) • v₀)) := h1.sub h2
    exact sub_eq_zero.mp (tendsto_nhds_unique h3 hdiff_lim)
  exact ⟨v₀, hv₀_norm, hv₀_eig⟩

/-- Any nonzero eigenspace of `A† ∘ A` for a Hilbert–Schmidt operator `A` is finite-dimensional. -/
private lemma hilbertSchmidt_eigenspace_fd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (C : ℝ) (hA_pos : 0 < ‖A‖)
    (hBessel : ∀ {m : ℕ} (u : Fin m → E), Orthonormal ℂ u → ∑ k : Fin m, ‖A (u k)‖ ^ 2 ≤ C) :
    FiniteDimensional ℂ
      (LinearMap.ker (A.adjoint.comp A - ((‖A‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E).toLinearMap) := by
  classical
  set lam : ℝ := ‖A‖ ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos hA_pos
  set T : E →L[ℂ] E := A.adjoint.comp A
  set S_op : E →L[ℂ] E := T - (lam : ℂ) • ContinuousLinearMap.id ℂ E
  set Sub : Submodule ℂ E := LinearMap.ker S_op.toLinearMap
  have hSub_closed : IsClosed (Sub : Set E) := by
    have : (Sub : Set E) = S_op ⁻¹' {0} := by ext z; simp [Sub, LinearMap.mem_ker]
    rw [this]; exact isClosed_singleton.preimage S_op.continuous
  have : CompleteSpace Sub := hSub_closed.completeSpace_coe
  have hSub_mem : ∀ z : E, z ∈ Sub ↔ T z = (lam : ℂ) • z := fun z => by
    simp [Sub, S_op, LinearMap.mem_ker, sub_eq_zero]
  obtain ⟨ιE, bE, _⟩ := exists_hilbertBasis ℂ Sub
  have hfin : Finite ιE := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨m, hm⟩ := exists_nat_gt (C / lam)
    obtain ⟨eFin, heFin⟩ := Infinite.exists_subset_card_eq ιE m
    have hcard : Fintype.card eFin = m := by rw [Fintype.card_coe]; exact heFin
    let fIdx : Fin m ↪ ιE :=
      (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
    let u : Fin m → E := fun k => (bE (fIdx k) : E)
    have huOr : Orthonormal ℂ u := by
      rw [orthonormal_iff_ite]
      intro k₁ k₂
      have h := orthonormal_iff_ite.mp bE.orthonormal (fIdx k₁) (fIdx k₂)
      simpa only [u, Submodule.coe_inner, fIdx.injective.eq_iff] using h
    have huNorm : ∀ k : Fin m, ‖A (u k)‖ ^ 2 = lam := by
      intro k
      have heig : T (u k) = (lam : ℂ) • u k := (hSub_mem (u k)).mp (bE (fIdx k)).2
      have h1 : inner ℂ (A (u k)) (A (u k)) = (lam : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change inner ℂ (u k) (T (u k)) = (lam : ℂ)
        rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, huOr.1 k]
        simp
      have hre := congrArg (RCLike.re (K := ℂ)) h1
      simpa only [inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re] using hre
    have hb := hBessel u huOr
    simp only [huNorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    have hgt : C < (m : ℝ) * lam := (div_lt_iff₀ hlam_pos).mp hm
    linarith
  let : Fintype ιE := Fintype.ofFinite ιE
  let toFunL : lp (fun _ : ιE => ℂ) 2 →ₗ[ℂ] (ιE → ℂ) :=
    { toFun := fun f i => f i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfd_lp : FiniteDimensional ℂ (lp (fun _ : ιE => ℂ) 2) :=
    FiniteDimensional.of_injective toFunL (fun _ _ h => lp.ext h)
  exact Module.Finite.equiv bE.repr.symm.toLinearEquiv

/-- From a special cocommutative coassociative `†`-Frobenius coalgebra `(H, Δ)` in `Rep(G)`,
extract a minimal rank-1 idempotent `p ∈ H.H` with `‖p‖ = 1` and `Δ†(p ⊗ y) = ⟪p, y⟫ • p`. -/
private lemma exists_minimal_idempotent (H : UnitaryRep G)
    (Δ : RepHom G H (tensorRep G H H))
    (hFrob : IsSpecialCommFrobCoalg (RepCat G) H Δ) :
    ∃ p : H.H, ‖p‖ = 1 ∧
      (∀ y : H.H, (Δ.toCLM : H.H →L[ℂ] HilbTensor H.H H.H).adjoint (pureTensor p y) =
        inner ℂ p y • p) ∧
      (Δ.toCLM : H.H →L[ℂ] HilbTensor H.H H.H).adjoint (pureTensor p p) = p := by
  classical
  rcases hFrob with ⟨hH0, hSpec, hCoass, hCocom, hFr⟩
  let Δclm : H.H →L[ℂ] HilbTensor H.H H.H := Δ.toCLM
  have hSpecC : Δclm.adjoint.comp Δclm = ContinuousLinearMap.id ℂ H.H :=
    congrArg RepHom.toCLM hSpec
  have hCoassC : hilbAssoc.comp ((hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H)).comp Δclm) =
      (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm).comp Δclm :=
    congrArg RepHom.toCLM hCoass
  have hCocomC : hilbBraid.comp Δclm = Δclm := congrArg RepHom.toCLM hCocom
  have hFrC : (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) Δclm.adjoint).comp
      (hilbAssoc.comp (hilbTensorMap Δclm (ContinuousLinearMap.id ℂ H.H))) =
      Δclm.comp Δclm.adjoint := congrArg RepHom.toCLM hFr
  set μ : HilbTensor H.H H.H →L[ℂ] H.H := Δclm.adjoint
  let L : H.H → (H.H →L[ℂ] H.H) := fun x => μ.comp (pureTensorL x)
  have hL_apply : ∀ x y : H.H, L x y = μ (pureTensor x y) := fun _ _ => rfl
  -- Δ is an isometry
  have hΔ_norm : ∀ x : H.H, ‖Δclm x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Δclm x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : inner ℂ (Δclm x) (Δclm x) = inner ℂ x x := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change inner ℂ x ((Δclm.adjoint.comp Δclm) x) = inner ℂ x x
        rw [hSpecC, ContinuousLinearMap.id_apply]
      have h2 := congrArg (RCLike.re (K := ℂ)) h1
      simpa only [inner_self_eq_norm_sq] using h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- 1. Commutativity: L x y = L y x
  have hL_comm : ∀ x y : H.H, L x y = L y x := by
    have hμBraid : μ.comp hilbBraid = μ := by
      have h := congrArg ContinuousLinearMap.adjoint hCocomC
      rw [ContinuousLinearMap.adjoint_comp, hilbBraid_adjoint] at h
      exact h
    intro x y
    change μ (pureTensor x y) = μ (pureTensor y x)
    rw [← hilbBraid_pureTensor x y]
    exact (DFunLike.congr_fun hμBraid (pureTensor x y)).symm
  -- 2. Associativity: L x (L y z) = L y (L x z)
  have hL_assoc : ∀ x y z : H.H, L x (L y z) = L (L x y) z := by
    have hμAssoc : μ.comp ((hilbTensorMap μ (ContinuousLinearMap.id ℂ H.H)).comp hilbAssocInv) =
        μ.comp (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) μ) := by
      have h := congrArg ContinuousLinearMap.adjoint hCoassC
      simp only [ContinuousLinearMap.adjoint_comp, hilbAssoc_adjoint, hilbTensorMap_adjoint,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_assoc] at h
      exact h
    intro x y z
    have h := DFunLike.congr_fun hμAssoc (pureTensor x (pureTensor y z))
    simp only [ContinuousLinearMap.comp_apply, hilbAssocInv_pureTensor, hilbTensorMap_pureTensor,
      ContinuousLinearMap.id_apply] at h
    exact h.symm
  have hL_comp_comm : ∀ x y : H.H, (L x).comp (L y) = (L y).comp (L x) := by
    intro x y; ext z
    simp only [ContinuousLinearMap.comp_apply]
    rw [hL_assoc, hL_comm x y, ← hL_assoc]
  -- 3. Star-commutativity (normality): (L y)† ∘ L x = L x ∘ (L y)†
  have hL_adj_comm : ∀ x y : H.H, (L y).adjoint.comp (L x) = (L x).comp (L y).adjoint := by
    intro x y; ext z
    refine ext_inner_left ℂ fun w => ?_
    simp only [ContinuousLinearMap.comp_apply]
    have hstep1 : inner ℂ w ((L y).adjoint (L x z)) =
        inner ℂ (Δclm (μ (pureTensor w y))) (pureTensor x z) := by
      rw [ContinuousLinearMap.adjoint_inner_right, hL_comm y w, hL_apply, hL_apply,
        ← ContinuousLinearMap.adjoint_inner_left]
      change inner ℂ (Δclm.adjoint.adjoint (μ (pureTensor w y))) (pureTensor x z) = _
      rw [ContinuousLinearMap.adjoint_adjoint]
    have hstep2 : Δclm (μ (pureTensor w y)) =
        hilbTensorMap (ContinuousLinearMap.id ℂ H.H) μ
          (hilbAssoc (pureTensor (Δclm w) y)) := by
      have h := DFunLike.congr_fun hFrC (pureTensor w y)
      simp only [ContinuousLinearMap.comp_apply, hilbTensorMap_pureTensor,
        ContinuousLinearMap.id_apply] at h
      exact h.symm
    set Sy : HilbTensor H.H H.H →L[ℂ] HilbTensor H.H H.H :=
      (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) μ).comp
        (hilbAssoc.comp (pureTensorL.flip y))
    have hSy_inner : ∀ u : HilbTensor H.H H.H,
        inner ℂ (Sy u) (pureTensor x z) = inner ℂ u (pureTensor x ((L y).adjoint z)) := by
      intro u
      have hlin : (innerSL ℂ (pureTensor x z)).comp Sy =
          innerSL ℂ (pureTensor x ((L y).adjoint z)) := by
        refine ext_pureTensor fun a b => ?_
        simp only [ContinuousLinearMap.comp_apply, Sy, ContinuousLinearMap.flip_apply,
          pureTensorL_apply, hilbAssoc_pureTensor, hilbTensorMap_pureTensor,
          ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_pureTensor]
        rw [← hL_apply, hL_comm b y, ContinuousLinearMap.adjoint_inner_left]
      have h := congrArg (starRingEnd ℂ) (DFunLike.congr_fun hlin u)
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm] using h
    rw [hstep1, hstep2]
    change inner ℂ (Sy (Δclm w)) (pureTensor x z) = inner ℂ w (L x ((L y).adjoint z))
    rw [hSy_inner (Δclm w), ← ContinuousLinearMap.adjoint_inner_right]
    rfl
  -- Hilbert basis for H.H and H.H ⊗̂ H.H
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.H
  set bT : HilbertBasis (ι × ι) ℂ (HilbTensor H.H H.H) := hilbTensorBasis b
  have hbT_apply : ∀ p : ι × ι, bT p = pureTensor (b p.1) (b p.2) := hilbTensorBasis_apply b
  -- 4. Norm of L x u via Parseval in H
  have hL_norm_eq_adj : ∀ x u : H.H, ‖L x u‖ = ‖(L u).adjoint x‖ := by
    intro x u
    have hsq : ‖L x u‖ ^ 2 = ‖(L u).adjoint x‖ ^ 2 := by
      have h1 : inner ℂ (L x u) (L x u) = inner ℂ ((L u).adjoint x) ((L u).adjoint x) := by
        rw [hL_comm x u, ← ContinuousLinearMap.adjoint_inner_right]
        have hc := DFunLike.congr_fun (hL_adj_comm u u) x
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc, ← ContinuousLinearMap.adjoint_inner_left]
      have h2 := congrArg (RCLike.re (K := ℂ)) h1
      simpa only [inner_self_eq_norm_sq] using h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hL_hasSum_row : ∀ x u : H.H,
      HasSum (fun j : ι => ‖inner ℂ (pureTensor u (b j)) (Δclm x)‖ ^ 2) (‖L x u‖ ^ 2) := by
    intro x u
    rw [hL_norm_eq_adj x u]
    have hparse := b.hasSum_inner_mul_inner ((L u).adjoint x) ((L u).adjoint x)
    have hre := hparse.map Complex.reCLM.toLinearMap Complex.reCLM.continuous
    simp only [Function.comp_def, ContinuousLinearMap.coe_coe, Complex.reCLM_apply] at hre
    have hfn : (fun j : ι => Complex.re (inner ℂ ((L u).adjoint x) (b j) *
        inner ℂ (b j) ((L u).adjoint x))) =
        fun j : ι => ‖inner ℂ (pureTensor u (b j)) (Δclm x)‖ ^ 2 := by
      ext j
      rw [← inner_conj_symm ((L u).adjoint x) (b j), RCLike.conj_mul]
      have hin : inner ℂ (b j) ((L u).adjoint x) = inner ℂ (pureTensor u (b j)) (Δclm x) := by
        rw [ContinuousLinearMap.adjoint_inner_right, hL_apply,
          ← ContinuousLinearMap.adjoint_inner_left]
      rw [hin]; simp [sq]
    rw [hfn] at hre
    simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using hre
  -- 5. Hilbert-Schmidt identity: HasSum (fun i => ‖L x (b i)‖^2) (‖x‖^2)
  have hHS : ∀ x : H.H, HasSum (fun i : ι => ‖L x (b i)‖ ^ 2) (‖x‖ ^ 2) := by
    intro x
    have hparseT := bT.hasSum_inner_mul_inner (Δclm x) (Δclm x)
    have hreT := hparseT.map Complex.reCLM.toLinearMap Complex.reCLM.continuous
    simp only [Function.comp_def, ContinuousLinearMap.coe_coe, Complex.reCLM_apply] at hreT
    have hfnT : (fun p : ι × ι => Complex.re (inner ℂ (Δclm x) (bT p) *
        inner ℂ (bT p) (Δclm x))) =
        fun p : ι × ι => ‖inner ℂ (pureTensor (b p.1) (b p.2)) (Δclm x)‖ ^ 2 := by
      ext ⟨i, j⟩
      rw [← inner_conj_symm (Δclm x) (bT (i, j)), RCLike.conj_mul, hbT_apply]
      simp [sq]
    rw [hfnT] at hreT
    have hreT' : HasSum (fun p : ι × ι => ‖inner ℂ (pureTensor (b p.1) (b p.2)) (Δclm x)‖ ^ 2)
        (‖x‖ ^ 2) := by
      simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq, hΔ_norm] using hreT
    exact hreT'.prod_fiberwise fun i => hL_hasSum_row x (b i)
  -- Finite orthonormal Bessel bound for L x
  have hHS_bessel : ∀ (x : H.H) {m : ℕ} (u : Fin m → H.H), Orthonormal ℂ u →
      ∑ k : Fin m, ‖L x (u k)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro x m u hu
    have hOrProd : Orthonormal ℂ (fun p : Fin m × ι => pureTensor (u p.1) (b p.2)) := by
      rw [orthonormal_iff_ite]
      rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      rw [inner_pureTensor, orthonormal_iff_ite.mp hu k₁ k₂,
        orthonormal_iff_ite.mp b.orthonormal j₁ j₂]
      by_cases h1 : k₁ = k₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
    have hbess := hOrProd.tsum_inner_products_le (Δclm x)
    rw [hΔ_norm] at hbess
    have hsumm := hOrProd.inner_products_summable (Δclm x)
    have hsum_eq : ∑' p : Fin m × ι, ‖inner ℂ (pureTensor (u p.1) (b p.2)) (Δclm x)‖ ^ 2 =
        ∑ k : Fin m, ‖L x (u k)‖ ^ 2 := by
      rw [hsumm.tsum_prod' (fun k => (hL_hasSum_row x (u k)).summable), tsum_fintype]
      refine Finset.sum_congr rfl fun k _ => (hL_hasSum_row x (u k)).tsum_eq
    linarith
  -- 6. Pick x₀ ≠ 0 and build nonzero finite-dimensional eigenspace E = ker(T - λ I)
  have hNontriv : ∃ x₀ : H.H, x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hH0 ((isZeroObj_Rep_iff G H).mpr ⟨fun a b => (h a).trans (h b).symm⟩)
  obtain ⟨x₀, hx₀⟩ := hNontriv
  set T : H.H →L[ℂ] H.H := (L x₀).adjoint.comp (L x₀)
  have hLx₀_pos : 0 < ‖L x₀‖ := by
    by_contra hle
    push Not at hle
    have h0 : L x₀ = 0 := norm_le_zero_iff.mp hle
    have hsum0 : (‖x₀‖ ^ 2 : ℝ) = 0 := by
      have h := hHS x₀
      simp only [h0, zero_apply, norm_zero, zero_pow two_ne_zero] at h
      exact h.unique hasSum_zero
    exact hx₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0))
  set lam : ℝ := ‖L x₀‖ ^ 2
  obtain ⟨v₀, hv₀_norm, hv₀_eig⟩ :=
    hilbertSchmidt_exists_max_eigenvector b (L x₀) (‖x₀‖ ^ 2) (hHS x₀) hLx₀_pos
  -- Eigenspace E = ker(T - lam I) is nonzero, finite-dimensional, and L_y-invariant
  set S_op : H.H →L[ℂ] H.H := T - (lam : ℂ) • ContinuousLinearMap.id ℂ H.H
  set E : Submodule ℂ H.H := LinearMap.ker S_op.toLinearMap
  have hE_mem : ∀ z : H.H, z ∈ E ↔ T z = (lam : ℂ) • z := fun z => by
    simp [E, S_op, LinearMap.mem_ker, sub_eq_zero]
  have hE_fd : FiniteDimensional ℂ E :=
    hilbertSchmidt_eigenspace_fd (L x₀) (‖x₀‖ ^ 2) hLx₀_pos (hHS_bessel x₀)
  -- Every L y preserves E
  have hE_inv : ∀ (y : H.H) (z : H.H), z ∈ E → L y z ∈ E := by
    intro y z hz
    rw [hE_mem] at hz ⊢
    have hcommT : T.comp (L y) = (L y).comp T := by
      calc ((L x₀).adjoint.comp (L x₀)).comp (L y)
          = (L x₀).adjoint.comp ((L x₀).comp (L y)) := ContinuousLinearMap.comp_assoc _ _ _
        _ = (L x₀).adjoint.comp ((L y).comp (L x₀)) := by rw [hL_comp_comm x₀ y]
        _ = ((L x₀).adjoint.comp (L y)).comp (L x₀) := (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = ((L y).comp (L x₀).adjoint).comp (L x₀) := by rw [hL_adj_comm y x₀]
        _ = (L y).comp T := ContinuousLinearMap.comp_assoc _ _ _
    have h := DFunLike.congr_fun hcommT z
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [h, hz, map_smul]
  -- 7. Simultaneous eigenvector v ∈ E \ {0}
  have hE_pos : 0 < Module.finrank ℂ E := by
    have hv₀E : v₀ ∈ E := (hE_mem v₀).mpr hv₀_eig
    have hv₀ne : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have : Nontrivial E := ⟨⟨⟨v₀, hv₀E⟩, 0, fun h => hv₀ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  let AE : H.H → Module.End ℂ E := fun y => (L y).toLinearMap.restrict (fun z hz => hE_inv y z hz)
  have hAE_comm : ∀ y₁ y₂ : H.H, AE y₁ ∘ₗ AE y₂ = AE y₂ ∘ₗ AE y₁ := by
    intro y₁ y₂; ext ⟨z, hz⟩
    exact DFunLike.congr_fun (hL_comp_comm y₁ y₂) z
  obtain ⟨⟨v, hvE⟩, _, hv_ne, χ, hχ⟩ :=
    exists_common_eigenvector AE hAE_comm (Module.finrank ℂ E) ⊤
      (by simpa using hE_pos) (by simp) (fun _ _ _ => Submodule.mem_top)
  have hv0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hLv : ∀ y : H.H, L v y = χ y • v := fun y => by
    rw [hL_comm v y]
    exact congrArg Subtype.val (hχ y)
  -- Show χ v ≠ 0 using normality of L v
  have hχv_ne : χ v ≠ 0 := by
    intro h0
    have hsq0 : (L v).comp (L v) = 0 := by
      ext y
      change L v (L v y) = 0
      rw [hLv y, map_smul, hLv v, h0, zero_smul, smul_zero]
    have hLv0 : L v = 0 := by
      ext y
      have hnorm_adj : ∀ z : H.H, ‖(L v).adjoint z‖ = ‖L v z‖ := by
        intro z
        have hsq : ‖(L v).adjoint z‖ ^ 2 = ‖L v z‖ ^ 2 := by
          have h1 : inner ℂ ((L v).adjoint z) ((L v).adjoint z) = inner ℂ (L v z) (L v z) := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
              ← ContinuousLinearMap.adjoint_inner_right]
            have hc := DFunLike.congr_fun (hL_adj_comm v v) z
            simp only [ContinuousLinearMap.comp_apply] at hc
            rw [hc]
          have hre := congrArg (RCLike.re (K := ℂ)) h1
          simpa only [inner_self_eq_norm_sq] using hre
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have h1 : (L v).adjoint (L v y) = 0 := by
        have hsqy : L v (L v y) = 0 := DFunLike.congr_fun hsq0 y
        rw [← norm_eq_zero, hnorm_adj, hsqy, norm_zero]
      have h2 : inner ℂ (L v y) (L v y) = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, h1, inner_zero_right]
      exact inner_self_eq_zero.mp h2
    have hsum0 : (‖v‖ ^ 2 : ℝ) = 0 := by
      have h := hHS v
      simp only [hLv0, zero_apply, norm_zero, zero_pow two_ne_zero] at h
      exact h.unique hasSum_zero
    exact hv0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0))
  -- Normalize p := (χ v)⁻¹ • v
  set p : H.H := (χ v)⁻¹ • v
  have hp0 : p ≠ 0 := smul_ne_zero (inv_ne_zero hχv_ne) hv0
  have hLp_form : ∀ y : H.H, L p y = ((χ v)⁻¹ * χ y) • v := fun y => by
    rw [hL_comm p y]
    change L y ((χ v)⁻¹ • v) = _
    rw [map_smul, ← hL_comm v y, hLv y, smul_smul]
  have hLp_smul : ∀ y : H.H, L p y = χ y • p := fun y => by
    rw [hLp_form y, smul_smul, mul_comm]
  have hLp_p : L p p = p := by
    rw [hLp_smul p]
    have hχp : χ p = 1 := by
      have h1 : χ p • v = v := by
        rw [← hLv p, hL_comm v p, hLp_smul v, smul_smul, mul_inv_cancel₀ hχv_ne, one_smul]
      exact smul_left_injective ℂ hv0 (by simpa using h1)
    rw [hχp, one_smul]
  have hLp_idem : (L p).comp (L p) = L p := by
    ext y
    change L p (L p y) = L p y
    rw [hLp_smul y, map_smul, hLp_p]
  -- A normal idempotent is self-adjoint
  have hLp_sa : (L p).adjoint = L p := by
    have hnorm_adj : ∀ z : H.H, ‖(L p).adjoint z‖ = ‖L p z‖ := by
      intro z
      have hsq : ‖(L p).adjoint z‖ ^ 2 = ‖L p z‖ ^ 2 := by
        have h1 : inner ℂ ((L p).adjoint z) ((L p).adjoint z) = inner ℂ (L p z) (L p z) := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
            ← ContinuousLinearMap.adjoint_inner_right]
          have hc := DFunLike.congr_fun (hL_adj_comm p p) z
          simp only [ContinuousLinearMap.comp_apply] at hc
          rw [hc]
        have hre := congrArg (RCLike.re (K := ℂ)) h1
        simpa only [inner_self_eq_norm_sq] using hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    ext z₁
    refine ext_inner_left ℂ fun z₂ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hker : ∀ w : H.H, L p (w - L p w) = 0 := fun w => by
      rw [map_sub]; exact sub_eq_zero.mpr (DFunLike.congr_fun hLp_idem w).symm
    have hker_adj : ∀ w : H.H, (L p).adjoint (w - L p w) = 0 := fun w => by
      rw [← norm_eq_zero, hnorm_adj, hker w, norm_zero]
    have horth1 : inner ℂ (L p z₂) (z₁ - L p z₁) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hker_adj, inner_zero_right]
    have horth2 : inner ℂ (z₂ - L p z₂) (L p z₁) = 0 := by
      rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hker_adj,
        inner_zero_right, map_zero]
    calc inner ℂ (L p z₂) z₁
        = inner ℂ (L p z₂) (L p z₁ + (z₁ - L p z₁)) := by rw [add_sub_cancel]
      _ = inner ℂ (L p z₂) (L p z₁) := by rw [inner_add_right, horth1, add_zero]
      _ = inner ℂ (L p z₂ + (z₂ - L p z₂)) (L p z₁) := by rw [inner_add_left, horth2, add_zero]
      _ = inner ℂ z₂ (L p z₁) := by rw [add_sub_cancel]
  -- Determine χ y = ⟪p, y⟫ / ‖p‖^2 and deduce ‖p‖ = 1 from HS identity
  have hχ_formula : ∀ y : H.H, (‖p‖ ^ 2 : ℂ) * χ y = inner ℂ p y := by
    intro y
    have h1 : inner ℂ p (L p y) = inner ℂ p y := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hLp_sa, hLp_p]
    rw [hLp_smul y, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm] at h1
    exact h1
  have hp_norm_sq : ‖p‖ ^ 2 = 1 := by
    have hnorm_p_pos : (0 : ℝ) < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
    have hHS_p := hHS p
    have hfn : (fun i : ι => ‖L p (b i)‖ ^ 2) =
        fun i : ι => (‖p‖ ^ 2)⁻¹ * ‖inner ℂ p (b i)‖ ^ 2 := by
      ext i
      rw [hLp_smul (b i), norm_smul, mul_pow]
      have hχi : ‖χ (b i)‖ ^ 2 = (‖p‖ ^ 2)⁻¹ ^ 2 * ‖inner ℂ p (b i)‖ ^ 2 := by
        have h := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hχ_formula (b i))
        simp only [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg p), mul_pow] at h
        rw [← h]; field_simp [hnorm_p_pos.ne']
      rw [hχi]; field_simp [hnorm_p_pos.ne']
    rw [hfn] at hHS_p
    have hparse := b.hasSum_inner_mul_inner p p
    have hre := hparse.map Complex.reCLM.toLinearMap Complex.reCLM.continuous
    simp only [Function.comp_def, ContinuousLinearMap.coe_coe, Complex.reCLM_apply] at hre
    have hfn2 : (fun i : ι => Complex.re (inner ℂ p (b i) * inner ℂ (b i) p)) =
        fun i : ι => ‖inner ℂ p (b i)‖ ^ 2 := by
      ext i
      rw [← inner_conj_symm (b i) p, RCLike.mul_conj]
      simp [sq]
    rw [hfn2] at hre
    have hre' : HasSum (fun i : ι => ‖inner ℂ p (b i)‖ ^ 2) (‖p‖ ^ 2) := by
      simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using hre
    have hscaled : HasSum (fun i : ι => (‖p‖ ^ 2)⁻¹ * ‖inner ℂ p (b i)‖ ^ 2) 1 := by
      have h := hre'.mul_left (‖p‖ ^ 2)⁻¹
      rwa [inv_mul_cancel₀ hnorm_p_pos.ne'] at h
    exact hHS_p.unique hscaled
  have hp_norm : ‖p‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp (by simpa using hp_norm_sq)
  refine ⟨p, hp_norm, ?_, hLp_p⟩
  intro y
  have h1 := hχ_formula y
  rw [hp_norm, Complex.ofReal_one, one_pow, one_mul] at h1
  rw [← h1]
  exact hLp_smul y

end ConverseAlgebra

/-! ### Section 4: Open stabilizer and regular-representation obstruction -/

section ConverseTopology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- For any `u ≠ 1` in a locally compact Hausdorff group `G`, there exists a strongly continuous
unitary representation `V` of `G` and a vector `w ∈ V` with `V.ρ u⁻¹ w ≠ w`. -/
private lemma exists_separating_rep {u : G} (hu : u ≠ 1) :
    ∃ (V : UnitaryRep G) (w : V.H), V.ρ u⁻¹ w ≠ w := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  set K₀ : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  set μG : MeasureTheory.Measure G := MeasureTheory.Measure.haarMeasure K₀
  -- Left translation unitary on L²(G, μG)
  let shiftLp : G → (MeasureTheory.Lp ℂ 2 μG ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 μG) := fun g =>
    let fwd := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
      (fun x : G => g⁻¹ * x) (MeasureTheory.measurePreserving_mul_left μG g⁻¹)
    let bwd := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
      (fun x : G => g * x) (MeasureTheory.measurePreserving_mul_left μG g)
    LinearIsometryEquiv.ofBounds
      { toLinearMap := fwd.toLinearMap
        invFun := bwd
        left_inv := fun f => by
          apply MeasureTheory.Lp.ext
          have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving (fwd f)
            (MeasureTheory.measurePreserving_mul_left μG g)
          have h2 := MeasureTheory.Lp.coeFn_compMeasurePreserving f
            (MeasureTheory.measurePreserving_mul_left μG g⁻¹)
          have h3 := (MeasureTheory.measurePreserving_mul_left μG g).quasiMeasurePreserving.ae_eq_comp h2
          filter_upwards [h1, h3] with x hx1 hx3
          change (MeasureTheory.Lp.compMeasurePreserving (fun x : G => g * x)
            (MeasureTheory.measurePreserving_mul_left μG g) (fwd f) : G → ℂ) x = (f : G → ℂ) x
          rw [hx1]
          change ((MeasureTheory.Lp.compMeasurePreserving (fun x : G => g⁻¹ * x)
            (MeasureTheory.measurePreserving_mul_left μG g⁻¹) f : MeasureTheory.Lp ℂ 2 μG) : G → ℂ)
            (g * x) = (f : G → ℂ) x
          simpa only [Function.comp_apply, inv_mul_cancel_left] using hx3
        right_inv := fun f => by
          apply MeasureTheory.Lp.ext
          have h1 := MeasureTheory.Lp.coeFn_compMeasurePreserving (bwd f)
            (MeasureTheory.measurePreserving_mul_left μG g⁻¹)
          have h2 := MeasureTheory.Lp.coeFn_compMeasurePreserving f
            (MeasureTheory.measurePreserving_mul_left μG g)
          have h3 := (MeasureTheory.measurePreserving_mul_left μG g⁻¹).quasiMeasurePreserving.ae_eq_comp h2
          filter_upwards [h1, h3] with x hx1 hx3
          change (MeasureTheory.Lp.compMeasurePreserving (fun x : G => g⁻¹ * x)
            (MeasureTheory.measurePreserving_mul_left μG g⁻¹) (bwd f) : G → ℂ) x = (f : G → ℂ) x
          rw [hx1]
          change ((MeasureTheory.Lp.compMeasurePreserving (fun x : G => g * x)
            (MeasureTheory.measurePreserving_mul_left μG g) f : MeasureTheory.Lp ℂ 2 μG) : G → ℂ)
            (g⁻¹ * x) = (f : G → ℂ) x
          simpa only [Function.comp_apply, mul_inv_cancel_left] using hx3 }
      (fun f => le_of_eq (fwd.norm_map f))
      (fun f => le_of_eq (bwd.norm_map f))
  have hshift_ae : ∀ (g : G) (f : MeasureTheory.Lp ℂ 2 μG),
      (shiftLp g f : G → ℂ) =ᵐ[μG] fun x => (f : G → ℂ) (g⁻¹ * x) := fun g f =>
    MeasureTheory.Lp.coeFn_compMeasurePreserving f (MeasureTheory.measurePreserving_mul_left μG g⁻¹)
  have hshift_one : shiftLp 1 = 1 :=
    LinearIsometryEquiv.ext fun f => MeasureTheory.Lp.ext <| by
      filter_upwards [hshift_ae 1 f] with x hx
      simpa [one_mul] using hx
  have hshift_mul : ∀ g₁ g₂ : G, shiftLp (g₁ * g₂) = shiftLp g₁ * shiftLp g₂ := fun g₁ g₂ =>
    LinearIsometryEquiv.ext fun f => MeasureTheory.Lp.ext <| by
      have h1 := hshift_ae (g₁ * g₂) f
      have h2 := hshift_ae g₁ (shiftLp g₂ f)
      have h3 := (MeasureTheory.measurePreserving_mul_left μG g₁⁻¹).quasiMeasurePreserving.ae_eq_comp
        (hshift_ae g₂ f)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      change (shiftLp (g₁ * g₂) f : G → ℂ) x = (shiftLp g₁ (shiftLp g₂ f) : G → ℂ) x
      rw [hx1, hx2]
      simpa only [Function.comp_apply, mul_inv_rev, mul_assoc] using hx3.symm
  -- Compactly supported continuous functions inside L²(G, μG)
  set CcSet' : Set (MeasureTheory.Lp ℂ 2 μG) :=
    {v | ∃ (f : G → ℂ) (hcont : Continuous f) (hsupp : HasCompactSupport f),
      v = (hcont.memLp_of_hasCompactSupport hsupp (μ := μG) (p := 2)).toLp f}
  set Vsub : Submodule ℂ (MeasureTheory.Lp ℂ 2 μG) := (Submodule.span ℂ CcSet').topologicalClosure
  have hVsub_inv : ∀ (g : G) (v : MeasureTheory.Lp ℂ 2 μG), v ∈ Vsub → shiftLp g v ∈ Vsub := by
    intro g
    have hCc_inv : ∀ v ∈ CcSet', shiftLp g v ∈ CcSet' := by
      rintro v ⟨f, hcont, hsupp, rfl⟩
      let f' : G → ℂ := fun x => f (g⁻¹ * x)
      have hcont' : Continuous f' := hcont.comp (continuous_const.mul continuous_id)
      have hsupp' : HasCompactSupport f' := by
        have hcomp : IsCompact ((fun x => g * x) '' tsupport f) :=
          hsupp.image (continuous_const.mul continuous_id)
        refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
        rw [Function.mem_support] at hx
        exact ⟨g⁻¹ * x, subset_tsupport f hx, mul_inv_cancel_left g x⟩
      refine ⟨f', hcont', hsupp', ?_⟩
      apply MeasureTheory.Lp.ext
      have h1 := hshift_ae g ((hcont.memLp_of_hasCompactSupport hsupp (μ := μG) (p := 2)).toLp f)
      have h2 := (MeasureTheory.measurePreserving_mul_left μG g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (MeasureTheory.MemLp.coeFn_toLp (hcont.memLp_of_hasCompactSupport hsupp (μ := μG) (p := 2)))
      have h3 := MeasureTheory.MemLp.coeFn_toLp
        (hcont'.memLp_of_hasCompactSupport hsupp' (μ := μG) (p := 2))
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hx3]; exact hx2
    have hspan_inv : ∀ v ∈ Submodule.span ℂ CcSet', shiftLp g v ∈ Vsub := by
      intro v hv
      refine Submodule.span_induction (fun x hx => Submodule.le_topologicalClosure _
        (Submodule.subset_span (hCc_inv x hx))) (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Vsub.add_mem hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Vsub.smul_mem c hx) hv
    intro v hv
    have hpre : IsClosed {w : MeasureTheory.Lp ℂ 2 μG | shiftLp g w ∈ Vsub} :=
      (Submodule.isClosed_topologicalClosure _).preimage (shiftLp g).continuous
    have hsub : (Submodule.span ℂ CcSet' : Set (MeasureTheory.Lp ℂ 2 μG)) ⊆
        {w | shiftLp g w ∈ Vsub} := fun w hw => hspan_inv w hw
    exact closure_minimal hsub hpre hv
  -- Strong continuity on CcSet' at g = 1, hence everywhere on Vsub
  have hcont_Cc : ∀ v ∈ CcSet', Continuous (fun g : G => shiftLp g v) := by
    rintro v ⟨f, hcont, hsupp, rfl⟩
    set v₀ := (hcont.memLp_of_hasCompactSupport hsupp (μ := μG) (p := 2)).toLp f
    have hcont1 : ContinuousAt (fun g : G => shiftLp g v₀) (1 : G) := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨W₀, hW₀_comp, hW₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
      set W : Set G := W₀ ∩ W₀⁻¹
      have hW_comp : IsCompact W := hW₀_comp.inter (hW₀_comp.inv)
      have hW_nhds : W ∈ nhds (1 : G) :=
        Filter.inter_mem hW₀_nhds (by simpa using inv_mem_nhds_one G hW₀_nhds)
      set K : Set G := tsupport f
      set S : Set G := W * K
      have hS_comp : IsCompact S := hW_comp.mul hsupp
      have hS_meas : μG S ≠ ⊤ := hS_comp.measure_lt_top.ne
      set M : ℝ := (μG S).toReal + 1
      have hM_pos : 0 < M := by positivity
      set δ : ℝ := ε / (2 * Real.sqrt M)
      have hδ_pos : 0 < δ := by positivity
      -- For each x ∈ S, continuity of (g, y) ↦ f (g⁻¹ * y) - f y at (1, x)
      have hloc : ∀ x ∈ S, ∃ (Ux : Set G) (Vx : Set G),
          Ux ∈ nhds (1 : G) ∧ IsOpen Vx ∧ x ∈ Vx ∧
          ∀ g ∈ Ux, ∀ y ∈ Vx, ‖f (g⁻¹ * y) - f y‖ < δ := by
        intro x _
        have hcont2 : Continuous (fun p : G × G => f (p.1⁻¹ * p.2) - f p.2) :=
          (hcont.comp (continuous_fst.inv.mul continuous_snd)).sub (hcont.comp continuous_snd)
        have hopen : IsOpen {p : G × G | ‖f (p.1⁻¹ * p.2) - f p.2‖ < δ} :=
          isOpen_lt (continuous_norm.comp hcont2) continuous_const
        have hmem : ((1 : G), x) ∈ {p : G × G | ‖f (p.1⁻¹ * p.2) - f p.2‖ < δ} := by
          simpa using hδ_pos
        have hnhds : {p : G × G | ‖f (p.1⁻¹ * p.2) - f p.2‖ < δ} ∈ nhds ((1 : G), x) :=
          hopen.mem_nhds hmem
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        obtain ⟨Ux, hUx, Vx0, hVx0, hsub⟩ := hnhds
        obtain ⟨Vx, hVx_sub, hVx_open, hxVx⟩ := mem_nhds_iff.mp hVx0
        exact ⟨Ux, Vx, hUx, hVx_open, hxVx, fun g hg y hy => hsub (Set.mk_mem_prod hg (hVx_sub hy))⟩
      choose Ux Vx hUx hVx_open hxVx hbound using hloc
      have hcov : S ⊆ ⋃ x : S, Vx x.1 x.2 := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxVx x hx⟩
      obtain ⟨t, ht_cov⟩ := hS_comp.elim_finite_subcover (fun x : S => Vx x.1 x.2)
        (fun x => hVx_open x.1 x.2) hcov
      set N : Set G := W ∩ ⋂ x ∈ t, Ux x.1 x.2
      have hN_nhds : N ∈ nhds (1 : G) :=
        Filter.inter_mem hW_nhds ((Filter.biInter_mem t.finite_toSet).mpr fun x _ => hUx x.1 x.2)
      filter_upwards [hN_nhds] with g hg
      have hgW : g ∈ W := hg.1
      have hpw : ∀ y : G, ‖f (g⁻¹ * y) - f y‖ ≤ S.indicator (fun _ => δ) y := by
        intro y
        by_cases hyS : y ∈ S
        · rw [Set.indicator_of_mem hyS]
          have hmem_cov := ht_cov hyS
          simp only [Set.mem_iUnion] at hmem_cov
          obtain ⟨x, hxt, hyVx⟩ := hmem_cov
          have hgUx : g ∈ Ux x.1 x.2 := Set.mem_iInter₂.mp hg.2 x hxt
          exact (hbound x.1 x.2 g hgUx y hyVx).le
        · rw [Set.indicator_of_notMem hyS]
          have hyK : y ∉ K := fun h => hyS ⟨1, mem_of_mem_nhds hW_nhds, y, h, one_mul y⟩
          have hgyK : g⁻¹ * y ∉ K := fun h =>
            hyS ⟨g, hgW, g⁻¹ * y, h, mul_inv_cancel_left g y⟩
          have hf1 : f y = 0 := by by_contra hne; exact hyK (subset_tsupport f hne)
          have hf2 : f (g⁻¹ * y) = 0 := by by_contra hne; exact hgyK (subset_tsupport f hne)
          simp [hf1, hf2]
      have hae_diff : ((shiftLp g v₀ - v₀ : MeasureTheory.Lp ℂ 2 μG) : G → ℂ) =ᵐ[μG]
          fun y => f (g⁻¹ * y) - f y := by
        have hsub := MeasureTheory.Lp.coeFn_sub (shiftLp g v₀) v₀
        have h1 := hshift_ae g v₀
        have h2 := MeasureTheory.MemLp.coeFn_toLp
          (hcont.memLp_of_hasCompactSupport hsupp (μ := μG) (p := 2))
        have h3 := (MeasureTheory.measurePreserving_mul_left μG g⁻¹).quasiMeasurePreserving.ae_eq_comp h2
        filter_upwards [hsub, h1, h2, h3] with y hsuby h1y h2y h3y
        simp only [Pi.sub_apply] at hsuby
        rw [hsuby, h1y, h2y]
        exact congrArg (· - f y) h3y
      have hel : MeasureTheory.eLpNorm (shiftLp g v₀ - v₀) 2 μG ≤
          ENNReal.ofReal δ * (μG S) ^ ((2 : ENNReal).toReal)⁻¹ := by
        rw [MeasureTheory.eLpNorm_congr_ae hae_diff]
        have hmono : MeasureTheory.eLpNorm (fun y => f (g⁻¹ * y) - f y) 2 μG ≤
            MeasureTheory.eLpNorm (S.indicator (fun _ => δ)) 2 μG :=
          MeasureTheory.eLpNorm_mono_real hpw
        have hind : MeasureTheory.eLpNorm (S.indicator (fun _ => δ)) 2 μG =
            ENNReal.ofReal δ * (μG S) ^ ((2 : ENNReal).toReal)⁻¹ := by
          rw [MeasureTheory.eLpNorm_indicator_const hS_comp.measurableSet (by norm_num) (by norm_num)]
          simp [Real.enorm_eq_ofReal hδ_pos.le]
        exact hmono.trans hind.le
      rw [hshift_one, LinearIsometryEquiv.coe_one, id, dist_eq_norm, MeasureTheory.Lp.norm_def]
      have hfin : ENNReal.ofReal δ * (μG S) ^ ((2 : ENNReal).toReal)⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_meas)
      have hreal : (MeasureTheory.eLpNorm (shiftLp g v₀ - v₀) 2 μG).toReal ≤
          δ * Real.sqrt (μG S).toReal := by
        have h1 := ENNReal.toReal_mono hfin hel
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, ← ENNReal.toReal_rpow] at h1
        simpa [Real.sqrt_eq_rpow] using h1
      have hsqrt_lt : Real.sqrt (μG S).toReal < Real.sqrt M :=
        Real.sqrt_lt_sqrt ENNReal.toReal_nonneg (by linarith)
      calc (MeasureTheory.eLpNorm (shiftLp g v₀ - v₀) 2 μG).toReal
          ≤ δ * Real.sqrt (μG S).toReal := hreal
        _ < δ * Real.sqrt M := mul_lt_mul_of_pos_left hsqrt_lt hδ_pos
        _ = ε / 2 := by
            have hsqM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
            dsimp only [δ]; field_simp [hsqM]
        _ < ε := by linarith
    rw [continuous_iff_continuousAt]
    intro g₀
    have hcomp : (fun g : G => shiftLp g v₀) =
        fun g => shiftLp g₀ (shiftLp (g₀⁻¹ * g) v₀) := by
      funext g
      change shiftLp g v₀ = (shiftLp g₀ * shiftLp (g₀⁻¹ * g)) v₀
      rw [← hshift_mul, mul_inv_cancel_left]
    rw [hcomp]
    have hmul_cont : ContinuousAt (fun g : G => g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have h1 : Filter.Tendsto (fun g : G => shiftLp (g₀⁻¹ * g) v₀) (nhds g₀) (nhds (shiftLp 1 v₀)) :=
      hcont1.tendsto.comp (by simpa [inv_mul_cancel] using hmul_cont.tendsto)
    have h2 := ((shiftLp g₀).continuous.tendsto (shiftLp 1 v₀)).comp h1
    rw [ContinuousAt, inv_mul_cancel]
    exact h2
  -- Strong continuity on all of Vsub
  have hcont_Vsub : ∀ v ∈ Vsub, Continuous (fun g : G => shiftLp g v) := by
    have hcont_span : ∀ v ∈ Submodule.span ℂ CcSet', Continuous (fun g : G => shiftLp g v) := by
      intro v hv
      refine Submodule.span_induction hcont_Cc (by simp [continuous_const])
        (fun x y _ _ hx hy => by simp only [map_add]; exact hx.add hy)
        (fun c x _ hx => by simp only [map_smul]; exact hx.const_smul c) hv
    intro v hv
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨w, hw_span, hdist⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
    have hnear := (Metric.tendsto_nhds.mp ((hcont_span w hw_span).continuousAt (x := g₀)))
      (ε / 3) (by positivity)
    filter_upwards [hnear] with g hg
    have h1 : dist (shiftLp g v) (shiftLp g w) < ε / 3 := by
      rw [(shiftLp g).dist_map]; exact hdist
    have h3 : dist (shiftLp g₀ w) (shiftLp g₀ v) < ε / 3 := by
      rw [dist_comm, (shiftLp g₀).dist_map]; exact hdist
    calc dist (shiftLp g v) (shiftLp g₀ v)
        ≤ dist (shiftLp g v) (shiftLp g w) + dist (shiftLp g w) (shiftLp g₀ v) := dist_triangle _ _ _
      _ ≤ dist (shiftLp g v) (shiftLp g w) +
          (dist (shiftLp g w) (shiftLp g₀ w) + dist (shiftLp g₀ w) (shiftLp g₀ v)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  -- Package Vsub as a UnitaryRep G
  have : CompleteSpace Vsub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let restrictShift : G → (Vsub ≃ₗᵢ[ℂ] Vsub) := fun g =>
    LinearIsometryEquiv.ofBounds
      { toFun := fun v => ⟨shiftLp g v.1, hVsub_inv g v.1 v.2⟩
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        map_smul' := fun c a => Subtype.ext (map_smul _ _ _)
        invFun := fun v => ⟨shiftLp g⁻¹ v.1, hVsub_inv g⁻¹ v.1 v.2⟩
        left_inv := fun v => Subtype.ext (by
          change (shiftLp g⁻¹ * shiftLp g) v.1 = v.1
          rw [← hshift_mul, inv_mul_cancel, hshift_one]; rfl)
        right_inv := fun v => Subtype.ext (by
          change (shiftLp g * shiftLp g⁻¹) v.1 = v.1
          rw [← hshift_mul, mul_inv_cancel, hshift_one]; rfl) }
      (fun v => le_of_eq ((shiftLp g).norm_map v.1))
      (fun v => le_of_eq ((shiftLp g⁻¹).norm_map v.1))
  let V : UnitaryRep G :=
    { H := Vsub
      normedAddCommGroup := inferInstance
      innerProductSpace := inferInstance
      completeSpace := inferInstance
      ρ :=
        { toFun := restrictShift
          map_one' := LinearIsometryEquiv.ext fun v =>
            Subtype.ext (congrArg (fun e : MeasureTheory.Lp ℂ 2 μG ≃ₗᵢ[ℂ] _ => e v.1) hshift_one)
          map_mul' := fun g₁ g₂ => LinearIsometryEquiv.ext fun v =>
            Subtype.ext (congrArg (fun e : MeasureTheory.Lp ℂ 2 μG ≃ₗᵢ[ℂ] _ => e v.1) (hshift_mul g₁ g₂)) }
      strongly_continuous := fun v =>
        (hcont_Vsub v.1 v.2).subtype_mk fun g => hVsub_inv g v.1 v.2 }
  -- Construct w ∈ V with V.ρ u⁻¹ w ≠ w using Urysohn's lemma
  obtain ⟨O₁, O₂, hO₁, hO₂, h1O₁, huO₂, hdisjO⟩ := t2_separation hu.symm
  have hmul_open : IsOpen ((fun x => u * x) ⁻¹' O₂) :=
    hO₂.preimage (continuous_const.mul continuous_id)
  have h1_pre : (1 : G) ∈ (fun x => u * x) ⁻¹' O₂ := by simpa using huO₂
  set O : Set G := O₁ ∩ ((fun x => u * x) ⁻¹' O₂)
  have hO_nhds : O ∈ nhds (1 : G) := (hO₁.inter hmul_open).mem_nhds ⟨h1O₁, h1_pre⟩
  obtain ⟨K, hK_nhds, hK_sub, _⟩ := local_compact_nhds hO_nhds
  have h1_int : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK_nhds
  obtain ⟨w_real, hw_one, hw_zero, hw_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton isOpen_interior.isClosed_compl
      (Set.disjoint_singleton_left.mpr (by simpa using h1_int))
  let w_c : G → ℂ := fun x => (w_real x : ℂ)
  have hw_cont : Continuous w_c := Complex.continuous_ofReal.comp w_real.continuous
  have hw_csupp : HasCompactSupport w_c := hw_supp.comp_left Complex.ofReal_zero
  set w_lp : MeasureTheory.Lp ℂ 2 μG :=
    (hw_cont.memLp_of_hasCompactSupport hw_csupp (μ := μG) (p := 2)).toLp w_c
  have hw_mem : w_lp ∈ Vsub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w_c, hw_cont, hw_csupp, rfl⟩)
  refine ⟨V, ⟨w_lp, hw_mem⟩, ?_⟩
  intro heq
  have hlp_eq : shiftLp u⁻¹ w_lp = w_lp := congrArg Subtype.val heq
  have hae1 := hshift_ae u⁻¹ w_lp
  have hae2 := MeasureTheory.MemLp.coeFn_toLp
    (hw_cont.memLp_of_hasCompactSupport hw_csupp (μ := μG) (p := 2))
  have hae3 := (MeasureTheory.measurePreserving_mul_left μG u).quasiMeasurePreserving.ae_eq_comp hae2
  have hae : (fun x => w_c (u * x)) =ᵐ[μG] w_c := by
    rw [hlp_eq] at hae1
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
    rw [inv_inv] at hx1
    calc w_c (u * x) = (w_lp : G → ℂ) (u * x) := hx3.symm
      _ = (w_lp : G → ℂ) x := hx1.symm
      _ = w_c x := hx2
  set U₀ : Set G := {x : G | (1 / 2 : ℝ) < w_real x}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const w_real.continuous
  have h1U₀ : (1 : G) ∈ U₀ := by
    change (1 / 2 : ℝ) < w_real 1
    rw [hw_one rfl]; norm_num
  have hU₀_pos : 0 < μG U₀ := hU₀_open.measure_pos μG ⟨1, h1U₀⟩
  have hU₀_sub : U₀ ⊆ {x : G | w_c (u * x) ≠ w_c x} := by
    intro x hx
    have hx_int : x ∈ interior K := by
      by_contra hni
      have h0 : w_real x = 0 := hw_zero hni
      change (1 / 2 : ℝ) < w_real x at hx
      linarith
    have hxO : x ∈ O := hK_sub (interior_subset hx_int)
    have huxO₂ : u * x ∈ O₂ := hxO.2
    have hux_not_int : u * x ∉ interior K := fun h =>
      Set.disjoint_left.mp hdisjO (hK_sub (interior_subset h)).1 huxO₂
    have h0 : w_real (u * x) = 0 := hw_zero hux_not_int
    intro hEq
    have hre := congrArg Complex.re hEq
    simp only [w_c, Complex.ofReal_re, h0] at hre
    change (1 / 2 : ℝ) < w_real x at hx
    linarith
  have hmeas0 : μG {x : G | w_c (u * x) ≠ w_c x} = 0 := MeasureTheory.ae_iff.mp hae
  have hU₀_zero : μG U₀ = 0 := le_antisymm ((MeasureTheory.measure_mono hU₀_sub).trans hmeas0.le) bot_le
  exact hU₀_pos.ne' hU₀_zero

/-- Converse direction: `HasGeneratingFrobCoalg (RepCat G)` implies `DiscreteTopology G`. -/
private lemma converse_discrete (hP : HasGeneratingFrobCoalg (RepCat G)) : DiscreteTopology G := by
  rcases hP with ⟨(H : UnitaryRep G), (Δ : RepHom G H (tensorRep G H H)), hFrob, hSep⟩
  let Δclm : H.H →L[ℂ] HilbTensor H.H H.H := Δ.toCLM
  obtain ⟨p, hp_norm, hp_act, hp_idem⟩ := exists_minimal_idempotent H Δ hFrob
  change ∀ y : H.H, Δclm.adjoint (pureTensor p y) = inner ℂ p y • p at hp_act
  change Δclm.adjoint (pureTensor p p) = p at hp_idem
  have hCocomC : hilbBraid.comp Δclm = Δclm := congrArg RepHom.toCLM hFrob.2.2.2.1
  have hμ_comm : ∀ x y : H.H, Δclm.adjoint (pureTensor x y) = Δclm.adjoint (pureTensor y x) := by
    have hμBraid : Δclm.adjoint.comp hilbBraid = Δclm.adjoint := by
      have h := congrArg ContinuousLinearMap.adjoint hCocomC
      simpa only [ContinuousLinearMap.adjoint_comp, hilbBraid_adjoint] using h
    intro x y
    rw [← hilbBraid_pureTensor x y]
    exact (DFunLike.congr_fun hμBraid (pureTensor x y)).symm
  -- Action of Δ† on H.ρ g p ⊗ y
  have hpg_act : ∀ (g : G) (y : H.H),
      Δclm.adjoint (pureTensor (H.ρ g p) y) = inner ℂ (H.ρ g p) y • H.ρ g p := by
    intro g y
    have hμ_eq := (RepHom.adjoint G Δ).equivariant g (pureTensor p (H.ρ g⁻¹ y))
    change Δclm.adjoint (hilbTensorIso (H.ρ g) (H.ρ g) (pureTensor p (H.ρ g⁻¹ y))) =
      H.ρ g (Δclm.adjoint (pureTensor p (H.ρ g⁻¹ y))) at hμ_eq
    rw [hilbTensorIso_pureTensor] at hμ_eq
    have hgy : H.ρ g (H.ρ g⁻¹ y) = y := by
      change (H.ρ g * H.ρ g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hgy, hp_act, map_smul] at hμ_eq
    have hin : inner ℂ p (H.ρ g⁻¹ y) = inner ℂ (H.ρ g p) y := by
      rw [← (H.ρ g).inner_map_map p (H.ρ g⁻¹ y), hgy]
    rwa [hin] at hμ_eq
  -- Stabilizer U = {g | H.ρ g p = p} is open in G
  have hU_open : IsOpen {g : G | H.ρ g p = p} := by
    have heq : {g : G | H.ρ g p = p} = (fun g : G => H.ρ g p) ⁻¹' Metric.ball p 1 := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      constructor
      · intro h; rw [h, sub_self, norm_zero]; norm_num
      · intro hlt
        by_cases hin : inner ℂ (H.ρ g p) p = 0
        · exfalso
          have hsq : ‖H.ρ g p - p‖ ^ 2 = 2 := by
            rw [hilb_norm_sub_sq, hin, Complex.zero_re, mul_zero, sub_zero,
              (H.ρ g).norm_map, hp_norm]
            norm_num
          have hlt2 : ‖H.ρ g p - p‖ ^ 2 < 1 := by
            nlinarith [norm_nonneg (H.ρ g p - p)]
          linarith
        · have hcomm_p : inner ℂ (H.ρ g p) p • H.ρ g p = inner ℂ p (H.ρ g p) • p := by
            rw [← hpg_act g p, hμ_comm, hp_act]
          set c : ℂ := (inner ℂ (H.ρ g p) p)⁻¹ * inner ℂ p (H.ρ g p)
          have hpg_eq : H.ρ g p = c • p := by
            have h1 := congrArg (fun z : H.H => (inner ℂ (H.ρ g p) p)⁻¹ • z) hcomm_p
            simpa only [smul_smul, inv_mul_cancel₀ hin, one_smul, c] using h1
          have hc_ne : c ≠ 0 := by
            intro hc0; rw [hc0, zero_smul] at hpg_eq
            have := congrArg norm hpg_eq
            rw [(H.ρ g).norm_map, hp_norm, norm_zero] at this
            norm_num at this
          have hpg_idem : Δclm.adjoint (pureTensor (H.ρ g p) (H.ρ g p)) = H.ρ g p := by
            rw [hpg_act, inner_self_eq_norm_sq_to_K, (H.ρ g).norm_map, hp_norm]; simp
          have hc_sq : c ^ 2 • p = c • p := by
            have h1 := hpg_idem
            rw [hpg_eq, pureTensor_smul_left, pureTensor_smul_right, map_smul, map_smul,
              hp_idem, smul_smul, ← sq] at h1
            exact h1
          have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp_norm; norm_num at hp_norm
          have hc1 : c = 1 := by
            have h2 : c ^ 2 = c := smul_left_injective ℂ hp0 hc_sq
            have h3 : c * (c - 1) = 0 := by linear_combination h2
            rcases mul_eq_zero.mp h3 with h | h
            · exact absurd h hc_ne
            · exact sub_eq_zero.mp h
          rw [hpg_eq, hc1, one_smul]
    rw [heq]
    exact Metric.isOpen_ball.preimage (H.strongly_continuous p)
  -- Show stabilizer U = {1}
  have hU_eq_one : ∀ u : G, H.ρ u p = p → u = 1 := by
    intro u hu_stab
    by_contra hu_ne
    obtain ⟨V, w, hw_ne⟩ := exists_separating_rep G hu_ne
    set w₀ : V.H := w - V.ρ u⁻¹ w
    have hw₀_ne : w₀ ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    -- Closed span M of ranges of all H-module morphisms φ : H → H ⊗ V
    set S_mod : Set (HilbTensor H.H V.H) :=
      ⋃ (φ : RepHom G H (tensorRep G H V)) (_ : IsHModMor (RepCat G) H Δ V φ),
        Set.range (φ.toCLM : H.H →L[ℂ] HilbTensor H.H V.H)
    set M : Submodule ℂ (HilbTensor H.H V.H) := (Submodule.span ℂ S_mod).topologicalClosure
    have hM_inv : ∀ (g : G) (z : HilbTensor H.H V.H), z ∈ M →
        hilbTensorIso (H.ρ g) (V.ρ g) z ∈ M := by
      intro g
      have hS_inv : ∀ z ∈ S_mod, hilbTensorIso (H.ρ g) (V.ρ g) z ∈ S_mod := by
        intro z hz
        simp only [S_mod, Set.mem_iUnion] at hz ⊢
        rcases hz with ⟨φ, hφ, x, rfl⟩
        exact ⟨φ, hφ, H.ρ g x, φ.equivariant g x⟩
      have hspan_inv : ∀ z ∈ Submodule.span ℂ S_mod, hilbTensorIso (H.ρ g) (V.ρ g) z ∈ M := by
        intro z hz
        refine Submodule.span_induction
          (fun a ha => Submodule.le_topologicalClosure _ (Submodule.subset_span (hS_inv a ha)))
          (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact M.add_mem ha hb)
          (fun c a _ ha => by rw [map_smul]; exact M.smul_mem c ha) hz
      intro z hz
      have hpre : IsClosed {a : HilbTensor H.H V.H | hilbTensorIso (H.ρ g) (V.ρ g) a ∈ M} :=
        (Submodule.isClosed_topologicalClosure _).preimage (hilbTensorIso (H.ρ g) (V.ρ g)).continuous
      exact closure_minimal (fun a ha => hspan_inv a ha) hpre hz
    have hMorth_inv : ∀ (g : G) (z : HilbTensor H.H V.H), z ∈ Mᗮ →
        hilbTensorIso (H.ρ g) (V.ρ g) z ∈ Mᗮ := by
      intro g z hz y hyM
      have hgy : hilbTensorIso (H.ρ g⁻¹) (V.ρ g⁻¹) y ∈ M := hM_inv g⁻¹ y hyM
      have hmul : hilbTensorIso (H.ρ g) (V.ρ g) (hilbTensorIso (H.ρ g⁻¹) (V.ρ g⁻¹) y) = y := by
        change ((tensorRep G H V).ρ g * (tensorRep G H V).ρ g⁻¹) y = y
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rw [← hmul, (hilbTensorIso (H.ρ g) (V.ρ g)).inner_map_map]
      exact hz _ hgy
    have : Mᗮ.HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace (K := Mᗮ)
    have hstar_zero : ∀ a : HilbTensor H.H V.H, a ∈ Mᗮᗮ → Mᗮ.starProjection a = 0 := fun a ha => by
      have hmem : Mᗮ.starProjection a ∈ Mᗮ := Submodule.starProjection_apply_mem Mᗮ a
      have horth : inner ℂ (a - Mᗮ.starProjection a) (Mᗮ.starProjection a) = 0 :=
        Submodule.starProjection_inner_eq_zero (K := Mᗮ) a _ hmem
      have ha0 : inner ℂ a (Mᗮ.starProjection a) = 0 := by
        rw [← inner_conj_symm, ha _ hmem, map_zero]
      rw [inner_sub_left, ha0, zero_sub, neg_eq_zero] at horth
      exact inner_self_eq_zero.mp horth
    -- Orthogonal projection onto Mᗮ is G-equivariant
    set f : RepHom G (tensorRep G H V) (tensorRep G H V) :=
      ⟨Mᗮ.starProjection, fun g (z : HilbTensor H.H V.H) => by
        set U := hilbTensorIso (H.ρ g) (V.ρ g)
        set z₁ := Mᗮ.starProjection z
        set z₂ := z - z₁
        have hz₁ : z₁ ∈ Mᗮ := Submodule.starProjection_apply_mem Mᗮ z
        have hz₂ : z₂ ∈ Mᗮᗮ := by
          intro a ha
          have h := Submodule.starProjection_inner_eq_zero (K := Mᗮ) z a ha
          rw [← inner_conj_symm, h, map_zero]
        have hUz₁ : U z₁ ∈ Mᗮ := hMorth_inv g z₁ hz₁
        have hUz₂ : U z₂ ∈ Mᗮᗮ := by
          intro a ha
          have hga : hilbTensorIso (H.ρ g⁻¹) (V.ρ g⁻¹) a ∈ Mᗮ := hMorth_inv g⁻¹ a ha
          have hmul : U (hilbTensorIso (H.ρ g⁻¹) (V.ρ g⁻¹) a) = a := by
            change ((tensorRep G H V).ρ g * (tensorRep G H V).ρ g⁻¹) a = a
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [← hmul, U.inner_map_map]
          exact hz₂ _ hga
        have hz_eq : z = z₁ + z₂ := (add_sub_cancel z₁ z).symm
        change Mᗮ.starProjection (U z) = U z₁
        rw [hz_eq, map_add, map_add, Submodule.starProjection_eq_self_iff.mpr hUz₁,
          hstar_zero _ hUz₂, add_zero]⟩
    -- f kills every H-module morphism φ : H → H ⊗ V
    have hf_zero : Mᗮ.starProjection = 0 := by
      have hf0 : f.toCLM = 0 := by
        rw [← isZeroMor_Rep_iff G f]
        apply hSep V (tensorRep G H V) f
        intro (φ : RepHom G H (tensorRep G H V)) hφ
        let hfφ : RepHom G H (tensorRep G H V) := (RepCat G).comp f φ
        refine (isZeroMor_Rep_iff G hfφ).mpr ?_
        change Mᗮ.starProjection.comp (φ.toCLM : H.H →L[ℂ] HilbTensor H.H V.H) = 0
        ext x
        have hxS : (φ.toCLM : H.H →L[ℂ] HilbTensor H.H V.H) x ∈ S_mod :=
          Set.mem_iUnion.mpr ⟨φ, Set.mem_iUnion.mpr ⟨hφ, ⟨x, rfl⟩⟩⟩
        have hxM : (φ.toCLM : H.H →L[ℂ] HilbTensor H.H V.H) x ∈ M :=
          Submodule.le_topologicalClosure (Submodule.span ℂ S_mod) (Submodule.subset_span hxS)
        have hxM'' : (φ.toCLM : H.H →L[ℂ] HilbTensor H.H V.H) x ∈ Mᗮᗮ :=
          Submodule.le_orthogonal_orthogonal M hxM
        exact hstar_zero _ hxM''
      exact hf0
    -- Yet pureTensor p w₀ ∈ Mᗮ is nonzero!
    set jp : V.H →L[ℂ] HilbTensor H.H V.H := pureTensorL p
    have hjp_adj_pure : ∀ (y : H.H) (v : V.H), jp.adjoint (pureTensor y v) = inner ℂ p y • v := by
      intro y v
      refine ext_inner_left ℂ fun v' => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, pureTensorL_apply, inner_pureTensor,
        inner_smul_right, mul_comm]
    have hjp_comp : jp.comp jp.adjoint =
        hilbTensorMap (Δclm.adjoint.comp (pureTensorL p)) (ContinuousLinearMap.id ℂ V.H) := by
      refine ext_pureTensor fun y v => ?_
      simp only [ContinuousLinearMap.comp_apply, hjp_adj_pure, jp, pureTensorL_apply,
        hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply, hp_act, pureTensor_smul_left,
        pureTensor_smul_right]
    have hpw₀_orth : pureTensor p w₀ ∈ Mᗮ := by
      have hkill_S : ∀ z ∈ S_mod, inner ℂ z (pureTensor p w₀) = 0 := by
        intro z hz
        simp only [S_mod, Set.mem_iUnion] at hz
        rcases hz with ⟨φ, hφ, x, rfl⟩
        let φclm : H.H →L[ℂ] HilbTensor H.H V.H := φ.toCLM
        have hmodC := congrArg RepHom.toCLM hφ
        have hmod_px : φclm (Δclm.adjoint (pureTensor p x)) =
            (jp.comp jp.adjoint) (φclm x) := by
          have h1 := DFunLike.congr_fun hmodC (pureTensor p x)
          change φclm (Δclm.adjoint (pureTensor p x)) =
            hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)
              (hilbAssoc.adjoint (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm
                (pureTensor p x))) at h1
          rw [h1, hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply, hilbAssoc_adjoint]
          have h2 : (hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)).comp
              ((hilbAssocInv (H₁ := H.H) (H₂ := H.H) (H₃ := V.H)).comp (pureTensorL p)) =
              jp.comp jp.adjoint := by
            rw [hjp_comp]
            refine ext_pureTensor fun y v => ?_
            simp only [ContinuousLinearMap.comp_apply, pureTensorL_apply, hilbAssocInv_pureTensor,
              hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply]
          exact DFunLike.congr_fun h2 (φclm x)
        have hmod_pp : φclm p = pureTensor p (jp.adjoint (φclm p)) := by
          have h2 := DFunLike.congr_fun hmodC (pureTensor p p)
          change φclm (Δclm.adjoint (pureTensor p p)) =
            hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)
              (hilbAssoc.adjoint (hilbTensorMap (ContinuousLinearMap.id ℂ H.H) φclm
                (pureTensor p p))) at h2
          rw [hp_idem, hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply, hilbAssoc_adjoint] at h2
          have h3 : (hilbTensorMap Δclm.adjoint (ContinuousLinearMap.id ℂ V.H)).comp
              ((hilbAssocInv (H₁ := H.H) (H₂ := H.H) (H₃ := V.H)).comp (pureTensorL p)) =
              jp.comp jp.adjoint := by
            rw [hjp_comp]
            refine ext_pureTensor fun y v => ?_
            simp only [ContinuousLinearMap.comp_apply, pureTensorL_apply, hilbAssocInv_pureTensor,
              hilbTensorMap_pureTensor, ContinuousLinearMap.id_apply]
          exact h2.trans (DFunLike.congr_fun h3 (φclm p))
        set vφ : V.H := jp.adjoint (φclm p)
        have hvφ_inv : V.ρ u vφ = vφ := by
          have heq := φ.equivariant u p
          rw [hu_stab] at heq
          change φclm p = hilbTensorIso (H.ρ u) (V.ρ u) (φclm p) at heq
          rw [hmod_pp, hilbTensorIso_pureTensor, hu_stab] at heq
          have h4 := congrArg jp.adjoint heq
          rw [hjp_adj_pure, hjp_adj_pure, inner_self_eq_norm_sq_to_K, hp_norm] at h4
          simpa using h4.symm
        have hin_vφ_w₀ : inner ℂ vφ w₀ = 0 := by
          rw [inner_sub_right]
          have h1 : inner ℂ vφ (V.ρ u⁻¹ w) = inner ℂ (V.ρ u vφ) w := by
            rw [← (V.ρ u).inner_map_map vφ (V.ρ u⁻¹ w)]
            have hmul : V.ρ u (V.ρ u⁻¹ w) = w := by
              change (V.ρ u * V.ρ u⁻¹) w = w
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            rw [hmul]
          rw [h1, hvφ_inv, sub_self]
        have hpw₀_fixed : (jp.comp jp.adjoint) (pureTensor p w₀) = pureTensor p w₀ := by
          rw [ContinuousLinearMap.comp_apply, hjp_adj_pure, inner_self_eq_norm_sq_to_K, hp_norm]
          simp [jp, pureTensorL_apply]
        calc inner ℂ (φclm x) (pureTensor p w₀)
            = inner ℂ (φclm x) ((jp.comp jp.adjoint) (pureTensor p w₀)) := by rw [hpw₀_fixed]
          _ = inner ℂ ((jp.comp jp.adjoint) (φclm x)) (pureTensor p w₀) := by
              rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_comp,
                ContinuousLinearMap.adjoint_adjoint]
          _ = inner ℂ (φclm (Δclm.adjoint (pureTensor p x))) (pureTensor p w₀) := by
              rw [hmod_px]
          _ = inner ℂ (inner ℂ p x • pureTensor p vφ) (pureTensor p w₀) := by
              rw [hp_act, map_smul, hmod_pp]
          _ = starRingEnd ℂ (inner ℂ p x) * (inner ℂ p p * inner ℂ vφ w₀) := by
              rw [inner_smul_left, inner_pureTensor]
          _ = 0 := by rw [hin_vφ_w₀, mul_zero, mul_zero]
      have hkill_span : ∀ z ∈ Submodule.span ℂ S_mod, inner ℂ z (pureTensor p w₀) = 0 := by
        intro z hz
        refine Submodule.span_induction hkill_S (inner_zero_left _)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
      intro z hzM
      have hcl : IsClosed {a : HilbTensor H.H V.H | inner ℂ a (pureTensor p w₀) = 0} :=
        isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
      exact closure_minimal hkill_span hcl hzM
    have hfixed : Mᗮ.starProjection (pureTensor p w₀) = pureTensor p w₀ :=
      Submodule.starProjection_eq_self_iff (K := Mᗮ).mpr hpw₀_orth
    have h0 : Mᗮ.starProjection (pureTensor p w₀) = 0 :=
      DFunLike.congr_fun hf_zero (pureTensor p w₀)
    have hnorm0 : ‖pureTensor p w₀‖ = 0 := by rw [← hfixed, h0, norm_zero]
    rw [norm_pureTensor, hp_norm, one_mul, norm_eq_zero] at hnorm0
    exact hw₀_ne hnorm0
  -- Hence {1} = {g | H.ρ g p = p} is open, so every singleton is open, hence DiscreteTopology G
  have h1_open : IsOpen ({1} : Set G) := by
    have heq : ({1} : Set G) = {g : G | H.ρ g p = p} := by
      ext g
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => by rw [h, map_one]; rfl, hU_eq_one g⟩
    rw [heq]; exact hU_open
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have heq : ({g} : Set G) = (fun x => g⁻¹ * x) ⁻¹' {1} := by
    ext x; simp [eq_comm]
  rw [heq]
  exact h1_open.preimage (continuous_const.mul continuous_id)

end ConverseTopology

/-! ### Section 5: Main theorem -/

private theorem main_proof :
    ∃ P : SymMonDaggerCat → Prop,
      (∀ C D : SymMonDaggerCat, Nonempty (SymMonDaggerEquiv C D) → (P C ↔ P D)) ∧
      (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
         [LocallyCompactSpace G] [T2Space G],
         P (S_mo_457815.Rep G) ↔ DiscreteTopology G) :=
  ⟨HasGeneratingFrobCoalg,
    fun _ _ h => hasGeneratingFrobCoalg_iff_of_equiv h,
    fun G _ _ _ _ _ => ⟨converse_discrete G, fun _ => forward_discrete G⟩⟩

end OMA.P_mo_457815

theorem OMA.solution : type_of% @OMA.S_mo_457815.main :=
  OMA.P_mo_457815.main_proof
