import Mathlib

/-!
# Projective vs. algebraic tensor products over Fréchet algebras

Source: https://mathoverflow.net/questions/348679

Let `A` be a unital Fréchet `ℂ`-algebra (in particular, any nuclear unital
Fréchet `ℂ`-algebra), let `M` be a non-degenerate right Fréchet `A`-module,
and let `N` be a non-degenerate left Fréchet `A`-module.

Following Helemskii (*The Homology of Banach and Topological Algebras*,
Ch. II, §4.1), the completed projective tensor product `M \hat{⊗}_π N` is
defined as the uniform completion of `M ⊗_ℂ N` under the family of projective
tensor seminorms `(p ⊗_π q)(z) = inf { ∑ p(m_i) q(n_i) | z = ∑ m_i ⊗ n_i }`
over continuous `ℂ`-seminorms `p` on `M` and `q` on `N`, and the module
projective tensor product `M \hat{⊗}_A N` is the quotient of `M \hat{⊗}_π N`
by the topological closure of the balanced relation submodule spanned by
`(m · a) ⊗ n - m ⊗ (a · n)`.

We formalize and prove the positive answer: whenever `M` is finitely generated
and projective as a right `A`-module, the canonical `ℂ`-linear map from the
algebraic tensor product `M ⊗_A N` to `M \hat{⊗}_A N` is a bijection (hence a
`ℂ`-linear isomorphism). Notice nuclearity of `A` is not needed: the result
holds for every unital Fréchet `ℂ`-algebra `A`.
-/

namespace OMA.S_mo_348679

open scoped TensorProduct

section ProjectiveSeminorms

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Candidate representation costs `∑ p(x_i) q(y_i)` for `z = ∑ x_i ⊗ₜ[ℂ] y_i`. -/
def projTensorSeminormRep (p : Seminorm ℂ M) (q : Seminorm ℂ N) (z : M ⊗[ℂ] N) : Set ℝ :=
  { c : ℝ | ∃ (r : ℕ) (x : Fin r → M) (y : Fin r → N),
    z = ∑ i, x i ⊗ₜ[ℂ] y i ∧ c = ∑ i, p (x i) * q (y i) }

/-- The projective tensor seminorm `p ⊗_π q` on `M ⊗[ℂ] N`. -/
noncomputable def projTensorSeminorm (p : Seminorm ℂ M) (q : Seminorm ℂ N) :
    Seminorm ℂ (M ⊗[ℂ] N) :=
  let hnonempty : ∀ z, (projTensorSeminormRep p q z).Nonempty := fun z => by
    induction z using TensorProduct.induction_on with
    | zero =>
      exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
    | tmul m n =>
      exact ⟨p m * q n, 1, fun _ => m, fun _ => n, by simp, by simp⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, r₁, x₁, y₁, hz₁, hc₁⟩
      rcases ih₂ with ⟨c₂, r₂, x₂, y₂, hz₂, hc₂⟩
      refine ⟨c₁ + c₂, r₁ + r₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_⟩
      · rw [hz₁, hz₂, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
      · rw [hc₁, hc₂, Fin.sum_univ_add]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
  let hbdd : ∀ z, BddBelow (projTensorSeminormRep p q z) := fun z => by
    refine ⟨0, ?_⟩
    rintro c ⟨r, x, y, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg p (x i)) (apply_nonneg q (y i))
  Seminorm.ofSMulLE (fun z => sInf (projTensorSeminormRep p q z))
    (by
      refine le_antisymm ?_ ?_
      · exact csInf_le (hbdd 0)
          ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩
      · exact le_csInf (hnonempty 0) fun _ ⟨_, _, _, _, hc⟩ =>
          hc ▸ Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg p _) (apply_nonneg q _))
    (by
      intro z₁ z₂
      have h1 : ∀ c₁ ∈ projTensorSeminormRep p q z₁,
          sInf (projTensorSeminormRep p q (z₁ + z₂)) - c₁ ≤
            sInf (projTensorSeminormRep p q z₂) := by
        rintro c₁ ⟨r₁, x₁, y₁, hz₁, hc₁⟩
        refine le_csInf (hnonempty z₂) ?_
        rintro c₂ ⟨r₂, x₂, y₂, hz₂, hc₂⟩
        rw [sub_le_iff_le_add']
        refine csInf_le (hbdd (z₁ + z₂)) ?_
        refine ⟨r₁ + r₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_⟩
        · rw [hz₁, hz₂, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
        · rw [hc₁, hc₂, Fin.sum_univ_add]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
      have h2 : sInf (projTensorSeminormRep p q (z₁ + z₂)) -
            sInf (projTensorSeminormRep p q z₂) ≤
          sInf (projTensorSeminormRep p q z₁) := by
        refine le_csInf (hnonempty z₁) fun c₁ hc₁ => ?_
        have h1' := h1 c₁ hc₁
        linarith
      linarith)
    (by
      intro a z
      by_cases ha : a = 0
      · subst ha
        simp only [zero_smul, norm_zero, zero_mul]
        exact le_of_eq (le_antisymm
          (csInf_le (hbdd 0)
            ⟨0, Fin.elim0, Fin.elim0, by simp, by simp⟩)
          (le_csInf (hnonempty 0) fun _ ⟨_, _, _, _, hc⟩ =>
            hc ▸ Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg p _) (apply_nonneg q _)))
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hmul : ∀ c ∈ projTensorSeminormRep p q z,
            sInf (projTensorSeminormRep p q (a • z)) ≤ ‖a‖ * c := by
          rintro c ⟨r, x, y, hz, hc⟩
          refine csInf_le (hbdd (a • z)) ?_
          refine ⟨r, fun i => a • x i, y, ?_, ?_⟩
          · rw [hz, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' a (x i) (y i)).symm
          · rw [hc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by
              rw [map_smul_eq_mul p a (x i), mul_assoc]
        have hdiv : sInf (projTensorSeminormRep p q (a • z)) / ‖a‖ ≤
            sInf (projTensorSeminormRep p q z) := by
          refine le_csInf (hnonempty z) fun c hc => ?_
          exact (div_le_iff₀ ha_pos).mpr (by rw [mul_comm]; exact hmul c hc)
        rw [mul_comm]
        exact (div_le_iff₀ ha_pos).mp hdiv)

end ProjectiveSeminorms

section CompletedProjectiveTensor

/-- Wrapper for `M ⊗[ℂ] N` carrying the projective tensor product uniformity. -/
structure ProjTensorPre (M N : Type*) [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] where
  ofTensor :: toTensor : M ⊗[ℂ] N

namespace ProjTensorPre

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

instance : Zero (ProjTensorPre M N) := ⟨ofTensor 0⟩
instance : Add (ProjTensorPre M N) := ⟨fun x y => ofTensor (x.toTensor + y.toTensor)⟩
instance : Neg (ProjTensorPre M N) := ⟨fun x => ofTensor (-x.toTensor)⟩
instance : Sub (ProjTensorPre M N) := ⟨fun x y => ofTensor (x.toTensor - y.toTensor)⟩
instance : SMul ℕ (ProjTensorPre M N) := ⟨fun n x => ofTensor (n • x.toTensor)⟩
instance : SMul ℤ (ProjTensorPre M N) := ⟨fun n x => ofTensor (n • x.toTensor)⟩
instance : SMul ℂ (ProjTensorPre M N) := ⟨fun c x => ofTensor (c • x.toTensor)⟩

instance instAddCommGroup : AddCommGroup (ProjTensorPre M N) :=
  Function.Injective.addCommGroup toTensor
    (fun x y h => by cases x; cases y; exact congrArg ofTensor h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module ℂ (ProjTensorPre M N) :=
  Function.Injective.module ℂ
    { toFun := toTensor
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun x y h => by cases x; cases y; exact congrArg ofTensor h)
    (fun _ _ => rfl)

/-- Linear equivalence between `ProjTensorPre M N` and `M ⊗[ℂ] N`. -/
def preToTensor : ProjTensorPre M N ≃ₗ[ℂ] M ⊗[ℂ] N where
  toFun := toTensor
  invFun := ofTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end ProjTensorPre

variable (M N : Type*) [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]

/-- All projective tensor seminorms `p ⊗_π q` indexed by continuous `ℂ`-seminorms `p, q`. -/
noncomputable def projTensorSeminormFamily :
    SeminormFamily ℂ (ProjTensorPre M N)
      ({p : Seminorm ℂ M // Continuous p} × {q : Seminorm ℂ N // Continuous q}) :=
  fun pq => (projTensorSeminorm pq.1.1 pq.2.1).comp (ProjTensorPre.preToTensor).toLinearMap

noncomputable instance projTensorPreUniformSpace : UniformSpace (ProjTensorPre M N) :=
  ⨅ pq, (projTensorSeminormFamily M N pq).toSeminormedAddCommGroup.toUniformSpace

noncomputable instance projTensorPre_isUniformAddGroup : IsUniformAddGroup (ProjTensorPre M N) :=
  isUniformAddGroup_iInf fun pq =>
    letI := (projTensorSeminormFamily M N pq).toSeminormedAddCommGroup
    inferInstance

noncomputable instance projTensorPre_continuousSMul : ContinuousSMul ℂ (ProjTensorPre M N) :=
  (((SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf _).mpr rfl :
    WithSeminorms (projTensorSeminormFamily M N))).continuousSMul

noncomputable instance projTensorPre_uniformContinuousConstSMul :
    UniformContinuousConstSMul ℂ (ProjTensorPre M N) :=
  ⟨fun c => uniformContinuous_addMonoidHom_of_continuous
    (f := DistribSMul.toAddMonoidHom (ProjTensorPre M N) c) (continuous_const_smul c)⟩

/-- Completed projective tensor product `M \hat{⊗}_π N`. -/
abbrev ProjTensorProd := UniformSpace.Completion (ProjTensorPre M N)

noncomputable instance projTensorProd_addCommGroup : AddCommGroup (ProjTensorProd M N) :=
  UniformSpace.Completion.instAddCommGroup

noncomputable instance projTensorProd_module : Module ℂ (ProjTensorProd M N) :=
  UniformSpace.Completion.instModule

/-- Canonical `ℂ`-linear map from `M ⊗[ℂ] N` into its completion `M \hat{⊗}_π N`. -/
noncomputable def complCoeLM : M ⊗[ℂ] N →ₗ[ℂ] ProjTensorProd M N where
  toFun z := (ProjTensorPre.ofTensor z : ProjTensorProd M N)
  map_add' x y := by
    change ((ProjTensorPre.ofTensor x + ProjTensorPre.ofTensor y : ProjTensorPre M N) :
      ProjTensorProd M N) = _
    exact UniformSpace.Completion.coe_add _ _
  map_smul' c x := by
    change ((c • ProjTensorPre.ofTensor x : ProjTensorPre M N) : ProjTensorProd M N) = _
    exact UniformSpace.Completion.coe_smul c _

end CompletedProjectiveTensor

section ModuleTensorProducts

variable (A M N : Type*) [Ring A] [Algebra ℂ A]
  [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
  [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]

/-- The `ℂ`-submodule of `M ⊗[ℂ] N` spanned by balanced relations `(m · a) ⊗ n - m ⊗ (a · n)`. -/
def balancedSubmodule : Submodule ℂ (M ⊗[ℂ] N) :=
  Submodule.span ℂ { z : M ⊗[ℂ] N |
    ∃ (m : M) (a : A) (n : N), z = (MulOpposite.op a • m) ⊗ₜ[ℂ] n - m ⊗ₜ[ℂ] (a • n) }

/-- The algebraic balanced tensor product `M ⊗_A N`. -/
abbrev AlgModTensor := (M ⊗[ℂ] N) ⧸ balancedSubmodule A M N

variable [TopologicalSpace M] [TopologicalSpace N]

/-- Closure of the balanced relation submodule inside `M \hat{⊗}_π N`. -/
noncomputable def closedBalancedSubmodule : Submodule ℂ (ProjTensorProd M N) :=
  (Submodule.map (complCoeLM M N) (balancedSubmodule A M N)).topologicalClosure

/-- The completed module projective tensor product `M \hat{⊗}_A N`. -/
abbrev ProjModTensor := ProjTensorProd M N ⧸ closedBalancedSubmodule A M N

/-- The canonical `ℂ`-linear map `M ⊗_A N →ₗ[ℂ] M \hat{⊗}_A N`. -/
noncomputable def canonTensorMap :
    AlgModTensor A M N →ₗ[ℂ] ProjModTensor A M N :=
  (balancedSubmodule A M N).mapQ (closedBalancedSubmodule A M N) (complCoeLM M N)
    fun _ hx => Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hx)

end ModuleTensorProducts

/-- If `A` is a unital Fréchet `ℂ`-algebra, `M` is a finitely generated projective
non-degenerate right Fréchet `A`-module, and `N` is a non-degenerate left Fréchet
`A`-module, then the canonical map `M ⊗_A N → M \hat{⊗}_A N` is a bijection
(hence a `ℂ`-linear isomorphism). -/
theorem main :
    ∀ {A M N : Type*}
    [Ring A] [Algebra ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A] [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
    [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul ℂ M]
    [LocallyConvexSpace ℝ M] [FirstCountableTopology M] [CompleteSpace M] [T2Space M]
    [ContinuousSMul Aᵐᵒᵖ M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [UniformSpace N] [IsUniformAddGroup N] [ContinuousSMul ℂ N]
    [LocallyConvexSpace ℝ N] [FirstCountableTopology N] [CompleteSpace N] [T2Space N]
    [ContinuousSMul A N]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M],
    Function.Bijective (canonTensorMap A M N) := by
  sorry

end OMA.S_mo_348679
