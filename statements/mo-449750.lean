import Mathlib

/-!
# Tannakian reconstruction and the distribution algebra

Source: https://mathoverflow.net/questions/449750
Credit: @bufoproover

Let G be an affine group scheme over a commutative ring k, with coordinate Hopf
algebra A, counit ε, coproduct Δ, and augmentation ideal m = ker ε. No field,
flatness, or reductivity assumption is imposed. The distribution algebra
Dist(G) consists of the k-linear maps A → k that kill some power of m, with
convolution product (μ ⊗ λ) ∘ Δ. Its piece Dist≤n(G) consists of the maps that
kill m^(n+1).

Let F forget the G-action on representations on finitely generated k-modules,
not necessarily free or projective. These representations are modeled by
right A-comodules, with all comodule maps as morphisms. Each distribution μ
acts on a comodule V by applying id ⊗ μ to its coaction and identifying
V ⊗ k with V.

The proposed characterization is that, for every n ≥ 0, a natural
endomorphism φ of F is in the image of Dist≤n(G) exactly when the following
alternating sum vanishes for every family of n+1 representations. Index the
factors by Fin (n+1). For each subset S of the factors, apply φ to the tensor
product of the factors in S and the identity to the remaining factors, and
regard the result as an operator on the full tensor product. The sign is
(-1)^(n+1 - |S|). The full and empty subsets are both included; for the empty
subset the operator is multiplication by φ on the tensor unit k, evaluated
at 1. In the code, the operator for S is realized by applying φ to the full
tensor product after making the action on each factor outside S trivial.
-/

namespace OMA.S_mo_449750

open scoped TensorProduct BigOperators

def IsCoaction {k A M : Type*} [CommRing k] [CommRing A]
    [HopfAlgebra k A] [AddCommGroup M] [Module k M]
    (ρ : M →ₗ[k] M ⊗[k] A) : Prop :=
  (TensorProduct.rid k M).toLinearMap.comp
      ((TensorProduct.map (LinearMap.id : M →ₗ[k] M)
        (CoalgebraStruct.counit (R := k) (A := A))).comp ρ) =
      LinearMap.id ∧
  (TensorProduct.assoc k M A A).toLinearMap.comp
      ((TensorProduct.map ρ (LinearMap.id : A →ₗ[k] A)).comp ρ) =
      (TensorProduct.map (LinearMap.id : M →ₗ[k] M)
        (CoalgebraStruct.comul (R := k) (A := A))).comp ρ

abbrev CoactionData (k A : Type*) [CommRing k] [CommRing A]
    [HopfAlgebra k A] (M : Type*) [AddCommGroup M] [Module k M] :=
  {ρ : M →ₗ[k] M ⊗[k] A // Module.Finite k M ∧ IsCoaction ρ}

abbrev Rep.{u,v} (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] :=
  Σ M : ModuleCat.{u} k, CoactionData k A M

abbrev EndFamily (k A : Type*) [CommRing k] [CommRing A]
    [HopfAlgebra k A] :=
  (V : Rep k A) → (V.1 →ₗ[k] V.1)

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

def IsNatural (φ : EndFamily k A) : Prop :=
  ∀ (V W : Rep k A) (f : V.1 →ₗ[k] W.1),
    (TensorProduct.map f (LinearMap.id : A →ₗ[k] A)).comp V.2.1 =
      W.2.1.comp f →
    (φ W).comp f = f.comp (φ V)

abbrev TensorModule {r : ℕ} (V : Fin r → Rep k A) :=
  PiTensorProduct k (fun i => ↥(V i).1)

def IsPartialTensorCoaction {r : ℕ} (V : Fin r → Rep k A)
    (S : Finset (Fin r))
    (ρ : TensorModule V →ₗ[k] TensorModule V ⊗[k] A) : Prop := by
  classical
  exact ∀ (x : (i : Fin r) → ↥(V i).1) (d : Fin r → ℕ)
    (y : (i : Fin r) → Fin (d i) → ↥(V i).1)
    (a : (i : Fin r) → Fin (d i) → A),
    (∀ i, (V i).2.1 (x i) =
      ∑ j : Fin (d i), TensorProduct.tmul k (y i j) (a i j)) →
    ρ (PiTensorProduct.tprod k x) =
      ∑ p : ((i : Fin r) → Fin (d i)),
        TensorProduct.tmul k
          (PiTensorProduct.tprod k (fun i => y i (p i)))
          (∏ i : Fin r, if i ∈ S then a i (p i)
            else algebraMap k A (Bialgebra.counitAlgHom k A (a i (p i))))

def VanishingAlternatingSum (φ : EndFamily k A) (n : ℕ) : Prop := by
  classical
  exact ∀ (V : Fin (n + 1) → Rep k A)
    (ρ : Finset (Fin (n + 1)) → CoactionData k A (TensorModule V)),
    (∀ S, IsPartialTensorCoaction V S (ρ S).1) →
    Finset.sum (Finset.univ : Finset (Fin (n + 1))).powerset
      (fun S =>
        let f : TensorModule V →ₗ[k] TensorModule V :=
          φ ⟨ModuleCat.of k (TensorModule V), ρ S⟩
        ((-1 : k) ^ (n + 1 - S.card)) • f) =
      (0 : TensorModule V →ₗ[k] TensorModule V)

noncomputable def distributionAction (μ : A →ₗ[k] k) (V : Rep k A) :
    V.1 →ₗ[k] V.1 :=
  (TensorProduct.rid k V.1).toLinearMap.comp
    ((TensorProduct.map (LinearMap.id : V.1 →ₗ[k] V.1) μ).comp V.2.1)

theorem main :
    ∀ (n : ℕ) (φ : EndFamily k A), IsNatural φ →
      ((∃ μ : A →ₗ[k] k,
          (∀ a ∈ (RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) ^ (n + 1),
            μ a = 0) ∧
          (∀ V : Rep k A, φ V = distributionAction μ V)) ↔
        VanishingAlternatingSum φ n) := by
  sorry

end OMA.S_mo_449750
