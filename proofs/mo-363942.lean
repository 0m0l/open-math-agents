import OMAStatements.S_mo_363942
import Mathlib
-- Credit: @pankajarm

noncomputable section

namespace OMA.X363

open MvPolynomial

section P1

variable {R L A : Type} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
  [LieRingModule L A] [LieModule R L A]

theorem lie_one_zero (hL : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆)
    (x : L) : ⁅x, (1 : A)⁆ = 0 := by
  have h := hL x 1 1
  simp only [mul_one, one_mul] at h
  have : ⁅x, (1 : A)⁆ + ⁅x, (1 : A)⁆ = ⁅x, (1 : A)⁆ + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

def derOf (hL : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) (x : L) :
    Derivation R A A where
  toFun a := ⁅x, a⁆
  map_add' a b := lie_add x a b
  map_smul' r a := lie_smul r x a
  map_one_eq_zero' := lie_one_zero hL x
  leibniz' a b := by
    show ⁅x, a * b⁆ = a • ⁅x, b⁆ + b • ⁅x, a⁆
    rw [hL, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]

def rhoOf (hL : ∀ (x : L) (a b : A), ⁅x, a * b⁆ = ⁅x, a⁆ * b + a * ⁅x, b⁆) :
    L →ₗ⁅R⁆ Derivation R A A where
  toFun := derOf hL
  map_add' x y := by
    ext a; show ⁅x + y, a⁆ = ⁅x, a⁆ + ⁅y, a⁆; exact add_lie x y a
  map_smul' r x := by
    ext a; show ⁅r • x, a⁆ = r • ⁅x, a⁆; exact smul_lie r x a
  map_lie' := by
    intro x y
    ext a
    rw [Derivation.commutator_apply]
    show ⁅⁅x, y⁆, a⁆ = ⁅x, ⁅y, a⁆⁆ - ⁅y, ⁅x, a⁆⁆
    exact lie_lie x y a

end P1

section P1b

variable {R L A : Type} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]

def lrmOf (ρ : L →ₗ⁅R⁆ Derivation R A A) : LieRingModule L A where
  bracket x a := ρ x a
  add_lie x y a := by
    show ρ (x + y) a = ρ x a + ρ y a
    rw [map_add]; rfl
  lie_add x a b := by
    show ρ x (a + b) = ρ x a + ρ x b
    exact map_add _ a b
  leibniz_lie x y a := by
    show ρ x (ρ y a) = ρ ⁅x, y⁆ a + ρ y (ρ x a)
    rw [LieHom.map_lie, Derivation.commutator_apply]; abel

theorem lmOf (ρ : L →ₗ⁅R⁆ Derivation R A A) : @LieModule R L A _ _ _ _ _ (lrmOf ρ) := by
  letI := lrmOf ρ
  exact
  { smul_lie := fun t x a => by
      show ρ (t • x) a = t • ρ x a
      rw [map_smul]; rfl
    lie_smul := fun t x a => by
      show ρ x (t • a) = t • ρ x a
      exact (ρ x).map_smul t a }

end P1b

section P2

variable (R σ : Type) [CommRing R] [Fintype σ] [DecidableEq σ]

def lin : (σ → R) →ₗ[R] MvPolynomial σ R where
  toFun v := ∑ i : σ, v i • X i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, smul_smul]

theorem lin_apply (v : σ → R) : lin R σ v = ∑ i : σ, v i • X i := rfl

def phiD (T : Module.End R (σ → R)) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R (fun j => lin R σ (T (Pi.single j 1)))

theorem phiD_X (T : Module.End R (σ → R)) (j : σ) :
    phiD R σ T (X j) = lin R σ (T (Pi.single j 1)) := mkDerivation_X R _ j

theorem sum_single_eq (v : σ → R) : ∑ i : σ, v i • (Pi.single i (1 : R) : σ → R) = v := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem phiD_lin (T : Module.End R (σ → R)) (v : σ → R) :
    phiD R σ T (lin R σ v) = lin R σ (T v) := by
  conv_rhs => rw [← sum_single_eq R σ v]
  rw [lin_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.map_smul, phiD_X, map_smul, map_smul]

instance endLieRing : LieRing (Module.End R (σ → R)) := LieRing.ofAssociativeRing

def phiL : Module.End R (σ → R) →ₗ⁅R⁆ Derivation R (MvPolynomial σ R) (MvPolynomial σ R) where
  toFun := phiD R σ
  map_add' S T := by
    apply derivation_ext; intro j
    rw [Derivation.add_apply, phiD_X, phiD_X, phiD_X, LinearMap.add_apply, map_add]
  map_smul' r T := by
    apply derivation_ext; intro j
    rw [Derivation.smul_apply, phiD_X, phiD_X, LinearMap.smul_apply, map_smul]; rfl
  map_lie' := by
    intro S T
    apply derivation_ext; intro j
    rw [Derivation.commutator_apply, phiD_X, phiD_X, phiD_X, phiD_lin, phiD_lin, Ring.lie_def,
      LinearMap.sub_apply, map_sub]
    rfl

theorem lin_inj : Function.Injective (lin R σ) := by
  intro v w h
  ext k
  have := congrArg (coeff (Finsupp.single k 1)) h
  simp only [lin_apply, coeff_sum, coeff_smul, coeff_X] at this
  simpa [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using this

end P2

section P4

variable {R L A B : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

def prodDer (D : Derivation R A A) (E : Derivation R B B) : Derivation R (A × B) (A × B) where
  toLinearMap := LinearMap.prodMap D.toLinearMap E.toLinearMap
  map_one_eq_zero' := by
    show ((D 1, E 1) : A × B) = 0
    rw [D.map_one_eq_zero, E.map_one_eq_zero]; rfl
  leibniz' a b := by
    show ((D (a.1 * b.1), E (a.2 * b.2)) : A × B) = a • (D b.1, E b.2) + b • (D a.1, E a.2)
    rw [D.leibniz, E.leibniz]
    rfl

theorem prodDer_apply (D : Derivation R A A) (E : Derivation R B B) (a : A) (b : B) :
    prodDer D E (a, b) = (D a, E b) := rfl

def prodRho (ρA : L →ₗ⁅R⁆ Derivation R A A) (ρB : L →ₗ⁅R⁆ Derivation R B B) :
    L →ₗ⁅R⁆ Derivation R (A × B) (A × B) where
  toFun x := prodDer (ρA x) (ρB x)
  map_add' x y := by
    apply Derivation.ext; rintro ⟨a, b⟩
    rw [Derivation.add_apply, prodDer_apply, prodDer_apply, prodDer_apply, map_add, map_add,
      Derivation.add_apply, Derivation.add_apply]; rfl
  map_smul' r x := by
    apply Derivation.ext; rintro ⟨a, b⟩
    rw [Derivation.smul_apply, prodDer_apply, prodDer_apply, map_smul, map_smul,
      Derivation.smul_apply, Derivation.smul_apply]; rfl
  map_lie' := by
    intro x y
    apply Derivation.ext; rintro ⟨a, b⟩
    rw [Derivation.commutator_apply]
    simp [prodDer_apply, Derivation.commutator_apply]

end P4

end OMA.X363

end

open OMA.X363 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_363942.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R L A _ _ _ _ _
    refine ⟨?_, ?_⟩
    · intro _ _ hL
      refine ⟨lie_one_zero hL, ⟨rhoOf hL, fun x a => rfl, ?_⟩, ?_⟩
      · intro ρ' hρ'
        ext x a
        exact hρ' x a
      · refine ⟨{ carrier := {a : A | ∀ x : L, ⁅x, a⁆ = 0}
                  mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := ?_ }, rfl⟩
        · intro a b ha hb x
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [hL, ha, hb]; simp
        · intro a b ha hb x
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [lie_add, ha, hb, add_zero]
        · intro r x
          rw [Algebra.algebraMap_eq_smul_one]
          erw [lie_smul r x (1 : A)]
          rw [lie_one_zero hL, smul_zero]
    · intro ρ
      refine ⟨lrmOf ρ, lmOf ρ, fun x a => rfl, ?_⟩
      intro x a b
      show ρ x (a * b) = ρ x a * b + a * ρ x b
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  · intro R σ _ _ _
    refine ⟨phiL R σ, fun T j => phiD_X R σ T j, ?_⟩
    intro Φ' hΦ'
    ext T : 1
    apply derivation_ext
    intro j
    rw [hΦ']
    exact (phiD_X R σ T j).symm
  · intro R σ _ _ _ Φ hΦ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S T h
      apply LinearMap.pi_ext'
      intro j
      apply LinearMap.ext_ring
      apply lin_inj R σ
      have h2 := congrArg (fun D => D (X j)) h
      simp only [hΦ] at h2
      exact h2
    · intro T r
      rw [← algebraMap_eq]
      exact Derivation.map_algebraMap _ r
    · intro j
      rw [hΦ]
      simp [Pi.single_apply]
    · intro L _ _ ψ
      exact ⟨Φ.comp ψ, fun x j => hΦ (ψ x) j⟩
  · intro R L A B _ _ _ _ _ _ _ ρA ρB
    exact ⟨prodRho ρA ρB, fun x a b => rfl⟩
