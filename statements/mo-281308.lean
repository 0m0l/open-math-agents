import Mathlib

/-!
# The two Frobenius traces on nearby cycles (MO 281308)

Compare the trace functions stalkwise, in each cohomological degree. The
ordinary trace for a chosen splitting is the trace of a Frobenius lift on
the entire stalk. Semisimple trace uses the inertia-fixed part of the
associated graded of an admissible filtration. It is not, in general,
the trace on inertia invariants of the original stalk.

Use a basis adapted to the filtration, whose levels are w. The matrices F
and J i represent a Frobenius lift and representatives of inertia. On the
graded space inertia factors through a finite group I with action ρ, and
Frobenius normalizes its action. No invariance of a chosen splitting of
the filtration is required. The field may be the algebraic closure of Qℓ.

The semisimple trace is exactly the average of ordinary traces over lifts
indexed by I. The formula works with arbitrary representatives. For
unipotent inertia (trivial action on the graded pieces), every lift gives
the same trace and it equals the semisimple trace. Applying the formula
with alternating signs gives the comparison of the two trace functions.
-/

namespace OMA.S_mo_281308

open Matrix

def filtered {n : ℕ} {K : Type} [Field K] (w : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, w j < w i → F i j = 0

def graded {n : ℕ} {K : Type} [Field K] (w : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if w i = w j then F i j else 0

noncomputable def fixedSpace {n : ℕ} {K I : Type} [Field K] [Group I]
    (ρ : I →* Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i, ρ i *ᵥ v = v}
  zero_mem' := by intro i; exact mulVec_zero _
  add_mem' := by
    intro u v hu hv i
    rw [mulVec_add, hu, hv]
  smul_mem' := by
    intro c v hv i
    rw [mulVec_smul, hv]

theorem main : ∀ (K I : Type) [Field K] [CharZero K] [Group I] [Fintype I]
    (n : ℕ) (w : Fin n → ℕ) (F : Matrix (Fin n) (Fin n) K)
    (J : I → Matrix (Fin n) (Fin n) K) (ρ : I →* Matrix (Fin n) (Fin n) K),
    filtered w F → (∀ i, filtered w (J i)) →
    (∀ i, graded w (J i) = ρ i) →
    (∀ i, ∃ j, ρ i * graded w F = graded w F * ρ j) →
    ∃ h : ∀ v ∈ fixedSpace ρ, (graded w F).mulVecLin v ∈ fixedSpace ρ,
      let ss := LinearMap.trace K (fixedSpace ρ) ((graded w F).mulVecLin.restrict h)
      ss = (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace ∧
      (∀ i, (F * J i).trace = (graded w F * ρ i).trace) ∧
      ((∀ i, ρ i = 1) → ss = F.trace ∧ ∀ i, (F * J i).trace = ss) := by
  sorry

end OMA.S_mo_281308
