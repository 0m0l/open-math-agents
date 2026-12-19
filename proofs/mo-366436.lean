/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @aklingspor (upstream commit 71a00619d7b673f542ce523f86210ff6d07e4057).
Proof from @apullin (PR #195793, commit f14a64edc174533587c6937c1a047ae879247de1).
Source: https://github.com/apullin/open-math-agents/blob/f14a64edc174533587c6937c1a047ae879247de1/proofs/mo-366436.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_366436

namespace Mo366436

open MvPolynomial Matrix
open OMA.S_mo_366436 (W)

noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ

def jac {n : ℕ} (F : Fin n → P n) : Matrix (Fin n) (Fin n) (P n) :=
  Matrix.of fun i j => pderiv j (F i)

private theorem sum_apply_D {n : ℕ} (d : Fin n → W n) (p : P n) :
    (∑ j, d j) p = ∑ j, d j p := by
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using
    congrFun (map_sum (Derivation.coeFnAddMonoidHom : W n →+ (P n → P n)) d Finset.univ) p

private theorem derivation_sum {n : ℕ} (D : W n) :
    D = ∑ j : Fin n, D (X j) • pderiv j := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [sum_apply_D]
  calc
    D (X i) = (D (X i) • pderiv i) (X i) := by
      simp only [Derivation.smul_apply, pderiv_X_self, smul_eq_mul, mul_one]
    _ = ∑ j, (D (X j) • pderiv j) (X i) := by
      symm
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      simp [Derivation.smul_apply, pderiv_X_of_ne hj.symm]

private theorem derivation_jac {n : ℕ} (F : Fin n → P n) (D : W n) :
    (fun i => D (F i)) = jac F *ᵥ (fun j => D (X j)) := by
  funext i
  conv_lhs => rw [derivation_sum D]
  simp only [sum_apply_D, Derivation.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, jac, Matrix.of_apply, mul_comm]

private theorem ext_of_jac {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det)
    {D E : W n} (he : ∀ i, D (F i) = E (F i)) : D = E := by
  apply MvPolynomial.derivation_ext
  have hv := funext he
  rw [derivation_jac F D, derivation_jac F E] at hv
  have hv' := congrArg (fun v => (jac F)⁻¹ *ᵥ v) hv
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h,
    Matrix.one_mulVec, Matrix.one_mulVec] at hv'
  exact congrFun hv'

-- The lift is obtained by solving for its values on the original variables.
-- This is the construction of Han and Su, https://arxiv.org/abs/1502.01441 (1.2).
def lift {n : ℕ} (F : Fin n → P n) (D : W n) : W n :=
  mkDerivation ℂ ((jac F)⁻¹ *ᵥ (fun i => aeval F (D (X i))))

theorem lift_apply_F {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det) (D : W n)
    (i : Fin n) : lift F D (F i) = aeval F (D (X i)) := by
  suffices he : (fun i => lift F D (F i)) = (fun i => aeval F (D (X i))) from congrFun he i
  rw [derivation_jac F]
  simp only [lift, mkDerivation_X]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

theorem lift_aeval {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det)
    (D : W n) (p : P n) : lift F D (aeval F p) = aeval F (D p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add,
        lift_apply_F h, hp]

def liftLie {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det) : W n →ₗ⁅ℂ⁆ W n where
  toFun := lift F
  map_add' D E := ext_of_jac h fun i => by
    simp [lift_apply_F h, Derivation.add_apply]
  map_smul' c D := ext_of_jac h fun i => by
    simp [lift_apply_F h, Derivation.smul_apply]
  map_lie' {D E} := ext_of_jac h fun i => by
    simp only [lift_apply_F h, Derivation.commutator_apply, map_sub, lift_aeval h]

theorem liftLie_apply_F {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det)
    (D : W n) (i : Fin n) : liftLie h D (F i) = aeval F (D (X i)) :=
  lift_apply_F h D i

theorem liftLie_ne_zero {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det)
    (i : Fin n) : liftLie h ≠ 0 := by
  intro e
  have he := liftLie_apply_F h (pderiv i) i
  rw [e, LieHom.zero_apply, Derivation.zero_apply, pderiv_X_self, map_one] at he
  exact zero_ne_one he

theorem liftLie_not_surjective {n : ℕ} {F : Fin n → P n} (h : IsUnit (jac F).det)
    {u v : Fin n → ℂ} (huv : ∀ i, aeval u (F i) = aeval v (F i))
    (i j : Fin n) (hneq : u j ≠ v j) : ¬ Function.Surjective (liftLie h) := by
  intro hs
  -- This derivation sends F i to X j, which separates the two points.
  obtain ⟨D, hD⟩ := hs ((X j : P n) • liftLie h (pderiv i))
  have hDX : aeval F (D (X i)) = X j := by
    rw [← liftLie_apply_F h, hD, Derivation.smul_apply, liftLie_apply_F h, pderiv_X_self,
      map_one, smul_eq_mul, mul_one]
  have he (p : P n) : aeval u (aeval F p) = aeval v (aeval F p) := by
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun f : Fin n → ℂ => aeval f p) (funext huv)
  exact hneq (by simpa only [hDX, aeval_X] using he (D (X i)))

-- The determinant-one normalization of Alpöge's map, as in Formal Conjectures:
-- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/JacobianConjecture.lean
def keller : Fin 3 → P 3 :=
  let x := X (R := ℂ) (0 : Fin 3)
  let y := X (R := ℂ) (1 : Fin 3)
  let z := X (R := ℂ) (2 : Fin 3)
  let t := 1 + C 2 * x * y
  let s := C 2 + C 3 * (x * y)
  ![t ^ 3 * z + C 4 * y ^ 2 * t * s,
    y + C 3 * x * t ^ 2 * z + C 12 * x * y ^ 2 * s,
    -x + C 3 * x ^ 2 * y + x ^ 3 * z]

theorem keller_det : (jac keller).det = 1 := by
  simp only [jac, keller, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add,
    map_neg, pderiv_mul, pderiv_pow, pderiv_one, pderiv_C, pderiv_X, Pi.single_apply,
    Fin.isValue, Fin.reduceEq, if_true, if_false]
  norm_num only [map_ofNat, Nat.cast_ofNat, Nat.reduceSub, mul_zero, zero_mul, one_mul, mul_one,
    add_zero, zero_add, neg_zero, pow_one]
  ring

def point₁ : Fin 3 → ℂ := ![1, 0, 1]
def point₂ : Fin 3 → ℂ := ![0, 3, -71]

theorem keller_points (i : Fin 3) : aeval point₁ (keller i) = aeval point₂ (keller i) := by
  fin_cases i <;> norm_num [keller, point₁, point₂, Matrix.cons_val_two]

theorem point_ne : point₁ 0 ≠ point₂ 0 := by
  norm_num [point₁, point₂]

end

end Mo366436

-- mo-366436, credit: @apullin
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366436.main) := by
  intro h
  have hj : IsUnit (Mo366436.jac Mo366436.keller).det := by
    rw [Mo366436.keller_det]
    exact isUnit_one
  have hb := h 3 (Mo366436.liftLie hj) (Mo366436.liftLie_ne_zero hj 0)
  exact Mo366436.liftLie_not_surjective hj Mo366436.keller_points 0 0 Mo366436.point_ne hb.2
