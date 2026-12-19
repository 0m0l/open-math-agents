import OMAStatements.S_mo_14729
import Mathlib
open OMA.S_mo_14729 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_14729.main := by
  intro n π j k _ hj hk hl C
  set A := E π j k; set L := lam π j k; set s := C * L
  have hAA : A * A = L • A := by
    ext a b
    have h1 : ∀ x, A a x * A x b =
        (((if x = k then 1 else 0) - if x = Fin.last n then 1 else 0) *
         ((if x = j then 1 else 0) - π j / π (Fin.last n) * if x = Fin.last n then 1 else 0)) *
        A a b := fun x => by simp only [A, E]; ring
    simp only [mul_apply, h1, ← sum_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp [L, lam, sub_mul, mul_sub, sum_sub_distrib, hk, hj, eq_comm]
    ring
  have hp : ∀ m, (C • A) ^ (m + 1) = (s ^ (m + 1) / L) • A := by
    intro m; induction m with
    | zero => simp [s, mul_div_cancel_right₀ C hl]
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hAA, smul_smul]; congr 1
      simp only [s, pow_succ]; field_simp
  have hS : Summable fun m : ℕ => (m.factorial : ℝ)⁻¹ * s ^ m :=
    (Real.summable_pow_div_factorial s).congr fun m => by rw [div_eq_inv_mul]
  have he : Real.exp s - 1 = ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * s ^ (m + 1) := by
    have := hS.tsum_eq_zero_add
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    simp only [smul_eq_mul] at this ⊢
    linarith [show ((0 : ℕ).factorial : ℝ)⁻¹ * s ^ 0 = 1 by simp]
  have hT : Summable fun m : ℕ => (((m + 1).factorial : ℝ)⁻¹ * s ^ (m + 1)) / L :=
    (hS.comp_injective Nat.succ_injective).div_const L
  have hA : Summable fun m : ℕ => (m.factorial : ℝ)⁻¹ • (C • A) ^ m :=
    (summable_nat_add_iff 1).1 ((hT.smul_const A).congr fun m => by rw [hp, smul_smul, mul_div_assoc])
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only; rw [hA.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, hp, smul_smul, ← mul_div_assoc]
  rw [hT.tsum_smul_const, tsum_div_const, ← he]
