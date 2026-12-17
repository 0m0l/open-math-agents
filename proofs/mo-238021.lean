import OMAStatements.S_mo_238021
import Mathlib

namespace OMA.S_mo_238021.Proof

open OMA.S_mo_238021 Matrix
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ}

def c0 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma c0_conj : conj c0 = c0 := by simp [c0]

lemma c0_sq : c0 * c0 = 1 / 2 := by
  unfold c0
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

def A0 (n : ℕ) : Matrix (DoubleIndex n) (DoubleIndex n) ℂ
  | Sum.inl i, Sum.inl j => if i = j then c0 else 0
  | Sum.inl i, Sum.inr j => if i = j then c0 * Complex.I else 0
  | Sum.inr i, Sum.inl j => if i = j then c0 else 0
  | Sum.inr i, Sum.inr j => if i = j then -(c0 * Complex.I) else 0

lemma sum_ite (a b : ℂ) (i j : Fin n) :
    (∑ x, star (if x = i then a else 0) * if x = j then b else 0) =
      if i = j then star a * b else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro x _ hx; simp [hx]
  · simp

lemma A0_frame : IsDiagonalFrame (A0 n) := by
  refine ⟨?_, ?_⟩
  · ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply, A0,
        Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, sum_ite] <;>
      split_ifs <;>
      simp only [Complex.star_def, map_mul, map_neg, c0_conj, Complex.conj_I, add_zero] <;>
      first
        | linear_combination (2 : ℂ) * c0_sq
        | linear_combination (2 : ℂ) * c0_sq - 2 * c0 * c0 * Complex.I_sq
        | ring
  · intro i j
    rcases j with j | j <;> simp only [A0] <;> split_ifs <;> simp [c0_conj]

lemma det_unit {m : Type} [Fintype m] [DecidableEq m] (U : Matrix m m ℂ) (h : Uᴴ * U = 1) :
    conj U.det * U.det = 1 := by
  have := congrArg Matrix.det h
  rwa [det_mul, det_conjTranspose, det_one] at this

lemma det_sq_eq {A B : Matrix (DoubleIndex n) (DoubleIndex n) ℂ}
    (hA : IsDiagonalFrame A) (hB : IsDiagonalFrame B) : A.det ^ 2 = B.det ^ 2 := by
  set O := Bᴴ * A with hO
  have hBB : B * Bᴴ = 1 := mul_eq_one_comm.1 hB.1
  have hBO : B * O = A := by rw [hO, ← Matrix.mul_assoc, hBB, Matrix.one_mul]
  have hreal : O.map (starRingEnd ℂ) = O := by
    ext k l
    simp only [Matrix.map_apply, hO, Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply,
      hA.2, hB.2, map_add, map_sum, map_mul, RCLike.star_def, Complex.conj_conj]
    rw [add_comm]
  have hdr : conj O.det = O.det := by
    calc conj O.det = (O.map (starRingEnd ℂ)).det := RingHom.map_det _ _
      _ = O.det := by rw [hreal]
  have hOO : Oᴴ * O = 1 := by
    rw [hO, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc B, hBB, Matrix.one_mul, hA.1]
  have h1 := det_unit O hOO
  rw [hdr] at h1
  rw [← hBO, det_mul, mul_pow, sq O.det, h1, mul_one]

end

end OMA.S_mo_238021.Proof

open OMA.S_mo_238021 OMA.S_mo_238021.Proof Matrix in
open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n M _ E
  refine ⟨⟨A0 n, A0_frame⟩, ?_, ?_⟩
  · intro i j x hx
    unfold doubledTransition
    rw [det_fromBlocks_zero₂₁,
      show ((E.transition i j x).map (starRingEnd ℂ)).det = conj (E.transition i j x).det from
        (RingHom.map_det _ _).symm, mul_comm]
    exact det_unit _ (E.unitary_transition i j x hx)
  · set z := (A0 n).det ^ 2
    have hn : ‖(A0 n).det‖ = 1 := by
      have h := det_unit _ (A0_frame (n := n)).1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      have h' : ‖(A0 n).det‖ ^ 2 = 1 := by exact_mod_cast h
      have := norm_nonneg (A0 n).det
      nlinarith
    have hz : ‖z‖ = 1 := by simp [z, hn]
    refine ⟨ContinuousMap.const M (Complex.arg z), fun i x _ A hA => ?_⟩
    rw [ContinuousMap.const_apply, Circle.coe_exp, det_sq_eq hA A0_frame]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this
