import OMAStatements.S_mo_180959
import Mathlib

open OMA.S_mo_180959

private lemma exp_I_cs_iff (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = 1 ↔ ∃ n : ℤ, x = 2 * Real.pi * (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hmul : (x : ℂ) * Complex.I = ((n : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
      push_cast; linear_combination hn
    have hcx : (x : ℂ) = ((n : ℝ) * (2 * Real.pi) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero hmul
    have hr := congr_arg Complex.re hcx
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat] at hr
    linarith
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_180959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hirzebruch phase ambiguity arithmetic
    intro k p₁ σ
    refine ⟨by field_simp [Real.pi_pos.ne']; ring, fun hp => by unfold csAmb; rw [hp]; ring⟩
  · -- (2) Exact level quantization equivalences
    intro k
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        obtain ⟨n, hn⟩ := (exp_I_cs_iff (csAmb k 1)).mp (h 1)
        unfold csAmb at hn
        have hkn : (k : ℝ) = ((16 * n : ℤ) : ℝ) := by
          have : (k : ℝ) * Real.pi = (16 * (n : ℝ)) * Real.pi := by
            simp only [Int.cast_one, mul_one] at hn; linarith
          push_cast; exact mul_right_cancel₀ Real.pi_pos.ne' this
        exact ⟨n, by exact_mod_cast hkn⟩
      · rintro ⟨q, rfl⟩ σ
        exact (exp_I_cs_iff _).mpr ⟨q * σ, by unfold csAmb; push_cast; ring⟩
    · constructor
      · intro h
        obtain ⟨n, hn⟩ := (exp_I_cs_iff (csAmb k (8 * 1))).mp (h 1)
        unfold csAmb at hn
        have hkn : (k : ℝ) = ((2 * n : ℤ) : ℝ) := by
          have : (k : ℝ) * Real.pi = (2 * (n : ℝ)) * Real.pi := by
            push_cast at hn; linarith
          push_cast; exact mul_right_cancel₀ Real.pi_pos.ne' this
        exact ⟨n, by exact_mod_cast hkn⟩
      · rintro ⟨q, rfl⟩ m
        exact (exp_I_cs_iff _).mpr ⟨q * m, by unfold csAmb; push_cast; ring⟩
    · intro m
      exact (exp_I_cs_iff _).mpr ⟨k * m, by unfold csAmb; push_cast; ring⟩
  · -- (3) Skew-symmetric so(N) trace positivity
    intro N F hskew
    have htr : -(F * F).trace = ∑ i : Fin N, ∑ j : Fin N, (F i j) ^ 2 := by
      rw [Matrix.trace, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hji : F j i = -F i j := by
        simpa [Matrix.transpose_apply] using congr_arg (fun X : Matrix (Fin N) (Fin N) ℝ => X i j) hskew
      rw [hji]; ring
    have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (F i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨htr, by rw [htr]; exact hnn, ?_⟩
    rw [htr]
    constructor
    · intro hz; ext i j
      have hj := Finset.single_le_sum (f := fun j' : Fin N => (F i j') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hi := Finset.single_le_sum (f := fun i' : Fin N => ∑ j' : Fin N, (F i' j') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    · intro h0; subst h0; simp
  · -- (4) Derivative of Tr(A(t)²)
    intro N A t hdiff
    have hsum : HasDerivAt (fun s => ∑ i : Fin N, ∑ j : Fin N, A s i j * A s j i)
        (∑ i : Fin N, ∑ j : Fin N,
          (deriv (fun s => A s i j) t * A t j i + A t i j * deriv (fun s => A s j i) t)) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        (hdiff i j).hasDerivAt.fun_mul (hdiff j i).hasDerivAt
    have hfn : (fun s => ∑ i : Fin N, ∑ j : Fin N, A s i j * A s j i) = fun s => (A s * A s).trace :=
      funext fun s => by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hval : (∑ i : Fin N, ∑ j : Fin N,
          (deriv (fun s => A s i j) t * A t j i + A t i j * deriv (fun s => A s j i) t)) =
        2 * ((Matrix.of fun i j => deriv (fun s => A s i j) t) * A t).trace := by
      simp_rw [Finset.sum_add_distrib]
      have hcomm : (∑ i : Fin N, ∑ j : Fin N, A t i j * deriv (fun s => A s j i) t) =
          ∑ i : Fin N, ∑ j : Fin N, deriv (fun s => A s i j) t * A t j i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; ring
    rwa [hfn, hval] at hsum
