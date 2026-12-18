import OMAStatements.S_mo_212523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212523.main := by
  intro nMax φ U Y a b P hU0 hY0 hUm hYm hneg
  have key : ∀ (F : ℤ → ℂ) (N : ℕ), ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F m
      = F 0 + ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), (F m + F (-m)) := by
    intro F N
    induction N with
    | zero =>
      first
        | simp
        | (rw [Finset.Icc_eq_empty (by norm_num : ¬ ((1 : ℤ) ≤ ((0 : ℕ) : ℤ)))]; simp)
    | succ k ih =>
      have e1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
          = insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      have e2 : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ)
          = insert ((k : ℤ) + 1) (Finset.Icc (1 : ℤ) (k : ℤ)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      have n1 : (-((k : ℤ) + 1)) ∉ insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have n2 : ((k : ℤ) + 1) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      have n3 : ((k : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (k : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [e1, e2, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, ih]
      ring
  have alg : ∀ (A B p c s : ℝ),
      ((A : ℂ) - Complex.I * (B : ℂ)) / 2 * ((p : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I))
      + (starRingEnd ℂ) (((A : ℂ) - Complex.I * (B : ℂ)) / 2 * ((p : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)))
      = (((A * c + B * s) * p : ℝ) : ℂ) := by
    intro A B p c s
    first
      | (simp only [map_mul, map_div₀, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
         push_cast
         linear_combination (-((p : ℂ) * (B : ℂ) * (s : ℂ))) * Complex.I_sq)
      | (simp only [map_mul, map_div₀, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
         push_cast
         linear_combination (-((p : ℂ) * (B : ℂ) * (s : ℂ))) * Complex.I_sq)
      | (simp
         linear_combination (-((p : ℂ) * (B : ℂ) * (s : ℂ))) * Complex.I_sq)
  apply Finset.sum_congr rfl
  intro n hn
  rw [key]
  have h0 : U n 0 * Y n 0 = (((a n 0 * P n 0 : ℝ)) : ℂ) := by
    rw [hU0, hY0, Complex.ofReal_mul]
  have hm : ∀ m ∈ Finset.Icc (1 : ℤ) (n : ℤ), U n m * Y n m + U n (-m) * Y n (-m)
      = (((a n m * Real.cos ((m : ℝ) * φ) + b n m * Real.sin ((m : ℝ) * φ)) * P n m : ℝ) : ℂ) := by
    intro m hm
    have h1 : (0 : ℤ) < m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [hneg n m h1, hUm n m h1, hYm n m h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact alg (a n m) (b n m) (P n m) (Real.cos ((m : ℝ) * φ)) (Real.sin ((m : ℝ) * φ))
  rw [h0, Finset.sum_congr rfl hm]
