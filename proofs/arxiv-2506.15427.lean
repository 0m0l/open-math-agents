import OMAStatements.S_arxiv_2506_15427

open OMA.S_arxiv_2506_15427
open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_15427.main := by
  classical
  intro n f a
  apply PowerSeries.ext
  intro d
  simp only [period, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_comm f, add_pow]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := by
    simpa [Nat.lt_succ_iff] using (Finset.mem_range.mp hi)
  let A := AddMonoidAlgebra ℂ (Fin n → ℤ)
  have hc : (algebraMap ℂ A a) ^ i * f ^ (d - i) * (d.choose i : A) =
      (a ^ i * (d.choose i : ℂ)) • f ^ (d - i) := by
    rw [Algebra.smul_def, map_mul, map_pow, map_natCast]
    ring
  rw [hc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hf : (d.choose i : ℂ) * (i.factorial : ℂ) * ((d-i).factorial : ℂ) =
      (d.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((d-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d-i)
  have h3 : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp
  rw [← hf]
  ring
