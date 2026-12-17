import OMAReductions.R_Erdos410_erdos_410_R3
import Mathlib

-- m = N! with harmonic sum above M: the divisors a/(i+1), i < N, give sigma(a)/a at least H_N.

namespace OMA.P_E410R3H2

open ArithmeticFunction Filter

theorem h2 : OMA.R_Erdos410_erdos_410_R3.H2 := by
  intro M
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (M : ℚ) ≤ harmonic N := by
    refine ⟨⌈Real.exp M⌉₊, ?_⟩
    have h1 := log_add_one_le_harmonic ⌈Real.exp M⌉₊
    have h2 : (M : ℝ) ≤ Real.log ((⌈Real.exp M⌉₊ + 1 : ℕ) : ℝ) := by
      calc (M : ℝ) = Real.log (Real.exp M) := (Real.log_exp _).symm
        _ ≤ Real.log ((⌈Real.exp M⌉₊ + 1 : ℕ) : ℝ) := by
          apply Real.log_le_log (Real.exp_pos _)
          push_cast
          linarith [Nat.le_ceil (Real.exp M)]
    exact_mod_cast h2.trans h1
  refine ⟨N.factorial, Nat.factorial_pos N, fun a ha hdvd => ?_⟩
  have hd : ∀ i ∈ Finset.range N, (i + 1) ∣ a := fun i hi =>
    (Nat.dvd_factorial (Nat.succ_pos i) (Finset.mem_range.mp hi)).trans hdvd
  have hinj : Set.InjOn (fun i => a / (i + 1)) (Finset.range N) := by
    intro i hi j hj hij
    simp only at hij
    have e1 := Nat.div_div_self (hd i hi) ha.ne'
    have e2 := Nat.div_div_self (hd j hj) ha.ne'
    have : i + 1 = j + 1 := by rw [← e1, ← e2, hij]
    omega
  have hsub : (Finset.range N).image (fun i => a / (i + 1)) ⊆ a.divisors := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd i hi), ha.ne'⟩
  have hle : ∑ i ∈ Finset.range N, a / (i + 1) ≤ sigma 1 a := by
    rw [sigma_one_apply]
    calc ∑ i ∈ Finset.range N, a / (i + 1)
        = ∑ x ∈ (Finset.range N).image (fun i => a / (i + 1)), x :=
          (Finset.sum_image (f := fun x => x) hinj).symm
      _ ≤ ∑ x ∈ a.divisors, x := Finset.sum_le_sum_of_subset hsub
  have hq : ((∑ i ∈ Finset.range N, a / (i + 1) : ℕ) : ℚ) = a * harmonic N := by
    simp only [harmonic, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_div (hd i hi) (by positivity), div_eq_mul_inv]
  have hfin : (M * a : ℚ) ≤ (sigma 1 a : ℚ) := by
    calc (M * a : ℚ) ≤ harmonic N * a := by gcongr
      _ = ((∑ i ∈ Finset.range N, a / (i + 1) : ℕ) : ℚ) := by rw [hq]; ring
      _ ≤ (sigma 1 a : ℚ) := by exact_mod_cast hle
  exact_mod_cast hfin

end OMA.P_E410R3H2

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R3.H2 := OMA.P_E410R3H2.h2
