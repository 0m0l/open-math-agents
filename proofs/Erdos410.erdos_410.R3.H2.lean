import OMAReductions.R_Erdos410_erdos_410_R3

-- Every positive multiple a of N! has sigma a at least a times the harmonic number H_N,
-- since a/k is a divisor of a for each k up to N; and H_N is at least log (N + 1).

namespace OMAHelp_e410
open ArithmeticFunction in
theorem key (N a : ℕ) (ha : 0 < a) (hm : N.factorial ∣ a) :
    (a : ℝ) * (harmonic N : ℝ) ≤ (sigma 1 a : ℝ) := by
  have hk : ∀ k ∈ Finset.range N, (k + 1) ∣ a := fun k hk =>
    (Nat.dvd_factorial (Nat.succ_pos k) (by simp at hk; omega)).trans hm
  have hsub : (Finset.range N).image (fun k => a / (k + 1)) ⊆ a.divisors := by
    intro d hd
    simp only [Finset.mem_image] at hd
    obtain ⟨k, hkN, rfl⟩ := hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hk k hkN), ha.ne'⟩
  have hinj : Set.InjOn (fun k => a / (k + 1)) (Finset.range N : Set ℕ) := by
    intro x hx y hy hxy
    have e1 := Nat.div_div_self (hk x hx) ha.ne'
    have e2 := Nat.div_div_self (hk y hy) ha.ne'
    simp only at hxy
    rw [hxy] at e1
    omega
  have h1 : ∑ k ∈ Finset.range N, a / (k + 1) ≤ sigma 1 a := by
    rw [sigma_one_apply]
    have := Finset.sum_image (f := fun d => d) hinj
    simp only at this
    rw [← this]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : ((∑ k ∈ Finset.range N, a / (k + 1) : ℕ) : ℝ) = (a : ℝ) * (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hkN => ?_
    rw [Nat.cast_div (hk k hkN) (by positivity)]
    push_cast
    ring
  rw [← h2]
  exact_mod_cast h1
end OMAHelp_e410

open ArithmeticFunction in
open OMAHelp_e410 in
theorem OMA.solution : OMA.R_Erdos410_erdos_410_R3.H2 := by
  intro M
  refine ⟨(⌈Real.exp M⌉₊).factorial, Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _), ?_⟩
  intro a ha hm
  have hk := key _ a ha hm
  have hl := log_add_one_le_harmonic ⌈Real.exp M⌉₊
  have he : (M : ℝ) ≤ Real.log ((⌈Real.exp M⌉₊ + 1 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    push_cast
    linarith [Nat.le_ceil (Real.exp M)]
  have : (M : ℝ) * a ≤ sigma 1 a := by
    have ha' : (0 : ℝ) ≤ a := by positivity
    nlinarith
  exact_mod_cast this
