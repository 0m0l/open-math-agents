import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1

open Filter MeasureTheory
open scoped BigOperators Interval

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R3

private theorem integral_cos_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hcoef : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hcoef, integral_cos]
  rw [mul_one, mul_zero, Real.sin_zero, sub_zero, if_neg hk]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    convert Real.sin_int_mul_pi (2 * k) using 2
    push_cast
    ring
  rw [hsin, smul_zero]

/-- Orthogonality leaves exactly the pairs that satisfy the affine linear equation. -/
private theorem orthogonality (N : ℕ) :
    (∫ θ in (0 : ℝ)..1,
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)) =
      ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
        ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
          if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun p _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro p _
  rw [intervalIntegral.integral_finsetSum (fun q _ => by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul]
  have hcast : ((p : ℝ) + 1 - 2 * q) = (((p : ℤ) + 1 - 2 * q : ℤ) : ℝ) := by
    push_cast
    rfl
  have heq : ((p : ℤ) + 1 - 2 * q = 0) ↔ p + 1 = 2 * q := by omega
  rw [hcast, integral_cos_int]
  simp only [heq]
  split <;> simp

/-- Upper side of the classical major arc estimate (expected coefficient about 0.66). -/
def H1 : Prop :=
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ 3 * N / 4

/-- A lower bound for the unweighted count, with both primes at least N/2.
The expected coefficient with this normalization is about 0.66. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (N : ℝ) / 4 <
    (((Finset.Icc N (2 * N)).filter Nat.Prime).filter
      (fun p => Nat.Prime ((p + 1) / 2))).card * Real.log ((N : ℝ) / 2) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1.H2 := by
  intro hmajor hcount
  let F (N : ℕ) (θ : ℝ) :=
    ∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * Real.log q * Real.cos (2 * Real.pi * ((p : ℝ) + 1 - 2 * q) * θ)
  let A (N : ℕ) : Set ℝ :=
    Set.Icc 0 1 ∩ ⋃ b : ℕ, ⋃ a : ℕ,
      ⋃ (_ : 0 < b ∧ (b : ℝ) ≤ Real.log N ^ 2 ∧ a ≤ b ∧ Nat.Coprime a b),
        Set.Icc ((a : ℝ) / b - Real.log N ^ 2 / N) ((a : ℝ) / b + Real.log N ^ 2 / N)
  change ∀ᶠ N : ℕ in atTop, (∫ θ in A N, F N θ) ≤ 3 * N / 4 at hmajor
  change ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 2 < ∫ θ in Set.Icc 0 1 \ A N, F N θ
  unfold H2 at hcount
  filter_upwards [hmajor, hcount, eventually_ge_atTop 3] with N hM hc hN
  have hA : MeasurableSet (A N) := by
    apply measurableSet_Icc.inter
    exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hAsub : A N ⊆ Set.Icc 0 1 := Set.inter_subset_left
  have hcont : Continuous (F N) := by
    unfold F
    fun_prop
  have hint := setIntegral_sdiff (μ := volume) hA hcont.integrableOn_Icc hAsub
  have htotal : (N : ℝ) / 4 < ∫ θ in (0 : ℝ)..1, F N θ := by
    unfold F
    rw [orthogonality]
    apply lt_of_lt_of_le hc
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hpI
    have hpos (q : ℕ) (hq : q ∈ (Finset.Icc 1 N).filter Nat.Prime) :
        0 ≤ if p + 1 = 2 * q then Real.log p * Real.log q else 0 := by
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      split
      · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))
          (Real.log_nonneg (by exact_mod_cast hq1))
      · exact le_rfl
    split
    next hq =>
      let q := (p + 1) / 2
      have he : p + 1 = 2 * q := by
        have ho := hprime.eq_two_or_odd
        dsimp [q]
        omega
      have hm : q ∈ (Finset.Icc 1 N).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), hq⟩
      refine le_trans ?_ (Finset.single_le_sum hpos hm)
      rw [if_pos he, sq]
      have h1 : 1 ≤ (N : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast (show 1 * 2 ≤ N by omega)
      have hl := Real.log_nonneg h1
      have bound (m : ℕ) (h : N ≤ m * 2) : Real.log ((N : ℝ) / 2) ≤ Real.log m :=
        Real.log_le_log (by linarith) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
          (by exact_mod_cast h))
      exact mul_le_mul (bound p (by omega)) (bound q (by omega)) hl (hl.trans (bound p (by omega)))
    next => exact Finset.sum_nonneg hpos
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at htotal
  linarith

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R3
