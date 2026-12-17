import OMAStatements.S_mo_444831
import Mathlib
namespace OMA.P444831

open Finset

theorem eval_approx {ι : Type} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℝ) :
    (OMA.S_mo_444831.approx s a r N).eval (x : ℂ) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        ∑ k ∈ range N, (Complex.log (r i : ℂ) * x) ^ k / k.factorial := by
  unfold OMA.S_mo_444831.approx OMA.S_mo_444831.term
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

theorem rpow_split {ι : Type} (s : Finset ι) (a r : ι → ℝ) (x : ℝ) :
    (∑ i ∈ s, a i * r i ^ x) =
      (∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (Complex.log (r i : ℂ) * x)).re) +
        if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Real.rpow_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hi.2)]
  · simp only [not_not]
    split_ifs with hx
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hx, Real.rpow_zero, mul_one]
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2, Real.zero_rpow hx, mul_zero]

end OMA.P444831

open Finset OMA.P444831 in
theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  set L : ι → ℂ := fun i => Complex.log (r i : ℂ) with hL
  set B : ℝ := ∑ i ∈ s, ‖L i‖ * R with hB
  set A : ℝ := ∑ i ∈ s, |a i| with hA
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) hR)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hδ : 0 < ε / (2 * (A + 1)) := by positivity
  obtain ⟨N, hN1, hN2⟩ := (((FloorSemiring.tendsto_pow_div_factorial_atTop B).eventually
    (gt_mem_nhds hδ)).and (Filter.eventually_ge_atTop ⌈2 * B⌉₊)).exists
  refine ⟨N, fun x hx => ?_⟩
  rw [rpow_split, eval_approx, add_sub_add_right_eq_sub]
  have hzB : ∀ i ∈ s, ‖L i * x‖ ≤ B := by
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖L i‖ * |x| ≤ ‖L i‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ ≤ B := Finset.single_le_sum (f := fun i => ‖L i‖ * R)
          (fun j _ => mul_nonneg (norm_nonneg _) hR) hi
  have hterm : ∀ i ∈ s, ‖Complex.exp (L i * x) - ∑ k ∈ range N, (L i * x) ^ k / k.factorial‖ ≤
      B ^ N / N.factorial * 2 := by
    intro i hi
    have hz := hzB i hi
    have hN : (2 * B) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
    have hcond : ‖L i * x‖ / (N.succ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    calc _ ≤ ‖L i * x‖ ^ N / N.factorial * 2 := Complex.exp_bound' hcond
      _ ≤ B ^ N / N.factorial * 2 := by
        gcongr
  have hre : ((∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (L i * x)).re) -
      ((∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        ∑ k ∈ range N, (L i * x) ^ k / k.factorial)).re) =
      (∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        (Complex.exp (L i * x) - ∑ k ∈ range N, (L i * x) ^ k / k.factorial)).re := by
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, mul_sub]
  rw [hre]
  calc |(∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        (Complex.exp (L i * x) - ∑ k ∈ range N, (L i * x) ^ k / k.factorial)).re|
      ≤ ‖∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        (Complex.exp (L i * x) - ∑ k ∈ range N, (L i * x) ^ k / k.factorial)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖(a i : ℂ) *
        (Complex.exp (L i * x) - ∑ k ∈ range N, (L i * x) ^ k / k.factorial)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| * (B ^ N / N.factorial * 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hterm i (Finset.mem_of_mem_filter i hi)) (abs_nonneg _)
    _ ≤ ∑ i ∈ s, |a i| * (B ^ N / N.factorial * 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (abs_nonneg _) (by positivity))
    _ = A * (B ^ N / N.factorial * 2) := by rw [hA, Finset.sum_mul]
    _ ≤ (A + 1) * (B ^ N / N.factorial * 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (A + 1) * (ε / (2 * (A + 1)) * 2) := by
        apply mul_lt_mul_of_pos_left _ (by linarith)
        linarith
    _ = ε := by field_simp
