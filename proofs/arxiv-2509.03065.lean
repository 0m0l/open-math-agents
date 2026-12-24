import OMAStatements.S_arxiv_2509_03065
import Mathlib

-- Proposition thm:counterexample of arXiv:2509.03065. For N ~ Po(1) every falling factorial
-- q_j(N) = N (N-1) ... (N-j+1) has mean 1 (shift the series of e). Writing (U + αV)^k in the
-- falling factorial basis gives E[(U+αV)^2] = 1 + 2α², E[(U+αV)^3] = 1 + 6α + 12α² + 12α³ and
-- E[(U+αV)^4] = 4 + 24α + 108α² + 224α³ + 212α⁴. E[S^4] = 3 is 200α⁴ + 224α³ + 96α² + 24α + 1 = 0,
-- which has a root in [-0.06, -0.05] by the intermediate value theorem; there the cubic is positive.

namespace OMA.Proof_arxiv_2509_03065

open ProbabilityTheory OMA.S_arxiv_2509_03065 Finset

/-- The falling factorial `x (x - 1) ⋯ (x - j + 1)`. -/
noncomputable def q : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, x => x * q j (x - 1)

lemma shift {g : ℝ → ℝ} {a : ℝ}
    (h : HasSum (fun m : ℕ => g ((m : ℝ) + 1) / (Nat.factorial m : ℝ)) a) :
    HasSum (fun n : ℕ => (n : ℝ) * g n / (Nat.factorial n : ℝ)) a := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  have e : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * g ((m + 1 : ℕ) : ℝ) / (Nat.factorial (m + 1) : ℝ)) =
      fun m : ℕ => g ((m : ℝ) + 1) / (Nat.factorial m : ℝ) := by
    funext m
    rw [Nat.factorial_succ]
    push_cast
    have : (Nat.factorial m : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  exact h

lemma hq : ∀ j, HasSum (fun n : ℕ => q j n / (Nat.factorial n : ℝ)) (Real.exp 1) := by
  intro j
  induction j with
  | zero =>
    have := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    simpa [q, Real.exp_eq_exp_ℝ] using this
  | succ j ih =>
    have := shift (g := fun x => q j (x - 1)) (by simpa using ih)
    simpa [q] using this

lemma moment (c : Fin 9 → ℝ) (f : ℕ → ℝ) (hf : ∀ n : ℕ, f n = ∑ i, c i * q i n) (C : ℝ) :
    ∫ n, C * f n ∂(poissonMeasure 1) = C * ∑ i, c i := by
  rw [integral_poissonMeasure]
  have h := hasSum_sum (s := (univ : Finset (Fin 9))) (fun i _ => (hq i).mul_left (c i))
  have h2 := h.mul_left (Real.exp (-1) * C)
  have hv : Real.exp (-1) * C * ∑ i, c i * Real.exp 1 = C * ∑ i, c i := by
    rw [← Finset.sum_mul]
    have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    linear_combination (C * ∑ i, c i) * this
  rw [← hv]
  refine HasSum.tsum_eq (h2.congr_fun fun n => ?_)
  rw [smul_eq_mul, hf n, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [NNReal.coe_one, one_pow]
  ring

theorem main_proof : ∃ α : ℝ,
    ∫ n, S α n ^ 2 ∂(poissonMeasure 1) = 1 ∧
    ∫ n, S α n ^ 4 ∂(poissonMeasure 1) = 3 ∧
    ∫ n, S α n ^ 3 ∂(poissonMeasure 1) ≠ 0 := by
  set f : ℝ → ℝ := fun a => 200 * a ^ 4 + 224 * a ^ 3 + 96 * a ^ 2 + 24 * a + 1
  have hc : ContinuousOn f (Set.Icc (-0.06) (-0.05)) := by fun_prop
  obtain ⟨α, ⟨hα1, hα2⟩, hfα⟩ : (0 : ℝ) ∈ f '' Set.Icc (-0.06) (-0.05) :=
    intermediate_value_Icc (by norm_num) hc ⟨by norm_num [f], by norm_num [f]⟩
  have hpos : (0 : ℝ) < 1 + 2 * α ^ 2 := by positivity
  set c := (Real.sqrt (1 + 2 * α ^ 2))⁻¹ with hcdef
  have hc2 : c ^ 2 = (1 + 2 * α ^ 2)⁻¹ := by
    rw [hcdef, inv_pow, Real.sq_sqrt hpos.le]
  refine ⟨α, ?_, ?_, ?_⟩
  · have e : (fun n => S α n ^ 2) = fun n : ℕ => c ^ 2 * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) ^ 2 := by
      funext n; simp only [S]; ring
    rw [e, moment ![1 - 2 * α + α ^ 2, -1 + 2 * α, 1 - 2 * α, 2 * α, α ^ 2, 0, 0, 0, 0]]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp
      rw [hc2]; field_simp; ring
    · intro n; simp [Fin.sum_univ_succ, q]; ring
  · have e : (fun n => S α n ^ 4) = fun n : ℕ => (c ^ 2) ^ 2 * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) ^ 4 := by
      funext n; simp only [S]; ring
    rw [e, moment ![1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3 + α ^ 4, -1 + 4 * α - 6 * α ^ 2 + 4 * α ^ 3,
      1 - 4 * α + 6 * α ^ 2 - 4 * α ^ 3, 2 + 8 * α + 4 * α ^ 3,
      1 + 16 * α + 54 * α ^ 2 + 60 * α ^ 3 + 26 * α ^ 4, 4 * α + 42 * α ^ 2 + 116 * α ^ 3 + 96 * α ^ 4,
      6 * α ^ 2 + 44 * α ^ 3 + 72 * α ^ 4, 4 * α ^ 3 + 16 * α ^ 4, α ^ 4]]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp
      rw [hc2]
      have hf0 : 200 * α ^ 4 + 224 * α ^ 3 + 96 * α ^ 2 + 24 * α + 1 = 0 := hfα
      field_simp
      linear_combination hf0
    · intro n; simp [Fin.sum_univ_succ, q]; ring
  · have e : (fun n => S α n ^ 3) = fun n : ℕ => c ^ 3 * (((n : ℝ) - 1) + α * (((n : ℝ) - 1) ^ 2 - n)) ^ 3 := by
      funext n; simp only [S]; ring
    rw [e, moment ![-1 + 3 * α - 3 * α ^ 2 + α ^ 3, 1 - 3 * α + 3 * α ^ 2 - 2 * α ^ 3, α ^ 3,
      1 + 3 * α, 3 * α + 9 * α ^ 2 + 5 * α ^ 3, 3 * α ^ 2 + 6 * α ^ 3, α ^ 3, 0, 0]]
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; simp
      have hc0 : 0 < c := by rw [hcdef]; positivity
      have hcub : 0 < 1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3 := by nlinarith
      refine ⟨hc0.ne', ?_⟩
      have : (-1 + 3 * α - 3 * α ^ 2 + α ^ 3) + (1 - 3 * α + 3 * α ^ 2 - 2 * α ^ 3) + α ^ 3 +
          (1 + 3 * α) + (3 * α + 9 * α ^ 2 + 5 * α ^ 3) + (3 * α ^ 2 + 6 * α ^ 3) + α ^ 3 =
          1 + 6 * α + 12 * α ^ 2 + 12 * α ^ 3 := by ring
      intro h0
      linarith
    · intro n; simp [Fin.sum_univ_succ, q]; ring

end OMA.Proof_arxiv_2509_03065

open OMA.Proof_arxiv_2509_03065 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main := main_proof
