import OMAStatements.S_arxiv_2509_03065
import Mathlib

namespace OMA.P_arxiv_2509_03065

open ProbabilityTheory MeasureTheory

noncomputable def w (n : ℕ) : ℝ := Real.exp (-1) / (n.factorial : ℝ)

noncomputable def D : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, x => D k x * (x - k)

lemma D_eq (k n : ℕ) : D k (n : ℝ) = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [D, ih, Nat.descFactorial_succ]
    by_cases h : n < k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · rw [not_lt] at h
      rw [Nat.cast_mul, Nat.cast_sub h]; ring

lemma hasSum_w : HasSum w 1 := by
  have h := hasSum_one_poissonMeasure 1
  convert h using 1
  funext n
  simp [w]

lemma hasSum_desc (k : ℕ) : HasSum (fun n => w n * (n.descFactorial k : ℝ)) 1 := by
  have key : ∀ n : ℕ, w (n + k) * ((n + k).descFactorial k : ℝ) = w n := by
    intro n
    have hf := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at hf
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hf' : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k).factorial : ℝ) := by
      exact_mod_cast hf
    have hpos2 : (0 : ℝ) < ((n + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp only [w]
    rw [← hf']
    field_simp
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, w i * (i.descFactorial k : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp
  rw [h0, sub_zero]
  show HasSum (fun n => w (n + k) * ((n + k).descFactorial k : ℝ)) 1
  have e : (fun n => w (n + k) * ((n + k).descFactorial k : ℝ)) = w := by
    funext n
    exact key n
  rw [e]
  exact hasSum_w

lemma hasSum_D (k : ℕ) : HasSum (fun n : ℕ => w n * D k (n : ℝ)) 1 := by
  simpa [D_eq] using hasSum_desc k

lemma hasSum_comb (m : ℕ) (b : ℕ → ℝ) :
    HasSum (fun n : ℕ => w n * ∑ i ∈ Finset.range m, b i * D i (n : ℝ))
      (∑ i ∈ Finset.range m, b i) := by
  have h : HasSum (fun n : ℕ => ∑ i ∈ Finset.range m, b i * (w n * D i (n : ℝ)))
      (∑ i ∈ Finset.range m, b i * 1) :=
    hasSum_sum (fun i _ => (hasSum_D i).mul_left (b i))
  simp only [mul_one] at h
  convert h using 1
  funext n
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma integral_eq (f : ℕ → ℝ) :
    ∫ n, f n ∂(poissonMeasure 1) = ∑' n, w n * f n := by
  rw [integral_poissonMeasure]
  congr 1
  funext n
  simp [w, smul_eq_mul]

noncomputable def P (a : ℝ) (n : ℕ) : ℝ := ((n : ℝ) - 1) + a * (((n : ℝ) - 1) ^ 2 - n)

noncomputable def b2 (a : ℝ) : ℕ → ℝ := fun i =>
  match i with
  | 0 => a ^ 2 - 2 * a + 1
  | 1 => 2 * a - 1
  | 2 => 1 - 2 * a
  | 3 => 2 * a
  | 4 => a ^ 2
  | _ => 0

noncomputable def b3 (a : ℝ) : ℕ → ℝ := fun i =>
  match i with
  | 0 => a ^ 3 - 3 * a ^ 2 + 3 * a - 1
  | 1 => -2 * a ^ 3 + 3 * a ^ 2 - 3 * a + 1
  | 2 => a ^ 3
  | 3 => 3 * a + 1
  | 4 => 5 * a ^ 3 + 9 * a ^ 2 + 3 * a
  | 5 => 6 * a ^ 3 + 3 * a ^ 2
  | 6 => a ^ 3
  | _ => 0

noncomputable def b4 (a : ℝ) : ℕ → ℝ := fun i =>
  match i with
  | 0 => a ^ 4 - 4 * a ^ 3 + 6 * a ^ 2 - 4 * a + 1
  | 1 => 4 * a ^ 3 - 6 * a ^ 2 + 4 * a - 1
  | 2 => -4 * a ^ 3 + 6 * a ^ 2 - 4 * a + 1
  | 3 => 4 * a ^ 3 + 8 * a + 2
  | 4 => 26 * a ^ 4 + 60 * a ^ 3 + 54 * a ^ 2 + 16 * a + 1
  | 5 => 96 * a ^ 4 + 116 * a ^ 3 + 42 * a ^ 2 + 4 * a
  | 6 => 72 * a ^ 4 + 44 * a ^ 3 + 6 * a ^ 2
  | 7 => 16 * a ^ 4 + 4 * a ^ 3
  | 8 => a ^ 4
  | _ => 0

lemma EP2 (a : ℝ) : ∑' n, w n * P a n ^ 2 = 1 + 2 * a ^ 2 := by
  have h := hasSum_comb 5 (b2 a)
  have e : (fun n : ℕ => w n * P a n ^ 2) =
      (fun n : ℕ => w n * ∑ i ∈ Finset.range 5, b2 a i * D i (n : ℝ)) := by
    funext n
    congr 1
    simp [Finset.sum_range_succ, b2, D, P]
    ring
  rw [e, h.tsum_eq]
  simp [Finset.sum_range_succ, b2]
  ring

lemma EP3 (a : ℝ) : ∑' n, w n * P a n ^ 3 = 12 * a ^ 3 + 12 * a ^ 2 + 6 * a + 1 := by
  have h := hasSum_comb 7 (b3 a)
  have e : (fun n : ℕ => w n * P a n ^ 3) =
      (fun n : ℕ => w n * ∑ i ∈ Finset.range 7, b3 a i * D i (n : ℝ)) := by
    funext n
    congr 1
    simp [Finset.sum_range_succ, b3, D, P]
    ring
  rw [e, h.tsum_eq]
  simp [Finset.sum_range_succ, b3]
  ring

lemma EP4 (a : ℝ) : ∑' n, w n * P a n ^ 4 =
    4 * (53 * a ^ 4 + 56 * a ^ 3 + 27 * a ^ 2 + 6 * a + 1) := by
  have h := hasSum_comb 9 (b4 a)
  have e : (fun n : ℕ => w n * P a n ^ 4) =
      (fun n : ℕ => w n * ∑ i ∈ Finset.range 9, b4 a i * D i (n : ℝ)) := by
    funext n
    congr 1
    simp [Finset.sum_range_succ, b4, D, P]
    ring
  rw [e, h.tsum_eq]
  simp [Finset.sum_range_succ, b4]
  ring

lemma intS (a : ℝ) (k : ℕ) :
    ∫ n, OMA.S_arxiv_2509_03065.S a n ^ k ∂(poissonMeasure 1) =
      ((Real.sqrt (1 + 2 * a ^ 2))⁻¹) ^ k * ∑' n, w n * P a n ^ k := by
  have e : (fun n : ℕ => OMA.S_arxiv_2509_03065.S a n ^ k) =
      (fun n : ℕ => ((Real.sqrt (1 + 2 * a ^ 2))⁻¹) ^ k * P a n ^ k) := by
    funext n
    simp only [OMA.S_arxiv_2509_03065.S, P, mul_pow]
  rw [e, integral_const_mul, integral_eq]

theorem solution_main : type_of% @OMA.S_arxiv_2509_03065.main := by
  have hcont : Continuous (fun a : ℝ => 200 * a ^ 4 + 224 * a ^ 3 + 96 * a ^ 2 + 24 * a + 1) := by
    fun_prop
  have hivt := intermediate_value_Icc (show (-1/10 : ℝ) ≤ 0 by norm_num) hcont.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc
      ((fun a : ℝ => 200 * a ^ 4 + 224 * a ^ 3 + 96 * a ^ 2 + 24 * a + 1) (-1/10))
      ((fun a : ℝ => 200 * a ^ 4 + 224 * a ^ 3 + 96 * a ^ 2 + 24 * a + 1) 0) := by
    constructor <;> norm_num
  obtain ⟨a, ⟨ha1, ha2⟩, hroot⟩ := hivt hmem
  simp only at hroot
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [intS, EP2]
    have hq : (0 : ℝ) < 1 + 2 * a ^ 2 := by positivity
    rw [inv_pow, Real.sq_sqrt hq.le]
    field_simp
  · rw [intS, EP4]
    have hq : (0 : ℝ) < 1 + 2 * a ^ 2 := by positivity
    have h4 : ((Real.sqrt (1 + 2 * a ^ 2))⁻¹) ^ 4 = ((1 + 2 * a ^ 2) ^ 2)⁻¹ := by
      rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq.le]
    rw [h4]
    field_simp
    nlinarith [hroot]
  · rw [intS, EP3]
    have hq : (0 : ℝ) < 1 + 2 * a ^ 2 := by positivity
    have hs : (0 : ℝ) < Real.sqrt (1 + 2 * a ^ 2) := Real.sqrt_pos.mpr hq
    apply mul_ne_zero
    · positivity
    · nlinarith [sq_nonneg a, mul_nonneg (neg_nonneg.mpr ha2) (sq_nonneg a)]

end OMA.P_arxiv_2509_03065

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03065.main :=
  OMA.P_arxiv_2509_03065.solution_main
