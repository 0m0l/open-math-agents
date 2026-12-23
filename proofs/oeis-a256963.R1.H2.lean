import OMAReductions.R_oeis_a256963_R1

open Filter Finset

private theorem boundary (F : ℕ → ℝ) (C : ℝ) (b : ∀ i, |F i| ≤ C*((i:ℝ)+1)) :
    Tendsto (fun n : ℕ => (F n - F 0)/(n:ℝ)^2) atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have van : Tendsto (fun n : ℕ => (3*C)/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ van
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have pn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b0 := b 0
  norm_num at b0
  have cp := (abs_nonneg _).trans b0
  simp only [Function.comp_apply,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  have l := (abs_sub _ _).trans (add_le_add (b n) b0)
  rw [sq,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left pn cp])) (by linarith)

theorem OMA.solution : OMA.R_oeis_a256963_R1.H2 := by
  intro g s w bd pm recu base step tests
  have wb (k i : ℕ) : |w k i| ≤ 1 := by
    induction k generalizing i with
    | zero => rw [base,abs_one]
    | succ k ih =>
      rw [step,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h := abs_sub (s (i+2*k)*w k i) (w k (i+1))
      rw [abs_mul,pm,one_mul] at h
      linarith [ih i,ih (i+1)]
  intro k
  induction k with
  | zero =>
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [base,(show (n:ℝ) ≠ 0 by positivity)]
    · simp [base]
  | succ k ih =>
    obtain ⟨cross,bias⟩ := tests k
    constructor
    · have edge : Tendsto (fun n : ℕ => ((w k n)^2 - (w k 0)^2)/(n:ℝ)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_abs_tendsto_zero]
        have v : Tendsto (fun n : ℕ => 2/(n:ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ v
        apply Eventually.of_forall
        intro n
        simp only [Function.comp_apply,abs_div,Nat.abs_cast]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h (i : ℕ) : w k i ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (wb k i) 2
          simpa using this
        rw [abs_le]
        constructor <;> nlinarith [h n,h 0,sq_nonneg (w k n),sq_nonneg (w k 0)]
      have limit := ((ih.1.const_mul 2).add (edge.sub (cross.const_mul 2))).div_const 4
      rw [show (2*((1/2:ℝ)^k)+(0-2*0))/4 = (1/2:ℝ)^(k+1) by rw [pow_succ]; ring] at limit
      apply limit.congr'
      apply Eventually.of_forall
      intro n
      have eq : 4 * (∑ i ∈ range n, w (k+1) i ^ 2) =
          2 * (∑ i ∈ range n, w k i ^ 2) +
          ((w k n)^2 - (w k 0)^2 -
          2 * (∑ i ∈ range n, s (i+2*k)*w k i*w k (i+1))) := by
        rw [← sum_range_sub (fun j => (w k j)^2) n]
        simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have sq : (s (i+2*k))^2 = 1 := by rw [← sq_abs,pm,one_pow]
        rw [step]
        linear_combination (w k i)^2 * sq
      simp only [← mul_div_assoc,← sub_div,← add_div]
      rw [← eq]
      ring
    · let F := fun i => w k i * g (i+2*k+1)
      have bound (i : ℕ) : |F i| ≤ (20*(2*(k:ℝ)+2))*((i:ℝ)+1) := by
        unfold F
        rw [abs_mul]
        apply (mul_le_of_le_one_left (abs_nonneg _) (wb k i)).trans
        apply (bd _).trans
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) k)]
      have limit := ih.2.add (((boundary F _ bound).add bias).div_const 2)
      norm_num only [zero_add,zero_div] at limit
      apply limit.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have eq : 2 * (∑ i ∈ range n, (g i - w (k+1) i*g (i+2*(k+1)))) =
          2 * (∑ i ∈ range n, (g i - w k i*g (i+2*k))) +
          (F n - F 0 + ∑ i ∈ range n, s (i+2*k)*w k i*(3*((i+2*k:ℕ):ℝ)+14)) := by
        rw [← sum_range_sub F n]
        simp only [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        unfold F
        rw [step,show i+2*(k+1)=i+2*k+2 by omega,show i+1+2*k+1=i+2*k+2 by omega]
        linear_combination w k i * recu (i+2*k)
      simp only [← add_div]
      have nz : (n:ℝ) ≠ 0 := by positivity
      field_simp
      linarith only [eq]
