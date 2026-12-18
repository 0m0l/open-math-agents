import OMAReductions.R_Erdos30_erdos_30_R4_H3_R2

/-!
# The semicircle inequality (step H1 of Erdos30.erdos_30.R4.H3.R2)

Each mark gets a sign vector from the M cuts into semicircles; two marks at distance d have
inner product 2|M-d| - M, and the Gram sum is nonnegative. This is the proof given in the
parent reduction file (theorem `semicircle`), restated for the step.
-/

open Finset

private lemma step_dot {M x y : ℕ} (hxy : x ≤ y) (hy : y ≤ M) :
    (∑ i ∈ range M, (if i < x then (1 : ℝ) else -1) *
      (if i < y then (1 : ℝ) else -1)) = M - 2 * ((y : ℝ) - x) := by
  have h (z : ℕ) (hz : z ≤ M) : (∑ i ∈ range M, if i < z then (1 : ℝ) else 0) = z := by
    have he : (range M).filter (fun i => i < z) = range z := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, he]
    simp
  calc
    _ = ∑ i ∈ range M, ((1 : ℝ) - 2 * ((if i < y then (1 : ℝ) else 0) -
        (if i < x then (1 : ℝ) else 0))) := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> first | norm_num1; done | omega
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, h y hy, h x (hxy.trans hy)]
      simp

private lemma cut_dot {M x y : ℕ} (hxy : x ≤ y) (hy : y ≤ 2 * M) :
    let v := fun a i : ℕ => if a ≤ M then (if i < a then (1 : ℝ) else -1)
      else -(if i < a - M then (1 : ℝ) else -1)
    (∑ i ∈ range M, v x i * v y i) = 2 * |(M : ℝ) - ↑(y - x)| - M := by
  dsimp only
  rw [Nat.cast_sub hxy]
  by_cases h : y ≤ M
  · simp only [if_pos h, if_pos (hxy.trans h)]
    have hreal : (y : ℝ) ≤ M := by exact_mod_cast h
    rw [step_dot hxy h, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])]
    ring
  by_cases hx : x ≤ M
  · simp only [if_pos hx, if_neg h, mul_neg, sum_neg_distrib]
    have he : ((y - M : ℕ) : ℝ) = y - (M : ℝ) := Nat.cast_sub (by omega)
    rcases le_total x (y - M) with hl | hl
    · rw [step_dot hl (by omega), abs_of_nonpos (by
        linarith [show (x : ℝ) ≤ ↑(y - M) by exact_mod_cast hl])]
      rw [he]
      ring
    · rw [sum_congr rfl (fun i _ => mul_comm (if i < x then (1 : ℝ) else -1)
        (if i < y - M then (1 : ℝ) else -1)), step_dot hl hx, abs_of_nonneg (by
          linarith [show (↑(y - M) : ℝ) ≤ x by exact_mod_cast hl])]
      rw [he]
      ring
  · simp only [if_neg hx, if_neg h, neg_mul_neg]
    have hl : y ≤ M + x := by omega
    rw [step_dot (Nat.sub_le_sub_right hxy M) (by omega), Nat.cast_sub (by omega : M ≤ y),
      Nat.cast_sub (by omega : M ≤ x), abs_of_nonneg (by
        linarith [show (y : ℝ) ≤ M + (x : ℝ) by exact_mod_cast hl])]
    ring

/-- Summing the Gram matrix also retains the nonnegative squared cut imbalances. -/
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R4_H3_R2.H1 := by
  intro M A hA
  let v := fun a i : ℕ => if a ≤ M then (if i < a then (1 : ℝ) else -1)
    else -(if i < a - M then (1 : ℝ) else -1)
  let g := fun x y : ℕ => ∑ i ∈ range M, v x i * v y i
  let w := fun x y : ℕ => if x < y then |(M : ℝ) - ↑(y - x)| else 0
  have symm (x y : ℕ) : g x y = g y x :=
    sum_congr rfl fun i _ => mul_comm _ _
  have gram : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, g x y := by
    unfold g
    simp_rw [show ∀ x : ℕ, (∑ y ∈ A, ∑ i ∈ range M, v x i * v y i) =
      ∑ i ∈ range M, v x i * (∑ y ∈ A, v y i) from fun x => by
        rw [sum_comm]
        simp_rw [mul_sum]]
    rw [sum_comm]
    refine sum_nonneg fun i _ => ?_
    rw [← sum_mul]
    exact mul_self_nonneg _
  have pair (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      g x y = 2 * w x y + 2 * w y x + (if x = y then 2 * (M : ℝ) else 0) - M := by
    rcases lt_trichotomy x y with hl | rfl | hl
    · have he : g x y = 2 * |(M : ℝ) - ↑(y - x)| - M :=
        cut_dot hl.le (mem_Icc.mp (hA hy)).2
      simp [he, w, hl, hl.ne, hl.not_gt]
    · have he : g x x = 2 * |(M : ℝ) - ↑(x - x)| - M :=
        cut_dot le_rfl (mem_Icc.mp (hA hx)).2
      simp [he, w]
    · have he : g y x = 2 * |(M : ℝ) - ↑(x - y)| - M :=
        cut_dot hl.le (mem_Icc.mp (hA hx)).2
      rw [symm]
      simp [he, w, hl, hl.ne', hl.not_gt]
  have expand : (∑ x ∈ A, ∑ y ∈ A, g x y) =
      ∑ x ∈ A, ∑ y ∈ A, (2 * w x y + 2 * w y x + (if x = y then 2 * (M : ℝ) else 0) - M) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => pair x y hx hy
  have diag : (∑ x ∈ A, ∑ y ∈ A, if x = y then 2 * (M : ℝ) else 0) =
      A.card * (2 * (M : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [expand] at gram
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, diag] at gram
  have flip : (∑ x ∈ A, ∑ y ∈ A, w y x) = ∑ x ∈ A, ∑ y ∈ A, w x y := sum_comm
  rw [flip] at gram
  simp only [sum_const, nsmul_eq_mul] at gram
  rw [sum_filter, sum_product]
  change (M : ℝ) * A.card ^ 2 ≤ 2 * M * (A.card : ℝ) + 4 * ∑ x ∈ A, ∑ y ∈ A, w x y
  linarith
