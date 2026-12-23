import OMAStatements.S_mo_503574

open OMA.S_mo_503574 in
theorem OMA.solution : type_of% @OMA.S_mo_503574.main := by
  let f (x : ℝ) := (1 + Real.cos (x^2 * (2 * Real.pi))) / 2
  have hf (x : ℝ) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by dsimp [f]; linarith [Real.neg_one_le_cos (x^2 * (2 * Real.pi))],
      by dsimp [f]; linarith [Real.cos_le_one (x^2 * (2 * Real.pi))]⟩
  refine ⟨f, 1, 1/4, by fun_prop, fun x _ => hf x, by norm_num, by norm_num, ?_, ?_⟩
  · intro x y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hf x).1, (hf x).2, (hf y).1, (hf y).2, dist_nonneg (x := x) (y := y)]
  intro n m g ⟨v, _, h⟩ approx
  let k : ℕ := 2^n
  have kp : 0 < (k : ℝ) := by dsimp [k]; push_cast; positivity
  let x : ℝ := k
  let y := Real.sqrt (x^2 + 1/2)
  have hy : y^2 = x^2 + 1/2 := Real.sq_sqrt (by positivity)
  have hx : 0 < x := kp
  have yn : 0 ≤ y := Real.sqrt_nonneg _
  have xy : x ≤ y := by nlinarith
  let t := (y-x)*x
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr xy) hx.le
  have ht' : t ≤ 1/4 := by dsimp [t]; nlinarith [sq_nonneg (y-x)]
  let j : ℤ := (k*k : ℕ)
  have hj : dyadicVertex n j = x := by
    simp only [dyadicVertex, j, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have eq : (2 : ℝ)^n = x := by simp [x, k]
    rw [eq]
    change x*x/x = x
    field_simp
  have he : dyadicVertex n j + t / (2 : ℝ)^n = y := by
    have eq : (2 : ℝ)^n = x := by simp [x, k]
    rw [hj, eq]
    dsimp [t]
    field_simp
    <;> ring
  have gx := h j 0 (by norm_num) (by norm_num)
  rw [zero_div, add_zero, hj] at gx
  simp at gx
  have gy := h j t ht (by linarith)
  rw [he] at gy
  have bounds (i : ℤ) : dyadicVertex m (v i).val ∈ Set.Icc (0 : ℝ) 1 := by
    have hv : (v i).val ≤ 2^m := Nat.le_of_lt_succ (v i).isLt
    simp only [dyadicVertex, Int.cast_natCast, Set.mem_Icc]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hv)⟩
  have diff : g x - g y ≤ 1/4 := by
    rw [gx, gy]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (bounds j).2),
      mul_nonneg ht (bounds (j+1)).1]
  have angle : x^2 * (2 * Real.pi) = ((k^2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; rfl
  have fx : f x = 1 := by dsimp only [f]; rw [angle, Real.cos_nat_mul_two_pi]; norm_num
  have fy : f y = 0 := by
    have a : y^2 * (2 * Real.pi) = ((k^2 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by rw [hy]; push_cast; change _ = x^2 * _ + _; ring
    dsimp only [f]; rw [a, Real.cos_nat_mul_two_pi_add_pi]; norm_num
  have a := approx x
  have b := approx y
  rw [Real.dist_eq, fx, abs_le] at a
  rw [Real.dist_eq, fy, abs_le] at b
  linarith [a.2, b.1]
