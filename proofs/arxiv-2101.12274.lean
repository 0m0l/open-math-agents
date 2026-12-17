import OMAStatements.S_arxiv_2101_12274
import Mathlib

open Finset

lemma e9_real_bound (r : ℝ) (hr : 0 ≤ r) : Real.exp r - 1 - r ≤ r ^ 2 / 2 * Real.exp r := by
  have h1 : HasSum (fun m : ℕ => r ^ m / (m.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
  have h2 : HasSum (fun m : ℕ => r ^ (m + 2) / ((m + 2).factorial : ℝ)) (Real.exp r - 1 - r) := by
    have := (hasSum_nat_add_iff' 2).mpr h1
    simpa [Finset.sum_range_succ, sub_sub] using this
  have h3 : HasSum (fun m : ℕ => r ^ 2 / 2 * (r ^ m / (m.factorial : ℝ))) (r ^ 2 / 2 * Real.exp r) :=
    h1.mul_left _
  refine hasSum_le (fun m => ?_) h2 h3
  have hf : (2 * m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
    have : 2 * m.factorial ≤ (m + 2).factorial := by
      have h2 : 2 ≤ (m + 1 + 1) * (m + 1) := by nlinarith
      calc 2 * m.factorial ≤ ((m + 1 + 1) * (m + 1)) * m.factorial := Nat.mul_le_mul_right _ h2
        _ = (m + 2).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hrm : 0 ≤ r ^ (m + 2) := by positivity
  calc r ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ r ^ (m + 2) / (2 * m.factorial : ℝ) :=
        div_le_div_of_nonneg_left hrm (by positivity) hf
    _ = r ^ 2 / 2 * (r ^ m / (m.factorial : ℝ)) := by
        rw [pow_add]; field_simp

lemma e9_cbound (z : ℂ) : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 2
  have e1 : (∑ m ∈ range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp [Finset.sum_range_succ]
  have e2 : (∑ m ∈ range 2, ‖z‖ ^ m / (m.factorial : ℝ)) = 1 + ‖z‖ := by
    simp [Finset.sum_range_succ]
  rw [e1, e2] at h
  have e3 : Complex.exp z - 1 - z = Complex.exp z - (1 + z) := by ring
  rw [e3]
  linarith [e9_real_bound ‖z‖ (norm_nonneg _)]

lemma e9_part2 : ∀ (n : ℕ) (l : Fin n → ℂ),
    ‖∏ i, (1 + l i) - Complex.exp (∑ i, l i)‖ ≤
      1 / 2 * (∑ i, ‖l i‖ ^ 2) * Real.exp (∑ i, ‖l i‖) := by
  intro n
  induction n with
  | zero => intro l; simp
  | succ n ih =>
    intro l
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => ‖l i‖ ^ 2),
      Fin.sum_univ_castSucc (fun i => ‖l i‖)]
    have hih := ih (fun i => l i.castSucc)
    set P := ∏ i : Fin n, (1 + l i.castSucc)
    set s := ∑ i : Fin n, l i.castSucc
    set S2 := ∑ i : Fin n, ‖l i.castSucc‖ ^ 2
    set S1 := ∑ i : Fin n, ‖l i.castSucc‖
    set x := l (Fin.last n)
    have hE : ‖Complex.exp s‖ ≤ Real.exp S1 :=
      (Complex.norm_exp_le_exp_norm s).trans (Real.exp_le_exp.mpr (norm_sum_le _ _))
    have key : P * (1 + x) - Complex.exp (s + x) =
        (1 + x) * (P - Complex.exp s) + Complex.exp s * (1 + x - Complex.exp x) := by
      rw [Complex.exp_add]; ring
    rw [key]
    have hx := e9_cbound x
    have hxn : ‖1 + x - Complex.exp x‖ = ‖Complex.exp x - 1 - x‖ := by
      rw [← norm_neg]; ring_nf
    have h1x : ‖1 + x‖ ≤ 1 + ‖x‖ := (norm_add_le _ _).trans (by simp)
    have hex : 1 + ‖x‖ ≤ Real.exp ‖x‖ := by linarith [Real.add_one_le_exp ‖x‖]
    have hS2 : 0 ≤ S2 := by positivity
    have hA : 0 ≤ 1 / 2 * S2 * Real.exp S1 := by positivity
    have hB : 0 ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ := by positivity
    calc ‖(1 + x) * (P - Complex.exp s) + Complex.exp s * (1 + x - Complex.exp x)‖
        ≤ ‖1 + x‖ * ‖P - Complex.exp s‖ + ‖Complex.exp s‖ * ‖1 + x - Complex.exp x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (1 + ‖x‖) * (1 / 2 * S2 * Real.exp S1) +
            Real.exp S1 * (‖x‖ ^ 2 / 2 * Real.exp ‖x‖) := by
          rw [hxn]
          gcongr
      _ ≤ Real.exp ‖x‖ * (1 / 2 * S2 * Real.exp S1) +
            Real.exp S1 * (‖x‖ ^ 2 / 2 * Real.exp ‖x‖) := by
          gcongr
      _ = 1 / 2 * (S2 + ‖x‖ ^ 2) * Real.exp (S1 + ‖x‖) := by
          rw [Real.exp_add]; ring

lemma e9_sin_chord (t A : ℝ) (ht : 0 ≤ t) (htA : t ≤ A) (hA : A ≤ Real.pi) :
    t * Real.sin A ≤ A * Real.sin t := by
  rcases eq_or_lt_of_le (ht.trans htA) with h0 | hApos
  · rw [← h0]; simp
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_refl _, Real.pi_pos.le⟩
  have hmemA : A ∈ Set.Icc 0 Real.pi := ⟨hApos.le, hA⟩
  have hb : 0 ≤ t / A := div_nonneg ht hApos.le
  have ha : 0 ≤ 1 - t / A := by rw [sub_nonneg, div_le_one hApos]; exact htA
  have := hc.2 hmem0 hmemA ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at this
  have e : t / A * A = t := by field_simp
  rw [e] at this
  have := mul_le_mul_of_nonneg_left this hApos.le
  calc t * Real.sin A = A * (t / A * Real.sin A) := by field_simp
    _ ≤ A * Real.sin t := this

lemma e9_part1 : ∀ C ε : ℝ, 0 < C → 0 < ε → ε < Real.pi →
    ∀ z ∈ OMA.S_arxiv_2101_12274.region C ε, ∀ w ∈ OMA.S_arxiv_2101_12274.region C ε,
      |(z - w).im| ≤
        Real.pi * Real.exp C / Real.sin (ε / 2) * ‖Complex.exp w - Complex.exp z‖ := by
  intro C ε hC hε hεπ z hz w hw
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨hw1, hw2, hw3⟩ := hw
  set t := (z.im - w.im) / 2 with ht
  have hd : (z - w).im = 2 * t := by simp [Complex.sub_im, ht]; ring
  rw [hd]
  set N := ‖Complex.exp w - Complex.exp z‖
  have hN2 : N ^ 2 = (Real.exp z.re - Real.exp w.re) ^ 2 +
      4 * Real.exp z.re * Real.exp w.re * Real.sin t ^ 2 := by
    have hcos : Real.cos (z.im - w.im) = 1 - 2 * Real.sin t ^ 2 := by
      have : z.im - w.im = 2 * t := by rw [ht]; ring
      rw [this, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq t]
    have hcs := Real.cos_sub z.im w.im
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im]
    have hy := Real.sin_sq_add_cos_sq z.im
    have hv := Real.sin_sq_add_cos_sq w.im
    have e : (Real.exp w.re * Real.cos w.im - Real.exp z.re * Real.cos z.im) *
        (Real.exp w.re * Real.cos w.im - Real.exp z.re * Real.cos z.im) +
      (Real.exp w.re * Real.sin w.im - Real.exp z.re * Real.sin z.im) *
        (Real.exp w.re * Real.sin w.im - Real.exp z.re * Real.sin z.im) =
      Real.exp w.re ^ 2 * (Real.sin w.im ^ 2 + Real.cos w.im ^ 2) +
      Real.exp z.re ^ 2 * (Real.sin z.im ^ 2 + Real.cos z.im ^ 2) -
      2 * Real.exp z.re * Real.exp w.re *
        (Real.cos z.im * Real.cos w.im + Real.sin z.im * Real.sin w.im) := by ring
    rw [e, hy, hv, ← hcs, hcos]; ring
  have hea : Real.exp (-C) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith [neg_abs_le z.re])
  have heb : Real.exp (-C) ≤ Real.exp w.re := Real.exp_le_exp.mpr (by linarith [neg_abs_le w.re])
  have hm : 0 < Real.exp (-C) := Real.exp_pos _
  -- |sin t| = sin |t|
  have habs_t : |t| ≤ Real.pi - ε / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hsinabs : |Real.sin t| = Real.sin |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)
  have hN : 2 * Real.exp (-C) * Real.sin |t| ≤ N := by
    have hsq : (2 * Real.exp (-C) * |Real.sin t|) ^ 2 ≤ N ^ 2 := by
      rw [hN2, mul_pow, mul_pow, sq_abs]
      have : Real.exp (-C) ^ 2 ≤ Real.exp z.re * Real.exp w.re := by
        rw [sq]; exact mul_le_mul hea heb hm.le (Real.exp_pos _).le
      nlinarith [sq_nonneg (Real.exp z.re - Real.exp w.re), sq_nonneg (Real.sin t)]
    rw [← hsinabs]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hs : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsA : Real.sin (Real.pi - ε / 2) = Real.sin (ε / 2) := Real.sin_pi_sub _
  have hchord := e9_sin_chord |t| (Real.pi - ε / 2) (abs_nonneg t) habs_t (by linarith)
  rw [hsA] at hchord
  have hsin_nn : 0 ≤ Real.sin |t| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg t) (by linarith)
  have hkey : |2 * t| * Real.sin (ε / 2) ≤ 2 * Real.pi * Real.sin |t| := by
    rw [abs_mul, abs_two]; nlinarith
  have hCC : Real.exp C * Real.exp (-C) = 1 := by rw [← Real.exp_add]; simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  calc |2 * t| * Real.sin (ε / 2) ≤ 2 * Real.pi * Real.sin |t| := hkey
    _ = Real.pi * Real.exp C * (2 * Real.exp (-C) * Real.sin |t|) := by
        rw [show Real.pi * Real.exp C * (2 * Real.exp (-C) * Real.sin |t|) =
          2 * Real.pi * Real.sin |t| * (Real.exp C * Real.exp (-C)) by ring, hCC, mul_one]
    _ ≤ Real.pi * Real.exp C * N := by gcongr

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12274.main :=
  ⟨e9_part1, e9_part2⟩
