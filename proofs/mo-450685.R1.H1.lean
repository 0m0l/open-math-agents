import OMAReductions.R_mo_450685_R1
import Mathlib

-- Step mo-450685.R1.H1: a determinant bound for a Diophantine 3-by-3 configuration.
-- Credit: @deepqntm

theorem A (u v : Fin 3 → ℝ) (L : ℝ) (p : u 2 < u 1) (q : u 1 < u 0) (hu : ∀ i, 1 < u i) (hv : ∀ i, 0 < v i) (hL : 1 < L) (h : ∀ i, v i ^ 2 = 1 + L * (u i ^ 2 - 1)) :
    0 < (u 0 - u 2) * (v 1 - v 2) - (u 1 - u 2) * (v 0 - v 2) ∧ 2 * ((u 0 - u 2) * (v 1 - v 2) - (u 1 - u 2) * (v 0 - v 2)) ≤ L * (L - 1) * ((u 1 - u 2) * (u 0 - u 2) * (u 0 - u 1)) := by
  have k i : u i < v i := lt_of_pow_lt_pow_left₀ 2 (hv i).le (by nlinarith [h i, hu i, mul_pos (sub_pos.2 hL) (sub_pos.2 (one_lt_pow₀ (hu i) two_ne_zero))])
  have a i := zero_lt_one.trans (hu i)
  have := hu 2
  have := k 0
  have := k 1
  have := k 2
  have g : v 2 * u 0 < v 0 * u 2 := lt_of_pow_lt_pow_left₀ 2 (mul_pos (hv 0) (a 2)).le (by
    rw [mul_pow, mul_pow, h, h]
    nlinarith [mul_pos (sub_pos.2 hL) (sub_pos.2 (pow_lt_pow_left₀ (p.trans q) (by linarith) two_ne_zero))])
  have U : 0 < u 0 - u 2 := by linarith
  have e : (v 0 - v 2) * (v 0 + v 2) = L * (u 0 - u 2) * (u 0 + u 2) := by linear_combination h 0 - h 2
  have W : v 0 - v 2 ≤ L * (u 0 - u 2) := le_of_mul_le_mul_right (e.trans_le (by gcongr)) (by linarith : 0 < v 0 + v 2)
  have W0 : 0 < v 0 - v 2 := pos_of_mul_pos_left (e ▸ mul_pos (mul_pos (by linarith) U) (by linarith [a 0, a 2])) (by linarith : 0 ≤ v 0 + v 2)
  have X : 0 < (v 0 - v 2) ^ 2 - L * (u 0 - u 2) ^ 2 := pos_of_mul_pos_left (b := v 0 + v 2) (by
    have : 0 < 2 * L * (u 0 - u 2) * (v 0 * u 2 - v 2 * u 0) := by
      have := sub_pos.2 g
      positivity
    linear_combination this - (v 0 - v 2) * e) (by linarith)
  have T : 0 < (u 1 - u 2) * (u 0 - u 1) := mul_pos (by linarith) (by linarith)
  have D : 2 * (u 0 - u 2) ≤ (u 0 - u 2) * (v 1 + v 2) + (u 1 - u 2) * (v 0 - v 2) := by
    nlinarith [mul_pos (sub_pos.2 p) W0, hu 1, hu 2]
  have I : ((u 0 - u 2) * (v 1 - v 2) - (u 1 - u 2) * (v 0 - v 2)) * ((u 0 - u 2) * (v 1 + v 2) + (u 1 - u 2) * (v 0 - v 2)) = ((v 0 - v 2) ^ 2 - L * (u 0 - u 2) ^ 2) * ((u 1 - u 2) * (u 0 - u 1)) := by
    linear_combination (u 0 - u 2) ^ 2 * (h 1 - h 2) - (u 0 - u 2) * (u 1 - u 2) * (h 0 - h 2)
  have C := pos_of_mul_pos_left (I ▸ mul_pos X T) (by linarith)
  refine ⟨C, le_of_mul_le_mul_right ?_ U⟩
  nlinarith [mul_le_mul_of_nonneg_left D C.le, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ W0.le W 2) T.le]

theorem B (x y : Fin 3 → ℝ) (m : Matrix (Fin 3) (Fin 3) ℝ) (x0 : ∀ i, 0 < x i) (y0 : ∀ i, 0 < y i) (p : x 2 < x 1) (q : x 1 < x 0) (p' : y 2 < y 1) (q' : y 1 < y 0) (hm : ∀ i j, 0 ≤ m i j) (h : ∀ i j, m i j ^ 2 = 1 + x i * y j) :
    m.det ≠ 0 ∧ 16 * |m.det| < (x 1 - x 2) * (x 0 - x 2) * (x 0 - x 1) * ((y 1 - y 2) * (y 0 - y 2) * (y 0 - y 1)) := by
  have g i j : 1 < m i j := (one_lt_sq_iff₀ (hm i j)).1 (by rw [h]; linarith [mul_pos (x0 i) (y0 j)])
  have P {i j} (k : x j < x i) : 0 < m j 2 * m i 1 - m i 2 * m j 1 ∧ 2 * (m j 2 * m i 1 - m i 2 * m j 1) < (x i - x j) * (y 1 - y 2) := by
    have e : (m j 2 * m i 1 - m i 2 * m j 1) * (m j 2 * m i 1 + m i 2 * m j 1) = (x i - x j) * (y 1 - y 2) := by
      linear_combination m i 1 ^ 2 * h j 2 + (1 + x j * y 2) * h i 1 - m j 1 ^ 2 * h i 2 - (1 + x i * y 2) * h j 1
    have := one_lt_mul (g j 2).le (g i 1)
    have := one_lt_mul (g i 2).le (g j 1)
    have := pos_of_mul_pos_left (e ▸ mul_pos (sub_pos.2 k) (sub_pos.2 p')) (by linarith)
    exact ⟨this, by nlinarith⟩
  have z i := (zero_lt_one.trans (g i 2)).ne'
  have ⟨P1, Q1⟩ := P p
  have ⟨P2, Q2⟩ := P q
  have ⟨P3, Q3⟩ := P (p.trans q)
  have w {i j} (k : x j < x i) : m j 1 / m j 2 < m i 1 / m i 2 := by
    rw [div_lt_div_iff₀ (by linarith [g j 2]) (by linarith [g i 2])]
    linarith [P k]
  have d := sub_pos.2 p'
  have ⟨C, E⟩ := A (fun i => m i 1 / m i 2) (fun i => m i 0 / m i 2) ((y 0 - y 2) / (y 1 - y 2)) (w p) (w q) (fun i => (one_lt_div (by linarith [g i 2])).2 (lt_of_pow_lt_pow_left₀ 2 (hm _ _) (by rw [h, h]; gcongr; exact x0 i))) (fun i => div_pos (by linarith [g i 0]) (by linarith [g i 2])) ((one_lt_div d).2 (by linarith)) (fun i => by
    have := z i
    simp only [div_pow]
    field_simp
    rw [h, h, h]
    ring)
  beta_reduce at C E
  have k0 : 0 < (y 0 - y 2) / (y 1 - y 2) * ((y 0 - y 2) / (y 1 - y 2) - 1) := by
    rw [div_sub_one d.ne']
    exact mul_pos (div_pos (by linarith) d) (div_pos (by linarith) d)
  have f0 : 1 ≤ m 0 2 * m 1 2 * m 2 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (g 0 2).le (g 1 2).le) (g 2 2).le
  have H : m.det = -(m 0 2 * m 1 2 * m 2 2) * ((m 0 1 / m 0 2 - m 2 1 / m 2 2) * (m 1 0 / m 1 2 - m 2 0 / m 2 2) - (m 1 1 / m 1 2 - m 2 1 / m 2 2) * (m 0 0 / m 0 2 - m 2 0 / m 2 2)) := by
    have := z 0
    have := z 1
    have := z 2
    rw [Matrix.det_fin_three]
    field_simp
    ring
  have S : (m 0 2 * m 1 2 * m 2 2) ^ 2 * ((m 1 1 / m 1 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 1 1 / m 1 2)) = (m 2 2 * m 1 1 - m 1 2 * m 2 1) * (m 2 2 * m 0 1 - m 0 2 * m 2 1) * (m 1 2 * m 0 1 - m 0 2 * m 1 1) := by
    have := z 0
    have := z 1
    have := z 2
    field_simp
  have K' : (y 0 - y 2) / (y 1 - y 2) * ((y 0 - y 2) / (y 1 - y 2) - 1) * (y 1 - y 2) ^ 3 = (y 1 - y 2) * (y 0 - y 2) * (y 0 - y 1) := by
    have := d.ne'
    field_simp
    ring
  have N : 2 * (m 2 2 * m 1 1 - m 1 2 * m 2 1) * (2 * (m 2 2 * m 0 1 - m 0 2 * m 2 1)) * (2 * (m 1 2 * m 0 1 - m 0 2 * m 1 1)) < (x 1 - x 2) * (y 1 - y 2) * ((x 0 - x 2) * (y 1 - y 2)) * ((x 0 - x 1) * (y 1 - y 2)) := by gcongr
  rw [H, neg_mul, abs_neg, abs_of_pos (mul_pos (by linarith) C)]
  refine ⟨(neg_neg_of_pos (mul_pos (by linarith) C)).ne, ?_⟩
  generalize (m 0 1 / m 0 2 - m 2 1 / m 2 2) * (m 1 0 / m 1 2 - m 2 0 / m 2 2) - (m 1 1 / m 1 2 - m 2 1 / m 2 2) * (m 0 0 / m 0 2 - m 2 0 / m 2 2) = c at *
  have r0 : 0 < (m 1 1 / m 1 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 1 1 / m 1 2) := mul_pos (mul_pos (sub_pos.2 (w p)) (sub_pos.2 (w (p.trans q)))) (sub_pos.2 (w q))
  generalize (m 1 1 / m 1 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 2 1 / m 2 2) * (m 0 1 / m 0 2 - m 1 1 / m 1 2) = R at *
  generalize (y 0 - y 2) / (y 1 - y 2) * ((y 0 - y 2) / (y 1 - y 2) - 1) = K at *
  generalize m 0 2 * m 1 2 * m 2 2 = F at *
  rw [← K']
  calc
    _ = 8 * F * (2 * c) := by ring
    _ ≤ 8 * F * (K * R) := by gcongr
    _ ≤ 8 * F * (K * R) * F := le_mul_of_one_le_right (by positivity) f0
    _ = K * (8 * (F ^ 2 * R)) := by ring
    _ < K * ((x 1 - x 2) * (y 1 - y 2) * ((x 0 - x 2) * (y 1 - y 2)) * ((x 0 - x 1) * (y 1 - y 2))) := mul_lt_mul_of_pos_left (by rw [S]; linarith) k0
    _ = _ := by ring

theorem OMA.solution : OMA.R_mo_450685_R1.H1 := by
  intro a b ha hb a0 b0 hs
  choose r hr using hs
  have a1 := ha (show 0 < 1 by decide)
  have a2 := ha (show 1 < 2 by decide)
  have b1 := hb (show 0 < 1 by decide)
  have b2 := hb (show 1 < 2 by decide)
  have pa i : 0 < (a i : ℝ) := by exact_mod_cast a0.trans_le (ha.monotone (Fin.zero_le i))
  have pb i : 0 < (b i : ℝ) := by exact_mod_cast b0.trans_le (hb.monotone (Fin.zero_le i))
  let N : Matrix (Fin 3) (Fin 3) ℤ := fun i j => r i j
  have ⟨n, c⟩ := B (fun i => (a i : ℝ)⁻¹) (fun i => (b i : ℝ)⁻¹) (fun i j => r i j * (√(a i : ℝ)⁻¹ * √(b j : ℝ)⁻¹)) (fun i => inv_pos.2 (pa i)) (fun i => inv_pos.2 (pb i)) (inv_strictAnti₀ (pa _) (by exact_mod_cast a2)) (inv_strictAnti₀ (pa _) (by exact_mod_cast a1)) (inv_strictAnti₀ (pb _) (by exact_mod_cast b2)) (inv_strictAnti₀ (pb _) (by exact_mod_cast b1)) (fun i j => by positivity) (fun i j => by
    have := pa i
    have := pb j
    have : (a i * b j + 1 : ℝ) = r i j * r i j := by exact_mod_cast hr i j
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sq, ← this]
    field_simp)
  have e : Matrix.det (fun i j => r i j * (√(a i : ℝ)⁻¹ * √(b j : ℝ)⁻¹)) = N.det * (√(a 0 : ℝ)⁻¹ * √(a 1 : ℝ)⁻¹ * √(a 2 : ℝ)⁻¹ * (√(b 0 : ℝ)⁻¹ * √(b 1 : ℝ)⁻¹ * √(b 2 : ℝ)⁻¹)) := (Matrix.det_fin_three _).trans (by
    rw [N.det_fin_three]
    simp [N]
    ring)
  have h2 : 2 ∣ N.det := by
    have h i j : (r i j : ZMod 2) = a i * b j + 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod 2) (hr i j)
      push_cast at this
      rw [this]
      generalize (r i j : ZMod 2) = x
      decide +revert
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    rw [N.det_fin_three]
    simp [N, h]
    ring
  have a0 := pa 0
  have a1 := pa 1
  have a2 := pa 2
  have b0 := pb 0
  have b1 := pb 1
  have b2 := pb 2
  obtain ⟨k, hk⟩ : ∃ k, k = √(a 0 : ℝ)⁻¹ * √(a 1 : ℝ)⁻¹ * √(a 2 : ℝ)⁻¹ * (√(b 0 : ℝ)⁻¹ * √(b 1 : ℝ)⁻¹ * √(b 2 : ℝ)⁻¹) := ⟨_, rfl⟩
  have k0 : 0 < k := by
    rw [hk]
    positivity
  rw [e, ← hk] at n c
  have : (2 : ℝ) ≤ |(N.det : ℝ)| := by exact_mod_cast Int.le_abs_of_dvd (fun h => n (by simp [h])) h2
  rw [abs_mul, abs_of_pos k0] at c
  have c := pow_lt_pow_left₀ ((by nlinarith : 32 * k ≤ _).trans_lt c) (by positivity) two_ne_zero
  have c := mul_lt_mul_of_pos_right c (by positivity : 0 < ((a 0 : ℝ) * a 1 * a 2 * b 0 * b 1 * b 2) ^ 4)
  simp only [hk, mul_pow, Real.sq_sqrt (inv_pos.2 (pa _)).le, Real.sq_sqrt (inv_pos.2 (pb _)).le] at c
  have : (1024 : ℝ) * (a 0 * a 1 * a 2 * b 0 * b 1 * b 2) ^ 3 < ((a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) * ((b 1 - b 0) * (b 2 - b 0) * (b 2 - b 1))) ^ 2 := by
    refine lt_of_eq_of_lt ?_ (c.trans_eq ?_) <;> field_simp <;> ring
  exact_mod_cast this
