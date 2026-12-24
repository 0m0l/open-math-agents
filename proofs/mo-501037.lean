import OMAStatements.S_mo_501037


namespace H2

open MeasureTheory ProbabilityTheory

/-! ## 1. The function psi and the upper one-step estimate -/

noncomputable def psi (u : ℝ) : ℝ := min (u ^ 2) (|u| ^ (3 / 2 : ℝ))

lemma psi_nonneg (u : ℝ) : 0 ≤ psi u :=
  le_min (sq_nonneg u) (Real.rpow_nonneg (abs_nonneg u) _)

lemma psi_le_sq (u : ℝ) : psi u ≤ u ^ 2 := min_le_left _ _

lemma psi_le_rpow (u : ℝ) : psi u ≤ |u| ^ (3 / 2 : ℝ) := min_le_right _ _

lemma psi_zero : psi 0 = 0 :=
  le_antisymm (by simpa using psi_le_sq 0) (psi_nonneg 0)

lemma psi_neg (u : ℝ) : psi (-u) = psi u := by simp [psi]

lemma psi_mono {u v : ℝ} (h : |u| ≤ |v|) : psi u ≤ psi v :=
  min_le_min (sq_le_sq.2 h) (Real.rpow_le_rpow (abs_nonneg u) h (by norm_num))

lemma psi_continuous : Continuous psi := by
  unfold psi
  exact (continuous_pow 2).min (continuous_abs.rpow_const (fun x => Or.inr (by norm_num)))

lemma psi_two_mul (u : ℝ) : psi (2 * u) ≤ 4 * psi u := by
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have h3 : |2 * u| ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * |u| ^ (3 / 2 : ℝ) := by
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    norm_num
  have h4 : 0 ≤ |u| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg u) _
  have h5 : 4 * psi u = min (4 * u ^ 2) (4 * |u| ^ (3 / 2 : ℝ)) :=
    mul_min_of_nonneg _ _ (by norm_num)
  rw [h5]
  refine le_min ?_ ?_
  · have := psi_le_sq (2 * u)
    nlinarith
  · have := psi_le_rpow (2 * u)
    rw [h3] at this
    nlinarith

lemma psi_add_le (u v : ℝ) : psi (u + v) ≤ 4 * (psi u + psi v) := by
  have hu := psi_nonneg u
  have hv := psi_nonneg v
  have habs := abs_add_le u v
  rcases le_total |u| |v| with h | h
  · have h1 : psi (u + v) ≤ psi (2 * v) := by
      refine psi_mono ?_
      rw [abs_mul, abs_two]
      linarith
    have := psi_two_mul v
    linarith
  · have h1 : psi (u + v) ≤ psi (2 * u) := by
      refine psi_mono ?_
      rw [abs_mul, abs_two]
      linarith
    have := psi_two_mul u
    linarith

lemma sq_rpow (h : ℝ) : (h ^ 2) ^ (3 / 4 : ℝ) = |h| ^ (3 / 2 : ℝ) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg h)]
  norm_num

lemma rpow_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ) := by
  have := NNReal.rpow_add_le_add_rpow (p := 3 / 4) ⟨a, ha⟩ ⟨b, hb⟩ (by norm_num) (by norm_num)
  exact_mod_cast this

theorem upper_step (a h : ℝ) :
    ((1 + (a + h) ^ 2) ^ (3 / 4 : ℝ) + (1 + (a - h) ^ 2) ^ (3 / 4 : ℝ)) / 2
      ≤ (1 + a ^ 2) ^ (3 / 4 : ℝ) + psi h := by
  have hA : (1 : ℝ) ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg a]
  have hA0 : (0 : ℝ) < 1 + a ^ 2 := by linarith
  have h1 : ((1 + (a + h) ^ 2) ^ (3 / 4 : ℝ) + (1 + (a - h) ^ 2) ^ (3 / 4 : ℝ)) / 2
      ≤ (1 + a ^ 2 + h ^ 2) ^ (3 / 4 : ℝ) := by
    have m1 : (1 + (a + h) ^ 2) ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]; positivity
    have m2 : (1 + (a - h) ^ 2) ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]; positivity
    have := (Real.concaveOn_rpow (p := 3 / 4) (by norm_num) (by norm_num)).2 m1 m2
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * (1 + (a + h) ^ 2) + 1 / 2 * (1 + (a - h) ^ 2) = 1 + a ^ 2 + h ^ 2 := by
      ring
    rw [e] at this
    linarith
  have h2 : (1 + a ^ 2 + h ^ 2) ^ (3 / 4 : ℝ) ≤ (1 + a ^ 2) ^ (3 / 4 : ℝ) + |h| ^ (3 / 2 : ℝ) := by
    rw [← sq_rpow h]
    exact rpow_add_le' hA0.le (sq_nonneg h)
  have h3 : (1 + a ^ 2 + h ^ 2) ^ (3 / 4 : ℝ) ≤ (1 + a ^ 2) ^ (3 / 4 : ℝ) + h ^ 2 := by
    generalize 1 + a ^ 2 = A at hA hA0
    have hs : 0 ≤ h ^ 2 / A := by positivity
    have e : A + h ^ 2 = A * (1 + h ^ 2 / A) := by field_simp
    have t : (1 + h ^ 2 / A) ^ (3 / 4 : ℝ) ≤ 1 + 3 / 4 * (h ^ 2 / A) :=
      rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
    have w : A ^ (3 / 4 : ℝ) ≤ A := by
      calc A ^ (3 / 4 : ℝ) ≤ A ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
        _ = A := Real.rpow_one A
    have w0 : 0 ≤ A ^ (3 / 4 : ℝ) := Real.rpow_nonneg hA0.le _
    have e2 : A * (h ^ 2 / A) = h ^ 2 := by field_simp
    rw [e, Real.mul_rpow hA0.le (by linarith)]
    calc A ^ (3 / 4 : ℝ) * (1 + h ^ 2 / A) ^ (3 / 4 : ℝ)
        ≤ A ^ (3 / 4 : ℝ) * (1 + 3 / 4 * (h ^ 2 / A)) := mul_le_mul_of_nonneg_left t w0
      _ = A ^ (3 / 4 : ℝ) + 3 / 4 * (A ^ (3 / 4 : ℝ) * (h ^ 2 / A)) := by ring
      _ ≤ A ^ (3 / 4 : ℝ) + 3 / 4 * (A * (h ^ 2 / A)) := by
          have := mul_le_mul_of_nonneg_right w hs
          linarith
      _ ≤ A ^ (3 / 4 : ℝ) + h ^ 2 := by
          rw [e2]
          nlinarith [sq_nonneg h]
  have h4 := le_min h3 h2
  rw [min_add_add_left] at h4
  exact h1.trans h4

/-! ## 2. The lower one-step estimate -/

lemma two_point {t : ℝ} (ht : |t| ≤ 1) :
    2 + t ^ 2 / 2 ≤ (1 + t) ^ (3 / 2 : ℝ) + (1 - t) ^ (3 / 2 : ℝ) := by
  obtain ⟨hl, hr⟩ := abs_le.1 ht
  have p0 : 0 ≤ 1 + t := by linarith
  have q0 : 0 ≤ 1 - t := by linarith
  have hP : 0 ≤ (1 + t) ^ (3 / 2 : ℝ) := Real.rpow_nonneg p0 _
  have hM : 0 ≤ (1 - t) ^ (3 / 2 : ℝ) := Real.rpow_nonneg q0 _
  have cube : ∀ x : ℝ, 0 ≤ x → (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
    norm_num
  have t2 : t ^ 2 ≤ 1 := by nlinarith
  have hPM : 1 - 3 / 2 * t ^ 2 ≤ (1 + t) ^ (3 / 2 : ℝ) * (1 - t) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow p0 q0]
    have := one_add_mul_self_le_rpow_one_add (s := -t ^ 2) (by linarith) (p := 3 / 2)
      (by norm_num)
    have e : (1 + t) * (1 - t) = 1 + -t ^ 2 := by ring
    rw [e]
    linarith
  have c1 := cube _ p0
  have c2 := cube _ q0
  refine (pow_le_pow_iff_left₀ (by positivity) (add_nonneg hP hM) (two_ne_zero)).1 ?_
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.2 t2)]

lemma pair_eq {a h : ℝ} (hle : |h| ≤ |a|) :
    |a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)
      = (|a| + |h|) ^ (3 / 2 : ℝ) + (|a| - |h|) ^ (3 / 2 : ℝ) := by
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] at hle ⊢
  · rw [abs_of_nonneg (by linarith : 0 ≤ a + h), abs_of_nonneg (by linarith : 0 ≤ a - h)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ a + h), abs_of_nonneg (by linarith : 0 ≤ a - h),
      add_comm]
    congr 2; ring
  · rw [abs_of_nonpos (by linarith : a + h ≤ 0), abs_of_nonpos (by linarith : a - h ≤ 0),
      add_comm]
    congr 2 <;> ring
  · rw [abs_of_nonpos (by linarith : a + h ≤ 0), abs_of_nonpos (by linarith : a - h ≤ 0)]
    congr 2 <;> ring

lemma pair_lower {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u) :
    u ^ (3 / 2 : ℝ) * (2 + (v / u) ^ 2 / 2)
      ≤ (u + v) ^ (3 / 2 : ℝ) + (u - v) ^ (3 / 2 : ℝ) := by
  have t0 : 0 ≤ v / u := by positivity
  have t1 : v / u ≤ 1 := (div_le_one hu).2 hvu
  have e1 : u + v = u * (1 + v / u) := by field_simp
  have e2 : u - v = u * (1 - v / u) := by field_simp
  rw [e1, e2, Real.mul_rpow hu.le (by linarith), Real.mul_rpow hu.le (by linarith), ← mul_add]
  exact mul_le_mul_of_nonneg_left (two_point (by rw [abs_of_nonneg t0]; exact t1))
    (Real.rpow_nonneg hu.le _)

lemma lower_small {a h : ℝ} (ha : a ≠ 0) (hle : |h| ≤ |a|) :
    |a| ^ (3 / 2 : ℝ) * (|h| / |a|) ^ 2 / 4
      ≤ (|a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)) / 2 - |a| ^ (3 / 2 : ℝ) := by
  have := pair_lower (abs_pos.2 ha) (abs_nonneg h) hle
  rw [pair_eq hle]
  linarith

lemma lower_big {a h : ℝ} (hlt : |a| < |h|) :
    |h| ^ (3 / 2 : ℝ) / 4
      ≤ (|a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)) / 2 - |a| ^ (3 / 2 : ℝ) := by
  have hu : 0 < |h| := (abs_nonneg a).trans_lt hlt
  have h1 := pair_lower hu (abs_nonneg a) hlt.le
  have h2 := pair_eq hlt.le
  rw [add_comm a h, abs_sub_comm a h, h2]
  have t0 : 0 ≤ |a| / |h| := by positivity
  have t1 : |a| / |h| ≤ 1 := (div_le_one hu).2 hlt.le
  have e : |a| ^ (3 / 2 : ℝ) = |h| ^ (3 / 2 : ℝ) * (|a| / |h|) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hu.le t0]
    congr 1
    field_simp
  have s : (|a| / |h|) ^ (3 / 2 : ℝ) ≤ |a| / |h| := by
    calc (|a| / |h|) ^ (3 / 2 : ℝ) ≤ (|a| / |h|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' t0 t1 (by norm_num) (by norm_num)
      _ = |a| / |h| := Real.rpow_one _
  have w0 : 0 ≤ |h| ^ (3 / 2 : ℝ) := Real.rpow_nonneg hu.le _
  have h3 := mul_le_mul_of_nonneg_left s w0
  rw [← e] at h3
  have h4 : 0 ≤ |h| ^ (3 / 2 : ℝ) * (3 / 4 - |a| / |h| + (|a| / |h|) ^ 2 / 4) :=
    mul_nonneg w0 (by nlinarith)
  nlinarith

theorem lower_step_nonneg (a h : ℝ) :
    0 ≤ (|a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)) / 2 - |a| ^ (3 / 2 : ℝ) := by
  rcases le_or_gt |h| |a| with hle | hlt
  · by_cases ha : a = 0
    · subst ha
      have : h = 0 := by simpa using hle
      subst this
      simp
    · exact le_trans (by positivity) (lower_small ha hle)
  · exact le_trans (by positivity) (lower_big hlt)

theorem lower_step {a : ℝ} (h : ℝ) (ha1 : |a| ≤ 1) :
    1 / 4 * psi h
      ≤ (|a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)) / 2 - |a| ^ (3 / 2 : ℝ) := by
  rcases le_or_gt |h| |a| with hle | hlt
  · by_cases ha : a = 0
    · subst ha
      have : h = 0 := by simpa using hle
      subst this
      simp [psi_zero]
    · refine le_trans ?_ (lower_small ha hle)
      have hp := abs_pos.2 ha
      have w : |a| ^ 2 ≤ |a| ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp ha1 (by norm_num)
      have e : |a| ^ 2 * (|h| / |a|) ^ 2 = h ^ 2 := by
        rw [← mul_pow, ← sq_abs h]
        congr 1
        field_simp
      have := mul_le_mul_of_nonneg_right w (sq_nonneg (|h| / |a|))
      have := psi_le_sq h
      linarith
  · have := lower_big hlt
    have := psi_le_rpow h
    linarith

/-- Form without a restriction on a, ready for taking expectations. -/
theorem lower_step_all (a h : ℝ) :
    1 / 4 * (psi h * (1 - |a| ^ (3 / 2 : ℝ)))
      ≤ (|a + h| ^ (3 / 2 : ℝ) + |a - h| ^ (3 / 2 : ℝ)) / 2 - |a| ^ (3 / 2 : ℝ) := by
  have hp := psi_nonneg h
  rcases le_or_gt |a| 1 with h1 | h1
  · have := lower_step h h1
    have h2 : 0 ≤ psi h * |a| ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  · have := lower_step_nonneg a h
    have h2 : 1 ≤ |a| ^ (3 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    nlinarith

/-! ## 3. The series Psi and its twisted scaling -/

noncomputable def T (x y : ℝ) (j : ℕ) : ℝ :=
  (2 / 3) * (1 / 3) ^ j * psi (2 ^ j * (x + j * y))

noncomputable def Psi (x y : ℝ) : ℝ :=
  ∑' j : ℕ, (2 / 3) * (1 / 3) ^ j * psi (2 ^ j * (x + j * y))

lemma Psi_eq (x y : ℝ) : Psi x y = ∑' j : ℕ, T x y j := rfl

lemma T_nonneg (x y : ℝ) (j : ℕ) : 0 ≤ T x y j :=
  mul_nonneg (by positivity) (psi_nonneg _)

lemma two_rpow_lt : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
  have h : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  nlinarith

lemma T_le (x y : ℝ) (j : ℕ) :
    T x y j ≤ (2 / 3) * (|x| + |y|) ^ (3 / 2 : ℝ) *
      ((1 + (j : ℝ)) ^ 2 * ((2 : ℝ) ^ (3 / 2 : ℝ) / 3) ^ j) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have a1 : |x + j * y| ≤ (|x| + |y|) * (1 + j) := by
    calc |x + j * y| ≤ |x| + |j * y| := abs_add_le _ _
      _ = |x| + j * |y| := by rw [abs_mul, abs_of_nonneg hj]
      _ ≤ (|x| + |y|) * (1 + j) := by nlinarith [mul_nonneg hx hj]
  have a2 : (1 + (j : ℝ)) ^ (3 / 2 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have a3 : ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) = ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have w0 : 0 ≤ (|x| + |y|) ^ (3 / 2 : ℝ) := by positivity
  have a4 : |x + j * y| ^ (3 / 2 : ℝ) ≤ (|x| + |y|) ^ (3 / 2 : ℝ) * (1 + (j : ℝ)) ^ 2 := by
    calc |x + j * y| ^ (3 / 2 : ℝ) ≤ ((|x| + |y|) * (1 + j)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) a1 (by norm_num)
      _ = (|x| + |y|) ^ (3 / 2 : ℝ) * (1 + (j : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 w0
  have a5 : psi (2 ^ j * (x + j * y))
      ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ j * ((|x| + |y|) ^ (3 / 2 : ℝ) * (1 + (j : ℝ)) ^ 2) := by
    refine (psi_le_rpow _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ j),
      Real.mul_rpow (by positivity) (abs_nonneg _), a3]
    exact mul_le_mul_of_nonneg_left a4 (by positivity)
  calc T x y j ≤ (2 / 3) * (1 / 3) ^ j *
        (((2 : ℝ) ^ (3 / 2 : ℝ)) ^ j * ((|x| + |y|) ^ (3 / 2 : ℝ) * (1 + (j : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left a5 (by positivity)
    _ = _ := by
        rw [div_pow, div_pow, one_pow]
        ring

lemma summable_quad_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun j : ℕ => (1 + (j : ℝ)) ^ 2 * r ^ j) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have s0 := summable_geometric_of_lt_one h0 h1
  have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  exact ((s2.add (s1.mul_left 2)).add s0).congr (fun j => by ring)

lemma summable_T (x y : ℝ) : Summable (T x y) := by
  have h3 := two_rpow_lt
  refine Summable.of_nonneg_of_le (T_nonneg x y) (T_le x y) ?_
  exact (summable_quad_geom (by positivity) (by linarith)).mul_left _

theorem summable_Psi (x y : ℝ) :
    Summable (fun j : ℕ => (2 / 3 : ℝ) * (1 / 3) ^ j * psi (2 ^ j * (x + j * y))) :=
  summable_T x y

lemma Psi_nonneg (x y : ℝ) : 0 ≤ Psi x y := tsum_nonneg (T_nonneg x y)

lemma T_le_Psi (x y : ℝ) (j : ℕ) : T x y j ≤ Psi x y :=
  (summable_T x y).le_tsum j (fun i _ => T_nonneg x y i)

lemma T_shift (m : ℕ) (x y : ℝ) (i : ℕ) :
    T ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) (i + m) = (1 / 3) ^ m * T x y i := by
  have e : (2 : ℝ) ^ (i + m) * ((2 ^ m)⁻¹ * (x - m * y) + ((i + m : ℕ) : ℝ) * ((2 ^ m)⁻¹ * y))
      = 2 ^ i * (x + i * y) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  unfold T
  rw [e, pow_add]
  ring

lemma Psi_split (m : ℕ) (x y : ℝ) :
    Psi ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y)
      = ∑ j ∈ Finset.range m, T ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) j
        + (1 / 3) ^ m * Psi x y := by
  rw [Psi_eq, Psi_eq, ← Summable.sum_add_tsum_nat_add m (summable_T _ _), ← tsum_mul_left]
  congr 1
  exact tsum_congr (T_shift m x y)

theorem Psi_scale_ge (m : ℕ) (x y : ℝ) :
    (1 / 3) ^ m * Psi x y ≤ Psi ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) := by
  rw [Psi_split]
  have : 0 ≤ ∑ j ∈ Finset.range m, T ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) j :=
    Finset.sum_nonneg (fun j _ => T_nonneg _ _ _)
  linarith

lemma sq_le_psi (u : ℝ) : u ^ 2 ≤ (1 + |u|) * psi u := by
  have hu := abs_nonneg u
  unfold psi
  rcases min_choice (u ^ 2) (|u| ^ (3 / 2 : ℝ)) with h | h
  · rw [h]
    nlinarith [mul_nonneg hu (sq_nonneg u)]
  · rw [h]
    have e : u ^ 2 = |u| ^ (3 / 2 : ℝ) * √|u| := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num), ← sq_abs,
        ← Real.rpow_natCast]
      norm_num
    have s : √|u| ≤ 1 + |u| := by
      nlinarith [Real.sq_sqrt hu, sq_nonneg (√|u| - 1), Real.sqrt_nonneg |u|]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right s (Real.rpow_nonneg hu _)

lemma sq_add_sq_le_Psi {K x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    x ^ 2 + y ^ 2 ≤ 14 * (1 + K) * Psi x y := by
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  have hP := Psi_nonneg x y
  have t0 := T_le_Psi x y 0
  have t1 := T_le_Psi x y 1
  simp only [T, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    mul_one] at t0 t1
  have s0 := sq_le_psi x
  have s1 := sq_le_psi (2 * (x + y))
  have p0 := psi_nonneg x
  have p1 := psi_nonneg (2 * (x + y))
  have b1 : |2 * (x + y)| ≤ 4 * K := by
    rw [abs_mul, abs_two]
    have := abs_add_le x y
    linarith
  have u0 : x ^ 2 ≤ (1 + K) * (3 / 2 * Psi x y) := by
    refine s0.trans ?_
    exact mul_le_mul (by linarith) (by linarith) p0 (by linarith)
  have u1 : (2 * (x + y)) ^ 2 ≤ (1 + 4 * K) * (9 / 2 * Psi x y) := by
    refine s1.trans ?_
    exact mul_le_mul (by linarith) (by linarith) p1 (by linarith)
  have hKP := mul_nonneg hK hP
  nlinarith [sq_nonneg (2 * x + y)]

lemma T_low (j k : ℕ) (x y : ℝ) :
    T ((2 ^ (j + k))⁻¹ * (x - (j + k : ℕ) * y)) ((2 ^ (j + k))⁻¹ * y) j
      ≤ (1 / 3) ^ (j + k) * ((x ^ 2 + y ^ 2) * ((1 + (k : ℝ)) ^ 2 * (3 / 4) ^ k)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (2 : ℝ) ^ j * ((2 ^ (j + k))⁻¹ * (x - (j + k : ℕ) * y) + j * ((2 ^ (j + k))⁻¹ * y))
      = (2 ^ k)⁻¹ * (x - k * y) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  have c : (x - k * y) ^ 2 ≤ (x ^ 2 + y ^ 2) * (1 + (k : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (k * x + y), mul_nonneg hk (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have q : ((2 : ℝ) ^ k)⁻¹ ^ 2 = (1 / 4) ^ k := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
    norm_num
  have g : (1 / 3 : ℝ) ^ k * (3 / 4) ^ k = (1 / 4) ^ k := by
    rw [← mul_pow]
    norm_num
  have p : psi ((2 ^ k)⁻¹ * (x - k * y))
      ≤ (1 / 4) ^ k * ((x ^ 2 + y ^ 2) * (1 + (k : ℝ)) ^ 2) := by
    refine (psi_le_sq _).trans ?_
    rw [mul_pow, q]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  unfold T
  rw [e]
  calc (2 / 3) * (1 / 3) ^ j * psi ((2 ^ k)⁻¹ * (x - k * y))
      ≤ 1 * (1 / 3) ^ j * ((1 / 4) ^ k * ((x ^ 2 + y ^ 2) * (1 + (k : ℝ)) ^ 2)) := by
        refine mul_le_mul ?_ p (psi_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
        rw [← g, pow_add]
        ring

lemma sum_low_le (m : ℕ) (x y : ℝ) :
    ∑ j ∈ Finset.range m, T ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) j
      ≤ (1 / 3) ^ m * ((x ^ 2 + y ^ 2) * ∑' k : ℕ, (1 + (k : ℝ)) ^ 2 * (3 / 4 : ℝ) ^ k) := by
  have hs := summable_quad_geom (r := 3 / 4) (by norm_num) (by norm_num)
  let g : ℕ → ℝ := fun k => (1 + (k : ℝ)) ^ 2 * (3 / 4 : ℝ) ^ k
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have h1 : ∀ j ∈ Finset.range m, T ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) j
      ≤ (1 / 3) ^ m * ((x ^ 2 + y ^ 2) * g (m - 1 - j + 1)) := by
    intro j hj
    have hjm := Finset.mem_range.1 hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hjm
    have hk : j + k + 1 - 1 - j + 1 = k + 1 := by omega
    rw [hk]
    exact T_low j (k + 1) x y
  have h2 : ∑ j ∈ Finset.range m, g (m - 1 - j + 1) ≤ ∑' k, g k := by
    rw [Finset.sum_range_reflect (fun k => g (k + 1)) m]
    have h3 := hs.sum_le_tsum (Finset.range (m + 1)) (fun k _ => hg0 k)
    rw [Finset.sum_range_succ'] at h3
    have := hg0 0
    exact le_trans (by linarith) h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

theorem Psi_scale_le (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (x y : ℝ), |x| ≤ K → |y| ≤ K →
    Psi ((2 ^ m)⁻¹ * (x - m * y)) ((2 ^ m)⁻¹ * y) ≤ C * ((1 / 3) ^ m * Psi x y) := by
  have hS : 0 ≤ ∑' k : ℕ, (1 + (k : ℝ)) ^ 2 * (3 / 4 : ℝ) ^ k :=
    tsum_nonneg (fun k => by positivity)
  generalize hSd : ∑' k : ℕ, (1 + (k : ℝ)) ^ 2 * (3 / 4 : ℝ) ^ k = S at hS
  refine ⟨14 * (1 + |K|) * S + 1, by positivity, fun m x y hx hy => ?_⟩
  have h1 := sum_low_le m x y
  rw [hSd] at h1
  have h2 := sq_add_sq_le_Psi (hx.trans (le_abs_self K)) (hy.trans (le_abs_self K))
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hS)
    (by positivity : (0 : ℝ) ≤ (1 / 3) ^ m)
  rw [Psi_split]
  calc _ ≤ (1 / 3) ^ m * (14 * (1 + |K|) * Psi x y * S) + (1 / 3) ^ m * Psi x y := by linarith
    _ = _ := by ring

theorem Psi_nilpotent_le (x y : ℝ) : Psi y 0 ≤ 16 * Psi x y := by
  have hs := summable_T x y
  have hs1 : Summable (fun j => T x y (j + 1)) := (summable_nat_add_iff 1).2 hs
  have h1 : ∀ j, T y 0 j ≤ 12 * T x y (j + 1) + 4 * T x y j := by
    intro j
    have e : (2 : ℝ) ^ j * (y + j * 0)
        = 2 ^ j * (x + (j + 1 : ℕ) * y) + -(2 ^ j * (x + j * y)) := by
      push_cast
      ring
    have a1 := psi_add_le (2 ^ j * (x + (j + 1 : ℕ) * y)) (-(2 ^ j * (x + j * y)))
    rw [← e, psi_neg] at a1
    have a2 : psi (2 ^ j * (x + (j + 1 : ℕ) * y)) ≤ psi (2 ^ (j + 1) * (x + (j + 1 : ℕ) * y)) := by
      refine psi_mono ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ j),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (j + 1))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    have a3 : psi (2 ^ j * (y + j * 0)) ≤ 4 * (psi (2 ^ (j + 1) * (x + (j + 1 : ℕ) * y))
        + psi (2 ^ j * (x + j * y))) := by linarith
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ (2 / 3) * (1 / 3) ^ j)
    unfold T
    rw [pow_succ (1 / 3 : ℝ) j]
    linarith
  have h2 : ∑' j, T x y (j + 1) ≤ Psi x y := by
    have := hs.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at this
    have := T_nonneg x y 0
    rw [Psi_eq]
    linarith
  calc Psi y 0 ≤ ∑' j, (12 * T x y (j + 1) + 4 * T x y j) :=
        (summable_T y 0).tsum_le_tsum h1 ((hs1.mul_left 12).add (hs.mul_left 4))
    _ = 12 * ∑' j, T x y (j + 1) + 4 * Psi x y := by
        rw [(hs1.mul_left 12).tsum_add (hs.mul_left 4), tsum_mul_left, tsum_mul_left, Psi_eq]
    _ ≤ 16 * Psi x y := by linarith

/-! ## 4. Sums of independent symmetric random variables -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma identDistrib_pair_neg [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hXY : IndepFun X Y μ) (hY : IdentDistrib Y (fun ω => -Y ω) μ μ) :
    IdentDistrib (fun ω => (X ω, Y ω)) (fun ω => (X ω, -Y ω)) μ μ := by
  have hY1 := hY.aemeasurable_fst
  have hY2 := hY.aemeasurable_snd
  have hn : IndepFun X (fun ω => -Y ω) μ := hXY.comp measurable_id measurable_neg
  refine ⟨hX.prodMk hY1, hX.prodMk hY2, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX hY1).1 hXY,
    (indepFun_iff_map_prod_eq_prod_map_map hX hY2).1 hn, hY.map_eq]

lemma integral_symmetrize [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : AEMeasurable X μ)
    (hXY : IndepFun X Y μ) (hY : IdentDistrib Y (fun ω => -Y ω) μ μ) {G : ℝ → ℝ}
    (hG : Continuous G) (hi : Integrable (fun ω => G (X ω + Y ω)) μ) :
    Integrable (fun ω => (G (X ω + Y ω) + G (X ω - Y ω)) / 2) μ ∧
      ∫ ω, G (X ω + Y ω) ∂μ = ∫ ω, (G (X ω + Y ω) + G (X ω - Y ω)) / 2 ∂μ := by
  have hu : Measurable (fun q : ℝ × ℝ => G (q.1 + q.2)) :=
    (hG.comp (continuous_fst.add continuous_snd)).measurable
  have hid := (identDistrib_pair_neg hX hXY hY).comp hu
  have e : (fun q : ℝ × ℝ => G (q.1 + q.2)) ∘ (fun ω => (X ω, -Y ω))
      = fun ω => G (X ω - Y ω) := by
    funext ω
    simp [sub_eq_add_neg]
  rw [e] at hid
  have hi2 : Integrable (fun ω => G (X ω - Y ω)) μ := hid.integrable_iff.1 hi
  have hI : ∫ ω, G (X ω + Y ω) ∂μ = ∫ ω, G (X ω - Y ω) ∂μ := hid.integral_eq
  refine ⟨(hi.add hi2).div_const 2, ?_⟩
  rw [integral_div, integral_add hi hi2, ← hI]
  ring

lemma integrable_rpow_abs {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) :
    Integrable (fun ω => |X ω| ^ (3 / 2 : ℝ)) μ := by
  have h := hX.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by norm_num)] at h
  exact h

lemma integrable_psi {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) :
    Integrable (fun ω => psi (X ω)) μ := by
  refine (integrable_rpow_abs hX).mono' (psi_continuous.comp_aestronglyMeasurable hX.1) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg _)]
  exact psi_le_rpow _

lemma Q_continuous : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (3 / 4 : ℝ)) :=
  (continuous_const.add (continuous_pow 2)).rpow_const (fun x => Or.inr (by norm_num))

lemma Q_le (u : ℝ) : (1 + u ^ 2) ^ (3 / 4 : ℝ) ≤ 1 + |u| ^ (3 / 2 : ℝ) := by
  have := rpow_add_le' (zero_le_one) (sq_nonneg u)
  rwa [Real.one_rpow, sq_rpow] at this

lemma rpow_le_Q (u : ℝ) : |u| ^ (3 / 2 : ℝ) ≤ (1 + u ^ 2) ^ (3 / 4 : ℝ) := by
  rw [← sq_rpow]
  exact Real.rpow_le_rpow (sq_nonneg u) (by linarith) (by norm_num)

lemma integrable_Q [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) :
    Integrable (fun ω => (1 + X ω ^ 2) ^ (3 / 4 : ℝ)) μ := by
  refine ((integrable_const (1 : ℝ)).add (integrable_rpow_abs hX)).mono'
    (Q_continuous.comp_aestronglyMeasurable hX.1) ?_
  refine Filter.Eventually.of_forall (fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Q_le _

theorem upper_step_integral [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) (hYL : MemLp Y (ENNReal.ofReal (3 / 2)) μ)
    (hXY : IndepFun X Y μ) (hY : IdentDistrib Y (fun ω => -Y ω) μ μ) :
    ∫ ω, (1 + (X ω + Y ω) ^ 2) ^ (3 / 4 : ℝ) ∂μ
      ≤ ∫ ω, (1 + X ω ^ 2) ^ (3 / 4 : ℝ) ∂μ + ∫ ω, psi (Y ω) ∂μ := by
  obtain ⟨h1, h2⟩ := integral_symmetrize hX.1.aemeasurable hXY hY Q_continuous
    (integrable_Q (hX.add hYL))
  rw [h2, ← integral_add (integrable_Q hX) (integrable_psi hYL)]
  exact integral_mono h1 ((integrable_Q hX).add (integrable_psi hYL))
    (fun ω => upper_step (X ω) (Y ω))

lemma rpow_abs_continuous : Continuous (fun u : ℝ => |u| ^ (3 / 2 : ℝ)) :=
  continuous_abs.rpow_const (fun x => Or.inr (by norm_num))

theorem lower_step_integral_nonneg [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) (hYL : MemLp Y (ENNReal.ofReal (3 / 2)) μ)
    (hXY : IndepFun X Y μ) (hY : IdentDistrib Y (fun ω => -Y ω) μ μ) :
    ∫ ω, |X ω| ^ (3 / 2 : ℝ) ∂μ ≤ ∫ ω, |X ω + Y ω| ^ (3 / 2 : ℝ) ∂μ := by
  obtain ⟨h1, h2⟩ := integral_symmetrize hX.1.aemeasurable hXY hY rpow_abs_continuous
    (integrable_rpow_abs (hX.add hYL))
  rw [h2]
  refine integral_mono (integrable_rpow_abs hX) h1 (fun ω => ?_)
  have := lower_step_nonneg (X ω) (Y ω)
  simp only
  linarith

theorem lower_step_integral [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal (3 / 2)) μ) (hYL : MemLp Y (ENNReal.ofReal (3 / 2)) μ)
    (hXY : IndepFun X Y μ) (hY : IdentDistrib Y (fun ω => -Y ω) μ μ) :
    1 / 4 * ((∫ ω, psi (Y ω) ∂μ) * (1 - ∫ ω, |X ω| ^ (3 / 2 : ℝ) ∂μ))
      ≤ ∫ ω, |X ω + Y ω| ^ (3 / 2 : ℝ) ∂μ - ∫ ω, |X ω| ^ (3 / 2 : ℝ) ∂μ := by
  obtain ⟨h1, h2⟩ := integral_symmetrize hX.1.aemeasurable hXY hY rpow_abs_continuous
    (integrable_rpow_abs (hX.add hYL))
  have iX := integrable_rpow_abs hX
  have iY := integrable_psi hYL
  have i1 : Integrable (fun ω => 1 - |X ω| ^ (3 / 2 : ℝ)) μ := (integrable_const 1).sub iX
  have ind : IndepFun (fun ω => psi (Y ω)) (fun ω => 1 - |X ω| ^ (3 / 2 : ℝ)) μ :=
    hXY.symm.comp psi_continuous.measurable
      (measurable_const.sub rpow_abs_continuous.measurable)
  have iP : Integrable (fun ω => psi (Y ω) * (1 - |X ω| ^ (3 / 2 : ℝ))) μ :=
    ind.integrable_mul iY i1
  have eP : ∫ ω, psi (Y ω) * (1 - |X ω| ^ (3 / 2 : ℝ)) ∂μ
      = (∫ ω, psi (Y ω) ∂μ) * (1 - ∫ ω, |X ω| ^ (3 / 2 : ℝ) ∂μ) := by
    rw [ind.integral_fun_mul_eq_mul_integral iY.1 i1.1, integral_sub (integrable_const 1) iX]
    simp
  rw [h2, ← eP, ← integral_const_mul, ← integral_sub h1 iX]
  exact integral_mono (iP.const_mul _) (h1.sub iX) (fun ω => lower_step_all (X ω) (Y ω))

variable {ι : Type*} {ξ : ι → Ω → ℝ}

lemma indep_sum [IsProbabilityMeasure μ] (hind : iIndepFun ξ μ)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal (3 / 2)) μ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    IndepFun (fun ω => ∑ j ∈ s, ξ j ω) (ξ i) μ := by
  have h := hind.indepFun_finsetSum_of_notMem₀ (fun j => (hL j).1.aemeasurable) hi
  have e : (∑ j ∈ s, ξ j) = fun ω => ∑ j ∈ s, ξ j ω := by
    funext ω
    simp
  rwa [e] at h

theorem moment_upper [IsProbabilityMeasure μ] (hind : iIndepFun ξ μ)
    (hsymm : ∀ i, IdentDistrib (ξ i) (fun ω => -ξ i ω) μ μ)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal (3 / 2)) μ) (s : Finset ι) :
    ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ ≤ 1 + ∑ i ∈ s, ∫ ω, psi (ξ i ω) ∂μ := by
  classical
  have hS : ∀ t : Finset ι, MemLp (fun ω => ∑ i ∈ t, ξ i ω) (ENNReal.ofReal (3 / 2)) μ :=
    fun t => memLp_finsetSum t (fun i _ => hL i)
  have key : ∫ ω, (1 + (∑ i ∈ s, ξ i ω) ^ 2) ^ (3 / 4 : ℝ) ∂μ
      ≤ 1 + ∑ i ∈ s, ∫ ω, psi (ξ i ω) ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h := upper_step_integral (hS s) (hL i) (indep_sum hind hL hi) (hsymm i)
      have e : ∀ ω, ∑ j ∈ insert i s, ξ j ω = ∑ j ∈ s, ξ j ω + ξ i ω := fun ω => by
        rw [Finset.sum_insert hi, add_comm]
      simp only [e]
      rw [Finset.sum_insert hi]
      linarith
  exact (integral_mono (integrable_rpow_abs (hS s)) (integrable_Q (hS s))
    (fun ω => rpow_le_Q _)).trans key

/-- Quantitative lower estimate, with no smallness hypothesis. -/
theorem moment_lower_mul [IsProbabilityMeasure μ] (hind : iIndepFun ξ μ)
    (hsymm : ∀ i, IdentDistrib (ξ i) (fun ω => -ξ i ω) μ μ)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal (3 / 2)) μ) (s : Finset ι) :
    (∑ i ∈ s, ∫ ω, psi (ξ i ω) ∂μ) * (1 - ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ)
      ≤ 4 * ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ := by
  classical
  have hS : ∀ t : Finset ι, MemLp (fun ω => ∑ i ∈ t, ξ i ω) (ENNReal.ofReal (3 / 2)) μ :=
    fun t => memLp_finsetSum t (fun i _ => hL i)
  have hq : ∀ i, 0 ≤ ∫ ω, psi (ξ i ω) ∂μ := fun i => integral_nonneg (fun ω => psi_nonneg _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hin := indep_sum hind hL hi
    have h1 := lower_step_integral (hS s) (hL i) hin (hsymm i)
    have h2 := lower_step_integral_nonneg (hS s) (hL i) hin (hsymm i)
    have e : ∀ ω, ∑ j ∈ insert i s, ξ j ω = ∑ j ∈ s, ξ j ω + ξ i ω := fun ω => by
      rw [Finset.sum_insert hi, add_comm]
    simp only [e]
    rw [Finset.sum_insert hi]
    have hA : 0 ≤ ∑ j ∈ s, ∫ ω, psi (ξ j ω) ∂μ := Finset.sum_nonneg (fun j _ => hq j)
    have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg (hq i) hA)
    linarith

theorem moment_lower [IsProbabilityMeasure μ] (hind : iIndepFun ξ μ)
    (hsymm : ∀ i, IdentDistrib (ξ i) (fun ω => -ξ i ω) μ μ)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal (3 / 2)) μ) (s : Finset ι)
    (h : ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ ≤ 1 / 2) :
    ∑ i ∈ s, ∫ ω, psi (ξ i ω) ∂μ ≤ 4 := by
  have h1 := moment_lower_mul hind hsymm hL s
  have hA : 0 ≤ ∑ j ∈ s, ∫ ω, psi (ξ j ω) ∂μ :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun ω => psi_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h hA
  linarith

end Moments

/-! ## 5. The concrete model inside L_{3/2}(0,1) -/

section Model

theorem moment_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*}
    {ξ : ι → Ω → ℝ} [IsProbabilityMeasure μ] (hind : iIndepFun ξ μ)
    (hsymm : ∀ i, IdentDistrib (ξ i) (fun ω => -ξ i ω) μ μ)
    (hL : ∀ i, MemLp (ξ i) (ENNReal.ofReal (3 / 2)) μ) {s t : Finset ι} (hst : s ⊆ t) :
    ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ ≤ ∫ ω, |∑ i ∈ t, ξ i ω| ^ (3 / 2 : ℝ) ∂μ := by
  classical
  have key : ∀ u : Finset ι, ∫ ω, |∑ i ∈ s, ξ i ω| ^ (3 / 2 : ℝ) ∂μ
      ≤ ∫ ω, |∑ i ∈ s ∪ u, ξ i ω| ^ (3 / 2 : ℝ) ∂μ := by
    intro u
    induction u using Finset.induction_on with
    | empty => rw [Finset.union_empty]
    | insert i u _ ih =>
      rw [Finset.union_insert]
      by_cases hi : i ∈ s ∪ u
      · rwa [Finset.insert_eq_of_mem hi]
      · refine ih.trans ?_
        have h := lower_step_integral_nonneg (memLp_finsetSum (s ∪ u) (fun i _ => hL i)) (hL i)
          (indep_sum hind hL hi) (hsymm i)
        have e : ∀ ω, ∑ j ∈ insert i (s ∪ u), ξ j ω = ∑ j ∈ s ∪ u, ξ j ω + ξ i ω := fun ω => by
          rw [Finset.sum_insert hi, add_comm]
        simp only [e]
        exact h
  have h := key t
  rwa [Finset.union_eq_right.2 hst] at h

/-- Half of the geometric law on the level j. -/
noncomputable def nuHalf : Measure ℕ :=
  Measure.sum (fun j : ℕ => ENNReal.ofReal ((1 / 3) * (1 / 3) ^ j) • Measure.dirac j)

/-- The law of (sign, level). -/
noncomputable def nu : Measure (Bool × ℕ) := nuHalf.map (Prod.mk true) + nuHalf.map (Prod.mk false)

lemma nuHalf_univ : nuHalf Set.univ = ENNReal.ofReal (1 / 2) := by
  have hs : Summable (fun j : ℕ => (1 / 3 : ℝ) * (1 / 3) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  unfold nuHalf
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

instance nu_prob : IsProbabilityMeasure nu := by
  refine ⟨?_⟩
  unfold nu
  rw [Measure.add_apply, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
    Set.preimage_univ, nuHalf_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def flipSign (k : Bool × ℕ) : Bool × ℕ := (!k.1, k.2)

lemma nu_flip : nu.map flipSign = nu := by
  have hf : Measurable flipSign := measurable_of_countable _
  unfold nu
  rw [Measure.map_add _ _ hf, Measure.map_map hf measurable_prodMk_left,
    Measure.map_map hf measurable_prodMk_left, add_comm]
  rfl

/-- The value of x X + y Y at (sign, level). -/
noncomputable def F (x y : ℝ) (k : Bool × ℕ) : ℝ :=
  (if k.1 then 1 else -1) * (2 ^ k.2 * (x + k.2 * y))

lemma F_measurable (x y : ℝ) : Measurable (F x y) := measurable_of_countable _

lemma F_flip (x y : ℝ) (k : Bool × ℕ) : F x y (flipSign k) = -F x y k := by
  obtain ⟨b, j⟩ := k
  cases b <;> simp [F, flipSign]

lemma F_linear (x y : ℝ) (k : Bool × ℕ) : F x y k = x * F 1 0 k + y * F 0 1 k := by
  unfold F
  ring

lemma rpow_le_one_add_psi (u : ℝ) : |u| ^ (3 / 2 : ℝ) ≤ 1 + psi u := by
  have hp := psi_nonneg u
  rcases le_total |u| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg u) h (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  · have h1 : |u| ^ (3 / 2 : ℝ) ≤ u ^ 2 := by
      rw [← sq_abs, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    have h2 : |u| ^ (3 / 2 : ℝ) ≤ psi u := le_min h1 le_rfl
    linarith

lemma integrable_nuHalf {G : ℕ → ℝ} (h : Summable (fun j : ℕ => (1 / 3) * (1 / 3) ^ j * |G j|)) :
    Integrable G nuHalf := by
  refine integrable_sum_dirac (fun j => ENNReal.ofReal_ne_top) (h.congr (fun j => ?_))
  rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs]

lemma integral_nuHalf (G : ℕ → ℝ) : ∫ j, G j ∂nuHalf = ∑' j : ℕ, (1 / 3) * (1 / 3) ^ j * G j := by
  unfold nuHalf
  rw [integral_sum_dirac (fun j => ENNReal.ofReal_ne_top)]
  refine tsum_congr (fun j => ?_)
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma summable_moment (x y : ℝ) : Summable (fun j : ℕ =>
    (1 / 3) * (1 / 3) ^ j * |(|2 ^ j * (x + j * y)| ^ (3 / 2 : ℝ))|) := by
  have hs : Summable (fun j : ℕ => (1 / 3 : ℝ) * (1 / 3) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (hs.add ((summable_T x y).mul_left (1 / 2)))
  have h0 : 0 ≤ |2 ^ j * (x + j * y)| ^ (3 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg h0]
  have h := mul_le_mul_of_nonneg_left (rpow_le_one_add_psi (2 ^ j * (x + j * y)))
    (by positivity : (0 : ℝ) ≤ (1 / 3) * (1 / 3) ^ j)
  refine h.trans (le_of_eq ?_)
  unfold T
  ring

lemma F_memLp (x y : ℝ) : MemLp (F x y) (ENNReal.ofReal (3 / 2)) nu := by
  rw [← integrable_norm_rpow_iff (F_measurable x y).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have hm : Measurable (fun k => ‖F x y k‖ ^ (3 / 2 : ℝ)) := measurable_of_countable _
  have hi := integrable_nuHalf (summable_moment x y)
  unfold nu
  refine Integrable.add_measure ?_ ?_
  · rw [integrable_map_measure hm.aestronglyMeasurable measurable_prodMk_left.aemeasurable]
    refine hi.congr (Filter.Eventually.of_forall (fun j => ?_))
    simp [F]
  · rw [integrable_map_measure hm.aestronglyMeasurable measurable_prodMk_left.aemeasurable]
    refine hi.congr (Filter.Eventually.of_forall (fun j => ?_))
    simp [F]

lemma integral_psi_F (x y : ℝ) : ∫ k, psi (F x y k) ∂nu = Psi x y := by
  have hm : Measurable (fun k => psi (F x y k)) := measurable_of_countable _
  have hi : Integrable (fun k => psi (F x y k)) nu := integrable_psi (F_memLp x y)
  unfold nu at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable,
    integral_nuHalf, integral_nuHalf]
  have e1 : ∀ j : ℕ, psi (F x y (true, j)) = psi (2 ^ j * (x + j * y)) := fun j => by simp [F]
  have e2 : ∀ j : ℕ, psi (F x y (false, j)) = psi (2 ^ j * (x + j * y)) := fun j => by
    rw [← psi_neg]
    simp [F]
  simp only [e1, e2]
  rw [← two_mul, ← tsum_mul_left]
  refine tsum_congr (fun j => ?_)
  ring

lemma exists_unit_map {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (m : Measure Y) [IsProbabilityMeasure m] :
    ∃ w : ℝ → Y, Measurable w ∧ (volume.restrict (Set.Ioo (0 : ℝ) 1)).map w = m := by
  obtain ⟨f, hf, hm⟩ := m.exists_measurable_map_eq
  have hp : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have hfp : Measurable (fun t => f (Set.projIcc (0 : ℝ) 1 zero_le_one t)) := hf.comp hp
  refine ⟨fun t => f (Set.projIcc 0 1 zero_le_one t), hfp, ?_⟩
  have h1 : volume.restrict (Set.Ioo (0 : ℝ) 1)
      = (volume : Measure unitInterval).map Subtype.val := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  have h2 : (fun t => f (Set.projIcc (0 : ℝ) 1 zero_le_one t)) ∘ Subtype.val = f := by
    funext u
    exact congrArg f (Set.projIcc_val zero_le_one u)
  rw [h1, Measure.map_map hfp measurable_subtype_coe, h2, hm]

instance unit_prob : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

instance fact32 : Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ)) :=
  ⟨ENNReal.one_le_ofReal.2 (by norm_num)⟩

lemma toLp_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} {ζ : ι → Ω → ℝ}
    (h : ∀ i, MemLp (ζ i) (ENNReal.ofReal (3 / 2)) μ) (s : Finset ι) :
    ∑ i ∈ s, (h i).toLp (ζ i)
      = (memLp_finsetSum s (fun i _ => h i)).toLp (fun ω => ∑ i ∈ s, ζ i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : MemLp (0 : Ω → ℝ) (ENNReal.ofReal (3 / 2)) μ := MemLp.zero
    rw [Finset.sum_empty, ← MemLp.toLp_zero h0]
    refine MemLp.toLp_congr h0 _ (Filter.Eventually.of_forall (fun ω => ?_))
    exact (Finset.sum_empty (f := fun i => ζ i ω)).symm
  | insert i s hi ih =>
    have h1 := memLp_finsetSum s (fun i _ => h i)
    rw [Finset.sum_insert hi, ih, ← MemLp.toLp_add (h i) h1]
    refine MemLp.toLp_congr ((h i).add h1) _ (Filter.Eventually.of_forall (fun ω => ?_))
    exact (Finset.sum_insert (f := fun i => ζ i ω) hi).symm

lemma norm_toLp_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : Ω → ℝ}
    (h : MemLp H (ENNReal.ofReal (3 / 2)) μ) :
    ‖h.toLp H‖ ^ (3 / 2 : ℝ) = ∫ ω, |H ω| ^ (3 / 2 : ℝ) ∂μ := by
  have h0 : 0 ≤ ∫ ω, |H ω| ^ (3 / 2 : ℝ) ∂μ :=
    integral_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  rw [Lp.norm_toLp, h.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_rpow h0 (by norm_num)]

theorem exists_model : ∃ f g : ℕ → OMA.S_mo_501037.Lp01 (3/2),
    (∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      ‖∑ i ∈ s, (x i • f i + y i • g i)‖ ^ (3/2:ℝ) ≤ 1 + ∑ i ∈ s, Psi (x i) (y i)) ∧
    (∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      ‖∑ i ∈ s, (x i • f i + y i • g i)‖ ^ (3/2:ℝ) ≤ 1/2 → ∑ i ∈ s, Psi (x i) (y i) ≤ 4) ∧
    (∀ (s t : Finset ℕ) (x y : ℕ → ℝ), s ⊆ t →
      ‖∑ i ∈ s, (x i • f i + y i • g i)‖ ≤ ‖∑ i ∈ t, (x i • f i + y i • g i)‖) := by
  obtain ⟨w, hw, hwm⟩ := exists_unit_map (Measure.infinitePi (fun _ : ℕ => nu))
  set P := volume.restrict (Set.Ioo (0 : ℝ) 1) with hP
  have hZ : ∀ n, Measurable (fun t => w t n) := fun n => (measurable_pi_apply n).comp hw
  have hlaw : ∀ n, P.map (fun t => w t n) = nu := fun n => by
    have h := Measure.infinitePi_map_eval (fun _ : ℕ => nu) n
    rw [← hwm, Measure.map_map (measurable_pi_apply n) hw] at h
    exact h
  have hindZ : iIndepFun (fun n t => w t n) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hZ]
    simp only [hlaw]
    exact hwm
  have hmem : ∀ (x y : ℝ) (n : ℕ),
      MemLp (fun t => F x y (w t n)) (ENNReal.ofReal (3 / 2)) P := fun x y n => by
    have h := F_memLp x y
    rw [← hlaw n, memLp_map_measure_iff (F_measurable x y).aestronglyMeasurable
      (hZ n).aemeasurable] at h
    exact h
  have hind : ∀ x y : ℕ → ℝ, iIndepFun (fun n t => F (x n) (y n) (w t n)) P := fun x y =>
    hindZ.comp (fun n => F (x n) (y n)) (fun n => F_measurable _ _)
  have hsymm : ∀ (x y : ℝ) (n : ℕ),
      IdentDistrib (fun t => F x y (w t n)) (fun t => -F x y (w t n)) P P := fun x y n => by
    have hf : Measurable flipSign := measurable_of_countable _
    have h : IdentDistrib (fun t => w t n) (fun t => flipSign (w t n)) P P := by
      refine ⟨(hZ n).aemeasurable, (hf.comp (hZ n)).aemeasurable, ?_⟩
      have e := Measure.map_map (μ := P) hf (hZ n)
      rw [hlaw n, nu_flip] at e
      rw [hlaw n]
      exact e
    have h2 := h.comp (F_measurable x y)
    have e : F x y ∘ (fun t => flipSign (w t n)) = fun t => -F x y (w t n) :=
      funext (fun t => F_flip x y (w t n))
    rw [e] at h2
    exact h2
  have hpsi : ∀ (x y : ℝ) (n : ℕ), ∫ t, psi (F x y (w t n)) ∂P = Psi x y := fun x y n => by
    rw [← integral_psi_F, ← hlaw n, integral_map (hZ n).aemeasurable
      (measurable_of_countable (fun k => psi (F x y k))).aestronglyMeasurable]
  have hsum : ∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      ∑ i ∈ s, (x i • (hmem 1 0 i).toLp _ + y i • (hmem 0 1 i).toLp _)
        = (memLp_finsetSum s (fun i _ => hmem (x i) (y i) i)).toLp
          (fun t => ∑ i ∈ s, F (x i) (y i) (w t i)) := fun s x y => by
    rw [← toLp_sum (fun i => hmem (x i) (y i) i) s]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun t =>
      (F_linear (x i) (y i) (w t i)).symm))
  have hnorm : ∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      ‖∑ i ∈ s, (x i • (hmem 1 0 i).toLp _ + y i • (hmem 0 1 i).toLp _)‖ ^ (3 / 2 : ℝ)
        = ∫ t, |∑ i ∈ s, F (x i) (y i) (w t i)| ^ (3 / 2 : ℝ) ∂P := fun s x y => by
    rw [hsum]
    exact norm_toLp_rpow _
  refine ⟨fun n => (hmem 1 0 n).toLp _, fun n => (hmem 0 1 n).toLp _, ?_, ?_, ?_⟩
  · intro s x y
    have h := moment_upper (hind x y) (fun i => hsymm (x i) (y i) i)
      (fun i => hmem (x i) (y i) i) s
    simp only [hpsi] at h
    rw [hnorm]
    exact h
  · intro s x y hs
    rw [hnorm] at hs
    have h := moment_lower (hind x y) (fun i => hsymm (x i) (y i) i)
      (fun i => hmem (x i) (y i) i) s hs
    simp only [hpsi] at h
    exact h
  · intro s t x y hst
    have h := moment_mono (hind x y) (fun i => hsymm (x i) (y i) i)
      (fun i => hmem (x i) (y i) i) hst
    rw [← hnorm, ← hnorm] at h
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h

end Model

end H2


namespace OMA.S_mo_501037.H3

/-! ## 1. Parity of the codimension -/

theorem even_codim {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V →ₗ[ℝ] V)
    (hN : LinearMap.ker N = LinearMap.range N) (W : Submodule ℝ V)
    (hW : ∀ w ∈ W, N w ∈ W) (hWk : LinearMap.ker N ⊓ W = W.map N)
    (Th : W →ₗ[ℝ] V) (hTi : Function.Injective Th)
    (hT : ∀ w : W, Th ⟨N w, hW w w.2⟩ = N (Th w))
    [FiniteDimensional ℝ (V ⧸ LinearMap.range Th)] :
    Even (Module.finrank ℝ (V ⧸ LinearMap.range Th)) := by
  have hNN : ∀ v, N (N v) = 0 := fun v => by
    have h : N v ∈ LinearMap.ker N := by rw [hN]; exact LinearMap.mem_range_self N v
    exact h
  have hR : LinearMap.range Th ≤ (LinearMap.range Th).comap N := by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨N w, hW w w.2⟩, hT w⟩
  let Nb := (LinearMap.range Th).mapQ (LinearMap.range Th) N hR
  have hker : LinearMap.ker Nb = LinearMap.range Nb := by
    apply le_antisymm
    · intro q hq
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      have h1 : N v ∈ LinearMap.range Th := by
        have h : (Submodule.Quotient.mk (N v) : V ⧸ LinearMap.range Th) = 0 := hq
        exact (Submodule.Quotient.mk_eq_zero _).1 h
      obtain ⟨w, hw⟩ := h1
      have h2 : (⟨N w, hW w w.2⟩ : W) = 0 := by
        apply hTi
        rw [hT, hw, hNN, map_zero]
      have h3 : N (w : V) = 0 := congrArg Subtype.val h2
      have h4 : (w : V) ∈ W.map N := by rw [← hWk]; exact ⟨h3, w.2⟩
      obtain ⟨u, hu, huw⟩ := h4
      have h6 : N (Th ⟨u, hu⟩) = N v := by
        rw [← hT ⟨u, hu⟩, ← hw]
        congr 1
        exact Subtype.ext huw
      have h5 : v - Th ⟨u, hu⟩ ∈ LinearMap.range N := by
        rw [← hN, LinearMap.mem_ker, map_sub, h6, sub_self]
      obtain ⟨t, ht⟩ := h5
      refine ⟨Submodule.Quotient.mk t, ?_⟩
      change (Submodule.Quotient.mk (N t) : V ⧸ LinearMap.range Th) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, ht]
      refine ⟨-⟨u, hu⟩, ?_⟩
      rw [map_neg]; abel
    · rintro _ ⟨q, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      change (Submodule.Quotient.mk (N (N v)) : V ⧸ LinearMap.range Th) = 0
      rw [hNN]; rfl
  have h := LinearMap.finrank_range_add_finrank_ker Nb
  rw [hker] at h
  exact ⟨_, h.symm⟩

/-! ## 2. No left-invertible operator of codimension one with a small correction -/

theorem no_small_correction {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace M] (N T S X P : M →L[ℝ] M) (n : ℕ)
    (hN : LinearMap.ker (N : M →ₗ[ℝ] M) = LinearMap.range (N : M →ₗ[ℝ] M))
    (hcod : Module.finrank ℝ (M ⧸ LinearMap.range (T : M →ₗ[ℝ] M)) = 1)
    (hST : S * T = 1) (hX : ‖(X * S) ^ 2‖ < 1)
    (hPP : P * P = P) (hPN : P * N = N * P)
    [FiniteDimensional ℝ (LinearMap.range (P : M →ₗ[ℝ] M))]
    (hPr : Module.finrank ℝ (LinearMap.range (P : M →ₗ[ℝ] M)) = 2 * n)
    (hcomm : ∀ v, (T - X) (N (v - P v)) = N ((T - X) (v - P v))) : False := by
  have hST' : ∀ v, S (T v) = v := fun v => DFunLike.congr_fun hST v
  have hPP' : ∀ v, P (P v) = P v := fun v => DFunLike.congr_fun hPP v
  have hPN' : ∀ v, P (N v) = N (P v) := fun v => DFunLike.congr_fun hPN v
  have hU : IsUnit (1 - X * S) := by
    have h1 : IsUnit (1 - (X * S) ^ 2) := isUnit_one_sub_of_norm_lt_one hX
    have h2 : (1 - X * S) * (1 + X * S) = 1 - (X * S) ^ 2 := by noncomm_ring
    have h3 : (1 + X * S) * (1 - X * S) = 1 - (X * S) ^ 2 := by noncomm_ring
    have hc : Commute (1 - X * S) (1 + X * S) := h2.trans h3.symm
    rw [← h2] at h1
    exact (hc.isUnit_mul_iff.1 h1).1
  obtain ⟨V, hUV0, hVU0⟩ := isUnit_iff_exists.1 hU
  have hVU : ∀ v, V ((1 - X * S) v) = v := fun v => DFunLike.congr_fun hVU0 v
  have hUV : ∀ v, (1 - X * S) (V v) = v := fun v => DFunLike.congr_fun hUV0 v
  have hTX : ∀ v, (T - X) v = (1 - X * S) (T v) := fun v => by simp [hST']
  let W : Submodule ℝ M := LinearMap.ker (P : M →ₗ[ℝ] M)
  have hWm : ∀ w, w ∈ W ↔ P w = 0 := fun w => Iff.rfl
  let Th : W →ₗ[ℝ] M := ((T - X : M →L[ℝ] M) : M →ₗ[ℝ] M).comp W.subtype
  have hTh : ∀ w : W, Th w = (T - X) (w : M) := fun w => rfl
  have hW : ∀ w ∈ W, (N : M →ₗ[ℝ] M) w ∈ W := by
    intro w hw
    rw [hWm] at hw ⊢
    change P (N w) = 0
    rw [hPN', hw, map_zero]
  have hWk : LinearMap.ker (N : M →ₗ[ℝ] M) ⊓ W = W.map (N : M →ₗ[ℝ] M) := by
    apply le_antisymm
    · rintro w ⟨h1, h2⟩
      have h2' : P w = 0 := h2
      have h1' : w ∈ LinearMap.range (N : M →ₗ[ℝ] M) := by rw [← hN]; exact h1
      obtain ⟨u, hu⟩ := h1'
      have hu' : N u = w := hu
      refine ⟨u - P u, ?_, ?_⟩
      · change P (u - P u) = 0
        rw [map_sub, hPP', sub_self]
      · change N (u - P u) = w
        rw [map_sub, ← hPN', hu', h2', sub_zero]
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, hW u hu⟩
      rw [hN]
      exact LinearMap.mem_range_self _ u
  have hTi : Function.Injective Th := by
    intro a b hab
    rw [hTh, hTh, hTX, hTX] at hab
    have h := congrArg (fun v => S (V v)) hab
    simp only [hVU, hST'] at h
    exact Subtype.ext h
  have hT : ∀ w : W, Th ⟨(N : M →ₗ[ℝ] M) w, hW w w.2⟩ = (N : M →ₗ[ℝ] M) (Th w) := by
    intro w
    have h := hcomm w
    have hw : P (w : M) = 0 := w.2
    rw [hw, sub_zero] at h
    exact h
  let Φ : M →ₗ[ℝ] (M ⧸ LinearMap.range (T : M →ₗ[ℝ] M)) × LinearMap.range (P : M →ₗ[ℝ] M) :=
    ((LinearMap.range (T : M →ₗ[ℝ] M)).mkQ.comp (V : M →ₗ[ℝ] M)).prod
      ((P : M →ₗ[ℝ] M).rangeRestrict.comp ((S * V : M →L[ℝ] M) : M →ₗ[ℝ] M))
  have hΦ : ∀ v, Φ v = (Submodule.Quotient.mk (V v), ⟨P (S (V v)), ⟨S (V v), rfl⟩⟩) :=
    fun v => rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨q, ⟨_, ⟨c, rfl⟩⟩⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨(1 - X * S) (a - T (S a) + T (P c)), ?_⟩
    rw [hΦ, hVU]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (Submodule.Quotient.mk _ : M ⧸ LinearMap.range (T : M →ₗ[ℝ] M)) =
        Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      refine ⟨P c - S a, ?_⟩
      change T (P c - S a) = _
      rw [map_sub]; abel
    · change P (S (a - T (S a) + T (P c))) = P c
      rw [map_add, map_sub, hST', hST', sub_self, zero_add, hPP']
  have hkerΦ : LinearMap.ker Φ = LinearMap.range Th := by
    apply le_antisymm
    · intro v hv
      have hv' : Φ v = 0 := hv
      rw [hΦ, Prod.ext_iff] at hv'
      obtain ⟨h1, h2⟩ := hv'
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
      have hu' : T u = V v := hu
      have h2' : P (S (V v)) = 0 := congrArg Subtype.val h2
      rw [← hu', hST'] at h2'
      refine ⟨⟨u, h2'⟩, ?_⟩
      rw [hTh, hTX, hu', hUV]
    · rintro _ ⟨w, rfl⟩
      have hw : P (w : M) = 0 := w.2
      change Φ (Th w) = 0
      rw [hΦ, hTh, hTX, hVU]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
      · change P (S (T w)) = 0
        rw [hST', hw]
  have : FiniteDimensional ℝ (M ⧸ LinearMap.range (T : M →ₗ[ℝ] M)) :=
    Module.finite_of_finrank_pos (by omega)
  let e := Φ.quotKerEquivOfSurjective hsurj
  have : FiniteDimensional ℝ (M ⧸ LinearMap.ker Φ) := Module.Finite.equiv e.symm
  have hdim : Module.finrank ℝ (M ⧸ LinearMap.ker Φ) = 1 + 2 * n := by
    rw [e.finrank_eq, Module.finrank_prod, hcod, hPr]
  rw [hkerΦ] at hdim
  have : FiniteDimensional ℝ (M ⧸ LinearMap.range Th) := by rw [← hkerΦ]; infer_instance
  obtain ⟨r, hr⟩ := even_codim (N : M →ₗ[ℝ] M) hN W hW hWk Th hTi hT
  omega

/-! ## 3. Decay of the commutator -/

theorem seq_of_step {α : Type*} (Q : ℕ → α → ℕ → Prop)
    (h : ∀ a, ∃ z a', a ≤ a' ∧ Q a z a') :
    ∃ (a : ℕ → ℕ) (z : ℕ → α), Monotone a ∧ ∀ k, Q (a k) (z k) (a (k + 1)) := by
  choose Z nx h1 h2 using h
  refine ⟨fun k => nx^[k] 0, fun k => Z (nx^[k] 0), monotone_nat_of_le_succ fun k => ?_,
    fun k => ?_⟩
  · simp only [Function.iterate_succ_apply']; exact h1 _
  · simp only [Function.iterate_succ_apply']; exact h2 _

theorem disjoint_blocks {a : ℕ → ℕ} (ha : Monotone a) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Finset.Ico (a j) (a (j + 1))) (Finset.Ico (a k) (a (k + 1))) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [Finset.mem_Ico] at hi hi'
  rcases lt_or_gt_of_ne hjk with h | h
  · have := ha (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · have := ha (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this
    omega

section decay

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem proj_mono {P : Finset ℕ → M →L[ℝ] M}
    (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v) {I J : Finset ℕ} (hIJ : I ⊆ J) {z : M}
    (hz : P I z = z) : P J z = z := by
  have h := hPmul J I z
  rw [hz, Finset.inter_eq_right.2 hIJ, hz] at h
  exact h

theorem subset_block {I : Finset ℕ} {a b : ℕ} (hI : ∀ i ∈ I, a ≤ i)
    (hb : a + I.sup id + 1 ≤ b) : I ⊆ Finset.Ico a b := by
  intro i hi
  have h := Finset.le_sup (f := id) hi
  simp only [id] at h
  rw [Finset.mem_Ico]
  exact ⟨hI i hi, by omega⟩

/-- Bounded functionals tend to zero along bounded blocks that move out. -/
theorem functional_decay (N : M →L[ℝ] M) (hNN : ∀ v, N (N v) = 0)
    (P : Finset ℕ → M →L[ℝ] M) (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v) (C : ℝ)
    (hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ C)
    (f : M →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, n ≤ i) → P I z = z → ‖z‖ ≤ 1 → |f z| ≤ δ := by
  by_contra hcon
  push Not at hcon
  have step : ∀ a, ∃ (z : M) (a' : ℕ), a ≤ a' ∧
      (P (Finset.Ico a a') z = z ∧ ‖z‖ ≤ 1 ∧ δ ≤ f z) := by
    intro a
    obtain ⟨I, z, hI, hz, hz1, hzf⟩ := hcon a
    have h0 := proj_mono hPmul (subset_block hI le_rfl) hz
    rcases le_total 0 (f z) with h | h
    · rw [abs_of_nonneg h] at hzf
      exact ⟨z, a + I.sup id + 1, by omega, h0, hz1, hzf.le⟩
    · rw [abs_of_nonpos h] at hzf
      exact ⟨-z, a + I.sup id + 1, by omega, by rw [map_neg, h0], by rwa [norm_neg],
        by rw [map_neg]; exact hzf.le⟩
  obtain ⟨a, z, ha, hz⟩ := seq_of_step
    (fun a z a' => P (Finset.Ico a a') z = z ∧ ‖z‖ ≤ 1 ∧ δ ≤ f z) step
  have hbound : ∀ m : ℕ, (3 : ℝ) ^ m * δ ≤ ‖f‖ * (2 ^ m * (C + m * (‖N‖ * C))) := by
    intro m
    have hu := hU m (fun k => Finset.Ico (a k) (a (k + 1))) (fun k => z k)
      (fun j k hjk => disjoint_blocks ha (fun h => hjk (Fin.ext h)))
      (fun k => (hz k).1) (fun k => (hz k).2.1)
    set s := ∑ k : Fin (3 ^ m), z k with hs
    set u := ((2 : ℝ)⁻¹) ^ m • (s - (m : ℝ) • N s) with hudef
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hsu : s = (2 : ℝ) ^ m • (u + (m : ℝ) • N u) := by
      have h3 : (2 : ℝ) ^ m • u = s - (m : ℝ) • N s := by
        rw [hudef, smul_smul, inv_pow, mul_inv_cancel₀ h2, one_smul]
      have h4 : (2 : ℝ) ^ m • N u = N s := by
        rw [← map_smul, h3, map_sub, map_smul, hNN, smul_zero, sub_zero]
      rw [smul_add, h3, smul_comm, h4, sub_add_cancel]
    have hfs : (3 : ℝ) ^ m * δ ≤ f s := by
      rw [hs, map_sum]
      calc (3 : ℝ) ^ m * δ = ∑ _k : Fin (3 ^ m), δ := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => (hz k).2.2
    have hns : ‖s‖ ≤ 2 ^ m * (C + m * (‖N‖ * C)) := by
      rw [hsu, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ m)]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul (m : ℝ) (N u), Real.norm_of_nonneg (Nat.cast_nonneg m)]
      gcongr
      exact (N.le_opNorm u).trans (by gcongr)
    calc (3 : ℝ) ^ m * δ ≤ f s := hfs
      _ ≤ ‖f s‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖s‖ := f.le_opNorm s
      _ ≤ _ := by gcongr
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3 / 2)
  have h2 := (h0.const_mul (‖f‖ * C)).add (h1.const_mul (‖f‖ * (‖N‖ * C)))
  rw [mul_zero, mul_zero, add_zero] at h2
  obtain ⟨m, hm⟩ := (h2.eventually_lt_const hδ).exists
  have h3 := hbound m
  have h4 : (0 : ℝ) < (3 / 2) ^ m := by positivity
  have h5 : (3 : ℝ) ^ m = (3 / 2) ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have h6 : (0 : ℝ) < 2 ^ m := by positivity
  rw [h5] at h3
  have h7 : (3 / 2 : ℝ) ^ m * δ ≤ ‖f‖ * C + ‖f‖ * (‖N‖ * C) * m := by
    refine le_of_mul_le_mul_right ?_ h6
    linarith
  simp only [pow_zero, pow_one] at hm
  have h8 : ‖f‖ * C * (1 / (3 / 2) ^ m) + ‖f‖ * (‖N‖ * C) * (m / (3 / 2) ^ m) =
      (‖f‖ * C + ‖f‖ * (‖N‖ * C) * m) / (3 / 2) ^ m := by ring
  rw [h8, div_lt_iff₀ h4] at hm
  linarith

/-- The same for any bounded operator followed by a finite-rank projection. -/
theorem finrank_decay (N : M →L[ℝ] M) (hNN : ∀ v, N (N v) = 0)
    (P : Finset ℕ → M →L[ℝ] M) (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v)
    (hPfin : ∀ J, FiniteDimensional ℝ (LinearMap.range (P J : M →ₗ[ℝ] M))) (C : ℝ)
    (hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ C)
    (F : M →L[ℝ] M) (J : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, n ≤ i) → P I z = z → ‖z‖ ≤ 1 →
      ‖P J (F z)‖ ≤ δ := by
  have := hPfin J
  let E := LinearMap.range (P J : M →ₗ[ℝ] M)
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  let G : M →L[ℝ] E := ((P J).comp F).codRestrict E (fun v => ⟨F v, rfl⟩)
  let K : ℝ := ‖(e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖
  have hK : 0 ≤ K := norm_nonneg (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)
  have hδ' : 0 < δ / (K + 1) := by positivity
  have hf : ∀ i, ∃ n, ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, n ≤ i) → P I z = z → ‖z‖ ≤ 1 →
      |e (G z) i| ≤ δ / (K + 1) := fun i =>
    functional_decay N hNN P hPmul C hU
      ((ContinuousLinearMap.proj i : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ).comp
        ((e : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).comp G)) hδ'
  choose n hn using hf
  refine ⟨Finset.univ.sup n, fun I z hI hz hz1 => ?_⟩
  have h1 : ‖e (G z)‖ ≤ δ / (K + 1) := by
    rw [pi_norm_le_iff_of_nonneg hδ'.le]
    intro i
    exact hn i I z (fun j hj => (Finset.le_sup (Finset.mem_univ i)).trans (hI j hj)) hz hz1
  have h2 : ‖G z‖ ≤ K * ‖e (G z)‖ := by
    have h := (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm (e (G z))
    simpa using h
  have h3 : ‖G z‖ = ‖P J (F z)‖ := rfl
  rw [← h3]
  calc ‖G z‖ ≤ K * (δ / (K + 1)) := h2.trans (by gcongr)
    _ ≤ (K + 1) * (δ / (K + 1)) := by gcongr; linarith
    _ = δ := by field_simp

/-- For each `m` the operator `D_m T D_{-m} = T - m ρ - m² N ρ` is bounded, by a constant that
does not depend on `m`, on blocks far enough out. -/
theorem conj_bound (N : M →L[ℝ] M) (hNN : ∀ v, N (N v) = 0)
    (P : Finset ℕ → M →L[ℝ] M) (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v)
    (hPadd : ∀ I J v, Disjoint I J → P (I ∪ J) v = P I v + P J v)
    (hPnorm : ∀ J v, ‖P J v‖ ≤ ‖v‖)
    (hPfin : ∀ J, FiniteDimensional ℝ (LinearMap.range (P J : M →ₗ[ℝ] M)))
    (hPlim : ∀ v, Filter.Tendsto (fun n => P (Finset.range n) v) Filter.atTop (nhds v))
    (C c₀ C' : ℝ) (hc₀ : 0 < c₀)
    (hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ C)
    (hL : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → ‖w‖ ≤ c₀ →
      ∃ k, ‖P (J k) ((2 : ℝ) ^ m • (w + (m : ℝ) • N w))‖ ≤ C')
    (T : M →L[ℝ] M) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ n, ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, n ≤ i) → P I z = z → ‖z‖ ≤ 1 →
      ‖T z - (m : ℝ) • (T (N z) - N (T z)) - (m : ℝ) ^ 2 • N (T (N z) - N (T z))‖ ≤ B := by
  let c : ℝ := c₀ / (‖T‖ * |C| + 1)
  have hc : 0 < c := by positivity
  refine ⟨C' / c + 1, fun m => ?_⟩
  let A : M →L[ℝ] M := T - (m : ℝ) • (T.comp N - N.comp T) -
    (m : ℝ) ^ 2 • N.comp (T.comp N - N.comp T)
  have hA : ∀ z, A z = T z - (m : ℝ) • (T (N z) - N (T z)) -
    (m : ℝ) ^ 2 • N (T (N z) - N (T z)) := fun z => rfl
  simp only [← hA]
  by_contra hcon
  push Not at hcon
  let ε : ℝ := 1 / (2 * 3 ^ m)
  have hε : 0 < ε := by positivity
  have hP0 : ∀ v, P ∅ v = 0 := fun v => by
    have h := hPadd ∅ ∅ v (Finset.disjoint_empty_left _)
    simpa using h
  have step : ∀ a, ∃ (z : M) (a' : ℕ), a ≤ a' ∧
      (P (Finset.Ico a a') z = z ∧ ‖z‖ ≤ 1 ∧ C' / c + 1 < ‖A z‖ ∧
        ‖P (Finset.range a) (A z)‖ ≤ ε ∧ ‖A z - P (Finset.range a') (A z)‖ ≤ ε) := by
    intro a
    obtain ⟨n₀, hn₀⟩ := finrank_decay N hNN P hPmul hPfin C hU A (Finset.range a) hε
    obtain ⟨I, z, hI, hz, hz1, hzA⟩ := hcon (max a n₀)
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 (hPlim (A z)) ε hε
    refine ⟨z, max (a + I.sup id + 1) n₁, by omega, ?_, hz1, hzA, ?_, ?_⟩
    · exact proj_mono hPmul (subset_block (fun i hi => (le_max_left _ _).trans (hI i hi))
        (le_max_left _ _)) hz
    · exact hn₀ I z (fun i hi => (le_max_right _ _).trans (hI i hi)) hz hz1
    · have h := hn₁ _ (le_max_right (a + I.sup id + 1) n₁)
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
  obtain ⟨a, z, ha, hz⟩ := seq_of_step (fun a z a' => P (Finset.Ico a a') z = z ∧ ‖z‖ ≤ 1 ∧
    C' / c + 1 < ‖A z‖ ∧ ‖P (Finset.range a) (A z)‖ ≤ ε ∧
    ‖A z - P (Finset.range a') (A z)‖ ≤ ε) step
  have hdisj : Pairwise (fun j k : Fin (3 ^ m) =>
      Disjoint (Finset.Ico (a j) (a (j + 1))) (Finset.Ico (a k) (a (k + 1)))) :=
    fun j k hjk => disjoint_blocks ha (fun h => hjk (Fin.ext h))
  have hu := hU m (fun k => Finset.Ico (a k) (a (k + 1))) (fun k => z k) hdisj
    (fun k => (hz k).1) (fun k => (hz k).2.1)
  set s := ∑ k : Fin (3 ^ m), z k with hs
  set u := ((2 : ℝ)⁻¹) ^ m • (s - (m : ℝ) • N s) with hudef
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hw : ‖c • T u‖ ≤ c₀ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    have h3 : ‖T u‖ ≤ ‖T‖ * |C| + 1 := by
      have h4 : ‖T u‖ ≤ ‖T‖ * |C| :=
        (T.le_opNorm u).trans (by gcongr; exact hu.trans (le_abs_self C))
      linarith
    calc c * ‖T u‖ ≤ c * (‖T‖ * |C| + 1) := by gcongr
      _ = c₀ := by simp only [c]; field_simp
  obtain ⟨k, hk⟩ := hL m _ (c • T u) hdisj hw
  have hAs : (2 : ℝ) ^ m • (c • T u + (m : ℝ) • N (c • T u)) = c • A s := by
    have h3 : (2 : ℝ) ^ m • T u = T s - (m : ℝ) • T (N s) := by
      rw [← map_smul, hudef, smul_smul, inv_pow, mul_inv_cancel₀ h2, one_smul, map_sub, map_smul]
    have h4 : (2 : ℝ) ^ m • (c • T u + (m : ℝ) • N (c • T u)) =
        c • ((2 : ℝ) ^ m • T u + (m : ℝ) • N ((2 : ℝ) ^ m • T u)) := by
      simp only [map_smul]; module
    rw [h4, h3, hA]
    simp only [map_sub, map_smul, hNN]
    module
  rw [hAs, map_smul, norm_smul, Real.norm_of_nonneg hc.le] at hk
  have hk' : ‖P (Finset.Ico (a k) (a (k + 1))) (A s)‖ ≤ C' / c := by
    rw [le_div_iff₀ hc]; linarith
  have hterm : ∀ j : Fin (3 ^ m), ‖(if j = k then A (z k) else 0) -
      P (Finset.Ico (a k) (a (k + 1))) (A (z j))‖ ≤ 2 * ε := by
    intro j
    obtain ⟨-, -, -, h3, h4⟩ := hz j
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      have h5 : P (Finset.range (a (j + 1))) (A (z j)) = P (Finset.range (a j)) (A (z j)) +
          P (Finset.Ico (a j) (a (j + 1))) (A (z j)) := by
        rw [← hPadd]
        · congr 2
          ext i
          have := ha (Nat.le_succ j)
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Nat.succ_eq_add_one] at *
          omega
        · rw [Finset.disjoint_left]
          intro i hi hi'
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Ico] at hi'
          omega
      have h6 : A (z j) - P (Finset.Ico (a j) (a (j + 1))) (A (z j)) =
          (A (z j) - P (Finset.range (a (j + 1))) (A (z j))) +
            P (Finset.range (a j)) (A (z j)) := by rw [h5]; abel
      rw [h6]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [if_neg hjk, zero_sub, norm_neg]
      have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hjk' with h | h
      · have h5 := ha (Nat.succ_le_of_lt h)
        have h6 : P (Finset.Ico (a k) (a (k + 1))) (A (z j)) =
            P (Finset.Ico (a k) (a (k + 1))) (A (z j) - P (Finset.range (a (j + 1))) (A (z j))) := by
          have h7 : Finset.Ico (a k) (a (k + 1)) ∩ Finset.range (a (j + 1)) = ∅ := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico, Finset.notMem_empty,
              iff_false, Nat.succ_eq_add_one] at *
            omega
          rw [map_sub, hPmul, h7, hP0, sub_zero]
        rw [h6]
        exact (hPnorm _ _).trans (by linarith)
      · have h5 := ha (Nat.succ_le_of_lt h)
        have h6 : P (Finset.Ico (a k) (a (k + 1))) (A (z j)) =
            P (Finset.Ico (a k) (a (k + 1))) (P (Finset.range (a j)) (A (z j))) := by
          have h7 : Finset.Ico (a k) (a (k + 1)) ∩ Finset.range (a j) =
              Finset.Ico (a k) (a (k + 1)) := by
            ext i
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico,
              Nat.succ_eq_add_one] at *
            omega
          rw [hPmul, h7]
        rw [h6]
        exact (hPnorm _ _).trans (by linarith)
  have hsum : A (z k) - P (Finset.Ico (a k) (a (k + 1))) (A s) =
      ∑ j : Fin (3 ^ m), ((if j = k then A (z k) else 0) -
        P (Finset.Ico (a k) (a (k + 1))) (A (z j))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k), hs,
      map_sum, map_sum]
  have hlast : ‖A (z k) - P (Finset.Ico (a k) (a (k + 1))) (A s)‖ ≤ 1 := by
    rw [hsum]
    refine (norm_sum_le_of_le _ fun j _ => hterm j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
    push_cast
    field_simp
  have h9 := (hz k).2.2.1
  have h10 := norm_sub_norm_le (A (z k)) (P (Finset.Ico (a k) (a (k + 1))) (A s))
  linarith

/-- The commutator `ρ = T N - N T` tends to zero along finitely supported vectors moving out. -/
theorem commutator_decay (N : M →L[ℝ] M) (hNN : ∀ v, N (N v) = 0)
    (P : Finset ℕ → M →L[ℝ] M) (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v)
    (hPadd : ∀ I J v, Disjoint I J → P (I ∪ J) v = P I v + P J v)
    (hPnorm : ∀ J v, ‖P J v‖ ≤ ‖v‖)
    (hPfin : ∀ J, FiniteDimensional ℝ (LinearMap.range (P J : M →ₗ[ℝ] M)))
    (hPlim : ∀ v, Filter.Tendsto (fun n => P (Finset.range n) v) Filter.atTop (nhds v))
    (C c₀ C' : ℝ) (hc₀ : 0 < c₀)
    (hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ C)
    (hL : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → ‖w‖ ≤ c₀ →
      ∃ k, ‖P (J k) ((2 : ℝ) ^ m • (w + (m : ℝ) • N w))‖ ≤ C')
    (T : M →L[ℝ] M) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, n ≤ i) → P I z = z →
      ‖T (N z) - N (T z)‖ ≤ ε * ‖z‖ := by
  obtain ⟨B, hB⟩ := conj_bound N hNN P hPmul hPadd hPnorm hPfin hPlim C c₀ C' hc₀ hU hL T
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 * ‖T‖ + 5 * B) / (2 * ε))
  obtain ⟨n₁, hn₁⟩ := hB (m + 1)
  obtain ⟨n₂, hn₂⟩ := hB (2 * (m + 1))
  have hunit : ∀ (I : Finset ℕ) (z : M), (∀ i ∈ I, max n₁ n₂ ≤ i) → P I z = z → ‖z‖ ≤ 1 →
      ‖T (N z) - N (T z)‖ ≤ ε := by
    intro I z hI hz hz1
    have h1 := hn₁ I z (fun i hi => (le_max_left _ _).trans (hI i hi)) hz hz1
    have h2 := hn₂ I z (fun i hi => (le_max_right _ _).trans (hI i hi)) hz hz1
    push_cast at h1 h2
    set r := T (N z) - N (T z) with hr
    have h3 : (2 * ((m : ℝ) + 1)) • r = (3 : ℝ) • T z -
        (4 : ℝ) • (T z - ((m : ℝ) + 1) • r - ((m : ℝ) + 1) ^ 2 • N r) +
        (T z - (2 * ((m : ℝ) + 1)) • r - (2 * ((m : ℝ) + 1)) ^ 2 • N r) := by module
    have h4 : ‖T z‖ ≤ ‖T‖ := (T.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz1)
    have h5 : 2 * ((m : ℝ) + 1) * ‖r‖ ≤ 3 * ‖T‖ + 5 * B := by
      calc 2 * ((m : ℝ) + 1) * ‖r‖ = ‖(2 * ((m : ℝ) + 1)) • r‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 3 * ‖T z‖ + 4 * B + B := by
            rw [h3]
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) h2)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            gcongr
        _ ≤ _ := by linarith
    rw [div_lt_iff₀ (by positivity)] at hm
    have h6 : 2 * ((m : ℝ) + 1) * ‖r‖ ≤ 2 * ((m : ℝ) + 1) * ε := by linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  refine ⟨max n₁ n₂, fun I z hI hz => ?_⟩
  by_cases h0 : z = 0
  · simp [h0]
  have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h2 := hunit I (‖z‖⁻¹ • z) hI (by rw [map_smul, hz])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'])
  simp only [map_smul, ← smul_sub] at h2
  rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h1] at h2
  linarith

/-- Operator-norm form: `‖ρ (1 - P_n)‖ → 0`. -/
theorem commutator_tendsto (N : M →L[ℝ] M) (hNN : ∀ v, N (N v) = 0)
    (P : Finset ℕ → M →L[ℝ] M) (hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v)
    (hPadd : ∀ I J v, Disjoint I J → P (I ∪ J) v = P I v + P J v)
    (hPnorm : ∀ J v, ‖P J v‖ ≤ ‖v‖)
    (hPfin : ∀ J, FiniteDimensional ℝ (LinearMap.range (P J : M →ₗ[ℝ] M)))
    (hPlim : ∀ v, Filter.Tendsto (fun n => P (Finset.range n) v) Filter.atTop (nhds v))
    (C c₀ C' : ℝ) (hc₀ : 0 < c₀)
    (hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ C)
    (hL : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → ‖w‖ ≤ c₀ →
      ∃ k, ‖P (J k) ((2 : ℝ) ^ m • (w + (m : ℝ) • N w))‖ ≤ C')
    (T : M →L[ℝ] M) :
    Filter.Tendsto (fun n => ‖(T * N - N * T) * (1 - P (Finset.range n))‖) Filter.atTop
      (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := commutator_decay N hNN P hPmul hPadd hPnorm hPfin hPlim C c₀ C' hc₀ hU hL T
    (half_pos hε)
  refine ⟨n, fun k hk => ?_⟩
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v => ?_)
    (half_lt_self hε)
  have h1 : Filter.Tendsto (fun l => (T * N - N * T) (P (Finset.range l) v - P (Finset.range k) v))
      Filter.atTop (nhds ((T * N - N * T) (v - P (Finset.range k) v))) :=
    ((T * N - N * T).continuous.tendsto _).comp ((hPlim v).sub_const _)
  refine le_of_tendsto h1.norm (Filter.eventually_atTop.2 ⟨k, fun l hl => ?_⟩)
  have h2 : P (Finset.range l) v = P (Finset.range k) v + P (Finset.Ico k l) v := by
    rw [← hPadd]
    · congr 2
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico] at hi'
      omega
  rw [h2, add_sub_cancel_left]
  have h3 := hn (Finset.Ico k l) (P (Finset.Ico k l) v)
    (fun i hi => hk.trans (Finset.mem_Ico.1 hi).1) (by rw [hPmul, Finset.inter_self])
  exact h3.trans (by gcongr; exact hPnorm _ _)

end decay

end OMA.S_mo_501037.H3

section

open MeasureTheory Metric Set Module Polynomial
open scoped NNReal RealInnerProductSpace

namespace Helper1

theorem det_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) : ∃ p : ℝ[X], p.degree < ((finrank ℝ E + 1 : ℕ) : WithBot ℕ) ∧
      ∀ t : ℝ, p.eval t = (1 + t • A).det := by
  classical
  let b := finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨(-M).charpolyRev, ?_, fun t => ?_⟩
  · rw [← Matrix.reverse_charpoly]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    have h1 := Polynomial.reverse_natDegree_le (-M).charpoly
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    exact_mod_cast Nat.lt_succ_of_le h1
  · rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    have h2 : (1 + t • A).det = LinearMap.det ((1 : E →ₗ[ℝ] E) + t • (A : E →ₗ[ℝ] E)) := rfl
    rw [h2, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    simp [M, Matrix.one_apply, LinearMap.toMatrix_apply, Matrix.map_apply, Finsupp.single_apply,
      eq_comm, apply_ite]
    ring

section core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem det_pos {A : E →L[ℝ] E} {K : ℝ} (hA : ‖A‖ ≤ K) {t : ℝ} (ht : |t| * K < 1) :
    0 < (1 + t • A).det := by
  obtain ⟨p, -, hp⟩ := det_poly A
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have hne : ∀ s : ℝ, |s| ≤ |t| → p.eval s ≠ 0 := by
    intro s hs h0
    rw [hp] at h0
    obtain ⟨x, hx, hx0⟩ := (LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((1 + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0).ne'.symm |> fun h =>
        (Submodule.ne_bot_iff _).1 h.symm
    have h1 : x + s • A x = 0 := by simpa using hx
    have h2 : ‖x‖ = |s| * ‖A x‖ := by
      rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_smul, Real.norm_eq_abs]
      congr 2
      rw [← eq_neg_of_add_eq_zero_left h1]
    have h3 : ‖A x‖ ≤ K * ‖x‖ := (A.le_opNorm x).trans (by gcongr)
    have h4 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h5 : |s| * ‖A x‖ ≤ |t| * (K * ‖x‖) := by gcongr
    nlinarith
  rw [← hp]
  by_contra hneg
  have h0 : p.eval 0 = 1 := by rw [hp]; simp [ContinuousLinearMap.det]
  have : (0 : ℝ) ∈ (fun s => p.eval s) '' uIcc 0 t := by
    apply intermediate_value_uIcc p.continuous.continuousOn
    rw [h0]
    exact ⟨inf_le_right.trans (not_lt.1 hneg), le_sup_left.trans' zero_le_one⟩
  obtain ⟨s, hs, hs0⟩ := this
  refine hne s ?_ hs0
  have := abs_sub_left_of_mem_uIcc hs
  simpa using this

theorem volume_formula {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ v x) (ho : ∀ x, ⟪x, v x⟫ = 0) (hn : ∀ x, ‖v x‖ = ‖x‖)
    {t : ℝ} (ht : |t| * K < 1) :
    IntegrableOn (fun x => (1 + t • fderiv ℝ v x).det) (ball (0 : E) 1 \ {0}) ∧
    ∫ x in ball (0 : E) 1 \ {0}, (1 + t • fderiv ℝ v x).det =
      √(1 + t ^ 2) ^ finrank ℝ E * volume.real (ball (0 : E) 1) := by
  set f : E → E := fun x => x + t • v x with hf
  set r : ℝ := √(1 + t ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hnorm : ∀ x, ‖f x‖ = r * ‖x‖ := by
    intro x
    have h1 : ‖f x‖ ^ 2 = (r * ‖x‖) ^ 2 := by
      rw [hf, norm_add_sq_real, inner_smul_right, ho, norm_smul, hn, mul_pow, mul_pow, hr,
        Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hap : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ (‖t‖₊ * K) := by
    intro x _ y _
    have : f x - f y - (x - y) = t • (v x - v y) := by simp only [hf, smul_sub]; abel
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    rw [this, norm_smul]
    have := hv.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    push_cast
    rw [mul_assoc]
    gcongr
  have hc : Subsingleton E ∨ ‖t‖₊ * K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
      ext; simpa using ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)
    rw [this, inv_one, ← NNReal.coe_lt_coe]
    simpa using ht
  have hinj : Function.Injective f := fun x y h =>
    hap.injOn hc (mem_univ x) (mem_univ y) h
  have hsurj : Function.Surjective f := hap.surjective hc
  have himg : f '' (ball (0 : E) 1 \ {0}) = ball 0 r \ {0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [mem_ball_zero_iff] at hx
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, hnorm]; nlinarith
      · rw [mem_singleton_iff, ← ne_eq, ← norm_pos_iff, hnorm]; positivity
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hy0' : 0 < ‖f x‖ := norm_pos_iff.2 hy0
      rw [mem_ball_zero_iff] at hy
      rw [hnorm] at hy hy0'
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff]; nlinarith
      · rintro rfl; simp at hy0'
  have hms : MeasurableSet (ball (0 : E) 1 \ {0}) := measurableSet_ball.diff (measurableSet_singleton _)
  have hder : ∀ x ∈ ball (0 : E) 1 \ {0},
      HasFDerivWithinAt f (1 + t • fderiv ℝ v x) (ball (0 : E) 1 \ {0}) x := by
    intro x hx
    exact ((hasFDerivAt_id x).add ((hd x hx.2).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have hpos : ∀ x, 0 < (1 + t • fderiv ℝ v x).det := fun x =>
    det_pos (norm_fderiv_le_of_lipschitz ℝ hv) ht
  have hvol := lintegral_abs_det_fderiv_eq_addHaar_image volume hms hder hinj.injOn
  have hball : volume (ball (0 : E) r \ {0}) =
      ENNReal.ofReal (r ^ finrank ℝ E) * volume (ball (0 : E) 1) := by
    rw [measure_sdiff_null (measure_singleton _), Measure.addHaar_ball _ _ hr0.le]
  rw [himg, hball] at hvol
  have hmeas : Measurable fun x => (1 + t • fderiv ℝ v x).det :=
    ContinuousLinearMap.continuous_det.measurable.comp
      (((measurable_fderiv ℝ v).const_smul t).const_add 1)
  have hint : IntegrableOn (fun x => (1 + t • fderiv ℝ v x).det) (ball (0 : E) 1 \ {0}) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [hvol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hpos x).le)
    hmeas.aestronglyMeasurable]
  simp_rw [abs_of_pos (hpos _)] at hvol
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- No unit tangent field, Lipschitz and homogeneous form (Milnor's volume argument). -/
theorem even_of_field {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ v x) (ho : ∀ x, ⟪x, v x⟫ = 0) (hn : ∀ x, ‖v x‖ = ‖x‖) :
    Even (finrank ℝ E) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set d := finrank ℝ E with hddef
  set s := ball (0 : E) 1 \ {0}
  set V := volume.real (ball (0 : E) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  let g : ℝ → ℝ := fun t => ∫ x in s, (1 + t • fderiv ℝ v x).det
  let D : ℝ := (d + 1) * (K + 1)
  have hD : 0 < D := by positivity
  let node : ℕ → ℝ := fun i => i / D
  have hnode : ∀ i ∈ Finset.range (d + 1), |node i| * K < 1 := by
    intro i hi
    have hi' : (i : ℝ) < d + 1 := by exact_mod_cast Finset.mem_range.1 hi
    have hK : (0 : ℝ) ≤ K := K.2
    have : |node i| = i / D := abs_of_nonneg (by positivity)
    rw [this, div_mul_eq_mul_div, div_lt_one hD]
    have h0 : (0 : ℝ) ≤ i := by positivity
    simp only [D]
    nlinarith
  have hinj : Set.InjOn node (Finset.range (d + 1)) := by
    intro i _ j _ h
    have := (div_left_inj' hD.ne').1 h
    exact_mod_cast this
  let q : ℝ[X] := Lagrange.interpolate (Finset.range (d + 1)) node (fun i => g (node i))
  have hq : ∀ t : ℝ, |t| * K < 1 → q.eval t = √(1 + t ^ 2) ^ d * V := by
    intro t ht
    rw [← (volume_formula hv hd ho hn ht).2]
    have h1 : ∀ x, (1 + t • fderiv ℝ v x).det = ∑ i ∈ Finset.range (d + 1),
        (1 + node i • fderiv ℝ v x).det * (Lagrange.basis (Finset.range (d + 1)) node i).eval t := by
      intro x
      obtain ⟨p, hp, hpe⟩ := det_poly (fderiv ℝ v x)
      have h2 := Lagrange.eq_interpolate (f := p) hinj (by simpa using hp)
      rw [← hpe, h2, Lagrange.interpolate_apply, eval_finsetSum]
      simp [hpe]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i hi =>
      ((volume_formula hv hd ho hn (hnode i hi)).1.mul_const _)]
    simp only [q, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const]
  have hsq : q ^ 2 = C (V ^ 2) * (1 + X ^ 2) ^ d := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine (Ioo_infinite (show (0 : ℝ) < 1 / (K + 1) by positivity)).mono ?_
    intro t ht
    have hK : (0 : ℝ) ≤ K := K.2
    have h3 : |t| * K < 1 := by
      rw [abs_of_pos ht.1]
      have := (lt_div_iff₀ (by positivity)).1 ht.2
      nlinarith [ht.1]
    have h4 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    simp only [mem_ofPred_eq, eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, hq t h3]
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, h4]
    ring
  have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
  obtain ⟨k, hk⟩ := hodd
  have hne : (1 + X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hdvd : (1 + X ^ 2 : ℝ[X]) ^ k ∣ q := by
    refine (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ?_
    rw [hsq, hk]
    exact ⟨C (V ^ 2) * (1 + X ^ 2), by ring⟩
  obtain ⟨r, hr⟩ := hdvd
  have hr2 : r ^ 2 = C (V ^ 2) * (1 + X ^ 2) := by
    have h1 : ((1 + X ^ 2 : ℝ[X]) ^ k) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hne)
    refine mul_left_cancel₀ h1 ?_
    rw [← mul_pow, ← hr, hsq, hk]; ring
  have hdr : r.natDegree = 1 := by
    have := congrArg natDegree hr2
    rw [natDegree_pow, natDegree_C_mul (by positivity), hdeg] at this
    omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one
    ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 hdr)
  have h5 := congrArg (eval x) hr2
  simp only [eval_pow, eval_mul, eval_C, eval_add, eval_one, eval_X, hx.eq_zero] at h5
  have : 0 < V ^ 2 * (1 + x ^ 2) := by positivity
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tangential_le {x : E} (hx : ‖x‖ = 1) (z : E) : ‖z - ⟪x, z⟫ • x‖ ≤ ‖z‖ := by
  have h : ‖z - ⟪x, z⟫ • x‖ ^ 2 = ‖z‖ ^ 2 - ⟪x, z⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x z, norm_smul, hx, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [h]; nlinarith [sq_nonneg ⟪x, z⟫])

/-- Hairy ball theorem: in odd dimension a continuous map on the sphere is radial somewhere. -/
theorem exists_radial (hodd : Odd (finrank ℝ E)) {J : E → E} (hJ : ContinuousOn J (sphere 0 1)) :
    ∃ x ∈ sphere (0 : E) 1, ∃ c : ℝ, J x = c • x := by
  by_contra! hno
  have hS : IsCompact (sphere (0 : E) 1) := isCompact_sphere _ _
  have hSn : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : ContinuousOn (fun x => ‖J x - ⟪x, J x⟫ • x‖) (sphere (0 : E) 1) :=
    (hJ.sub ((continuousOn_id.inner hJ).smul continuousOn_id)).norm
  obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hSn hcont
  set δ := ‖J x₀ - ⟪x₀, J x₀⟫ • x₀‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀ _))
  classical
  let T : E → Set E := fun x => {z | x ∈ sphere (0 : E) 1 → ‖z - J x‖ < δ}
  have hTc : ∀ x, Convex ℝ (T x) := by
    intro x
    by_cases hx : x ∈ sphere (0 : E) 1
    · have : T x = ball (J x) δ := by ext z; simp only [T, mem_ofPred_eq, hx, true_imp_iff, mem_ball, dist_eq_norm]
      rw [this]; exact convex_ball _ _
    · have : T x = univ := by ext z; simp only [T, mem_ofPred_eq, hx, false_imp_iff, mem_univ]
      rw [this]; exact convex_univ
  have hTl : ∀ x, ∃ c : E, ∀ᶠ y in nhds x, c ∈ T y := by
    intro x
    by_cases hx : x ∈ sphere (0 : E) 1
    · refine ⟨J x, ?_⟩
      have h1 : ∀ᶠ y in nhdsWithin x (sphere (0 : E) 1), ‖J x - J y‖ < δ := by
        have := (continuousWithinAt_const (b := J x)).sub (hJ x hx) |>.norm
        refine this.eventually_lt_const ?_
        simpa using hδ0
      exact eventually_nhdsWithin_iff.1 h1
    · refine ⟨0, ?_⟩
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
  obtain ⟨J', hJ'⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := 1) (modelWithCornersSelf ℝ E) hTc hTl
  have hJs : ContDiff ℝ 1 J' := J'.contMDiff.contDiff
  let w : E → E := fun x => J' x - ⟪x, J' x⟫ • x
  have hws : ContDiff ℝ 1 w := hJs.sub ((contDiff_id.inner ℝ hJs).smul contDiff_id)
  have hw0 : ∀ x ∈ sphere (0 : E) 1, w x ≠ 0 := by
    intro x hx h0
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h1 := tangential_le hx1 (J' x - J x)
    have h2 : J' x - J x - ⟪x, J' x - J x⟫ • x = w x - (J x - ⟪x, J x⟫ • x) := by
      simp only [w, inner_sub_right, sub_smul]; abel
    rw [h2, h0, zero_sub, norm_neg] at h1
    have h3 : δ ≤ ‖J x - ⟪x, J x⟫ • x‖ := hmin hx
    have h4 : ‖J' x - J x‖ < δ := hJ' x hx
    linarith
  have hwo : ∀ x ∈ sphere (0 : E) 1, ⟪x, w x⟫ = 0 := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1]
    ring
  let u : E → E := fun x => ‖w x‖⁻¹ • w x
  have hus : ∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 u x := fun x hx =>
    ((hws.contDiffAt.norm ℝ (hw0 x hx)).inv (norm_ne_zero_iff.2 (hw0 x hx))).smul hws.contDiffAt
  have hu1 : ∀ x ∈ sphere (0 : E) 1, ‖u x‖ = 1 := by
    intro x hx
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 x hx))
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := u) hS (by
    intro x hx
    obtain ⟨K, t, ht, h⟩ := (hus x hx).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, h⟩)
  let v : E → E := fun x => ‖x‖ • u (‖x‖⁻¹ • x)
  have hmem : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    intro x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hself : ∀ x : E, x ≠ 0 → ‖x‖ • ‖x‖⁻¹ • x = x := fun x hx =>
    smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x
  have hvn : ∀ x, ‖v x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [v, hx]
    · simp only [v, norm_smul, norm_norm]; rw [hu1 _ (hmem x hx), mul_one]
  have hvo : ∀ x, ⟪x, v x⟫ = 0 := by
    intro x
    by_cases hx : x = 0
    · simp [v, hx]
    · have h1 := hwo _ (hmem x hx)
      rw [real_inner_smul_left] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))
      simp only [v, u, inner_smul_right, h2, mul_zero]
  have hvd : ∀ x ≠ 0, DifferentiableAt ℝ v x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (fun x : E => ‖x‖) x := differentiableAt_id.norm ℝ hx
    have h2 : DifferentiableAt ℝ (fun x : E => ‖x‖⁻¹ • x) x :=
      (h1.inv (norm_ne_zero_iff.2 hx)).smul differentiableAt_id
    have h3 : DifferentiableAt ℝ u ((fun x : E => ‖x‖⁻¹ • x) x) :=
      (hus _ (hmem x hx)).differentiableAt one_ne_zero
    exact h1.smul (DifferentiableAt.comp (f := fun x : E => ‖x‖⁻¹ • x) x h3 h2)
  have hvl : LipschitzWith (2 * K + 1) v := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    have hK0 : (0 : ℝ) ≤ K := K.2
    by_cases hx : x = 0
    · have : v x = 0 := by simp [v, hx]
      rw [this, hx, zero_sub, zero_sub, norm_neg, norm_neg, hvn]
      nlinarith [norm_nonneg y, mul_nonneg hK0 (norm_nonneg y)]
    by_cases hy : y = 0
    · have : v y = 0 := by simp [v, hy]
      rw [this, hy, sub_zero, sub_zero, hvn]
      nlinarith [norm_nonneg x, mul_nonneg hK0 (norm_nonneg x)]
    set p := ‖x‖⁻¹ • x with hp
    set q := ‖y‖⁻¹ • y with hq
    have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 (hmem y hy)
    have h1 : v x - v y = ‖x‖ • (u p - u q) + (‖x‖ - ‖y‖) • u q := by
      simp only [v, smul_sub, sub_smul]; abel
    have h2 : ‖u p - u q‖ ≤ K * ‖p - q‖ := by
      have := hK.dist_le_mul p (hmem x hx) q (hmem y hy)
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h3 : ‖x‖ • (p - q) = (x - y) - (‖x‖ - ‖y‖) • q := by
      rw [smul_sub, hself x hx, sub_smul, hself y hy]; abel
    have h4 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have h5 : ‖x‖ * ‖p - q‖ ≤ 2 * ‖x - y‖ := by
      calc ‖x‖ * ‖p - q‖ = ‖‖x‖ • (p - q)‖ := by rw [norm_smul, norm_norm]
        _ ≤ ‖x - y‖ + ‖(‖x‖ - ‖y‖) • q‖ := by rw [h3]; exact norm_sub_le _ _
        _ ≤ _ := by rw [norm_smul, hq1, Real.norm_eq_abs]; linarith
    calc ‖v x - v y‖ ≤ ‖x‖ * ‖u p - u q‖ + |‖x‖ - ‖y‖| * ‖u q‖ := by
          rw [h1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
      _ ≤ ‖x‖ * (K * ‖p - q‖) + ‖x - y‖ * 1 := by
          rw [hu1 q (hmem y hy)]; gcongr
      _ = K * (‖x‖ * ‖p - q‖) + ‖x - y‖ := by ring
      _ ≤ K * (2 * ‖x - y‖) + ‖x - y‖ := by gcongr
      _ = _ := by ring
  exact (Nat.not_even_iff_odd.2 hodd) (even_of_field hvl hvd hvo hvn)

end core

/-- Hairy ball theorem in an odd-dimensional normed space. -/
theorem exists_radial_normed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hodd : Odd (finrank ℝ F)) (J : C(sphere (0 : F) 1, F)) :
    ∃ x : sphere (0 : F) 1, ∃ c : ℝ, J x = c • (x : F) := by
  let e := toEuclidean (E := F)
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ F))) = finrank ℝ F := by simp
  haveI : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; exact hodd.pos)
  have hne : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ F))) 1, ‖e.symm y‖ ≠ 0 := by
    intro y hy h
    have h1 : y = 0 := by simpa using norm_eq_zero.1 h
    simp [h1] at hy
  let n : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ F))) 1 → sphere (0 : F) 1 := fun y =>
    ⟨‖e.symm y‖⁻¹ • e.symm y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne y y.2)]⟩
  have hn : Continuous n := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ F))) 1 =>
      e.symm (y : EuclideanSpace ℝ (Fin (finrank ℝ F))) := e.symm.continuous.comp continuous_subtype_val
    exact (h1.norm.inv₀ fun y => hne y y.2).smul h1
  classical
  let J₂ : EuclideanSpace ℝ (Fin (finrank ℝ F)) → EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    fun y => if hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ F))) 1 then e (J (n ⟨y, hy⟩)) else 0
  have hJ₂ : ContinuousOn J₂ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ F))) 1).domRestrict J₂ =
        fun y => e (J (n y)) := by
      ext1 y; simp only [Set.domRestrict_apply, J₂, dif_pos y.2]
    rw [this]
    exact e.continuous.comp (J.continuous.comp hn)
  obtain ⟨y, hy, c, hc⟩ := exists_radial (by rwa [hfr]) hJ₂
  refine ⟨n ⟨y, hy⟩, c * ‖e.symm y‖, ?_⟩
  simp only [J₂, dif_pos hy] at hc
  have h2 : J (n ⟨y, hy⟩) = c • e.symm y := by
    apply e.injective; rw [hc]; simp
  rw [h2, mul_smul]
  simp only [n]
  rw [smul_inv_smul₀ (hne y hy)]

section projection

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The three selections. -/
theorem selection {N Q : M →L[ℝ] M} {B C K R ε : ℝ} (hB : ‖N‖ ≤ B) (hC : ‖Q‖ ≤ C) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : ∀ x, N (N x) = 0)
    (hl : ∀ z, N z = 0 → ∃ w, N w = z ∧ ‖w‖ ≤ K * ‖z‖) (hQ : ∀ x, Q (Q x) = Q x)
    (hc : ∀ x, ‖Q (N x) - N (Q x)‖ ≤ ε * ‖x‖) [FiniteDimensional ℝ Q.range]
    (hodd : Odd (finrank ℝ Q.range)) {A₁ A₃ : ℝ} (hA₁ : A₁ = K * B + 2)
    (hA₃ : A₃ = K * (C * K * B + 3 + K * A₁) + C * (K * A₁) + R + C * (K * (K * A₁)) + 1) :
    ∃ x y c : M, ∃ μ lam : ℝ, ‖x‖ = 1 ∧ Q x = x ∧ |μ| ≤ R ∧ ‖N y - N x‖ ≤ A₁ * ε ∧
      ‖y‖ ≤ C * K * ‖N x‖ + ε ∧
      (∀ ν : ℝ, |ν| ≤ R → ‖x - y - μ • N x‖ ≤ ‖x - y - ν • N x‖ + ε) ∧
      ‖N c - (x - y - μ • N x)‖ ≤ A₃ * ε ∧ ‖c‖ ≤ C * K * ‖x - y - μ • N x‖ + A₃ * ε ∧
      Q (N x) - μ • y - c = lam • x := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hNb : ∀ x, ‖N x‖ ≤ B * ‖x‖ := fun x => (N.le_opNorm x).trans (by gcongr)
  have hQb : ∀ x, ‖Q x‖ ≤ C * ‖x‖ := fun x => (Q.le_opNorm x).trans (by gcongr)
  let S := sphere (0 : Q.range) 1
  let i : S → M := fun x => ((x : Q.range) : M)
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have hi1 : ∀ x, ‖i x‖ = 1 := fun x => mem_sphere_zero_iff_norm.1 x.2
  have hiQ : ∀ x, Q (i x) = i x := by
    intro x
    obtain ⟨z, hz⟩ := (x : Q.range).2
    have hz' : Q z = i x := hz
    rw [← hz', hQ]
  have hNi : Continuous fun x => N (i x) := N.continuous.comp hi
  have hNi1 : ∀ x, ‖N (i x)‖ ≤ B := fun x => by simpa [hi1] using hNb (i x)
  have conv_ball : ∀ (z : M) (r : ℝ) (L : M →L[ℝ] M), Convex ℝ {y | ‖L y - z‖ < r} := by
    intro z r L
    have : {y | ‖L y - z‖ < r} = L ⁻¹' ball z r := by
      ext y; simp [mem_ball, dist_eq_norm]
    rw [this]
    exact (convex_ball z r).is_linear_preimage L.isBoundedLinearMap.toIsLinearMap
  have conv_fix : Convex ℝ {y : M | Q y = y} := by
    intro x hx y hy a b _ _ _
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, hx, hy]
  -- first selection
  obtain ⟨y, hy⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : S => {y : M | Q y = y} ∩ ({y | ‖N y - N (i x)‖ < A₁ * ε} ∩
      {y | ‖(ContinuousLinearMap.id ℝ M) y - 0‖ < C * K * ‖N (i x)‖ + ε}))
    (fun x => conv_fix.inter ((conv_ball _ _ _).inter (conv_ball _ _ _))) (by
      intro x
      obtain ⟨w, hw, hwb⟩ := hl (N (i x)) (hN _)
      refine ⟨Q w, ?_⟩
      have h1 : ‖N (Q w) - N (i x)‖ < A₁ * ε := by
        have e1 : N (Q w) - N (i x) = -(Q (N w) - N (Q w)) + (Q (N (i x)) - N (Q (i x))) := by
          rw [hw, hiQ]; abel
        have h2 := hc w
        have h3 := hc (i x)
        rw [hi1] at h3
        have h4 : ‖w‖ ≤ K * B := hwb.trans (by gcongr; exact hNi1 x)
        calc _ ≤ ‖Q (N w) - N (Q w)‖ + ‖Q (N (i x)) - N (Q (i x))‖ := by
              rw [e1]; refine (norm_add_le _ _).trans ?_; rw [norm_neg]
          _ ≤ ε * (K * B) + ε * 1 := by
              refine add_le_add (h2.trans (by gcongr)) h3
          _ < _ := by rw [hA₁]; nlinarith
      have h2 : ‖(ContinuousLinearMap.id ℝ M) (Q w) - 0‖ < C * K * ‖N (i x)‖ + ε := by
        rw [sub_zero, ContinuousLinearMap.id_apply]
        have : ‖Q w‖ ≤ C * (K * ‖N (i x)‖) := (hQb w).trans (by gcongr)
        linarith
      have e1 := ((continuous_const (y := N (Q w))).sub hNi).norm.continuousAt (x := x)
        |>.eventually_lt continuousAt_const h1
      have e2 := (continuousAt_const (y := ‖(ContinuousLinearMap.id ℝ M) (Q w) - 0‖)).eventually_lt
        ((hNi.norm.const_mul (C * K)).add_const ε).continuousAt h2
      filter_upwards [e1, e2] with x' h3 h4
      exact ⟨hQ w, h3, h4⟩)
  let p : S → M := fun x => i x - y x
  have hp : Continuous p := hi.sub y.continuous
  have hyb : ∀ x, ‖y x‖ < C * K * ‖N (i x)‖ + ε := fun x => by simpa using (hy x).2.2
  have hpb : ∀ x, ‖p x‖ ≤ C * K * B + 2 := by
    intro x
    have h1 := norm_sub_le (i x) (y x)
    have h2 : C * K * ‖N (i x)‖ ≤ C * K * B := by gcongr; exact hNi1 x
    have h3 := hyb x
    rw [hi1] at h1
    simp only [p]; linarith
  -- second selection
  obtain ⟨μ, hμ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : S => Icc (-R) R ∩ {μ : ℝ | ∀ ν ∈ Icc (-R) R,
      ‖p x - μ • N (i x)‖ < ‖p x - ν • N (i x)‖ + ε})
    (fun x => (convex_Icc _ _).inter (by
      intro a ha b hb s t hs ht hst ν hν
      have h1 := ha ν hν
      have h2 := hb ν hν
      have e1 : p x - (s • a + t • b) • N (i x) =
          s • (p x - a • N (i x)) + t • (p x - b • N (i x)) := by
        have : p x = (s + t) • p x := by rw [hst, one_smul]
        conv_lhs => rw [this]
        module
      rw [e1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      set m := ‖p x - ν • N (i x)‖ + ε
      rcases hs.eq_or_lt with rfl | hs'
      · have : t = 1 := by linarith
        subst this; simpa using h2
      · have : m = s * m + t * m := by rw [← add_mul, hst, one_mul]
        rw [this]
        exact add_lt_add_of_lt_of_le (by gcongr) (by gcongr))) (by
      intro x
      obtain ⟨μ₀, hμ₀, hmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
        ⟨0, by simpa using hR⟩ (f := fun μ => ‖p x - μ • N (i x)‖) (by fun_prop)
      refine ⟨μ₀, ?_⟩
      have h1 : Continuous fun x' => ‖p x' - p x‖ + R * ‖N (i x') - N (i x)‖ := by fun_prop
      have h2 := h1.continuousAt (x := x) |>.eventually_lt
        (continuousAt_const (y := ε / 2)) (by simpa using hε)
      filter_upwards [h2] with x' hx'
      refine ⟨hμ₀, fun ν hν => ?_⟩
      have key : ∀ s ∈ Icc (-R) R, ‖(p x' - s • N (i x')) - (p x - s • N (i x))‖ < ε / 2 := by
        intro s hs
        have e1 : (p x' - s • N (i x')) - (p x - s • N (i x)) =
          (p x' - p x) - s • (N (i x') - N (i x)) := by module
        rw [e1]
        refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hx')
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact abs_le.2 hs
      have k1 := key μ₀ hμ₀
      have k2 := key ν hν
      have k3 : ‖p x - μ₀ • N (i x)‖ ≤ ‖p x - ν • N (i x)‖ := hmin hν
      have k4 := norm_le_norm_add_norm_sub (p x - μ₀ • N (i x)) (p x' - μ₀ • N (i x'))
      have k5 := norm_le_norm_add_norm_sub (p x' - ν • N (i x')) (p x - ν • N (i x))
      have k6 := norm_sub_rev (p x - μ₀ • N (i x)) (p x' - μ₀ • N (i x'))
      linarith)
  let z : S → M := fun x => p x - μ x • N (i x)
  have hz : Continuous z := hp.sub (μ.continuous.smul hNi)
  have hzb : ∀ x, ‖z x‖ ≤ C * K * B + 3 := by
    intro x
    have h1 := (hμ x).2 0 (by simpa using hR)
    have h2 := hpb x
    simp only [zero_smul, sub_zero] at h1
    simp only [z]; linarith
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  -- third selection
  obtain ⟨c, hcc⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun x : S => {y : M | Q y = y} ∩ ({y | ‖N y - z x‖ < A₃ * ε} ∩
      {y | ‖(ContinuousLinearMap.id ℝ M) y - 0‖ < C * K * ‖z x‖ + A₃ * ε}))
    (fun x => conv_fix.inter ((conv_ball _ _ _).inter (conv_ball _ _ _))) (by
      intro x
      have hNz : ‖N (z x)‖ ≤ A₁ * ε := by
        have : N (z x) = -(N (y x) - N (i x)) := by
          simp only [z, p, map_sub, map_smul, hN, smul_zero]; abel
        rw [this, norm_neg]; exact (hy x).2.1.le
      obtain ⟨y', hy', hy'b⟩ := hl (N (z x)) (hN _)
      obtain ⟨w, hw, hwb⟩ := hl (z x - y') (by rw [map_sub, hy', sub_self])
      have b1 : ‖y'‖ ≤ K * A₁ * ε := hy'b.trans (by rw [mul_assoc]; gcongr)
      have b2 : ‖w‖ ≤ K * (‖z x‖ + K * A₁ * ε) :=
        hwb.trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr))
      have hKA : 0 ≤ K * A₁ := by positivity
      have b3 : ‖w‖ ≤ K * (C * K * B + 3 + K * A₁) := b2.trans (by
        have h1 := hzb x
        have h2 : K * A₁ * ε ≤ K * A₁ * 1 := by gcongr
        exact mul_le_mul_of_nonneg_left (by linarith) hK)
      have b4 : ‖Q (z x) - z x‖ ≤ R * ε := by
        have e1 : Q (z x) - z x = -(μ x • (Q (N (i x)) - N (Q (i x)))) := by
          simp only [z, p, map_sub, map_smul, hiQ, smul_sub]
          have : Q (y x) = y x := (hy x).1
          rw [this]; abel
        have h3 := hc (i x)
        rw [hi1, mul_one] at h3
        rw [e1, norm_neg, norm_smul, Real.norm_eq_abs]
        gcongr
        exact abs_le.2 (hμ x).1
      refine ⟨Q w, ?_⟩
      have h1 : ‖N (Q w) - z x‖ < A₃ * ε := by
        have e1 : N (Q w) - z x = -(Q (N w) - N (Q w)) + (Q (z x) - z x) - Q y' := by
          rw [hw, map_sub]; abel
        have h2 := hc w
        have h4 : ‖Q y'‖ ≤ C * (K * A₁ * ε) := (hQb y').trans (by gcongr)
        have h5 : ε * ‖w‖ ≤ ε * (K * (C * K * B + 3 + K * A₁)) := by gcongr
        have h6 : 0 ≤ C * (K * (K * A₁)) * ε := by positivity
        calc _ ≤ ‖Q (N w) - N (Q w)‖ + ‖Q (z x) - z x‖ + ‖Q y'‖ := by
              rw [e1]; refine (norm_sub_le _ _).trans ?_
              gcongr
              refine (norm_add_le _ _).trans ?_; rw [norm_neg]
          _ < _ := by rw [hA₃]; nlinarith
      have h2 : ‖(ContinuousLinearMap.id ℝ M) (Q w) - 0‖ < C * K * ‖z x‖ + A₃ * ε := by
        rw [sub_zero, ContinuousLinearMap.id_apply]
        have h3 : ‖Q w‖ ≤ C * (K * (‖z x‖ + K * A₁ * ε)) := (hQb w).trans (by gcongr)
        have h4 : 0 ≤ (K * (C * K * B + 3 + K * A₁) + C * (K * A₁) + R) * ε := by positivity
        rw [hA₃]; nlinarith
      have e1 := ((continuous_const (y := N (Q w))).sub hz).norm.continuousAt (x := x)
        |>.eventually_lt continuousAt_const h1
      have e2 := (continuousAt_const (y := ‖(ContinuousLinearMap.id ℝ M) (Q w) - 0‖)).eventually_lt
        ((hz.norm.const_mul (C * K)).add_const (A₃ * ε)).continuousAt h2
      filter_upwards [e1, e2] with x' h3 h4
      exact ⟨hQ w, h3, h4⟩)
  let J : C(S, Q.range) := ⟨fun x => ⟨Q (N (i x)) - μ x • y x - c x, by
      refine ⟨N (i x) - μ x • y x - c x, ?_⟩
      have h1 : Q (y x) = y x := (hy x).1
      have h2 : Q (c x) = c x := (hcc x).1
      change Q (N (i x) - μ x • y x - c x) = _
      rw [map_sub, map_sub, map_smul, h1, h2]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact ((Q.continuous.comp hNi).sub (μ.continuous.smul y.continuous)).sub c.continuous⟩
  obtain ⟨x, lam, hx⟩ := exists_radial_normed hodd J
  refine ⟨i x, y x, c x, μ x, lam, hi1 x, hiQ x, abs_le.2 (hμ x).1, (hy x).2.1.le, (hyb x).le,
    fun ν hν => ((hμ x).2 ν (abs_le.1 hν)).le, (hcc x).2.1.le, ?_, congrArg Subtype.val hx⟩
  have h : ‖(ContinuousLinearMap.id ℝ M) (c x) - 0‖ < C * K * ‖z x‖ + A₃ * ε := (hcc x).2.2
  rw [sub_zero, ContinuousLinearMap.id_apply] at h
  exact h.le

set_option maxHeartbeats 1000000 in
/-- A finite rank projection almost commuting with an exact differential has even rank. -/
theorem even_rank {N : M →L[ℝ] M} {K C : ℝ} (hK : 0 ≤ K) (hC0 : 0 ≤ C) (hN : ∀ x, N (N x) = 0)
    (hl : ∀ z, N z = 0 → ∃ w, N w = z ∧ ‖w‖ ≤ K * ‖z‖) :
    ∃ ε > 0, ∀ Q : M →L[ℝ] M, (∀ x, Q (Q x) = Q x) → FiniteDimensional ℝ Q.range → ‖Q‖ ≤ C →
      ‖Q.comp N - N.comp Q‖ ≤ ε → Even (finrank ℝ Q.range) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = ‖N‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hBdef ▸ norm_nonneg N
  obtain ⟨P, hP⟩ : ∃ P, P = C * K * B + 2 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨R, hRd⟩ : ∃ R, R = C * B + C * K * (2 * P + 1) + C * K * (P + 1) + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRd]; positivity
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = K * B + 2 := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = K * (C * K * B + 3 + K * A₁) + C * (K * A₁) + R +
    C * (K * (K * A₁)) + 1 := ⟨_, rfl⟩
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨A₄, hA₄⟩ : ∃ A₄, A₄ = B + R * A₁ + A₃ := ⟨_, rfl⟩
  have hA₄0 : 0 ≤ A₄ := by rw [hA₄]; positivity
  obtain ⟨A₆, hA₆⟩ : ∃ A₆, A₆ = 1 + R * (A₄ + 1) + (C * K * (A₄ + 1) + A₃) := ⟨_, rfl⟩
  have hA₆0 : 0 ≤ A₆ := by rw [hA₆]; positivity
  obtain ⟨A₇, hA₇⟩ : ∃ A₇, A₇ = (1 + R ^ 2) * (2 * A₄ + 1) + 2 * R * A₆ := ⟨_, rfl⟩
  have hA₇0 : 0 ≤ A₇ := by rw [hA₇]; positivity
  let ψ : ℝ → ℝ := fun ε => (C * K + R) * (√(A₇ * ε) + A₆ * ε) + (A₄ + 2) * ε + (R + A₃) * ε
  have hψ : Continuous ψ := by fun_prop
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ψ ε < 1 :=
    (hψ.continuousAt.eventually_lt continuousAt_const (by rw [hψ0]; exact one_pos)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hψε, hε, hε1⟩ := (hev.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨ε, hε, fun Q hQ hfd hC hcomm => ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hc : ∀ x, ‖Q (N x) - N (Q x)‖ ≤ ε * ‖x‖ := fun x =>
    ((Q.comp N - N.comp Q).le_opNorm x).trans (by gcongr)
  obtain ⟨x, y, c, μ, lam, hx1, hQx, hμ, hy1, hy2, hmin, hc1, hc2, hJ⟩ :=
    selection hBdef.ge hC hK hR0 hε hε1 hN hl hQ hc hodd hA₁ hA₃
  obtain ⟨a, ha⟩ : ∃ a, a = N x := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x - y - μ • a := ⟨_, rfl⟩
  rw [← ha] at hy1 hy2 hmin hc1 hc2 hJ
  rw [← hz] at hc1 hc2
  simp only [← hz] at hmin
  have hCK : 0 ≤ C * K := mul_nonneg hC0 hK
  have haB : ‖a‖ ≤ B := by
    have := N.le_opNorm x
    rwa [hx1, mul_one, ← ha, ← hBdef] at this
  have hp : ‖x - y‖ ≤ P := by
    have h1 := norm_sub_le x y
    have h2 : C * K * ‖a‖ ≤ C * K * B := by gcongr
    rw [hx1] at h1; rw [hP]; linarith
  have hz0 : ‖z‖ ≤ ‖x - y‖ + ε := by simpa using hmin 0 (by simpa using hR0)
  have hs1 : 0 ≤ (C * K + R) * (√(A₇ * ε) + A₆ * ε) := by positivity
  have hs2 : 0 ≤ (A₄ + 2) * ε := by positivity
  have hs3 : 0 ≤ (R + A₃) * ε := by positivity
  have hψ' : (C * K + R) * (√(A₇ * ε) + A₆ * ε) + (A₄ + 2) * ε + (R + A₃) * ε < 1 := hψε
  have hμa : |μ| * ‖a‖ ≤ 2 * P + 1 := by
    have h1 : μ • a = (x - y) - z := by rw [hz]; abel
    have h2 := norm_sub_le (x - y) z
    rw [← h1, norm_smul, Real.norm_eq_abs] at h2
    linarith
  have hlam : |lam| ≤ R := by
    have h1 : |lam| = ‖Q a - μ • y - c‖ := by rw [hJ, norm_smul, hx1, mul_one, Real.norm_eq_abs]
    have h2 : ‖Q a‖ ≤ C * B := (Q.le_opNorm a).trans (by gcongr)
    have h3 : ‖μ • y‖ ≤ C * K * (2 * P + 1) + R * ε := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |μ| * ‖y‖ ≤ |μ| * (C * K * ‖a‖ + ε) := by gcongr
        _ = C * K * (|μ| * ‖a‖) + |μ| * ε := by ring
        _ ≤ _ := by gcongr
    have h4 : C * K * ‖z‖ ≤ C * K * (P + 1) := by gcongr; linarith
    have h5 := (norm_sub_le (Q a - μ • y) c).trans (add_le_add_left (norm_sub_le _ _) _)
    rw [h1]
    linarith
  have hNa : N a = 0 := by rw [ha, hN]
  have e1 : ‖x - y + lam • a‖ ≤ A₄ * ε := by
    have h1 : lam • a = N (Q a) - μ • N y - N c := by
      rw [ha, ← map_smul, ← hJ, map_sub, map_sub, map_smul, ha]
    have h2 : x - y + lam • a = -(Q (N a) - N (Q a)) - μ • (N y - a) - (N c - z) := by
      rw [h1, hNa, map_zero, hz]; module
    have h3 := hc a
    have h4 : ‖μ • (N y - a)‖ ≤ R * (A₁ * ε) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have h5 : ε * ‖a‖ ≤ ε * B := by gcongr
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_neg, hA₄]
    linarith
  have e2 : ‖z‖ ≤ (A₄ + 1) * ε := by
    have h1 := hmin (-lam) (by rwa [abs_neg])
    rw [neg_smul, sub_neg_eq_add] at h1
    linarith
  have e3 : ‖c‖ ≤ (C * K * (A₄ + 1) + A₃) * ε := by
    have : C * K * ‖z‖ ≤ C * K * ((A₄ + 1) * ε) := by gcongr
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = lam + μ := ⟨_, rfl⟩
  have hκR : |κ| ≤ 2 * R := by rw [hκ]; linarith [abs_add_le lam μ]
  have e4 : ‖κ • a‖ ≤ (2 * A₄ + 1) * ε := by
    have h1 : κ • a = (x - y + lam • a) - z := by rw [hκ, hz]; module
    rw [h1]
    linarith [norm_sub_le (x - y + lam • a) z]
  have e5 : ‖(1 + μ ^ 2) • a - κ • x‖ ≤ A₆ * ε := by
    have h1 : (1 + μ ^ 2) • a - κ • x = -(Q (N x) - N (Q x)) - μ • z + c := by
      have h2 : lam • x = Q a - μ • y - c := hJ.symm
      rw [hκ, add_smul lam μ x, h2, hQx, ← ha, hz]; module
    have h3 := hc x
    rw [hx1] at h3
    have h4 : ‖μ • z‖ ≤ R * ((A₄ + 1) * ε) := by rw [norm_smul, Real.norm_eq_abs]; gcongr
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_neg, hA₆]
    linarith
  have hμ2 : μ ^ 2 ≤ R ^ 2 := by rw [← sq_abs μ]; gcongr
  have e6 : κ ^ 2 ≤ A₇ * ε := by
    have h1 : κ ^ 2 • x = (1 + μ ^ 2) • (κ • a) - κ • ((1 + μ ^ 2) • a - κ • x) := by module
    have h2 : κ ^ 2 = ‖κ ^ 2 • x‖ := by
      rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
    have h3 : ‖(1 + μ ^ 2) • (κ • a)‖ ≤ (1 + R ^ 2) * ((2 * A₄ + 1) * ε) := by
      rw [norm_smul (1 + μ ^ 2) (κ • a), Real.norm_of_nonneg (by positivity)]; gcongr
    have h4 : ‖κ • ((1 + μ ^ 2) • a - κ • x)‖ ≤ 2 * R * (A₆ * ε) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    rw [h2, h1, hA₇]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have e7 : |κ| ≤ √(A₇ * ε) := Real.abs_le_sqrt e6
  have e8 : ‖a‖ ≤ √(A₇ * ε) + A₆ * ε := by
    have h1 : ‖a‖ ≤ ‖(1 + μ ^ 2) • a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (norm_nonneg a) (by linarith [sq_nonneg μ])
    have h2 := norm_le_norm_add_norm_sub (κ • x) ((1 + μ ^ 2) • a)
    have h3 : ‖κ • x‖ = |κ| := by rw [norm_smul, hx1, mul_one, Real.norm_eq_abs]
    rw [norm_sub_rev] at h2
    have h4 := norm_sub_rev (κ • x) ((1 + μ ^ 2) • a)
    linarith
  have e9 : (1 : ℝ) ≤ (C * K + R) * (√(A₇ * ε) + A₆ * ε) + (A₄ + 2) * ε := by
    have h1 : x = y + μ • a + z := by rw [hz]; abel
    have h2 : ‖μ • a‖ ≤ R * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
    have h3 : (C * K + R) * ‖a‖ ≤ (C * K + R) * (√(A₇ * ε) + A₆ * ε) := by gcongr
    have h4 := (norm_add_le (y + μ • a) z).trans (add_le_add_left (norm_add_le _ _) _)
    rw [← h1, hx1] at h4
    linarith
  linarith

/-- The lifting constant, from `ker N ⊆ im N` in a Banach space. -/
theorem exists_lift [CompleteSpace M] {N : M →L[ℝ] M} (hN : ∀ x, N (N x) = 0)
    (hk : ∀ z, N z = 0 → ∃ w, N w = z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, N z = 0 → ∃ w, N w = z ∧ ‖w‖ ≤ K * ‖z‖ := by
  haveI : CompleteSpace N.ker := N.isClosed_ker.completeSpace_coe
  let N' : M →L[ℝ] N.ker := N.codRestrict N.ker fun x => hN x
  obtain ⟨K, hK, h⟩ := N'.exists_preimage_norm_le fun z => by
    obtain ⟨w, hw⟩ := hk z z.2
    exact ⟨w, Subtype.ext hw⟩
  refine ⟨K, hK.le, fun z hz => ?_⟩
  obtain ⟨w, hw, hwb⟩ := h ⟨z, hz⟩
  exact ⟨w, congrArg Subtype.val hw, hwb⟩

/-- A bounded strongly null sequence is norm null after a finite rank operator. -/
theorem null_comp {U : ℕ → M →L[ℝ] M} (hU : ∀ x, Filter.Tendsto (fun n => U n x) Filter.atTop (nhds 0))
    (G : M →L[ℝ] M) [FiniteDimensional ℝ G.range] :
    Filter.Tendsto (fun n => ‖(U n).comp G‖) Filter.atTop (nhds 0) := by
  let b := finBasis ℝ G.range
  let G' : M →L[ℝ] G.range := G.codRestrict G.range fun x => ⟨x, rfl⟩
  let co : Fin (finrank ℝ G.range) → M →L[ℝ] ℝ := fun j =>
    (LinearMap.toContinuousLinearMap (b.coord j)).comp G'
  have hG : ∀ x, G x = ∑ j, co j x • (b j : M) := by
    intro x
    have h := congrArg (Subtype.val) (b.sum_repr (G' x))
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h.symm
  have hlim : Filter.Tendsto (fun n => ∑ j, ‖co j‖ * ‖U n (b j : M)‖) Filter.atTop (nhds 0) := by
    have : (0 : ℝ) = ∑ j : Fin (finrank ℝ G.range), ‖co j‖ * ‖(0 : M)‖ := by simp
    rw [this]
    exact tendsto_finsetSum _ fun j _ => ((hU _).norm).const_mul _
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.comp_apply, hG, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, norm_smul]
  calc ‖co j x‖ * ‖U n (b j : M)‖ ≤ (‖co j‖ * ‖x‖) * ‖U n (b j : M)‖ := by
        gcongr; exact (co j).le_opNorm x
    _ = _ := by ring

/-- The step marked GAP. -/
theorem no_odd_defect {N T S : M →L[ℝ] M} {K : ℝ} (hK : 0 ≤ K) (hN : ∀ x, N (N x) = 0)
    (hl : ∀ z, N z = 0 → ∃ w, N w = z ∧ ‖w‖ ≤ K * ‖z‖)
    {P : ℕ → M →L[ℝ] M} (hP : ∀ n x, P n (P n x) = P n x) (hP1 : ∀ n, ‖P n‖ ≤ 1)
    (hPN : ∀ n x, P n (N x) = N (P n x)) (hPf : ∀ n, FiniteDimensional ℝ (P n).range)
    (hPe : ∀ n, Even (finrank ℝ (P n).range))
    (hPs : ∀ x, Filter.Tendsto (fun n => P n x) Filter.atTop (nhds x))
    {v : M} {φ : M →L[ℝ] ℝ} (hv : v ≠ 0) (hφ : φ v = 1)
    (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x - φ x • v)
    (hρ : Filter.Tendsto (fun n => ‖(T.comp N - N.comp T).comp (1 - P n)‖) Filter.atTop (nhds 0)) :
    False := by
  have hSv : S v = 0 := by
    have h1 : T (S v) = 0 := by rw [hTS, hφ, one_smul, sub_self]
    rw [← hST (S v), h1, map_zero]
  set ρ := T.comp N - N.comp T with hρd
  let U : ℕ → M →L[ℝ] M := fun n => 1 - P n
  have hU : ∀ n x, U n x = x - P n x := fun n x => rfl
  have hU2 : ∀ n, ‖U n‖ ≤ 2 := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
    have h1 := (P n).le_opNorm x
    have h2 : ‖P n‖ * ‖x‖ ≤ 1 * ‖x‖ := by gcongr; exact hP1 n
    rw [hU]; linarith [norm_sub_le x (P n x)]
  have hUs : ∀ x, Filter.Tendsto (fun n => U n x) Filter.atTop (nhds 0) := by
    intro x; simpa [hU] using (tendsto_const_nhds (x := x)).sub (hPs x)
  -- σ = S N - N S
  let σ : M →L[ℝ] M := φ.smulRight (S (N v)) - S.comp (ρ.comp S)
  have hσ : ∀ x, S (N x) = N (S x) + σ x := by
    intro x
    have h1 : N x = N (T (S x)) + φ x • N v := by rw [hTS]; simp
    have h2 : N (T (S x)) = T (N (S x)) - ρ (S x) := by simp [hρd]
    simp only [σ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    rw [h1, h2, map_add, map_sub, hST, map_smul]; abel
  have hUσ : Filter.Tendsto (fun n => ‖(U n).comp σ‖) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := ((hρ.mul_const (2 * ‖S‖ * ‖S‖)).eventually_lt_const
      (show 0 * (2 * ‖S‖ * ‖S‖) < δ / 2 by simpa using half_pos hδ)).exists
    let G : M →L[ℝ] M := φ.smulRight (S (N v)) - S.comp ((ρ.comp (P m)).comp S)
    haveI : FiniteDimensional ℝ G.range := by
      haveI := hPf m
      let W : Submodule ℝ M := Submodule.span ℝ {S (N v)} ⊔ (P m).range.map (S.comp ρ : M →ₗ[ℝ] M)
      refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
      rintro _ ⟨x, rfl⟩
      refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · exact ⟨P m (S x), ⟨S x, rfl⟩, rfl⟩
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (null_comp hUs G) (δ / 2) (half_pos hδ)
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 := hn₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 ⊢
    have h2 : (U n).comp σ = (U n).comp G - (U n).comp (S.comp ((ρ.comp (1 - P m)).comp S)) := by
      ext x; simp [σ, G]
    have h3 : ‖(U n).comp (S.comp ((ρ.comp (1 - P m)).comp S))‖ ≤
        2 * (‖S‖ * (‖ρ.comp (1 - P m)‖ * ‖S‖)) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      · exact hU2 n
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    rw [h2]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith
  -- the projections
  let Q : ℕ → M →L[ℝ] M := fun n => 1 - T.comp ((U n).comp S)
  have hQa : ∀ n x, Q n x = T (P n (S x)) + φ x • v := by
    intro n x
    simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, hU, map_sub, hTS]
    abel
  have hφT : ∀ x, φ (T x) = 0 := by
    intro x
    have h1 := hTS (T x)
    rw [hST] at h1
    have h2 : φ (T x) • v = 0 := sub_eq_self.1 h1.symm
    exact (smul_eq_zero.1 h2).resolve_right hv
  have hQQ : ∀ n x, Q n (Q n x) = Q n x := by
    intro n x
    rw [hQa n (Q n x), hQa n x]
    simp only [map_add, map_smul, hST, hSv, hP, hφT, hφ, smul_zero, add_zero, zero_add, smul_eq_mul,
      mul_one]
  have hQn : ∀ n, ‖Q n‖ ≤ 1 + ‖T‖ * (2 * ‖S‖) := by
    intro n
    refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact hU2 n
  have hQN : ∀ n, (Q n).comp N - N.comp (Q n) =
      -((ρ.comp (1 - P n)).comp S + T.comp ((U n).comp σ)) := by
    intro n
    ext x
    have h1 := hσ x
    simp only [Q, hρd, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
      hU, h1, map_sub, map_add, hPN]
    abel
  have hlim : Filter.Tendsto (fun n => ‖(Q n).comp N - N.comp (Q n)‖) Filter.atTop (nhds 0) := by
    have h1 := (hρ.mul_const ‖S‖).add (hUσ.const_mul ‖T‖)
    rw [zero_mul, mul_zero, add_zero] at h1
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    rw [hQN, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _))
  obtain ⟨ε, hε, hmain⟩ := even_rank hK (C := 1 + ‖T‖ * (2 * ‖S‖)) (by positivity) hN hl
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
  haveI := hPf n
  let f : (P n).range × ℝ →ₗ[ℝ] M :=
    ((T : M →ₗ[ℝ] M).comp (P n).range.subtype).coprod (LinearMap.toSpanSingleton ℝ M v)
  have hfa : ∀ w t, f (w, t) = T (w : M) + t • v := fun w t => by
    simp [f, LinearMap.coprod_apply]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, t⟩ h
    rw [hfa] at h
    have h1 := congrArg S h
    rw [map_add, map_smul, hST, hSv, smul_zero, add_zero, map_zero] at h1
    rw [h1, map_zero, zero_add] at h
    have h2 := (smul_eq_zero.1 h).resolve_right hv
    exact Prod.ext (Subtype.ext h1) h2
  have hrange : LinearMap.range f = (Q n).range := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨_, ⟨u, rfl⟩⟩, t⟩, rfl⟩
      refine ⟨T (P n u) + t • v, ?_⟩
      change Q n (T (P n u) + t • v) = f (⟨P n u, _⟩, t)
      rw [hfa, hQa]
      simp only [map_add, map_smul, hST, hSv, hP, hφT, hφ, smul_zero, add_zero, zero_add,
        smul_eq_mul, mul_one]
    · rintro _ ⟨x, rfl⟩
      exact ⟨(⟨P n (S x), ⟨S x, rfl⟩⟩, φ x), by rw [hfa]; exact (hQa n x).symm⟩
  have hfin : FiniteDimensional ℝ (Q n).range := hrange ▸ inferInstance
  have heven := hmain (Q n) (hQQ n) hfin (hQn n) hn.le
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_prod, finrank_self] at heven
  exact (Nat.not_even_iff_odd.2 (hPe n).add_one) heven

end projection

end Helper1


end

namespace Conc

open H2

lemma Psi_zero : Psi 0 0 = 0 := by simp [Psi, psi_zero]

lemma abs_le_of_psi {u B : ℝ} (h : psi u ≤ B) : |u| ≤ 1 + 2 * B := by
  have h0 := psi_nonneg u
  rcases le_total |u| 1 with h1 | h1
  · linarith
  · have h2 := sq_le_psi u
    rw [← sq_abs] at h2
    have h3 : (1 + |u|) * psi u ≤ (2 * |u|) * B := by
      apply mul_le_mul _ h h0 (by positivity); linarith
    have h4 : |u| * |u| ≤ |u| * (2 * B) := by nlinarith
    have := le_of_mul_le_mul_left h4 (by linarith)
    linarith

lemma psi_le_Psi (x y : ℝ) : (2 / 3) * psi x ≤ Psi x y := by
  have := T_le_Psi x y 0
  simpa [T] using this

lemma coord_le {x y : ℝ} (h : Psi x y ≤ 4) : |x| ≤ 200 ∧ |y| ≤ 200 := by
  have h1 := psi_le_Psi x y
  have h2 := psi_le_Psi y 0
  have h3 := Psi_nilpotent_le x y
  have h4 := abs_le_of_psi (u := x) (B := 6) (by linarith)
  have h5 := abs_le_of_psi (u := y) (B := 96) (by linarith)
  constructor <;> linarith

lemma lift_scalar : ∃ B : ℝ, 0 ≤ B ∧ ∃ h : ℝ → ℝ, h 0 = 0 ∧
    ∀ y, |y| ≤ 200 → Psi (h y) y ≤ B * Psi y 0 := by
  obtain ⟨C, hC, hs⟩ := Psi_scale_le 200
  have hc : 0 < psi (1 / 2) := by
    have := sq_le_psi (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    nlinarith
  set c := (2 / 3) * psi (1 / 2) with hcd
  have hc' : 0 < c := by positivity
  have hB : 0 ≤ C * Psi 0 200 / c := div_nonneg (mul_nonneg hC.le (Psi_nonneg _ _)) hc'.le
  have key : ∀ y : ℝ, y ≠ 0 → |y| ≤ 200 → ∃ x, Psi x y ≤ C * Psi 0 200 / c * Psi y 0 := by
    intro y hy0 hy
    have hyp : 0 < |y| := abs_pos.2 hy0
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 1 / 2 ≤ 2 ^ m * |y| ∧ 2 ^ m * |y| ≤ 200 := by
      rcases le_total |y| 1 with h1 | h1
      · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / |y|) (y := 2)
          (by rw [le_div_iff₀ hyp]; linarith) (by norm_num)
        rw [le_div_iff₀ hyp] at hn1
        rw [div_lt_iff₀ hyp, pow_succ] at hn2
        exact ⟨n, by linarith, by linarith⟩
      · exact ⟨0, by simp; linarith, by simpa using hy⟩
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    have hy' : |2 ^ m * y| = 2 ^ m * |y| := by rw [abs_mul, abs_of_pos hp]
    have hback : (2 ^ m)⁻¹ * (2 ^ m * y) = y := by field_simp
    have h1 := hs m 0 (2 ^ m * y) (by simp) (by rw [hy']; exact hm2)
    rw [hback] at h1
    refine ⟨_, h1.trans ?_⟩
    have h2 : Psi 0 (2 ^ m * y) ≤ Psi 0 200 := by
      rw [Psi_eq, Psi_eq]
      refine (summable_T _ _).tsum_le_tsum (fun j => ?_) (summable_T _ _)
      unfold T
      refine mul_le_mul_of_nonneg_left (psi_mono ?_) (by positivity)
      have : |2 ^ m * y| ≤ |(200 : ℝ)| := by
        rw [hy', abs_of_pos (by norm_num : (0 : ℝ) < 200)]; exact hm2
      rw [zero_add, zero_add, abs_mul, abs_mul ((2 : ℝ) ^ j) ((j : ℝ) * 200), abs_mul (j : ℝ) (2 ^ m * y),
        abs_mul (j : ℝ) 200]
      gcongr
    have h3 := Psi_scale_ge m (2 ^ m * y) 0
    rw [mul_zero, sub_zero, mul_zero, hback] at h3
    have h4 : c ≤ Psi (2 ^ m * y) 0 := by
      refine le_trans ?_ (psi_le_Psi _ _)
      refine mul_le_mul_of_nonneg_left (psi_mono ?_) (by norm_num)
      rw [hy', abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hm1
    have h5 : (1 / 3) ^ m * c ≤ Psi y 0 := le_trans (by gcongr) h3
    calc C * ((1 / 3) ^ m * Psi 0 (2 ^ m * y)) ≤ C * ((1 / 3) ^ m * Psi 0 200) := by gcongr
      _ = C * Psi 0 200 / c * ((1 / 3) ^ m * c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hB
  classical
  refine ⟨_, hB, fun y => if hy : y ≠ 0 ∧ |y| ≤ 200 then (key y hy.1 hy.2).choose else 0, by simp, ?_⟩
  intro y hy
  by_cases h0 : y = 0
  · subst h0; simp [Psi_zero]
  · have := (key y h0 hy).choose_spec
    simpa [h0, hy] using this

abbrev V := ℕ →₀ (ℝ × ℝ)

noncomputable def A (z : V) : ℝ := z.sum fun _ q => Psi q.1 q.2

lemma A_eq (z : V) {s : Finset ℕ} (hs : z.support ⊆ s) : A z = ∑ i ∈ s, Psi (z i).1 (z i).2 :=
  Finsupp.sum_of_support_subset _ hs _ (by simp [Psi_zero])

lemma sum_le_A (z : V) (s : Finset ℕ) : ∑ i ∈ s, Psi (z i).1 (z i).2 ≤ A z := by
  classical
  rw [A_eq z (Finset.subset_union_right (s₁ := s) (s₂ := z.support))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => Psi_nonneg _ _)

lemma Psi_le_A (z : V) (i : ℕ) : Psi (z i).1 (z i).2 ≤ A z := by
  simpa using sum_le_A z {i}

lemma A_nonneg (z : V) : 0 ≤ A z := Finset.sum_nonneg fun _ _ => Psi_nonneg _ _

noncomputable def pJ (J : Finset ℕ) : V →ₗ[ℝ] V where
  toFun z := z.filter (· ∈ J)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

lemma pJ_apply (J : Finset ℕ) (z : V) (i : ℕ) : pJ J z i = if i ∈ J then z i else 0 :=
  Finsupp.filter_apply _ _ _

noncomputable def nu : V →ₗ[ℝ] V :=
  Finsupp.mapRange.linearMap ((LinearMap.inl ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ ℝ))

lemma nu_apply (z : V) (i : ℕ) : nu z i = ((z i).2, 0) := by simp [nu]

lemma A_nu (z : V) : A (nu z) ≤ 16 * A z := by
  have hs : (nu z).support ⊆ z.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h; apply hi; rw [nu_apply, h]; rfl
  rw [A_eq _ hs, A_eq z (le_refl _), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [nu_apply]; exact Psi_nilpotent_le _ _

lemma ite_sum_le {K : ℕ} {J : Fin K → Finset ℕ} (hJ : Pairwise fun j k => Disjoint (J j) (J k))
    (i : ℕ) {a : ℝ} (ha : 0 ≤ a) : ∑ k, (if i ∈ J k then a else 0) ≤ a := by
  by_cases h : ∃ k, i ∈ J k
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      rw [if_neg]
      intro hij
      exact Finset.disjoint_left.1 (hJ hj) hij hk
    · simp
  · push Not at h
    simp [h, ha]

lemma glue {K : ℕ} {J : Fin K → Finset ℕ} (hJ : Pairwise fun j k => Disjoint (J j) (J k))
    (w : Fin K → V) (i : ℕ) :
    (∑ k, pJ (J k) (w k)) i = 0 ∨ ∃ k, i ∈ J k ∧ (∑ k, pJ (J k) (w k)) i = w k i := by
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ k, i ∈ J k
  · obtain ⟨k, hk⟩ := h
    refine Or.inr ⟨k, hk, ?_⟩
    rw [Finset.sum_eq_single k]
    · rw [pJ_apply, if_pos hk]
    · intro j _ hj
      rw [pJ_apply, if_neg]
      intro hij
      exact Finset.disjoint_left.1 (hJ hj) hij hk
    · simp
  · push Not at h
    refine Or.inl (Finset.sum_eq_zero fun k _ => ?_)
    rw [pJ_apply, if_neg (h k)]

lemma A_glue {K : ℕ} {J : Fin K → Finset ℕ} (hJ : Pairwise fun j k => Disjoint (J j) (J k))
    (w : Fin K → V) (hw : ∀ k, A (w k) ≤ 4) : A (∑ k, pJ (J k) (w k)) ≤ K * 4 := by
  rw [A_eq _ (le_refl _)]
  calc _ ≤ ∑ i ∈ (∑ k, pJ (J k) (w k)).support, ∑ k, Psi (w k i).1 (w k i).2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases glue hJ w i with h | ⟨k, _, h⟩
        · rw [h]; simp only [Prod.fst_zero, Prod.snd_zero, Psi_zero]
          exact Finset.sum_nonneg fun _ _ => Psi_nonneg _ _
        · rw [h]
          exact Finset.single_le_sum (f := fun k => Psi (w k i).1 (w k i).2)
            (fun _ _ => Psi_nonneg _ _) (Finset.mem_univ k)
    _ = ∑ k, ∑ i ∈ (∑ k, pJ (J k) (w k)).support, Psi (w k i).1 (w k i).2 := Finset.sum_comm
    _ ≤ ∑ _k : Fin K, (4 : ℝ) := Finset.sum_le_sum fun k _ => (sum_le_A _ _).trans (hw k)
    _ = K * 4 := by simp

lemma U_A : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : Fin (3 ^ m) → V),
    Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, A (w k) ≤ 4) →
    A (((2 : ℝ)⁻¹) ^ m • ((∑ k, pJ (J k) (w k)) - (m : ℝ) • nu (∑ k, pJ (J k) (w k)))) ≤ C := by
  obtain ⟨C, hC, hs⟩ := Psi_scale_le 200
  refine ⟨C * 4, by positivity, fun m J w hJ hw => ?_⟩
  have hA := A_glue hJ w hw
  have hb : ∀ i, |((∑ k, pJ (J k) (w k)) i).1| ≤ 200 ∧ |((∑ k, pJ (J k) (w k)) i).2| ≤ 200 := by
    intro i
    rcases glue hJ w i with h | ⟨k, _, h⟩
    · rw [h]; simp
    · rw [h]; exact coord_le ((Psi_le_A _ _).trans (hw k))
  generalize (∑ k, pJ (J k) (w k)) = z at hA hb ⊢
  have hd : ∀ i, (((2 : ℝ)⁻¹) ^ m • (z - (m : ℝ) • nu z)) i =
      ((2 ^ m)⁻¹ * ((z i).1 - m * (z i).2), (2 ^ m)⁻¹ * (z i).2) := by
    intro i
    simp [nu_apply, inv_pow, Prod.ext_iff]
  have hsub : (((2 : ℝ)⁻¹) ^ m • (z - (m : ℝ) • nu z)).support ⊆ z.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h; apply hi; rw [hd, h]; simp
  rw [A_eq _ hsub]
  calc _ ≤ ∑ i ∈ z.support, C * ((1 / 3) ^ m * Psi (z i).1 (z i).2) :=
        Finset.sum_le_sum fun i _ => by rw [hd]; exact hs m _ _ (hb i).1 (hb i).2
    _ = C * ((1 / 3) ^ m * A z) := by rw [A_eq z (le_refl _), Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * ((1 / 3) ^ m * (((3 ^ m : ℕ) : ℝ) * 4)) := by gcongr
    _ = C * 4 := by push_cast; rw [← mul_assoc ((1 / 3 : ℝ) ^ m), ← mul_pow]; norm_num

lemma L_A (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : V)
    (hJ : Pairwise fun j k => Disjoint (J j) (J k)) (hw : A w ≤ 4) :
    ∃ k, A (pJ (J k) ((2 : ℝ) ^ m • (w + (m : ℝ) • nu w))) ≤ 4 := by
  set u : V := (2 : ℝ) ^ m • (w + (m : ℝ) • nu w) with hu
  have hui : ∀ i, u i = (2 ^ m * ((w i).1 + m * (w i).2), 2 ^ m * (w i).2) := by
    intro i; simp [hu, nu_apply, Prod.ext_iff]; ring
  have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 : ∀ i, Psi (u i).1 (u i).2 ≤ 3 ^ m * Psi (w i).1 (w i).2 := by
    intro i
    have h := Psi_scale_ge m (u i).1 (u i).2
    have e1 : (2 ^ m)⁻¹ * ((u i).1 - m * (u i).2) = (w i).1 := by rw [hui]; field_simp; ring
    have e2 : (2 ^ m)⁻¹ * (u i).2 = (w i).2 := by rw [hui]; field_simp
    rw [e1, e2] at h
    calc Psi (u i).1 (u i).2 = 3 ^ m * ((1 / 3) ^ m * Psi (u i).1 (u i).2) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  have hsum : ∑ k, A (pJ (J k) u) ≤ ∑ _k : Fin (3 ^ m), (4 : ℝ) := by
    calc ∑ k, A (pJ (J k) u)
        = ∑ k, ∑ i ∈ u.support, (if i ∈ J k then Psi (u i).1 (u i).2 else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsub : (pJ (J k) u).support ⊆ u.support := by
            intro i hi
            rw [Finsupp.mem_support_iff] at hi ⊢
            intro h; apply hi; rw [pJ_apply, h]; simp
          rw [A_eq _ hsub]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pJ_apply]; split_ifs <;> simp [Psi_zero]
      _ = ∑ i ∈ u.support, ∑ k, (if i ∈ J k then Psi (u i).1 (u i).2 else 0) := Finset.sum_comm
      _ ≤ ∑ i ∈ u.support, Psi (u i).1 (u i).2 :=
          Finset.sum_le_sum fun i _ => ite_sum_le hJ i (Psi_nonneg _ _)
      _ ≤ ∑ i ∈ u.support, 3 ^ m * Psi (w i).1 (w i).2 := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 ^ m * ∑ i ∈ u.support, Psi (w i).1 (w i).2 := by rw [Finset.mul_sum]
      _ ≤ 3 ^ m * 4 := by gcongr; exact (sum_le_A w _).trans hw
      _ = _ := by simp
  have : Nonempty (Fin (3 ^ m)) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨k, hk⟩

lemma lift_A : ∃ B : ℝ, 0 ≤ B ∧ ∀ w : V, A (nu w) ≤ 4 → ∃ u : V, nu u = nu w ∧ A u ≤ B := by
  obtain ⟨B, hB, h, h0, hh⟩ := lift_scalar
  refine ⟨B * 4, by positivity, fun w hw => ?_⟩
  let u : V := w.mapRange (fun q => (h q.2, q.2)) (by simp [h0])
  have hu : ∀ i, u i = (h (w i).2, (w i).2) := fun i => by simp [u]
  refine ⟨u, by ext i <;> simp [nu_apply, hu], ?_⟩
  have hsub : u.support ⊆ w.support := Finsupp.support_mapRange
  rw [A_eq u hsub]
  calc _ ≤ ∑ i ∈ w.support, B * Psi (nu w i).1 (nu w i).2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hc := (Psi_le_A (nu w) i).trans hw
        rw [nu_apply] at hc ⊢
        rw [hu]
        exact hh _ (coord_le hc).1
    _ = B * ∑ i ∈ w.support, Psi (nu w i).1 (nu w i).2 := by rw [Finset.mul_sum]
    _ ≤ B * 4 := by gcongr; exact (sum_le_A _ _).trans hw

end Conc

namespace Conc

open H2

lemma scal {a b C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (h : ∀ t : ℝ, 0 < t → t * a ≤ 1 / 2 → t * b ≤ C) :
    b ≤ 2 * C * a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (2 * C + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hr : 0 < a + δ := by positivity
  have h1 := h (2 * (a + δ))⁻¹ (by positivity)
    (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
  rw [inv_mul_le_iff₀ (by positivity)] at h1
  have h2 : 2 * C * δ ≤ ε := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

section
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  (ι : V →ₗ[ℝ] M)

omit [CompleteSpace M] in
lemma homog (hlow : ∀ z, ‖ι z‖ ≤ 1 / 2 → A z ≤ 4) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : V →ₗ[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ z, A z ≤ 4 → ‖L z‖ ≤ C) (z : V) :
    ‖L z‖ ≤ 2 * C * ‖ι z‖ := by
  refine scal (norm_nonneg _) hC fun t ht h1 => ?_
  have h2 := h (t • z) (hlow _ (by rwa [map_smul, norm_smul, Real.norm_of_nonneg ht.le]))
  rwa [map_smul, norm_smul, Real.norm_of_nonneg ht.le] at h2

lemma even_exact {M : Type*} [AddCommGroup M] [Module ℝ M] (N : M →ₗ[ℝ] M) (F : Submodule ℝ M)
    [FiniteDimensional ℝ F] (hNN : ∀ x, N (N x) = 0) (hF : ∀ x ∈ F, N x ∈ F)
    (hex : ∀ x ∈ F, N x = 0 → ∃ y ∈ F, N y = x) : Even (Module.finrank ℝ F) := by
  let G : F →ₗ[ℝ] F := N.restrict hF
  have hG : LinearMap.ker G = LinearMap.range G := by
    ext x
    constructor
    · intro hx
      have hx' : N x = 0 := by
        have := congrArg Subtype.val (LinearMap.mem_ker.1 hx); simpa [G] using this
      obtain ⟨y, hy, hyx⟩ := hex x x.2 hx'
      exact ⟨⟨y, hy⟩, Subtype.ext (by simpa [G] using hyx)⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.2 (Subtype.ext (by simp [G, hNN]))
  have h := LinearMap.finrank_range_add_finrank_ker G
  rw [hG] at h
  exact ⟨_, h.symm⟩

theorem core (hd : DenseRange ι) (hup : ∀ (z : V) (B : ℝ), A z ≤ B → ‖ι z‖ ≤ 1 + B)
    (hlow : ∀ z, ‖ι z‖ ≤ 1 / 2 → A z ≤ 4) (hmono : ∀ J z, ‖ι (pJ J z)‖ ≤ ‖ι z‖) :
    ¬ FiniteDimensional ℝ M ∧ ∀ (T S : M →L[ℝ] M) (v : M) (φ : M →L[ℝ] ℝ), v ≠ 0 → φ v = 1 →
      (∀ x, S (T x) = x) → (∀ x, T (S x) = x - φ x • v) → False := by
  classical
  -- operators
  let P : Finset ℕ → M →L[ℝ] M := fun J => (ι ∘ₗ pJ J).extendOfNorm ι
  have hP : ∀ J z, P J (ι z) = ι (pJ J z) := fun J z =>
    LinearMap.extendOfNorm_eq hd ⟨1, fun x => by simpa using hmono J x⟩ z
  have hPnorm : ∀ J v, ‖P J v‖ ≤ ‖v‖ := fun J v => by
    simpa using LinearMap.norm_extendOfNorm_apply_le (f := ι ∘ₗ pJ J) hd 1
      (fun x => by simpa using hmono J x) v
  have hnu : ∀ z, ‖ι (nu z)‖ ≤ 2 * 65 * ‖ι z‖ := fun z =>
    homog ι hlow (ι ∘ₗ nu) (by norm_num) (fun z hz => by
      have := hup (nu z) 64 ((A_nu z).trans (by linarith)); simp only [LinearMap.comp_apply]
      linarith) z
  let N : M →L[ℝ] M := (ι ∘ₗ nu).extendOfNorm ι
  have hN : ∀ z, N (ι z) = ι (nu z) := fun z => LinearMap.extendOfNorm_eq hd ⟨_, hnu⟩ z
  have ext : ∀ {F G : M →L[ℝ] M}, (∀ z, F (ι z) = G (ι z)) → ∀ v, F v = G v := fun {F G} h v =>
    congrFun (hd.equalizer F.continuous G.continuous (funext h)) v
  have hNN : ∀ v, N (N v) = 0 := ext (F := N.comp N) (G := 0) fun z => by
    simp only [ContinuousLinearMap.comp_apply, hN, zero_apply]
    rw [show nu (nu z) = 0 by ext i <;> simp [nu_apply], map_zero]
  have hPmul : ∀ I J v, P I (P J v) = P (I ∩ J) v := fun I J =>
    ext (F := (P I).comp (P J)) fun z => by
      simp only [ContinuousLinearMap.comp_apply, hP]
      congr 1; ext i <;> simp only [pJ_apply, Finset.mem_inter] <;> by_cases h1 : i ∈ I <;>
        by_cases h2 : i ∈ J <;> simp [h1, h2]
  have hPadd : ∀ I J v, Disjoint I J → P (I ∪ J) v = P I v + P J v := fun I J v hIJ =>
    ext (G := P I + P J) (fun z => by
      simp only [add_apply, hP]
      rw [← map_add]
      congr 1
      refine Finsupp.ext fun i => ?_
      rw [Finsupp.add_apply, pJ_apply, pJ_apply, pJ_apply]
      by_cases h1 : i ∈ I
      · have h2 : i ∉ J := Finset.disjoint_left.1 hIJ h1
        simp [h1, h2]
      · simp [h1]) v
  have hPN : ∀ J v, P J (N v) = N (P J v) := fun J =>
    ext (F := (P J).comp N) (G := N.comp (P J)) fun z => by
      simp only [ContinuousLinearMap.comp_apply, hP, hN]
      congr 1
      refine Finsupp.ext fun i => ?_
      rw [pJ_apply, nu_apply, nu_apply, pJ_apply]
      split_ifs
      · rfl
      · rfl
  have hPfin : ∀ J, FiniteDimensional ℝ (LinearMap.range (P J : M →ₗ[ℝ] M)) := by
    intro J
    let e : (J → ℝ × ℝ) →ₗ[ℝ] M := ∑ i : J, (ι ∘ₗ Finsupp.lsingle (i : ℕ)) ∘ₗ LinearMap.proj i
    have hcl : IsClosed ((LinearMap.range e : Submodule ℝ M) : Set M) :=
      Submodule.closed_of_finiteDimensional _
    have hle : ∀ v, P J v ∈ LinearMap.range e := fun v =>
      hd.induction_on (p := fun v => P J v ∈ LinearMap.range e) v
        (hcl.preimage (P J).continuous) fun z => by
          refine ⟨fun i => z i, ?_⟩
          rw [hP]
          have : pJ J z = ∑ i : J, Finsupp.single (i : ℕ) (z i) := by
            refine Finsupp.ext fun j => ?_
            rw [pJ_apply, Finsupp.finsetSum_apply,
              Finset.sum_coe_sort J (fun i => (Finsupp.single i (z i)) j)]
            simp [Finsupp.single_apply]
          rw [this, map_sum]
          simp [e]
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range e) ?_
    rintro _ ⟨v, rfl⟩
    exact hle v
  have hPlim : ∀ v, Filter.Tendsto (fun n => P (Finset.range n) v) Filter.atTop (nhds v) := by
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z, hz⟩ := hd.exists_dist_lt v (show 0 < ε / 2 by positivity)
    refine ⟨z.support.sup id + 1, fun n hn => ?_⟩
    have h1 : P (Finset.range n) (ι z) = ι z := by
      rw [hP]; congr 1
      refine Finsupp.ext fun i => ?_
      rw [pJ_apply]
      split_ifs with h
      · rfl
      · symm; by_contra h0
        have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h0)
        rw [Finset.mem_range] at h; simp only [id] at this; omega
    have h2 := hPnorm (Finset.range n) (v - ι z)
    rw [map_sub, h1] at h2
    rw [dist_eq_norm] at hz ⊢
    calc ‖P (Finset.range n) v - v‖ = ‖(P (Finset.range n) v - ι z) - (v - ι z)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith
  -- upper block estimate
  obtain ⟨C, hC, hUA⟩ := U_A
  have hU : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (z : Fin (3 ^ m) → M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → (∀ k, P (J k) (z k) = z k) →
      (∀ k, ‖z k‖ ≤ 1) →
      ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, z k) - (m : ℝ) • N (∑ k, z k))‖ ≤ 2 * (1 + C) := by
    intro m J z hJ hz hz1
    have key : ∀ z : Fin (3 ^ m) → M, ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, P (J k) (z k)) -
        (m : ℝ) • N (∑ k, P (J k) (z k)))‖ ≤ 2 * (1 + C) * ‖z‖ := by
      intro z
      refine (DenseRange.piMap (fun _ : Fin (3 ^ m) => hd)).induction_on
        (p := fun z : Fin (3 ^ m) → M => ‖((2 : ℝ)⁻¹) ^ m • ((∑ k, P (J k) (z k)) -
          (m : ℝ) • N (∑ k, P (J k) (z k)))‖ ≤ 2 * (1 + C) * ‖z‖) z
        (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
      refine scal (norm_nonneg _) (by positivity) fun t ht h1 => ?_
      have h2 : ∀ k, A (t • w k) ≤ 4 := fun k => hlow _ (by
        rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le]
        refine le_trans ?_ h1
        gcongr
        exact norm_le_pi_norm (Pi.map (fun _ => ι) w) k)
      have h3 := hup _ _ (hUA m J (fun k => t • w k) hJ h2)
      have h4 : ι (((2 : ℝ)⁻¹) ^ m • ((∑ k, pJ (J k) (t • w k)) -
          (m : ℝ) • nu (∑ k, pJ (J k) (t • w k)))) = t • (((2 : ℝ)⁻¹) ^ m •
          ((∑ k, P (J k) (Pi.map (fun _ => ι) w k)) -
          (m : ℝ) • N (∑ k, P (J k) (Pi.map (fun _ => ι) w k)))) := by
        simp only [Pi.map_apply, hP, map_smul, map_sub, map_sum, hN, ← Finset.smul_sum]
        module
      rwa [h4, norm_smul, Real.norm_of_nonneg ht.le] at h3
    have h := key z
    simp only [hz] at h
    refine h.trans ?_
    have : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hz1
    calc 2 * (1 + C) * ‖z‖ ≤ 2 * (1 + C) * 1 := by gcongr
      _ = _ := mul_one _
  -- lower block estimate
  have hL : ∀ (m : ℕ) (J : Fin (3 ^ m) → Finset ℕ) (w : M),
      Pairwise (fun j k => Disjoint (J j) (J k)) → ‖w‖ ≤ 1 / 4 →
      ∃ k, ‖P (J k) ((2 : ℝ) ^ m • (w + (m : ℝ) • N w))‖ ≤ 6 := by
    intro m J w hJ hw
    let G : M →L[ℝ] M := (2 : ℝ) ^ m • (1 + (m : ℝ) • N)
    have hG : ∀ x, G x = (2 : ℝ) ^ m • (x + (m : ℝ) • N x) := fun x => rfl
    obtain ⟨z, hz⟩ := hd.exists_dist_lt w (show 0 < min (1 / 4) (1 / (‖G‖ + 1)) by positivity)
    rw [dist_eq_norm] at hz
    have hz1 := hz.trans_le (min_le_left _ _)
    have hz2 := hz.trans_le (min_le_right _ _)
    have h1 : ‖ι z‖ ≤ 1 / 2 := by
      have := norm_sub_norm_le (ι z) w
      rw [norm_sub_rev] at this; linarith
    obtain ⟨k, hk⟩ := L_A m J z hJ (hlow z h1)
    refine ⟨k, ?_⟩
    have h2 := hup _ _ hk
    have h3 : ι (pJ (J k) ((2 : ℝ) ^ m • (z + (m : ℝ) • nu z))) = P (J k) (G (ι z)) := by
      rw [← hP, hG, hN]; simp only [map_smul, map_add]
    rw [h3] at h2
    have h4 : ‖P (J k) (G (w - ι z))‖ ≤ 1 := by
      refine (hPnorm _ _).trans ((G.le_opNorm _).trans ?_)
      rw [lt_div_iff₀ (by positivity)] at hz2
      nlinarith [norm_nonneg (w - ι z), norm_nonneg G]
    rw [← hG]
    calc ‖P (J k) (G w)‖ = ‖P (J k) (G (w - ι z)) + P (J k) (G (ι z))‖ := by
          rw [← map_add, ← map_add, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 6 := by linarith
  -- exactness with a constant
  obtain ⟨B, hB, hlift⟩ := lift_A
  have hlift' : ∀ (w : V) (ε : ℝ), 0 < ε → ∃ u : V, nu u = nu w ∧
      ‖ι u‖ ≤ 2 * (1 + B) * (‖ι (nu w)‖ + ε) := by
    intro w ε hε
    set r := ‖ι (nu w)‖ + ε with hr
    have hr0 : 0 < r := by positivity
    have h1 : A (nu ((2 * r)⁻¹ • w)) ≤ 4 := hlow _ (by
      rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity)]; linarith)
    obtain ⟨u, hu1, hu2⟩ := hlift _ h1
    refine ⟨(2 * r) • u, ?_, ?_⟩
    · rw [map_smul, hu1, map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 2 * r * ‖ι u‖ ≤ 2 * r * (1 + B) := by gcongr; exact hup _ _ hu2
        _ = _ := by ring
  have hl : ∀ z, N z = 0 → ∃ w, N w = z ∧ ‖w‖ ≤ (4 * (1 + B) + 1) * ‖z‖ := by
    let Y : AddSubgroup M := (LinearMap.range (ι ∘ₗ nu)).toAddSubgroup
    let f : NormedAddGroupHom M M := (N : M →ₗ[ℝ] M).toAddMonoidHom.mkNormedAddGroupHom ‖N‖ N.le_opNorm
    have hf : ∀ x, f x = N x := fun x => rfl
    have hyp : f.SurjectiveOnWith Y (4 * (1 + B)) := by
      rintro _ ⟨w, rfl⟩
      by_cases h0 : ‖ι (nu w)‖ = 0
      · refine ⟨0, ?_, ?_⟩
        · rw [map_zero]; exact (norm_eq_zero.1 h0).symm
        · rw [norm_zero]; positivity
      · obtain ⟨u, hu1, hu2⟩ := hlift' w ‖ι (nu w)‖ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        refine ⟨ι u, ?_, ?_⟩
        · rw [hf, hN, hu1]; rfl
        · refine hu2.trans (le_of_eq ?_)
          simp only [LinearMap.comp_apply]; ring
    have hyp' := controlled_closure_of_complete (f := f) (K := Y) (C := 4 * (1 + B)) (ε := 1)
      (by positivity) one_pos hyp
    intro z hz
    refine hyp' z ?_
    change z ∈ closure (Y : Set M)
    rw [Metric.mem_closure_iff]
    intro ε hε
    set D := 1 + 2 * (1 + B) * (‖N‖ + 1) with hD
    have hD0 : 0 < D := by positivity
    obtain ⟨w, hw⟩ := hd.exists_dist_lt z (show 0 < ε / D by positivity)
    rw [dist_eq_norm] at hw
    have h1 : ‖ι (nu w)‖ ≤ ‖N‖ * (ε / D) := by
      have : ι (nu w) = -N (z - ι w) := by rw [map_sub, hz, hN]; abel
      rw [this, norm_neg]
      exact (N.le_opNorm _).trans (by gcongr)
    obtain ⟨u, hu1, hu2⟩ := hlift' w (ε / D) (by positivity)
    refine ⟨ι (w - u), ?_, ?_⟩
    · refine ⟨(w - u).mapRange (fun q => ((0 : ℝ), q.1)) (by simp), ?_⟩
      change ι (nu _) = _
      congr 1
      have h2 : ∀ i, ((w - u) i).2 = 0 := fun i => by
        have := congrArg Prod.fst (DFunLike.congr_fun hu1 i)
        rw [nu_apply, nu_apply] at this
        simp only [Finsupp.sub_apply, Prod.snd_sub]
        simp only at this
        linarith
      refine Finsupp.ext fun i => ?_
      rw [nu_apply, Finsupp.mapRange_apply]
      exact Prod.ext rfl (h2 i).symm
    · rw [dist_eq_norm, map_sub]
      calc ‖z - (ι w - ι u)‖ = ‖(z - ι w) + ι u‖ := by congr 1; abel
        _ ≤ ‖z - ι w‖ + ‖ι u‖ := norm_add_le _ _
        _ < ε / D + 2 * (1 + B) * (‖N‖ * (ε / D) + ε / D) := by
            refine add_lt_add_of_lt_of_le hw (hu2.trans ?_); gcongr
        _ = D * (ε / D) := by rw [hD]; ring
        _ = ε := by field_simp
  have hPe : ∀ J, Even (Module.finrank ℝ (LinearMap.range (P J : M →ₗ[ℝ] M))) := by
    intro J
    have := hPfin J
    have hPP : ∀ x, P J (P J x) = P J x := fun x => by rw [hPmul, Finset.inter_self]
    refine even_exact (N : M →ₗ[ℝ] M) _ hNN ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨N x, hPN J x⟩
    · rintro _ ⟨x, rfl⟩ hx
      obtain ⟨y, hy, -⟩ := hl _ hx
      refine ⟨P J y, ⟨y, rfl⟩, ?_⟩
      change N (P J y) = P J x
      rw [← hPN, hy]
      exact hPP x
  refine ⟨fun hfd => ?_, fun T S v φ hv hφ hST hTS => ?_⟩
  · let e : ℕ → M := fun n => ι (Finsupp.single n ((1 : ℝ), (0 : ℝ)))
    have he0 : ∀ n, e n ≠ 0 := by
      intro n h0
      have h1 : A ((201 : ℝ) • (Finsupp.single n ((1 : ℝ), (0 : ℝ)) : V)) ≤ 4 := hlow _ (by
        rw [map_smul]; change ‖(201 : ℝ) • e n‖ ≤ 1 / 2; rw [h0]; simp)
      have h2 := (coord_le ((Psi_le_A _ n).trans h1)).1
      simp at h2
      norm_num at h2
    have hPe' : ∀ n k, P {n} (e k) = if k = n then e k else 0 := by
      intro n k
      change P {n} (ι _) = _
      rw [hP]
      split_ifs with h
      · subst h; change _ = ι _; congr 1
        refine Finsupp.ext fun i => ?_
        rw [pJ_apply]
        split_ifs with h
        · rfl
        · rw [Finset.mem_singleton] at h
          rw [Finsupp.single_apply, if_neg (Ne.symm h)]
      · rw [show pJ {n} (Finsupp.single k ((1 : ℝ), (0 : ℝ))) = 0 from ?_, map_zero]
        refine Finsupp.ext fun i => ?_
        rw [pJ_apply]
        split_ifs with h'
        · rw [Finset.mem_singleton] at h'
          subst h'; rw [Finsupp.single_apply, if_neg h]; rfl
        · rfl
    have hli : LinearIndependent ℝ e := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (P {i}) hc
      rw [map_sum, map_zero, Finset.sum_eq_single i] at h
      · rw [map_smul, hPe', if_pos rfl] at h
        exact (smul_eq_zero.1 h).resolve_right (he0 i)
      · intro j _ hj
        rw [map_smul, hPe', if_neg hj, smul_zero]
      · intro h'; exact absurd hi h'
    have := hli.finite_of_isNoetherian
    exact not_finite ℕ
  · have hρ := OMA.S_mo_501037.H3.commutator_tendsto N hNN P hPmul hPadd hPnorm hPfin hPlim
      (2 * (1 + C)) (1 / 4) 6 (by norm_num) hU hL T
    exact Helper1.no_odd_defect (N := N) (T := T) (S := S) (K := 4 * (1 + B) + 1) (by positivity)
      hNN hl (P := fun n => P (Finset.range n))
      (fun n x => by rw [hPmul, Finset.inter_self])
      (fun n => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact hPnorm _ x)
      (fun n x => hPN _ x) (fun n => hPfin _) (fun n => hPe _) hPlim hv hφ hST hTS hρ

end

end Conc

namespace Conc

open H2 OMA.S_mo_501037

noncomputable def io (f g : ℕ → Lp01 (3 / 2)) : V →ₗ[ℝ] Lp01 (3 / 2) :=
  Finsupp.lsum ℝ fun i => (LinearMap.fst ℝ ℝ ℝ).smulRight (f i) + (LinearMap.snd ℝ ℝ ℝ).smulRight (g i)

lemma io_apply (f g : ℕ → Lp01 (3 / 2)) (z : V) {s : Finset ℕ} (hs : z.support ⊆ s) :
    io f g z = ∑ i ∈ s, ((z i).1 • f i + (z i).2 • g i) := by
  have h : io f g z = z.sum fun i q => q.1 • f i + q.2 • g i := by
    rw [io, Finsupp.lsum_apply]; rfl
  rw [h]
  exact Finsupp.sum_of_support_subset _ hs _ (by simp)

theorem no_iso {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (h : ∀ (T S : M →L[ℝ] M) (v : M) (φ : M →L[ℝ] ℝ), v ≠ 0 → φ v = 1 →
      (∀ x, S (T x) = x) → (∀ x, T (S x) = x - φ x • v) → False)
    (hinf : ¬ FiniteDimensional ℝ M) : ∃ H : Submodule ℝ M, IsClosed (H : Set M) ∧
      Module.finrank ℝ (M ⧸ H) = 1 ∧ ¬ Nonempty (M ≃L[ℝ] H) := by
  have hnt : Nontrivial M := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hinf inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  refine ⟨LinearMap.ker (φ : M →ₗ[ℝ] ℝ), φ.isClosed_ker, ?_, ?_⟩
  · have hs : Function.Surjective (φ : M →ₗ[ℝ] ℝ) := fun r => ⟨r • v, by simp [hφ]⟩
    rw [((φ : M →ₗ[ℝ] ℝ).quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self]
  · rintro ⟨e⟩
    let R : M →L[ℝ] LinearMap.ker (φ : M →ₗ[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ M - φ.smulRight v).codRestrict _ fun x => by
        simp [hφ]
    have hR : ∀ x, ((R x : LinearMap.ker (φ : M →ₗ[ℝ] ℝ)) : M) = x - φ x • v := fun x => rfl
    refine h ((Submodule.subtypeL _).comp (e : M →L[ℝ] LinearMap.ker (φ : M →ₗ[ℝ] ℝ)))
      ((e.symm : LinearMap.ker (φ : M →ₗ[ℝ] ℝ) →L[ℝ] M).comp R) v φ hv hφ ?_ ?_
    · intro x
      change e.symm (R (e x : M)) = x
      have : R (e x : M) = e x := Subtype.ext (by
        have h0 : φ (e x : M) = 0 := (e x).2
        rw [hR, h0, zero_smul, sub_zero])
      rw [this, e.symm_apply_apply]
    · intro x
      change ((e (e.symm (R x)) : LinearMap.ker (φ : M →ₗ[ℝ] ℝ)) : M) = _
      rw [e.apply_symm_apply, hR]

theorem example_space : ∃ M : Submodule ℝ (Lp01 (3 / 2)), IsClosed (M : Set (Lp01 (3 / 2))) ∧
    ¬ FiniteDimensional ℝ M ∧ ∃ H : Submodule ℝ M, IsClosed (H : Set M) ∧
      Module.finrank ℝ (M ⧸ H) = 1 ∧ ¬ Nonempty (M ≃L[ℝ] H) := by
  obtain ⟨f, g, h1, h2, h3⟩ := exists_model
  let M : Submodule ℝ (Lp01 (3 / 2)) := (LinearMap.range (io f g)).topologicalClosure
  have hMc : IsClosed (M : Set (Lp01 (3 / 2))) := Submodule.isClosed_topologicalClosure _
  have hcs : CompleteSpace M := hMc.completeSpace_coe
  let ι : V →ₗ[ℝ] M := (io f g).codRestrict M fun z =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ z)
  have hι : ∀ z, ‖ι z‖ = ‖io f g z‖ := fun z => rfl
  have hd : DenseRange ι := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : (x : Lp01 (3 / 2)) ∈ closure (Set.range (io f g)) := by
      have := x.2
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, LinearMap.coe_range] at this
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 hx ε hε
    exact ⟨ι z, ⟨z, rfl⟩, hz⟩
  have hup : ∀ (z : V) (B : ℝ), A z ≤ B → ‖ι z‖ ≤ 1 + B := by
    intro z B hB
    have h := h1 z.support (fun i => (z i).1) (fun i => (z i).2)
    rw [← io_apply f g z (le_refl _), ← A_eq z (le_refl _), ← hι] at h
    have h0 := A_nonneg z
    rcases le_total ‖ι z‖ 1 with h' | h'
    · linarith
    · have := Real.self_le_rpow_of_one_le h' (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
  have hlow : ∀ z, ‖ι z‖ ≤ 1 / 2 → A z ≤ 4 := by
    intro z hz
    have h := h2 z.support (fun i => (z i).1) (fun i => (z i).2)
    rw [← io_apply f g z (le_refl _), ← A_eq z (le_refl _), ← hι] at h
    apply h
    calc ‖ι z‖ ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := Real.rpow_one _
  have hmono : ∀ J z, ‖ι (pJ J z)‖ ≤ ‖ι z‖ := by
    intro J z
    have hs : (pJ J z).support ⊆ z.support.filter (· ∈ J) := by
      intro i hi
      rw [Finsupp.mem_support_iff, pJ_apply] at hi
      rw [Finset.mem_filter, Finsupp.mem_support_iff]
      by_cases h : i ∈ J
      · rw [if_pos h] at hi; exact ⟨hi, h⟩
      · rw [if_neg h] at hi; exact absurd rfl hi
    rw [hι, hι, io_apply f g _ hs, io_apply f g z (le_refl _)]
    refine le_trans (le_of_eq ?_) (h3 (z.support.filter (· ∈ J)) z.support
      (fun i => (z i).1) (fun i => (z i).2) (Finset.filter_subset _ _))
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pJ_apply, if_pos (Finset.mem_filter.1 hi).2]
  obtain ⟨c1, c2⟩ := core ι hd hup hlow hmono
  exact ⟨M, hMc, c1, no_iso c2 c1⟩

end Conc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501037.main) := by
  intro h
  obtain ⟨M, h1, h2, H, h3, h4, h5⟩ := Conc.example_space
  exact h5 (h (3 / 2) (by norm_num) (by norm_num) M h1 h2 H h3 h4)
