import OMAStatements.S_mo_255832

-- With t = ∛2 every entry of the orbit is a + b t + c t² with integers a, b, c. The 19 steps
-- are computed one by one: each sort is decided by linarith from t ∈ (1.25992104, 1.25992105)
-- and the matching bounds on t². The 19th triple is (19 - 5t - 8t²) times the first one,
-- using t³ = 2.

namespace OMA.P255832

noncomputable def T (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max (v.1 - v.2.1) (max v.2.1 v.2.2),
    (v.1 - v.2.1) + v.2.1 + v.2.2 - max (v.1 - v.2.1) (max v.2.1 v.2.2) -
      min (v.1 - v.2.1) (min v.2.1 v.2.2),
    min (v.1 - v.2.1) (min v.2.1 v.2.2))

theorem stepA (x y z : ℝ) (h1 : y ≤ x - y) (h2 : z ≤ y) : T (x, y, z) = (x - y, y, z) := by
  simp only [T]
  rw [max_eq_left h2, max_eq_left h1, min_eq_right h2, min_eq_right (by linarith)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem stepB (x y z : ℝ) (h1 : x - y ≤ y) (h2 : z ≤ x - y) : T (x, y, z) = (y, x - y, z) := by
  simp only [T]
  rw [max_eq_left (by linarith : z ≤ y), max_eq_right h1, min_eq_right (by linarith : z ≤ y),
    min_eq_right h2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem stepC (x y z : ℝ) (h1 : x - y ≤ z) (h2 : z ≤ y) : T (x, y, z) = (y, z, x - y) := by
  simp only [T]
  rw [max_eq_left h2, max_eq_right (by linarith : x - y ≤ y), min_eq_right h2, min_eq_left h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

end OMA.P255832

open OMA.P255832 in
theorem OMA.solution : type_of% @OMA.S_mo_255832.main := by
  show ∃ c : ℝ, 0 < c ∧
      T^[19] ((4 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((1 : ℝ) / 3), 1) =
        c • T ((4 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((1 : ℝ) / 3), 1)
  set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 < t := by positivity
  have ht3 : t ^ 3 = 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have tl : (1.25992104 : ℝ) < t := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ ht0.le h 3
    norm_num at this
    linarith
  have tu : t < (1.25992105 : ℝ) := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    norm_num at this
    linarith
  have sl : (1.5874010 : ℝ) < t ^ 2 := by nlinarith
  have su : t ^ 2 < (1.5874011 : ℝ) := by nlinarith
  rw [h4]
  have hv0 : ((t ^ 2, t, 1) : ℝ × ℝ × ℝ) =
      (((0:ℝ) + (0:ℝ) * t + (1:ℝ) * t ^ 2), ((0:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2),
        ((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [hv0]
  have h1 : T (((0:ℝ) + (0:ℝ) * t + (1:ℝ) * t ^ 2), ((0:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2)) =
      (((0:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h2 : T (((0:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2)) =
      (((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h3 : T (((1:ℝ) + (0:ℝ) * t + (0:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) =
      (((1:ℝ) + (1:ℝ) * t + (-1:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h4 : T (((1:ℝ) + (1:ℝ) * t + (-1:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) =
      (((1:ℝ) + (2:ℝ) * t + (-2:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h5 : T (((1:ℝ) + (2:ℝ) * t + (-2:ℝ) * t ^ 2), ((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2)) =
      (((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h6 : T (((0:ℝ) + (-1:ℝ) * t + (1:ℝ) * t ^ 2), ((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) =
      (((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) := by
    rw [stepB _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h7 : T (((-1:ℝ) + (1:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) =
      (((-2:ℝ) + (3:ℝ) * t + (-1:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h8 : T (((-2:ℝ) + (3:ℝ) * t + (-1:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) =
      (((-3:ℝ) + (5:ℝ) * t + (-2:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h9 : T (((-3:ℝ) + (5:ℝ) * t + (-2:ℝ) * t ^ 2), ((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) =
      (((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((-4:ℝ) + (7:ℝ) * t + (-3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) := by
    rw [stepB _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h10 : T (((1:ℝ) + (-2:ℝ) * t + (1:ℝ) * t ^ 2), ((-4:ℝ) + (7:ℝ) * t + (-3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2)) =
      (((-4:ℝ) + (7:ℝ) * t + (-3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h11 : T (((-4:ℝ) + (7:ℝ) * t + (-3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) =
      (((-5:ℝ) + (4:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h12 : T (((-5:ℝ) + (4:ℝ) * t + (0:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) =
      (((-6:ℝ) + (1:ℝ) * t + (3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) := by
    rw [stepA _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h13 : T (((-6:ℝ) + (1:ℝ) * t + (3:ℝ) * t ^ 2), ((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2)) =
      (((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h14 : T (((1:ℝ) + (3:ℝ) * t + (-3:ℝ) * t ^ 2), ((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2)) =
      (((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2), ((-4:ℝ) + (12:ℝ) * t + (-7:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2)) := by
    rw [stepB _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h15 : T (((5:ℝ) + (-9:ℝ) * t + (4:ℝ) * t ^ 2), ((-4:ℝ) + (12:ℝ) * t + (-7:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2)) =
      (((-4:ℝ) + (12:ℝ) * t + (-7:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2), ((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h16 : T (((-4:ℝ) + (12:ℝ) * t + (-7:ℝ) * t ^ 2), ((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2), ((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2)) =
      (((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2), ((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2), ((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h17 : T (((-7:ℝ) + (-2:ℝ) * t + (6:ℝ) * t ^ 2), ((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2), ((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2)) =
      (((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2), ((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2), ((-16:ℝ) + (19:ℝ) * t + (-5:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h18 : T (((9:ℝ) + (-21:ℝ) * t + (11:ℝ) * t ^ 2), ((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2), ((-16:ℝ) + (19:ℝ) * t + (-5:ℝ) * t ^ 2)) =
      (((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2), ((-16:ℝ) + (19:ℝ) * t + (-5:ℝ) * t ^ 2), ((6:ℝ) + (-35:ℝ) * t + (24:ℝ) * t ^ 2)) := by
    rw [stepC _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  have h19 : T (((3:ℝ) + (14:ℝ) * t + (-13:ℝ) * t ^ 2), ((-16:ℝ) + (19:ℝ) * t + (-5:ℝ) * t ^ 2), ((6:ℝ) + (-35:ℝ) * t + (24:ℝ) * t ^ 2)) =
      (((-16:ℝ) + (19:ℝ) * t + (-5:ℝ) * t ^ 2), ((19:ℝ) + (-5:ℝ) * t + (-8:ℝ) * t ^ 2), ((6:ℝ) + (-35:ℝ) * t + (24:ℝ) * t ^ 2)) := by
    rw [stepB _ _ _ (by linarith) (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
  refine ⟨19 - 5 * t - 8 * t ^ 2, by linarith, ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨by linear_combination 8 * ht3, by ring, by linear_combination (8 * t - 3) * ht3⟩
