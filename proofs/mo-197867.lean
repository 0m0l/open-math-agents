import OMAStatements.S_mo_197867

namespace OMA.S_mo_197867

private theorem one_le_sq (z : ℤ) (hz : z ≠ 0) : 1 ≤ (z : ℝ)^2 := by
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h
  · have hr : (z : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ -(z : ℝ) - 1 by linarith)
      (show 0 ≤ -(z : ℝ) + 1 by linarith)]
  · have hr : (1 : ℝ) ≤ z := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (z : ℝ) - 1 by linarith)
      (show 0 ≤ (z : ℝ) + 1 by linarith)]

private theorem lattice_sep (a b : ℤ) (h : (a,b) ≠ (0,0)) :
    4 ≤ ((2*a + b : ℤ) : ℝ)^2 + 3 * (b : ℝ)^2 := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by intro ha; apply h; simp [ha]
    push_cast
    nlinarith [one_le_sq a ha]
  · by_cases ha : 2*a+b = 0
    · have hab : a ≠ 0 := by omega
      have he : (2 : ℝ) * a + b = 0 := by exact_mod_cast ha
      push_cast
      have hbReal : (b : ℝ) = -2 * a := by linarith
      rw [hbReal]
      nlinarith [one_le_sq a hab]
    · exact le_trans (by norm_num) (add_le_add (one_le_sq _ ha)
        (mul_le_mul_of_nonneg_left (one_le_sq b hb) (by norm_num)))

private theorem same_side (p q : Site) (h : p.2 < 0 ↔ q.2 < 0) :
    sqDist (center p) (center q) =
      ((2*(p.1-q.1) + (p.2-q.2) : ℤ) : ℝ)^2 + 3 * ((p.2-q.2 : ℤ) : ℝ)^2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have base :
      sqDist (triangular p) (triangular q) =
        ((2*(p.1-q.1) + (p.2-q.2) : ℤ) : ℝ)^2 + 3 * ((p.2-q.2 : ℤ) : ℝ)^2 := by
    simp only [sqDist, triangular, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination (((p.2 : ℝ) - (q.2 : ℝ))^2) * hs
  by_cases hp : p.2 < 0
  · have hq := h.mp hp
    rw [← base]
    simp [center, hp, hq, sqDist]
  · have hq : ¬ q.2 < 0 := fun ht => hp (h.mpr ht)
    simpa [center, hp, hq] using base

private theorem cross (p q : Site) (hp : p.2 < 0) (hq : 0 ≤ q.2) :
    4 < sqDist (center p) (center q) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr : (p.2 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (lt_of_lt_of_le hp hq)
  have hv : Real.sqrt 3 * (q.2 : ℝ) - Real.sqrt 3 * (p.2 : ℝ) > 0 := by
    linarith [mul_lt_mul_of_pos_left hr hs]
  have hv' : 4 < (Real.sqrt 3 * (p.2 : ℝ) - 2 - Real.sqrt 3 * (q.2 : ℝ))^2 := by
    nlinarith [mul_pos hv (show 0 < Real.sqrt 3 * (q.2 : ℝ) -
      Real.sqrt 3 * (p.2 : ℝ) + 4 by linarith)]
  simp only [sqDist, center, if_pos hp, if_neg (not_lt.mpr hq), triangular]
  exact lt_of_lt_of_le hv' (le_add_of_nonneg_left (sq_nonneg _))

private theorem separated (p q : Site) (hne : p ≠ q) :
    4 ≤ sqDist (center p) (center q) := by
  by_cases hp : p.2 < 0 <;> by_cases hq : q.2 < 0
  · rw [same_side p q (iff_of_true hp hq)]
    apply lattice_sep
    intro h
    apply hne
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h))
  · exact (cross p q hp (not_lt.mp hq)).le
  · have sym : sqDist (center p) (center q) = sqDist (center q) (center p) := by
      unfold sqDist
      ring
    rw [sym]
    exact (cross q p hq (not_lt.mp hp)).le
  · rw [same_side p q (iff_of_false hp hq)]
    apply lattice_sep
    intro h
    apply hne
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h))

theorem complete : type_of% @OMA.S_mo_197867.main := by
  refine ⟨?_, ?_, cross, ?_⟩
  · intro p q h
    by_contra hne
    have hs := separated p q hne
    rw [h] at hs
    norm_num [sqDist] at hs
  · intro p q h
    rw [Set.disjoint_left]
    intro x hx hy
    have hsep := separated p q h
    change sqDist x (center p) < 1 at hx
    change sqDist x (center q) < 1 at hy
    unfold sqDist at *
    nlinarith [sq_nonneg (2*x.1 - (center p).1 - (center q).1),
      sq_nonneg (2*x.2 - (center p).2 - (center q).2)]
  · intro p hp d hd
    simp only [directions, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [same_side] <;> first
      | (simp only [Prod.snd]; omega)
      | (push_cast; ring)

end OMA.S_mo_197867

theorem OMA.solution : type_of% @OMA.S_mo_197867.main :=
  OMA.S_mo_197867.complete
