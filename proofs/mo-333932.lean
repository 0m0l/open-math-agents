import OMAStatements.S_mo_333932

open OMA.S_mo_333932

namespace ScalarNetwork

lemma affine_clip (s : State) (p : ℝ × ℝ) (x : ℝ) (h : s.lo ≤ s.hi) :
    relu (p.1 * s.value x + p.2) = (s.step p).value x := by
  let g := fun y : ℝ => relu (p.1 * y + p.2)
  let z := s.slope * x + s.bias
  change g (clip s.lo s.hi z) = clip (min (g s.lo) (g s.hi)) (max (g s.lo) (g s.hi))
    ((p.1 * s.slope) * x + (p.1 * s.bias + p.2))
  rw [show (p.1 * s.slope) * x + (p.1 * s.bias + p.2) = p.1*z+p.2 by dsimp [z]; ring]
  have lo : 0 ≤ g s.lo := le_max_left _ _
  have hi : 0 ≤ g s.hi := le_max_left _ _
  have gz : g z = max 0 (p.1*z+p.2) := rfl
  by_cases ha : 0 ≤ p.1
  · have mono : Monotone g := fun a b hab =>
      max_le_max_left _ (add_le_add_left (mul_le_mul_of_nonneg_left hab ha) _)
    have ord := mono h
    unfold clip
    rw [mono.map_max, mono.map_min, gz]
    grind
  · have anti : Antitone g := fun a b hab =>
      max_le_max_left _ (add_le_add_left (mul_le_mul_of_nonpos_left hab (le_of_not_ge ha)) _)
    have ord := anti h
    unfold clip
    rw [anti.map_max, anti.map_min, gz]
    grind

lemma run (ps : List (ℝ × ℝ)) (s : State) (x : ℝ) (hs : s.lo ≤ s.hi) :
    network ps (s.value x) = (ps.foldl State.step s).value x := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change network ps (relu (p.1*s.value x+p.2)) = (ps.foldl State.step (s.step p)).value x
    rw [affine_clip s p x hs, ih _ (min_le_max)]

end ScalarNetwork

theorem OMA.solution : type_of% @OMA.S_mo_333932.main := by
  constructor
  · intro l r x ps hl hr
    simpa [State.value, initial, clip, min_eq_right hr, max_eq_right hl] using
      ScalarNetwork.run ps (initial l r) x (hl.trans hr)
  · intro s hs
    unfold oneLayerMean
    simp only [zero_div, Real.arctan_zero, sub_zero]
    apply add_lt_add_right
    apply (div_lt_div_iff_of_pos_right Real.pi_pos).mpr
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by
      have : 0 < 2/s * (1/s) := by positivity
      linarith [mul_neg (2/s) (1/s)]), Real.arctan_lt_arctan_iff]
    apply (div_lt_iff₀ (by have : 0 < 2/s * (1/s) := by positivity
                           rw [mul_neg]; linarith)).mpr
    field_simp
    nlinarith
