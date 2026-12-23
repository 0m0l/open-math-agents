import OMAReductions.R_mo_450685_R3_H2_R1

/-!
Take diagonal products X and Y of the nonnegative square roots. The
rectangle identity says X² − Y² = (a−b)(c−d). Both diagonal products
have square strictly larger than abcd. Their difference is nonzero,
and cannot be a unit when the right hand side is even.
-/

private lemma diag_bound {a b c d X : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (e : X^2 = (a*c+1)*(b*d+1)) :
    a*b*c*d < X^2 := by
  rw [e]
  linarith only [mul_pos ha hc, mul_pos hb hd]

private lemma four_bound (x y p : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : p < x^2) (g : p < y^2) : 4*p < (x+y)^2 := by
  rcases le_total x y with h|h
  · nlinarith only [f,g,mul_le_mul_of_nonneg_left h hx]
  · nlinarith only [f,g,mul_le_mul_of_nonneg_left h hy]

private lemma double_gap {x y : ℤ} (ne : x ≠ y) (even : 2 ∣ x^2-y^2) :
    4 ≤ (x-y)^2 := by
  have far : x-y ≤ -2 ∨ 2 ≤ x-y := by
    by_contra! h
    have e : x = y+1 ∨ x = y-1 := by omega
    rcases e with rfl|rfl <;> ring_nf at even <;> omega
  rcases far with h|h
  · nlinarith only [mul_nonneg_of_nonpos_of_nonpos
      (show x-y+2 ≤ 0 by omega) (show x-y-2 ≤ 0 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ x-y+2 by omega) (show 0 ≤ x-y-2 by omega)]

theorem OMA.solution : OMA.R_mo_450685_R3_H2_R1.H1 := by
  intro a b c d ha hb hc hd hab hcd e f g h
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := f
  obtain ⟨r,hr⟩ := g
  obtain ⟨s,hs⟩ := h
  let X := (u:ℤ)*s
  let Y := (v:ℤ)*r
  have ex : X^2 = ((a:ℤ)*c+1)*(b*d+1) := by
    dsimp [X]; rw [mul_pow, sq, sq]; exact_mod_cast congrArg₂ (· * ·) hu.symm hs.symm
  have ey : Y^2 = ((a:ℤ)*d+1)*(b*c+1) := by
    dsimp [Y]; rw [mul_pow, sq, sq]; exact_mod_cast congrArg₂ (· * ·) hv.symm hr.symm
  have eq : X^2-Y^2 = ((a:ℤ)-b)*(c-d:ℤ) := by rw [ex,ey]; ring
  have ne : X ≠ Y := by
    intro same
    have hn : ((a:ℤ)-b)*(c-d:ℤ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by omega)) (sub_ne_zero.mpr (by omega))
    exact hn (by rw [← eq, same, sub_self])
  have lb : 1 ≤ (X-Y)^2 := by
    have : 0 < (X-Y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    omega
  have strong (p : a%2=b%2 ∨ c%2=d%2) : 4 ≤ (X-Y)^2 := by
    apply double_gap ne
    rw [eq]
    rcases p with e|e
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  have gap : (if a%2=b%2 then (4:ℤ) else 2)*(if c%2=d%2 then (4:ℤ) else 2)
      ≤ (X-Y)^2*4 := by
    split
    · next e => have := strong (.inl e); split <;> omega
    · split
      · next e => have := strong (.inr e); omega
      · omega
  have sum : 4*((a:ℤ)*b*c*d) < (X+Y)^2 := by
    apply four_bound X Y _ (by dsimp [X]; positivity) (by dsimp [Y]; positivity)
    · exact diag_bound (by positivity) (by positivity) (by positivity) (by positivity) ex
    · rw [mul_assoc _ (c:ℤ), mul_comm (c:ℤ), ← mul_assoc]
      exact diag_bound (by positivity) (by positivity) (by positivity) (by positivity) ey
  calc
    _ = ((if a%2=b%2 then (4:ℤ) else 2)*(if c%2=d%2 then (4:ℤ) else 2)) *
        ((a:ℤ)*b*c*d) := by ring
    _ ≤ ((X-Y)^2*4)*((a:ℤ)*b*c*d) := mul_le_mul_of_nonneg_right gap (by positivity)
    _ < (X-Y)^2*(X+Y)^2 := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left sum (by omega)
    _ = _ := by rw [← mul_pow, show (X-Y)*(X+Y) = X^2-Y^2 by ring, eq, mul_pow]
