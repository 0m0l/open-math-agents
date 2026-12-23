import OMAReductions.R_mo_450685_R3_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem gap_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a-1)^2*b ≤ (b-1)^2*a := by
  have hp : 0 ≤ (b-a)*(a*b-1) := by
    apply mul_nonneg (sub_nonneg.mpr hab)
    have hb : 1 ≤ b := le_trans ha hab
    nlinarith
  nlinarith only [hp]

private theorem gap_rat_order {r s t : ℝ} (hr : 1 < r) (hrs : r ≤ s)
    (ht : 0 ≤ t) (h₁ : t*r < (r-1)^2) :
    t*(t+4)*(r*s) < (r*s-1)^2 := by
  have rp : 0 < r := by linarith
  have sp : 0 < s := lt_of_lt_of_le rp hrs
  have hpos : 0 < (r+1)^2+t*r := by positivity
  have hp := mul_pos (sub_pos.mpr h₁) hpos
  have hsq : t*(t+4)*r^2 < (r^2-1)^2 := by
    nlinarith only [hp]
  have hm := gap_mono (a := r^2) (b := r*s)
    (by nlinarith) (by nlinarith [mul_nonneg (le_of_lt rp) (sub_nonneg.mpr hrs)])
  have hlt := mul_lt_mul_of_pos_right hsq (mul_pos rp sp)
  have hfinal : (t*(t+4)*(r*s))*r^2 < (r*s-1)^2*r^2 := by
    nlinarith only [hlt, hm]
  exact (mul_lt_mul_iff_left₀ (sq_pos_of_pos rp)).mp hfinal

private theorem gap_rat {r s t : ℝ} (hr : 1 < r) (hs : 1 < s)
    (ht : 0 ≤ t) (h₁ : t*r < (r-1)^2) (h₂ : t*s < (s-1)^2) :
    t*(t+4)*(r*s) < (r*s-1)^2 := by
  rcases le_total r s with h | h
  · exact gap_rat_order hr h ht h₁
  · simpa only [mul_comm s r] using (gap_rat_order hs h ht h₂)

private theorem gap_div {x y t : ℝ} (hx : 0 < x)
    (h : t*x*y < (x-y)^2) : t*(y/x) < (y/x-1)^2 := by
  have hn : x ≠ 0 := ne_of_gt hx
  have e₁ : t*(y/x) = (t*x*y)/x^2 := by field_simp <;> ring
  have e₂ : (y/x-1)^2 = (x-y)^2/x^2 := by field_simp <;> ring
  rw [e₁, e₂]
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hx)).2 h

private theorem gap_real (x y z t : ℝ) (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (ht : 0 ≤ t) (h₁ : t*x*y < (x-y)^2)
    (h₂ : t*y*z < (y-z)^2) : t*(t+4)*x*z < (x-z)^2 := by
  have hy : 0 < y := lt_trans hx hxy
  have hn : x ≠ 0 := ne_of_gt hx
  have hm : y ≠ 0 := ne_of_gt hy
  have hr : 1 < y/x := (lt_div_iff₀ hx).2 (by simpa using hxy)
  have hs : 1 < z/y := (lt_div_iff₀ hy).2 (by simpa using hyz)
  have h := gap_rat hr hs ht (gap_div hx h₁) (gap_div hy h₂)
  have he : y/x*(z/y) = z/x := by field_simp <;> ring
  rw [he] at h
  have e₁ : t*(t+4)*(z/x) = (t*(t+4)*x*z)/x^2 := by field_simp <;> ring
  have e₂ : (z/x-1)^2 = (x-z)^2/x^2 := by field_simp <;> ring
  rw [e₁, e₂] at h
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hx)).mp h

theorem OMA.solution : OMA.R_mo_450685_R3_H2_R1.H2 := by
  intro x y z t hx hxy hyz ht h₁ h₂
  have h := gap_real (x : ℝ) (y : ℝ) (z : ℝ) (t : ℝ)
    (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
    (by exact_mod_cast ht) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  exact_mod_cast h
