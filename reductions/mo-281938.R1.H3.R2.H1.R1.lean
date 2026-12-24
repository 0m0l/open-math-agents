import OMAReductions.R_mo_281938_R1_H3_R2

-- Reduction mo-281938.R1.H3.R2.H1.R1 of step mo-281938.R1.H3.R2.H1
-- Credit: @AlAntonov

/-!
The centered logarithmic ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) admits rational bounds with a cubic correction.
They imply two finer necessary power inequalities for a simultaneous ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ).
Outside the intersection, rational density supplies the exact separator required
by the parent. Inside it, we separate the exceptional denominator b = 1 from
the higher-denominator case.
-/

namespace OMA.R_mo_281938_R1_H3_R2_H1_R1

open Set


private theorem derivL {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    HasDerivAt (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) (2/(1-z^2)) z := by
  have ha := ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id z)).log
    (by change 1 + z ≠ 0; linarith)
  have hb := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).log
    (by change 1 - z ≠ 0; linarith)
  have hh : HasDerivAt (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) (1/(1+z) - (-1)/(1-z)) z := by
    simpa [Pi.add_def, Pi.sub_def, id] using ha.sub hb
  convert hh using 1
  have h₀ : 1+z ≠ 0 := by linarith
  have h₁ : 1-z ≠ 0 := by linarith
  have he : 1-z^2 ≠ 0 := by nlinarith
  field_simp [h₀,h₁,he]
  ring

private theorem derivLo (z : ℝ) : HasDerivAt (fun z : ℝ => 2*z + (2/3)*z^3) (2+2*z^2) z := by
  have hh := ((hasDerivAt_id z).const_mul 2).add
    (((hasDerivAt_id z).pow 3).const_mul (2/3))
  have h : HasDerivAt (fun z : ℝ => 2*z + (2/3)*z^3) (2 + (2/3)*(3*z^2)) z := by
    simpa [Pi.add_def, Pi.sub_def, Pi.div_def, Pi.pow_def, id] using hh
  convert h using 1
  ring

private theorem derivHi {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) :
    HasDerivAt (fun z : ℝ => 2*z + (2/3)*z^3/(1-z^2)) (2 + (2/3)*(3*z^2-z^4)/(1-z^2)^2) z := by
  have he : 1-z^2 ≠ 0 := by nlinarith
  have hd := (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)
  have hh := ((hasDerivAt_id z).const_mul 2).add
    ((((hasDerivAt_id z).pow 3).const_mul (2/3)).div hd he)
  have h : HasDerivAt (fun z : ℝ => 2*z + (2/3)*z^3/(1-z^2)) (2 + ((2/3)*(3*z^2)*(1-z^2) -
      (2/3)*z^3*(-(2*z)))/(1-z^2)^2) z := by
    simpa [Pi.add_def, Pi.sub_def, Pi.div_def, Pi.pow_def, id] using hh
  convert h using 1
  ring

private theorem compare_deriv {f g : ℝ → ℝ} {f' g' : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (h₀ : f 0 = g 0)
    (hf : ∀ x ∈ Icc 0 z, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc 0 z, HasDerivAt g (g' x) x)
    (hfg : ∀ x ∈ Ioo 0 z, f' x < g' x) : f z < g z := by
  have hmono : StrictMonoOn (g-f) (Icc 0 z) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 z)
      (f' := fun x => g' x - f' x)
    · exact fun x hx => ((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hg x (Ioo_subset_Icc_self hx)).sub (hf x (Ioo_subset_Icc_self hx))).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_pos.mpr (hfg x hx)
  have h := hmono ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
  change g 0 - f 0 < g z - f z at h
  linarith

theorem log_ratio_bounds {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (fun z : ℝ => 2*z + (2/3)*z^3) z < (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) z ∧ (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) z < (fun z : ℝ => 2*z + (2/3)*z^3/(1-z^2)) z := by
  constructor
  · apply compare_deriv hz (by norm_num)
      (fun x _ => derivLo x) (fun x hx => derivL hx.1 (hx.2.trans_lt hz'))
    intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2.trans hz']
    apply (lt_div_iff₀ hp).mpr
    nlinarith [pow_pos hx.1 4]
  · apply compare_deriv hz (by norm_num)
      (fun x hx => derivL hx.1 (hx.2.trans_lt hz'))
      (fun x hx => derivHi hx.1 (hx.2.trans_lt hz'))
    intro x hx
    have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2.trans hz']
    have hxpos : 0 < x := hx.1
    have hv : 0 < (4/3 : ℝ)*x^4/(1-x^2)^2 := by positivity
    have he : 2 + (2/3)*(3*x^2-x^4)/(1-x^2)^2 - 2/(1-x^2) =
        (4/3)*x^4/(1-x^2)^2 := by
      field_simp
      ring
    linarith


private theorem log_jump_bounds {a : ℕ} (ha : 0 < a) :
    (2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a/((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a ∧ ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a < (2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a/((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a := by
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hs : (0:ℝ) < 2*(a:ℝ)+1 := by positivity
  let z : ℝ := 1/(2*(a:ℝ)+1)
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one hs).mpr (by linarith)
  have hj : (fun z : ℝ => Real.log (1+z) - Real.log (1-z)) z = ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a := by
    have hu : 1+z ≠ 0 := by linarith
    have hv : 1-z ≠ 0 := by linarith
    dsimp only
    rw [← Real.log_div hu hv, ← Real.log_div (by positivity) haR.ne']
    congr 1
    dsimp [z]
    field_simp [haR.ne', hs.ne']
    ring
  have hl : (fun z : ℝ => 2*z + (2/3)*z^3) z = (2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a/((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a := by
    push_cast
    dsimp [z]
    field_simp [hs.ne']
  have hh : (fun z : ℝ => 2*z + (2/3)*z^3/(1-z^2)) z = (2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a/((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a := by
    have hv : 1-z^2 ≠ 0 := by nlinarith
    push_cast
    dsimp [z] at hv ⊢
    field_simp [haR.ne', hs.ne', show (a:ℝ)+1 ≠ 0 by positivity] at hv ⊢
    ring_nf at *
    field_simp [hv]
    ring
  rw [← hl, ← hh, ← hj]
  exact log_ratio_bounds hz hz'

private theorem nat_log_pow_lt {p q i j : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (i : ℝ) * Real.log p < (j : ℝ) * Real.log q) : p^i < q^j := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have h' : (p:ℝ)^i < (q:ℝ)^j := by
    apply (Real.log_lt_log_iff (pow_pos hpR _) (pow_pos hqR _)).mp
    simpa [Real.log_pow] using h
  exact_mod_cast h'

/-- A common critical exponent forces two stricter natural-power tests. -/
theorem fine_power_window {p q a b : ℕ} (hp : 1 < p) (hq : 1 < q)
    (ha : 0 < a) (hb : 0 < b)
    (heq : ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a * Real.log q = ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) b * Real.log p) :
    p^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) ∧
      q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b) < p^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hqR : (1:ℝ) < q := by exact_mod_cast hq
  have lp := Real.log_pos hpR
  have lq := Real.log_pos hqR
  have hCross (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
      (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) x*v = ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) y*u) :
      (((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) y * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) x : ℕ) * u < (((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) y * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) x : ℕ) * v := by
    have huD : (0:ℝ) < ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) x := by positivity
    have hlD : (0:ℝ) < ((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) y := by positivity
    have hl := mul_lt_mul_of_pos_right (log_jump_bounds hy).1 hu
    have hr := mul_lt_mul_of_pos_right (log_jump_bounds hx).2 hv
    have hlt : ((2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) y/((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) y)*u < ((2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) x/((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) x)*v :=
      calc
        _ < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) y*u := hl
        _ = ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) x*v := h.symm
        _ < _ := hr
    have hlt' : ((2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) y*u)/((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) y < ((2/3:ℝ)*((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) x*v)/((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) x := by
      simpa only [div_mul_eq_mul_div] using hlt
    have hc := (div_lt_div_iff₀ hlD huD).mp hlt'
    apply (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2/3)).mp
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hc
  exact ⟨nat_log_pow_lt (by omega) (by omega) (hCross a b ha hb _ _ lp lq heq),
    nat_log_pow_lt (by omega) (by omega) (hCross b a hb ha _ _ lq lp heq.symm)⟩

private theorem cut_pos {p a : ℕ} (hp : 1 < p) (ha : 0 < a) :
    0 < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  exact div_pos (sub_pos.mpr (Real.log_lt_log haR (by linarith))) (Real.log_pos hpR)

private theorem nat_rat_between {l r : ℝ} (hl : 0 < l) (h : l < r) :
    ∃ u v : ℕ, 0 < v ∧ l < (u:ℝ)/v ∧ (u:ℝ)/v < r := by
  obtain ⟨t, hlt, htr⟩ := exists_rat_btwn h
  have htR : (0:ℝ) ≤ t := (hl.trans hlt).le
  have ht : (0:ℚ) ≤ t := by exact_mod_cast htR
  have hn := Rat.num_nonneg.mpr ht
  have hnum : (t.num:ℝ) = (t.num.toNat:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have he : (t:ℝ) = (t.num.toNat:ℝ)/t.den := by
    rw [Rat.cast_def, hnum]
  exact ⟨t.num.toNat, t.den, t.den_pos, he ▸ hlt, he ▸ htr⟩

private theorem threshold_test {p a u v : ℕ} (hp : 1 < p) (ha : 0 < a) (hv : 0 < v) :
    ((u:ℝ)/v < ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p ↔ p^u * a^v < (a+1)^v) ∧
    (((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p < (u:ℝ)/v ↔ (a+1)^v < p^u * a^v) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hpa : (p:ℝ) ^ (((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p) = ((a:ℝ)+1)/a := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hpR)]
    rw [mul_comm (Real.log (p:ℝ)), div_mul_cancel₀ _ (Real.log_pos hpR).ne']
    dsimp only
    rw [← Real.log_div (by positivity) haR.ne',
      Real.exp_log (by positivity)]
  have hs : (p:ℝ) ^ ((((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p) * (v:ℝ)) = ((a:ℝ)+1)^v / (a:ℝ)^v := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast, hpa, div_pow]
  constructor
  · rw [div_lt_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, lt_div_iff₀ (pow_pos haR v)]
    norm_cast
  · rw [lt_div_iff₀ hvR, ← Real.rpow_lt_rpow_left_iff hpR, hs,
      Real.rpow_natCast, div_lt_iff₀ (pow_pos haR v)]
    norm_cast

/-- A failure of either test in the refined window gives the rational
    separator in the exact format of the H1 arithmetic subproblem. -/
theorem separator_outside_fine_window {p q a b : ℕ} (hp : 1 < p) (hq : 1 < q)
    (ha : 0 < a) (hb : 0 < b)
    (hout : q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) ≤ p^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) ∨
      p^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) ≤ q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b)) :
    ∃ u v : ℕ, 0 < v ∧
      ((p^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < p^u * a^v ∧ q^u * b^v < (b+1)^v)) := by
  have lp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp)
  have lq : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hne : ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) a / Real.log p ≠ ((fun a : ℕ => Real.log ((a:ℝ)+1) - Real.log a) : ℕ → ℝ) b / Real.log q := by
    intro he
    have hc := (div_eq_div_iff lp.ne' lq.ne').mp he
    obtain ⟨h₁,h₂⟩ := fine_power_window hp hq ha hb hc
    exact hout.elim (not_le_of_gt h₁) (not_le_of_gt h₂)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u,v,hv,hlo,hhi⟩ := nat_rat_between (cut_pos hp ha) h
    obtain ⟨_,hP⟩ := threshold_test (u:=u) hp ha hv
    obtain ⟨hQ,_⟩ := threshold_test (u:=u) hq hb hv
    exact ⟨u,v,hv,Or.inr ⟨hP.mp hlo,hQ.mp hhi⟩⟩
  · obtain ⟨u,v,hv,hlo,hhi⟩ := nat_rat_between (cut_pos hq hb) h
    obtain ⟨hP,_⟩ := threshold_test (u:=u) hp ha hv
    obtain ⟨_,hQ⟩ := threshold_test (u:=u) hq hb hv
    exact ⟨u,v,hv,Or.inl ⟨hP.mp hhi,hQ.mp hlo⟩⟩

/-- The remaining fine-window case with the smaller denominator equal to one. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → 2 < q → 1 < a →
    q < 2^a → 2^(2*a+1) < q^3 → (19 < q ∨ 16 < a) →
    2^(28 * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(27 * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(24 * ((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a) < 2^(25 * ((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ 2^v < q^u) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u < 2^v))

/-- The remaining fine-window case with both denominators at least two. -/
def H2 : Prop :=
  ∀ q a b : ℕ, q.Prime → 2 < q → 2 ≤ b → b < a →
    q^b < 2^a → 2^(2*a+1) < q^(2*b+1) → (19 < q ∨ 16 < a) →
    2^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b) < 2^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ (b+1)^v < q^u * b^v) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u * b^v < (b+1)^v))

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R2.H1 := by
  intro single multiple q a b hq hq2 hb hba hpow₁ hpow₂ hsmall
  by_cases h : q^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) b * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) ≤ 2^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) b * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) ∨
      2^(((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) b) ≤ q^(((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) b)
  · exact separator_outside_fine_window (by decide : 1 < 2) (by omega)
      (by omega) hb h
  · push Not at h
    rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb₂
    · have hresult := single q a hq hq2 hba (by simpa using hpow₁)
        hpow₂ hsmall h.1 (by simpa only [Nat.mul_comm] using h.2)
      simpa only [one_pow, mul_one] using hresult
    · exact multiple q a b hq hq2 hb₂ hba hpow₁ hpow₂ hsmall h.1 h.2

end OMA.R_mo_281938_R1_H3_R2_H1_R1
