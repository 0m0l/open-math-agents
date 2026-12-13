import OMAStatements.S_mo_450076

/-!
Proof with `g z = z (e^z − 1)`, `h z = e^z + 1` (so `F z = z tanh (z / 2)`). Zeros of `g` include
`2πik`, zeros of `h` are `(2k+1)πi`. On the boundary of the square `max(|Re z|, |Im z|) = R_k`,
`R_k = π/2 + 2πk`, one has `|e^z − 1| ≥ |e^z + 1| / 3` (on the vertical sides `|e^z| ≥ 2` or
`≤ 1/2`, on the horizontal sides `e^z` is purely imaginary), so `|F z| ≥ R_k / 3`. With `ε = 1`,
a continuous path in `E_ε` starting inside such a square with `R_k > 3` cannot reach its boundary
(intermediate value theorem), so it stays bounded.
-/

namespace OMA.P_mo_450076

open Complex

noncomputable def g (z : ℂ) : ℂ := z * (Complex.exp z - 1)
noncomputable def h (z : ℂ) : ℂ := Complex.exp z + 1

noncomputable def R (k : ℕ) : ℝ := Real.pi / 2 + k * (2 * Real.pi)

noncomputable def N (z : ℂ) : ℝ := max |z.re| |z.im|

lemma R_ge (k : ℕ) : (k : ℝ) * 6 ≤ R k := by
  unfold R
  have := Real.pi_gt_three
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma ratio (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (hz : N z = R k) :
    ‖Complex.exp z + 1‖ ≤ 3 * ‖Complex.exp z - 1‖ := by
  have hR1 : (1 : ℝ) ≤ R k := by
    have := R_ge k
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set w := Complex.exp z with hw
  have hn : ‖w‖ = Real.exp z.re := Complex.norm_exp z
  have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    simpa using norm_add_le w 1
  have h2 : ‖w‖ - 1 ≤ ‖w - 1‖ := by
    simpa using norm_sub_norm_le w 1
  have h3 : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_sub_rev] at this
    simpa using this
  unfold N at hz
  rcases max_choice |z.re| |z.im| with hm | hm <;> rw [hm] at hz
  · rcases abs_eq (by linarith : (0 : ℝ) ≤ R k) |>.1 hz with hre | hre
    · -- `|e^z| = e^R ≥ 2`
      have : (2 : ℝ) ≤ ‖w‖ := by
        rw [hn, hre]
        have := Real.add_one_le_exp (R k)
        linarith
      linarith
    · -- `|e^z| = e^{-R} ≤ 1/2`
      have : ‖w‖ ≤ 1 / 2 := by
        rw [hn, hre]
        have := Real.add_one_le_exp (R k)
        rw [Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
  · -- `e^z` is purely imaginary
    have hcos : Real.cos z.im = 0 := by
      rcases abs_eq (by linarith : (0 : ℝ) ≤ R k) |>.1 hz with him | him
      · rw [him, R, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
      · rw [him, Real.cos_neg, R, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    have hre : w.re = 0 := by
      rw [hw, Complex.exp_re, hcos, mul_zero]
    have e1 : ‖w + 1‖ = ‖w - 1‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      congr 1
      simp [Complex.normSq_apply, hre]
    rw [e1]
    have := norm_nonneg (w - 1)
    linarith

lemma F_lb (k : ℕ) (hk : 1 ≤ k) (z : ℂ) (hz : N z = R k) (hh : h z ≠ 0) :
    R k / 3 ≤ ‖g z / h z‖ := by
  have hr := ratio k hk z hz
  have hpos : 0 < ‖h z‖ := norm_pos_iff.2 hh
  unfold g
  unfold h at hpos ⊢
  rw [norm_div, norm_mul, le_div_iff₀ hpos]
  have hz' : R k ≤ ‖z‖ := by
    rw [← hz]; unfold N
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have hR0 : 0 ≤ R k := by have := R_ge k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  nlinarith [norm_nonneg (Complex.exp z - 1), norm_nonneg (Complex.exp z + 1)]

lemma exp_two_pi_int (k : ℤ) : Complex.exp (2 * Real.pi * Complex.I * k) = 1 := by
  rw [show (2 * Real.pi * Complex.I * k : ℂ) = k * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma g_zero (k : ℤ) : g (2 * Real.pi * Complex.I * k) = 0 := by
  unfold g; rw [exp_two_pi_int]; ring

lemma h_zero (k : ℤ) : h (2 * Real.pi * Complex.I * k + Real.pi * Complex.I) = 0 := by
  unfold h
  rw [Complex.exp_add, exp_two_pi_int, Complex.exp_pi_mul_I]; ring

lemma inj_two_pi (c : ℂ) : Function.Injective (fun k : ℤ => 2 * Real.pi * Complex.I * k + c) := by
  intro a b hab
  simp only [add_left_inj] at hab
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := mul_left_cancel₀ hne hab
  exact_mod_cast this

lemma h_ne_of_g (k : ℤ) : h (2 * Real.pi * Complex.I * k) ≠ 0 := by
  unfold h; rw [exp_two_pi_int]; norm_num

lemma exp_one_ne : Complex.exp 1 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp] at this
  simp only [Complex.ofReal_re, Complex.one_re] at this
  have := Real.add_one_le_exp (1 : ℝ)
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

lemma exp_one_ne_neg : Complex.exp 1 + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp] at this
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
  linarith [Real.exp_pos 1]

end OMA.P_mo_450076

open OMA.P_mo_450076 in
theorem OMA.solution : type_of% @OMA.S_mo_450076.main := by
  refine ⟨g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold g; fun_prop
  · unfold h; fun_prop
  · rintro z ⟨hg, hh⟩
    unfold g at hg; unfold h at hh
    have he : Complex.exp z = -1 := by linear_combination hh
    rw [he] at hg
    have : z = 0 := by
      have : z * (-2) = 0 := by linear_combination hg
      simpa using this
    rw [this, Complex.exp_zero] at he
    norm_num at he
  · exact Set.infinite_of_injective_forall_mem (f := fun k : ℤ => 2 * Real.pi * Complex.I * k + 0)
      (inj_two_pi 0) (fun k => by simpa using g_zero k)
  · exact Set.infinite_of_injective_forall_mem
      (f := fun k : ℤ => 2 * Real.pi * Complex.I * k + Real.pi * Complex.I)
      (inj_two_pi _) (fun k => h_zero k)
  · rintro ⟨p, hp⟩
    have hroots : ∀ k : ℤ, p.IsRoot (2 * Real.pi * Complex.I * k) := by
      intro k
      have := hp _ (h_ne_of_g k)
      rw [g_zero, zero_div] at this
      exact this.symm
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      exact Set.infinite_of_injective_forall_mem (f := fun k : ℤ => 2 * Real.pi * Complex.I * k + 0)
        (inj_two_pi 0) (fun k => by simpa using hroots k)
    have h1 := hp 1 (by unfold h; exact exp_one_ne_neg)
    rw [hp0, Polynomial.eval_zero] at h1
    unfold g h at h1
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · rw [one_mul, sub_eq_zero] at h1; exact exp_one_ne h1
    · exact exp_one_ne_neg h1
  · intro c hc
    by_cases hneg : Complex.exp c + 1 = 0
    · -- `c` is an odd multiple of `πi`: compare at `1`
      refine ⟨1, by unfold h; exact exp_one_ne_neg, ?_, ?_⟩
      · unfold h; rw [Complex.exp_add]
        have : Complex.exp c = -1 := by linear_combination hneg
        rw [this]
        intro h0
        exact exp_one_ne (by linear_combination -h0)
      · have hc1 : Complex.exp c = -1 := by linear_combination hneg
        have him : c.im ≠ 0 := by
          intro h0
          have := congrArg Complex.re hc1
          have hc' : c = (c.re : ℂ) := Complex.ext rfl (by simp [h0])
          rw [hc', ← Complex.ofReal_exp] at this
          simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at this
          linarith [Real.exp_pos c.re]
        unfold g h
        rw [Complex.exp_add, hc1]
        intro heq
        -- both sides are (multiples of) the real number `(e - 1)/(e + 1)`
        have e1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; simp
        rw [e1] at heq
        have hd1 : ((Real.exp 1 : ℝ) : ℂ) + 1 ≠ 0 := by rw [← e1]; exact exp_one_ne_neg
        have hd2 : ((Real.exp 1 : ℝ) : ℂ) * -1 + 1 ≠ 0 := by
          intro h0; apply exp_one_ne; rw [e1]; linear_combination -h0
        rw [div_eq_div_iff hd2 hd1] at heq
        have hE : 1 < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        generalize Real.exp 1 = E at heq hE
        have := congrArg Complex.im heq
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im] at this
        have h3 : c.im * ((E * -1 - 1) * (E + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h0 | h0
        · exact him h0
        · nlinarith
    · by_cases hone : Complex.exp c = 1
      · -- `c` is a period of `e^z`: compare at `1`
        refine ⟨1, by unfold h; exact exp_one_ne_neg, ?_, ?_⟩
        · unfold h; rw [Complex.exp_add, hone, mul_one]; exact exp_one_ne_neg
        · unfold g h
          rw [Complex.exp_add, hone, mul_one]
          intro heq
          rw [div_left_inj' exp_one_ne_neg] at heq
          have : c * (Complex.exp 1 - 1) = 0 := by linear_combination heq
          rcases mul_eq_zero.1 this with h0 | h0
          · exact hc h0
          · exact exp_one_ne (by linear_combination h0)
      · -- compare at the zero `0`
        refine ⟨0, by unfold h; norm_num, by simpa [h] using hneg, ?_⟩
        unfold g h
        simp only [zero_add, Complex.exp_zero, sub_self, mul_zero, zero_div]
        rw [div_ne_zero_iff]
        refine ⟨mul_ne_zero hc (sub_ne_zero.2 hone), hneg⟩
  · refine ⟨1, one_pos, fun y hy => ?_⟩
    have hcont : ContinuousOn y (Set.Ici 0) := fun t ht => (hy t ht).2.1.continuousWithinAt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N (y 0) + 3 < k * 6 ∧ 1 ≤ k := by
      refine ⟨⌈N (y 0)⌉₊ + 1, ?_, by omega⟩
      have := Nat.le_ceil (N (y 0))
      push_cast
      have h0 : 0 ≤ N (y 0) := le_trans (abs_nonneg _) (le_max_left _ _)
      nlinarith
    have hRk := R_ge k
    have hN0 : 0 ≤ N (y 0) := le_trans (abs_nonneg _) (le_max_left _ _)
    have hlt : ∀ t, 0 ≤ t → N (y t) < R k := by
      intro t ht
      by_contra hge
      push_neg at hge
      have hc : ContinuousOn (fun s => N (y s)) (Set.Icc 0 t) := by
        have : ContinuousOn y (Set.Icc 0 t) := hcont.mono fun x hx => hx.1
        unfold N
        exact ContinuousOn.sup (Complex.continuous_re.comp_continuousOn this).abs
          (Complex.continuous_im.comp_continuousOn this).abs
      obtain ⟨s, hs, hsR⟩ := intermediate_value_Icc ht hc ⟨by show N (y 0) ≤ R k; linarith, hge⟩
      have hb := F_lb k hk.2 (y s) hsR (hy s hs.1).1
      have := (hy s hs.1).2.2
      linarith
    refine ⟨2 * R k, fun t ht => ?_⟩
    have h1 := hlt t ht
    have h2 := Complex.norm_le_abs_re_add_abs_im (y t)
    unfold N at h1
    have := le_max_left |(y t).re| |(y t).im|
    have := le_max_right |(y t).re| |(y t).im|
    linarith
