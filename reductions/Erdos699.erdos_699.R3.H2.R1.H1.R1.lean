import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

-- Reduction Erdos699.erdos_699.R3.H2.R1.H1.R1 of step Erdos699.erdos_699.R3.H2.R1.H1
-- Credit: @goldjoshua81-dev

/-!
# Dusart 2010, Proposition 6.8, from a Theorem 5.2 row and a finite prime-gap range

The step is Dusart's Proposition 6.8 (P. Dusart, arXiv:1002.0442): for real `x ≥ 396738`
there is a prime `p` with `x < p ≤ x (1 + 1/(25 log² x))`. It reduces to
* `H1`: `|θ(x) - x| ≤ x / (100 log² x)` for `x ≥ 7713133853` (Dusart 2010, Theorem 5.2, row
  `k = 2`, `η = 0.01`; Dusart states `<`, the weaker `≤` is assumed). Published, rests on
  zeta-zero computations, not in Mathlib.
* `H2`: finite: the same interval statement for `396738 ≤ x < 7713133853`, a prime-gap
  computation (Dusart: by computer check).

Above `7713133853`: with `s = 1/(100 log² x)` and `y = x/(1 - 2s)`, `H1` gives
`θ(x) ≤ x + x s < y - y s ≤ θ(y)`, so a prime lies in `(x, y]`, and `y ≤ x (1 + 4 s)`.
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1

/-- Dusart 2010, Theorem 5.2, row `k = 2`, `η = 0.01`, `x ≥ 7713133853`. -/
def H1 : Prop := ∀ x : ℝ, 7713133853 ≤ x →
    |Chebyshev.theta x - x| ≤ (1 / 100) * x / (Real.log x) ^ 2

/-- Finite: Proposition 6.8 on `[396738, 7713133853)`. -/
def H2 : Prop := ∀ x : ℝ, 396738 ≤ x → x < 7713133853 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))

open Real Chebyshev Finset

/-- If Chebyshev's θ strictly increases from `x` to `y`, some prime lies in `(x, y]`. -/
theorem exists_prime_of_theta_lt {x y : ℝ} (h : θ x < θ y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra hne
  push Not at hne
  have hsub : (Ioc 0 ⌊y⌋₊).filter Nat.Prime ⊆ (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    by_contra hlt
    push Not at hlt
    have hxp : x < p := by
      have h1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hlt
      linarith
    have hy1 : 1 ≤ y := by
      have : 0 < ⌊y⌋₊ := lt_of_lt_of_le hp.1.1 hp.1.2
      exact (Nat.floor_pos).mp this
    have hpy : (p : ℝ) ≤ y := by
      have h3 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hp.1.2
      exact le_trans h3 (Nat.floor_le (by linarith))
    exact absurd hpy (not_le.mpr (hne p hp.2 hxp))
  have hle : θ y ≤ θ x := by
    unfold Chebyshev.theta
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    simp only [mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  linarith

/-- Large range, proven from Dusart's Theorem 5.2 row (k = 2, η = 1/100, x ≥ 7713133853). -/
theorem large_range (hθ : H1) (x : ℝ) (hx : 7713133853 ≤ x) :
    (∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))) := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hL2 : 0 < L ^ 2 := by positivity
  set s : ℝ := 1 / (100 * L ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 100 := by
    rw [hs, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd : 0 < 1 - 2 * s := by linarith
  set y : ℝ := x / (1 - 2 * s) with hy
  have hyd : y * (1 - 2 * s) = x := by rw [hy]; field_simp
  have hyx : x ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hlogy : L ≤ Real.log y := Real.log_le_log hx0 hyx
  have hLy2 : L ^ 2 ≤ (Real.log y) ^ 2 := by nlinarith
  -- upper bound for θ x
  have hθx : θ x ≤ x + x * s := by
    have h1 := (abs_le.mp (hθ x hx)).2
    have e : (1 / 100 : ℝ) * x / L ^ 2 = x * s := by rw [hs]; field_simp
    rw [← hLdef, e] at h1
    linarith
  -- lower bound for θ y
  have hθy : y - y * s ≤ θ y := by
    have h2 := (abs_le.mp (hθ y (le_trans hx hyx))).1
    have hb : (1 / 100 : ℝ) * y / (Real.log y) ^ 2 ≤ y * s := by
      have hpos : 0 < (Real.log y) ^ 2 := by linarith
      rw [div_le_iff₀ hpos, hs]
      have : y * (1 / (100 * L ^ 2)) * (Real.log y) ^ 2 = (1 / 100) * y * ((Real.log y) ^ 2 / L ^ 2) := by
        field_simp
      rw [this]
      have hq : 1 ≤ (Real.log y) ^ 2 / L ^ 2 := by rw [le_div_iff₀ hL2]; linarith
      nlinarith
    linarith
  have hlt : θ x < θ y := by
    have key : x + x * s < y - y * s := by
      have : 0 < y * s * s := by positivity
      nlinarith
    linarith
  obtain ⟨p, hp, hxp, hpy⟩ := exists_prime_of_theta_lt hlt
  refine ⟨p, hp, hxp, le_trans hpy ?_⟩
  have e4 : 1 / (25 * L ^ 2) = 4 * s := by rw [hs]; field_simp; ring
  rw [e4]
  have : 0 ≤ x * s * (1 - 4 * s) := by
    apply mul_nonneg (mul_nonneg hx0.le hs0.le); linarith
  nlinarith

/-- **Dusart 2010, Proposition 6.8**, conditional on the two named hypotheses. -/
theorem prop_6_8 (hθ : H1) (hmid : H2) :
    ∀ x : ℝ, 396738 ≤ x → (∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * (Real.log x) ^ 2))) := by
  intro x hx
  rcases lt_or_ge x 7713133853 with h | h
  · exact hmid x hx h
  · exact large_range hθ x h

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H1 := by
  intro h1 h2
  exact prop_6_8 h1 h2

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1
