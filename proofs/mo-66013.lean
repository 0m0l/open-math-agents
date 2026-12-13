import OMAStatements.S_mo_66013

/-!
# Convergence of the sum of reciprocals of the strictly non-palindromic numbers

We prove unconditionally that the sum of `1 / n` over all strictly non-palindromic natural
numbers `n` (MathOverflow 66013; OEIS A016038) converges, establishing the dyadic bound
`#{n in [X, 2X) : StrictlyNonPalindromic n} <= C * X / (log X)^2` for all sufficiently large `X`.

For `n in [X, 2X)` and bases `b in [2 X^{1/3}, X^{1/3 + 1/2000}]`, any residue with
`(-b * n) mod (b^2 + 1) < b` yields a three-digit base-`b` palindrome `n = a * (b^2 + 1) + c * b`
with `1 <= a <= b - 1` and `0 <= c <= b - 1`. Since strictly non-palindromic numbers `n >= 10`
are prime, we combine a Selberg upper-bound sieve on `n`, high-order discrete box-convolution
Fourier kernels detecting the forbidden modular intervals for squarefree `b` together with a
smooth arithmetic-progression window, and an off-diagonal dispersion estimate powered by a
two-fold Fejer majorant, discrete Abel summation, and Kloosterman's 1926 fourth-moment `3/4`
bound extended to squarefree moduli by twisted multiplicativity.
-/

namespace Mo66013

open scoped BigOperators
open Complex Real OMA.S_mo_66013

/-! ### Section 1: Additive characters, geometric sums, and Kloosterman 3/4-bound -/

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  simpa [sub_eq_add_neg] using e_add x (-y)

private lemma e_conj (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  simp only [e, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

private lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = e x ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma e_eq_of_int_dvd {q : ℕ} {a b : ℤ} (h : (q : ℤ) ∣ a - b) :
    e ((a : ℝ) / q) = e ((b : ℝ) / q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [e_zero]
  · rcases h with ⟨k, hk⟩
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hab : (a : ℝ) / q = (b : ℝ) / q + (k : ℝ) := by
      have : (a : ℝ) = (b : ℝ) + (q : ℝ) * (k : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hk
        push_cast at this; linarith
      rw [this]; field_simp
    rw [hab, e_add_int]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simpa [e] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma norm_e_sub_one_eq (y : ℝ) : ‖e y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
  have h1 : e y - 1 = e (y / 2) * (e (y / 2) - e (-(y / 2))) := by
    rw [mul_sub, ← e_add, ← e_add, add_halves, add_neg_cancel, e_zero]
  have h2 : e (y / 2) - e (-(y / 2)) = (2 * Real.sin (Real.pi * y) : ℝ) * Complex.I := by
    simp only [e, Complex.exp_mul_I]
    have ha : (2 : ℂ) * Real.pi * ((y / 2 : ℝ) : ℂ) = ((Real.pi * y : ℝ) : ℂ) := by push_cast; ring
    have hb : (2 : ℂ) * Real.pi * ((-(y / 2) : ℝ) : ℂ) = ((-(Real.pi * y) : ℝ) : ℂ) := by push_cast; ring
    rw [ha, hb, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, norm_mul, norm_e, one_mul, h2, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

private lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add]; ring_nf
  rw [h1, norm_mul, norm_e, one_mul, norm_e_sub_one_eq]
  have hs : |Real.sin (Real.pi * (x - y))| ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  linarith

/-- Distance from a real number to the nearest integer. -/
private noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - k| := by
  by_cases h : |x - k| ≤ 1 / 2
  · have h1 : |x - round x| ≤ 1 / 2 := abs_sub_round x
    by_cases hk : k = round x
    · subst hk; exact le_rfl
    · have hne : (1 : ℝ) ≤ |(round x : ℝ) - k| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
      have htri : |(round x : ℝ) - k| ≤ |x - round x| + |x - k| := by
        have : (round x : ℝ) - k = (x - k) - (x - round x) := by ring
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      unfold distInt; linarith
  · exact (distInt_le_half x).trans (le_of_not_ge h)

private lemma distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa using distInt_le_abs_sub_int x 0

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have := distInt_le_abs_sub_int (-x) (-round x)
    have heq : |-x - ((-round x : ℤ) : ℝ)| = |x - (round x : ℝ)| := by
      rw [← abs_neg]; push_cast; ring_nf
    rwa [heq] at this
  · have := distInt_le_abs_sub_int x (-round (-x))
    have heq : |x - ((-round (-x) : ℤ) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      rw [← abs_neg]; push_cast; ring_nf
    rwa [heq] at this

private lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  apply le_antisymm
  · have := distInt_le_abs_sub_int (x + k) (round x + k)
    push_cast at this
    have heq : x + (k : ℝ) - ((round x : ℝ) + k) = x - round x := by ring
    rwa [heq] at this
  · have := distInt_le_abs_sub_int x (round (x + k) - k)
    push_cast at this
    have heq : x - ((round (x + k) : ℝ) - k) = x + k - round (x + k) := by ring
    rwa [heq] at this

private lemma distInt_nat_mul_le (n : ℕ) (x : ℝ) : distInt ((n : ℝ) * x) ≤ (n : ℝ) * distInt x := by
  have := distInt_le_abs_sub_int ((n : ℝ) * x) ((n : ℤ) * round x)
  have heq : |(n : ℝ) * x - (((n : ℤ) * round x : ℤ) : ℝ)| = (n : ℝ) * |x - round x| := by
    push_cast
    rw [show (n : ℝ) * x - (n : ℝ) * round x = (n : ℝ) * (x - round x) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  rwa [heq] at this

private lemma distInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distInt x = |x| := by
  apply le_antisymm (distInt_le_abs x)
  by_cases hr : round x = 0
  · simp [distInt, hr]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    have h2 : |x - round x| ≥ |(round x : ℝ)| - |x| := by
      have := abs_sub_abs_le_abs_sub (round x : ℝ) x
      rwa [abs_sub_comm] at this
    have h3 := distInt_le_half x
    rcases lt_or_eq_of_le hx with hlt | heq
    · unfold distInt at h3; linarith
    · unfold distInt; linarith

private lemma four_mul_distInt_le_norm_e_sub_one (x : ℝ) :
    4 * distInt x ≤ ‖e x - 1‖ := by
  set y : ℝ := x - round x
  have hex : e x = e y := by
    have : x = y + round x := by simp [y]
    rw [this, e_add_int]
  rw [hex]
  rw [norm_e_sub_one_eq]
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hsin : 2 / Real.pi * |Real.pi * y| ≤ |Real.sin (Real.pi * y)| := by
    have h0 : 0 ≤ |Real.pi * y| := abs_nonneg _
    have hs := Real.mul_le_sin h0 harg
    have habs : Real.sin |Real.pi * y| = |Real.sin (Real.pi * y)| := by
      rcases le_total 0 (Real.pi * y) with hnn | hnp
      · rw [abs_of_nonneg hnn] at harg ⊢
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
      · rw [abs_of_nonpos hnp] at harg ⊢
        have hpos : 0 ≤ Real.sin (-(Real.pi * y)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        rw [abs_of_nonpos (by rw [Real.sin_neg] at hpos; linarith), Real.sin_neg]
    rwa [← habs]
  have hsimp : 2 / Real.pi * |Real.pi * y| = 2 * |y| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [hsimp] at hsin
  change 4 * |y| ≤ _
  linarith

private lemma norm_sum_range_e_le (N : ℕ) (x : ℝ) (hx : 0 < distInt x) :
    ‖∑ u ∈ Finset.range N, e ((u : ℝ) * x)‖ ≤ 1 / (2 * distInt x) := by
  have hsub : 0 < ‖e x - 1‖ := lt_of_lt_of_le (by positivity) (four_mul_distInt_le_norm_e_sub_one x)
  have hgeom : (∑ u ∈ Finset.range N, e ((u : ℝ) * x)) * (e x - 1) = e x ^ N - 1 := by
    simpa [e_nat_mul] using geom_sum_mul (e x) N
  have hprod : ‖∑ u ∈ Finset.range N, e ((u : ℝ) * x)‖ * (4 * distInt x) ≤ 2 := by
    calc ‖∑ u ∈ Finset.range N, e ((u : ℝ) * x)‖ * (4 * distInt x)
        ≤ ‖∑ u ∈ Finset.range N, e ((u : ℝ) * x)‖ * ‖e x - 1‖ :=
          mul_le_mul_of_nonneg_left (four_mul_distInt_le_norm_e_sub_one x) (norm_nonneg _)
      _ = ‖e x ^ N - 1‖ := by rw [← norm_mul, hgeom]
      _ ≤ ‖e x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma norm_sum_Icc_e_le (a b : ℤ) (x : ℝ) (hx : 0 < distInt x) :
    ‖∑ u ∈ Finset.Icc a b, e ((u : ℝ) * x)‖ ≤ 1 / (2 * distInt x) := by
  by_cases hab : a ≤ b
  · set N : ℕ := (b - a + 1).toNat
    have hN : (N : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
    have hbij : ∑ u ∈ Finset.Icc a b, e ((u : ℝ) * x) =
        e ((a : ℝ) * x) * ∑ k ∈ Finset.range N, e ((k : ℝ) * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (u : ℤ) _ => (u - a).toNat) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_Icc] at hu
        simp only [Finset.mem_range]; omega
      · intro u₁ hu₁ u₂ hu₂ h
        simp only [Finset.mem_Icc] at hu₁ hu₂; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨a + k, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro u hu
        simp only [Finset.mem_Icc] at hu
        have hu' : ((u - a).toNat : ℤ) = u - a := Int.toNat_of_nonneg (by omega)
        rw [← e_add]; congr 1
        have : (((u - a).toNat : ℕ) : ℝ) = (u : ℝ) - (a : ℝ) := by
          exact_mod_cast hu'
        rw [this]; ring
    rw [hbij, norm_mul, norm_e, one_mul]
    exact norm_sum_range_e_le N x hx
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]; positivity

/-- Symmetric complete residue system modulo `q > 0`. -/
private noncomputable def symRange (q : ℕ) : Finset ℤ :=
  Finset.Ico (-(q / 2 : ℤ)) ((q : ℤ) - (q / 2 : ℤ))

private lemma abs_le_half_of_mem_symRange {q : ℕ} {h : ℤ} (hh : h ∈ symRange q) :
    |(h : ℝ)| ≤ (q : ℝ) / 2 := by
  simp only [symRange, Finset.mem_Ico] at hh
  have h1 : (-(q : ℝ)) / 2 ≤ (h : ℝ) := by
    have : (-(q / 2 : ℤ) : ℤ) ≤ h := hh.1
    have h2 : 2 * (q / 2 : ℤ) ≤ (q : ℤ) := by omega
    have h2r : (2 : ℝ) * ((q / 2 : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
    have h1r : -(((q / 2 : ℤ) : ℝ)) ≤ (h : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (h : ℝ) ≤ (q : ℝ) / 2 := by
    have : 2 * h ≤ (q : ℤ) := by omega
    have hr : (2 : ℝ) * (h : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
    linarith
  exact abs_le.mpr ⟨by linarith, h2⟩

private lemma zero_mem_symRange {q : ℕ} (hq : 0 < q) : (0 : ℤ) ∈ symRange q := by
  simp only [symRange, Finset.mem_Ico]; omega

private lemma distInt_div_of_mem_symRange {q : ℕ} (hq : 0 < q) {h : ℤ} (hh : h ∈ symRange q) :
    distInt ((h : ℝ) / q) = |(h : ℝ)| / q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have habs : |(h : ℝ) / q| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hq']
    have := abs_le_half_of_mem_symRange hh
    rw [div_le_div_iff₀ hq' (by norm_num)]; linarith
  rw [distInt_eq_abs_of_le_half habs, abs_div, abs_of_pos hq']

private lemma sum_range_e_div (q : ℕ) (hq : 0 < q) (m : ℤ) :
    ∑ h ∈ Finset.range q, e ((h : ℝ) * (m : ℝ) / q) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hterm : ∀ h ∈ Finset.range q, e ((h : ℝ) * (((q : ℤ) * k : ℤ) : ℝ) / q) = 1 := by
      intro h _
      have : (h : ℝ) * (((q : ℤ) * k : ℤ) : ℝ) / q = (((h : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : e ((m : ℝ) / q) ≠ 1 := by
      intro heq
      unfold e at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
      have hk' : ((m : ℝ) / q : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc ((m : ℝ) / q : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * ((m : ℝ) / q) * Complex.I := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := by simpa using hk
      have hkr : (m : ℝ) / q = (k : ℝ) := by exact_mod_cast hk'
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hmr : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
        field_simp at hkr; linarith
      have hmz : m = (q : ℤ) * k := by exact_mod_cast hmr
      exact hdvd ⟨k, hmz⟩
    have hgeom := geom_sum_mul (e ((m : ℝ) / q)) q
    have hpow : e ((m : ℝ) / q) ^ q = 1 := by
      rw [← e_nat_mul]
      have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have : (q : ℝ) * ((m : ℝ) / q) = (m : ℝ) := by field_simp
      rw [this, e_int]
    rw [hpow, sub_self] at hgeom
    have hzero := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
    convert hzero using 2 with h
    rw [← e_nat_mul]; ring_nf

private lemma sum_symRange_e_div (q : ℕ) (hq : 0 < q) (m : ℤ) :
    ∑ h ∈ symRange q, e ((h : ℝ) * (m : ℝ) / q) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  rw [← sum_range_e_div q hq m]
  refine Finset.sum_bij (fun (h : ℤ) _ => (h % (q : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro h _
    have hlt : h % (q : ℤ) < q := Int.emod_lt_of_pos h (by omega)
    have hnn : 0 ≤ h % (q : ℤ) := Int.emod_nonneg h (by omega)
    simp only [Finset.mem_range]; omega
  · intro h₁ hh₁ h₂ hh₂ heq
    simp only [symRange, Finset.mem_Ico] at hh₁ hh₂
    have hnn₁ := Int.emod_nonneg h₁ (show (q : ℤ) ≠ 0 by omega)
    have hnn₂ := Int.emod_nonneg h₂ (show (q : ℤ) ≠ 0 by omega)
    have hm : h₁ % (q : ℤ) = h₂ % (q : ℤ) := by omega
    have hdvd : (q : ℤ) ∣ h₁ - h₂ := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hm, sub_self, Int.zero_emod]
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · intro r hr
    simp only [Finset.mem_range] at hr
    by_cases hlt : (r : ℤ) < (q : ℤ) - (q / 2 : ℤ)
    · refine ⟨(r : ℤ), ?_, ?_⟩
      · simp only [symRange, Finset.mem_Ico]; omega
      · have : (r : ℤ) % (q : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [this]; omega
    · refine ⟨(r : ℤ) - (q : ℤ), ?_, ?_⟩
      · simp only [symRange, Finset.mem_Ico]; omega
      · have : ((r : ℤ) - (q : ℤ)) % (q : ℤ) = (r : ℤ) := by
          rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [this]; omega
  · intro h _
    have hnn := Int.emod_nonneg h (show (q : ℤ) ≠ 0 by omega)
    have hz : (((h % (q : ℤ)).toNat : ℕ) : ℤ) = h % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hdvd : (q : ℤ) ∣ h * m - (((h % (q : ℤ)).toNat : ℕ) : ℤ) * m := by
      rw [hz, ← sub_mul]
      refine dvd_mul_of_dvd_left ?_ m
      exact ⟨h / (q : ℤ), by linarith [Int.mul_ediv_add_emod h (q : ℤ)]⟩
    have he := e_eq_of_int_dvd hdvd
    push_cast at he; exact he

/-- Modular inverse representative in `[0, q)`. -/
private def invMod (q : ℕ) (x : ℤ) : ℤ :=
  ((x : ZMod q)⁻¹.val : ℤ)

private lemma mul_invMod_emod {q : ℕ} (hq : 1 < q) {x : ℤ} (hx : Int.gcd x q = 1) :
    (q : ℤ) ∣ x * invMod q x - 1 := by
  have : NeZero q := ⟨by omega⟩
  have hcop : IsCoprime x (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hx
  have hu : IsUnit (x : ZMod q) := by
    rcases hcop with ⟨u, v, huv⟩
    refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
    have := congrArg (fun z : ℤ => (z : ZMod q)) huv
    push_cast at this
    simp only [ZMod.natCast_self, mul_zero, add_zero] at this
    linear_combination this
  have hmul : (x : ZMod q) * ((invMod q x : ℤ) : ZMod q) = 1 := by
    simp only [invMod, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit (x : ZMod q) hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [hmul, sub_self]

private lemma invMod_congr {q : ℕ} {x y : ℤ} (h : (q : ℤ) ∣ x - y) :
    invMod q x = invMod q y := by
  have hz : (x : ZMod q) = (y : ZMod q) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
  simp [invMod, hz]

/-- Kloosterman sum modulo `q`. -/
private noncomputable def kloost (q : ℕ) (a b : ℤ) : ℂ :=
  ∑ x ∈ (Finset.range q).filter (fun x => x.Coprime q),
    e (((a * (x : ℤ) + b * invMod q (x : ℤ) : ℤ) : ℝ) / q)

private lemma kloost_one (a b : ℤ) : kloost 1 a b = 1 := by
  have hflt : (Finset.range 1).filter (fun x : ℕ => x.Coprime 1) = {0} := by decide
  rw [kloost, hflt, Finset.sum_singleton]
  have hv : invMod 1 0 = 0 := by simp [invMod, Subsingleton.elim (0 : ZMod 1)⁻¹ 0]
  simp [hv, e_zero]

private lemma kloost_congr_right {q : ℕ} (a : ℤ) {b₁ b₂ : ℤ} (hb : (q : ℤ) ∣ b₁ - b₂) :
    kloost q a b₁ = kloost q a b₂ := by
  refine Finset.sum_congr rfl fun x _ => e_eq_of_int_dvd ?_
  have : (a * (x : ℤ) + b₁ * invMod q x) - (a * (x : ℤ) + b₂ * invMod q x) =
      (b₁ - b₂) * invMod q x := by ring
  rw [this]; exact dvd_mul_of_dvd_left hb _

private lemma kloost_prime_zmod {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    kloost p a b = ∑ x : (ZMod p)ˣ,
      e ((((a * ((x : ZMod p).val : ℤ) + b * (((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) : ℤ) : ℝ) / p) := by
  have hp : p.Prime := Fact.out
  symm
  refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p).val) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    have hne : (x : ZMod p).val ≠ 0 := by
      intro h0
      exact Units.ne_zero x ((ZMod.val_eq_zero _).mp h0)
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      hne (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))).symm
  · intro x₁ _ x₂ _ h
    exact Units.ext (ZMod.val_injective p h)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hne : (r : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have : r = 0 := Nat.eq_zero_of_dvd_of_lt h0 hr.1
      subst this; simp [hp.ne_one] at hr
    refine ⟨Units.mk0 (r : ZMod p) hne, Finset.mem_univ _, ?_⟩
    simp [Nat.mod_eq_of_lt hr.1]
  · intro x _
    simp only [invMod, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_inv_eq_inv_val]

private lemma sum_units_e_prime {p : ℕ} [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    ∑ x : (ZMod p)ˣ, e (((c * ((x : ZMod p).val : ℤ) : ℤ) : ℝ) / p) = -1 := by
  have hp : p.Prime := Fact.out
  have htot := sum_range_e_div p hp.pos c
  rw [if_neg hc] at htot
  have hsplit : ∑ h ∈ Finset.range p, e ((h : ℝ) * (c : ℝ) / p) =
      1 + ∑ h ∈ (Finset.range p).erase 0, e ((h : ℝ) * (c : ℝ) / p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    simp [e_zero]
  have hbij : ∑ x : (ZMod p)ˣ, e (((c * ((x : ZMod p).val : ℤ) : ℤ) : ℝ) / p) =
      ∑ h ∈ (Finset.range p).erase 0, e ((h : ℝ) * (c : ℝ) / p) := by
    refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => (x : ZMod p).val) ?_ ?_ ?_ ?_
    · intro x _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt _)⟩
      intro h0; exact Units.ne_zero x ((ZMod.val_eq_zero _).mp h0)
    · intro x₁ _ x₂ _ h; exact Units.ext (ZMod.val_injective p h)
    · intro r hr
      rcases Finset.mem_erase.mp hr with ⟨hr0, hrl⟩
      rw [Finset.mem_range] at hrl
      have hne : (r : ZMod p) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        exact hr0 (Nat.eq_zero_of_dvd_of_lt h0 hrl)
      exact ⟨Units.mk0 (r : ZMod p) hne, Finset.mem_univ _, by simp [Nat.mod_eq_of_lt hrl]⟩
    · intro x _; push_cast; ring_nf
  rw [hbij]
  rw [hsplit] at htot
  exact eq_neg_of_add_eq_zero_right htot

private lemma kloost_prime_fourth_moment {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∑ u : (ZMod p)ˣ, ‖kloost p 1 ((u : ZMod p).val : ℤ)‖ ^ 4 ≤ 2 * (p : ℝ) ^ 3 := by
  have hp : p.Prime := Fact.out
  -- Helper: K(a, b) on ZMod p
  let K : ZMod p → ZMod p → ℂ := fun a b =>
    kloost p (a.val : ℤ) (b.val : ℤ)
  -- Rescaling: for a ≠ 0, K(a, b) = K(1, a * b)
  have hscale : ∀ (a b : (ZMod p)ˣ), K (a : ZMod p) (b : ZMod p) = K 1 ((a * b : (ZMod p)ˣ) : ZMod p) := by
    intro a b
    simp only [K, kloost_prime_zmod, ZMod.val_one, Nat.cast_one]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => ?_
    refine e_eq_of_int_dvd ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val, Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    have ha0 : (a : ZMod p) ≠ 0 := Units.ne_zero a
    calc (a : ZMod p) * x + b * (x : ZMod p)⁻¹ -
          ((1 : ZMod p) * ((a : ZMod p) * x) + (a : ZMod p) * b * ((x : ZMod p)⁻¹ * (a : ZMod p)⁻¹))
        = -(b * (x : ZMod p)⁻¹ * ((a : ZMod p) * (a : ZMod p)⁻¹ - 1)) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ ha0, sub_self, mul_zero, neg_zero]
  -- Group sum over (a, b) ∈ (ZMod p)ˣ × (ZMod p)ˣ by u = a * b
  have hgroup : (p - 1 : ℝ) * ∑ u : (ZMod p)ˣ, ‖K 1 (u : ZMod p)‖ ^ 4 =
      ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, ‖K (a : ZMod p) (b : ZMod p)‖ ^ 4 := by
    have h1 : ∀ a : (ZMod p)ˣ,
        ∑ b : (ZMod p)ˣ, ‖K (a : ZMod p) (b : ZMod p)‖ ^ 4 =
        ∑ u : (ZMod p)ˣ, ‖K 1 (u : ZMod p)‖ ^ 4 := by
      intro a
      simp_rw [hscale a]
      exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card_units p, nsmul_eq_mul]
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  -- Full fourth moment over all (a, b) ∈ ZMod p × ZMod p
  let S : Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=
    Finset.univ.filter fun t =>
      (t.1 : ZMod p) + t.2.1 = t.2.2.1 + t.2.2.2 ∧
      ((t.1⁻¹ : (ZMod p)ˣ) : ZMod p) + (t.2.1⁻¹ : (ZMod p)ˣ) =
        (t.2.2.1⁻¹ : (ZMod p)ˣ) + (t.2.2.2⁻¹ : (ZMod p)ˣ)
  have hfull : (∑ a : ZMod p, ∑ b : ZMod p, (‖K a b‖ ^ 4 : ℂ)) =
      (p : ℂ) ^ 2 * (S.card : ℂ) := by
    have hnorm4 : ∀ a b : ZMod p, (‖K a b‖ ^ 4 : ℂ) =
        K a b * K a b * starRingEnd ℂ (K a b) * starRingEnd ℂ (K a b) := by
      intro a b
      have h2 : (‖K a b‖ ^ 2 : ℂ) = K a b * starRingEnd ℂ (K a b) := by
        simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (K a b)).symm
      calc (‖K a b‖ ^ 4 : ℂ) = (‖K a b‖ ^ 2 : ℂ) * (‖K a b‖ ^ 2 : ℂ) := by ring
        _ = _ := by rw [h2]; ring
    have hexp' : ∀ a b : ZMod p,
        (∑ x : (ZMod p)ˣ, e ((((a.val : ℤ) * (x : ZMod p).val + (b.val : ℤ) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℝ) / p)) *
        (∑ x : (ZMod p)ˣ, e ((((a.val : ℤ) * (x : ZMod p).val + (b.val : ℤ) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℝ) / p)) *
        (∑ x : (ZMod p)ˣ, e (-((((a.val : ℤ) * (x : ZMod p).val + (b.val : ℤ) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℝ) / p))) *
        (∑ x : (ZMod p)ˣ, e (-((((a.val : ℤ) * (x : ZMod p).val + (b.val : ℤ) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℝ) / p))) =
        ∑ x₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ x₃ : (ZMod p)ˣ, ∑ x₄ : (ZMod p)ˣ,
          e (((a.val : ℝ) * (((x₁ : ZMod p).val : ℤ) + (x₂ : ZMod p).val - (x₃ : ZMod p).val - (x₄ : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((x₁⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((x₃⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((x₄⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p) := by
      intro a b
      simp only [mul_assoc]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₃ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₄ _ => ?_
      rw [← e_add, ← e_add, ← e_add, ← e_add]; congr 1; push_cast; ring
    have hprod4 : ∀ a b : ZMod p,
        (∑ x₁ : (ZMod p)ˣ, ∑ x₂ : (ZMod p)ˣ, ∑ x₃ : (ZMod p)ˣ, ∑ x₄ : (ZMod p)ˣ,
          e (((a.val : ℝ) * (((x₁ : ZMod p).val : ℤ) + (x₂ : ZMod p).val - (x₃ : ZMod p).val - (x₄ : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((x₁⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((x₂⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((x₃⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((x₄⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p)) =
        ∑ t : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          e (((a.val : ℝ) * (((t.1 : ZMod p).val : ℤ) + (t.2.1 : ZMod p).val - (t.2.2.1 : ZMod p).val - (t.2.2.2 : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((t.1⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((t.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((t.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((t.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p) := by
      intro a b
      symm; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₂ _ => Fintype.sum_prod_type _
    have hstep : ∀ a b : ZMod p, (‖K a b‖ ^ 4 : ℂ) =
        ∑ t : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          e (((a.val : ℝ) * (((t.1 : ZMod p).val : ℤ) + (t.2.1 : ZMod p).val - (t.2.2.1 : ZMod p).val - (t.2.2.2 : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((t.1⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((t.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((t.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((t.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p) := by
      intro a b
      rw [hnorm4 a b]; simp only [K, kloost_prime_zmod, map_sum, e_conj]
      rw [hexp' a b, hprod4 a b]
    simp_rw [hstep]
    have hsw : ∀ a : ZMod p,
        (∑ b : ZMod p, ∑ t : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          e (((a.val : ℝ) * (((t.1 : ZMod p).val : ℤ) + (t.2.1 : ZMod p).val - (t.2.2.1 : ZMod p).val - (t.2.2.2 : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((t.1⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((t.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((t.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((t.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p)) =
        ∑ t : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ, ∑ b : ZMod p,
          e (((a.val : ℝ) * (((t.1 : ZMod p).val : ℤ) + (t.2.1 : ZMod p).val - (t.2.2.1 : ZMod p).val - (t.2.2.2 : ZMod p).val : ℤ)) / p) *
          e (((b.val : ℝ) * ((((t.1⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((t.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((t.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((t.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ)) / p) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => hsw a, Finset.sum_comm]
    have horth : ∀ m : ℤ, ∑ a : ZMod p, e ((a.val : ℝ) * (m : ℝ) / p) =
        if (m : ZMod p) = 0 then (p : ℂ) else 0 := by
      intro m
      have hrhs : (if (m : ZMod p) = 0 then (p : ℂ) else 0) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
        by_cases h : (m : ZMod p) = 0
        · rw [if_pos h, if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)]
        · rw [if_neg h, if_neg (mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr h)]
      rw [hrhs, ← sum_range_e_div p hp.pos m]
      exact (Finset.sum_bij (fun (a : ZMod p) _ => a.val)
        (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun _ _ _ _ h => ZMod.val_injective p h)
        (fun r hr => ⟨(r : ZMod p), Finset.mem_univ _, by
          simp [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
        (fun _ _ => rfl))
    have hinner : ∀ t : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
        ∑ a : ZMod p, ∑ b : ZMod p,
          e ((a.val : ℝ) * ((((t.1 : ZMod p).val : ℤ) + (t.2.1 : ZMod p).val - (t.2.2.1 : ZMod p).val - (t.2.2.2 : ZMod p).val : ℤ) : ℝ) / p) *
          e ((b.val : ℝ) * (((((t.1⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) + ((t.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val -
            ((t.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p).val - ((t.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℝ) / p) =
        if t ∈ S then (p : ℂ) ^ 2 else 0 := by
      intro t
      simp_rw [← Finset.mul_sum, horth, ← Finset.sum_mul, horth]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_sub, Int.cast_add,
        Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
      have hiff1 : (t.1 : ZMod p) + t.2.1 - t.2.2.1 = t.2.2.2 ↔
          (t.1 : ZMod p) + t.2.1 = t.2.2.1 + t.2.2.2 := by
        constructor <;> intro h <;> linear_combination h
      have hiff2 : ((t.1⁻¹ : (ZMod p)ˣ) : ZMod p) + (t.2.1⁻¹ : (ZMod p)ˣ) - (t.2.2.1⁻¹ : (ZMod p)ˣ) =
          (t.2.2.2⁻¹ : (ZMod p)ˣ) ↔
          ((t.1⁻¹ : (ZMod p)ˣ) : ZMod p) + (t.2.1⁻¹ : (ZMod p)ˣ) =
          (t.2.2.1⁻¹ : (ZMod p)ˣ) + (t.2.2.2⁻¹ : (ZMod p)ˣ) := by
        constructor <;> intro h <;> linear_combination h
      by_cases h1 : (t.1 : ZMod p) + t.2.1 = t.2.2.1 + t.2.2.2
      · by_cases h2 : ((t.1⁻¹ : (ZMod p)ˣ) : ZMod p) + (t.2.1⁻¹ : (ZMod p)ˣ) =
            (t.2.2.1⁻¹ : (ZMod p)ˣ) + (t.2.2.2⁻¹ : (ZMod p)ˣ)
        · rw [if_pos (hiff1.mpr h1), if_pos (hiff2.mpr h2), if_pos ⟨h1, h2⟩, sq]
        · rw [if_neg (mt hiff2.mp h2), mul_zero, if_neg (fun h => h2 h.2)]
      · rw [if_neg (mt hiff1.mp h1), zero_mul, if_neg (fun h => h1 h.1)]
    rw [Finset.sum_congr rfl fun t _ => hinner t]
    simp [mul_comm]
  have hfull_re : ∑ a : ZMod p, ∑ b : ZMod p, ‖K a b‖ ^ 4 = (p : ℝ) ^ 2 * (S.card : ℝ) := by
    exact_mod_cast hfull
  -- Exact count of S: S.card ≤ 3 * (p - 1) * (p - 2)
  have hScard : S.card ≤ 3 * (p - 1) * (p - 2) := by
    -- Split S into S0 (x1 + x2 = 0) and S1 (x1 + x2 ≠ 0)
    let S0 := S.filter fun t => (t.1 : ZMod p) + t.2.1 = 0
    let S1 := S.filter fun t => (t.1 : ZMod p) + t.2.1 ≠ 0
    have hsplit : S.card = S0.card + S1.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hS0 : S0.card ≤ (p - 1) ^ 2 := by
      have hinj : ∀ t ∈ S0, t.2.1 = -t.1 ∧ t.2.2.2 = -t.2.2.1 := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htS, h0⟩
        rcases (Finset.mem_filter.mp htS).2 with ⟨hs, _⟩
        have h1 : (t.2.1 : ZMod p) = -(t.1 : ZMod p) := eq_neg_of_add_eq_zero_right h0
        have h2 : (t.2.2.2 : ZMod p) = -(t.2.2.1 : ZMod p) :=
          eq_neg_of_add_eq_zero_right (hs.symm.trans h0)
        exact ⟨Units.ext h1, Units.ext h2⟩
      calc S0.card
          ≤ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card := by
            refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2.1)) (fun _ _ => Finset.mem_univ _) ?_
            intro t₁ ht₁ t₂ ht₂ heq
            simp only [Prod.mk.injEq] at heq
            rcases hinj t₁ ht₁ with ⟨ha₁, hb₁⟩
            rcases hinj t₂ ht₂ with ⟨ha₂, hb₂⟩
            rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
            rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
            dsimp at heq ha₁ ha₂ hb₁ hb₂
            subst ha₁; subst ha₂; subst hb₁; subst hb₂
            rw [heq.1, heq.2]
        _ = (p - 1) ^ 2 := by simp [Fintype.card_prod, ZMod.card_units p, sq]
    -- For S1: {x3, x4} = {x1, x2}; if x1 = x2 (p-1 pairs), 1 choice; if x1 ≠ x2 ((p-1)(p-3) pairs), 2 choices
    have hquad : ∀ t ∈ S1, (t.2.2.1 = t.1 ∧ t.2.2.2 = t.2.1) ∨ (t.2.2.1 = t.2.1 ∧ t.2.2.2 = t.1) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hne⟩
      rcases (Finset.mem_filter.mp htS).2 with ⟨hs, hi⟩
      have h1 : (t.1 : ZMod p) ≠ 0 := Units.ne_zero _
      have h2 : (t.2.1 : ZMod p) ≠ 0 := Units.ne_zero _
      have h3 : (t.2.2.1 : ZMod p) ≠ 0 := Units.ne_zero _
      have h4 : (t.2.2.2 : ZMod p) ≠ 0 := Units.ne_zero _
      simp only [Units.val_inv_eq_inv_val] at hi
      have hi1 : ((t.1 : ZMod p) + t.2.1) / ((t.1 : ZMod p) * t.2.1) =
          ((t.2.2.1 : ZMod p) + t.2.2.2) / ((t.2.2.1 : ZMod p) * t.2.2.2) := by
        have hinv_add : ∀ {u v : ZMod p}, u ≠ 0 → v ≠ 0 → u⁻¹ + v⁻¹ = (u + v) / (u * v) := by
          intro u v hu hv
          rw [add_div, div_mul_eq_div_div, div_self hu, one_div,
            mul_comm u v, div_mul_eq_div_div, div_self hv, one_div, add_comm]
        have ha := hinv_add h1 h2
        have hb := hinv_add h3 h4
        rw [← ha, ← hb]; exact hi
      rw [← hs] at hi1
      have hprod : (t.1 : ZMod p) * t.2.1 = (t.2.2.1 : ZMod p) * t.2.2.2 := by
        have h12 : (t.1 : ZMod p) * t.2.1 ≠ 0 := mul_ne_zero h1 h2
        have h34 : (t.2.2.1 : ZMod p) * t.2.2.2 ≠ 0 := mul_ne_zero h3 h4
        rw [div_eq_div_iff h12 h34] at hi1
        exact (mul_left_cancel₀ hne hi1).symm
      have hfac : ((t.2.2.1 : ZMod p) - t.1) * ((t.2.2.1 : ZMod p) - t.2.1) = 0 := by
        have h4eq : (t.2.2.2 : ZMod p) = (t.1 : ZMod p) + t.2.1 - t.2.2.1 := by linear_combination -hs
        rw [h4eq] at hprod; linear_combination hprod
      rcases mul_eq_zero.mp hfac with hc | hc
      · left
        have he1 : (t.2.2.1 : ZMod p) = t.1 := sub_eq_zero.mp hc
        have he2 : (t.2.2.2 : ZMod p) = t.2.1 := by rw [he1] at hs; linear_combination -hs
        exact ⟨Units.ext he1, Units.ext he2⟩
      · right
        have he1 : (t.2.2.1 : ZMod p) = t.2.1 := sub_eq_zero.mp hc
        have he2 : (t.2.2.2 : ZMod p) = t.1 := by rw [he1] at hs; linear_combination -hs
        exact ⟨Units.ext he1, Units.ext he2⟩
    let P_diag : Finset ((ZMod p)ˣ × (ZMod p)ˣ) := Finset.univ.filter fun q => q.1 = q.2
    let P_off : Finset ((ZMod p)ˣ × (ZMod p)ˣ) :=
      Finset.univ.filter fun q => q.1 ≠ q.2 ∧ (q.1 : ZMod p) + q.2 ≠ 0
    have hsub : S1 ⊆
        P_diag.image (fun q => (q.1, q.2, q.1, q.2)) ∪
        P_off.image (fun q => (q.1, q.2, q.1, q.2)) ∪
        P_off.image (fun q => (q.1, q.2, q.2, q.1)) := by
      intro t ht
      have hne : (t.1 : ZMod p) + t.2.1 ≠ 0 := (Finset.mem_filter.mp ht).2
      by_cases hd : t.1 = t.2.1
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t.1, t.2.1), ?_, ?_⟩))
        · simp [P_diag, hd]
        · rcases hquad t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> ext <;> simp [h1, h2, hd]
      · rcases hquad t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t.1, t.2.1), ?_, ?_⟩))
          · simp [P_off, hd, hne]
          · ext <;> simp [h1, h2]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t.1, t.2.1), ?_, ?_⟩)
          · simp [P_off, hd, hne]
          · ext <;> simp [h1, h2]
    have hPdiag : P_diag.card = p - 1 := by
      have : P_diag = (Finset.univ : Finset (ZMod p)ˣ).image (fun x => (x, x)) := by
        ext ⟨x, y⟩; simp [P_diag, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card_units p]
    have hPoff : P_off.card = (p - 1) * (p - 3) := by
      -- For each x : (ZMod p)ˣ, y ≠ x and y ≠ -x, and x ≠ -x since p > 2
      have h2ne : ∀ x : (ZMod p)ˣ, x ≠ -x := by
        intro x hx
        have h : (2 : ZMod p) * (x : ZMod p) = 0 := by
          have : (x : ZMod p) = -(x : ZMod p) := congrArg Units.val hx
          linear_combination this
        rcases mul_eq_zero.mp h with h20 | hx0
        · rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h20
          have := Nat.le_of_dvd (by norm_num) h20; omega
        · exact Units.ne_zero x hx0
      have hpart : P_off.card + (Finset.univ.filter fun q : (ZMod p)ˣ × (ZMod p)ˣ =>
          q.1 = q.2 ∨ q.2 = -q.1).card = (p - 1) * (p - 1) := by
        have heq : (Finset.univ.filter fun q : (ZMod p)ˣ × (ZMod p)ˣ => ¬ (q.1 ≠ q.2 ∧ (q.1 : ZMod p) + q.2 ≠ 0)) =
            Finset.univ.filter fun q : (ZMod p)ˣ × (ZMod p)ˣ => q.1 = q.2 ∨ q.2 = -q.1 := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, Classical.not_not]
          refine or_congr Iff.rfl ⟨fun h => Units.ext (eq_neg_of_add_eq_zero_right h),
            fun h => by rw [h, Units.val_neg, add_neg_cancel]⟩
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)))
          (fun q => q.1 ≠ q.2 ∧ (q.1 : ZMod p) + q.2 ≠ 0)
        rw [heq] at this
        simpa [P_off, Fintype.card_prod, ZMod.card_units p] using this
      have hbad : (Finset.univ.filter fun q : (ZMod p)ˣ × (ZMod p)ˣ => q.1 = q.2 ∨ q.2 = -q.1) =
          (Finset.univ : Finset (ZMod p)ˣ).image (fun x => (x, x)) ∪
          (Finset.univ : Finset (ZMod p)ˣ).image (fun x => (x, -x)) := by
        ext ⟨x, y⟩; simp [eq_comm]
      have hdisj : Disjoint ((Finset.univ : Finset (ZMod p)ˣ).image fun x => (x, x))
          ((Finset.univ : Finset (ZMod p)ˣ).image fun x => (x, -x)) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x₂, _, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, hneg⟩
        exact h2ne x₂ hneg.symm
      have hbadc : (Finset.univ.filter fun q : (ZMod p)ˣ × (ZMod p)ˣ => q.1 = q.2 ∨ q.2 = -q.1).card =
          2 * (p - 1) := by
        rw [hbad, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_univ, ZMod.card_units p, two_mul]
      rw [hbadc] at hpart
      have : (p - 1) * (p - 3) + 2 * (p - 1) = (p - 1) * (p - 1) := by
        zify [show 3 ≤ p by omega, show 1 ≤ p by omega]; ring
      omega
    have hS1 : S1.card ≤ (p - 1) + 2 * ((p - 1) * (p - 3)) := by
      calc S1.card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ (P_diag.image (fun q => (q.1, q.2, q.1, q.2))).card +
            (P_off.image (fun q => (q.1, q.2, q.1, q.2))).card +
            (P_off.image (fun q => (q.1, q.2, q.2, q.1))).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ P_diag.card + P_off.card + P_off.card :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) Finset.card_image_le
        _ = (p - 1) + 2 * ((p - 1) * (p - 3)) := by rw [hPdiag, hPoff]; ring
    have halg : (p - 1) ^ 2 + ((p - 1) + 2 * ((p - 1) * (p - 3))) = 3 * (p - 1) * (p - 2) := by
      zify [show 3 ≤ p by omega, show 2 ≤ p by omega, show 1 ≤ p by omega]; ring
    calc S.card = S0.card + S1.card := hsplit
      _ ≤ (p - 1) ^ 2 + ((p - 1) + 2 * ((p - 1) * (p - 3))) := Nat.add_le_add hS0 hS1
      _ = 3 * (p - 1) * (p - 2) := halg
  -- Subtract (0, 0) term K(0, 0) = p - 1 and non-unit terms
  have hK00 : ‖K 0 0‖ = (p : ℝ) - 1 := by
    have hK : K 0 0 = ((p - 1 : ℕ) : ℂ) := by
      dsimp [K]; rw [kloost_prime_zmod]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero, Int.cast_zero, zero_div, e_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card_units p, nsmul_eq_mul, mul_one]
    rw [hK, Complex.norm_natCast, Nat.cast_sub hp.pos, Nat.cast_one]
  have hunit_le : (∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ, ‖K (a : ZMod p) (b : ZMod p)‖ ^ 4) +
      (p - 1 : ℝ) ^ 4 + 2 * (p - 1 : ℝ) ≤ ∑ a : ZMod p, ∑ b : ZMod p, ‖K a b‖ ^ 4 := by
    have hsplitZ : ∀ f : ZMod p → ℝ, ∑ x : ZMod p, f x = f 0 + ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      congr 1
      symm
      exact Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
        (fun u _ => Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplitZ]; simp_rw [hsplitZ]
    have hK0u : ∀ u : (ZMod p)ˣ, ‖K 0 (u : ZMod p)‖ = 1 := by
      intro u
      have hnd : ¬ (p : ℤ) ∣ ((u : ZMod p).val : ℤ) := by
        intro hd
        have hd' : p ∣ (u : ZMod p).val := Int.ofNat_dvd.mp hd
        exact Units.ne_zero u ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd' (ZMod.val_lt _)))
      have heq : K 0 (u : ZMod p) = -1 := by
        simp only [K, kloost_prime_zmod, ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
        rw [← sum_units_e_prime hnd]
        exact Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun _ => rfl
      rw [heq, norm_neg, norm_one]
    have hKu0 : ∀ u : (ZMod p)ˣ, ‖K (u : ZMod p) 0‖ = 1 := by
      intro u
      have hnd : ¬ (p : ℤ) ∣ ((u : ZMod p).val : ℤ) := by
        intro hd
        have hd' : p ∣ (u : ZMod p).val := Int.ofNat_dvd.mp hd
        exact Units.ne_zero u ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd' (ZMod.val_lt _)))
      have heq : K (u : ZMod p) 0 = -1 := by
        simp only [K, kloost_prime_zmod, ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
        exact sum_units_e_prime hnd
      rw [heq, norm_neg, norm_one]
    simp_rw [hK00, hK0u, hKu0, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card_units p,
      nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, Nat.cast_one, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card_units p, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
    linarith
  have hScard_r : (S.card : ℝ) ≤ 3 * ((p : ℝ) - 1) * ((p : ℝ) - 2) := by
    have h1 : (S.card : ℝ) ≤ ((3 * (p - 1) * (p - 2) : ℕ) : ℝ) := Nat.cast_le.mpr hScard
    have h2 : ((3 * (p - 1) * (p - 2) : ℕ) : ℝ) = 3 * ((p : ℝ) - 1) * ((p : ℝ) - 2) := by
      push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 2 ≤ p by omega)]; ring
    linarith
  have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hbound : ((p : ℝ) - 1) * ∑ u : (ZMod p)ˣ, ‖K 1 (u : ZMod p)‖ ^ 4 ≤
      ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3) := by
    have h1 : ((p : ℝ) - 1) * ∑ u : (ZMod p)ˣ, ‖K 1 (u : ZMod p)‖ ^ 4 ≤
        (p : ℝ) ^ 2 * (3 * ((p : ℝ) - 1) * ((p : ℝ) - 2)) - ((p : ℝ) - 1) ^ 4 - 2 * ((p : ℝ) - 1) := by
      rw [hgroup]
      have : (p : ℝ) ^ 2 * (S.card : ℝ) ≤ (p : ℝ) ^ 2 * (3 * ((p : ℝ) - 1) * ((p : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_left hScard_r (sq_nonneg _)
      linarith
    have h2 : (p : ℝ) ^ 2 * (3 * ((p : ℝ) - 1) * ((p : ℝ) - 2)) - ((p : ℝ) - 1) ^ 4 - 2 * ((p : ℝ) - 1) =
        ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) := by ring
    have h3 : ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) - 1) ≤
        ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith [sq_nonneg (p : ℝ)]
    linarith
  have hres := le_of_mul_le_mul_left hbound (by linarith : (0 : ℝ) < (p : ℝ) - 1)
  have h1 : ((1 : ZMod p).val : ℤ) = 1 := by rw [ZMod.val_one]; rfl
  dsimp [K] at hres; rwa [h1] at hres

private lemma kloost_prime_le {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    ‖kloost p a b‖ ≤
      2 * (Nat.gcd (Int.gcd a b) p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1le : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hp.one_le) (by norm_num)
  have hgcd1 : (1 : ℝ) ≤ (Nat.gcd (Int.gcd a b) p : ℝ) ^ ((1 : ℝ) / 4) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    exact_mod_cast Nat.pos_of_ne_zero (by intro h; exact hp.ne_zero ((Nat.gcd_eq_zero_iff.mp h).2))
  by_cases hp2 : p = 2
  · subst hp2
    have htriv : ‖kloost 2 a b‖ ≤ 1 := by
      have hflt : (Finset.range 2).filter (fun x : ℕ => x.Coprime 2) = {1} := by decide
      rw [kloost, hflt, Finset.sum_singleton, norm_e]
    nlinarith
  · have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    by_cases ha : (p : ℤ) ∣ a
    · by_cases hb : (p : ℤ) ∣ b
      · have hgp : Nat.gcd (Int.gcd a b) p = p := by
          apply Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
          refine Nat.dvd_gcd ?_ (dvd_refl p)
          exact Int.dvd_gcd ha hb
        rw [hgp]
        have hrpow : (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) := by
          rw [← Real.rpow_add hpr]; norm_num
        have htriv : ‖kloost p a b‖ ≤ (p : ℝ) := by
          calc ‖kloost p a b‖
              ≤ ∑ _x ∈ (Finset.range p).filter (fun x => x.Coprime p), (1 : ℝ) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
                rw [norm_e]
            _ ≤ p := by
                simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
                exact (Finset.card_filter_le _ _).trans (by simp)
        nlinarith
      · have heq : kloost p a b = -1 := by
          rw [kloost_prime_zmod, ← sum_units_e_prime hb]
          rcases ha with ⟨k, rfl⟩
          have : ∀ x : (ZMod p)ˣ,
              e (((((p : ℤ) * k) * ((x : ZMod p).val : ℤ) + b * (((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) : ℝ) / p) =
              e (((b * (((x⁻¹ : (ZMod p)ˣ) : ZMod p).val : ℤ) : ℤ) : ℝ) / p) := fun x =>
            e_eq_of_int_dvd ⟨k * (x : ZMod p).val, by ring⟩
          simp_rw [this]
          exact Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ) _ _ fun _ => rfl
        rw [heq, norm_neg, norm_one]; nlinarith
    · by_cases hb : (p : ℤ) ∣ b
      · have heq : kloost p a b = -1 := by
          rw [kloost_prime_zmod, ← sum_units_e_prime ha]
          rcases hb with ⟨k, rfl⟩
          refine Finset.sum_congr rfl fun x _ => e_eq_of_int_dvd ⟨k * ((x⁻¹ : (ZMod p)ˣ) : ZMod p).val, by ring⟩
        rw [heq, norm_neg, norm_one]; nlinarith
      · have hau : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
        have hbu : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
        let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) hau * Units.mk0 (b : ZMod p) hbu
        have heq : kloost p a b = kloost p 1 ((u : ZMod p).val : ℤ) := by
          rw [kloost_prime_zmod, kloost_prime_zmod]
          refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 (a : ZMod p) hau)) _ _ fun x => ?_
          refine e_eq_of_int_dvd ?_
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp only [ZMod.natCast_zmod_val, Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul,
            Units.val_mk0, u]
          calc (a : ZMod p) * x + b * (x : ZMod p)⁻¹ -
                ((1 : ZMod p) * ((a : ZMod p) * x) + (a : ZMod p) * b * ((x : ZMod p)⁻¹ * (a : ZMod p)⁻¹))
              = -(b * (x : ZMod p)⁻¹ * ((a : ZMod p) * (a : ZMod p)⁻¹ - 1)) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hau, sub_self, mul_zero, neg_zero]
        have h4 : ‖kloost p 1 ((u : ZMod p).val : ℤ)‖ ^ 4 ≤ 2 * (p : ℝ) ^ 3 := by
          calc ‖kloost p 1 ((u : ZMod p).val : ℤ)‖ ^ 4
              ≤ ∑ v : (ZMod p)ˣ, ‖kloost p 1 ((v : ZMod p).val : ℤ)‖ ^ 4 :=
                Finset.single_le_sum (f := fun v : (ZMod p)ˣ => ‖kloost p 1 ((v : ZMod p).val : ℤ)‖ ^ 4)
                  (fun _ _ => by positivity) (Finset.mem_univ u)
            _ ≤ 2 * (p : ℝ) ^ 3 := kloost_prime_fourth_moment hp3
        have h4' : ‖kloost p a b‖ ^ 4 ≤ (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
          rw [heq, mul_pow]
          have hpow4 : ((p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (p : ℝ) ^ 3 := by
            have : (4 : ℕ) = (4 : ℕ) := rfl
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
            norm_num
          rw [hpow4]
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [this]; nlinarith [pow_pos hpr 3]
        have h1 : ‖kloost p a b‖ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
          linarith
        calc ‖kloost p a b‖
            ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := h1
          _ ≤ 2 * (Nat.gcd (Int.gcd a b) p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
              nlinarith

private lemma kloost_mul_coprime {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (hcop : m.Coprime n)
    (a b : ℤ) :
    kloost (m * n) a b =
      kloost m a (b * invMod m n ^ 2) * kloost n a (b * invMod n m ^ 2) := by
  rw [kloost, kloost, kloost, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => (p.1 * n + p.2 * m) % (m * n)) ?_ ?_ ?_ ?_
  · intro ⟨x₁, x₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (mul_pos (by omega) (by omega)), ?_⟩
    rw [Nat.coprime_comm, Nat.coprime_mul_iff_left, Nat.coprime_comm, Nat.coprime_comm (n := n)]
    refine ⟨?_, ?_⟩
    · have hmod : (x₁ * n + x₂ * m) % (m * n) % m = x₁ * n % m := by
        rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm]; change Nat.gcd m ((x₁ * n + x₂ * m) % (m * n)) = 1
      rw [Nat.gcd_rec, hmod, ← Nat.gcd_rec]
      exact (hp.1.2.mul_left hcop.symm).symm
    · have hmod : (x₁ * n + x₂ * m) % (m * n) % n = x₂ * m % n := by
        rw [mul_comm m n, Nat.mod_mul_right_mod, add_comm, Nat.add_mul_mod_self_right]
      rw [Nat.coprime_comm]; change Nat.gcd n ((x₁ * n + x₂ * m) % (m * n)) = 1
      rw [Nat.gcd_rec, hmod, ← Nat.gcd_rec]
      exact (hp.2.2.mul_left hcop).symm
  · intro ⟨x₁, x₂⟩ hp₁ ⟨y₁, y₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    have hm1 : (m : ℤ) ∣ ((x₁ : ℤ) - y₁) * n := by
      have h1 := congrArg (fun k : ℕ => k % m) heq
      dsimp at h1
      simp only [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_right] at h1
      have hd : (m : ℤ) ∣ (x₁ : ℤ) * n - (y₁ : ℤ) * n := by
        rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact_mod_cast h1
      rwa [← sub_mul] at hd
    have hcm : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hx : x₁ = y₁ := by
      rcases hcm.dvd_of_dvd_mul_right hm1 with ⟨k, hk⟩
      have : k = 0 := by nlinarith [hp₁.1.1, hp₂.1.1]
      rw [this, mul_zero] at hk; omega
    have hn1 : (n : ℤ) ∣ ((x₂ : ℤ) - y₂) * m := by
      have h1 := congrArg (fun k : ℕ => k % n) heq
      dsimp at h1
      rw [mul_comm m n, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod,
        add_comm (x₁ * n), Nat.add_mul_mod_self_right, add_comm (y₁ * n), Nat.add_mul_mod_self_right] at h1
      have hd : (n : ℤ) ∣ (x₂ : ℤ) * m - (y₂ : ℤ) * m := by
        rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact_mod_cast h1
      rwa [← sub_mul] at hd
    have hy : x₂ = y₂ := by
      rcases hcm.symm.dvd_of_dvd_mul_right hn1 with ⟨k, hk⟩
      have : k = 0 := by nlinarith [hp₁.2.1, hp₂.2.1]
      rw [this, mul_zero] at hk; omega
    exact Prod.ext hx hy
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hrm : r.Coprime m := hr.2.coprime_mul_right_right
    have hrn : r.Coprime n := hr.2.coprime_mul_left_right
    let x₁ : ℕ := (((r : ℤ) * invMod m n) % (m : ℤ)).toNat
    let x₂ : ℕ := (((r : ℤ) * invMod n m) % (n : ℤ)).toNat
    have hx₁z : (x₁ : ℤ) = ((r : ℤ) * invMod m n) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hx₂z : (x₂ : ℤ) = ((r : ℤ) * invMod n m) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdm : (m : ℤ) ∣ (x₁ : ℤ) * n - r := by
      have h1 : (m : ℤ) ∣ (x₁ : ℤ) - (r : ℤ) * invMod m n := by
        rw [hx₁z]; exact ⟨-(((r : ℤ) * invMod m n) / (m : ℤ)),
          by linarith [Int.mul_ediv_add_emod ((r : ℤ) * invMod m n) (m : ℤ)]⟩
      have h2 : (m : ℤ) ∣ (n : ℤ) * invMod m n - 1 :=
        mul_invMod_emod hm (show Int.gcd (n : ℤ) m = 1 from hcop.symm)
      have : (x₁ : ℤ) * n - r = ((x₁ : ℤ) - r * invMod m n) * n + r * ((n : ℤ) * invMod m n - 1) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    have hdn : (n : ℤ) ∣ (x₂ : ℤ) * m - r := by
      have h1 : (n : ℤ) ∣ (x₂ : ℤ) - (r : ℤ) * invMod n m := by
        rw [hx₂z]; exact ⟨-(((r : ℤ) * invMod n m) / (n : ℤ)),
          by linarith [Int.mul_ediv_add_emod ((r : ℤ) * invMod n m) (n : ℤ)]⟩
      have h2 : (n : ℤ) ∣ (m : ℤ) * invMod n m - 1 :=
        mul_invMod_emod hn (show Int.gcd (m : ℤ) n = 1 from hcop)
      have : (x₂ : ℤ) * m - r = ((x₂ : ℤ) - r * invMod n m) * m + r * ((m : ℤ) * invMod n m - 1) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    refine ⟨(x₁, x₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      have hlt₁ : x₁ < m := by have := Int.emod_lt_of_pos ((r : ℤ) * invMod m n) (by omega : (0 : ℤ) < m); omega
      have hlt₂ : x₂ < n := by have := Int.emod_lt_of_pos ((r : ℤ) * invMod n m) (by omega : (0 : ℤ) < n); omega
      refine ⟨⟨hlt₁, ?_⟩, ⟨hlt₂, ?_⟩⟩
      · rw [← Nat.isCoprime_iff_coprime]
        rcases hdm with ⟨k, hk⟩
        rcases (Nat.isCoprime_iff_coprime.mpr hrm) with ⟨u, v, huv⟩
        exact ⟨u * n, v - u * k, by linear_combination huv + u * hk⟩
      · rw [← Nat.isCoprime_iff_coprime]
        rcases hdn with ⟨k, hk⟩
        rcases (Nat.isCoprime_iff_coprime.mpr hrn) with ⟨u, v, huv⟩
        exact ⟨u * m, v - u * k, by linear_combination huv + u * hk⟩
    · have hdmn : ((m * n : ℕ) : ℤ) ∣ ((x₁ * n + x₂ * m : ℕ) : ℤ) - r := by
        rw [Nat.cast_mul]
        refine (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd ?_ ?_
        · convert dvd_add hdm (dvd_mul_left (m : ℤ) (x₂ : ℤ)) using 1; push_cast; ring
        · convert dvd_add hdn (dvd_mul_left (n : ℤ) (x₁ : ℤ)) using 1; push_cast; ring
      have hmodz : ((x₁ * n + x₂ * m : ℕ) : ℤ) % ((m * n : ℕ) : ℤ) = (r : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdmn),
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr.1)]
      dsimp; exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmodz)
  · intro ⟨x₁, x₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    rw [← e_add]
    set r : ℕ := (x₁ * n + x₂ * m) % (m * n)
    have hrmn : ((m * n : ℕ) : ℤ) ∣ (r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m) := by
      set s : ℤ := ((x₁ * n + x₂ * m : ℕ) : ℤ)
      have hrs : (r : ℤ) = s % ((m * n : ℕ) : ℤ) := by simp [r, s, Int.natCast_emod]
      have hs : s = (x₁ : ℤ) * n + (x₂ : ℤ) * m := by push_cast [s]; rfl
      rw [← hs, hrs]
      exact ⟨-(s / ((m * n : ℕ) : ℤ)), by linarith [Int.mul_ediv_add_emod s ((m * n : ℕ) : ℤ)]⟩
    have hr_cop : Int.gcd (r : ℤ) (m * n) = 1 := by
      have h1 : Int.gcd ((x₁ : ℤ) * n + (x₂ : ℤ) * m) m = 1 := by
        change Nat.gcd (x₁ * n + x₂ * m) m = 1
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hp.1.2.mul_left hcop.symm
      have h2 : Int.gcd ((x₁ : ℤ) * n + (x₂ : ℤ) * m) n = 1 := by
        change Nat.gcd (x₁ * n + x₂ * m) n = 1
        rw [Nat.gcd_comm, Nat.gcd_rec, add_comm, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hp.2.2.mul_left hcop
      have h12 : IsCoprime ((x₁ : ℤ) * n + (x₂ : ℤ) * m) ((m * n : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact (Int.isCoprime_iff_gcd_eq_one.mpr h1).mul_right (Int.isCoprime_iff_gcd_eq_one.mpr h2)
      rw [← Int.isCoprime_iff_gcd_eq_one]
      rcases hrmn with ⟨k, hk⟩
      rcases h12 with ⟨u, v, huv⟩
      exact ⟨u, v - u * k, by push_cast at hk huv ⊢; linear_combination huv + u * hk⟩
    have hinv_mn : ((m * n : ℕ) : ℤ) ∣ (r : ℤ) * invMod (m * n) r - 1 :=
      mul_invMod_emod (by nlinarith) hr_cop
    set w : ℤ := (n : ℤ) * (invMod m n ^ 2 * invMod m x₁) + (m : ℤ) * (invMod n m ^ 2 * invMod n x₂)
    have hinv_eq : ((m * n : ℕ) : ℤ) ∣ invMod (m * n) r - w := by
      have hd_prod : ((m * n : ℕ) : ℤ) ∣ (r : ℤ) * (invMod (m * n) r - w) := by
        rw [Nat.cast_mul]
        refine (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd ?_ ?_
        · have h1 : (m : ℤ) ∣ (r : ℤ) * invMod (m * n) r - 1 :=
            dvd_trans ⟨n, by push_cast; ring⟩ hinv_mn
          have h2 : (m : ℤ) ∣ (r : ℤ) - (x₁ : ℤ) * n := by
            have h2a : (m : ℤ) ∣ (r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m) :=
              dvd_trans ⟨n, by push_cast; ring⟩ hrmn
            have : (r : ℤ) - (x₁ : ℤ) * n = ((r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m)) + (x₂ : ℤ) * m := by ring
            rw [this]; exact dvd_add h2a (dvd_mul_left (m : ℤ) (x₂ : ℤ))
          have h3 : (m : ℤ) ∣ (n : ℤ) * invMod m n - 1 :=
            mul_invMod_emod hm (show Int.gcd (n : ℤ) m = 1 from hcop.symm)
          have h4 : (m : ℤ) ∣ (x₁ : ℤ) * invMod m x₁ - 1 :=
            mul_invMod_emod hm (show Int.gcd (x₁ : ℤ) m = 1 from hp.1.2)
          have h5 : (m : ℤ) ∣ (r : ℤ) * w - 1 := by
            have hid : (r : ℤ) * w - 1 =
                ((r : ℤ) - x₁ * n) * w +
                (x₁ : ℤ) * n * (m : ℤ) * (invMod n m ^ 2 * invMod n x₂) +
                ((n : ℤ) * invMod m n - 1) * ((n : ℤ) * invMod m n + 1) * (x₁ * invMod m x₁) +
                ((x₁ : ℤ) * invMod m x₁ - 1) := by simp only [w]; ring
            rw [hid]
            refine dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h2 _) ?_) ?_) h4
            · exact ⟨x₁ * n * (invMod n m ^ 2 * invMod n x₂), by ring⟩
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
          simpa [mul_sub] using dvd_sub h1 h5
        · have h1 : (n : ℤ) ∣ (r : ℤ) * invMod (m * n) r - 1 :=
            dvd_trans ⟨m, by push_cast; ring⟩ hinv_mn
          have h2 : (n : ℤ) ∣ (r : ℤ) - (x₂ : ℤ) * m := by
            have h2a : (n : ℤ) ∣ (r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m) :=
              dvd_trans ⟨m, by push_cast; ring⟩ hrmn
            have : (r : ℤ) - (x₂ : ℤ) * m = ((r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m)) + (x₁ : ℤ) * n := by ring
            rw [this]; exact dvd_add h2a (dvd_mul_left (n : ℤ) (x₁ : ℤ))
          have h3 : (n : ℤ) ∣ (m : ℤ) * invMod n m - 1 :=
            mul_invMod_emod hn (show Int.gcd (m : ℤ) n = 1 from hcop)
          have h4 : (n : ℤ) ∣ (x₂ : ℤ) * invMod n x₂ - 1 :=
            mul_invMod_emod hn (show Int.gcd (x₂ : ℤ) n = 1 from hp.2.2)
          have h5 : (n : ℤ) ∣ (r : ℤ) * w - 1 := by
            have hid : (r : ℤ) * w - 1 =
                ((r : ℤ) - x₂ * m) * w +
                (x₂ : ℤ) * m * (n : ℤ) * (invMod m n ^ 2 * invMod m x₁) +
                ((m : ℤ) * invMod n m - 1) * ((m : ℤ) * invMod n m + 1) * (x₂ * invMod n x₂) +
                ((x₂ : ℤ) * invMod n x₂ - 1) := by simp only [w]; ring
            rw [hid]
            refine dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h2 _) ?_) ?_) h4
            · exact ⟨x₂ * m * (invMod m n ^ 2 * invMod m x₁), by ring⟩
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
          simpa [mul_sub] using dvd_sub h1 h5
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hr_cop).symm.dvd_of_dvd_mul_left hd_prod
    have hcomb : (((a * (x₁ : ℤ) + b * invMod m n ^ 2 * invMod m x₁ : ℤ) : ℝ) / m) +
        (((a * (x₂ : ℤ) + b * invMod n m ^ 2 * invMod n x₂ : ℤ) : ℝ) / n) =
        (((a * ((x₁ : ℤ) * n + (x₂ : ℤ) * m) + b * w : ℤ) : ℝ) / (m * n : ℕ)) := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [w]; push_cast; field_simp; ring
    rw [hcomb]
    refine e_eq_of_int_dvd ?_
    have : (a * ((x₁ : ℤ) * n + (x₂ : ℤ) * m) + b * w) - (a * (r : ℤ) + b * invMod (m * n) r) =
        -(a * ((r : ℤ) - ((x₁ : ℤ) * n + (x₂ : ℤ) * m))) - b * (invMod (m * n) r - w) := by ring
    rw [this]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hrmn a)) (dvd_mul_of_dvd_right hinv_eq b)

private lemma kloost_squarefree_le : ∀ {y : ℕ}, Squarefree y → 0 < y → ∀ (a b : ℤ),
    ‖kloost y a b‖ ≤
      (y.divisors.card : ℝ) * (Nat.gcd (Int.gcd a b) y : ℝ) ^ ((1 : ℝ) / 4) *
        (y : ℝ) ^ ((3 : ℝ) / 4) := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy hy0 a b
    by_cases hy1 : y = 1
    · subst hy1; simp [kloost_one]
    · set p := y.minFac
      have hp : p.Prime := Nat.minFac_prime hy1
      have hdvd : p ∣ y := Nat.minFac_dvd y
      set m := y / p
      have hym : y = p * m := (Nat.mul_div_cancel' hdvd).symm
      have hcop : p.Coprime m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hsq : p * p ∣ y := by rw [hym]; exact Nat.mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hy p hsq)
      have hm_sqf : Squarefree m := hy.squarefree_of_dvd ⟨p, by rw [hym, mul_comm]⟩
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hym; omega
        · exact hpos
      by_cases hm1 : m = 1
      · rw [hym, hm1, mul_one]
        have hdiv : p.divisors.card = 2 := by rw [hp.divisors, Finset.card_pair hp.one_lt.ne]
        rw [hdiv, Nat.cast_ofNat]
        exact kloost_prime_le hp a b
      · have hm_gt : 1 < m := by omega
        have hm_lt : m < y := by rw [hym]; nlinarith [hp.one_lt]
        rw [hym, kloost_mul_coprime hp.one_lt hm_gt hcop, norm_mul]
        have h1 := kloost_prime_le hp a (b * invMod p m ^ 2)
        have h2 := ih m hm_lt hm_sqf hm0 a (b * invMod m p ^ 2)
        have hgcd_unit : ∀ (q : ℕ) (hq : 1 < q) (u : ℤ), Int.gcd u q = 1 →
            Nat.gcd (Int.gcd a (b * invMod q u ^ 2)) q = Nat.gcd (Int.gcd a b) q := by
          intro q hq u hu
          have hc1 : IsCoprime (invMod q u) (q : ℤ) := by
            rcases mul_invMod_emod hq hu with ⟨k, hk⟩
            exact ⟨u, -k, by linear_combination hk⟩
          apply Nat.dvd_antisymm
          · set d := Nat.gcd (Int.gcd a (b * invMod q u ^ 2)) q
            refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have hda : (d : ℤ) ∣ a :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left a _)
            have hdbu : (d : ℤ) ∣ b * invMod q u ^ 2 :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_right a _)
            have hcp : IsCoprime (invMod q u ^ 2) (d : ℤ) :=
              hc1.pow_left.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
            exact Int.dvd_gcd hda (hcp.symm.dvd_of_dvd_mul_right hdbu)
          · set d := Nat.gcd (Int.gcd a b) q
            refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have hda : (d : ℤ) ∣ a :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_left a b)
            have hdb : (d : ℤ) ∣ b :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_right a b)
            exact Int.dvd_gcd hda (dvd_mul_of_dvd_left hdb _)
        have hgp := hgcd_unit p hp.one_lt (m : ℤ) hcop.symm
        have hgm := hgcd_unit m hm_gt (p : ℤ) hcop
        rw [hgp] at h1
        rw [hgm] at h2
        have hdiv : (p * m).divisors.card = 2 * m.divisors.card := by
          rw [hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.one_lt.ne]
        have hgcd_mul : Nat.gcd (Int.gcd a b) (p * m) =
            Nat.gcd (Int.gcd a b) p * Nat.gcd (Int.gcd a b) m :=
          Nat.Coprime.gcd_mul (Int.gcd a b) hcop
        calc ‖kloost p a (b * invMod p m ^ 2)‖ * ‖kloost m a (b * invMod m p ^ 2)‖
            ≤ (2 * (Nat.gcd (Int.gcd a b) p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4)) *
              ((m.divisors.card : ℝ) * (Nat.gcd (Int.gcd a b) m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ((p * m).divisors.card : ℝ) * (Nat.gcd (Int.gcd a b) (p * m) : ℝ) ^ ((1 : ℝ) / 4) *
              ((p * m : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
              rw [hdiv, hgcd_mul]; push_cast
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
              ring

private lemma incomp_kloost_short {y : ℕ} (hy : Squarefree y) (hy0 : 1 ≤ y) (B : ℤ)
    (L₁ L₂ : ℤ) (hle : L₁ ≤ L₂) (hlen : L₂ - L₁ < (y : ℤ)) :
    ‖∑ q ∈ (Finset.Icc L₁ L₂).filter (fun q : ℤ => Int.gcd q y = 1),
        e (((B * invMod y q : ℤ) : ℝ) / y)‖ ≤
      (2 + Real.log (y : ℝ)) * (y.divisors.card : ℝ) *
        (Int.gcd B y : ℝ) ^ ((1 : ℝ) / 4) * (y : ℝ) ^ ((3 : ℝ) / 4) := by
  have hypos : 0 < y := hy0
  have hyr : (0 : ℝ) < y := Nat.cast_pos.mpr hypos
  have hexp : ∑ q ∈ (Finset.Icc L₁ L₂).filter (fun q : ℤ => Int.gcd q y = 1),
        e (((B * invMod y q : ℤ) : ℝ) / y) =
      (1 / (y : ℂ)) * ∑ h ∈ symRange y,
        (∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-(h : ℝ) / y))) * kloost y h B := by
    have h1 : ∀ s ∈ Finset.Icc L₁ L₂,
        (if Int.gcd s y = 1 then e (((B * invMod y s : ℤ) : ℝ) / y) else 0) =
        ∑ x ∈ (Finset.range y).filter (fun x => x.Coprime y),
          e (((B * invMod y (x : ℤ) : ℤ) : ℝ) / y) *
            ((1 / (y : ℂ)) * ∑ h ∈ symRange y, e ((h : ℝ) * (((x : ℤ) - s : ℤ) : ℝ) / y)) := by
      intro s _
      have horth : ∀ x ∈ (Finset.range y).filter (fun x => x.Coprime y),
          (1 / (y : ℂ)) * ∑ h ∈ symRange y, e ((h : ℝ) * (((x : ℤ) - s : ℤ) : ℝ) / y) =
            if x = (s % (y : ℤ)).toNat then 1 else 0 := by
        intro x hx
        have hxl : x < y := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        rw [sum_symRange_e_div y hypos ((x : ℤ) - s)]
        have hiff : (y : ℤ) ∣ (x : ℤ) - s ↔ x = (s % (y : ℤ)).toNat := by
          have hnn := Int.emod_nonneg s (show (y : ℤ) ≠ 0 by omega)
          have hlt := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < y)
          constructor
          · intro hd
            have hm : (x : ℤ) % (y : ℤ) = s % (y : ℤ) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
            rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
            omega
          · intro heq
            have : (x : ℤ) = s % (y : ℤ) := by omega
            rw [this]
            exact ⟨-(s / (y : ℤ)), by linarith [Int.mul_ediv_add_emod s (y : ℤ)]⟩
        by_cases hc : x = (s % (y : ℤ)).toNat
        · rw [if_pos (hiff.mpr hc), if_pos hc]
          exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hypos.ne')
        · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
      rw [Finset.sum_congr rfl fun x hx => by rw [horth x hx]]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      set r : ℕ := (s % (y : ℤ)).toNat
      have hnn := Int.emod_nonneg s (show (y : ℤ) ≠ 0 by omega)
      have hlt := Int.emod_lt_of_pos s (by omega : (0 : ℤ) < y)
      have hrz : (r : ℤ) = s % (y : ℤ) := Int.toNat_of_nonneg hnn
      have hrl : r < y := by omega
      have hds : (y : ℤ) ∣ (r : ℤ) - s := by
        rw [hrz]; exact ⟨-(s / (y : ℤ)), by linarith [Int.mul_ediv_add_emod s (y : ℤ)]⟩
      have hcop_iff : r.Coprime y ↔ Int.gcd s y = 1 := by
        rw [← Nat.isCoprime_iff_coprime, ← Int.isCoprime_iff_gcd_eq_one]
        rcases hds with ⟨k, hk⟩
        constructor
        · rintro ⟨u, v, huv⟩; exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩
        · rintro ⟨u, v, huv⟩; exact ⟨u, v - u * k, by linear_combination huv + u * hk⟩
      simp only [Finset.mem_filter, Finset.mem_range, hrl, true_and, hcop_iff]
      split_ifs
      · rw [invMod_congr hds]
      · rfl
    calc ∑ q ∈ (Finset.Icc L₁ L₂).filter (fun q : ℤ => Int.gcd q y = 1),
            e (((B * invMod y q : ℤ) : ℝ) / y)
        = ∑ s ∈ Finset.Icc L₁ L₂, if Int.gcd s y = 1 then e (((B * invMod y s : ℤ) : ℝ) / y) else 0 :=
          Finset.sum_filter _ _
      _ = ∑ s ∈ Finset.Icc L₁ L₂, ∑ x ∈ (Finset.range y).filter (fun x => x.Coprime y),
            (1 / (y : ℂ)) * ∑ h ∈ symRange y,
              e ((s : ℝ) * (-(h : ℝ) / y)) * e (((h * (x : ℤ) + B * invMod y (x : ℤ) : ℤ) : ℝ) / y) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [h1 s hs]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc, mul_comm _ (1 / (y : ℂ)), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun h _ => ?_
          rw [← e_add, ← e_add]; congr 1; push_cast; ring
      _ = (1 / (y : ℂ)) * ∑ h ∈ symRange y,
            (∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-(h : ℝ) / y))) * kloost y h B := by
          simp_rw [← Finset.mul_sum]
          congr 1
          have hsw : ∀ s ∈ Finset.Icc L₁ L₂,
              ∑ x ∈ (Finset.range y).filter (fun x => x.Coprime y), ∑ h ∈ symRange y,
                e ((s : ℝ) * (-(h : ℝ) / y)) * e (((h * (x : ℤ) + B * invMod y (x : ℤ) : ℤ) : ℝ) / y) =
              ∑ h ∈ symRange y, ∑ x ∈ (Finset.range y).filter (fun x => x.Coprime y),
                e ((s : ℝ) * (-(h : ℝ) / y)) * e (((h * (x : ℤ) + B * invMod y (x : ℤ) : ℤ) : ℝ) / y) :=
            fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hsw, Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [kloost, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hexp, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  set M₀ : ℝ := (y.divisors.card : ℝ) * (Int.gcd B y : ℝ) ^ ((1 : ℝ) / 4) * (y : ℝ) ^ ((3 : ℝ) / 4)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hkB : ∀ h : ℤ, ‖kloost y h B‖ ≤ M₀ := by
    intro h
    refine (kloost_squarefree_le hy hypos h B).trans ?_
    have hle_g : Nat.gcd (Int.gcd h B) y ≤ Int.gcd B y := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => (by omega : (y : ℤ) ≠ 0) (Int.gcd_eq_zero_iff.mp h0).2) ?_
      have hd1 : (Nat.gcd (Int.gcd h B) y : ℤ) ∣ B :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.gcd_dvd_right h B)
      have hd2 : (Nat.gcd (Int.gcd h B) y : ℤ) ∣ (y : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_gcd hd1 hd2
    have hrp : (Nat.gcd (Int.gcd h B) y : ℝ) ^ ((1 : ℝ) / 4) ≤ (Int.gcd B y : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hle_g) (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg _)) (by positivity)
  have hterm : ∀ h ∈ symRange y,
      ‖(∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-(h : ℝ) / y))) * kloost y h B‖ ≤
        (y : ℝ) * (if h = 0 then 1 else 1 / (2 * |(h : ℝ)|)) * M₀ := by
    intro h hh
    rw [norm_mul]
    refine mul_le_mul ?_ (hkB h) (norm_nonneg _)
      (by by_cases h0 : h = 0 <;> [rw [if_pos h0]; rw [if_neg h0]] <;> positivity)
    split_ifs with h0
    · subst h0; rw [mul_one]
      calc ‖∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-((0 : ℤ) : ℝ) / y))‖
          ≤ ∑ _s ∈ Finset.Icc L₁ L₂, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => by rw [norm_e])
        _ = ((Finset.Icc L₁ L₂).card : ℝ) := by simp
        _ ≤ (y : ℝ) := by
            have : (Finset.Icc L₁ L₂).card ≤ y := by rw [Int.card_Icc]; omega
            exact_mod_cast this
    · have hdist : distInt (-(h : ℝ) / y) = |(h : ℝ)| / y := by
        rw [neg_div, distInt_neg, distInt_div_of_mem_symRange hypos hh]
      have hpos : 0 < distInt (-(h : ℝ) / y) := by
        rw [hdist]; exact div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr h0)) hyr
      calc ‖∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-(h : ℝ) / y))‖
          ≤ 1 / (2 * distInt (-(h : ℝ) / y)) := norm_sum_Icc_e_le L₁ L₂ _ hpos
        _ = (y : ℝ) * (1 / (2 * |(h : ℝ)|)) := by rw [hdist]; field_simp
  have hsum_h : ∑ h ∈ symRange y, (if h = 0 then (1 : ℝ) else 1 / (2 * |(h : ℝ)|)) ≤
      2 + Real.log (y : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (zero_mem_symRange hypos), if_pos rfl]
    have herase : ∑ h ∈ (symRange y).erase 0, (if h = 0 then (1 : ℝ) else 1 / (2 * |(h : ℝ)|)) =
        ∑ h ∈ (symRange y).erase 0, 1 / (2 * |(h : ℝ)|) :=
      Finset.sum_congr rfl fun h hh => if_neg (Finset.ne_of_mem_erase hh)
    rw [herase]
    have hmaps : ∀ h ∈ (symRange y).erase 0, h.natAbs ∈ Finset.Icc 1 y := by
      intro h hh
      rcases Finset.mem_erase.mp hh with ⟨hne, hmem⟩
      simp only [symRange, Finset.mem_Ico] at hmem
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ k ∈ Finset.Icc 1 y,
        ∑ h ∈ ((symRange y).erase 0).filter (fun h => h.natAbs = k), 1 / (2 * |(h : ℝ)|) ≤
          1 / (k : ℝ) := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hsub : ((symRange y).erase 0).filter (fun h => h.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := by
        intro h hh
        have habs : h.natAbs = k := (Finset.mem_filter.mp hh).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc ∑ h ∈ ((symRange y).erase 0).filter (fun h => h.natAbs = k), 1 / (2 * |(h : ℝ)|)
          = ∑ _h ∈ ((symRange y).erase 0).filter (fun h => h.natAbs = k), 1 / (2 * (k : ℝ)) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have : |(h : ℝ)| = (k : ℝ) := by
              rw [← (Finset.mem_filter.mp hh).2, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [this]
        _ ≤ 2 * (1 / (2 * (k : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (((symRange y).erase 0).filter (fun h => h.natAbs = k)).card ≤ 2 :=
              (Finset.card_le_card hsub).trans Finset.card_le_two
            exact_mod_cast this
        _ = 1 / (k : ℝ) := by field_simp
    have hharm : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ 1 + Real.log (N : ℝ) := by
      intro N hN
      induction N with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) by positivity)
          rw [Real.log_div (by positivity) (by positivity)] at h1
          have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
          have := ih (by omega)
          push_cast at *; linarith
    linarith [Finset.sum_le_sum hfib, hharm y hy0]
  calc ((y : ℝ)⁻¹) * ‖∑ h ∈ symRange y, (∑ s ∈ Finset.Icc L₁ L₂, e ((s : ℝ) * (-(h : ℝ) / y))) * kloost y h B‖
      ≤ ((y : ℝ)⁻¹) * ∑ h ∈ symRange y, (y : ℝ) * (if h = 0 then 1 else 1 / (2 * |(h : ℝ)|)) * M₀ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (by positivity)
    _ = (∑ h ∈ symRange y, (if h = 0 then (1 : ℝ) else 1 / (2 * |(h : ℝ)|))) * M₀ := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [inv_mul_cancel_left₀ hyr.ne']
    _ ≤ (2 + Real.log (y : ℝ)) * M₀ := mul_le_mul_of_nonneg_right hsum_h hM₀_nn
    _ = _ := by simp only [M₀]; ring

private lemma incomp_kloost_le {y : ℕ} (hy : Squarefree y) (hy0 : 1 ≤ y) (B : ℤ)
    (L₁ L₂ : ℤ) (hle : L₁ ≤ L₂) :
    ‖∑ q ∈ (Finset.Icc L₁ L₂).filter (fun q : ℤ => Int.gcd q y = 1),
        e (((B * invMod y q : ℤ) : ℝ) / y)‖ ≤
      (((L₂ - L₁ + 1 : ℝ) / y) + 1) * (2 + Real.log (y : ℝ)) * (y.divisors.card : ℝ) *
        (Int.gcd B y : ℝ) ^ ((1 : ℝ) / 4) * (y : ℝ) ^ ((3 : ℝ) / 4) := by
  set M₁ : ℝ := (2 + Real.log (y : ℝ)) * (y.divisors.card : ℝ) *
    (Int.gcd B y : ℝ) ^ ((1 : ℝ) / 4) * (y : ℝ) ^ ((3 : ℝ) / 4)
  have hM₁_nn : 0 ≤ M₁ := by
    have : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy0)
    positivity
  set Q : ℕ := ((L₂ - L₁) / (y : ℤ)).toNat
  have hblock : ∀ k : ℕ, ∀ a b : ℤ, a ≤ b → b - a < ((k + 1 : ℕ) : ℤ) * (y : ℤ) →
      ‖∑ q ∈ (Finset.Icc a b).filter (fun q : ℤ => Int.gcd q y = 1),
          e (((B * invMod y q : ℤ) : ℝ) / y)‖ ≤ ((k + 1 : ℕ) : ℝ) * M₁ := by
    intro k
    induction k with
    | zero =>
      intro a b hab hlt
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at hlt ⊢
      exact incomp_kloost_short hy hy0 B a b hab hlt
    | succ j ih =>
      intro a b hab hlt
      by_cases hsmall : b - a < (y : ℤ)
      · refine (incomp_kloost_short hy hy0 B a b hab hsmall).trans ?_
        have : (1 : ℝ) ≤ ((j + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 2 by omega)
        nlinarith
      · set mid : ℤ := a + (y : ℤ) - 1
        have hpart : (Finset.Icc a b).filter (fun q : ℤ => Int.gcd q y = 1) =
            (Finset.Icc a mid).filter (fun q : ℤ => Int.gcd q y = 1) ∪
            (Finset.Icc (mid + 1) b).filter (fun q : ℤ => Int.gcd q y = 1) := by
          ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
        have hdisj : Disjoint ((Finset.Icc a mid).filter (fun q : ℤ => Int.gcd q y = 1))
            ((Finset.Icc (mid + 1) b).filter (fun q : ℤ => Int.gcd q y = 1)) := by
          refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
          omega
        rw [hpart, Finset.sum_union hdisj]
        have h1 := incomp_kloost_short hy hy0 B a mid (by omega) (by omega)
        have h2 := ih (mid + 1) b (by omega) (by push_cast at hlt ⊢; linarith)
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ M₁ + ((j + 1 : ℕ) : ℝ) * M₁ := add_le_add h1 h2
          _ = ((j + 1 + 1 : ℕ) : ℝ) * M₁ := by push_cast; ring
  have hltQ : L₂ - L₁ < ((Q + 1 : ℕ) : ℤ) * (y : ℤ) := by
    have hQz : (Q : ℤ) = (L₂ - L₁) / (y : ℤ) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
    push_cast; rw [hQz]
    linarith [Int.emod_lt_of_pos (L₂ - L₁) (by omega : (0 : ℤ) < y),
      Int.mul_ediv_add_emod (L₂ - L₁) (y : ℤ)]
  have hQle : ((Q + 1 : ℕ) : ℝ) ≤ (L₂ - L₁ + 1 : ℝ) / y + 1 := by
    have hQz : (Q : ℤ) * (y : ℤ) ≤ L₂ - L₁ := by
      have : (Q : ℤ) = (L₂ - L₁) / (y : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
      rw [this, mul_comm]
      linarith [Int.mul_ediv_add_emod (L₂ - L₁) (y : ℤ),
        Int.emod_nonneg (L₂ - L₁) (show (y : ℤ) ≠ 0 by omega)]
    have hQr : (Q : ℝ) * (y : ℝ) ≤ (L₂ : ℝ) - (L₁ : ℝ) := by exact_mod_cast hQz
    have hyr : (0 : ℝ) < y := Nat.cast_pos.mpr hy0
    push_cast
    rw [add_le_add_iff_right, le_div_iff₀ hyr]; linarith
  calc ‖∑ q ∈ (Finset.Icc L₁ L₂).filter (fun q : ℤ => Int.gcd q y = 1),
          e (((B * invMod y q : ℤ) : ℝ) / y)‖
      ≤ ((Q + 1 : ℕ) : ℝ) * M₁ := hblock Q L₁ L₂ hle hltQ
    _ ≤ ((L₂ - L₁ + 1 : ℝ) / y + 1) * M₁ := mul_le_mul_of_nonneg_right hQle hM₁_nn
    _ = _ := by simp only [M₁]; ring

private lemma abel_sum_Icc_le (L₁ L₂ : ℤ) (f : ℤ → ℂ) (ψ : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hpart : ∀ t ∈ Finset.Icc L₁ L₂, ‖∑ q ∈ Finset.Icc L₁ t, f q‖ ≤ M) :
    ‖∑ q ∈ Finset.Icc L₁ L₂, f q * e (ψ q)‖ ≤
      M * (1 + 2 * Real.pi * ∑ q ∈ Finset.Ico L₁ L₂, |ψ (q + 1) - ψ q|) := by
  by_cases hle : L₁ ≤ L₂
  · set N : ℕ := (L₂ - L₁).toNat
    have hL₂ : L₂ = L₁ + N := by
      have : (N : ℤ) = L₂ - L₁ := Int.toNat_of_nonneg (by omega)
      omega
    rw [hL₂] at hpart ⊢
    clear hL₂ hle
    let S : ℕ → ℂ := fun k => ∑ q ∈ Finset.Icc L₁ (L₁ + k), f q
    have hid : ∀ n : ℕ, ∑ q ∈ Finset.Icc L₁ (L₁ + n), f q * e (ψ q) =
        S n * e (ψ (L₁ + n)) +
          ∑ k ∈ Finset.range n, S k * (e (ψ (L₁ + k)) - e (ψ (L₁ + (k + 1 : ℕ)))) := by
      intro n
      induction n with
      | zero => simp [S]
      | succ m ih =>
        have hIcc : Finset.Icc L₁ (L₁ + ((m + 1 : ℕ) : ℤ)) =
            insert (L₁ + ((m + 1 : ℕ) : ℤ)) (Finset.Icc L₁ (L₁ + m)) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : L₁ + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc L₁ (L₁ + m) := by simp
        rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ]
        have hSm : S (m + 1) = f (L₁ + ((m + 1 : ℕ) : ℤ)) + S m := by
          simp only [S, hIcc, Finset.sum_insert hnot]
        rw [hSm]; ring
    rw [hid N]
    have hSN : ‖S N * e (ψ (L₁ + N))‖ ≤ M := by
      rw [norm_mul, norm_e, mul_one]
      exact hpart (L₁ + N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hSk : ∀ k ∈ Finset.range N,
        ‖S k * (e (ψ (L₁ + k)) - e (ψ (L₁ + (k + 1 : ℕ))))‖ ≤
          M * (2 * Real.pi * |ψ (L₁ + (k + 1 : ℕ)) - ψ (L₁ + k)|) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [norm_mul]
      refine mul_le_mul (hpart (L₁ + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ?_
        (norm_nonneg _) hM
      rw [abs_sub_comm]
      exact norm_e_sub_le _ _
    have hbij : ∑ k ∈ Finset.range N, |ψ (L₁ + (k + 1 : ℕ)) - ψ (L₁ + k)| =
        ∑ q ∈ Finset.Ico L₁ (L₁ + N), |ψ (q + 1) - ψ q| := by
      refine Finset.sum_bij (fun (k : ℕ) _ => L₁ + k)
        (fun k hk => by rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun q hq => ⟨(q - L₁).toNat, by
          have := Finset.mem_Ico.mp hq; rw [Finset.mem_range]; omega,
          by have := Finset.mem_Ico.mp hq; omega⟩)
        (fun k _ => by push_cast; ring_nf)
    calc ‖S N * e (ψ (L₁ + N)) + ∑ k ∈ Finset.range N, S k * (e (ψ (L₁ + k)) - e (ψ (L₁ + (k + 1 : ℕ))))‖
        ≤ M + ∑ k ∈ Finset.range N, M * (2 * Real.pi * |ψ (L₁ + (k + 1 : ℕ)) - ψ (L₁ + k)|) :=
          (norm_add_le _ _).trans (add_le_add hSN ((norm_sum_le _ _).trans (Finset.sum_le_sum hSk)))
      _ = M * (1 + 2 * Real.pi * ∑ q ∈ Finset.Ico L₁ (L₁ + N), |ψ (q + 1) - ψ q|) := by
          rw [← hbij, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty, norm_zero]
    exact mul_nonneg hM (add_nonneg zero_le_one
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

section
open scoped ArithmeticFunction.Moebius

/-! ### Section 2: Divisor bound, squarefree harmonic sum, and Selberg sieve -/

private lemma divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 2
  set K : ℝ := 1 / (ε * Real.log 2)
  have hK1 : 1 ≤ K := by
    rw [one_le_div (mul_pos hε (Real.log_pos one_lt_two))]
    nlinarith [Real.log_two_lt_d9]
  refine ⟨K ^ P, one_le_pow₀ hK1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0]; push_cast; rfl
  have hnrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have := Nat.prod_factorization_pow_eq_self hn0
      conv_lhs => rw [← this]
      simp [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [hfac]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  rw [hcard, hnrpow]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤ (if p < P then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    set k : ℕ := n.factorization p
    have hpow : ((p : ℝ) ^ k) ^ ε = ((p : ℝ) ^ ε) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hpow]
    split_ifs with hlt
    · have hp2 : (2 : ℝ) ^ (ε * k) ≤ ((p : ℝ) ^ ε) ^ k := by
        rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow zero_le_two (by exact_mod_cast hpp.two_le) hε.le) k
      have hexp : ε * Real.log 2 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (ε * k) * 1 := by
        -- 1 + ε * log 2 * k ≤ exp(ε * log 2 * k) = 2^(ε * k), and ε * log 2 ≤ 1
        have h1 : 1 + ε * Real.log 2 * (k : ℝ) ≤ (2 : ℝ) ^ (ε * (k : ℝ)) := by
          rw [Real.rpow_def_of_pos two_pos]
          have := Real.add_one_le_exp (Real.log 2 * (ε * (k : ℝ)))
          linarith
        have h2 : ε * Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
        linarith
      have hpos : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos one_lt_two)
      calc (k : ℝ) + 1 = K * (ε * Real.log 2 * ((k : ℝ) + 1)) := by simp [K]; field_simp
        _ ≤ K * (2 : ℝ) ^ (ε * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ K * ((p : ℝ) ^ ε) ^ k := mul_le_mul_of_nonneg_left hp2 (by positivity)
    · rw [one_mul]
      have hpge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have : ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hpε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hpge hε.le
      calc (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; exact le_rfl
        _ ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self)
        _ = (2 : ℝ) ^ k := by push_cast; rfl
        _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ zero_le_two hpε k
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hterm
    _ = (∏ p ∈ n.primeFactors, (if p < P then K else 1)) *
        ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := Finset.prod_mul_distrib
    _ ≤ K ^ P * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        refine pow_le_pow_right₀ hK1 ?_
        calc (n.primeFactors.filter (· < P)).card
            ≤ (Finset.range P).card := Finset.card_le_card fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          _ = P := Finset.card_range P

private lemma sum_gcd_rpow_quarter_le (y A : ℕ) (hy : 1 ≤ y) :
    ∑ a ∈ Finset.Icc 1 A, (Nat.gcd a y : ℝ) ^ ((1 : ℝ) / 4) ≤
      (A : ℝ) * (y.divisors.card : ℝ) := by
  have hterm : ∀ a ∈ Finset.Icc 1 A,
      (Nat.gcd a y : ℝ) ^ ((1 : ℝ) / 4) ≤
        ∑ d ∈ y.divisors, if d ∣ a then (d : ℝ) ^ ((1 : ℝ) / 4) else 0 := by
    intro a _
    have hmem : Nat.gcd a y ∈ y.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a y, by omega⟩
    calc (Nat.gcd a y : ℝ) ^ ((1 : ℝ) / 4)
        = if Nat.gcd a y ∣ a then (Nat.gcd a y : ℝ) ^ ((1 : ℝ) / 4) else 0 := by
          rw [if_pos (Nat.gcd_dvd_left a y)]
      _ ≤ ∑ d ∈ y.divisors, if d ∣ a then (d : ℝ) ^ ((1 : ℝ) / 4) else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ a then (d : ℝ) ^ ((1 : ℝ) / 4) else 0)
            (fun d _ => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg d) _; exact le_rfl) hmem
  calc ∑ a ∈ Finset.Icc 1 A, (Nat.gcd a y : ℝ) ^ ((1 : ℝ) / 4)
      ≤ ∑ a ∈ Finset.Icc 1 A, ∑ d ∈ y.divisors, if d ∣ a then (d : ℝ) ^ ((1 : ℝ) / 4) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ y.divisors, ((Finset.Icc 1 A).filter (d ∣ ·)).card * (d : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [Finset.sum_ite]
    _ ≤ ∑ d ∈ y.divisors, (A : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hcnt : ((Finset.Icc 1 A).filter (d ∣ ·)).card ≤ A / d := by
          calc ((Finset.Icc 1 A).filter (d ∣ ·)).card
              ≤ (Finset.Icc 1 (A / d)).card := by
                refine Finset.card_le_card_of_injOn (fun a => a / d) ?_ ?_
                · intro a ha
                  rcases Finset.mem_filter.mp ha with ⟨haI, hda⟩
                  rcases Finset.mem_Icc.mp haI with ⟨ha1, haA⟩
                  rcases hda with ⟨k, rfl⟩
                  have hk1 : 1 ≤ k := by nlinarith
                  have hkA : k ≤ A / d := (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)
                  simp [Nat.mul_div_cancel_left k hdpos, hk1, hkA]
                · intro a₁ ha₁ a₂ ha₂ heq
                  dsimp at heq
                  have h1 := (Finset.mem_filter.mp ha₁).2
                  have h2 := (Finset.mem_filter.mp ha₂).2
                  rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
            _ = A / d := by simp
        have hcnt_r : (((Finset.Icc 1 A).filter (d ∣ ·)).card : ℝ) ≤ (A : ℝ) / d := by
          calc (((Finset.Icc 1 A).filter (d ∣ ·)).card : ℝ)
              ≤ ((A / d : ℕ) : ℝ) := Nat.cast_le.mpr hcnt
            _ ≤ (A : ℝ) / d := Nat.cast_div_le
        have hdr : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) := by
          calc (d : ℝ) ^ ((1 : ℝ) / 4) ≤ (d : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hdpos) (by norm_num)
            _ = (d : ℝ) := Real.rpow_one _
        calc (((Finset.Icc 1 A).filter (d ∣ ·)).card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4)
            ≤ ((A : ℝ) / d) * (d : ℝ) :=
              mul_le_mul hcnt_r hdr (by positivity) (by positivity)
          _ = (A : ℝ) := div_mul_cancel₀ _ (by positivity)
    _ = (A : ℝ) * (y.divisors.card : ℝ) := by simp [mul_comm]

private lemma harmonic_ge_log (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
  have hstrong : ∀ k : ℕ, 1 ≤ k → Real.log ((k : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / n := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ihj =>
      rcases eq_or_ne j 0 with rfl | hj
      · norm_num [Finset.Icc_self]; linarith [Real.log_two_lt_d9]
      · have hj1 : 1 ≤ j := by omega
        rw [Finset.sum_Icc_succ_top (by omega)]
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j : ℝ) + 2) / ((j : ℝ) + 1) by positivity)
        have h2 : ((j : ℝ) + 2) / ((j : ℝ) + 1) - 1 = 1 / ((j : ℝ) + 1) := by field_simp; ring
        rw [Real.log_div (by positivity) (by positivity), h2] at h1
        have h3 := ihj hj1
        have h4 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
        rw [h4]; push_cast; linarith
  exact (Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)).trans (hstrong N hN)

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hlog : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) by positivity)
        rw [Real.log_div (by positivity) (by positivity)] at h1
        have h2 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
        linarith
      have := ih hm1; push_cast at *; linarith

private lemma sum_inv_sq_Icc_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases lt_or_ge K 2 with hK | hK
  · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · rcases eq_or_lt_of_le hK with rfl | hK2
    · norm_num [Finset.Icc_self]
    · have hsplit : ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) ^ 2 =
          1 / 4 + ∑ k ∈ Finset.Icc 3 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
        have : Finset.Icc 2 K = insert 2 (Finset.Icc 3 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp)]; norm_num
      rw [hsplit]
      have htele : ∀ M : ℕ, 3 ≤ M →
          ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 2 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ j ih =>
          rcases eq_or_lt_of_le hM with h3 | hj
          · have : j = 2 := by omega
            subst this; norm_num [Finset.Icc_self]
          · rw [Finset.sum_Icc_succ_top (by omega)]
            have hj3 : 3 ≤ j := by omega
            have hstep : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
              have hjpos : (0 : ℝ) < j := by positivity
              rw [div_sub_div _ _ hjpos.ne' (by positivity),
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have := ih hj3; push_cast at *; linarith
      have := htele K (by omega)
      have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
      linarith

private lemma card_sqfree_dyadic_ge (Y : ℕ) (hY : 128 ≤ Y) :
    (Y : ℝ) / 8 ≤ (((Finset.Ico Y (2 * Y)).filter Squarefree).card : ℝ) := by
  set K := Nat.sqrt (2 * Y)
  have hbad_sub : (Finset.Ico Y (2 * Y)).filter (fun n => ¬ Squarefree n) ⊆
      (Finset.Icc 2 K).biUnion (fun k => (Finset.Ico Y (2 * Y)).filter (fun n => k * k ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hns⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    rcases hns with ⟨p, hpp, hpd⟩
    refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr ⟨hnI, hpd⟩⟩
    refine Finset.mem_Icc.mpr ⟨hpp.two_le, Nat.le_sqrt.mpr ?_⟩
    exact (Nat.le_of_dvd (by have := (Finset.mem_Ico.mp hnI).1; omega) hpd).trans
      (Finset.mem_Ico.mp hnI).2.le
  have hmult : ∀ k ∈ Finset.Icc 2 K,
      (((Finset.Ico Y (2 * Y)).filter (fun n => k * k ∣ n)).card : ℝ) ≤
        (Y : ℝ) / (k : ℝ) ^ 2 + 1 := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    set d := k * k
    have hd : 0 < d := by positivity
    set S := (Finset.Ico Y (2 * Y)).filter (fun n => d ∣ n)
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; simp; positivity
    · let a := S.min' hne
      let b := S.max' hne
      have ha : a ∈ S := Finset.min'_mem S hne
      have hb : b ∈ S := Finset.max'_mem S hne
      rcases (Finset.mem_filter.mp ha).2 with ⟨qa, hqa⟩
      rcases (Finset.mem_filter.mp hb).2 with ⟨qb, hqb⟩
      have hcard : S.card ≤ qb - qa + 1 := by
        calc S.card ≤ (Finset.Icc qa qb).card := by
              refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
              · intro n hn
                have hmin : a ≤ n := Finset.min'_le S n hn
                have hmax : n ≤ b := Finset.le_max' S n hn
                rcases (Finset.mem_filter.mp hn).2 with ⟨q, rfl⟩
                dsimp; rw [Nat.mul_div_cancel_left q hd]
                exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
              · intro n₁ hn₁ n₂ hn₂ heq
                dsimp at heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
                  ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
          _ = qb - qa + 1 := by
              have : qa ≤ qb := by
                have : a ≤ b := Finset.min'_le S b hb; nlinarith
              simp; omega
      have hdiff : d * (qb - qa) ≤ Y := by
        have haY := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
        have hbY := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
        have : qa ≤ qb := by have := Finset.min'_le S b hb; nlinarith
        rw [Nat.mul_sub_left_distrib]; omega
      have hdiff_r : ((qb - qa : ℕ) : ℝ) ≤ (Y : ℝ) / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : ((d * (qb - qa) : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hdiff
        push_cast [d] at this; nlinarith
      calc (S.card : ℝ) ≤ ((qb - qa + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
        _ = ((qb - qa : ℕ) : ℝ) + 1 := by push_cast; rfl
        _ ≤ (Y : ℝ) / (k : ℝ) ^ 2 + 1 := by linarith
  have hbad_r : (((Finset.Ico Y (2 * Y)).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      (3 / 4) * (Y : ℝ) + (K : ℝ) := by
    calc (((Finset.Ico Y (2 * Y)).filter (fun n => ¬ Squarefree n)).card : ℝ)
        ≤ ((Finset.Icc 2 K).sum fun k => (((Finset.Ico Y (2 * Y)).filter (fun n => k * k ∣ n)).card : ℝ)) := by
          exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 2 K, ((Y : ℝ) / (k : ℝ) ^ 2 + 1) := Finset.sum_le_sum hmult
      _ = (Y : ℝ) * (∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (k : ℝ) ^ 2) + ((Finset.Icc 2 K).card : ℝ) := by
          simp [div_eq_mul_inv, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (3 / 4) * (Y : ℝ) + (K : ℝ) := by
          have h1 := sum_inv_sq_Icc_le K
          have h2 : ((Finset.Icc 2 K).card : ℝ) ≤ K := by
            have : (Finset.Icc 2 K).card ≤ K := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
          nlinarith
  have htot : ((Finset.Ico Y (2 * Y)).filter Squarefree).card +
      ((Finset.Ico Y (2 * Y)).filter (fun n => ¬ Squarefree n)).card = Y := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.Ico Y (2 * Y)) Squarefree
    simp only [Nat.card_Ico] at this; omega
  have htot_r : (((Finset.Ico Y (2 * Y)).filter Squarefree).card : ℝ) +
      (((Finset.Ico Y (2 * Y)).filter (fun n => ¬ Squarefree n)).card : ℝ) = (Y : ℝ) := by
    exact_mod_cast htot
  have hKsq : (K : ℝ) ^ 2 ≤ 2 * (Y : ℝ) := by
    have : K * K ≤ 2 * Y := Nat.sqrt_le (2 * Y)
    have hr : (K : ℝ) * (K : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast this
    nlinarith
  have hKle : (K : ℝ) ≤ (Y : ℝ) / 8 := by
    have hYr : (128 : ℝ) ≤ Y := by exact_mod_cast hY
    have : (K : ℝ) ^ 2 ≤ ((Y : ℝ) / 8) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ K by positivity]
  linarith

private lemma sum_sqfree_inv_ge (m M : ℕ) (hm : 128 ≤ m) (hM : 4 * m ≤ M) :
    (1 / 32 : ℝ) * Real.log ((M : ℝ) / m) ≤
      ∑ b ∈ (Finset.Icc m M).filter Squarefree, (1 : ℝ) / b := by
  set J : ℕ := Nat.log 2 (M / m)
  have hMm4 : 4 ≤ M / m := (Nat.le_div_iff_mul_le (by omega)).mpr hM
  have hJ1 : 1 ≤ J := Nat.le_log_of_pow_le one_lt_two (by omega)
  have h2J : 2 ^ J * m ≤ M :=
    (Nat.mul_le_mul_right m (Nat.pow_log_le_self 2 (by omega))).trans (Nat.div_mul_le_self M m)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
      (fun j => (Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)).filter Squarefree) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have : 2 ^ (j₁ + 1) * m ≤ 2 ^ j₂ * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · exact hne rfl
    · have : 2 ^ (j₂ + 1) * m ≤ 2 ^ j₁ * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  have hsub : (Finset.range J).biUnion
      (fun j => (Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)).filter Squarefree) ⊆
      (Finset.Icc m M).filter Squarefree := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases Finset.mem_filter.mp hxj with ⟨hxI, hxs⟩
    rcases Finset.mem_Ico.mp hxI with ⟨hlo, hhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hxs⟩
    · have : 1 * m ≤ 2 ^ j * m := Nat.mul_le_mul_right m (Nat.one_le_two_pow)
      omega
    · have : 2 ^ (j + 1) * m ≤ 2 ^ J * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  have hblock : ∀ j ∈ Finset.range J,
      (1 / 16 : ℝ) ≤ ∑ b ∈ (Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)).filter Squarefree, (1 : ℝ) / b := by
    intro j _
    set Y := 2 ^ j * m
    have hY : 128 ≤ Y := by
      have : 1 * m ≤ 2 ^ j * m := Nat.mul_le_mul_right m Nat.one_le_two_pow; omega
    have h2Y : 2 ^ (j + 1) * m = 2 * Y := by simp [Y, pow_succ]; ring
    rw [h2Y]
    have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
    calc (1 / 16 : ℝ) = ((Y : ℝ) / 8) * (1 / (2 * (Y : ℝ))) := by field_simp; ring
      _ ≤ (((Finset.Ico Y (2 * Y)).filter Squarefree).card : ℝ) * (1 / (2 * (Y : ℝ))) :=
          mul_le_mul_of_nonneg_right (card_sqfree_dyadic_ge Y hY) (by positivity)
      _ = ∑ _b ∈ (Finset.Ico Y (2 * Y)).filter Squarefree, (1 / (2 * (Y : ℝ))) := by simp
      _ ≤ ∑ b ∈ (Finset.Ico Y (2 * Y)).filter Squarefree, (1 : ℝ) / b := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbI := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
          have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
          exact one_div_le_one_div_of_le hbpos
            (by exact_mod_cast hbI.2.le)
  have hsum : (J : ℝ) / 16 ≤ ∑ b ∈ (Finset.Icc m M).filter Squarefree, (1 : ℝ) / b := by
    calc (J : ℝ) / 16 = ∑ _j ∈ Finset.range J, (1 / 16 : ℝ) := by simp; ring
      _ ≤ ∑ j ∈ Finset.range J, ∑ b ∈ (Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)).filter Squarefree, (1 : ℝ) / b :=
          Finset.sum_le_sum hblock
      _ = ∑ b ∈ (Finset.range J).biUnion (fun j => (Finset.Ico (2 ^ j * m) (2 ^ (j + 1) * m)).filter Squarefree), (1 : ℝ) / b :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ b ∈ (Finset.Icc m M).filter Squarefree, (1 : ℝ) / b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlog : Real.log ((M : ℝ) / m) ≤ 2 * (J : ℝ) := by
    have hlt : M / m < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hMm : (M : ℝ) / m ≤ (2 : ℝ) ^ (J + 1) := by
      have : M < 2 ^ (J + 1) * m := by
        have h1 := Nat.div_add_mod M m
        have h2 : M % m < m := Nat.mod_lt M (by omega)
        have h3 : M / m + 1 ≤ 2 ^ (J + 1) := hlt
        nlinarith
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hmpos]
      exact_mod_cast this.le
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    calc Real.log ((M : ℝ) / m) ≤ Real.log ((2 : ℝ) ^ (J + 1)) :=
          Real.log_le_log (div_pos hMpos hmpos) hMm
      _ = ((J : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 2 * (J : ℝ) := by
          have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
          nlinarith [Real.log_two_lt_d9]
  linarith

/-! ### Selberg sieve -/

private lemma sum_inv_totient_divisors_sqfree : ∀ {d : ℕ}, Squarefree d → 0 < d →
    ∑ s ∈ d.divisors, (1 : ℝ) / (Nat.totient s : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hd0
    by_cases hd1 : d = 1
    · subst hd1; simp
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      set m := d / p
      have hdm : d = p * m := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
      have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hpm =>
        hp.not_isUnit (hd p (hdm ▸ Nat.mul_dvd_mul_left p hpm))
      have hm_sqf : Squarefree m := hd.squarefree_of_dvd ⟨p, by rw [hdm, mul_comm]⟩
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hdm; omega
        · exact hpos
      have hm_lt : m < d := by rw [hdm]; nlinarith [hp.one_lt]
      have hdiv_eq : (p * m).divisors =
          (p.divisors ×ˢ m.divisors).image (fun q => q.1 * q.2) := by
        ext x
        simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
        constructor
        · intro ⟨hx, _⟩
          rcases Nat.dvd_mul.mp hx with ⟨a, b, ha, hb, rfl⟩
          exact ⟨(a, b), ⟨⟨ha, hp.ne_zero⟩, ⟨hb, hm0.ne'⟩⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
          exact ⟨Nat.mul_dvd_mul ha hb, mul_ne_zero hp.ne_zero hm0.ne'⟩
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(p.divisors ×ˢ m.divisors) := by
        intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
        have ha : a₁ = a₂ := by
          have h1 : a₁ = Nat.gcd (a₁ * b₁) p := by
            rw [hcop.symm.coprime_dvd_left h₁.2.1 |>.gcd_mul_right_cancel a₁,
              Nat.gcd_eq_left h₁.1.1]
          have h2 : a₂ = Nat.gcd (a₂ * b₂) p := by
            rw [hcop.symm.coprime_dvd_left h₂.2.1 |>.gcd_mul_right_cancel a₂,
              Nat.gcd_eq_left h₂.1.1]
          dsimp at heq; rw [h1, heq, ← h2]
        have ha0 : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 hp.pos
        dsimp at heq; subst ha
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha0 heq)
      rw [hdm, hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
      have htot_mul : ∀ a ∈ p.divisors, ∀ b ∈ m.divisors,
          (1 : ℝ) / (Nat.totient (a * b) : ℝ) =
            (1 / (Nat.totient a : ℝ)) * (1 / (Nat.totient b : ℝ)) := by
        intro a ha b hb
        have hc : a.Coprime b :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hb)
        rw [Nat.totient_mul hc]; push_cast; ring
      have hsum_eq : ∑ a ∈ p.divisors, ∑ b ∈ m.divisors, (1 : ℝ) / (Nat.totient (a * b) : ℝ) =
          (∑ a ∈ p.divisors, (1 : ℝ) / (Nat.totient a : ℝ)) *
          (∑ b ∈ m.divisors, (1 : ℝ) / (Nat.totient b : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b hb => htot_mul a ha b hb
      rw [hsum_eq, ih m hm_lt hm_sqf hm0, hp.divisors, Finset.sum_pair hp.one_lt.ne,
        Nat.totient_one, Nat.totient_prime hp, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      have hmt : (0 : ℝ) < Nat.totient m := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm0)
      push_cast [Nat.cast_sub hp.one_le]
      field_simp; ring

private lemma selberg_G_ge_log (z : ℕ) (hz : 2 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ k ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient k : ℝ) := by
  -- Map each n ∈ [1, z] to its radical rad(n) = ∏ p ∈ n.primeFactors, p
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ n ∈ Finset.Icc 1 z, rad n ∈ (Finset.Icc 1 z).filter Squarefree := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnz⟩
    have hn0 : n ≠ 0 := by omega
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 0 < rad n := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hle : rad n ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hnz
    have hsqf : Squarefree (rad n) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hpp hpd
      have hmem : p ∈ n.primeFactors := by
        have hpd1 : p ∣ rad n := dvd_trans (dvd_mul_right p p) hpd
        rw [Prime.dvd_finsetProd_iff hpp.prime] at hpd1
        rcases hpd1 with ⟨q, hq, hpq⟩
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq
        rwa [this]
      have hsplit : rad n = p * ∏ q ∈ n.primeFactors.erase p, q :=
        (Finset.mul_prod_erase _ _ hmem).symm
      rw [hsplit] at hpd
      have hpd2 : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
        (Nat.mul_dvd_mul_iff_left hpp.pos).mp hpd
      rw [Prime.dvd_finsetProd_iff hpp.prime] at hpd2
      rcases hpd2 with ⟨q, hq, hpq⟩
      rcases Finset.mem_erase.mp hq with ⟨hqne, hqm⟩
      exact hqne ((Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hqm)).mp hpq).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsqf⟩
  have hfiber : ∀ k ∈ (Finset.Icc 1 z).filter Squarefree,
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / n ≤
        1 / (Nat.totient k : ℝ) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hks⟩
    have hk0 : 0 < k := (Finset.mem_Icc.mp hkI).1
    have hkrad : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hks
    have hktot : (Nat.totient k : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
      have : ∀ {m : ℕ}, Squarefree m → 0 < m →
          (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hms hm0
          by_cases hm1 : m = 1
          · subst hm1; simp
          · set p := m.minFac
            have hp : p.Prime := Nat.minFac_prime hm1
            set r := m / p
            have hmr : m = p * r := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
            have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr fun hpr =>
              hp.not_isUnit (hms p (hmr ▸ Nat.mul_dvd_mul_left p hpr))
            have hrs : Squarefree r := hms.squarefree_of_dvd ⟨p, by rw [hmr, mul_comm]⟩
            have hr0 : 0 < r := by
              rcases Nat.eq_zero_or_pos r with h0 | hpos
              · rw [h0, mul_zero] at hmr; omega
              · exact hpos
            have hpf : (p * r).primeFactors = insert p r.primeFactors := by
              rw [Nat.primeFactors_mul hp.ne_zero hr0.ne', hp.primeFactors, Finset.singleton_union]
            have hnotin : p ∉ r.primeFactors := fun h =>
              (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
            rw [hmr, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
              ih r (by rw [hmr]; nlinarith [hp.one_lt]) hrs hr0, hpf,
              Finset.prod_insert hnotin, Nat.cast_sub hp.one_le, Nat.cast_one]
      exact this hks hk0
    -- Embed {n ∈ [1, z] : rad n = k} into (k.primeFactors → Icc 1 z) via e_p = n.factorization p
    let F : Finset (k.primeFactors → ℕ) :=
      Fintype.piFinset (fun _ : k.primeFactors => Finset.Icc 1 z)
    have hmap : ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / n ≤
        ∑ f ∈ F, ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) := by
      let g : ℕ → (k.primeFactors → ℕ) := fun n p => n.factorization p.1
      have hg_mem : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), g n ∈ F := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hnrad⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnz⟩
        have hpf : n.primeFactors = k.primeFactors := by
          have : (rad n).primeFactors = n.primeFactors := by
            ext p
            simp only [Nat.mem_primeFactors, ne_eq, rad]
            constructor
            · intro ⟨hpp, hpd, _⟩
              rw [Prime.dvd_finsetProd_iff hpp.prime] at hpd
              rcases hpd with ⟨q, hq, hpq⟩
              have : p = q := (Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hq)).mp hpq
              subst this; exact Nat.mem_primeFactors.mp hq
            · intro ⟨hpp, hpd, hn0⟩
              refine ⟨hpp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn0⟩), ?_⟩
              exact (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
          rw [← this, hnrad]
        refine Fintype.mem_piFinset.mpr fun ⟨p, hp⟩ => Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · rw [← hpf] at hp
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        · have hpp := Nat.prime_of_mem_primeFactors hp
          have hle1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
          have hle2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
            Nat.pow_le_pow_left hpp.two_le _
          have hle3 : p ^ (n.factorization p) ≤ n :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
          change n.factorization p ≤ z; omega
      have hg_inj : Set.InjOn g ↑((Finset.Icc 1 z).filter (fun n => rad n = k)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have hpf_eq : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k),
            n.primeFactors = k.primeFactors := by
          intro n hn
          rw [← (Finset.mem_filter.mp hn).2]
          symm
          ext p; simp only [Nat.mem_primeFactors, rad]
          constructor
          · intro ⟨hpp, hpd, _⟩
            rw [Prime.dvd_finsetProd_iff hpp.prime] at hpd
            rcases hpd with ⟨q, hq, hpq⟩
            rw [(Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hq)).mp hpq]
            exact Nat.mem_primeFactors.mp hq
          · intro ⟨hpp, hpd, hn0⟩
            exact ⟨hpp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn0⟩),
              (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'⟩
        have h10 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
        have h20 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
        rw [← Nat.prod_factorization_pow_eq_self h10, ← Nat.prod_factorization_pow_eq_self h20]
        simp only [Finsupp.prod, Nat.support_factorization, hpf_eq n₁ hn₁, hpf_eq n₂ hn₂]
        rw [← Finset.prod_attach, ← Finset.prod_attach (s := k.primeFactors)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have := congrFun heq p
        dsimp [g] at this; rw [this]
      have hg_val : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k),
          (1 : ℝ) / n = ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (g n p) := by
        intro n hn
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
        have hpf : n.primeFactors = k.primeFactors := by
          rw [← (Finset.mem_filter.mp hn).2]
          symm
          ext p; simp only [Nat.mem_primeFactors, rad]
          constructor
          · intro ⟨hpp, hpd, _⟩
            rw [Prime.dvd_finsetProd_iff hpp.prime] at hpd
            rcases hpd with ⟨q, hq, hpq⟩
            rw [(Nat.prime_dvd_prime_iff_eq hpp (Nat.prime_of_mem_primeFactors hq)).mp hpq]
            exact Nat.mem_primeFactors.mp hq
          · intro ⟨hpp, hpd, hn0'⟩
            exact ⟨hpp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn0'⟩),
              (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'⟩
        have hfac : (n : ℝ) = ∏ p ∈ k.primeFactors.attach, (p.1 : ℝ) ^ (g n p) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          simp only [Finsupp.prod, Nat.support_factorization, hpf, Nat.cast_prod, Nat.cast_pow, g]
          exact (Finset.prod_attach k.primeFactors (fun p => (p : ℝ) ^ (n.factorization p))).symm
        rw [hfac, Finset.prod_div_distrib, Finset.prod_const_one]
      calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / n
          = ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k),
              ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (g n p) :=
            Finset.sum_congr rfl hg_val
        _ = ∑ f ∈ ((Finset.Icc 1 z).filter (fun n => rad n = k)).image g,
              ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) :=
            (Finset.sum_image (f := fun f : k.primeFactors → ℕ =>
              ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p)) hg_inj).symm
        _ ≤ ∑ f ∈ F, ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hg_mem)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hprod_sum : ∑ f ∈ F, ∏ p ∈ k.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f p) =
        ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e := by
      have h1 : ∑ f ∈ F, ∏ p : k.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (f p) =
          ∏ p : k.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p.1 : ℝ) ^ e :=
        (Finset.prod_univ_sum (t := fun _ : k.primeFactors => Finset.Icc 1 z)
          (f := fun (p : k.primeFactors) (e : ℕ) => (1 : ℝ) / (p.1 : ℝ) ^ e)).symm
      have h2 : ∏ p : k.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p.1 : ℝ) ^ e =
          ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e :=
        Finset.prod_coe_sort k.primeFactors (fun p => ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e)
      exact h1.trans h2
    have hgeom : ∀ p ∈ k.primeFactors,
        ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e ≤ 1 / ((p : ℝ) - 1) := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hbij : ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e =
          (1 / (p : ℝ)) * ∑ j ∈ Finset.range z, ((1 : ℝ) / p) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - 1)
          (fun e he => by have := Finset.mem_Icc.mp he; simp; omega)
          (fun e₁ he₁ e₂ he₂ h => by
            have := Finset.mem_Icc.mp he₁; have := Finset.mem_Icc.mp he₂; omega)
          (fun j hj => ⟨j + 1, by simp at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun e he => by
            have he1 := (Finset.mem_Icc.mp he).1
            have heq : e = (e - 1) + 1 := by omega
            conv_lhs => rw [heq, pow_succ']
            rw [one_div_pow]; field_simp)
      rw [hbij, geom_sum_eq (show (1 : ℝ) / p ≠ 1 by rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith)]
      have hnum : ((1 : ℝ) / p) ^ z - 1 ≤ 0 := by
        have : ((1 : ℝ) / p) ^ z ≤ 1 := pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
        linarith
      have hden : (1 : ℝ) / p - 1 = -(((p : ℝ) - 1) / p) := by field_simp; ring
      have hle : (((1 : ℝ) / p) ^ z - 1) / ((1 : ℝ) / p - 1) ≤ 1 / (((p : ℝ) - 1) / p) := by
        rw [hden, div_neg, ← neg_div]
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ ((1 : ℝ) / p) ^ z := by positivity
        linarith
      calc (1 / (p : ℝ)) * ((((1 : ℝ) / p) ^ z - 1) / ((1 : ℝ) / p - 1))
          ≤ (1 / (p : ℝ)) * (1 / (((p : ℝ) - 1) / p)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / ((p : ℝ) - 1) := by field_simp
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / n
        ≤ ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.Icc 1 z, (1 : ℝ) / (p : ℝ) ^ e := hmap.trans_eq hprod_sum
      _ ≤ ∏ p ∈ k.primeFactors, (1 / ((p : ℝ) - 1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hgeom
      _ = 1 / (Nat.totient k : ℝ) := by
          rw [hktot, Finset.prod_div_distrib, Finset.prod_const_one]
  calc Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / n := harmonic_ge_log z (by omega)
    _ = ∑ k ∈ (Finset.Icc 1 z).filter Squarefree,
          ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / n :=
        (Finset.sum_fiberwise_of_maps_to hrad_mem _).symm
    _ ≤ ∑ k ∈ (Finset.Icc 1 z).filter Squarefree, (1 : ℝ) / (Nat.totient k : ℝ) :=
        Finset.sum_le_sum hfiber

private lemma selberg_weights (z : ℕ) (hz : 2 ≤ z) :
    ∃ lam : ℕ → ℝ,
      lam 1 = 1 ∧
      (∀ d ∈ Finset.Icc 1 z, |lam d| ≤ 1) ∧
      (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) ≤ 1 / Real.log (z : ℝ) := by
  let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  let G : ℝ := ∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)
  have hGlog : Real.log (z : ℝ) ≤ G := selberg_G_ge_log z hz
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hGpos : 0 < G := lt_of_lt_of_le hlog_pos hGlog
  let lam : ℕ → ℝ := fun d =>
    if d ∈ S then
      ((μ d : ℤ) : ℝ) * (d : ℝ) / (G * (Nat.totient d : ℝ)) *
        ∑ r ∈ S.filter (fun r => r ≤ z / d ∧ r.Coprime d), (1 : ℝ) / (Nat.totient r : ℝ)
    else 0
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one⟩
  refine ⟨lam, ?_, ?_, ?_⟩
  · -- lam 1 = 1
    simp only [lam, if_pos h1S, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one,
      mul_one, Nat.totient_one, Nat.div_one]
    have hflt : S.filter (fun r => r ≤ z ∧ r.Coprime 1) = S :=
      Finset.filter_true_of_mem fun r hr =>
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2, Nat.coprime_one_right r⟩
    rw [hflt]
    exact one_div_mul_cancel hGpos.ne'
  · -- |lam d| ≤ 1
    intro d _
    by_cases hd : d ∈ S
    · simp only [lam, if_pos hd]
      rcases Finset.mem_filter.mp hd with ⟨hdI, hds⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdz⟩
      have hmu : |((μ d : ℤ) : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hds]
        push_cast; simp [abs_pow]
      let R := S.filter (fun r => r ≤ z / d ∧ r.Coprime d)
      have hsum_nn : 0 ≤ ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
        abs_of_pos (show (0 : ℝ) < d by positivity),
        abs_of_pos (mul_pos hGpos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))),
        abs_of_nonneg hsum_nn, div_mul_eq_mul_div,
        div_le_one (mul_pos hGpos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)))]
      -- Show (d / φ(d)) * ∑_{r ∈ R} 1/φ(r) ≤ G
      suffices hle : ((d : ℝ) / (Nat.totient d : ℝ)) * (∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ)) ≤ G by
        have hdt : (0 : ℝ) < Nat.totient d := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
        rw [div_mul_eq_mul_div, div_le_iff₀ hdt] at hle
        linarith
      rw [← sum_inv_totient_divisors_sqfree hds hd1, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have htot_eq : ∀ q ∈ d.divisors ×ˢ R,
          ((1 : ℝ) / (Nat.totient q.1 : ℝ)) * (1 / (Nat.totient q.2 : ℝ)) =
            1 / (Nat.totient (q.1 * q.2) : ℝ) := by
        intro ⟨s, r⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hs, hr⟩
        have hcop : s.Coprime r :=
          ((Finset.mem_filter.mp hr).2.2.coprime_dvd_right (Nat.dvd_of_mem_divisors hs)).symm
        rw [Nat.totient_mul hcop]; push_cast; ring
      have hmaps : ∀ q ∈ d.divisors ×ˢ R, q.1 * q.2 ∈ S := by
        intro ⟨s, r⟩ hq
        rcases Finset.mem_product.mp hq with ⟨hs, hr⟩
        rcases Finset.mem_filter.mp hr with ⟨hrS, hrz, hrc⟩
        rcases Finset.mem_filter.mp hrS with ⟨hrI, hrs⟩
        have hsd : s ∣ d := Nat.dvd_of_mem_divisors hs
        have hcop : s.Coprime r := (hrc.coprime_dvd_right hsd).symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mul_pos (Nat.pos_of_mem_divisors hs) (Finset.mem_Icc.mp hrI).1
        · calc s * r ≤ d * (z / d) := Nat.mul_le_mul (Nat.le_of_dvd hd1 hsd) hrz
            _ ≤ z := Nat.mul_div_le z d
        · exact (Nat.squarefree_mul hcop).mpr ⟨hds.squarefree_of_dvd hsd, hrs⟩
      have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(d.divisors ×ˢ R) := by
        intro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
        rcases Finset.mem_product.mp h₁ with ⟨hs₁, hr₁⟩
        rcases Finset.mem_product.mp h₂ with ⟨hs₂, hr₂⟩
        dsimp at heq
        have heqs : s₁ = s₂ := by
          have h1 : s₁ = Nat.gcd (s₁ * r₁) d := by
            rw [(Finset.mem_filter.mp hr₁).2.2.gcd_mul_right_cancel s₁,
              Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hs₁)]
          have h2 : s₂ = Nat.gcd (s₂ * r₂) d := by
            rw [(Finset.mem_filter.mp hr₂).2.2.gcd_mul_right_cancel s₂,
              Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hs₂)]
          rw [h1, heq, ← h2]
        subst heqs
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hs₁) heq)
      calc ∑ q ∈ d.divisors ×ˢ R, ((1 : ℝ) / (Nat.totient q.1 : ℝ)) * (1 / (Nat.totient q.2 : ℝ))
          = ∑ q ∈ d.divisors ×ˢ R, (1 : ℝ) / (Nat.totient (q.1 * q.2) : ℝ) :=
            Finset.sum_congr rfl htot_eq
        _ = ∑ k ∈ (d.divisors ×ˢ R).image (fun q => q.1 * q.2), (1 : ℝ) / (Nat.totient k : ℝ) :=
            (Finset.sum_image (f := fun k => (1 : ℝ) / (Nat.totient k : ℝ)) hinj).symm
        _ ≤ G := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
    · simp [lam, if_neg hd]
  · -- Quadratic form = 1 / G ≤ 1 / log z
    have hrestrict : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
      have h2 : ∀ d₁, ∑ d₂ ∈ Finset.Icc 1 z, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := fun d₁ =>
        (Finset.sum_subset (Finset.filter_subset _ _) fun d₂ _ hd₂ => by
          have h0 : lam d₂ = 0 := if_neg hd₂; simp [h0]).symm
      simp_rw [h2]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun d₁ _ hd₁ => by
        have h0 : lam d₁ = 0 := if_neg hd₁; simp [h0]).symm
    rw [hrestrict]
    -- Diagonalize via 1/lcm(d1, d2) = gcd(d1, d2)/(d1*d2) = (1/(d1*d2)) * ∑_{k ∈ S, k | d1, k | d2} φ(k)
    have hlcm : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
          ∑ k ∈ S, if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have h1pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
      have h2pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
      have hgdl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hlcm_pos : (0 : ℝ) < Nat.lcm d₁ d₂ :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1pos.ne' h2pos.ne'))
      have hgcd_eq : (Nat.gcd d₁ d₂ : ℝ) = ∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ) := by
        exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
      have hdiv_S : S.filter (fun k => k ∣ d₁ ∧ k ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d₂ h1pos).ne'⟩
        · rintro ⟨⟨h1, h2⟩, _⟩
          have hd1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h1 h1pos, (Nat.le_of_dvd h1pos h1).trans hd1I.2⟩,
            (Finset.mem_filter.mp hd₁).2.squarefree_of_dvd h1⟩, h1, h2⟩
      have hrhs : (∑ k ∈ S, if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0) =
          (Nat.gcd d₁ d₂ : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) := by
        rw [← Finset.sum_filter, hdiv_S, hgcd_eq, Finset.sum_mul, Finset.sum_mul]
      rw [hrhs]
      field_simp
      linear_combination -(lam d₁ * lam d₂ * hgdl)
    have hdiag : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ k ∈ S, (Nat.totient k : ℝ) * (∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ)) ^ 2 := by
      calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ k ∈ S,
              if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0 :=
            Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hlcm d₁ hd₁ d₂ hd₂
        _ = ∑ k ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0 := by
            have hswap : ∀ d₁ ∈ S,
                ∑ d₂ ∈ S, ∑ k ∈ S, (if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0) =
                ∑ k ∈ S, ∑ d₂ ∈ S, (if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / d₁) * (lam d₂ / d₂) else 0) :=
              fun _ _ => Finset.sum_comm
            rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        _ = ∑ k ∈ S, (Nat.totient k : ℝ) * (∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hf : ∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ) =
                ∑ d ∈ S, if k ∣ d then lam d / (d : ℝ) else 0 := Finset.sum_filter _ _
            rw [hf, sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h1 : k ∣ d₁
            · by_cases h2 : k ∣ d₂
              · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
              · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
            · by_cases h2 : k ∣ d₂
              · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
              · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    rw [hdiag]
    -- Compute y_k = ∑_{d ∈ S, k | d} lam d / d = μ(k) / (G * φ(k))
    have hyk : ∀ k ∈ S, ∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ) =
        ((μ k : ℤ) : ℝ) / (G * (Nat.totient k : ℝ)) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, hks⟩
      rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkz⟩
      let Mk := S.filter (fun m => m ≤ z / k ∧ m.Coprime k)
      have hbij1 : ∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ) =
          (((μ k : ℤ) : ℝ) / (G * (Nat.totient k : ℝ))) *
            ∑ m ∈ Mk, (((μ m : ℤ) : ℝ) / (Nat.totient m : ℝ)) *
              ∑ r ∈ S.filter (fun r => r ≤ z / (k * m) ∧ r.Coprime (k * m)),
                (1 : ℝ) / (Nat.totient r : ℝ) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun m _ => k * m) ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmS, hmz, hmc⟩
          rcases Finset.mem_filter.mp hmS with ⟨hmI, hms⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, dvd_mul_right k m⟩
          · exact Nat.mul_pos hk1 (Finset.mem_Icc.mp hmI).1
          · calc k * m ≤ k * (z / k) := Nat.mul_le_mul_left k hmz
              _ ≤ z := Nat.mul_div_le z k
          · exact (Nat.squarefree_mul hmc.symm).mpr ⟨hks, hms⟩
        · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hk1 h
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdS, hkd⟩
          rcases hkd with ⟨m, rfl⟩
          rcases Finset.mem_filter.mp hdS with ⟨hdI, hds⟩
          have hms : Squarefree m := hds.squarefree_of_dvd (dvd_mul_left m k)
          have hmc : m.Coprime k := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            set p := (Nat.gcd m k).minFac
            have hp : p.Prime := Nat.minFac_prime hne
            have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left m k)
            have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right m k)
            exact hp.not_isUnit (hds p (Nat.mul_dvd_mul hpk hpm))
          have hmpos : 0 < m := Nat.pos_of_mul_pos_left (Finset.mem_Icc.mp hdI).1
          have hmz : m ≤ z / k := (Nat.le_div_iff_mul_le hk1).mpr (by linarith [(Finset.mem_Icc.mp hdI).2])
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hmz.trans (Nat.div_le_self z k)⟩, hms⟩, hmz, hmc⟩, rfl⟩
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmS, hmz, hmc⟩
          rcases Finset.mem_filter.mp hmS with ⟨hmI, hms⟩
          have hmpos : 0 < m := (Finset.mem_Icc.mp hmI).1
          have hkmS : k * m ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨mul_pos hk1 hmpos, (Nat.mul_le_mul_left k hmz).trans (Nat.mul_div_le z k)⟩,
             (Nat.squarefree_mul hmc.symm).mpr ⟨hks, hms⟩⟩
          simp only [lam, if_pos hkmS]
          have hmu_mul : μ (k * m) = μ k * μ m :=
            ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
              ArithmeticFunction.isMultiplicative_moebius hmc.symm
          rw [hmu_mul, Nat.totient_mul hmc.symm]
          have hdpos : (0 : ℝ) < (k * m : ℕ) := Nat.cast_pos.mpr (mul_pos hk1 hmpos)
          push_cast; field_simp
      rw [hbij1]
      -- Swap (m, r) to t = m * r ∈ Mk
      suffices hmob : (∑ m ∈ Mk, (((μ m : ℤ) : ℝ) / (Nat.totient m : ℝ)) *
          ∑ r ∈ S.filter (fun r => r ≤ z / (k * m) ∧ r.Coprime (k * m)),
            (1 : ℝ) / (Nat.totient r : ℝ)) = 1 by
        rw [hmob, mul_one]
      have hconv : (∑ m ∈ Mk, (((μ m : ℤ) : ℝ) / (Nat.totient m : ℝ)) *
          ∑ r ∈ S.filter (fun r => r ≤ z / (k * m) ∧ r.Coprime (k * m)),
            (1 : ℝ) / (Nat.totient r : ℝ)) =
          ∑ t ∈ Mk, ((1 : ℝ) / (Nat.totient t : ℝ)) * ∑ m ∈ t.divisors, ((μ m : ℤ) : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨m, r⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨hm, hr⟩
          rcases Finset.mem_filter.mp hm with ⟨hmS, _, hmc⟩
          rcases Finset.mem_filter.mp hr with ⟨hrS, hrz, hrc⟩
          have hm1 : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
          have hr1 : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
          have hmr_cop : m.Coprime r := hrc.coprime_mul_left_right.symm
          have hmr_z : m * r ≤ z / k := (Nat.le_div_iff_mul_le hk1).mpr (by
            have := (Nat.le_div_iff_mul_le (mul_pos hk1 hm1)).mp hrz
            nlinarith)
          have hmrS : m * r ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨mul_pos hm1 hr1, hmr_z.trans (Nat.div_le_self z k)⟩,
             (Nat.squarefree_mul hmr_cop).mpr ⟨(Finset.mem_filter.mp hmS).2, (Finset.mem_filter.mp hrS).2⟩⟩
          exact Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨hmrS, hmr_z, hmc.mul_left hrc.coprime_mul_right_right⟩,
             Nat.mem_divisors.mpr ⟨dvd_mul_right m r, (mul_pos hm1 hr1).ne'⟩⟩
        · rintro ⟨m₁, r₁⟩ h₁ ⟨m₂, r₂⟩ _ heq
          simp only [Sigma.mk.injEq] at heq
          rcases heq with ⟨hprod, hm_eq⟩
          subst hm_eq
          have hm1 : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).1).1).1
          exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hm1 hprod))
        · rintro ⟨t, m⟩ hy
          have ht : t ∈ Mk := (Finset.mem_sigma.mp hy).1
          have hm : m ∈ t.divisors := (Finset.mem_sigma.mp hy).2
          clear hy
          rcases Finset.mem_filter.mp ht with ⟨htS, htz, htc⟩
          rcases Finset.mem_filter.mp htS with ⟨htI, hts⟩
          rcases Nat.dvd_of_mem_divisors hm with ⟨r, rfl⟩
          have hm1 : 0 < m := Nat.pos_of_mul_pos_right (Finset.mem_Icc.mp htI).1
          have hr1 : 0 < r := Nat.pos_of_mul_pos_left (Finset.mem_Icc.mp htI).1
          have hms : Squarefree m := hts.squarefree_of_dvd (dvd_mul_right m r)
          have hrs : Squarefree r := hts.squarefree_of_dvd (dvd_mul_left r m)
          have hmr_cop : m.Coprime r := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            set p := (Nat.gcd m r).minFac
            have hp := Nat.minFac_prime hne
            exact hp.not_isUnit (hts p (Nat.mul_dvd_mul
              (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left m r))
              (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right m r))))
          have hmz : m ≤ z / k := (le_mul_of_one_le_right hm1.le hr1).trans htz
          have hmS : m ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hm1, hmz.trans (Nat.div_le_self z k)⟩, hms⟩
          have hrz : r ≤ z / (k * m) := (Nat.le_div_iff_mul_le (mul_pos hk1 hm1)).mpr (by
            have := (Nat.le_div_iff_mul_le hk1).mp htz; nlinarith)
          have hrS : r ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hr1, hrz.trans (Nat.div_le_self z (k * m))⟩, hrs⟩
          refine ⟨⟨m, r⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hmS, hmz, (Nat.coprime_mul_iff_left.mp htc).1⟩,
            Finset.mem_filter.mpr ⟨hrS, hrz, (Nat.coprime_mul_iff_left.mp htc).2.mul_right hmr_cop.symm⟩⟩, rfl⟩
        · rintro ⟨m, r⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨_, hr⟩
          have hmr_cop : m.Coprime r := (Finset.mem_filter.mp hr).2.2.coprime_mul_left_right.symm
          rw [Nat.totient_mul hmr_cop]; push_cast; ring
      rw [hconv]
      have h1Mk : 1 ∈ Mk := Finset.mem_filter.mpr
        ⟨h1S, (Nat.le_div_iff_mul_le hk1).mpr (by omega), Nat.coprime_one_left k⟩
      have hmob_sum : ∀ t ∈ Mk, ∑ m ∈ t.divisors, ((μ m : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
        intro t _
        have h : (∑ m ∈ t.divisors, μ m : ℤ) = if t = 1 then 1 else 0 := by
          have h1 := congrArg (fun f : ArithmeticFunction ℤ => f t)
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
          exact h1
        have hr := congrArg (fun z : ℤ => (z : ℝ)) h
        push_cast at hr
        split_ifs at hr with ht1 <;> simp [ht1, hr]
      calc ∑ t ∈ Mk, ((1 : ℝ) / (Nat.totient t : ℝ)) * ∑ m ∈ t.divisors, ((μ m : ℤ) : ℝ)
          = ∑ t ∈ Mk, if t = 1 then (1 : ℝ) / (Nat.totient t : ℝ) else 0 :=
            Finset.sum_congr rfl fun t ht => by rw [hmob_sum t ht]; split_ifs <;> ring
        _ = 1 := by simp [h1Mk]
    have hfinal : ∑ k ∈ S, (Nat.totient k : ℝ) * (∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ)) ^ 2 = 1 / G := by
      have hterm : ∀ k ∈ S, (Nat.totient k : ℝ) * (∑ d ∈ S.filter (k ∣ ·), lam d / (d : ℝ)) ^ 2 =
          (1 / G ^ 2) * (1 / (Nat.totient k : ℝ)) := by
        intro k hk
        rw [hyk k hk]
        rcases Finset.mem_filter.mp hk with ⟨hkI, hks⟩
        have hmusq : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by
          have : (μ k : ℤ) ^ 2 = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hks, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact_mod_cast this
        have hkt : (0 : ℝ) < Nat.totient k :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr (Finset.mem_Icc.mp hkI).1)
        rw [div_pow, hmusq]; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      change (1 / G ^ 2) * G = 1 / G
      field_simp
    rw [hfinal]
    exact one_div_le_one_div_of_le hlog_pos hGlog

/-! ### Section 3: Palindromic characterizations -/

private lemma digits_two {b a₀ a₁ : ℕ} (hb : 2 ≤ b) (h0 : a₀ < b) (h1 : 1 ≤ a₁) (h1b : a₁ < b) :
    Nat.digits b (a₀ + b * a₁) = [a₀, a₁] := by
  rw [Nat.digits_add b hb a₀ a₁ h0 (Or.inr (by omega)),
    Nat.digits_of_lt b a₁ (by omega) h1b]

private lemma digits_three {b a₀ a₁ a₂ : ℕ} (hb : 2 ≤ b)
    (h0 : a₀ < b) (h1 : a₁ < b) (h2 : 1 ≤ a₂) (h2b : a₂ < b) :
    Nat.digits b (a₀ + b * (a₁ + b * a₂)) = [a₀, a₁, a₂] := by
  rw [Nat.digits_add b hb a₀ (a₁ + b * a₂) h0 (Or.inr (by nlinarith)),
    digits_two hb h1 h2 h2b]

private lemma prime_of_strictlyNonPalindromic {n : ℕ} (hn : 10 ≤ n)
    (h : StrictlyNonPalindromic n) : n.Prime := by
  by_contra hnp
  set a := n.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha_dvd : a ∣ n := Nat.minFac_dvd n
  rcases ha_dvd with ⟨d, hd⟩
  have ha2 : 2 ≤ a := ha_prime.two_le
  have had : a ≤ d := by
    have : a ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  by_cases hlt : a + 1 < d
  · have hb2 : 2 ≤ d - 1 := by omega
    have hbn : d - 1 ≤ n - 2 := by have : 2 * d ≤ a * d := Nat.mul_le_mul_right d ha2; omega
    apply h (d - 1) hb2 hbn
    unfold IsPalindromeInBase
    have heq : n = a + (d - 1) * a := by
      have : a * d = a + (d - 1) * a := by zify [show 1 ≤ d by omega]; ring
      omega
    rw [heq, digits_two hb2 (by omega) (by omega) (by omega)]; rfl
  · by_cases heq : a = d
    · subst heq
      have ha4 : 4 ≤ a := by nlinarith
      have hb2 : 2 ≤ a - 1 := by omega
      have hbn : a - 1 ≤ n - 2 := by have : 4 * a ≤ a * a := Nat.mul_le_mul_right a ha4; omega
      apply h (a - 1) hb2 hbn
      unfold IsPalindromeInBase
      have hn_eq : n = 1 + (a - 1) * (2 + (a - 1) * 1) := by
        zify [show 1 ≤ a by omega] at hd ⊢; linarith
      rw [hn_eq, digits_three hb2 (by omega) (by omega) le_rfl (by omega)]; rfl
    · have hd_eq : d = a + 1 := by omega
      have heven : 2 ∣ n := by
        rw [hd, hd_eq]
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; exact ⟨k * (k + k + 1), by ring⟩
        · rw [hk]; exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      rcases heven with ⟨m, hm⟩
      have hm5 : 5 ≤ m := by omega
      apply h (m - 1) (by omega) (by omega)
      unfold IsPalindromeInBase
      have hn_eq : n = 2 + (m - 1) * 2 := by omega
      rw [hn_eq, digits_two (by omega) (by omega) (by omega) (by omega)]; rfl

private lemma not_small_emod_of_strictlyNonPalindromic {n b : ℕ}
    (hb2 : 2 ≤ b) (hbn : b ≤ n - 2) (hlo : b ^ 2 + 1 ≤ n) (hhi : n < b ^ 3)
    (h : StrictlyNonPalindromic n) :
    ¬ ((-(b : ℤ) * (n : ℤ)) % ((b ^ 2 + 1 : ℕ) : ℤ) < (b : ℤ)) := by
  intro hlt
  set q : ℕ := b ^ 2 + 1
  have hqpos : (0 : ℤ) < q := by positivity
  set cz : ℤ := (-(b : ℤ) * (n : ℤ)) % (q : ℤ)
  have hcz0 : 0 ≤ cz := Int.emod_nonneg _ hqpos.ne'
  set c : ℕ := cz.toNat
  have hcz : (c : ℤ) = cz := Int.toNat_of_nonneg hcz0
  have hcb : c < b := by omega
  have hqd_b : (q : ℤ) ∣ (b : ℤ) * ((n : ℤ) - (c : ℤ) * (b : ℤ)) := by
    have h1 : (q : ℤ) ∣ cz - (-(b : ℤ) * (n : ℤ)) :=
      ⟨-(-(b : ℤ) * (n : ℤ) / (q : ℤ)), by
        have hdiv := Int.mul_ediv_add_emod (-(b : ℤ) * (n : ℤ)) (q : ℤ)
        change (q : ℤ) * (-(b : ℤ) * (n : ℤ) / (q : ℤ)) + cz = -(b : ℤ) * (n : ℤ) at hdiv
        linarith⟩
    have hid : (b : ℤ) * ((n : ℤ) - (c : ℤ) * (b : ℤ)) =
        (cz - (-(b : ℤ) * (n : ℤ))) - (c : ℤ) * (q : ℤ) := by
      have hqz : (q : ℤ) = (b : ℤ) ^ 2 + 1 := by push_cast [q]; ring
      rw [← hcz, hqz]; ring
    rw [hid]
    exact dvd_sub h1 (dvd_mul_left (q : ℤ) (c : ℤ))
  have hcop : IsCoprime (q : ℤ) (b : ℤ) := ⟨1, -(b : ℤ), by push_cast [q]; ring⟩
  have hqd : (q : ℤ) ∣ (n : ℤ) - (c : ℤ) * (b : ℤ) := hcop.dvd_of_dvd_mul_left hqd_b
  rcases hqd with ⟨az, haz⟩
  have hcb_lt : c * b < q := by
    have h1 : c * b < b * b := Nat.mul_lt_mul_of_pos_right hcb (by omega)
    have h2 : b * b < q := by dsimp [q]; nlinarith
    omega
  have haz_pos : 1 ≤ az := by
    have hpos : (0 : ℤ) < (q : ℤ) * az := by
      rw [← haz]
      have : c * b < n := lt_of_lt_of_le hcb_lt hlo
      omega
    nlinarith
  have haz_lt : az < (b : ℤ) := by
    have : (q : ℤ) * az < (q : ℤ) * (b : ℤ) := by
      have h1 : (q : ℤ) * az ≤ (n : ℤ) := by linarith [show (0 : ℤ) ≤ (c : ℤ) * b by positivity]
      have h2 : (n : ℤ) < (b : ℤ) ^ 3 := by exact_mod_cast hhi
      have h3 : (b : ℤ) ^ 3 < (q : ℤ) * (b : ℤ) := by push_cast [q]; nlinarith
      linarith
    nlinarith
  set a : ℕ := az.toNat
  have haz' : (a : ℤ) = az := Int.toNat_of_nonneg (by omega)
  have hn_eq : n = a + b * (c + b * a) := by
    have : (n : ℤ) = (a : ℤ) + (b : ℤ) * ((c : ℤ) + (b : ℤ) * (a : ℤ)) := by
      rw [haz']; push_cast [q] at haz; linarith
    exact_mod_cast this
  apply h b hb2 hbn
  unfold IsPalindromeInBase
  rw [hn_eq, digits_three hb2 (by omega) hcb (by omega) (by omega)]; rfl

end

/-! ### Section 4: Off-diagonal hit-set bound via Kloosterman sums -/

private lemma card_int_of_diam_le (S : Finset ℤ) (R : ℝ) (hR : 0 ≤ R)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - (b : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ R + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  · let lo := S.min' hne
    let hi := S.max' hne
    have hsub : S ⊆ Finset.Icc lo hi := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    have hle : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hne)
    have hdiff : (hi : ℝ) - (lo : ℝ) ≤ R := by
      have := hdiam hi (Finset.max'_mem S hne) lo (Finset.min'_mem S hne)
      rwa [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hle))] at this
    have hcard : S.card ≤ (hi - lo + 1).toNat := by
      calc S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
        _ = (hi + 1 - lo).toNat := Int.card_Icc lo hi
        _ = (hi - lo + 1).toNat := by congr 1; omega
    have hcr : (((hi - lo + 1).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      have : (((hi - lo + 1).toNat : ℕ) : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    calc (S.card : ℝ) ≤ (((hi - lo + 1).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ = (hi : ℝ) - (lo : ℝ) + 1 := hcr
      _ ≤ R + 1 := by linarith

private lemma card_int_of_dvd_and_diam_le (S : Finset ℤ) (m : ℕ) (hm : 1 ≤ m)
    (R : ℝ) (hR : 0 ≤ R)
    (hdvd : ∀ a ∈ S, ∀ b ∈ S, (m : ℤ) ∣ a - b)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - (b : ℝ)| ≤ R) :
    (S.card : ℝ) ≤ R / (m : ℝ) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  · obtain ⟨a₀, ha₀⟩ := hne
    let f : ℤ → ℤ := fun a => (a - a₀) / (m : ℤ)
    have hf_mul : ∀ a ∈ S, (m : ℤ) * f a = a - a₀ := fun a ha =>
      Int.mul_ediv_cancel' (hdvd a ha a₀ ha₀)
    have hinj : Set.InjOn f ↑S := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := hf_mul a₁ ha₁
      have h2 := hf_mul a₂ ha₂
      rw [heq] at h1; linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine card_int_of_diam_le (S.image f) (R / m) (by positivity) ?_
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [le_div_iff₀ hmpos, ← abs_of_pos hmpos, ← abs_mul]
    have heq : ((f a : ℝ) - (f b : ℝ)) * (m : ℝ) = (a : ℝ) - (b : ℝ) := by
      have : (m : ℤ) * (f a - f b) = a - b := by linarith [hf_mul a ha, hf_mul b hb]
      have hr : (m : ℝ) * ((f a : ℝ) - (f b : ℝ)) = (a : ℝ) - (b : ℝ) := by exact_mod_cast this
      linarith
    rw [heq]
    exact hdiam a ha b hb

private lemma fejer_trig_majorant (A : ℕ) (hA : 1 ≤ A) (α : ℝ) :
    let val : ℝ := 2 / (A : ℝ) + (2 / (A : ℝ) ^ 2) *
      ∑ a ∈ (Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)).erase 0,
        ((A : ℝ) - |(a : ℝ)|) * (e ((a : ℝ) * α)).re
    0 ≤ val ∧ (distInt α ≤ 1 / (6 * (A : ℝ)) → 1 ≤ val) := by
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have re_e : ∀ t : ℝ, (e t).re = Real.cos (2 * Real.pi * t) := by
    intro t
    have : (2 : ℂ) * Real.pi * (t : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, this, Complex.exp_ofReal_mul_I_re]
  set S : ℂ := ∑ j ∈ Finset.range A, e ((j : ℝ) * α)
  have hsq : ‖S‖ ^ 2 = ∑ p ∈ Finset.range A ×ˢ Finset.range A,
      (e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α)).re := by
    have h1 : (‖S‖ ^ 2 : ℂ) = S * starRingEnd ℂ S := by
      simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj S).symm
    have h2 : S * starRingEnd ℂ S = ∑ p ∈ Finset.range A ×ˢ Finset.range A,
        e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α) := by
      simp only [S, map_sum, e_conj, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun ⟨j₁, j₂⟩ _ => ?_
      rw [← e_add]; congr 1; push_cast; ring
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h3
    exact h3
  set I : Finset ℤ := Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)
  have hmaps : ∀ p ∈ Finset.range A ×ˢ Finset.range A, ((p.1 : ℤ) - (p.2 : ℤ)) ∈ I := by
    intro ⟨j₁, j₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_fib : ∀ a ∈ I,
      (((Finset.range A ×ˢ Finset.range A).filter (fun p => (p.1 : ℤ) - p.2 = a)).card : ℝ) =
        (A : ℝ) - |(a : ℝ)| := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨hlo, hhi⟩
    by_cases ha0 : 0 ≤ a
    · set k : ℕ := a.toNat
      have hk : (k : ℤ) = a := Int.toNat_of_nonneg ha0
      have hkA : k ≤ A := by omega
      have hbij : ((Finset.range A ×ˢ Finset.range A).filter (fun p => (p.1 : ℤ) - p.2 = a)).card =
          (Finset.range (A - k)).card :=
        Finset.card_bij (fun p _ => p.2)
          (fun ⟨j₁, j₂⟩ hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hsub⟩
            have h1 := Finset.mem_range.mp (Finset.mem_product.mp hpP).1
            rw [Finset.mem_range]; omega)
          (fun ⟨j₁, j₂⟩ hp₁ ⟨i₁, i₂⟩ hp₂ heq => by
            have hs₁ : (j₁ : ℤ) - j₂ = a := (Finset.mem_filter.mp hp₁).2
            have hs₂ : (i₁ : ℤ) - i₂ = a := (Finset.mem_filter.mp hp₂).2
            have hj : j₂ = i₂ := heq
            exact Prod.ext (by omega) hj)
          (fun j₂ hj₂ => ⟨(j₂ + k, j₂), by
            rw [Finset.mem_range] at hj₂
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
               by omega⟩, rfl⟩)
      rw [hbij, Finset.card_range, Nat.cast_sub hkA, abs_of_nonneg (Int.cast_nonneg_iff.mpr ha0)]
      have : (k : ℝ) = (a : ℝ) := by exact_mod_cast hk
      rw [this]
    · set k : ℕ := (-a).toNat
      have hk : (k : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have hkA : k ≤ A := by omega
      have hbij : ((Finset.range A ×ˢ Finset.range A).filter (fun p => (p.1 : ℤ) - p.2 = a)).card =
          (Finset.range (A - k)).card :=
        Finset.card_bij (fun p _ => p.1)
          (fun ⟨j₁, j₂⟩ hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpP, hsub⟩
            have h2 := Finset.mem_range.mp (Finset.mem_product.mp hpP).2
            rw [Finset.mem_range]; omega)
          (fun ⟨j₁, j₂⟩ hp₁ ⟨i₁, i₂⟩ hp₂ heq => by
            have hs₁ : (j₁ : ℤ) - j₂ = a := (Finset.mem_filter.mp hp₁).2
            have hs₂ : (i₁ : ℤ) - i₂ = a := (Finset.mem_filter.mp hp₂).2
            have hj : j₁ = i₁ := heq
            exact Prod.ext hj (by omega))
          (fun j₁ hj₁ => ⟨(j₁, j₁ + k), by
            rw [Finset.mem_range] at hj₁
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
               by omega⟩, rfl⟩)
      rw [hbij, Finset.card_range, Nat.cast_sub hkA, abs_of_nonpos (by exact_mod_cast (show a ≤ 0 by omega))]
      have : (k : ℝ) = -(a : ℝ) := by exact_mod_cast hk
      rw [this]
  have hval_eq : (2 / (A : ℝ) ^ 2) * ‖S‖ ^ 2 =
      2 / (A : ℝ) + (2 / (A : ℝ) ^ 2) *
        ∑ a ∈ I.erase 0, ((A : ℝ) - |(a : ℝ)|) * (e ((a : ℝ) * α)).re := by
    rw [hsq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ a ∈ I,
        (∑ p ∈ (Finset.range A ×ˢ Finset.range A).filter (fun p => (p.1 : ℤ) - p.2 = a),
          (e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α)).re) =
        ((A : ℝ) - |(a : ℝ)|) * (e ((a : ℝ) * α)).re := by
      intro a ha
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul, hcard_fib a ha]
    rw [Finset.sum_congr rfl hfib]
    have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0I]
    have he0 : (e 0).re = 1 := by rw [re_e]; simp
    simp only [Int.cast_zero, abs_zero, sub_zero, zero_mul, he0, mul_one]
    rw [mul_add]; congr 1; field_simp
  refine ⟨by rw [← hval_eq]; positivity, fun hdist => ?_⟩
  rw [← hval_eq, hsq]
  set β : ℝ := α - round α
  have hβ : |β| ≤ 1 / (6 * (A : ℝ)) := hdist
  have hterm : ∀ p ∈ Finset.range A ×ˢ Finset.range A,
      (1 / 2 : ℝ) ≤ (e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α)).re := by
    intro ⟨j₁, j₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    set a : ℤ := (j₁ : ℤ) - (j₂ : ℤ)
    have heq : e ((a : ℝ) * α) = e ((a : ℝ) * β) := by
      have : (a : ℝ) * α = (a : ℝ) * β + ((a * round α : ℤ) : ℝ) := by
        simp only [β]; push_cast; ring
      rw [this, e_add_int]
    rw [heq, re_e, ← Real.cos_abs]
    have ha_le : |(a : ℝ)| ≤ (A : ℝ) := by
      have : |a| ≤ (A : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have harg : |2 * Real.pi * ((a : ℝ) * β)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos), abs_mul]
      have hprod : |(a : ℝ)| * |β| ≤ (A : ℝ) * (1 / (6 * (A : ℝ))) :=
        mul_le_mul ha_le hβ (abs_nonneg _) hApos.le
      have hsimp : (A : ℝ) * (1 / (6 * (A : ℝ))) = 1 / 6 := by field_simp
      rw [hsimp] at hprod
      nlinarith [Real.pi_pos]
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |2 * Real.pi * ((a : ℝ) * β)| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  have hsum_ge : ((A : ℝ) ^ 2) / 2 ≤ ∑ p ∈ Finset.range A ×ˢ Finset.range A,
      (e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * α)).re := by
    calc ((A : ℝ) ^ 2) / 2
        = ∑ _p ∈ Finset.range A ×ˢ Finset.range A, (1 / 2 : ℝ) := by simp [sq]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  calc (1 : ℝ) = (2 / (A : ℝ) ^ 2) * ((A : ℝ) ^ 2 / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)

private lemma phi_variation_le (y D g₂ : ℕ) (hD : 1 ≤ D) (hg₂ : 1 ≤ g₂)
    (u v : ℤ) (Δ₀ : ℝ) (hΔ : 0 < Δ₀) (hΔy : Δ₀ ≤ (y : ℝ))
    (L₁ L₂ : ℤ) (hL₁ : 0 ≤ L₁) (hL₂ : (g₂ : ℝ) * (L₂ : ℝ) ≤ (y : ℝ) - Δ₀) :
    let Φ : ℤ → ℝ := fun t =>
      (((u : ℝ) * (g₂ : ℝ) * (t : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
        ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * (t : ℝ)) ^ 2))
    ∑ t ∈ Finset.Ico L₁ L₂, |Φ (t + 1) - Φ t| ≤
      (((y : ℝ) ^ 2 + 1) / (D : ℝ)) * ((|(u : ℝ)| + |(v : ℝ)|) / Δ₀) := by
  intro Φ
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hΔ hΔy
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hgpos : (0 : ℝ) < g₂ := Nat.cast_pos.mpr hg₂
  set C : ℝ := ((y : ℝ) ^ 2 + 1) / (2 * (D : ℝ))
  have hCnn : 0 ≤ C := by positivity
  by_cases hle : L₁ < L₂
  · have hpf : ∀ t ∈ Finset.Icc L₁ L₂,
        Φ t = C * (((u : ℝ) - v) / ((y : ℝ) - (g₂ : ℝ) * t) -
          ((u : ℝ) + v) / ((y : ℝ) + (g₂ : ℝ) * t)) := by
      intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
      have htl : (t : ℝ) ≤ (L₂ : ℝ) := Int.cast_le.mpr ht2
      have htnn : (0 : ℝ) ≤ (t : ℝ) := Int.cast_nonneg_iff.mpr (hL₁.trans ht1)
      have hd1 : 0 < (y : ℝ) - (g₂ : ℝ) * t := by nlinarith
      have hd2 : 0 < (y : ℝ) + (g₂ : ℝ) * t := by nlinarith
      have hd12 : (y : ℝ) ^ 2 - ((g₂ : ℝ) * t) ^ 2 =
          ((y : ℝ) - (g₂ : ℝ) * t) * ((y : ℝ) + (g₂ : ℝ) * t) := by ring
      simp only [Φ, C, hd12]
      field_simp; ring
    have hstep : ∀ t ∈ Finset.Ico L₁ L₂,
        |Φ (t + 1) - Φ t| ≤
          C * |(u : ℝ) - v| * (1 / ((y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) - 1 / ((y : ℝ) - (g₂ : ℝ) * t)) +
          C * |(u : ℝ) + v| * (1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ))) := by
      intro t ht
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      rw [hpf (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hpf t (Finset.mem_Icc.mpr ⟨ht1, ht2.le⟩)]
      have htl : ((t + 1 : ℤ) : ℝ) ≤ (L₂ : ℝ) := Int.cast_le.mpr (by omega)
      have htnn : (0 : ℝ) ≤ (t : ℝ) := Int.cast_nonneg_iff.mpr (hL₁.trans ht1)
      have hlt_t : (g₂ : ℝ) * (t : ℝ) ≤ (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ) := by push_cast; nlinarith
      have hd1a : 0 < (y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ) := by nlinarith
      have hd1b : (y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ) ≤ (y : ℝ) - (g₂ : ℝ) * t := by linarith
      have hd2a : 0 < (y : ℝ) + (g₂ : ℝ) * t := by nlinarith
      have hd2b : (y : ℝ) + (g₂ : ℝ) * t ≤ (y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ) := by linarith
      have hnn1 : 0 ≤ 1 / ((y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) - 1 / ((y : ℝ) - (g₂ : ℝ) * t) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hd1a hd1b)
      have hnn2 : 0 ≤ 1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hd2a hd2b)
      set d₁ := 1 / ((y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) - 1 / ((y : ℝ) - (g₂ : ℝ) * t)
      set d₂ := 1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ))
      have hrew : C * (((u : ℝ) - v) / ((y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) -
            ((u : ℝ) + v) / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ))) -
          C * (((u : ℝ) - v) / ((y : ℝ) - (g₂ : ℝ) * t) -
            ((u : ℝ) + v) / ((y : ℝ) + (g₂ : ℝ) * t)) =
          C * ((u : ℝ) - v) * d₁ + C * ((u : ℝ) + v) * d₂ := by simp only [d₁, d₂]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hCnn, abs_of_nonneg hnn1]
      · rw [abs_mul, abs_mul, abs_of_nonneg hCnn, abs_of_nonneg hnn2]
    have htele : ∀ (f : ℤ → ℝ), ∑ t ∈ Finset.Ico L₁ L₂, (f (t + 1) - f t) = f L₂ - f L₁ := by
      intro f
      set N : ℕ := (L₂ - L₁).toNat
      have hL : L₂ = L₁ + N := by
        have : (N : ℤ) = L₂ - L₁ := Int.toNat_of_nonneg (by omega)
        omega
      rw [hL]
      have hbij : ∑ t ∈ Finset.Ico L₁ (L₁ + N), (f (t + 1) - f t) =
          ∑ k ∈ Finset.range N, (f (L₁ + ((k + 1 : ℕ) : ℤ)) - f (L₁ + k)) :=
        (Finset.sum_bij (fun (k : ℕ) _ => L₁ + k)
          (fun k hk => by rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun t ht => ⟨(t - L₁).toNat, by have := Finset.mem_Ico.mp ht; rw [Finset.mem_range]; omega,
            by have := Finset.mem_Ico.mp ht; omega⟩)
          (fun k _ => by congr 2; push_cast; ring)).symm
      rw [hbij, Finset.sum_range_sub (fun k : ℕ => f (L₁ + k)), Nat.cast_zero, add_zero]
    have hs1 : ∑ t ∈ Finset.Ico L₁ L₂,
        (1 / ((y : ℝ) - (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)) - 1 / ((y : ℝ) - (g₂ : ℝ) * t)) ≤ 1 / Δ₀ := by
      have ht := htele (fun t => 1 / ((y : ℝ) - (g₂ : ℝ) * t))
      rw [ht]
      have h1 : 1 / ((y : ℝ) - (g₂ : ℝ) * L₂) ≤ 1 / Δ₀ := one_div_le_one_div_of_le hΔ (by linarith)
      have h2 : 0 ≤ 1 / ((y : ℝ) - (g₂ : ℝ) * L₁) := by
        have : (L₁ : ℝ) ≤ (L₂ : ℝ) := Int.cast_le.mpr hle.le
        exact one_div_nonneg.mpr (by nlinarith)
      linarith
    have hs2 : ∑ t ∈ Finset.Ico L₁ L₂,
        (1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ))) ≤ 1 / Δ₀ := by
      have ht := htele (fun t => -(1 / ((y : ℝ) + (g₂ : ℝ) * t)))
      have heq : (∑ t ∈ Finset.Ico L₁ L₂,
          (1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)))) =
          1 / ((y : ℝ) + (g₂ : ℝ) * L₁) - 1 / ((y : ℝ) + (g₂ : ℝ) * L₂) := by
        have : (∑ t ∈ Finset.Ico L₁ L₂,
            (1 / ((y : ℝ) + (g₂ : ℝ) * t) - 1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ)))) =
            ∑ t ∈ Finset.Ico L₁ L₂, (-(1 / ((y : ℝ) + (g₂ : ℝ) * ((t + 1 : ℤ) : ℝ))) - -(1 / ((y : ℝ) + (g₂ : ℝ) * t))) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this, ht]; ring
      rw [heq]
      have hL1nn : (0 : ℝ) ≤ L₁ := Int.cast_nonneg_iff.mpr hL₁
      have hL2nn : (0 : ℝ) ≤ L₂ := Int.cast_nonneg_iff.mpr (hL₁.trans hle.le)
      have h1 : 1 / ((y : ℝ) + (g₂ : ℝ) * L₁) ≤ 1 / Δ₀ := one_div_le_one_div_of_le hΔ (by nlinarith)
      have h2 : 0 ≤ 1 / ((y : ℝ) + (g₂ : ℝ) * L₂) := one_div_nonneg.mpr (by nlinarith)
      linarith
    have huv1 : |(u : ℝ) - v| ≤ |(u : ℝ)| + |(v : ℝ)| := abs_sub _ _
    have huv2 : |(u : ℝ) + v| ≤ |(u : ℝ)| + |(v : ℝ)| := abs_add_le _ _
    calc ∑ t ∈ Finset.Ico L₁ L₂, |Φ (t + 1) - Φ t|
        ≤ C * |(u : ℝ) - v| * (1 / Δ₀) + C * |(u : ℝ) + v| * (1 / Δ₀) := by
          refine (Finset.sum_le_sum hstep).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
            (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ = C * (|(u : ℝ) - v| + |(u : ℝ) + v|) * (1 / Δ₀) := by ring
      _ ≤ C * (2 * (|(u : ℝ)| + |(v : ℝ)|)) * (1 / Δ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCnn) (by positivity)
      _ = (((y : ℝ) ^ 2 + 1) / (D : ℝ)) * ((|(u : ℝ)| + |(v : ℝ)|) / Δ₀) := by
          simp only [C]; field_simp
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

private noncomputable def baseLo (X : ℕ) : ℕ := ⌈2 * (X : ℝ) ^ ((1 : ℝ) / 3)⌉₊
private noncomputable def baseHi (X : ℕ) : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)⌋₊
private noncomputable def freqCut (X : ℕ) : ℕ := ⌈(X : ℝ) ^ ((1 : ℝ) / 1000)⌉₊
private noncomputable def baseSet (X : ℕ) : Finset ℕ := (Finset.Icc (baseLo X) (baseHi X)).filter Squarefree
private noncomputable def freqSet (b T : ℕ) : Finset ℤ :=
  (Finset.Icc (-((b * T : ℕ) : ℤ)) ((b * T : ℕ) : ℤ)).erase 0

private noncomputable def hitSet (X D : ℕ) : Finset ((ℕ × ℕ) × (ℤ × ℤ)) :=
  ((((baseSet X ×ˢ baseSet X).filter (fun p => p.1 < p.2)).sigma
    (fun p => freqSet p.1 (freqCut X) ×ˢ freqSet p.2 (freqCut X))).map
    ⟨fun s => (s.1, s.2), fun a b h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      cases h; rfl⟩).filter
    (fun t => distInt ((D : ℝ) *
      ((t.2.1 : ℝ) * (t.1.1 : ℝ) / ((t.1.1 : ℝ) ^ 2 + 1) -
       (t.2.2 : ℝ) * (t.1.2 : ℝ) / ((t.1.2 : ℝ) ^ 2 + 1))) ≤
      (D : ℝ) * (freqCut X : ℝ) / (X : ℝ))

private lemma mem_hitSet_iff {X D : ℕ} {q y : ℕ} {h₁ h₂ : ℤ} :
    ((q, y), (h₁, h₂)) ∈ hitSet X D ↔
      q ∈ baseSet X ∧ y ∈ baseSet X ∧ q < y ∧
      h₁ ∈ freqSet q (freqCut X) ∧ h₂ ∈ freqSet y (freqCut X) ∧
      distInt ((D : ℝ) *
        ((h₁ : ℝ) * (q : ℝ) / ((q : ℝ) ^ 2 + 1) -
         (h₂ : ℝ) * (y : ℝ) / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * (freqCut X : ℝ) / (X : ℝ) := by
  simp only [hitSet, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨⟨q', y'⟩, ⟨h₁', h₂'⟩⟩, ⟨⟨⟨hq, hy⟩, hlt⟩, hh₁, hh₂⟩, heq⟩, hdist⟩
    cases heq; exact ⟨hq, hy, hlt, hh₁, hh₂, hdist⟩
  · rintro ⟨hq, hy, hlt, hh₁, hh₂, hdist⟩
    exact ⟨⟨⟨(q, y), (h₁, h₂)⟩, ⟨⟨⟨hq, hy⟩, hlt⟩, hh₁, hh₂⟩, rfl⟩, hdist⟩

private lemma card_Icc_sym_le (R : ℕ) : ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ) ≤ 2 * (R : ℝ) + 1 := by
  rw [Int.card_Icc]
  have : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [this]; push_cast; exact le_rfl

private lemma gcd_mul_le (D q y : ℕ) (hD : 1 ≤ D) (hy : 0 < y) :
    Nat.gcd (D * q) y ≤ D * Nat.gcd q y := by
  set d := Nat.gcd (D * q) y
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hy
  set g := Nat.gcd d D
  have hg : 0 < g := Nat.gcd_pos_of_pos_left D hd
  have hgd : g ≤ D := Nat.le_of_dvd hD (Nat.gcd_dvd_right d D)
  have hcop : (d / g).Coprime (D / g) := Nat.coprime_div_gcd_div_gcd hg
  have hdq : d / g ∣ q := by
    rcases Nat.gcd_dvd_left (D * q) y with ⟨k, hk⟩
    refine hcop.dvd_of_dvd_mul_left ⟨k, Nat.eq_of_mul_eq_mul_left hg ?_⟩
    calc g * (D / g * q) = (g * (D / g)) * q := by ring
      _ = D * q := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d D)]
      _ = d * k := hk
      _ = (g * (d / g)) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d D)]
      _ = g * (d / g * k) := by ring
  have hdy : d / g ∣ y := dvd_trans ⟨g, by rw [mul_comm (d / g) g]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d D)).symm⟩
    (Nat.gcd_dvd_right (D * q) y)
  have hd_gcd : d / g ≤ Nat.gcd q y :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right q hy) (Nat.dvd_gcd hdq hdy)
  calc d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d D)).symm
    _ ≤ D * Nat.gcd q y := Nat.mul_le_mul hgd hd_gcd

private lemma gcd_mul_dvd_mul_gcd (a b c : ℕ) :
    Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  by_cases hc : c = 0
  · subst hc; simp
  · set d := Nat.gcd (a * b) c
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hc)
    set g := Nat.gcd d a
    have hg : 0 < g := Nat.gcd_pos_of_pos_left a hd
    have h1 : g ∣ Nat.gcd a c := Nat.dvd_gcd (Nat.gcd_dvd_right d a)
      (dvd_trans (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right (a * b) c))
    have hcop : (d / g).Coprime (a / g) := Nat.coprime_div_gcd_div_gcd hg
    have hdb : d / g ∣ b := by
      rcases Nat.gcd_dvd_left (a * b) c with ⟨k, hk⟩
      refine hcop.dvd_of_dvd_mul_left ⟨k, Nat.eq_of_mul_eq_mul_left hg ?_⟩
      calc g * (a / g * b) = (g * (a / g)) * b := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
        _ = d * k := hk
        _ = (g * (d / g)) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
        _ = g * (d / g * k) := by ring
    have hdc : d / g ∣ c := dvd_trans
      ⟨g, by rw [mul_comm (d / g) g]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm⟩
      (Nat.gcd_dvd_right (a * b) c)
    have h2 : d / g ∣ Nat.gcd b c := Nat.dvd_gcd hdb hdc
    rw [show d = g * (d / g) from (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm]
    exact mul_dvd_mul h1 h2

private noncomputable def hitV (D : ℕ) (t : (ℕ × ℕ) × (ℤ × ℤ)) : ℤ :=
  round ((D : ℝ) * ((t.2.1 : ℝ) * t.1.1 / ((t.1.1 : ℝ) ^ 2 + 1) -
    (t.2.2 : ℝ) * t.1.2 / ((t.1.2 : ℝ) ^ 2 + 1)))

private noncomputable def hitU (D : ℕ) (t : (ℕ × ℕ) × (ℤ × ℤ)) : ℤ :=
  (D : ℤ) * (t.2.1 * (t.1.2 : ℤ) - t.2.2 * (t.1.1 : ℤ)) - hitV D t * (t.1.1 : ℤ) * (t.1.2 : ℤ)

private lemma poly_qy_le {q y M : ℕ} (hM : 1 ≤ M) (hq : q ≤ M) (hy : y ≤ M) :
    (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hqr : (q : ℝ) ≤ M := Nat.cast_le.mpr hq
  have hyr : (y : ℝ) ≤ M := Nat.cast_le.mpr hy
  have h1 : (q : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
  have h2 : (y : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
  calc (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1)
      ≤ (M : ℝ) * (2 * (M : ℝ) ^ 2) * (2 * (M : ℝ) ^ 2) := by gcongr
    _ = 4 * (M : ℝ) ^ 5 := by ring

private lemma hit_params {X D : ℕ} (hX1 : 1000 ≤ X)
    (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (baseLo X : ℝ) ∧
    (baseLo X : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) ∧
    1000 ≤ baseLo X ∧
    (baseHi X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) ∧
    baseLo X ≤ baseHi X ∧
    (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (freqCut X : ℝ) ∧
    (freqCut X : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) ∧
    1 ≤ freqCut X ∧
    (((3 * D * freqCut X : ℕ) : ℝ)) ≤ 6 * (X : ℝ) ^ ((12 : ℝ) / 10000) ∧
    (((3 * D * freqCut X * freqCut X : ℕ) : ℝ)) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000) ∧
    ((baseSet X).card : ℝ) ≤ (baseHi X : ℝ) ∧
    (freqCut X : ℝ) * (baseHi X : ℝ) ^ 5 / ((baseLo X : ℝ) * (X : ℝ)) ≤
      (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) ∧
    (((Finset.Icc (-((3 * D * freqCut X : ℕ) : ℤ)) ((3 * D * freqCut X : ℕ) : ℤ) ×ˢ
      ((Finset.Icc (-((3 * D * freqCut X * freqCut X : ℕ) : ℤ))
        ((3 * D * freqCut X * freqCut X : ℕ) : ℤ)).erase 0)).card : ℝ)) ≤
      325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := by
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X
  set M := baseHi X
  set T := freqCut X
  set B := baseSet X
  have hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (m : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 3) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hXr1 (by norm_num)
    linarith
  have hm_pos : 1000 ≤ m := by
    have : (1000 : ℝ) ≤ m := (rpow_ge_1000 (show (1 : ℝ) / 10000 ≤ 1 / 3 by norm_num)).trans (by linarith)
    exact_mod_cast this
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := Nat.floor_le (by positivity)
  have hMm : m ≤ M := by
    have h1 : (m : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) - 1 := by
      have heq : (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) = (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 2000) :=
        Real.rpow_add hXpos _ _
      have h10 : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2000) := rpow_ge_1000 (by norm_num)
      have h1' : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hXr1 (by norm_num)
      nlinarith
    exact_mod_cast (h1.trans_le (Nat.sub_one_lt_floor _).le).le
  have hm_pos' : 1000 ≤ baseLo X := hm_pos
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_ge : (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h1 : (T : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hXr1 (by norm_num)
    linarith
  have hT_pos : 1 ≤ T := by
    exact_mod_cast (Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 1 / 1000 by norm_num)).trans hT_ge
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  set V : ℕ := 3 * D * T
  set U : ℕ := 3 * D * T * T
  have hV_le : (V : ℝ) ≤ 6 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by
    push_cast [V]
    calc 3 * (D : ℝ) * (T : ℝ)
        ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
      _ = 6 * ((X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by ring
      _ = 6 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
  have hU_le : (U : ℝ) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000) := by
    push_cast [U]
    calc 3 * (D : ℝ) * (T : ℝ) * (T : ℝ)
        ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
      _ = 12 * ((X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by ring
      _ = 12 * (X : ℝ) ^ ((22 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
  have hBc : (B.card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hM5 : (T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) := by
    rw [div_le_iff₀ (by positivity)]
    have hM5' : (M : ℝ) ^ 5 ≤ (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by
      calc (M : ℝ) ^ 5 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 5 := by gcongr
        _ = (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    calc (T : ℝ) * (M : ℝ) ^ 5
        ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) * (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by gcongr
      _ = 2 * (X : ℝ) ^ ((5 : ℝ) / 3 + 35 / 10000) := by
          rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
      _ = (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * ((2 * (X : ℝ) ^ ((1 : ℝ) / 3)) * (X : ℝ)) := by
          have : (X : ℝ) ^ ((5 : ℝ) / 3 + 35 / 10000) =
              (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          rw [this, Real.rpow_one]; ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * ((m : ℝ) * X) := by gcongr
  have hVU : (((Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ ((Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0)).card : ℝ)) ≤
      325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : ((Finset.Icc (-(V : ℤ)) (V : ℤ)).card : ℝ) ≤ 13 * (X : ℝ) ^ ((12 : ℝ) / 10000) :=
      (card_Icc_sym_le V).trans (by linarith [hV_le, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 12 / 10000 by norm_num)])
    have h2 : (((Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0).card : ℝ) ≤ 25 * (X : ℝ) ^ ((22 : ℝ) / 10000) :=
      (Nat.cast_le.mpr Finset.card_erase_le).trans ((card_Icc_sym_le U).trans
        (by linarith [hU_le, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 22 / 10000 by norm_num)]))
    calc _ ≤ (13 * (X : ℝ) ^ ((12 : ℝ) / 10000)) * (25 * (X : ℝ) ^ ((22 : ℝ) / 10000)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := by
          have he : (X : ℝ) ^ ((12 : ℝ) / 10000) * (X : ℝ) ^ ((22 : ℝ) / 10000) = (X : ℝ) ^ ((34 : ℝ) / 10000) := by
            rw [← Real.rpow_add hXpos]; norm_num
          linarith
  exact ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU⟩

private lemma hitSet_alg_ur {D q y : ℕ} (hD : (0 : ℝ) < D) (hq : (0 : ℝ) < q) (hy : (0 : ℝ) < y)
    (h₁ h₂ v u : ℤ) (hu : (u : ℝ) = (D : ℝ) * ((h₁ : ℝ) * y - (h₂ : ℝ) * q) - (v : ℝ) * q * y) :
    (u : ℝ) / ((D : ℝ) * q * y) =
      ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D) +
      (h₁ : ℝ) / ((q : ℝ) * ((q : ℝ) ^ 2 + 1)) -
      (h₂ : ℝ) / ((y : ℝ) * ((y : ℝ) ^ 2 + 1)) := by
  rw [hu]; field_simp; ring

private lemma hitSet_alg_id3 {D q y X : ℕ} (hD : (0 : ℝ) < D) (hq : (0 : ℝ) < q)
    (hy : (0 : ℝ) < y) (T : ℝ) (h₁ h₂ v u : ℤ)
    (hu : (u : ℝ) = (D : ℝ) * ((h₁ : ℝ) * y - (h₂ : ℝ) * q) - (v : ℝ) * q * y)
    (hin : |(h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D| ≤ T / X) :
    |(D : ℝ) * (h₂ : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) -
      ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)| ≤
      (D : ℝ) * T * (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / (X : ℝ) := by
  have _ := hq
  set P : ℝ := (D : ℝ) * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1)
  have hPpos : 0 < P := by positivity
  have halg : (D : ℝ) * (h₂ : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) -
      ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1) =
      -(P * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D)) := by
    simp only [P]; field_simp
    linear_combination -((q : ℝ) * ((y : ℝ) ^ 2 + 1)) * hu
  rw [halg, abs_neg, abs_mul, abs_of_pos hPpos]
  exact (mul_le_mul_of_nonneg_left hin hPpos.le).trans_eq (by simp only [P]; ring)

private lemma hitSet_u_mem {X D m M T q y : ℕ} {h₁ h₂ v u : ℤ}
    (hXpos : (0 : ℝ) < X) (hDpos : (0 : ℝ) < D) (hm_pos_r : (0 : ℝ) < m) (hT_pos_r : (0 : ℝ) < T)
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ))
    (hm_le : (m : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3))
    (h1000 : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hT_ge : (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (T : ℝ))
    (hqI : m ≤ q ∧ q ≤ M) (hyI : m ≤ y ∧ y ≤ M)
    (hh₁_le : |(h₁ : ℝ)| ≤ (q : ℝ) * T) (hh₂_le : |(h₂ : ℝ)| ≤ (y : ℝ) * T)
    (hineq1 : |(h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D| ≤ (T : ℝ) / X)
    (hu_eq : (u : ℝ) = (D : ℝ) * ((h₁ : ℝ) * y - (h₂ : ℝ) * q) - (v : ℝ) * q * y) :
    u ∈ Finset.Icc (-((3 * D * T * T : ℕ) : ℤ)) ((3 * D * T * T : ℕ) : ℤ) := by
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le hm_pos_r (Nat.cast_le.mpr hqI.1)
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hm_pos_r (Nat.cast_le.mpr hyI.1)
  set U : ℕ := 3 * D * T * T
  have hur := hitSet_alg_ur hDpos hqpos hypos h₁ h₂ v u hu_eq
  have ht1 : |(h₁ : ℝ) / ((q : ℝ) * ((q : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (q : ℝ) * ((q : ℝ) ^ 2 + 1) by positivity)]
    refine ((div_le_div_of_nonneg_right hh₁_le (by positivity)).trans_eq (mul_div_mul_left _ _ hqpos.ne')).trans ?_
    refine div_le_div_of_nonneg_left hT_pos_r.le (sq_pos_of_pos hm_pos_r) ?_
    have hmq : (m : ℝ) ≤ q := Nat.cast_le.mpr hqI.1
    nlinarith
  have ht2 : |(h₂ : ℝ) / ((y : ℝ) * ((y : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / (m : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (y : ℝ) * ((y : ℝ) ^ 2 + 1) by positivity)]
    refine ((div_le_div_of_nonneg_right hh₂_le (by positivity)).trans_eq (mul_div_mul_left _ _ hypos.ne')).trans ?_
    refine div_le_div_of_nonneg_left hT_pos_r.le (sq_pos_of_pos hm_pos_r) ?_
    have hmy : (m : ℝ) ≤ y := Nat.cast_le.mpr hyI.1
    nlinarith
  have ht0 : (T : ℝ) / X ≤ (T : ℝ) / (m : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_left hT_pos_r.le (sq_pos_of_pos hm_pos_r) ?_
    calc (m : ℝ) ^ 2 ≤ (3 * (X : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := pow_le_pow_left₀ hm_pos_r.le hm_le 2
      _ = 9 * (X : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_add hXpos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hu_div : |(u : ℝ)| / ((D : ℝ) * q * y) ≤ 3 * (T : ℝ) / (m : ℝ) ^ 2 := by
    rw [← abs_of_pos (show (0 : ℝ) < (D : ℝ) * q * y by positivity), ← abs_div, hur]
    have h1 := abs_sub
      (((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D) +
        (h₁ : ℝ) / ((q : ℝ) * ((q : ℝ) ^ 2 + 1)))
      ((h₂ : ℝ) / ((y : ℝ) * ((y : ℝ) ^ 2 + 1)))
    have h2 := abs_add_le
      ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D)
      ((h₁ : ℝ) / ((q : ℝ) * ((q : ℝ) ^ 2 + 1)))
    linarith [show (T : ℝ) / (m : ℝ) ^ 2 + (T : ℝ) / (m : ℝ) ^ 2 + (T : ℝ) / (m : ℝ) ^ 2 = 3 * (T : ℝ) / (m : ℝ) ^ 2 by ring]
  have hqy_m : (q : ℝ) * y / (m : ℝ) ^ 2 ≤ (T : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos_r)]
    have hqM : (q : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := (Nat.cast_le.mpr hqI.2).trans hM_le
    have hyM : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := (Nat.cast_le.mpr hyI.2).trans hM_le
    calc (q : ℝ) * y ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000) * ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (T : ℝ) * (m : ℝ) ^ 2 :=
          mul_le_mul hT_ge (by nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) by positivity])
            (by positivity) hT_pos_r.le
  rw [div_le_iff₀ (by positivity)] at hu_div
  have hu_abs : |(u : ℝ)| ≤ (U : ℝ) := by
    push_cast [U]
    calc |(u : ℝ)| ≤ 3 * (D : ℝ) * (T : ℝ) * ((q : ℝ) * y / (m : ℝ) ^ 2) := by
          linarith [show 3 * (T : ℝ) / (m : ℝ) ^ 2 * ((D : ℝ) * q * y) =
            3 * (D : ℝ) * (T : ℝ) * ((q : ℝ) * y / (m : ℝ) ^ 2) by ring]
      _ ≤ 3 * (D : ℝ) * (T : ℝ) * (T : ℝ) := by gcongr
  have hui : |u| ≤ (U : ℤ) := by exact_mod_cast hu_abs
  exact Finset.mem_Icc.mpr (abs_le.mp hui)

private lemma hitSet_diophantine {X D : ℕ} (hX1 : 1000 ≤ X)
    (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    ∀ t ∈ hitSet X D,
      hitV D t ∈ Finset.Icc (-((3 * D * freqCut X : ℕ) : ℤ)) ((3 * D * freqCut X : ℕ) : ℤ) ∧
      hitU D t ∈ Finset.Icc (-((3 * D * freqCut X * freqCut X : ℕ) : ℤ))
        ((3 * D * freqCut X * freqCut X : ℕ) : ℤ) ∧
      |(t.2.1 : ℝ) * t.1.1 / ((t.1.1 : ℝ) ^ 2 + 1) -
        (t.2.2 : ℝ) * t.1.2 / ((t.1.2 : ℝ) ^ 2 + 1) - (hitV D t : ℝ) / D| ≤
        (freqCut X : ℝ) / X ∧
      |(D : ℝ) * (t.2.2 : ℝ) * ((t.1.2 : ℝ) ^ 2 - (t.1.1 : ℝ) ^ 2) -
        ((hitU D t : ℝ) * t.1.1 - (hitV D t : ℝ) * t.1.2) * ((t.1.2 : ℝ) ^ 2 + 1)| ≤
        (D : ℝ) * (freqCut X : ℝ) * (t.1.2 : ℝ) * ((t.1.1 : ℝ) ^ 2 + 1) * ((t.1.2 : ℝ) ^ 2 + 1) / (X : ℝ) ∧
      (t.1.2 : ℤ) ∣ (D : ℤ) * t.2.2 * (t.1.1 : ℤ) + hitU D t := by
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  rintro ⟨⟨q, y⟩, ⟨h₁, h₂⟩⟩ ht
  rcases mem_hit ht with ⟨hqB, hyB, hqy, hh₁, hh₂, hdist⟩
  set v := (hitV D) ((q, y), (h₁, h₂))
  set u := (hitU D) ((q, y), (h₁, h₂))
  have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1
  have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hypos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hh₁_le : |(h₁ : ℝ)| ≤ (q : ℝ) * T := by
    have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₁).2
    exact abs_le.mpr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hh₂_le : |(h₂ : ℝ)| ≤ (y : ℝ) * T := by
    have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₂).2
    exact abs_le.mpr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hineq1 : |(h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D| ≤
      (T : ℝ) / X := by
    have hd : |(D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1)) - v| ≤
        (D : ℝ) * T / X := hdist
    have hfac : (D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D) =
        (D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1)) - v := by
      field_simp
    rw [← hfac, abs_mul, abs_of_pos hDpos] at hd
    exact le_of_mul_le_mul_left (hd.trans_eq (mul_div_assoc _ _ _)) hDpos
  have hv_mem : v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) := by
    have h1 : |(h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1)| ≤ (T : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hqpos, abs_of_pos (show (0 : ℝ) < (q : ℝ) ^ 2 + 1 by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : |(h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1)| ≤ (T : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos hypos, abs_of_pos (show (0 : ℝ) < (y : ℝ) ^ 2 + 1 by positivity),
        div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : (T : ℝ) / X ≤ 1 := by
      rw [div_le_one hXpos]
      calc (T : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) := hT_le
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 1000) := by gcongr; linarith
        _ = (X : ℝ) ^ ((11 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hv_abs : |(v : ℝ)| ≤ (V : ℝ) := by
      have hvd : |(v : ℝ) / D| ≤ 2 * (T : ℝ) + 1 := by
        have htri := abs_sub_le ((v : ℝ) / D)
          ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1)) 0
        have hdiff := abs_sub ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1)) ((h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))
        have hrev := hineq1; rw [abs_sub_comm] at hrev
        simp only [sub_zero] at htri; linarith
      rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos] at hvd
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_pos
      push_cast [V]; nlinarith
    have hvi : |v| ≤ (V : ℤ) := by exact_mod_cast hv_abs
    exact Finset.mem_Icc.mpr (abs_le.mp hvi)
  have hu_mem : u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ) :=
    hitSet_u_mem hXpos hDpos hm_pos_r hT_pos_r hm_ge hm_le (rpow_ge_1000 (by norm_num))
      hM_le hT_ge hqI hyI hh₁_le hh₂_le hineq1 (by simp only [u, hitU]; push_cast; ring)
  have hid3 := hitSet_alg_id3 hDpos hqpos hypos (T : ℝ) h₁ h₂ v u
    (by simp only [u, hitU]; push_cast; ring) hineq1
  have hdvd_y : (y : ℤ) ∣ (D : ℤ) * h₂ * (q : ℤ) + u :=
    ⟨(D : ℤ) * h₁ - v * (q : ℤ), by simp only [u, hitU]; ring⟩
  exact ⟨hv_mem, hu_mem, hineq1, hid3, hdvd_y⟩

private lemma hitSet_h1_uniq {X D : ℕ} (hX1 : 1000 ≤ X)
    (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000)) (hD : 1 ≤ D) :
    ∀ t₁ ∈ hitSet X D, ∀ t₂ ∈ hitSet X D,
      t₁.1 = t₂.1 → t₁.2.2 = t₂.2.2 → hitV D t₁ = hitV D t₂ → hitU D t₁ = hitU D t₂ → t₁ = t₂ := by
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (baseLo X : ℝ) := Nat.le_ceil _
  have hm_pos : 1000 ≤ baseLo X := by
    have : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
      hXbig.trans (Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num))
    exact_mod_cast (show (1000 : ℝ) ≤ baseLo X by linarith)
  rintro ⟨⟨q₁, y₁⟩, ⟨h₁, h₂⟩⟩ ht₁ ⟨⟨q₂, y₂⟩, ⟨h₁', h₂'⟩⟩ _ hp hh₂ hv hu
  cases hp; dsimp only at hh₂ hv hu; subst hh₂
  have hypos : (0 : ℤ) < y₁ := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (mem_hitSet_iff.mp ht₁).2.1).1).1; omega
  have hDpos_z : (0 : ℤ) < D := by omega
  have heq : (D : ℤ) * (y₁ : ℤ) * (h₁ - h₁') = 0 := by
    simp only [hitU] at hu; rw [hv] at hu; linear_combination hu
  rcases mul_eq_zero.mp heq with h0 | h0
  · exfalso; nlinarith
  · rw [sub_eq_zero.mp h0]

private lemma hitSet_fiber_h2 {X D : ℕ} (hX1 : 1000 ≤ X)
    (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    ∀ (v u : ℤ) (q y : ℕ), q ∈ baseSet X → y ∈ baseSet X → q < y →
      (((hitSet X D).filter (fun t => hitV D t = v ∧ hitU D t = u ∧ t.1.1 = q ∧ t.1.2 = y)).card : ℝ) ≤
        1 + 4 * (Nat.gcd (D * q) y : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
          ((y : ℝ) * ((y : ℝ) - (q : ℝ))) := by
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hh₁_uniq := hitSet_h1_uniq hX1 hXbig hD
  have hM5 : (T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) := by
    rw [div_le_iff₀ (by positivity)]
    have hM5' : (M : ℝ) ^ 5 ≤ (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by
      calc (M : ℝ) ^ 5 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 5 := by gcongr
        _ = (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    calc (T : ℝ) * (M : ℝ) ^ 5
        ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) * (X : ℝ) ^ ((5 : ℝ) / 3 + 25 / 10000) := by gcongr
      _ = 2 * (X : ℝ) ^ ((5 : ℝ) / 3 + 35 / 10000) := by
          rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
      _ = (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * ((2 * (X : ℝ) ^ ((1 : ℝ) / 3)) * (X : ℝ)) := by
          have : (X : ℝ) ^ ((5 : ℝ) / 3 + 35 / 10000) =
              (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          rw [this, Real.rpow_one]; ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) * ((m : ℝ) * X) := by gcongr
  rw [hB_eq]
  have hfiber_h₂ : ∀ (v u : ℤ) (q y : ℕ), q ∈ B → y ∈ B → q < y →
      (((hitSet X D).filter (fun t => (hitV D) t = v ∧ (hitU D) t = u ∧ t.1.1 = q ∧ t.1.2 = y)).card : ℝ) ≤
        1 + 4 * (Nat.gcd (D * q) y : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
          ((y : ℝ) * ((y : ℝ) - (q : ℝ))) := by
    intro v u q y hqB hyB hqy
    set F := (hitSet X D).filter (fun t => (hitV D) t = v ∧ (hitU D) t = u ∧ t.1.1 = q ∧ t.1.2 = y)
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℤ × ℤ) => t.2.2) ↑F := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_filter.mp ht₁ with ⟨h1, hv1, hu1, hq1, hy1⟩
      rcases Finset.mem_filter.mp ht₂ with ⟨h2, hv2, hu2, hq2, hy2⟩
      exact hh₁_uniq t₁ h1 t₂ h2 (Prod.ext (hq1.trans hq2.symm) (hy1.trans hy2.symm))
        heq (hv1.trans hv2.symm) (hu1.trans hu2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    set g : ℕ := Nat.gcd (D * q) y
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1
    have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hypos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hgpos_r : (0 : ℝ) < g := Nat.cast_pos.mpr hgpos
    have hyg_pos : 1 ≤ y / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hgpos
    set R : ℝ := 4 * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) / ((y : ℝ) - (q : ℝ))
    have hyq_pos : 0 < (y : ℝ) - (q : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hqy)
    have hstep := card_int_of_dvd_and_diam_le (F.image (fun t => t.2.2)) (y / g) hyg_pos R (by positivity)
      (by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨t₁, ht₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨t₂, ht₂, rfl⟩
        rcases Finset.mem_filter.mp ht₁ with ⟨h1, _, hu1, hq1, hy1⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨h2, _, hu2, hq2, hy2⟩
        have hd1 := (hhit_props t₁ h1).2.2.2.2
        have hd2 := (hhit_props t₂ h2).2.2.2.2
        rw [hu1, hq1, hy1] at hd1; rw [hu2, hq2, hy2] at hd2
        have hdsub : (y : ℤ) ∣ ((D * q : ℕ) : ℤ) * (t₁.2.2 - t₂.2.2) := by
          have : ((D * q : ℕ) : ℤ) * (t₁.2.2 - t₂.2.2) =
              ((D : ℤ) * t₁.2.2 * q + u) - ((D : ℤ) * t₂.2.2 * q + u) := by push_cast; ring
          rw [this]; exact dvd_sub hd1 hd2
        have hcop : IsCoprime (((y / g : ℕ) : ℤ)) (((D * q / g : ℕ) : ℤ)) :=
          Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hgpos).symm
        have hdiv : ((y / g : ℕ) : ℤ) ∣ ((D * q / g : ℕ) : ℤ) * (t₁.2.2 - t₂.2.2) := by
          rcases hdsub with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hy_eq : (y : ℤ) = (g : ℤ) * ((y / g : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (D * q) y)).symm
          have hdq_eq : ((D * q : ℕ) : ℤ) = (g : ℤ) * ((D * q / g : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (D * q) y)).symm
          rw [hy_eq, hdq_eq] at hk
          exact mul_left_cancel₀ (show (g : ℤ) ≠ 0 by omega) (by linarith)
        exact hcop.dvd_of_dvd_mul_left hdiv)
      (by
        intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨t₁, ht₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨t₂, ht₂, rfl⟩
        rcases Finset.mem_filter.mp ht₁ with ⟨h1, hv1, hu1, hq1, hy1⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨h2, hv2, hu2, hq2, hy2⟩
        have hi1 := (hhit_props t₁ h1).2.2.2.1
        have hi2 := (hhit_props t₂ h2).2.2.2.1
        rw [hv1, hu1, hq1, hy1] at hi1; rw [hv2, hu2, hq2, hy2] at hi2
        have hdiff : (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)| ≤
            2 * ((D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X) := by
          have hpos : 0 < (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) := mul_pos hDpos (by nlinarith)
          rw [← abs_of_pos hpos, ← abs_mul]
          set cc := ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)
          have heq : (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) * ((t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)) =
              ((D : ℝ) * t₁.2.2 * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - cc) -
              ((D : ℝ) * t₂.2.2 * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - cc) := by ring
          rw [heq]
          have hp := mul_le_mul_of_nonneg_left (poly_qy_le (by omega) hqI.2 hyI.2) (show (0 : ℝ) ≤ (D : ℝ) * T by positivity)
          have hdivp : (D : ℝ) * T * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / X ≤
              (D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X :=
            div_le_div_of_nonneg_right (by linarith) hXpos.le
          exact (abs_sub _ _).trans (by linarith)
        have hsum_ge : 2 * (m : ℝ) ≤ (y : ℝ) + (q : ℝ) := by
          have : (m : ℝ) ≤ q := Nat.cast_le.mpr hqI.1; linarith
        have h1 : (m : ℝ) * (y - q) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)| ≤ 4 * (T : ℝ) * (M : ℝ) ^ 5 / X := by
          have : (D : ℝ) * (2 * ((m : ℝ) * (y - q) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)|)) ≤
              (D : ℝ) * (2 * (4 * (T : ℝ) * (M : ℝ) ^ 5 / X)) := by
            calc (D : ℝ) * (2 * ((m : ℝ) * (y - q) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)|))
                = (D : ℝ) * ((2 * (m : ℝ)) * (y - q)) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)| := by ring
              _ ≤ (D : ℝ) * (((y : ℝ) + q) * (y - q)) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)| := by gcongr
              _ = (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) * |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)| := by ring
              _ ≤ 2 * ((D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X) := hdiff
              _ = (D : ℝ) * (2 * (4 * (T : ℝ) * (M : ℝ) ^ 5 / X)) := by ring
          linarith [le_of_mul_le_mul_left this hDpos]
        calc |(t₁.2.2 : ℝ) - (t₂.2.2 : ℝ)|
            ≤ (4 * (T : ℝ) * (M : ℝ) ^ 5 / X) / ((m : ℝ) * (y - q)) := by
              rw [le_div_iff₀ (by positivity)]; linarith
          _ = 4 * ((T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X)) / ((y : ℝ) - q) := by simp only [div_eq_mul_inv, mul_inv]; ring
          _ ≤ R := by simp only [R]; gcongr)
    have hyg_eq : ((y / g : ℕ) : ℝ) = (y : ℝ) / (g : ℝ) := by
      rw [eq_div_iff hgpos_r.ne']
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right (D * q) y)
    rw [hyg_eq] at hstep
    refine hstep.trans_eq ?_
    dsimp only [R]; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

  exact hfiber_h₂

private lemma hitSet_caseA_prop {X D : ℕ}
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    let s₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℕ := fun t => t.1.2 / Int.gcd t.2.2 t.1.2
    let r₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℤ := fun t => t.2.2 / (Int.gcd t.2.2 t.1.2 : ℤ)
    ∀ t ∈ (hitSet X D).filter (fun t => hitU D t = 0),
      1 ≤ s₂Of t ∧ s₂Of t ∣ D * t.1.1 ∧ r₂Of t ∈ freqSet (s₂Of t) (freqCut X) ∧ s₂Of t ∣ t.1.2 ∧
      t.2.2 = ((t.1.2 / s₂Of t : ℕ) : ℤ) * r₂Of t ∧
      |((r₂Of t : ℝ) / s₂Of t) * (1 / ((t.1.1 : ℝ) ^ 2 + 1) - 1 / ((t.1.2 : ℝ) ^ 2 + 1)) +
        (hitV D t : ℝ) / ((D : ℝ) * ((t.1.1 : ℝ) ^ 2 + 1))| ≤ (freqCut X : ℝ) / X := by
  obtain ⟨_, _, hm_pos, _, hMm, _, _, _, _, _, _, _, _⟩ := hit_params hX1 hXbig hD hDle
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  let s₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℕ := fun t => t.1.2 / Int.gcd t.2.2 t.1.2
  let r₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℤ := fun t => t.2.2 / (Int.gcd t.2.2 t.1.2 : ℤ)
  set H_A := (hitSet X D).filter (fun t => (hitU D) t = 0)
  have hA_prop : ∀ t ∈ H_A,
      1 ≤ s₂Of t ∧ s₂Of t ∣ D * t.1.1 ∧ r₂Of t ∈ freqSet (s₂Of t) T ∧ s₂Of t ∣ t.1.2 ∧
      t.2.2 = ((t.1.2 / s₂Of t : ℕ) : ℤ) * r₂Of t ∧
      |((r₂Of t : ℝ) / s₂Of t) * (1 / ((t.1.1 : ℝ) ^ 2 + 1) - 1 / ((t.1.2 : ℝ) ^ 2 + 1)) +
        ((hitV D) t : ℝ) / ((D : ℝ) * ((t.1.1 : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X := by
    rintro ⟨⟨q, y⟩, ⟨h₁, h₂⟩⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨htH, hu0⟩
    rcases mem_hit htH with ⟨hqB, hyB, _, _, hh₂, _⟩
    have hp := hhit_props ((q, y), (h₁, h₂)) htH
    dsimp only [s₂Of, r₂Of] at hu0 hp ⊢
    set g₂ : ℕ := Int.gcd h₂ y
    have hypos : 0 < y := lt_of_lt_of_le (show 0 < m by omega) (Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1).1
    have hg₂_pos : 0 < g₂ := Nat.pos_of_ne_zero fun h0 =>
      (by omega : (y : ℤ) ≠ 0) (Int.gcd_eq_zero_iff.mp h0).2
    have hg₂_y : g₂ ∣ y := Int.ofNat_dvd.mp (Int.gcd_dvd_right h₂ y)
    have hg₂_h : (g₂ : ℤ) ∣ h₂ := Int.gcd_dvd_left h₂ y
    set s₂ : ℕ := y / g₂
    set r₂ : ℤ := h₂ / (g₂ : ℤ)
    have hy_eq : y = g₂ * s₂ := (Nat.mul_div_cancel' hg₂_y).symm
    have hh₂_eq : h₂ = (g₂ : ℤ) * r₂ := (Int.mul_ediv_cancel' hg₂_h).symm
    have hs₂_pos : 1 ≤ s₂ := Nat.pos_of_mul_pos_left (hy_eq ▸ hypos)
    have hcop : IsCoprime r₂ (s₂ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Int.gcd r₂ s₂).minFac
      have hpp : p.Prime := Nat.minFac_prime hne
      have hp1 : (p : ℤ) ∣ r₂ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)) (Int.gcd_dvd_left r₂ s₂)
      have hp2 : (p : ℤ) ∣ (s₂ : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)) (Int.gcd_dvd_right r₂ s₂)
      have hd1 : ((g₂ * p : ℕ) : ℤ) ∣ h₂ := by
        rw [hh₂_eq, Nat.cast_mul]; exact mul_dvd_mul_left (g₂ : ℤ) hp1
      have hd2 : ((g₂ * p : ℕ) : ℤ) ∣ (y : ℤ) := by
        rw [hy_eq, Nat.cast_mul, Nat.cast_mul]; exact mul_dvd_mul_left (g₂ : ℤ) hp2
      have hle := Nat.le_of_dvd hg₂_pos (Int.dvd_gcd hd1 hd2)
      nlinarith [hpp.one_lt]
    set v := (hitV D) ((q, y), (h₁, h₂))
    have hu_eq : (D : ℤ) * (h₁ * (y : ℤ) - h₂ * (q : ℤ)) = v * (q : ℤ) * (y : ℤ) := by
      simp only [hitU] at hu0; linarith
    have hs₂_dvd : s₂ ∣ D * q := by
      have h1 : (s₂ : ℤ) * ((D : ℤ) * h₁ - v * (q : ℤ)) = ((D * q : ℕ) : ℤ) * r₂ := by
        have hmul : (g₂ : ℤ) * ((s₂ : ℤ) * ((D : ℤ) * h₁ - v * (q : ℤ)) - ((D * q : ℕ) : ℤ) * r₂) = 0 := by
          have hyz : (y : ℤ) = (g₂ : ℤ) * s₂ := by exact_mod_cast hy_eq
          push_cast; linear_combination hu_eq - ((D : ℤ) * h₁ - v * q) * hyz + (D : ℤ) * q * hh₂_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by omega))
      exact Int.ofNat_dvd.mp (hcop.symm.dvd_of_dvd_mul_right ⟨(D : ℤ) * h₁ - v * q, h1.symm⟩)
    have hr₂_mem : r₂ ∈ freqSet s₂ T := by
      rcases Finset.mem_erase.mp hh₂ with ⟨hne, hI⟩
      rcases Finset.mem_Icc.mp hI with ⟨hlo, hhi⟩
      refine Finset.mem_erase.mpr ⟨fun h0 => hne (by rw [hh₂_eq, h0, mul_zero]), Finset.mem_Icc.mpr ?_⟩
      rw [hh₂_eq, hy_eq] at hlo hhi
      have hg0 : (0 : ℤ) < g₂ := by omega
      push_cast at hlo hhi ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    have hys₂ : y / s₂ = g₂ := by rw [hy_eq, Nat.mul_div_cancel _ hs₂_pos]
    have hineq : |((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y : ℝ) ^ 2 + 1)) +
        (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X := by
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1).1; omega)
      have hypos' : (0 : ℝ) < y := Nat.cast_pos.mpr hypos
      have hs₂pos' : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂_pos
      have hh₂_div : (h₂ : ℝ) / y = (r₂ : ℝ) / s₂ := by
        have h1 : (h₂ : ℝ) = (g₂ : ℝ) * r₂ := by exact_mod_cast hh₂_eq
        have h2 : (y : ℝ) = (g₂ : ℝ) * s₂ := by exact_mod_cast hy_eq
        have hgpos' : (0 : ℝ) < g₂ := Nat.cast_pos.mpr hg₂_pos
        rw [h1, h2]; field_simp
      have hh₁_div : (h₁ : ℝ) / q = (r₂ : ℝ) / s₂ + (v : ℝ) / D := by
        rw [← hh₂_div]
        have hr : (D : ℝ) * ((h₁ : ℝ) * y - (h₂ : ℝ) * q) = (v : ℝ) * q * y := by exact_mod_cast hu_eq
        field_simp; linarith
      have heq : ((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y : ℝ) ^ 2 + 1)) +
          (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1)) =
          -((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1) - (v : ℝ) / D) := by
        have h1r : (h₁ : ℝ) = (q : ℝ) * ((r₂ : ℝ) / s₂ + (v : ℝ) / D) := by rw [← hh₁_div]; field_simp
        have h2r : (h₂ : ℝ) = (y : ℝ) * ((r₂ : ℝ) / s₂) := by rw [← hh₂_div]; field_simp
        rw [h1r, h2r]; field_simp; ring
      rw [heq, abs_neg]; exact hp.2.2.1
    exact ⟨hs₂_pos, hs₂_dvd, hr₂_mem, ⟨g₂, by rw [hy_eq, mul_comm]⟩,
      by rw [hys₂, hh₂_eq], hineq⟩
  exact hA_prop

private lemma inv_sq_add_one_sub (a b : ℝ) :
    1 / (a ^ 2 + 1) - 1 / (b ^ 2 + 1) = (b - a) * (b + a) / ((a ^ 2 + 1) * (b ^ 2 + 1)) := by
  have ha : a ^ 2 + 1 ≠ 0 := by positivity
  have hb : b ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma caseA1_diam_le {s₂ y₁ y₂ m M T X : ℕ} {r₂ : ℤ}
    (hs₂p : (0 : ℝ) < s₂) (hm_pos_r : (0 : ℝ) < m) (hM1 : (1 : ℝ) ≤ M) (hXpos : (0 : ℝ) < X)
    (hT_nn : (0 : ℝ) ≤ T)
    (hr₂_ne : r₂ ≠ 0) (hy1I : m ≤ y₁ ∧ y₁ ≤ M) (hy2I : m ≤ y₂ ∧ y₂ ≤ M)
    (hM4 : (T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((30 : ℝ) / 10000))
    (hdiff : (|(r₂ : ℝ)| / s₂) * |1 / ((y₁ : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)| ≤ 2 * (T : ℝ) / X) :
    |((y₁ : ℤ) : ℝ) - ((y₂ : ℤ) : ℝ)| ≤ 4 * (s₂ : ℝ) * (X : ℝ) ^ ((30 : ℝ) / 10000) := by
  have _ := hT_nn
  have hr₂1 : (1 : ℝ) ≤ |(r₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hr₂_ne
  have hinv : |1 / ((y₁ : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)| ≤ 2 * (s₂ : ℝ) * T / X := by
    have h0 := (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr₂1 hs₂p.le) (abs_nonneg _)).trans hdiff
    rw [one_div, inv_mul_le_iff₀ hs₂p] at h0
    linarith [show (s₂ : ℝ) * (2 * (T : ℝ) / X) = 2 * (s₂ : ℝ) * T / X by ring]
  have hsum_ge : 2 * (m : ℝ) ≤ (y₁ : ℝ) + y₂ := by
    linarith [show (m : ℝ) ≤ y₁ from Nat.cast_le.mpr hy1I.1, show (m : ℝ) ≤ y₂ from Nat.cast_le.mpr hy2I.1]
  have hsub_eq : |1 / ((y₁ : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)| =
      |(y₁ : ℝ) - y₂| * ((y₁ : ℝ) + y₂) / (((y₁ : ℝ) ^ 2 + 1) * ((y₂ : ℝ) ^ 2 + 1)) := by
    have he : 1 / ((y₁ : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1) =
        -(((y₁ : ℝ) - y₂) * ((y₁ : ℝ) + y₂)) / (((y₁ : ℝ) ^ 2 + 1) * ((y₂ : ℝ) ^ 2 + 1)) := by
      rw [inv_sq_add_one_sub]; ring
    rw [he, abs_div, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < (y₁ : ℝ) + y₂ by linarith),
      abs_of_pos (show (0 : ℝ) < ((y₁ : ℝ) ^ 2 + 1) * ((y₂ : ℝ) ^ 2 + 1) by positivity)]
  rw [hsub_eq, div_le_iff₀ (by positivity)] at hinv
  have hd_le : ((y₁ : ℝ) ^ 2 + 1) * ((y₂ : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 4 := by
    have h1 : (y₁ : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith [show (y₁ : ℝ) ≤ M from Nat.cast_le.mpr hy1I.2]
    have h2 : (y₂ : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith [show (y₂ : ℝ) ≤ M from Nat.cast_le.mpr hy2I.2]
    nlinarith
  have hprod : |(y₁ : ℝ) - y₂| * (2 * (m : ℝ)) ≤ (2 * (s₂ : ℝ) * T / X) * (4 * (M : ℝ) ^ 4) :=
    (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans
      (hinv.trans (mul_le_mul_of_nonneg_left hd_le (by positivity)))
  have hmx : |(y₁ : ℝ) - y₂| * ((m : ℝ) * X) ≤ 4 * (s₂ : ℝ) * ((T : ℝ) * (M : ℝ) ^ 4) := by
    have h' := mul_le_mul_of_nonneg_right hprod hXpos.le
    have hrhs : (2 * (s₂ : ℝ) * T / X) * (4 * (M : ℝ) ^ 4) * X =
        8 * (s₂ : ℝ) * ((T : ℝ) * (M : ℝ) ^ 4) := by field_simp; ring
    linarith
  have h1 : |(y₁ : ℝ) - y₂| ≤ 4 * (s₂ : ℝ) * ((T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X)) :=
    ((le_div_iff₀ (mul_pos hm_pos_r hXpos)).mpr hmx).trans_eq (by ring)
  push_cast
  exact h1.trans (mul_le_mul_of_nonneg_left hM4 (by positivity))

private lemma caseA1_diam_le' {s₂ y₁ y₂ q D m M T X : ℕ} {r₂ v : ℤ}
    (hs₂p : (0 : ℝ) < s₂) (hm_pos_r : (0 : ℝ) < m) (hM1 : (1 : ℝ) ≤ M) (hXpos : (0 : ℝ) < X)
    (hT_nn : (0 : ℝ) ≤ T) (hr₂_ne : r₂ ≠ 0) (hy1I : m ≤ y₁ ∧ y₁ ≤ M) (hy2I : m ≤ y₂ ∧ y₂ ≤ M)
    (hM4 : (T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((30 : ℝ) / 10000))
    (hin1 : |((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y₁ : ℝ) ^ 2 + 1)) +
      (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X)
    (hin2 : |((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)) +
      (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X) :
    |((y₁ : ℤ) : ℝ) - ((y₂ : ℤ) : ℝ)| ≤ 4 * (s₂ : ℝ) * (X : ℝ) ^ ((30 : ℝ) / 10000) := by
  refine caseA1_diam_le hs₂p hm_pos_r hM1 hXpos hT_nn hr₂_ne hy1I hy2I hM4 ?_
  rw [← abs_of_pos hs₂p, ← abs_div, ← abs_mul]
  have heq : ((r₂ : ℝ) / s₂) * (1 / ((y₁ : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)) =
      (((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y₂ : ℝ) ^ 2 + 1)) +
        (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))) -
      (((r₂ : ℝ) / s₂) * (1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y₁ : ℝ) ^ 2 + 1)) +
        (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [show (T : ℝ) / X + (T : ℝ) / X = 2 * (T : ℝ) / X by ring])

private lemma caseA2_diam_le {D q y s₂ m M T X : ℕ} {a b : ℤ}
    (hD : 1 ≤ D) (hs₂p : (0 : ℝ) < s₂) (hm_pos_r : (0 : ℝ) < m) (hM1 : (1 : ℝ) ≤ M) (hXpos : (0 : ℝ) < X)
    (hT_nn : (0 : ℝ) ≤ T) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000))
    (hqI : m ≤ q ∧ q ≤ M) (hyI : m ≤ y ∧ y ≤ M) (hqy : q < y)
    (hyq_ge : (s₂ : ℝ) ≤ (D : ℝ) * ((y : ℝ) - (q : ℝ)))
    (hM4 : (T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((30 : ℝ) / 10000))
    (hdiff : |(a : ℝ) - (b : ℝ)| * ((1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y : ℝ) ^ 2 + 1)) / s₂) ≤ 2 * (T : ℝ) / X) :
    |(a : ℝ) - (b : ℝ)| ≤ 4 * (X : ℝ) ^ ((32 : ℝ) / 10000) := by
  have _ := hT_nn
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  set δ : ℝ := 1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y : ℝ) ^ 2 + 1)
  have hδ_ge : ((y : ℝ) - q) * (2 * (m : ℝ)) / (4 * (M : ℝ) ^ 4) ≤ δ := by
    rw [show δ = ((y : ℝ) - q) * ((y : ℝ) + q) / (((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1)) from inv_sq_add_one_sub _ _,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 4 := by
      have h1a : (q : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith [show (q : ℝ) ≤ M from Nat.cast_le.mpr hqI.2]
      have h1b : (y : ℝ) ^ 2 + 1 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith [show (y : ℝ) ≤ M from Nat.cast_le.mpr hyI.2]
      nlinarith
    have h2 : 2 * (m : ℝ) ≤ (y : ℝ) + q := by
      linarith [show (m : ℝ) ≤ q from Nat.cast_le.mpr hqI.1, show (m : ℝ) ≤ y from Nat.cast_le.mpr hyI.1]
    have hyq_nn : (0 : ℝ) ≤ (y : ℝ) - q := sub_nonneg.mpr (Nat.cast_le.mpr hqy.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hyq_nn) h1 (by positivity) (by positivity)
  have hδs_ge : (m : ℝ) / (2 * (D : ℝ) * (M : ℝ) ^ 4) ≤ δ / (s₂ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hs₂p]
    have hM40 : (M : ℝ) ^ 4 ≠ 0 := by positivity
    calc (m : ℝ) * s₂ ≤ (m : ℝ) * ((D : ℝ) * ((y : ℝ) - q)) := mul_le_mul_of_nonneg_left hyq_ge hm_pos_r.le
      _ = (((y : ℝ) - q) * (2 * (m : ℝ)) / (4 * (M : ℝ) ^ 4)) * (2 * (D : ℝ) * (M : ℝ) ^ 4) := by field_simp; ring
      _ ≤ δ * (2 * (D : ℝ) * (M : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hδ_ge (by positivity)
  have h0 := (mul_le_mul_of_nonneg_left hδs_ge (abs_nonneg _)).trans hdiff
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h0
  have h1 : |(a : ℝ) - (b : ℝ)| ≤ 4 * (D : ℝ) * ((T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X)) :=
    ((le_div_iff₀ hm_pos_r).mpr (show |(a : ℝ) - (b : ℝ)| * m ≤ (2 * (T : ℝ) / X) * (2 * (D : ℝ) * (M : ℝ) ^ 4) by linarith)).trans_eq
      (by simp only [div_eq_mul_inv, mul_inv]; ring)
  calc |(a : ℝ) - (b : ℝ)| ≤ 4 * (D : ℝ) * ((T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X)) := h1
    _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((30 : ℝ) / 10000) := by gcongr
    _ = 4 * (X : ℝ) ^ ((32 : ℝ) / 10000) := by rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num

private lemma card_filter_dvd_mul_le (B : Finset ℕ) {D m M s₂ : ℕ}
    (hD : 1 ≤ D) (hm_pos : 1 ≤ m) (hB : B = (Finset.Icc m M).filter Squarefree) (hs₂p : 0 < s₂) :
    ((B.filter (fun q => s₂ ∣ D * q)).card : ℝ) ≤ (D : ℝ) * (M : ℝ) / (s₂ : ℝ) := by
  have hg0 : 0 < Nat.gcd s₂ D := Nat.gcd_pos_of_pos_left D hs₂p
  set d := s₂ / Nat.gcd s₂ D
  have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hs₂p (Nat.gcd_dvd_left _ _)) hg0
  have hdpos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hsub : B.filter (fun q => s₂ ∣ D * q) ⊆ (Finset.Icc 1 M).filter (d ∣ ·) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqB, k, hk⟩
    rw [hB] at hqB
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos.trans hqI.1, hqI.2⟩, ?_⟩
    have hcop : d.Coprime (D / Nat.gcd s₂ D) := Nat.coprime_div_gcd_div_gcd hg0
    refine hcop.dvd_of_dvd_mul_left ⟨k, Nat.eq_of_mul_eq_mul_left hg0 ?_⟩
    calc Nat.gcd s₂ D * (D / Nat.gcd s₂ D * q)
        = (Nat.gcd s₂ D * (D / Nat.gcd s₂ D)) * q := by ring
      _ = D * q := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right s₂ D)]
      _ = s₂ * k := hk
      _ = (Nat.gcd s₂ D * d) * k := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left s₂ D)]
      _ = Nat.gcd s₂ D * (d * k) := by ring
  have hcnt : ((Finset.Icc 1 M).filter (d ∣ ·)).card ≤ M / d := by
    calc ((Finset.Icc 1 M).filter (d ∣ ·)).card ≤ (Finset.Icc 1 (M / d)).card :=
          Finset.card_le_card_of_injOn (fun q => q / d)
            (fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqI, k, rfl⟩
              rcases Finset.mem_Icc.mp hqI with ⟨h1, h2⟩
              change d * k / d ∈ _; rw [Nat.mul_div_cancel_left k hdpos]
              exact Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)⟩)
            (fun q₁ h₁ q₂ h₂ he => by
              rcases (Finset.mem_filter.mp h₁).2 with ⟨k₁, rfl⟩
              rcases (Finset.mem_filter.mp h₂).2 with ⟨k₂, rfl⟩
              dsimp only at he
              rw [Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos] at he
              rw [he])
      _ = M / d := by simp
  have hs₂_le : (s₂ : ℝ) ≤ (D : ℝ) * d := by
    have h1 : s₂ ≤ D * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s₂ D)).symm.trans_le
      (Nat.mul_le_mul_right d (Nat.le_of_dvd hD (Nat.gcd_dvd_right s₂ D)))
    exact_mod_cast h1
  have hs₂p_r : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂p
  calc ((B.filter (fun q => s₂ ∣ D * q)).card : ℝ)
      ≤ ((M / d : ℕ) : ℝ) := Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hcnt)
    _ ≤ (M : ℝ) / d := Nat.cast_div_le
    _ ≤ (D : ℝ) * (M : ℝ) / s₂ := by
        rw [div_le_div_iff₀ hdpos_r hs₂p_r]
        calc (M : ℝ) * s₂ ≤ (M : ℝ) * ((D : ℝ) * d) := mul_le_mul_of_nonneg_left hs₂_le (Nat.cast_nonneg _)
          _ = (D : ℝ) * M * d := by ring

private lemma card_idxA1_le (B : Finset ℕ) {D m M T V S₀ : ℕ}
    (hD : 1 ≤ D) (hm_pos : 1 ≤ m) (hB : B = (Finset.Icc m M).filter Squarefree) :
    (((Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ Finset.Icc 1 S₀).sigma
      (fun p => freqSet p.2 T ×ˢ (B.filter (fun q => p.2 ∣ D * q)))).card : ℝ) ≤
      ((2 * (V : ℝ) + 1) * (S₀ : ℝ)) * (2 * (D : ℝ) * (T : ℝ) * (M : ℝ)) := by
  simp only [Finset.card_sigma, Finset.card_product, Nat.cast_sum, Nat.cast_mul]
  have hstep : ∀ p ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ Finset.Icc 1 S₀,
      ((freqSet p.2 T).card : ℝ) * ((B.filter (fun q => p.2 ∣ D * q)).card : ℝ) ≤
        2 * (D : ℝ) * (T : ℝ) * (M : ℝ) := by
    rintro ⟨_, s₂⟩ hp
    have hs₂p : 1 ≤ s₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hs₂p_r : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂p
    have hfc : ((freqSet s₂ T).card : ℝ) = 2 * (s₂ : ℝ) * T := by
      have hc : (freqSet s₂ T).card = 2 * (s₂ * T) := by
        rw [freqSet, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
        omega
      rw [hc]; push_cast; ring
    have hq := card_filter_dvd_mul_le B hD hm_pos hB hs₂p
    calc ((freqSet s₂ T).card : ℝ) * ((B.filter (fun q => s₂ ∣ D * q)).card : ℝ)
        ≤ (2 * (s₂ : ℝ) * T) * ((D : ℝ) * (M : ℝ) / s₂) :=
          mul_le_mul hfc.le hq (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (D : ℝ) * (T : ℝ) * (M : ℝ)) * ((s₂ : ℝ) / s₂) := by ring
      _ = 2 * (D : ℝ) * (T : ℝ) * (M : ℝ) := by rw [div_self hs₂p_r.ne', mul_one]
  refine (Finset.sum_le_sum hstep).trans ?_
  simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, Nat.card_Icc, add_tsub_cancel_right]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (card_Icc_sym_le V) (Nat.cast_nonneg _)) (by positivity)

private lemma card_hitSet_caseA1 {X D : ℕ}
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    (((hitSet X D).filter (fun t => hitU D t = 0 ∧ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊)).card : ℝ) ≤
      10 ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hh₁_uniq := hitSet_h1_uniq hX1 hXbig hD
  set S₀ : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
  let s₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℕ := fun t => t.1.2 / Int.gcd t.2.2 t.1.2
  let r₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℤ := fun t => t.2.2 / (Int.gcd t.2.2 t.1.2 : ℤ)
  have hA_prop : ∀ t ∈ (hitSet X D).filter (fun t => hitU D t = 0),
      1 ≤ s₂Of t ∧ s₂Of t ∣ D * t.1.1 ∧ r₂Of t ∈ freqSet (s₂Of t) T ∧ s₂Of t ∣ t.1.2 ∧
      t.2.2 = ((t.1.2 / s₂Of t : ℕ) : ℤ) * r₂Of t ∧
      |((r₂Of t : ℝ) / s₂Of t) * (1 / ((t.1.1 : ℝ) ^ 2 + 1) - 1 / ((t.1.2 : ℝ) ^ 2 + 1)) +
        (hitV D t : ℝ) / ((D : ℝ) * ((t.1.1 : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X := by
    have h := hitSet_caseA_prop hX1 hXbig hD hDle; rw [hT_eq] at h; exact h
  generalize hH_gen : hitSet X D = H_hit at *
  generalize hv_gen : hitV D = vOf at *
  generalize hu_gen : hitU D = uOf at *
  clear hH_gen hv_gen hu_gen
  let H_A := H_hit.filter (fun t => uOf t = 0)
  let H_A1 := H_A.filter (fun t => s₂Of t ≤ S₀)
  have hM4 : (T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((30 : ℝ) / 10000) := by
    rw [div_le_iff₀ (by positivity)]
    have hM4' : (M : ℝ) ^ 4 ≤ (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) := by
      calc (M : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 4 := by gcongr
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    calc (T : ℝ) * (M : ℝ) ^ 4
        ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) * (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) := by gcongr
      _ = (X : ℝ) ^ ((30 : ℝ) / 10000) * ((2 * (X : ℝ) ^ ((1 : ℝ) / 3)) * X) := by
          have : (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) =
              (X : ℝ) ^ ((30 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          rw [mul_assoc, this, Real.rpow_one]; ring
      _ ≤ (X : ℝ) ^ ((30 : ℝ) / 10000) * ((m : ℝ) * X) := by gcongr
  have h2V1 : 2 * (V : ℝ) + 1 ≤ 13 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by
    linarith [hV_le, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 12 / 10000 by norm_num)]
  -- Subcase A1
  have hA1 : (H_A1.card : ℝ) ≤ 10 ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
    let idxA1 := (Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ Finset.Icc 1 S₀).sigma
      (fun p => freqSet p.2 T ×ˢ (B.filter (fun q => p.2 ∣ D * q)))
    let projA1 : (ℕ × ℕ) × (ℤ × ℤ) → Σ _ : ℤ × ℕ, ℤ × ℕ :=
      fun t => ⟨((vOf) t, s₂Of t), (r₂Of t, t.1.1)⟩
    have hmaps : ∀ t ∈ H_A1, projA1 t ∈ idxA1 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htA, hsle⟩
      have htH := (Finset.mem_filter.mp htA).1
      have hp := hA_prop t htA
      have hv := (hhit_props t htH).1
      have hqB : t.1.1 ∈ B := by rcases t with ⟨⟨q, y⟩, ⟨h₁, h₂⟩⟩; exact (mem_hit htH).1
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_Icc.mpr ⟨hp.1, hsle⟩⟩,
         Finset.mem_product.mpr ⟨hp.2.2.1, Finset.mem_filter.mpr ⟨hqB, hp.2.1⟩⟩⟩
    have hfib : ∀ idx ∈ idxA1,
        ((H_A1.filter (fun t => projA1 t = idx)).card : ℝ) ≤ 5 * (X : ℝ) ^ ((30 : ℝ) / 10000) := by
      rintro ⟨⟨v, s₂⟩, ⟨r₂, q⟩⟩ hidx
      have hs₂_pos : 1 ≤ s₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hidx).1).2).1
      have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂_pos
      have hr₂_ne : r₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hidx).2).1).1
      set F := H_A1.filter (fun t => projA1 t = ⟨(v, s₂), (r₂, q)⟩)
      have hunpack : ∀ t ∈ F, (vOf) t = v ∧ s₂Of t = s₂ ∧ r₂Of t = r₂ ∧ t.1.1 = q := by
        intro t ht
        have hi := (Finset.mem_filter.mp ht).2
        have h1 := Prod.mk.inj (Sigma.mk.inj hi).1
        have h2 := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hi).2)
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℤ × ℤ) => (t.1.2 : ℤ)) ↑F := by
        intro t₁ ht₁ t₂ ht₂ heq
        rcases hunpack t₁ ht₁ with ⟨hv1, hs1, hr1, hq1⟩
        rcases hunpack t₂ ht₂ with ⟨hv2, hs2, hr2, hq2⟩
        have h1A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
        have h2A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1
        have hy_eq : t₁.1.2 = t₂.1.2 := Int.ofNat.inj heq
        have hh1 := (hA_prop t₁ h1A).2.2.2.2.1; rw [hs1, hr1] at hh1
        have hh2 := (hA_prop t₂ h2A).2.2.2.2.1; rw [hs2, hr2, ← hy_eq] at hh2
        exact hh₁_uniq t₁ (Finset.mem_filter.mp h1A).1 t₂ (Finset.mem_filter.mp h2A).1
          (Prod.ext (hq1.trans hq2.symm) hy_eq) (hh1.trans hh2.symm)
          (hv1.trans hv2.symm) ((Finset.mem_filter.mp h1A).2.trans (Finset.mem_filter.mp h2A).2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      set R : ℝ := 4 * (s₂ : ℝ) * (X : ℝ) ^ ((30 : ℝ) / 10000)
      have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) hs₂p.le) (Real.rpow_nonneg hXpos.le _)
      generalize hIm_gen : F.image (fun t => (t.1.2 : ℤ)) = Im
      refine (card_int_of_dvd_and_diam_le Im s₂ hs₂_pos R hR_nn
        (by
          intro a ha b hb
          rw [← hIm_gen] at ha hb
          rcases Finset.mem_image.mp ha with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨t₂, ht₂, rfl⟩
          have hd1 := (hA_prop t₁ (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1).2.2.2.1
          have hd2 := (hA_prop t₂ (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1).2.2.2.1
          rw [(hunpack t₁ ht₁).2.1] at hd1; rw [(hunpack t₂ ht₂).2.1] at hd2
          exact dvd_sub (Int.natCast_dvd_natCast.mpr hd1) (Int.natCast_dvd_natCast.mpr hd2))
        (by
          intro a ha b hb
          rw [← hIm_gen] at ha hb
          rcases Finset.mem_image.mp ha with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨t₂, ht₂, rfl⟩
          rcases hunpack t₁ ht₁ with ⟨hv1, hs1, hr1, hq1⟩
          rcases hunpack t₂ ht₂ with ⟨hv2, hs2, hr2, hq2⟩
          have h1A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
          have h2A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1
          have hin1 := (hA_prop t₁ h1A).2.2.2.2.2; rw [hv1, hs1, hr1, hq1] at hin1
          have hin2 := (hA_prop t₂ h2A).2.2.2.2.2; rw [hv2, hs2, hr2, hq2] at hin2
          set y₁ := t₁.1.2; set y₂ := t₂.1.2
          have hy1I : m ≤ y₁ ∧ y₁ ≤ M := by
            have hH := (Finset.mem_filter.mp h1A).1
            rcases t₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
            exact Finset.mem_Icc.mp (Finset.mem_filter.mp (mem_hit hH).2.1).1
          have hy2I : m ≤ y₂ ∧ y₂ ≤ M := by
            have hH := (Finset.mem_filter.mp h2A).1
            rcases t₂ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
            exact Finset.mem_Icc.mp (Finset.mem_filter.mp (mem_hit hH).2.1).1
          exact caseA1_diam_le' hs₂p hm_pos_r (Nat.one_le_cast.mpr (by omega)) hXpos hT_pos_r.le
            hr₂_ne hy1I hy2I hM4 hin1 hin2)).trans ?_
      have : R / (s₂ : ℝ) = 4 * (X : ℝ) ^ ((30 : ℝ) / 10000) := by
        dsimp only [R]; rw [mul_right_comm (4 : ℝ), mul_div_cancel_right₀ _ hs₂p.ne']
      rw [this]
      linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 30 / 10000 by norm_num)]
    have hidx_card : (idxA1.card : ℝ) ≤
        ((2 * (V : ℝ) + 1) * (S₀ : ℝ)) * (2 * (D : ℝ) * (T : ℝ) * (M : ℝ)) :=
      card_idxA1_le B hD (by omega) rfl
    have hS₀_le : (S₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
    calc (H_A1.card : ℝ)
        = ∑ idx ∈ idxA1, ((H_A1.filter (fun t => projA1 t = idx)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ (idxA1.card : ℝ) * (5 * (X : ℝ) ^ ((30 : ℝ) / 10000)) :=
          (Finset.sum_le_sum hfib).trans (by simp)
      _ ≤ ((13 * (X : ℝ) ^ ((12 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 6)) *
            (2 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) *
              (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))) *
          (5 * (X : ℝ) ^ ((30 : ℝ) / 10000)) := by
          refine mul_le_mul (hidx_card.trans (mul_le_mul (mul_le_mul h2V1 hS₀_le (by positivity) (by positivity))
            (by gcongr) (by positivity) (by positivity))) le_rfl (by positivity) (by positivity)
      _ = 260 * (X : ℝ) ^ ((1 : ℝ) / 2 + 59 / 10000) := by
          have he : (X : ℝ) ^ ((12 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 6) *
              (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000) *
              (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) * (X : ℝ) ^ ((30 : ℝ) / 10000) =
              (X : ℝ) ^ ((1 : ℝ) / 2 + 59 / 10000) := by
            simp only [← Real.rpow_add hXpos]; norm_num
          linear_combination 260 * he
      _ ≤ 10 ^ 4 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
          mul_le_mul (by norm_num : (260 : ℝ) ≤ 10 ^ 4)
            (rpow_mono (by norm_num)) (Real.rpow_nonneg hXpos.le _) (by norm_num)
  have heqA1 : (H_hit).filter (fun t => uOf t = 0 ∧ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀) = H_A1 := by
    ext t; simp only [H_A1, H_A, s₂Of, Finset.mem_filter, and_assoc]
  rw [heqA1]; exact hA1

private lemma card_hitSet_caseA2 {X D : ℕ} {C_div : ℝ} (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    (((hitSet X D).filter (fun t => hitU D t = 0 ∧ ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊ < t.1.2 / Int.gcd t.2.2 t.1.2)).card : ℝ) ≤
      10 ^ 4 * C_div * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hh₁_uniq := hitSet_h1_uniq hX1 hXbig hD
  set H_A := (hitSet X D).filter (fun t => (hitU D) t = 0)
  set S₀ : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
  let s₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℕ := fun t => t.1.2 / Int.gcd t.2.2 t.1.2
  let r₂Of : (ℕ × ℕ) × (ℤ × ℤ) → ℤ := fun t => t.2.2 / (Int.gcd t.2.2 t.1.2 : ℤ)
  let H_A1 := H_A.filter (fun t => s₂Of t ≤ S₀)
  let H_A2 := H_A.filter (fun t => S₀ < s₂Of t)
  have hAsplit : (H_A.card : ℝ) ≤ (H_A1.card : ℝ) + (H_A2.card : ℝ) := by
    have : H_A.card = H_A1.card + H_A2.card := by
      have heq : H_A.filter (fun t => ¬ s₂Of t ≤ S₀) = H_A2 := by
        ext t; simp only [H_A2, Finset.mem_filter, not_le]
      rw [← heq, Finset.card_filter_add_card_filter_not]
    exact_mod_cast this.le
  have hA_prop : ∀ t ∈ H_A,
      1 ≤ s₂Of t ∧ s₂Of t ∣ D * t.1.1 ∧ r₂Of t ∈ freqSet (s₂Of t) T ∧ s₂Of t ∣ t.1.2 ∧
      t.2.2 = ((t.1.2 / s₂Of t : ℕ) : ℤ) * r₂Of t ∧
      |((r₂Of t : ℝ) / s₂Of t) * (1 / ((t.1.1 : ℝ) ^ 2 + 1) - 1 / ((t.1.2 : ℝ) ^ 2 + 1)) +
        (hitV D t : ℝ) / ((D : ℝ) * ((t.1.1 : ℝ) ^ 2 + 1))| ≤ (T : ℝ) / X := by
    have h := hitSet_caseA_prop hX1 hXbig hD hDle; rw [hT_eq] at h; exact h
  have hM4 : (T : ℝ) * (M : ℝ) ^ 4 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((30 : ℝ) / 10000) := by
    rw [div_le_iff₀ (by positivity)]
    have hM4' : (M : ℝ) ^ 4 ≤ (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) := by
      calc (M : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 4 := by gcongr
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    calc (T : ℝ) * (M : ℝ) ^ 4
        ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) * (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) := by gcongr
      _ = (X : ℝ) ^ ((30 : ℝ) / 10000) * ((2 * (X : ℝ) ^ ((1 : ℝ) / 3)) * X) := by
          have : (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((4 : ℝ) / 3 + 20 / 10000) =
              (X : ℝ) ^ ((30 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          rw [mul_assoc, this, Real.rpow_one]; ring
      _ ≤ (X : ℝ) ^ ((30 : ℝ) / 10000) * ((m : ℝ) * X) := by gcongr
  have h2V1 : 2 * (V : ℝ) + 1 ≤ 13 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by
    linarith [hV_le, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 12 / 10000 by norm_num)]
  -- Subcase A2
  have hA2 : (H_A2.card : ℝ) ≤ 10 ^ 4 * C_div * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
    let idxA2 := (Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ B).sigma
      (fun p => ((D * p.2).divisors.filter (fun s₂ => S₀ < s₂)).sigma
        (fun s₂ => Finset.Icc 1 (M / s₂)))
    let projA2 : (ℕ × ℕ) × (ℤ × ℤ) → Σ _ : ℤ × ℕ, Σ _ : ℕ, ℕ :=
      fun t => ⟨((hitV D) t, t.1.1), ⟨s₂Of t, t.1.2 / s₂Of t⟩⟩
    have hmaps : ∀ t ∈ H_A2, projA2 t ∈ idxA2 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htA, hsgt⟩
      have htH := (Finset.mem_filter.mp htA).1
      have hp := hA_prop t htA
      have hv := (hhit_props t htH).1
      rcases t with ⟨⟨q, y⟩, ⟨h₁, h₂⟩⟩
      rcases mem_hit htH with ⟨hqB, hyB, _, _, _, _⟩
      have hqpos : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1).1; omega
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1
      have hg_pos : 1 ≤ y / s₂Of ((q, y), (h₁, h₂)) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.2.2.1) hp.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hv, hqB⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hp.2.1, (Nat.mul_pos hD hqpos).ne'⟩, hsgt⟩,
         Finset.mem_Icc.mpr ⟨hg_pos, Nat.div_le_div_right hyI.2⟩⟩⟩
    have hfib : ∀ idx ∈ idxA2,
        ((H_A2.filter (fun t => projA2 t = idx)).card : ℝ) ≤ 5 * (X : ℝ) ^ ((32 : ℝ) / 10000) := by
      rintro ⟨⟨v, q⟩, ⟨s₂, g₂⟩⟩ _
      set y := g₂ * s₂
      set F := H_A2.filter (fun t => projA2 t = ⟨(v, q), ⟨s₂, g₂⟩⟩)
      have hunp : ∀ t ∈ F, (hitV D) t = v ∧ t.1.1 = q ∧ s₂Of t = s₂ ∧ t.1.2 / s₂Of t = g₂ ∧ t.1.2 = y := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htA2, hi⟩
        have h1 := Prod.mk.inj (Sigma.mk.inj hi).1
        have hsig : (⟨s₂Of t, t.1.2 / s₂Of t⟩ : Σ _ : ℕ, ℕ) = ⟨s₂, g₂⟩ := eq_of_heq (Sigma.mk.inj hi).2
        have hs : s₂Of t = s₂ := (Sigma.mk.inj hsig).1
        have hg : t.1.2 / s₂Of t = g₂ := eq_of_heq (Sigma.mk.inj hsig).2
        have hy : t.1.2 = y := by
          have h : t.1.2 / s₂Of t * s₂Of t = t.1.2 := Nat.div_mul_cancel (hA_prop t (Finset.mem_filter.mp htA2).1).2.2.2.1
          rw [hg, hs] at h; exact h.symm
        exact ⟨h1.1, h1.2, hs, hg, hy⟩
      have hinj : Set.InjOn r₂Of ↑F := by
        intro t₁ ht₁ t₂ ht₂ heq
        rcases hunp t₁ ht₁ with ⟨hv1, hq1, _, hg1, hy1⟩
        rcases hunp t₂ ht₂ with ⟨hv2, hq2, _, hg2, hy2⟩
        have h1A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
        have h2A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1
        have hh1 := (hA_prop t₁ h1A).2.2.2.2.1; rw [hg1, heq] at hh1
        have hh2 := (hA_prop t₂ h2A).2.2.2.2.1; rw [hg2] at hh2
        exact hh₁_uniq t₁ (Finset.mem_filter.mp h1A).1 t₂ (Finset.mem_filter.mp h2A).1
          (Prod.ext (hq1.trans hq2.symm) (hy1.trans hy2.symm)) (hh1.trans hh2.symm)
          (hv1.trans hv2.symm) ((Finset.mem_filter.mp h1A).2.trans (Finset.mem_filter.mp h2A).2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      refine (card_int_of_diam_le (F.image r₂Of) (4 * (X : ℝ) ^ ((32 : ℝ) / 10000)) (by positivity) ?_).trans
        (by linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 32 / 10000 by norm_num)])
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t₂, ht₂, rfl⟩
      rcases hunp t₁ ht₁ with ⟨hv1, hq1, hs1, _, hy1⟩
      rcases hunp t₂ ht₂ with ⟨hv2, hq2, hs2, _, hy2⟩
      have h1A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
      have h2A := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).1
      have hp1 := hA_prop t₁ h1A; have hp2 := hA_prop t₂ h2A
      have hin1 := hp1.2.2.2.2.2; rw [hv1, hs1, hq1, hy1] at hin1
      have hin2 := hp2.2.2.2.2.2; rw [hv2, hs2, hq2, hy2] at hin2
      have hqByB : q ∈ B ∧ y ∈ B ∧ q < y := by
        have hH := (Finset.mem_filter.mp h1A).1
        rcases t₁ with ⟨⟨q₁, y₁⟩, ⟨_, _⟩⟩
        dsimp only at hq1 hy1; subst hq1; subst hy1
        rcases mem_hit hH with ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqByB.1).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqByB.2.1).1
      have hqy := hqByB.2.2
      have hs₂_dvd : s₂ ∣ D * q := by have h := hp1.2.1; rwa [hs1, hq1] at h
      have hs₂_pos : 1 ≤ s₂ := hs1 ▸ hp1.1
      have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂_pos
      have hyq_ge : (s₂ : ℝ) ≤ (D : ℝ) * ((y : ℝ) - (q : ℝ)) := by
        have hd_diff : s₂ ∣ D * y - D * q :=
          Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left s₂ g₂) D) hs₂_dvd
        have hle : s₂ ≤ D * (y - q) := by
          rw [Nat.mul_sub]
          exact Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hqy hD)) hd_diff
        have hr : (s₂ : ℝ) ≤ ((D * (y - q) : ℕ) : ℝ) := Nat.cast_le.mpr hle
        rwa [Nat.cast_mul, Nat.cast_sub hqy.le] at hr
      set δ : ℝ := 1 / ((q : ℝ) ^ 2 + 1) - 1 / ((y : ℝ) ^ 2 + 1)
      have hδ_pos : 0 < δ := sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
        (by have : (q : ℝ) < y := Nat.cast_lt.mpr hqy; nlinarith [show (0 : ℝ) ≤ q by positivity]))
      have hdiff : |(r₂Of t₁ : ℝ) - (r₂Of t₂ : ℝ)| * (δ / s₂) ≤ 2 * (T : ℝ) / X := by
        rw [← abs_of_pos (div_pos hδ_pos hs₂p), ← abs_mul]
        set cc := (v : ℝ) / ((D : ℝ) * ((q : ℝ) ^ 2 + 1))
        have : ((r₂Of t₁ : ℝ) - (r₂Of t₂ : ℝ)) * (δ / s₂) =
            (((r₂Of t₁ : ℝ) / s₂) * δ + cc) - (((r₂Of t₂ : ℝ) / s₂) * δ + cc) := by ring
        rw [this]; exact (abs_sub _ _).trans (by linarith [show (T : ℝ) / X + (T : ℝ) / X = 2 * (T : ℝ) / X by ring])
      exact caseA2_diam_le hD hs₂p hm_pos_r (Nat.one_le_cast.mpr (by omega)) hXpos hT_pos_r.le hDle hqI hyI hqy hyq_ge hM4 hdiff
    have hS₀_pos : (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 6) ≤ ((S₀ + 1 : ℕ) : ℝ) := by
      have := (Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 6))).le
      push_cast at this ⊢; linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) by positivity]
    have hidx2 : (idxA2.card : ℝ) ≤
        (2 * (V : ℝ) + 1) * (M : ℝ) * (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) *
          (2 * (M : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 6)) := by
      simp only [idxA2, Finset.card_sigma, Nat.cast_sum]
      have hstep1 : ∀ p ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ B,
          (∑ s₂ ∈ (D * p.2).divisors.filter (fun s₂ => S₀ < s₂), ((Finset.Icc 1 (M / s₂)).card : ℝ)) ≤
            (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) * (2 * (M : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 6)) := by
        rintro ⟨_, q⟩ hp
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        have hDq1 : 1 ≤ D * q := Nat.mul_pos hD (by omega)
        have hDq_le : ((D * q : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast
          calc (D : ℝ) * q ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) :=
                mul_le_mul hDle ((Nat.cast_le.mpr hqI.2).trans hM_le) (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) ^ ((1 : ℝ) / 3 + 7 / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
            _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
            _ = (X : ℝ) := Real.rpow_one _
        have hdiv_cnt : (((D * q).divisors.filter (fun s₂ => S₀ < s₂)).card : ℝ) ≤
            C_div * (X : ℝ) ^ ((1 : ℝ) / 4000) :=
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ((hCdiv (D * q) hDq1).trans (by gcongr))
        have hterm : ∀ s₂ ∈ (D * q).divisors.filter (fun s₂ => S₀ < s₂),
            ((Finset.Icc 1 (M / s₂)).card : ℝ) ≤ 2 * (M : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 6) := by
          intro s₂ hs₂
          have hsgt : S₀ + 1 ≤ s₂ := (Finset.mem_filter.mp hs₂).2
          have hs_ge : (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 6) ≤ (s₂ : ℝ) :=
            hS₀_pos.trans (Nat.cast_le.mpr hsgt)
          calc ((Finset.Icc 1 (M / s₂)).card : ℝ) = ((M / s₂ : ℕ) : ℝ) := by simp
            _ ≤ (M : ℝ) / s₂ := Nat.cast_div_le
            _ ≤ (M : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 6)) :=
                div_le_div_of_nonneg_left hM_pos_r.le (by positivity) hs_ge
            _ = 2 * (M : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 6) := by ring
        exact ((Finset.sum_le_sum hterm).trans (by simp)).trans
          (mul_le_mul_of_nonneg_right hdiv_cnt (by positivity))
      refine ((Finset.sum_le_sum hstep1).trans_eq
        (by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul])).trans ?_
      refine (mul_le_mul (mul_le_mul (card_Icc_sym_le V) hBc (Nat.cast_nonneg _) (by positivity))
        le_rfl (by positivity) (by positivity)).trans_eq (by ring)
    calc (H_A2.card : ℝ)
        = ∑ idx ∈ idxA2, ((H_A2.filter (fun t => projA2 t = idx)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ (idxA2.card : ℝ) * (5 * (X : ℝ) ^ ((32 : ℝ) / 10000)) :=
          (Finset.sum_le_sum hfib).trans (by simp)
      _ ≤ ((13 * (X : ℝ) ^ ((12 : ℝ) / 10000)) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) *
            (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) *
            (2 * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) / (X : ℝ) ^ ((1 : ℝ) / 6))) *
          (5 * (X : ℝ) ^ ((32 : ℝ) / 10000)) :=
          mul_le_mul (hidx2.trans (by gcongr)) le_rfl (by positivity) (by positivity)
      _ = 130 * C_div * (X : ℝ) ^ ((1 : ℝ) / 2 + 565 / 100000) := by
          have hsub : (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) / (X : ℝ) ^ ((1 : ℝ) / 6) =
              (X : ℝ) ^ ((1 : ℝ) / 6 + 1 / 2000) := by rw [← Real.rpow_sub hXpos]; norm_num
          rw [mul_div_assoc, hsub]
          have he : (X : ℝ) ^ ((12 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) *
              (X : ℝ) ^ ((1 : ℝ) / 4000) * (X : ℝ) ^ ((1 : ℝ) / 6 + 1 / 2000) *
              (X : ℝ) ^ ((32 : ℝ) / 10000) = (X : ℝ) ^ ((1 : ℝ) / 2 + 565 / 100000) := by
            simp only [← Real.rpow_add hXpos]; norm_num
          linear_combination 130 * C_div * he
      _ ≤ 10 ^ 4 * C_div * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
          mul_le_mul (by linarith : 130 * C_div ≤ 10 ^ 4 * C_div)
            (rpow_mono (by norm_num)) (by positivity) (by linarith)
  have heqA2 : (hitSet X D).filter (fun t => hitU D t = 0 ∧ S₀ < t.1.2 / Int.gcd t.2.2 t.1.2) = H_A2 := by
    ext t; simp only [H_A2, H_A, s₂Of, Finset.mem_filter, and_assoc]
  rw [heqA2]; exact hA2

private lemma card_hitSet_caseA {X D : ℕ} {C_div : ℝ} (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    (((hitSet X D).filter (fun t => hitU D t = 0)).card : ℝ) ≤
      10 ^ 5 * C_div * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  set S₀ : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
  have h1 := card_hitSet_caseA1 hX1 hXbig hD hDle
  have h2 := card_hitSet_caseA2 hCdiv1 hCdiv hX1 hXbig hD hDle
  have hsp : ((hitSet X D).filter (fun t => hitU D t = 0)).card =
      ((hitSet X D).filter (fun t => hitU D t = 0 ∧ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀)).card +
      ((hitSet X D).filter (fun t => hitU D t = 0 ∧ S₀ < t.1.2 / Int.gcd t.2.2 t.1.2)).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun t : (ℕ × ℕ) × (ℤ × ℤ) => t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀)]
    have he1 : ((hitSet X D).filter (fun t => hitU D t = 0)).filter (fun t => t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀) =
        (hitSet X D).filter (fun t => hitU D t = 0 ∧ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀) := by
      ext t; simp only [Finset.mem_filter, and_assoc]
    have he2 : ((hitSet X D).filter (fun t => hitU D t = 0)).filter (fun t => ¬ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀) =
        (hitSet X D).filter (fun t => hitU D t = 0 ∧ S₀ < t.1.2 / Int.gcd t.2.2 t.1.2) := by
      ext t; simp only [Finset.mem_filter, not_le, and_assoc]
    rw [he1, he2]
  have hspr : (((hitSet X D).filter (fun t => hitU D t = 0)).card : ℝ) =
      (((hitSet X D).filter (fun t => hitU D t = 0 ∧ t.1.2 / Int.gcd t.2.2 t.1.2 ≤ S₀)).card : ℝ) +
      (((hitSet X D).filter (fun t => hitU D t = 0 ∧ S₀ < t.1.2 / Int.gcd t.2.2 t.1.2)).card : ℝ) := by
    exact_mod_cast hsp
  have hXp : 0 < (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by positivity
  nlinarith

private lemma card_hitSet_caseB {X D : ℕ}
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    let Δ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)
    (((hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ (t.1.2 : ℝ) - (t.1.1 : ℝ) < Δ₀)).card : ℝ) ≤
      10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  intro Δ₀
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  let VU : Finset (ℤ × ℤ) :=
    Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ ((Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0)
  have hVU_card : (VU.card : ℝ) ≤ 325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := hVU_card0
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hfiber_h₂ := hitSet_fiber_h2 hX1 hXbig hD hDle
  simp only [hB_eq] at hfiber_h₂
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set H_B := (hitSet X D).filter (fun t => (hitU D) t ≠ 0 ∧ (t.1.2 : ℝ) - (t.1.1 : ℝ) < Δ₀)
  let pairB := (B ×ˢ B).filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - (p.1 : ℝ) < Δ₀)
  have hmaps : ∀ t ∈ H_B, (((hitV D) t, (hitU D) t), t.1) ∈ VU ×ˢ pairB := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htH, hune, hgap⟩
    have hp := hhit_props t htH
    rcases t with ⟨⟨q, y⟩, ⟨_, _⟩⟩
    rcases mem_hit htH with ⟨hqB, hyB, hqy, _, _, _⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hune, hp.2.1⟩⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqB, hyB⟩, hqy, hgap⟩⟩
  have hfib : ∀ idx ∈ VU ×ˢ pairB,
      ((H_B.filter (fun t => (((hitV D) t, (hitU D) t), t.1) = idx)).card : ℝ) ≤
        5 * (X : ℝ) ^ ((37 : ℝ) / 10000) := by
    rintro ⟨⟨v, u⟩, ⟨q, y⟩⟩ hidx
    rcases Finset.mem_filter.mp (Finset.mem_product.mp hidx).2 with ⟨hpB, hqy, _⟩
    rcases Finset.mem_product.mp hpB with ⟨hqB, hyB⟩
    have hsub : H_B.filter (fun t => (((hitV D) t, (hitU D) t), t.1) = ((v, u), (q, y))) ⊆
        (hitSet X D).filter (fun t => (hitV D) t = v ∧ (hitU D) t = u ∧ t.1.1 = q ∧ t.1.2 = y) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htB, heq⟩
      have h1 := Prod.mk.inj (Prod.mk.inj heq).1
      have h2 := Prod.mk.inj (Prod.mk.inj heq).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htB).1, h1.1, h1.2, h2.1, h2.2⟩
    have hypos : 0 < y := lt_of_lt_of_le (show 0 < m by omega) (Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1).1
    have hgcd_le : (Nat.gcd (D * q) y : ℝ) ≤ (D : ℝ) * ((y : ℝ) - q) := by
      have h1 : Nat.gcd (D * q) y ≤ D * Nat.gcd q y := gcd_mul_le D q y hD hypos
      have h2 : Nat.gcd q y ≤ y - q :=
        Nat.le_of_dvd (Nat.sub_pos_of_lt hqy) (Nat.dvd_sub (Nat.gcd_dvd_right q y) (Nat.gcd_dvd_left q y))
      have h3 : (Nat.gcd (D * q) y : ℝ) ≤ ((D * (y - q) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul_left D h2))
      rwa [Nat.cast_mul, Nat.cast_sub hqy.le] at h3
    have hy_ge : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ) := by
      have : (m : ℝ) ≤ y := Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1).1
      linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) by positivity]
    have hyq_pos : 0 < (y : ℝ) - q := sub_pos.mpr (Nat.cast_lt.mpr hqy)
    calc ((H_B.filter (fun t => (((hitV D) t, (hitU D) t), t.1) = ((v, u), (q, y)))).card : ℝ)
        ≤ 1 + 4 * (Nat.gcd (D * q) y : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
            ((y : ℝ) * ((y : ℝ) - q)) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hfiber_h₂ v u q y hqB hyB hqy)
      _ ≤ 1 + 4 * ((D : ℝ) * ((y : ℝ) - q)) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
            ((y : ℝ) * ((y : ℝ) - q)) := by gcongr
      _ = 1 + 4 * (D : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) / (y : ℝ) := by field_simp
      _ ≤ 1 + 4 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
            (X : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
      _ = 1 + 4 * (X : ℝ) ^ ((37 : ℝ) / 10000) := by
          have he : (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
              (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((37 : ℝ) / 10000) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; norm_num
          rw [mul_assoc, mul_div_assoc, he]
      _ ≤ 5 * (X : ℝ) ^ ((37 : ℝ) / 10000) := by
          linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 37 / 10000 by norm_num)]
  have hpairB : (pairB.card : ℝ) ≤ (M : ℝ) * Δ₀ := by
    have hsub : pairB ⊆ (B.sigma (fun q => Finset.Ioc q (q + ⌊Δ₀⌋₊))).map
        ⟨fun s => (s.1, s.2), fun a b h => by rcases a; rcases b; cases h; rfl⟩ := by
      rintro ⟨q, y⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hpB, hqy, hgap⟩
      refine Finset.mem_map.mpr ⟨⟨q, y⟩, Finset.mem_sigma.mpr ⟨(Finset.mem_product.mp hpB).1,
        Finset.mem_Ioc.mpr ⟨hqy, ?_⟩⟩, rfl⟩
      have hqy' : q < y := hqy
      have hgap' : (y : ℝ) - (q : ℝ) < Δ₀ := hgap
      exact tsub_le_iff_left.mp (Nat.le_floor (by rw [Nat.cast_sub hqy'.le]; exact hgap'.le))
    calc (pairB.card : ℝ) ≤ (B.card : ℝ) * (⌊Δ₀⌋₊ : ℝ) := by
          have := Finset.card_le_card hsub
          simp only [Finset.card_map, Finset.card_sigma, Nat.card_Ioc, add_tsub_cancel_left,
            Finset.sum_const, smul_eq_mul] at this
          exact_mod_cast this
      _ ≤ (M : ℝ) * Δ₀ := mul_le_mul hBc (Nat.floor_le hΔ₀_pos.le) (Nat.cast_nonneg _) hM_pos_r.le
  calc (H_B.card : ℝ)
      ≤ ((VU.card : ℝ) * (pairB.card : ℝ)) * (5 * (X : ℝ) ^ ((37 : ℝ) / 10000)) := by
        have : (H_B.card : ℝ) = ∑ idx ∈ VU ×ˢ pairB,
            ((H_B.filter (fun t => (((hitV D) t, (hitU D) t), t.1) = idx)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
        rw [this]; exact (Finset.sum_le_sum hfib).trans (by simp [Finset.card_product, mul_assoc])
    _ ≤ (325 * (X : ℝ) ^ ((34 : ℝ) / 10000) * ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) * Δ₀)) *
        (5 * (X : ℝ) ^ ((37 : ℝ) / 10000)) :=
        mul_le_mul (mul_le_mul hVU_card (hpairB.trans (by gcongr)) (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)
    _ = 1625 * (X : ℝ) ^ ((2 : ℝ) / 3 - 74 / 10000) := by
        simp only [Δ₀]
        have he : (X : ℝ) ^ ((34 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) *
            (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000) * (X : ℝ) ^ ((37 : ℝ) / 10000) =
            (X : ℝ) ^ ((2 : ℝ) / 3 - 74 / 10000) := by
          simp only [← Real.rpow_add hXpos]; norm_num
        linear_combination 1625 * he
    _ ≤ 10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
        mul_le_mul (by norm_num) (rpow_mono (by norm_num)) (by positivity) (by norm_num)

private lemma card_hitSet_caseC {X D : ℕ}
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    let Δ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)
    let G₀ : ℕ := ⌊(X : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
    (((hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ G₀ < Nat.gcd t.1.1 t.1.2)).card : ℝ) ≤
      10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  intro Δ₀ G₀
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  let VU : Finset (ℤ × ℤ) :=
    Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ ((Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0)
  have hVU_card : (VU.card : ℝ) ≤ 325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := hVU_card0
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hfiber_h₂ := hitSet_fiber_h2 hX1 hXbig hD hDle
  simp only [hB_eq] at hfiber_h₂
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set H_C := (hitSet X D).filter (fun t => (hitU D) t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ G₀ < Nat.gcd t.1.1 t.1.2)
  let idxC := VU ×ˢ ((Finset.Icc (G₀ + 1) M).sigma (fun g => Finset.Icc 1 (M / g) ×ˢ Finset.Icc 1 (M / g)))
  let projC : (ℕ × ℕ) × (ℤ × ℤ) → (ℤ × ℤ) × (Σ _ : ℕ, ℕ × ℕ) := fun t =>
    (((hitV D) t, (hitU D) t), ⟨Nat.gcd t.1.1 t.1.2, (t.1.1 / Nat.gcd t.1.1 t.1.2, t.1.2 / Nat.gcd t.1.1 t.1.2)⟩)
  have hmaps : ∀ t ∈ H_C, projC t ∈ idxC := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htH, hune, _, hgcd⟩
    have hp := hhit_props t htH
    rcases t with ⟨⟨q, y⟩, ⟨_, _⟩⟩
    rcases mem_hit htH with ⟨hqB, hyB, _, _, _, _⟩
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1
    have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hyB).1
    set g := Nat.gcd q y
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y (by omega)
    have hgM : g ≤ M := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q y)).trans hqI.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hune, hp.2.1⟩⟩,
       Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hgcd, hgM⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (show 0 < m by omega) hqI.1) (Nat.gcd_dvd_left q y)) hgpos,
            Nat.div_le_div_right hqI.2⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (show 0 < m by omega) hyI.1) (Nat.gcd_dvd_right q y)) hgpos,
            Nat.div_le_div_right hyI.2⟩⟩⟩⟩
  have hfib : ∀ idx ∈ idxC,
      ((H_C.filter (fun t => projC t = idx)).card : ℝ) ≤
        1 + 4 * (idx.2.1 : ℝ) * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) := by
    rintro ⟨⟨v, u⟩, ⟨g, ⟨q', y'⟩⟩⟩ _
    set q := g * q'; set y := g * y'
    set F := H_C.filter (fun t => projC t = ((v, u), ⟨g, (q', y')⟩))
    rcases F.eq_empty_or_nonempty with hemp | ⟨t₀, ht₀⟩
    · rw [hemp]; simp; positivity
    · have hsub : F ⊆ (hitSet X D).filter (fun t => (hitV D) t = v ∧ (hitU D) t = u ∧ t.1.1 = q ∧ t.1.2 = y) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htC, heq⟩
        have h1 := Prod.mk.inj (Prod.mk.inj heq).1
        have hs := Sigma.mk.inj (Prod.mk.inj heq).2
        have hg : Nat.gcd t.1.1 t.1.2 = g := hs.1
        have hp := Prod.mk.inj (eq_of_heq hs.2)
        have hq : t.1.1 = q := by
          have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left t.1.1 t.1.2); rw [hp.1, hg] at h; exact h.symm
        have hy : t.1.2 = y := by
          have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right t.1.1 t.1.2); rw [hp.2, hg] at h; exact h.symm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htC).1, h1.1, h1.2, hq, hy⟩
      have h0sub := Finset.mem_filter.mp (hsub ht₀)
      have h0q : t₀.1.1 = q := h0sub.2.2.2.1
      have h0y : t₀.1.2 = y := h0sub.2.2.2.2
      have h0gap : Δ₀ ≤ (y : ℝ) - q := by
        have h : Δ₀ ≤ (t₀.1.2 : ℝ) - (t₀.1.1 : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₀).1).2.2.1
        rwa [h0q, h0y] at h
      have h0g : Nat.gcd q y = g := by
        have h : Nat.gcd t₀.1.1 t₀.1.2 = g := (Sigma.mk.inj (Prod.mk.inj (Finset.mem_filter.mp ht₀).2).2).1
        rwa [h0q, h0y] at h
      have hqByB : q ∈ B ∧ y ∈ B ∧ q < y := by
        rcases t₀ with ⟨⟨q₀, y₀⟩, ⟨_, _⟩⟩
        rcases h0sub with ⟨ht0H, _, _, hq0, hy0⟩
        dsimp only at hq0 hy0; rw [← hq0, ← hy0]
        rcases mem_hit ht0H with ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
      have hypos : 0 < y := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqByB.2.1).1).1; omega
      have hgcd_le : (Nat.gcd (D * q) y : ℝ) ≤ (D : ℝ) * g := by
        have : Nat.gcd (D * q) y ≤ D * g := by
          rw [← h0g]
          exact gcd_mul_le D q y hD hypos
        exact_mod_cast this
      have hy_ge : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ y := by
        have : (m : ℝ) ≤ y := Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hqByB.2.1).1).1
        linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) by positivity]
      calc (F.card : ℝ)
          ≤ 1 + 4 * (Nat.gcd (D * q) y : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
              ((y : ℝ) * ((y : ℝ) - q)) :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hfiber_h₂ v u q y hqByB.1 hqByB.2.1 hqByB.2.2)
        _ ≤ 1 + 4 * ((D : ℝ) * g) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
              ((X : ℝ) ^ ((1 : ℝ) / 3) * Δ₀) :=
            add_le_add_right (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgcd_le (by norm_num)) (by positivity))
              (by positivity) (mul_le_mul hy_ge h0gap hΔ₀_pos.le (by positivity))) 1
        _ ≤ 1 + 4 * ((X : ℝ) ^ ((1 : ℝ) / 5000) * g) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
              ((X : ℝ) ^ ((1 : ℝ) / 3) * Δ₀) := by gcongr
        _ = 1 + 4 * (g : ℝ) * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) := by
            simp only [Δ₀]
            have he : (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) /
                ((X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)) =
                (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; norm_num
            rw [← he]; ring
  have hsum1 : ∑ g ∈ Finset.Icc (G₀ + 1) M, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 / (X : ℝ) ^ ((15 : ℝ) / 1000) := by
    have hG₀_pos : 1 ≤ G₀ := Nat.le_floor (by
      linarith [rpow_ge_1000 (show (1 : ℝ) / 10000 ≤ 15 / 1000 by norm_num)])
    have hG₀_r : (0 : ℝ) < G₀ := Nat.cast_pos.mpr hG₀_pos
    have htele : ∀ K : ℕ, G₀ ≤ K →
        ∑ g ∈ Finset.Icc (G₀ + 1) K, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / (G₀ : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ j ih =>
        by_cases hj : G₀ ≤ j
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
          have hst : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
            rw [div_sub_div _ _ hjpos.ne' (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have := ih hj; push_cast at *; linarith
        · have : j + 1 = G₀ := by omega
          rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    have h1 : ∑ g ∈ Finset.Icc (G₀ + 1) M, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 1 / (G₀ : ℝ) := by
      by_cases hGM : G₀ ≤ M
      · exact (htele M hGM).trans (by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity])
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hGge : (1 / 2 : ℝ) * (X : ℝ) ^ ((15 : ℝ) / 1000) ≤ (G₀ : ℝ) := by
      have h10 : (1000 : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 1000) := rpow_ge_1000 (by norm_num)
      have hfl : (X : ℝ) ^ ((15 : ℝ) / 1000) - 1 ≤ (G₀ : ℝ) := (Nat.sub_one_lt_floor _).le
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by positivity) hGge).trans_eq (by ring))
  have hsum2 : ∑ g ∈ Finset.Icc (G₀ + 1) M, (1 : ℝ) / (g : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hle1 : ∑ g ∈ Finset.Icc (G₀ + 1) M, (1 : ℝ) / (g : ℝ) ≤
        ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hg).1; omega, (Finset.mem_Icc.mp hg).2⟩)
        (fun _ _ _ => by positivity)
    have hharm : ∀ K : ℕ, 1 ≤ K → ∑ g ∈ Finset.Icc 1 K, (1 : ℝ) / (g : ℝ) ≤ 1 + Real.log (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ j ih =>
        rcases eq_or_ne j 0 with rfl | hj
        · simp
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (j : ℝ) / ((j : ℝ) + 1) by positivity)
          rw [Real.log_div (by positivity) (by positivity)] at h1
          have h2 : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by field_simp; ring
          have := ih (by omega); push_cast at *; linarith
    have hMX : (M : ℝ) ≤ (X : ℝ) := hM_le.trans ((rpow_mono (by norm_num)).trans_eq (Real.rpow_one _))
    have hlogX : Real.log (X : ℝ) ≤ 200 * (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 200) by positivity)
      rw [Real.log_rpow hXpos] at this; linarith
    have h1 : 1 + Real.log (M : ℝ) ≤ 201 * (X : ℝ) ^ ((1 : ℝ) / 200) := by
      linarith [Real.log_le_log hM_pos_r hMX, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 1 / 200 by norm_num)]
    have h2 : (201 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      linarith [rpow_ge_1000 (show (1 : ℝ) / 10000 ≤ 1 / 200 by norm_num)]
    refine hle1.trans ((hharm M (by omega)).trans ?_)
    calc 1 + Real.log (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) * (X : ℝ) ^ ((1 : ℝ) / 200) := by
          nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) by positivity]
      _ = (X : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hXpos]; norm_num
  have hsum_idxC : ∑ idx ∈ idxC, (1 + 4 * (idx.2.1 : ℝ) * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3)) ≤
      (VU.card : ℝ) * (M : ℝ) ^ 2 *
        (2 / (X : ℝ) ^ ((15 : ℝ) / 1000) + 4 * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) * (X : ℝ) ^ ((1 : ℝ) / 100)) := by
    simp only [idxC, Finset.sum_product, Finset.sum_sigma]
    set α := (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3)
    have hinner : ∑ g ∈ Finset.Icc (G₀ + 1) M,
          ∑ _p ∈ Finset.Icc 1 (M / g) ×ˢ Finset.Icc 1 (M / g), (1 + 4 * (g : ℝ) * α) ≤
        (M : ℝ) ^ 2 * (2 / (X : ℝ) ^ ((15 : ℝ) / 1000) + 4 * α * (X : ℝ) ^ ((1 : ℝ) / 100)) := by
      have hterm : ∀ g ∈ Finset.Icc (G₀ + 1) M,
          ∑ _p ∈ Finset.Icc 1 (M / g) ×ˢ Finset.Icc 1 (M / g), (1 + 4 * (g : ℝ) * α) ≤
          (M : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) + ((M : ℝ) ^ 2 * (4 * α)) * (1 / (g : ℝ)) := by
        intro g hg
        have hgpos : (0 : ℝ) < g := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hg).1; omega)
        have hMg : ((M / g : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 / (g : ℝ) ^ 2 := by
          rw [← div_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
        calc ∑ _p ∈ Finset.Icc 1 (M / g) ×ˢ Finset.Icc 1 (M / g), (1 + 4 * (g : ℝ) * α)
            = ((M / g : ℕ) : ℝ) ^ 2 * (1 + 4 * (g : ℝ) * α) := by
              rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, add_tsub_cancel_right,
                nsmul_eq_mul, Nat.cast_mul, sq]
          _ ≤ ((M : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1 + 4 * (g : ℝ) * α) :=
              mul_le_mul_of_nonneg_right hMg (by positivity)
          _ = _ := by field_simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hsum1 (sq_nonneg (M : ℝ)),
        mul_le_mul_of_nonneg_left hsum2 (show (0 : ℝ) ≤ (M : ℝ) ^ 2 * (4 * α) by positivity)]
    have hinner' : ∑ g ∈ Finset.Icc (G₀ + 1) M, ∑ _x ∈ Finset.Icc 1 (M / g), ∑ _y ∈ Finset.Icc 1 (M / g),
          (1 + 4 * (g : ℝ) * α) ≤
        (M : ℝ) ^ 2 * (2 / (X : ℝ) ^ ((15 : ℝ) / 1000) + 4 * α * (X : ℝ) ^ ((1 : ℝ) / 100)) := by
      simpa only [Finset.sum_product] using hinner
    exact (Finset.sum_le_sum fun _ _ => hinner').trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc])
  have hbracket : 2 / (X : ℝ) ^ ((15 : ℝ) / 1000) +
      4 * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) * (X : ℝ) ^ ((1 : ℝ) / 100) ≤
      6 * (X : ℝ) ^ (-(15 : ℝ) / 1000) := by
    have h1 : 2 / (X : ℝ) ^ ((15 : ℝ) / 1000) = 2 * (X : ℝ) ^ (-(15 : ℝ) / 1000) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]; norm_num
    have h2 : (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3) * (X : ℝ) ^ ((1 : ℝ) / 100) ≤
        (X : ℝ) ^ (-(15 : ℝ) / 1000) := by
      rw [← Real.rpow_add hXpos]; exact rpow_mono (by norm_num)
    linarith
  have hM2 : (M : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by
    calc (M : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  calc (H_C.card : ℝ)
      ≤ ∑ idx ∈ idxC, (1 + 4 * (idx.2.1 : ℝ) * (X : ℝ) ^ ((187 : ℝ) / 10000 - 1 / 3)) := by
        have : (H_C.card : ℝ) = ∑ idx ∈ idxC, ((H_C.filter (fun t => projC t = idx)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
        rw [this]; exact Finset.sum_le_sum hfib
    _ ≤ (325 * (X : ℝ) ^ ((34 : ℝ) / 10000)) * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) *
        (6 * (X : ℝ) ^ (-(15 : ℝ) / 1000)) :=
        hsum_idxC.trans (mul_le_mul (mul_le_mul hVU_card hM2 (by positivity) (by positivity))
          hbracket (by positivity) (by positivity))
    _ = 1950 * (X : ℝ) ^ ((2 : ℝ) / 3 - 106 / 10000) := by
        have he : (X : ℝ) ^ ((34 : ℝ) / 10000) * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) *
            (X : ℝ) ^ (-(15 : ℝ) / 1000) = (X : ℝ) ^ ((2 : ℝ) / 3 - 106 / 10000) := by
          simp only [← Real.rpow_add hXpos]; norm_num
        linear_combination 1950 * he
    _ ≤ 10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
        mul_le_mul (by norm_num) (rpow_mono (by norm_num)) (by positivity) (by norm_num)

private lemma fejer_kloost_exp_combine {X D M y' : ℕ} {K_bd C_div g_pow val : ℝ}
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hy'_gt1 : 1 < y') (hy'_pos_r : (0 : ℝ) < y') (hy'_le_M : y' ≤ M)
    (hg_nn : 0 ≤ g_pow)
    (hval : val ≤ K_bd * (45 * (X : ℝ) ^ ((599 : ℝ) / 10000)))
    (hK : K_bd ≤ ((D : ℝ) + 1) * (2 + Real.log (y' : ℝ)) * (y'.divisors.card : ℝ) *
      (2 * (X : ℝ) ^ ((6 : ℝ) / 10000) * g_pow) * (y' : ℝ) ^ ((3 : ℝ) / 4)) :
    val ≤ 500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000) * g_pow := by
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have hD1 : (D : ℝ) + 1 ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 10000) := by
    linarith [hDle, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 2 / 10000 by norm_num)]
  have hy'X : (y' : ℝ) ≤ (X : ℝ) :=
    ((Nat.cast_le.mpr hy'_le_M).trans hM_le).trans ((rpow_mono (by norm_num)).trans_eq (Real.rpow_one _))
  have hlogy' : 2 + Real.log (y' : ℝ) ≤ (X : ℝ) ^ ((20 : ℝ) / 10000) := by
    have hl : Real.log (X : ℝ) ≤ 1000 * (X : ℝ) ^ ((10 : ℝ) / 10000) := by
      have h0 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) ^ ((10 : ℝ) / 10000) by positivity)
      rw [Real.log_rpow hXpos] at h0; linarith
    have h1002 : (1002 : ℝ) ≤ (X : ℝ) ^ ((10 : ℝ) / 10000) := by
      have h1 : (1000 : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 := pow_le_pow_left₀ (by norm_num) hXbig 2
      have h2 : ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 ≤ (X : ℝ) ^ ((10 : ℝ) / 10000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; exact rpow_mono (by norm_num)
      linarith
    calc 2 + Real.log (y' : ℝ) ≤ 1002 * (X : ℝ) ^ ((10 : ℝ) / 10000) := by
          linarith [Real.log_le_log hy'_pos_r hy'X, Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 10 / 10000 by norm_num)]
      _ ≤ (X : ℝ) ^ ((10 : ℝ) / 10000) * (X : ℝ) ^ ((10 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right h1002 (by positivity)
      _ = (X : ℝ) ^ ((20 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
  have htau : (y'.divisors.card : ℝ) ≤ C_div * (X : ℝ) ^ ((1 : ℝ) / 4000) :=
    (hCdiv y' hy'_gt1.le).trans (by gcongr)
  have hy34 : (y' : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((2504 : ℝ) / 10000) :=
    ((Real.rpow_le_rpow hy'_pos_r.le ((Nat.cast_le.mpr hy'_le_M).trans hM_le) (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hXpos.le])).trans (rpow_mono (by norm_num))
  have hK2 : K_bd ≤ (2 * (X : ℝ) ^ ((2 : ℝ) / 10000)) * (X : ℝ) ^ ((20 : ℝ) / 10000) *
      (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) * (2 * (X : ℝ) ^ ((6 : ℝ) / 10000) * g_pow) *
      (X : ℝ) ^ ((2504 : ℝ) / 10000) := hK.trans (by gcongr)
  calc val ≤ _ := hval.trans (mul_le_mul_of_nonneg_right hK2 (by positivity))
    _ = 180 * C_div * ((X : ℝ) ^ ((2 : ℝ) / 10000) * (X : ℝ) ^ ((20 : ℝ) / 10000) *
          (X : ℝ) ^ ((1 : ℝ) / 4000) * (X : ℝ) ^ ((6 : ℝ) / 10000) *
          (X : ℝ) ^ ((2504 : ℝ) / 10000) * (X : ℝ) ^ ((599 : ℝ) / 10000)) * g_pow := by ring
    _ = 180 * C_div * (X : ℝ) ^ ((31335 : ℝ) / 100000) * g_pow := by
        have he : (X : ℝ) ^ ((2 : ℝ) / 10000) * (X : ℝ) ^ ((20 : ℝ) / 10000) *
            (X : ℝ) ^ ((1 : ℝ) / 4000) * (X : ℝ) ^ ((6 : ℝ) / 10000) *
            (X : ℝ) ^ ((2504 : ℝ) / 10000) * (X : ℝ) ^ ((599 : ℝ) / 10000) =
            (X : ℝ) ^ ((31335 : ℝ) / 100000) := by simp only [← Real.rpow_add hXpos]; norm_num
        rw [he]
    _ ≤ 500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000) * g_pow :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (rpow_mono (by norm_num)) (by positivity) (by linarith)) hg_nn

private lemma card_caseD_exp_a {X D M U y g₁ g₂ g y' c A : ℕ} {u u' c_inv L₁ L₂ a : ℤ}
    {C_div W₀ : ℝ} {Φ : ℤ → ℝ}
    (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hU_le : (U : ℝ) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000))
    (huI : u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ))
    (hW₀_eq : W₀ = (X : ℝ) ^ ((7 : ℝ) / 24)) (hW₀_pos : 0 < W₀)
    (hg₁_dvd : g₁ ∣ D) (hg₂_pos_r : (0 : ℝ) < g₂)
    (hg_pos : 0 < g) (hg_eq : g = g₁ * g₂) (hy_gy' : g * y' = y)
    (hysqf' : Squarefree y') (hy'_gt1 : 1 < y') (hy'_pos_r : (0 : ℝ) < y') (hy'_le_M : y' ≤ M)
    (hc_cop : c.Coprime y') (hc_inv_mod : (y' : ℤ) ∣ (c : ℤ) * c_inv - 1)
    (hu'_eq : (g : ℤ) * u' = u) (hu'_ne : u' ≠ 0)
    (hA_le : (A : ℝ) ≤ (y' : ℝ) / (6 * W₀))
    (hlen_I : (L₂ : ℝ) - (L₁ : ℝ) + 1 ≤ (y : ℝ) / (g₂ : ℝ))
    (hvar_Φ : ∑ q' ∈ Finset.Ico L₁ L₂, |Φ (q' + 1) - Φ q'| ≤ 40 * (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000))
    (ha_le_A : |(a : ℝ)| ≤ (A : ℝ)) :
    ‖∑ q' ∈ (Finset.Icc L₁ L₂).filter (fun q' : ℤ => Int.gcd q' y' = 1),
        e ((((-a * u' * c_inv) * invMod y' q' : ℤ) : ℝ) / y') * e (-(a : ℝ) * Φ q' / y')‖ ≤
      500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000) * (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) := by
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have _ := hW₀_pos
  set B_a : ℤ := -a * u' * c_inv
  let f : ℤ → ℂ := fun q' =>
    if Int.gcd q' y' = 1 then e (((B_a * invMod y' q' : ℤ) : ℝ) / y') else 0
  let ψ : ℤ → ℝ := fun q' => -(a : ℝ) * Φ q' / (y' : ℝ)
  have hrew : ∑ q' ∈ (Finset.Icc L₁ L₂).filter (fun q' : ℤ => Int.gcd q' y' = 1),
      e (((B_a * invMod y' q' : ℤ) : ℝ) / y') * e (ψ q') =
      ∑ q' ∈ Finset.Icc L₁ L₂, f q' * e (ψ q') := by
    simp only [f, ite_mul, zero_mul, Finset.sum_filter]
  rw [hrew]
  have hlog_nn : 0 ≤ Real.log (y' : ℝ) := Real.log_nonneg (by exact_mod_cast hy'_gt1.le)
  set K_bd : ℝ := ((D : ℝ) + 1) * (2 + Real.log (y' : ℝ)) * (y'.divisors.card : ℝ) *
    (Int.gcd B_a y' : ℝ) ^ ((1 : ℝ) / 4) * (y' : ℝ) ^ ((3 : ℝ) / 4)
  have hpart : ∀ t ∈ Finset.Icc L₁ L₂, ‖∑ q' ∈ Finset.Icc L₁ t, f q'‖ ≤ K_bd := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    have hsf : ∑ q' ∈ Finset.Icc L₁ t, f q' =
        ∑ q' ∈ (Finset.Icc L₁ t).filter (fun q' : ℤ => Int.gcd q' y' = 1),
          e (((B_a * invMod y' q' : ℤ) : ℝ) / y') := (Finset.sum_filter _ _).symm
    rw [hsf]
    refine (incomp_kloost_le hysqf' hy'_gt1.le B_a L₁ t ht1).trans ?_
    have hlen_t : ((t : ℝ) - (L₁ : ℝ) + 1) / (y' : ℝ) ≤ (D : ℝ) := by
      have htl : (t : ℝ) ≤ (L₂ : ℝ) := Int.cast_le.mpr ht2
      have hyg2 : (y : ℝ) / g₂ = (g₁ : ℝ) * y' := by
        rw [div_eq_iff hg₂_pos_r.ne']
        have hgy : (y : ℝ) = (g₁ : ℝ) * g₂ * y' := by
          have h0 := congrArg (fun n : ℕ => (n : ℝ)) hy_gy'.symm
          rw [hg_eq] at h0; push_cast at h0; exact h0
        rw [hgy]; ring
      calc ((t : ℝ) - L₁ + 1) / (y' : ℝ) ≤ ((L₂ : ℝ) - L₁ + 1) / y' := by gcongr
        _ ≤ ((y : ℝ) / g₂) / y' := by gcongr
        _ = (g₁ : ℝ) := by rw [hyg2, mul_div_cancel_right₀ _ hy'_pos_r.ne']
        _ ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hD hg₁_dvd)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (Nat.cast_nonneg _))
        (by positivity))
      (by positivity)
  have habel := abel_sum_Icc_le L₁ L₂ f ψ K_bd (by positivity) hpart
  have hvar_ψ : 1 + 2 * Real.pi * ∑ q' ∈ Finset.Ico L₁ L₂, |ψ (q' + 1) - ψ q'| ≤
      45 * (X : ℝ) ^ ((599 : ℝ) / 10000) := by
    have h1 : ∑ q' ∈ Finset.Ico L₁ L₂, |ψ (q' + 1) - ψ q'| =
        (|(a : ℝ)| / (y' : ℝ)) * ∑ q' ∈ Finset.Ico L₁ L₂, |Φ (q' + 1) - Φ q'| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
      have : ψ (q' + 1) - ψ q' = (-(a : ℝ) / y') * (Φ (q' + 1) - Φ q') := by simp only [ψ]; ring
      rw [this, abs_mul, abs_div, abs_neg, abs_of_pos hy'_pos_r]
    have hay : |(a : ℝ)| / (y' : ℝ) ≤ 1 / (6 * W₀) := by
      calc |(a : ℝ)| / (y' : ℝ) ≤ (A : ℝ) / y' := by gcongr
        _ ≤ ((y' : ℝ) / (6 * W₀)) / y' := by gcongr
        _ = 1 / (6 * W₀) := by rw [div_right_comm, div_self hy'_pos_r.ne']
    have hpi : 2 * Real.pi ≤ 6.3 := by linarith [Real.pi_lt_d2]
    have h2 : 2 * Real.pi * ∑ q' ∈ Finset.Ico L₁ L₂, |ψ (q' + 1) - ψ q'| ≤
        44 * (X : ℝ) ^ ((599 : ℝ) / 10000) := by
      rw [h1]
      calc 2 * Real.pi * ((|(a : ℝ)| / y') * ∑ q' ∈ Finset.Ico L₁ L₂, |Φ (q' + 1) - Φ q'|)
          ≤ 6.3 * ((1 / (6 * W₀)) * (40 * (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000))) :=
            mul_le_mul hpi (mul_le_mul hay hvar_Φ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ = 42 * ((X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000) / W₀) := by ring
        _ = 42 * (X : ℝ) ^ ((1 : ℝ) / 24 + 182 / 10000) := by
            rw [hW₀_eq, ← Real.rpow_sub hXpos]; norm_num
        _ ≤ 44 * (X : ℝ) ^ ((599 : ℝ) / 10000) :=
            mul_le_mul (by norm_num) (rpow_mono (by norm_num)) (by positivity) (by norm_num)
    linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 599 / 10000 by norm_num)]
  have hcinv_cop : c_inv.natAbs.Coprime y' := by
    have : Int.gcd c_inv y' = 1 := by
      refine Nat.eq_one_of_dvd_one ?_
      have hd1 : (Int.gcd c_inv y' : ℤ) ∣ c_inv := Int.gcd_dvd_left _ _
      have hd2 : (Int.gcd c_inv y' : ℤ) ∣ (y' : ℤ) := Int.gcd_dvd_right _ _
      have hd3 : (Int.gcd c_inv y' : ℤ) ∣ (c : ℤ) * c_inv - 1 := dvd_trans hd2 hc_inv_mod
      have hd4 : (Int.gcd c_inv y' : ℤ) ∣ (1 : ℤ) := by
        have := dvd_sub (dvd_mul_of_dvd_left hd1 (c : ℤ)) hd3
        rwa [show c_inv * (c : ℤ) - ((c : ℤ) * c_inv - 1) = 1 by ring] at this
      exact Int.ofNat_dvd.mp hd4
    have _ := hc_cop; exact this
  have hgcd_Ba : (Int.gcd B_a y' : ℝ) ^ ((1 : ℝ) / 4) ≤
      2 * (X : ℝ) ^ ((6 : ℝ) / 10000) * (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) := by
    have hnat : Int.gcd B_a y' = Nat.gcd (a.natAbs * u'.natAbs * c_inv.natAbs) y' := by
      simp only [Int.gcd, B_a, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    have h1 : Int.gcd B_a y' ≤ Nat.gcd a.natAbs y' * u'.natAbs := by
      rw [hnat, mul_comm _ c_inv.natAbs, hcinv_cop.gcd_mul_left_cancel, mul_comm a.natAbs u'.natAbs,
        mul_comm _ u'.natAbs]
      exact gcd_mul_le _ _ _ (Int.natAbs_pos.mpr hu'_ne) (by omega)
    have hu'_le : (u'.natAbs : ℝ) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000) := by
      have hu_a : (u.natAbs : ℝ) ≤ (U : ℝ) := by
        have : |u| ≤ (U : ℤ) := abs_le.mpr (Finset.mem_Icc.mp huI)
        exact_mod_cast (Int.natCast_natAbs u).trans_le this
      have hle : u'.natAbs ≤ u.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr (by rw [← hu'_eq]; exact mul_ne_zero (by positivity) hu'_ne))
          ⟨g, by have := congrArg Int.natAbs hu'_eq.symm; simpa [Int.natAbs_mul, mul_comm] using this⟩
      have _ := hg_pos
      exact (Nat.cast_le.mpr hle).trans (hu_a.trans hU_le)
    have hu'14 : (u'.natAbs : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (X : ℝ) ^ ((6 : ℝ) / 10000) := by
      calc (u'.natAbs : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (12 * (X : ℝ) ^ ((22 : ℝ) / 10000)) ^ ((1 : ℝ) / 4) := by gcongr
        _ = (12 : ℝ) ^ ((1 : ℝ) / 4) * ((X : ℝ) ^ ((22 : ℝ) / 10000)) ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * (X : ℝ) ^ ((6 : ℝ) / 10000) := by
            have h13 : (12 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
              have : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
              exact (Real.rpow_le_rpow (by norm_num) this (by norm_num)).trans_eq
                (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
            have hx : ((X : ℝ) ^ ((22 : ℝ) / 10000)) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((6 : ℝ) / 10000) := by
              rw [← Real.rpow_mul hXpos.le]; exact rpow_mono (by norm_num)
            exact mul_le_mul h13 hx (by positivity) (by norm_num)
    calc (Int.gcd B_a y' : ℝ) ^ ((1 : ℝ) / 4)
        ≤ ((Nat.gcd a.natAbs y' * u'.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
      _ = (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) * (u'.natAbs : ℝ) ^ ((1 : ℝ) / 4) := by
          push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) * (2 * (X : ℝ) ^ ((6 : ℝ) / 10000)) := by gcongr
      _ = _ := by ring
  exact fejer_kloost_exp_combine hXr1 hXpos hXbig hCdiv1 hCdiv hDle hM_le hy'_gt1 hy'_pos_r hy'_le_M
    (by positivity) (habel.trans (mul_le_mul_of_nonneg_left hvar_ψ (by positivity)))
    (by simp only [K_bd]; gcongr)

private lemma card_caseD_var_phi {X D m M V U y g₂ : ℕ} {v u L₁ L₂ : ℤ} {Δ₀ : ℝ}
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X) (hD : 1 ≤ D)
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ m)
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hV_le : (V : ℝ) ≤ 6 * (X : ℝ) ^ ((12 : ℝ) / 10000))
    (hU_le : (U : ℝ) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000))
    (hvI : v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ))
    (huI : u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ))
    (hΔ₀_eq : Δ₀ = (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)) (hΔ₀_pos : 0 < Δ₀)
    (hyI : m ≤ y ∧ y ≤ M) (hypos_r : (0 : ℝ) < y)
    (hg₂_pos : 1 ≤ g₂) (hg₂_pos_r : (0 : ℝ) < g₂)
    (hL₁_nn : 0 ≤ L₁) (hL₂ : L₂ = ⌊((y : ℝ) - Δ₀) / (g₂ : ℝ)⌋) :
    let Φ : ℤ → ℝ := fun t =>
      (((u : ℝ) * (g₂ : ℝ) * (t : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
        ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * (t : ℝ)) ^ 2))
    ∑ q' ∈ Finset.Ico L₁ L₂, |Φ (q' + 1) - Φ q'| ≤ 40 * (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000) := by
  intro Φ
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have hΔy : Δ₀ ≤ (y : ℝ) := by
    rw [hΔ₀_eq]
    exact (rpow_mono (by norm_num)).trans ((show (X : ℝ) ^ ((1 : ℝ) / 3) ≤ m by
      linarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) by positivity]).trans (Nat.cast_le.mpr hyI.1))
  have hL₂g : (g₂ : ℝ) * (L₂ : ℝ) ≤ (y : ℝ) - Δ₀ := by
    have hfl : (L₂ : ℝ) ≤ ((y : ℝ) - Δ₀) / g₂ := by rw [hL₂]; exact Int.floor_le _
    rw [le_div_iff₀ hg₂_pos_r] at hfl; linarith
  refine (phi_variation_le y D g₂ hD hg₂_pos u v Δ₀ hΔ₀_pos hΔy L₁ L₂ hL₁_nn hL₂g).trans ?_
  have hy2 : ((y : ℝ) ^ 2 + 1) / (D : ℝ) ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by
    have hyr : (y : ℝ) ≤ M := Nat.cast_le.mpr hyI.2
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (lt_of_lt_of_le (Nat.cast_pos.mp hypos_r) hyI.2)
    calc ((y : ℝ) ^ 2 + 1) / (D : ℝ) ≤ (y : ℝ) ^ 2 + 1 := div_le_self (by positivity) (by exact_mod_cast hD)
      _ ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
      _ ≤ 2 * ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 2 := by gcongr
      _ = 2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have huv : |(u : ℝ)| + |(v : ℝ)| ≤ 20 * (X : ℝ) ^ ((22 : ℝ) / 10000) := by
    have hu_a : |(u : ℝ)| ≤ (U : ℝ) := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp huI)
    have hv_a : |(v : ℝ)| ≤ (V : ℝ) := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hvI)
    linarith [rpow_mono (show (12 : ℝ) / 10000 ≤ 22 / 10000 by norm_num)]
  calc (((y : ℝ) ^ 2 + 1) / (D : ℝ)) * ((|(u : ℝ)| + |(v : ℝ)|) / Δ₀)
      ≤ (2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000)) * (20 * (X : ℝ) ^ ((22 : ℝ) / 10000) / Δ₀) :=
        mul_le_mul hy2 (div_le_div_of_nonneg_right huv hΔ₀_pos.le) (by positivity) (by positivity)
    _ = 40 * (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000) := by
        rw [hΔ₀_eq]
        have he : (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) * (X : ℝ) ^ ((22 : ℝ) / 10000) /
            (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000) = (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; norm_num
        rw [← he]; ring

private lemma card_caseD_sum_gcd {X y' A : ℕ} {C_div : ℝ}
    (hXpos : (0 : ℝ) < X) (hXr1 : (1 : ℝ) ≤ X) (hCdiv1 : 1 ≤ C_div)
    (hy'_gt1 : 1 < y') (hA_pos_r : (0 : ℝ) < A)
    (hdivy' : (y'.divisors.card : ℝ) ≤ C_div * (X : ℝ) ^ ((1 : ℝ) / 4000))
    {F : ℤ → ℝ}
    (hexp : ∀ a ∈ (Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)).erase 0,
      F a ≤ 500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000) * (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4)) :
    (2 / (A : ℝ)) * ∑ a ∈ (Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)).erase 0, F a ≤
      2000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) := by
  have _ := hCdiv1
  set Aset : Finset ℤ := (Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)).erase 0
  have hsum_gcd : ∑ a ∈ Aset, (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) ≤
      2 * (A : ℝ) * (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) := by
    have hmaps_a : ∀ a ∈ Aset, a.natAbs ∈ Finset.Icc 1 A := fun a ha => by
      rcases Finset.mem_erase.mp ha with ⟨hne, hI⟩
      have := Finset.mem_Icc.mp hI
      exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_a]
    have hfa : ∀ k ∈ Finset.Icc 1 A,
        ∑ a ∈ Aset.filter (fun a => a.natAbs = k), (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) ≤
          2 * (Nat.gcd k y' : ℝ) ^ ((1 : ℝ) / 4) := by
      intro k _
      have hsub : Aset.filter (fun a => a.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := fun a ha => by
        have := (Finset.mem_filter.mp ha).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc ∑ a ∈ Aset.filter (fun a => a.natAbs = k), (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4)
          = ∑ _a ∈ Aset.filter (fun a => a.natAbs = k), (Nat.gcd k y' : ℝ) ^ ((1 : ℝ) / 4) :=
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        _ = ((Aset.filter (fun a => a.natAbs = k)).card : ℝ) * (Nat.gcd k y' : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (Nat.gcd k y' : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two) (by positivity)
    calc ∑ k ∈ Finset.Icc 1 A, ∑ a ∈ Aset.filter (fun a => a.natAbs = k), (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4)
        ≤ 2 * ∑ k ∈ Finset.Icc 1 A, (Nat.gcd k y' : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hfa
      _ ≤ 2 * ((A : ℝ) * (y'.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_gcd_rpow_quarter_le y' A hy'_gt1.le) zero_le_two
      _ ≤ 2 * (A : ℝ) * (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdivy' (by positivity)
  have hA0 : (A : ℝ) ≠ 0 := hA_pos_r.ne'
  calc (2 / (A : ℝ)) * ∑ a ∈ Aset, F a
      ≤ (2 / (A : ℝ)) * ((500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000)) *
          ∑ a ∈ Aset, (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hexp
    _ ≤ (2 / (A : ℝ)) * ((500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000)) *
          (2 * (A : ℝ) * (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_gcd (by positivity)) (by positivity)
    _ = ((A : ℝ) / (A : ℝ)) * (2000 * C_div ^ 2 *
          ((X : ℝ) ^ ((314 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 4000))) := by ring
    _ = 2000 * C_div ^ 2 * (X : ℝ) ^ ((31425 : ℝ) / 100000) := by
        rw [div_self hA0, one_mul, ← Real.rpow_add hXpos]; norm_num
    _ ≤ 2000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num)) (by positivity)

private lemma card_caseD_fejer_kloost
    {X D m M T y g₁ g₂ g y' c : ℕ} {v u u' c_inv L₁ L₂ : ℤ} {C_div Δ₀ W₀ fcard : ℝ}
    (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000))
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hV_le : (((3 * D * T : ℕ) : ℝ)) ≤ 6 * (X : ℝ) ^ ((12 : ℝ) / 10000))
    (hU_le : (((3 * D * T * T : ℕ) : ℝ)) ≤ 12 * (X : ℝ) ^ ((22 : ℝ) / 10000))
    (hvI : v ∈ Finset.Icc (-((3 * D * T : ℕ) : ℤ)) ((3 * D * T : ℕ) : ℤ))
    (huI : u ∈ Finset.Icc (-((3 * D * T * T : ℕ) : ℤ)) ((3 * D * T * T : ℕ) : ℤ))
    (hΔ₀_eq : Δ₀ = (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000))
    (hW₀_eq : W₀ = (X : ℝ) ^ ((7 : ℝ) / 24))
    (hyI : m ≤ y ∧ y ≤ M) (hypos_r : (0 : ℝ) < y)
    (hg₁_dvd : g₁ ∣ D) (hg₂_pos : 1 ≤ g₂) (hg₂_pos_r : (0 : ℝ) < g₂)
    (hg₂_le_m : (g₂ : ℝ) ≤ (m : ℝ))
    (hg_pos : 0 < g) (hg_eq : g = g₁ * g₂) (hy_gy' : g * y' = y)
    (hysqf' : Squarefree y') (hy'_gt1 : 1 < y') (hy'_pos_r : (0 : ℝ) < y')
    (hy'_le_M : y' ≤ M)
    (hy'_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) ≤ (y' : ℝ))
    (hc_cop : c.Coprime y')
    (hc_inv_mod : (y' : ℤ) ∣ (c : ℤ) * c_inv - 1)
    (hu'_eq : (g : ℤ) * u' = u) (hu'_ne : u' ≠ 0)
    (hL₁ : L₁ = (⌈(m : ℝ) / g₂⌉₊ : ℤ))
    (hL₂ : L₂ = ⌊((y : ℝ) - Δ₀) / g₂⌋)
    (hF_nn : 0 ≤ fcard)
    (hF_le_Q : fcard ≤ (((Finset.Icc L₁ L₂).filter
      (fun q' => Int.gcd q' y' = 1 ∧ distInt ((((-u' * c_inv * invMod y' q' : ℤ) : ℝ) -
        ((((u : ℝ) * (g₂ : ℝ) * (q' : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
          ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * (q' : ℝ)) ^ 2)))) / (y' : ℝ)) ≤ W₀ / (y' : ℝ))).card : ℝ)) :
    fcard ≤ 5000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) := by
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hΔ₀_pos : 0 < Δ₀ := by rw [hΔ₀_eq]; positivity
  have hW₀_pos : 0 < W₀ := by rw [hW₀_eq]; positivity
  have _ := hc_cop; have _ := hF_nn; have hy_le_M : y ≤ M := hyI.2
  let Φ : ℤ → ℝ := fun t =>
    (((u : ℝ) * (g₂ : ℝ) * (t : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
      ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * (t : ℝ)) ^ 2))
  let αOf : ℤ → ℝ := fun q' => (((-u' * c_inv * invMod y' q' : ℤ) : ℝ) - Φ q') / (y' : ℝ)
  set Q_hit := (Finset.Icc L₁ L₂).filter (fun q' => Int.gcd q' y' = 1 ∧ distInt (αOf q') ≤ W₀ / (y' : ℝ))
  by_cases hL : L₁ ≤ L₂
  · set A : ℕ := ⌊(y' : ℝ) / (6 * W₀)⌋₊
    have hyW_big : (2000 : ℝ) ≤ (y' : ℝ) / W₀ := by
      have he : (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) / W₀ = (X : ℝ) ^ ((1 : ℝ) / 24 - 152 / 10000) := by
        rw [hW₀_eq, ← Real.rpow_sub hXpos]; norm_num
      have h1 : 2 * (X : ℝ) ^ ((1 : ℝ) / 24 - 152 / 10000) ≤ (y' : ℝ) / W₀ := by
        rw [← he, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hy'_ge (by positivity)
      linarith [rpow_ge_1000 (show (1 : ℝ) / 10000 ≤ 1 / 24 - 152 / 10000 by norm_num)]
    have hA_ge : (1 / 7 : ℝ) * ((y' : ℝ) / W₀) ≤ (A : ℝ) := by
      have hfl := (Nat.sub_one_lt_floor ((y' : ℝ) / (6 * W₀))).le
      linarith [show (y' : ℝ) / (6 * W₀) = (1 / 6) * ((y' : ℝ) / W₀) by ring]
    have hA_le : (A : ℝ) ≤ (y' : ℝ) / (6 * W₀) := Nat.floor_le (by positivity)
    have hA_pos : 1 ≤ A := by
      have : (1 : ℝ) ≤ A := by linarith
      exact_mod_cast this
    have hA_pos_r : (0 : ℝ) < A := Nat.cast_pos.mpr hA_pos
    have hW_le_6A : W₀ / (y' : ℝ) ≤ 1 / (6 * (A : ℝ)) := by
      rw [div_le_div_iff₀ hy'_pos_r (by positivity), one_mul]
      rw [le_div_iff₀ (by positivity)] at hA_le; linarith
    set Q_cop := (Finset.Icc L₁ L₂).filter (fun q' : ℤ => Int.gcd q' y' = 1)
    set Aset := (Finset.Icc (-((A : ℤ) - 1)) ((A : ℤ) - 1)).erase 0
    have hQ_fejer : (Q_hit.card : ℝ) ≤
        (2 / (A : ℝ)) * (Q_cop.card : ℝ) +
        (2 / (A : ℝ)) * ∑ a ∈ Aset,
          ‖∑ q' ∈ Q_cop, e ((((-a * u' * c_inv) * invMod y' q' : ℤ) : ℝ) / y') *
            e (-(a : ℝ) * Φ q' / y')‖ := by
      have hsub : Q_hit ⊆ Q_cop := fun q' hq' =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.1⟩
      have hpt : ∀ q' ∈ Q_cop, (if q' ∈ Q_hit then (1 : ℝ) else 0) ≤
          2 / (A : ℝ) + (2 / (A : ℝ) ^ 2) *
            ∑ a ∈ Aset, ((A : ℝ) - |(a : ℝ)|) * (e ((a : ℝ) * αOf q')).re := by
        intro q' _
        have hmaj := fejer_trig_majorant A hA_pos (αOf q')
        split_ifs with h
        · exact hmaj.2 ((Finset.mem_filter.mp h).2.2.trans hW_le_6A)
        · exact hmaj.1
      calc (Q_hit.card : ℝ)
          = ∑ q' ∈ Q_cop, (if q' ∈ Q_hit then (1 : ℝ) else 0) := by
            simp [Finset.inter_eq_right.mpr hsub]
        _ ≤ ∑ q' ∈ Q_cop, (2 / (A : ℝ) + (2 / (A : ℝ) ^ 2) *
              ∑ a ∈ Aset, ((A : ℝ) - |(a : ℝ)|) * (e ((a : ℝ) * αOf q')).re) :=
            Finset.sum_le_sum hpt
        _ = (2 / (A : ℝ)) * (Q_cop.card : ℝ) + (2 / (A : ℝ) ^ 2) *
              ∑ a ∈ Aset, ((A : ℝ) - |(a : ℝ)|) * (∑ q' ∈ Q_cop, e ((a : ℝ) * αOf q')).re := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (Q_cop.card : ℝ),
              ← Finset.mul_sum, Finset.sum_comm]
            congr 2; refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, Complex.re_sum]
        _ ≤ (2 / (A : ℝ)) * (Q_cop.card : ℝ) + (2 / (A : ℝ) ^ 2) *
              ∑ a ∈ Aset, (A : ℝ) * ‖∑ q' ∈ Q_cop, e ((a : ℝ) * αOf q')‖ := by
            refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => ?_) (by positivity)) _
            have haI := Finset.mem_Icc.mp (Finset.mem_erase.mp ha).2
            have ha_nn : 0 ≤ (A : ℝ) - |(a : ℝ)| := by
              have : |a| ≤ (A : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
              have hr : |(a : ℝ)| ≤ (A : ℝ) := by exact_mod_cast this
              linarith
            calc ((A : ℝ) - |(a : ℝ)|) * (∑ q' ∈ Q_cop, e ((a : ℝ) * αOf q')).re
                ≤ ((A : ℝ) - |(a : ℝ)|) * ‖∑ q' ∈ Q_cop, e ((a : ℝ) * αOf q')‖ :=
                  mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ha_nn
              _ ≤ (A : ℝ) * ‖∑ q' ∈ Q_cop, e ((a : ℝ) * αOf q')‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (a : ℝ)]) (norm_nonneg _)
        _ = _ := by
            rw [← Finset.mul_sum, ← mul_assoc,
              show 2 / (A : ℝ) ^ 2 * (A : ℝ) = 2 / (A : ℝ) by have := hA_pos_r.ne'; field_simp]
            congr 2; refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; refine Finset.sum_congr rfl fun q' _ => ?_
            simp only [αOf]; rw [← e_add]; congr 1; push_cast; ring
    have hlen_I : (L₂ : ℝ) - (L₁ : ℝ) + 1 ≤ (y : ℝ) / g₂ := by
      have hL₁_ge : (m : ℝ) / g₂ ≤ (L₁ : ℝ) := by rw [hL₁, Int.cast_natCast]; exact Nat.le_ceil ((m : ℝ) / g₂)
      have hL₂_le : (L₂ : ℝ) ≤ ((y : ℝ) - Δ₀) / g₂ := by rw [hL₂]; exact Int.floor_le _
      have h1 : 1 ≤ (m : ℝ) / g₂ := (one_le_div hg₂_pos_r).mpr hg₂_le_m
      have h2 : ((y : ℝ) - Δ₀) / g₂ ≤ (y : ℝ) / g₂ := by gcongr; linarith
      linarith
    have ha0_term : (2 / (A : ℝ)) * (Q_cop.card : ℝ) ≤ 14 * (X : ℝ) ^ ((315 : ℝ) / 1000) := by
      have hQc : (Q_cop.card : ℝ) ≤ (M : ℝ) := by
        calc (Q_cop.card : ℝ) ≤ ((Finset.Icc L₁ L₂).card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
          _ = (L₂ : ℝ) - (L₁ : ℝ) + 1 := by
              rw [Int.card_Icc]
              have : (((L₂ + 1 - L₁).toNat : ℕ) : ℤ) = L₂ + 1 - L₁ := Int.toNat_of_nonneg (by omega)
              have hr : (((L₂ + 1 - L₁).toNat : ℕ) : ℝ) = (L₂ : ℝ) + 1 - (L₁ : ℝ) := by exact_mod_cast this
              linarith
          _ ≤ (y : ℝ) / g₂ := hlen_I
          _ ≤ (y : ℝ) := div_le_self hypos_r.le (by exact_mod_cast hg₂_pos)
          _ ≤ (M : ℝ) := Nat.cast_le.mpr hy_le_M
      have h2A : 2 / (A : ℝ) ≤ 14 * W₀ / (y' : ℝ) := by
        rw [div_le_div_iff₀ hA_pos_r hy'_pos_r]
        have h1 := mul_le_mul_of_nonneg_left hA_ge (show (0 : ℝ) ≤ 14 * W₀ by positivity)
        have h2 : 14 * W₀ * ((1 / 7 : ℝ) * ((y' : ℝ) / W₀)) = 2 * (y' : ℝ) := by
          rw [← mul_assoc, show 14 * W₀ * (1 / 7 : ℝ) = 2 * W₀ by ring, mul_assoc,
            mul_div_cancel₀ _ hW₀_pos.ne']
        linarith
      calc (2 / (A : ℝ)) * (Q_cop.card : ℝ)
          ≤ (14 * W₀ / (y' : ℝ)) * (M : ℝ) := mul_le_mul h2A hQc (Nat.cast_nonneg _) (by positivity)
        _ ≤ (14 * W₀ / (2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000))) *
            (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hy'_ge) hM_le
              (Nat.cast_nonneg _) (by positivity)
        _ = 7 * (X : ℝ) ^ ((7 : ℝ) / 24 + 157 / 10000) := by
            rw [hW₀_eq]
            have he : (X : ℝ) ^ ((7 : ℝ) / 24) / (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) *
                (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) = (X : ℝ) ^ ((7 : ℝ) / 24 + 157 / 10000) := by
              rw [← Real.rpow_sub hXpos, ← Real.rpow_add hXpos]; norm_num
            rw [← he]; ring
        _ ≤ 14 * (X : ℝ) ^ ((315 : ℝ) / 1000) :=
            mul_le_mul (by norm_num : (7 : ℝ) ≤ 14) (rpow_mono (by norm_num)) (by positivity) (by norm_num)
    have hvar_Φ : ∑ q' ∈ Finset.Ico L₁ L₂, |Φ (q' + 1) - Φ q'| ≤
        40 * (X : ℝ) ^ ((1 : ℝ) / 3 + 182 / 10000) :=
      card_caseD_var_phi hXr1 hXpos hD hm_ge hM_le hV_le hU_le hvI huI hΔ₀_eq hΔ₀_pos
        hyI hypos_r hg₂_pos hg₂_pos_r (by rw [hL₁]; exact Int.natCast_nonneg _) hL₂
    have hy'_X : (y' : ℝ) ≤ (X : ℝ) :=
      (Nat.cast_le.mpr hy'_le_M).trans (hM_le.trans ((rpow_mono (by norm_num)).trans_eq (Real.rpow_one _)))
    have hdivy' : (y'.divisors.card : ℝ) ≤ C_div * (X : ℝ) ^ ((1 : ℝ) / 4000) :=
      (hCdiv y' hy'_gt1.le).trans (by gcongr)
    have hexp_a : ∀ a ∈ Aset,
        ‖∑ q' ∈ Q_cop, e ((((-a * u' * c_inv) * invMod y' q' : ℤ) : ℝ) / y') *
          e (-(a : ℝ) * Φ q' / y')‖ ≤
          500 * C_div * (X : ℝ) ^ ((314 : ℝ) / 1000) * (Nat.gcd a.natAbs y' : ℝ) ^ ((1 : ℝ) / 4) := by
      intro a ha
      have ha_le_A : |(a : ℝ)| ≤ (A : ℝ) := by
        have haI' := Finset.mem_Icc.mp (Finset.mem_erase.mp ha).2
        have : |a| ≤ (A : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      exact card_caseD_exp_a hCdiv1 hCdiv hXr1 hXpos hXbig
        hD hDle hM_le hU_le huI hW₀_eq hW₀_pos hg₁_dvd hg₂_pos_r hg_pos hg_eq hy_gy' hysqf'
        hy'_gt1 hy'_pos_r hy'_le_M hc_cop hc_inv_mod hu'_eq hu'_ne hA_le hlen_I hvar_Φ ha_le_A
    have ha_nonzero := card_caseD_sum_gcd hXpos hXr1 hCdiv1
      hy'_gt1 hA_pos_r hdivy'
      (F := fun a => ‖∑ q' ∈ Q_cop, e ((((-a * u' * c_inv) * invMod y' q' : ℤ) : ℝ) / y') *
        e (-(a : ℝ) * Φ q' / y')‖) (fun a ha => hexp_a a ha)
    have hC2 : (1 : ℝ) ≤ C_div ^ 2 := one_le_pow₀ hCdiv1
    have hXp : (0 : ℝ) ≤ (X : ℝ) ^ ((315 : ℝ) / 1000) := Real.rpow_nonneg hXpos.le _
    refine hF_le_Q.trans ((hQ_fejer.trans (add_le_add ha0_term ha_nonzero)).trans ?_)
    have h14 : 14 * (X : ℝ) ^ ((315 : ℝ) / 1000) ≤ 3000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right (by linarith) hXp
    exact (add_le_add_left h14 _).trans_eq (by ring)
  · have hemp : Q_hit = ∅ := Finset.filter_eq_empty_iff.mpr fun q' hq' =>
      absurd hq' (by rw [Finset.Icc_eq_empty hL]; exact Finset.notMem_empty q')
    have h0 : (Q_hit.card : ℝ) = 0 := by rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn : (0 : ℝ) ≤ 5000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_div)) (Real.rpow_nonneg hXpos.le _)
    linarith

private lemma caseD_arch_bound {X m M T q y : ℕ} {Δ₀ W_max : ℝ}
    (hXpos : (0 : ℝ) < X) (hm_pos_r : (0 : ℝ) < m) (hΔ₀_pos : 0 < Δ₀) (hT_nn : (0 : ℝ) ≤ T)
    (hM1 : 1 ≤ M) (hqI : m ≤ q ∧ q ≤ M) (hy_le_M : y ≤ M) (hgap : Δ₀ ≤ (y : ℝ) - q)
    (hM5 : (T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000))
    (hΔ₀_eq : Δ₀ = (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000))
    (hWmax_eq : W_max = 4 * (X : ℝ) ^ ((185 : ℝ) / 10000)) :
    (T : ℝ) * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / ((X : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2)) ≤ W_max ∧
    (8 * (T : ℝ) * (M : ℝ) ^ 5 / (X : ℝ)) / ((m : ℝ) * Δ₀) ≤ 2 * W_max := by
  have hy2q2 : (m : ℝ) * Δ₀ ≤ (y : ℝ) ^ 2 - (q : ℝ) ^ 2 := by
    have hm_le_yq : (m : ℝ) ≤ (y : ℝ) + q := by
      linarith [show (m : ℝ) ≤ q from Nat.cast_le.mpr hqI.1, hgap, hΔ₀_pos]
    exact (mul_le_mul hm_le_yq hgap hΔ₀_pos.le (by positivity)).trans_eq (by ring)
  have h4 : 4 * (T : ℝ) * (M : ℝ) ^ 5 / ((X : ℝ) * ((m : ℝ) * Δ₀)) ≤ W_max := by
    calc 4 * (T : ℝ) * (M : ℝ) ^ 5 / ((X : ℝ) * ((m : ℝ) * Δ₀))
        = 4 * ((T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X)) / Δ₀ := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000) / Δ₀ := by gcongr
      _ = W_max := by rw [hWmax_eq, hΔ₀_eq, mul_div_assoc, ← Real.rpow_sub hXpos]; norm_num
  refine ⟨?_, ?_⟩
  · have hp := poly_qy_le hM1 hqI.2 hy_le_M
    calc (T : ℝ) * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / ((X : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2))
        ≤ ((T : ℝ) * (4 * (M : ℝ) ^ 5)) / ((X : ℝ) * ((m : ℝ) * Δ₀)) :=
          div_le_div₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hp hT_nn])
            (by positivity) (mul_le_mul_of_nonneg_left hy2q2 hXpos.le)
      _ = 4 * (T : ℝ) * (M : ℝ) ^ 5 / ((X : ℝ) * ((m : ℝ) * Δ₀)) := by ring
      _ ≤ W_max := h4
  · calc (8 * (T : ℝ) * (M : ℝ) ^ 5 / (X : ℝ)) / ((m : ℝ) * Δ₀)
        = 2 * (4 * (T : ℝ) * (M : ℝ) ^ 5 / ((X : ℝ) * ((m : ℝ) * Δ₀))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ 2 * W_max := mul_le_mul_of_nonneg_left h4 zero_le_two

private lemma caseD_h2_eq {X D m M T q y g₁ g₂ g y' : ℕ} {v u h₂₁ h₂₂ : ℤ} {Δ₀ W₀ W_max : ℝ}
    (hX1 : 1000 ≤ X) (hXpos : (0 : ℝ) < X) (hDpos : (0 : ℝ) < D) (hm_pos_r : (0 : ℝ) < m)
    (hT_nn : (0 : ℝ) ≤ T) (hM1 : 1 ≤ M) (hΔ₀_pos : 0 < Δ₀) (hy'_pos_r : (0 : ℝ) < y')
    (hM5 : (T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000))
    (hΔ₀_eq : Δ₀ = (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000))
    (hW₀_eq : W₀ = (X : ℝ) ^ ((7 : ℝ) / 24))
    (hWmax_eq : W_max = 4 * (X : ℝ) ^ ((185 : ℝ) / 10000))
    (hWmax_le_W₀ : W_max ≤ W₀)
    (hqI : m ≤ q ∧ q ≤ M) (hy_le_M : y ≤ M) (hgap1 : Δ₀ ≤ (y : ℝ) - q)
    (hy'_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) ≤ (y' : ℝ))
    (hg₁_eq : g₁ = Nat.gcd D y) (hg₂_eq : Nat.gcd q (y / g₁) = g₂)
    (hg_pos : 0 < g) (hg_eq : g = g₁ * g₂) (hy_gy' : g * y' = y)
    (hd1 : (y : ℤ) ∣ (D : ℤ) * h₂₁ * q + u) (hd2 : (y : ℤ) ∣ (D : ℤ) * h₂₂ * q + u)
    (hi1 : |(D : ℝ) * h₂₁ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)| ≤
      (D : ℝ) * T * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / X)
    (hi2 : |(D : ℝ) * h₂₂ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)| ≤
      (D : ℝ) * T * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / X) :
    h₂₁ = h₂₂ := by
  have hy₁_eq : g₁ * (y / g₁) = y := Nat.mul_div_cancel' (hg₁_eq ▸ Nat.gcd_dvd_right D y)
  have hd_diff : (y' : ℤ) ∣ h₂₁ - h₂₂ := by
    have hdsub : (y : ℤ) ∣ ((D * q : ℕ) : ℤ) * (h₂₁ - h₂₂) := by
      have : ((D * q : ℕ) : ℤ) * (h₂₁ - h₂₂) =
          ((D : ℤ) * h₂₁ * q + u) - ((D : ℤ) * h₂₂ * q + u) := by push_cast; ring
      rw [this]; exact dvd_sub hd1 hd2
    have hg₁_pos : 0 < g₁ := Nat.pos_of_ne_zero fun h0 => by simp [hg_eq, h0] at hg_pos
    have hc_eq : g₁ * (D / g₁) = D := Nat.mul_div_cancel' (hg₁_eq ▸ Nat.gcd_dvd_left D y)
    have hq_eq : g₂ * (q / g₂) = q := Nat.mul_div_cancel' (hg₂_eq ▸ Nat.gcd_dvd_left q (y / g₁))
    have hy'_eq : g₂ * y' = y / g₁ := Nat.eq_of_mul_eq_mul_left hg₁_pos
      (by rw [← mul_assoc, ← hg_eq, hy_gy', hy₁_eq])
    have hc_cop : (D / g₁).Coprime y' := by
      have h1 : (D / Nat.gcd D y).Coprime (y / Nat.gcd D y) :=
        Nat.coprime_div_gcd_div_gcd (hg₁_eq ▸ hg₁_pos)
      rw [← hg₁_eq] at h1
      exact h1.coprime_dvd_right ⟨g₂, by rw [← hy'_eq, mul_comm]⟩
    have hq_cop : (q / g₂).Coprime y' := by
      have hg₂_pos : 0 < g₂ := Nat.pos_of_ne_zero fun h0 => by simp [hg_eq, h0] at hg_pos
      have h1 := Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd q (y / g₁) by rwa [hg₂_eq])
      have hy'd : (y / g₁) / g₂ = y' := by rw [← hy'_eq, Nat.mul_div_cancel_left _ hg₂_pos]
      rwa [hg₂_eq, hy'd] at h1
    rcases hdsub with ⟨k, hk⟩
    have hd' : (y' : ℤ) ∣ (((D / g₁) * (q / g₂) : ℕ) : ℤ) * (h₂₁ - h₂₂) := by
      refine ⟨k, ?_⟩
      have h1 : ((D * q : ℕ) : ℤ) * (h₂₁ - h₂₂) =
          (g : ℤ) * ((((D / g₁) * (q / g₂) : ℕ) : ℤ) * (h₂₁ - h₂₂)) := by
        have hmul : D * q = g * ((D / g₁) * (q / g₂)) := by
          calc D * q = (g₁ * (D / g₁)) * (g₂ * (q / g₂)) := by rw [hc_eq, hq_eq]
            _ = (g₁ * g₂) * ((D / g₁) * (q / g₂)) := by ring
            _ = _ := by rw [← hg_eq]
        push_cast [hmul]; ring
      have h2 : (y : ℤ) * k = (g : ℤ) * ((y' : ℤ) * k) := by push_cast [← hy_gy']; ring
      rw [h1, h2] at hk
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') hk
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hd' (show y'.Coprime ((D / g₁) * (q / g₂)) from (hc_cop.mul_left hq_cop).symm)
  have hy2q2 : (m : ℝ) * Δ₀ ≤ (y : ℝ) ^ 2 - (q : ℝ) ^ 2 := by
    have hm_yq : (m : ℝ) ≤ (y : ℝ) + q := by linarith [show (m : ℝ) ≤ q from Nat.cast_le.mpr hqI.1]
    exact (mul_le_mul hm_yq hgap1 hΔ₀_pos.le (by positivity)).trans_eq (by ring)
  have hden : 0 < (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) :=
    mul_pos hDpos (lt_of_lt_of_le (by positivity) hy2q2)
  have h1 : (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) * |(h₂₁ : ℝ) - (h₂₂ : ℝ)| ≤
      2 * ((D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X) := by
    rw [← abs_of_pos hden, ← abs_mul]
    set cc := ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)
    have heq : (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) * ((h₂₁ : ℝ) - (h₂₂ : ℝ)) =
        ((D : ℝ) * h₂₁ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - cc) -
        ((D : ℝ) * h₂₂ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - cc) := by ring
    rw [heq]
    have hp := mul_le_mul_of_nonneg_left (poly_qy_le hM1 hqI.2 hy_le_M)
      (show (0 : ℝ) ≤ (D : ℝ) * T by positivity)
    have hdp : (D : ℝ) * T * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / X ≤
        (D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X := div_le_div_of_nonneg_right (by linarith) hXpos.le
    exact (abs_sub _ _).trans (by linarith)
  have h2 : |(h₂₁ : ℝ) - (h₂₂ : ℝ)| ≤ 2 * W_max := by
    have h1' : |(h₂₁ : ℝ) - (h₂₂ : ℝ)| * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) ≤
        8 * (T : ℝ) * (M : ℝ) ^ 5 / X :=
      le_of_mul_le_mul_left (by
        have heq : 2 * ((D : ℝ) * T * (4 * (M : ℝ) ^ 5) / X) =
            (D : ℝ) * (8 * (T : ℝ) * (M : ℝ) ^ 5 / X) := by ring
        linarith) hDpos
    calc |(h₂₁ : ℝ) - (h₂₂ : ℝ)|
        ≤ (8 * (T : ℝ) * (M : ℝ) ^ 5 / X) / ((m : ℝ) * Δ₀) :=
          (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hy2q2 (abs_nonneg _)).trans h1')
      _ ≤ 2 * W_max := (caseD_arch_bound hXpos hm_pos_r hΔ₀_pos hT_nn hM1 hqI hy_le_M hgap1 hM5 hΔ₀_eq hWmax_eq).2
  have h3 : W₀ < (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) := by
    rw [hW₀_eq]; exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < X by omega)) (by norm_num)
  have habs_lt : |(h₂₁ : ℝ) - (h₂₂ : ℝ)| < (y' : ℝ) := by linarith
  rcases hd_diff with ⟨k, hk⟩
  have hkr : (y' : ℝ) * |(k : ℝ)| < (y' : ℝ) * 1 := by
    have : (h₂₁ : ℝ) - (h₂₂ : ℝ) = (y' : ℝ) * k := by exact_mod_cast hk
    rw [this, abs_mul, abs_of_pos hy'_pos_r] at habs_lt; linarith
  have hk1 : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_left hkr hy'_pos_r.le
  have hkb := abs_lt.mp hk1
  have hk0 : k = 0 := by omega
  rw [hk0, mul_zero] at hk; omega

private lemma caseD_distInt_le {X D m M T q q' y g₁ g₂ g y' c : ℕ} {v u u' c_inv h₂ : ℤ}
    {Δ₀ W₀ W_max : ℝ}
    (hXpos : (0 : ℝ) < X) (hDpos : (0 : ℝ) < D) (hm_pos_r : (0 : ℝ) < m) (hT_nn : (0 : ℝ) ≤ T)
    (hM1 : 1 ≤ M) (hΔ₀_pos : 0 < Δ₀) (hg_pos : 0 < g) (hy'_gt1 : 1 < y') (hy'_pos_r : (0 : ℝ) < y')
    (hM5 : (T : ℝ) * (M : ℝ) ^ 5 / ((m : ℝ) * X) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 35 / 10000))
    (hΔ₀_eq : Δ₀ = (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000))
    (hWmax_eq : W_max = 4 * (X : ℝ) ^ ((185 : ℝ) / 10000))
    (hWmax_le_W₀ : W_max ≤ W₀)
    (hqI : m ≤ q ∧ q ≤ M) (hy_le_M : y ≤ M) (hgap : Δ₀ ≤ (y : ℝ) - q)
    (hc_eq : g₁ * c = D) (hq_eq : g₂ * q' = q) (hg_eq : g = g₁ * g₂) (hy_gy' : g * y' = y)
    (hu'_eq : (g : ℤ) * u' = u) (hc_inv_mod : (y' : ℤ) ∣ (c : ℤ) * c_inv - 1)
    (hq'_cop : Int.gcd (q' : ℤ) y' = 1)
    (hd : (y : ℤ) ∣ (D : ℤ) * h₂ * q + u)
    (hi : |(D : ℝ) * h₂ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) - ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)| ≤
      (D : ℝ) * T * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / X) :
    distInt ((((-u' * c_inv * invMod y' (q' : ℤ) : ℤ) : ℝ) -
      (((u : ℝ) * (g₂ : ℝ) * ((q' : ℤ) : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
        ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * ((q' : ℤ) : ℝ)) ^ 2))) / (y' : ℝ)) ≤
      W₀ / (y' : ℝ) := by
  set Φq : ℝ := (((u : ℝ) * (g₂ : ℝ) * ((q' : ℤ) : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
    ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * ((q' : ℤ) : ℝ)) ^ 2))
  have hmod_h₂ : (y' : ℤ) ∣ h₂ - (-u' * c_inv * invMod y' (q' : ℤ)) := by
    rcases hd with ⟨k, hk⟩
    have hd' : (y' : ℤ) ∣ (c : ℤ) * (q' : ℤ) * h₂ + u' := by
      refine ⟨k, ?_⟩
      have h1 : (D : ℤ) * h₂ * q + u = (g : ℤ) * ((c : ℤ) * q' * h₂ + u') := by
        have hDz : (D : ℤ) = (g₁ : ℤ) * c := by exact_mod_cast hc_eq.symm
        have hqz : (q : ℤ) = (g₂ : ℤ) * q' := by exact_mod_cast hq_eq.symm
        have hgz : (g : ℤ) = (g₁ : ℤ) * g₂ := by exact_mod_cast hg_eq
        rw [← hu'_eq, hDz, hqz, hgz]; ring
      have h2 : (y : ℤ) * k = (g : ℤ) * ((y' : ℤ) * k) := by
        have : (y : ℤ) = (g : ℤ) * y' := by exact_mod_cast hy_gy'.symm
        rw [this]; ring
      rw [h1, h2] at hk
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') hk
    have hq_inv := mul_invMod_emod hy'_gt1 hq'_cop
    have hid : h₂ - (-u' * c_inv * invMod y' (q' : ℤ)) =
        c_inv * invMod y' (q' : ℤ) * ((c : ℤ) * q' * h₂ + u') -
        h₂ * ((c : ℤ) * c_inv - 1) -
        h₂ * (c : ℤ) * c_inv * ((q' : ℤ) * invMod y' (q' : ℤ) - 1) := by ring
    rw [hid]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hc_inv_mod _))
      (dvd_mul_of_dvd_right hq_inv _)
  have harch : |(h₂ : ℝ) - Φq| ≤ W_max := by
    have hqz : (g₂ : ℝ) * ((q' : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
    have hy2q2_pos : 0 < (y : ℝ) ^ 2 - (q : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q, hgap, hΔ₀_pos]
    have hden : 0 < (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) := mul_pos hDpos hy2q2_pos
    have h1 : |(h₂ : ℝ) - Φq| ≤
        (T : ℝ) * y * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) / ((X : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2)) := by
      have hΦ : Φq = (((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)) /
          ((D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2)) := by simp only [Φq, mul_assoc (u : ℝ), hqz]
      rw [hΦ, le_div_iff₀ (by positivity)]
      have hfac : (D : ℝ) * h₂ * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) -
          ((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1) =
          (D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2) *
            ((h₂ : ℝ) - (((u : ℝ) * q - (v : ℝ) * y) * ((y : ℝ) ^ 2 + 1)) /
              ((D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2))) := by
        rw [mul_sub ((D : ℝ) * ((y : ℝ) ^ 2 - (q : ℝ) ^ 2)), mul_div_cancel₀ _ hden.ne']; ring
      rw [hfac, abs_mul, abs_of_pos hden, le_div_iff₀ hXpos] at hi
      exact le_of_mul_le_mul_left (by linarith) hDpos
    exact h1.trans (caseD_arch_bound hXpos hm_pos_r hΔ₀_pos hT_nn hM1 hqI hy_le_M hgap hM5 hΔ₀_eq hWmax_eq).1
  rcases hmod_h₂ with ⟨k, hk⟩
  have hkr : ((-u' * c_inv * invMod y' (q' : ℤ) : ℤ) : ℝ) = (h₂ : ℝ) - (y' : ℝ) * k := by
    have : (-u' * c_inv * invMod y' (q' : ℤ) : ℤ) = h₂ - (y' : ℤ) * k := by omega
    exact_mod_cast this
  set α : ℝ := (((-u' * c_inv * invMod y' (q' : ℤ) : ℤ) : ℝ) - Φq) / (y' : ℝ)
  have hsub : α - (-(k : ℤ) : ℝ) = ((h₂ : ℝ) - Φq) / (y' : ℝ) := by
    have hy'0 : (y' : ℝ) ≠ 0 := hy'_pos_r.ne'
    calc α - (-(k : ℤ) : ℝ) = ((h₂ : ℝ) - (y' : ℝ) * k - Φq) / y' + (k : ℝ) := by
          simp only [α, hkr]; ring
      _ = (((h₂ : ℝ) - Φq) + (y' : ℝ) * (-(k : ℝ))) / y' + (k : ℝ) := by ring
      _ = ((h₂ : ℝ) - Φq) / y' + (-(k : ℝ)) + (k : ℝ) := by rw [add_div, mul_div_cancel_left₀ _ hy'0]
      _ = ((h₂ : ℝ) - Φq) / y' := by ring
  calc distInt α ≤ |α - (-(k : ℤ) : ℝ)| := by simpa only [Int.cast_neg] using distInt_le_abs_sub_int α (-k)
    _ = |(h₂ : ℝ) - Φq| / (y' : ℝ) := by rw [hsub, abs_div, abs_of_pos hy'_pos_r]
    _ ≤ W₀ / (y' : ℝ) := div_le_div_of_nonneg_right (harch.trans hWmax_le_W₀) hy'_pos_r.le

private lemma card_hitSet_caseD {X D : ℕ} {C_div : ℝ} (hCdiv1 : 1 ≤ C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 4000))
    (hX1 : 1000 ≤ X) (hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000)) :
    let Δ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)
    let G₀ : ℕ := ⌊(X : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
    (((hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ Nat.gcd t.1.1 t.1.2 ≤ G₀)).card : ℝ) ≤
      10 ^ 7 * C_div ^ 3 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  intro Δ₀ G₀
  obtain ⟨hm_ge, hm_le, hm_pos, hM_le, hMm, hT_ge, hT_le, hT_pos, hV_le, hU_le, hBc, hM5, hVU_card0⟩ :=
    hit_params hX1 hXbig hD hDle
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have rpow_ge_1000 : ∀ {a : ℝ}, (1 : ℝ) / 10000 ≤ a → (1000 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => hXbig.trans (rpow_mono ha)
  set m := baseLo X; set M := baseHi X; set T := freqCut X
  have hB_eq : baseSet X = (Finset.Icc m M).filter Squarefree := rfl
  have hT_eq : freqCut X = T := rfl
  clear_value m M T
  set B := (Finset.Icc m M).filter Squarefree
  rw [hB_eq] at hBc
  set V : ℕ := 3 * D * T; set U : ℕ := 3 * D * T * T
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hpoly_le : ∀ {q y : ℕ}, q ≤ M → y ≤ M →
      (y : ℝ) * ((q : ℝ) ^ 2 + 1) * ((y : ℝ) ^ 2 + 1) ≤ 4 * (M : ℝ) ^ 5 :=
    fun hq hy => poly_qy_le (by omega) hq hy
  have mem_hit : ∀ {q y : ℕ} {h₁ h₂ : ℤ}, ((q, y), (h₁, h₂)) ∈ hitSet X D →
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X := by
    intro q y h₁ h₂ h; have h' := mem_hitSet_iff.mp h; rwa [hB_eq, hT_eq] at h'
  let VU : Finset (ℤ × ℤ) :=
    Finset.Icc (-(V : ℤ)) (V : ℤ) ×ˢ ((Finset.Icc (-(U : ℤ)) (U : ℤ)).erase 0)
  have hVU_card : (VU.card : ℝ) ≤ 325 * (X : ℝ) ^ ((34 : ℝ) / 10000) := hVU_card0
  have hhit_props := hitSet_diophantine hX1 hXbig hD hDle
  simp only [hT_eq] at hhit_props
  have hh₁_uniq := hitSet_h1_uniq hX1 hXbig hD
  generalize hH_gen : hitSet X D = H_hit at *
  clear hH_gen
  generalize hv_gen : hitV D = vOf at *; generalize hu_gen : hitU D = uOf at *; clear hv_gen hu_gen
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  set H_D := (H_hit).filter (fun t => (uOf) t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ Nat.gcd t.1.1 t.1.2 ≤ G₀)
  let g₂Of : ℕ → ℕ → ℕ := fun q y => Nat.gcd q (y / Nat.gcd D y)
  let idxD := (VU ×ˢ B).sigma (fun p =>
    ((p.2 / Nat.gcd D p.2).divisors).filter (fun g₂ => g₂ ≤ G₀ ∧ ((Nat.gcd D p.2 * g₂ : ℕ) : ℤ) ∣ p.1.2))
  let projD : (ℕ × ℕ) × (ℤ × ℤ) → Σ _ : (ℤ × ℤ) × ℕ, ℕ :=
    fun t => ⟨(((vOf) t, (uOf) t), t.1.2), g₂Of t.1.1 t.1.2⟩
  have hmaps : ∀ t ∈ H_D, projD t ∈ idxD := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htH, hune, _, hgcd⟩
    have hp := hhit_props t htH
    rcases t with ⟨⟨q, y⟩, ⟨h₁, h₂⟩⟩
    rcases mem_hit htH with ⟨_, hyB, _, _, _, _⟩
    have hyI := (Finset.mem_filter.mp hyB).1
    have hypos : 0 < y := lt_of_lt_of_le (show 0 < m by omega) (Finset.mem_Icc.mp hyI).1
    set g₁ := Nat.gcd D y
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left y hD
    set y₁ := y / g₁
    have hy₁_pos : 0 < y₁ := Nat.div_pos (Nat.le_of_dvd hypos (Nat.gcd_dvd_right D y)) hg₁_pos
    set g₂ := Nat.gcd q y₁
    have hg₂_le : g₂ ≤ G₀ := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right q hypos)
      (Nat.dvd_gcd (Nat.gcd_dvd_left q y₁)
        (dvd_trans (Nat.gcd_dvd_right q y₁) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right D y))))).trans hgcd
    have hgd_y : g₁ * g₂ ∣ y := by
      conv_rhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right D y)]
      exact Nat.mul_dvd_mul_left g₁ (Nat.gcd_dvd_right q y₁)
    have hgd_Dq : g₁ * g₂ ∣ D * q :=
      Nat.mul_dvd_mul (Nat.gcd_dvd_left D y) (Nat.gcd_dvd_left q y₁)
    have hgd_u : ((g₁ * g₂ : ℕ) : ℤ) ∣ (uOf) ((q, y), (h₁, h₂)) := by
      have h1 : ((g₁ * g₂ : ℕ) : ℤ) ∣ (D : ℤ) * h₂ * q + (uOf) ((q, y), (h₁, h₂)) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hgd_y) hp.2.2.2.2
      have h2 : ((g₁ * g₂ : ℕ) : ℤ) ∣ (D : ℤ) * h₂ * q := by
        have : (D : ℤ) * h₂ * q = ((D * q : ℕ) : ℤ) * h₂ := by push_cast; ring
        rw [this]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hgd_Dq) h₂
      simpa using dvd_sub h1 h2
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hune, hp.2.1⟩⟩, hyB⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q y₁, hy₁_pos.ne'⟩,
        hg₂_le, hgd_u⟩⟩
  set W₀ : ℝ := (X : ℝ) ^ ((7 : ℝ) / 24)
  set W_max : ℝ := 4 * (X : ℝ) ^ ((185 : ℝ) / 10000)
  have hWmax_le_W₀ : W_max ≤ W₀ := by
    calc W_max ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((185 : ℝ) / 10000) := by
          simp only [W_max]; gcongr; linarith
      _ = (X : ℝ) ^ ((186 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ W₀ := rpow_mono (by norm_num)
  have hfibD : ∀ idx ∈ idxD,
      ((H_D.filter (fun t => projD t = idx)).card : ℝ) ≤
        5000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000) := by
    rintro ⟨⟨⟨v, u⟩, y⟩, g₂⟩ hidx
    rcases Finset.mem_sigma.mp hidx with ⟨hpVB, hg₂F⟩
    rcases Finset.mem_product.mp hpVB with ⟨hvu, hyB⟩
    rcases Finset.mem_product.mp hvu with ⟨hvI, huE⟩
    rcases Finset.mem_erase.mp huE with ⟨hune, huI⟩
    rcases Finset.mem_filter.mp hyB with ⟨hyI, hysqf⟩
    rcases Finset.mem_filter.mp hg₂F with ⟨hg₂_div, hg₂_le, hgu_dvd⟩
    have hypos : 0 < y := lt_of_lt_of_le (show 0 < m by omega) (Finset.mem_Icc.mp hyI).1
    have hypos_r : (0 : ℝ) < y := Nat.cast_pos.mpr hypos
    set g₁ := Nat.gcd D y
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left y hD
    set y₁ := y / g₁
    have hy₁_eq : g₁ * y₁ = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right D y)
    have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_mem_divisors hg₂_div
    have hg₂_pos_r : (0 : ℝ) < g₂ := Nat.cast_pos.mpr hg₂_pos
    have hg₂_dvd : g₂ ∣ y₁ := Nat.dvd_of_mem_divisors hg₂_div
    set y' := y₁ / g₂
    have hy'_eq : g₂ * y' = y₁ := Nat.mul_div_cancel' hg₂_dvd
    set g := g₁ * g₂
    have hg_pos : 0 < g := Nat.mul_pos hg₁_pos hg₂_pos
    have hy_gy' : g * y' = y := by simp only [g]; rw [mul_assoc, hy'_eq, hy₁_eq]
    have hy'_sqf : Squarefree y' := hysqf.squarefree_of_dvd ⟨g, by rw [← hy_gy', mul_comm]⟩
    have hG₀_le : (G₀ : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 1000) := Nat.floor_le (by positivity)
    have hg_le : (g : ℝ) ≤ (X : ℝ) ^ ((152 : ℝ) / 10000) := by
      push_cast [g]
      calc (g₁ : ℝ) * g₂
          ≤ (D : ℝ) * G₀ := mul_le_mul
            (Nat.cast_le.mpr (Nat.le_of_dvd hD (Nat.gcd_dvd_left D y)))
            (Nat.cast_le.mpr hg₂_le) (Nat.cast_nonneg _) hDpos.le
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((15 : ℝ) / 1000) := by gcongr
        _ = (X : ℝ) ^ ((152 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
    have hy'_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000) ≤ (y' : ℝ) := by
      have hgy : (g : ℝ) * y' = (y : ℝ) := by exact_mod_cast hy_gy'
      have hym : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ) := hm_ge.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hyI).1)
      have h1 : (X : ℝ) ^ ((152 : ℝ) / 10000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000)) =
          2 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.rpow_add hXpos]; norm_num
      have h2 : (g : ℝ) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000)) ≤ (g : ℝ) * y' := by
        calc (g : ℝ) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000))
            ≤ (X : ℝ) ^ ((152 : ℝ) / 10000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 3 - 152 / 10000)) := by gcongr
          _ ≤ (g : ℝ) * y' := by linarith
      exact le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hg_pos)
    have hy'_gt1 : 1 < y' := by
      have : (2000 : ℝ) ≤ (y' : ℝ) := by
        linarith [rpow_ge_1000 (show (1 : ℝ) / 10000 ≤ 1 / 3 - 152 / 10000 by norm_num)]
      exact_mod_cast (show (1 : ℝ) < y' by linarith)
    have hy'_pos_r : (0 : ℝ) < y' := Nat.cast_pos.mpr hy'_gt1.le
    have hy'_le_M : y' ≤ M := (Nat.le_of_dvd hypos ⟨g, by rw [← hy_gy', mul_comm]⟩).trans (Finset.mem_Icc.mp hyI).2
    set c : ℕ := D / g₁
    have hc_eq : g₁ * c = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D y)
    have hc_cop : c.Coprime y' :=
      (Nat.coprime_div_gcd_div_gcd hg₁_pos).coprime_dvd_right ⟨g₂, by rw [mul_comm y' g₂, hy'_eq]⟩
    set u' : ℤ := u / (g : ℤ)
    have hu'_eq : (g : ℤ) * u' = u := Int.mul_ediv_cancel' hgu_dvd
    have hu'_ne : u' ≠ 0 := fun h0 => hune (by rw [← hu'_eq, h0, mul_zero])
    set L₁ : ℤ := (⌈(m : ℝ) / g₂⌉₊ : ℤ)
    set L₂ : ℤ := ⌊((y : ℝ) - Δ₀) / g₂⌋
    let Φ : ℤ → ℝ := fun t =>
      (((u : ℝ) * (g₂ : ℝ) * (t : ℝ) - (v : ℝ) * (y : ℝ)) * ((y : ℝ) ^ 2 + 1)) /
        ((D : ℝ) * ((y : ℝ) ^ 2 - ((g₂ : ℝ) * (t : ℝ)) ^ 2))
    set c_inv : ℤ := invMod y' (c : ℤ)
    have hc_inv_mod : (y' : ℤ) ∣ (c : ℤ) * c_inv - 1 :=
      mul_invMod_emod hy'_gt1 (show Int.gcd (c : ℤ) y' = 1 from hc_cop)
    let αOf : ℤ → ℝ := fun q' =>
      (((-u' * c_inv * invMod y' q' : ℤ) : ℝ) - Φ q') / (y' : ℝ)
    let Q_hit : Finset ℤ := (Finset.Icc L₁ L₂).filter
      (fun q' => Int.gcd q' y' = 1 ∧ distInt (αOf q') ≤ W₀ / (y' : ℝ))
    set F := H_D.filter (fun t => projD t = ⟨((v, u), y), g₂⟩)
    clear_value c u' c_inv
    have hF_le_Q : F.card ≤ Q_hit.card := by
      refine Finset.card_le_card_of_injOn (fun t => ((t.1.1 / g₂ : ℕ) : ℤ)) ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htD, heq⟩
        rcases Finset.mem_filter.mp htD with ⟨htH, _, hgap, _⟩
        have hs := Sigma.mk.inj heq
        have hp1 := Prod.mk.inj hs.1
        have hvu_eq := Prod.mk.inj hp1.1
        have hy_t : t.1.2 = y := hp1.2
        have hg₂_t : g₂Of t.1.1 y = g₂ := by rw [← hy_t]; exact eq_of_heq hs.2
        have hprops := hhit_props t htH
        rcases t with ⟨⟨q, y₀⟩, ⟨h₁, h₂⟩⟩
        dsimp only at hy_t hvu_eq hg₂_t hgap hprops ⊢
        subst y₀
        rcases mem_hit htH with ⟨hqB, _, hqy, _, _, _⟩
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqB).1
        have hqpos_r : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        set q' : ℕ := q / g₂
        have hq_eq : g₂ * q' = q := Nat.mul_div_cancel' (hg₂_t ▸ Nat.gcd_dvd_left q y₁)
        have hq'_cop : Int.gcd (q' : ℤ) y' = 1 := by
          change q'.Coprime y'
          have hgq : Nat.gcd q y₁ = g₂ := hg₂_t
          simpa [q', y', hgq] using Nat.coprime_div_gcd_div_gcd (show 0 < Nat.gcd q y₁ by rw [hgq]; omega)
        have hL₁_le : L₁ ≤ (q' : ℤ) := by
          have : ⌈(m : ℝ) / g₂⌉₊ ≤ q' := Nat.ceil_le.mpr (by
            rw [div_le_iff₀ hg₂_pos_r]
            have : (m : ℝ) ≤ (g₂ : ℝ) * q' := by exact_mod_cast (hq_eq.symm ▸ hqI.1)
            linarith)
          exact Int.ofNat_le.mpr this
        have hL₂_ge : (q' : ℤ) ≤ L₂ := Int.le_floor.mpr (by
          rw [le_div_iff₀ hg₂_pos_r]
          have : (g₂ : ℝ) * q' = (q : ℝ) := by exact_mod_cast hq_eq
          push_cast; linarith)
        have hdist_q' : distInt (αOf (q' : ℤ)) ≤ W₀ / (y' : ℝ) :=
          caseD_distInt_le hXpos hDpos hm_pos_r hT_pos_r.le
            (by omega) hΔ₀_pos hg_pos hy'_gt1 hy'_pos_r hM5 rfl rfl hWmax_le_W₀ hqI
            (Finset.mem_Icc.mp hyI).2 hgap hc_eq hq_eq rfl hy_gy' hu'_eq hc_inv_mod hq'_cop
            (by have h := hprops.2.2.2.2; rwa [hvu_eq.2] at h)
            (by have h := hprops.2.2.2.1; rwa [hvu_eq.1, hvu_eq.2] at h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL₁_le, hL₂_ge⟩, hq'_cop, hdist_q'⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases Finset.mem_filter.mp ht₁ with ⟨htD1, hp1⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨htD2, hp2⟩
        rcases Finset.mem_filter.mp htD1 with ⟨h1H, _, hgap1, _⟩
        rcases Finset.mem_filter.mp htD2 with ⟨h2H, _, _, _⟩
        have hs1 := Sigma.mk.inj hp1; have hs2 := Sigma.mk.inj hp2
        have hvu1 := Prod.mk.inj (Prod.mk.inj hs1.1).1
        have hvu2 := Prod.mk.inj (Prod.mk.inj hs2.1).1
        have hy1 : t₁.1.2 = y := (Prod.mk.inj hs1.1).2
        have hy2 : t₂.1.2 = y := (Prod.mk.inj hs2.1).2
        have hg₂_1 : g₂Of t₁.1.1 y = g₂ := by rw [← hy1]; exact eq_of_heq hs1.2
        have hg₂_2 : g₂Of t₂.1.1 y = g₂ := by rw [← hy2]; exact eq_of_heq hs2.2
        have hq_eq : t₁.1.1 = t₂.1.1 := by
          have hd1 : g₂ ∣ t₁.1.1 := hg₂_1 ▸ Nat.gcd_dvd_left t₁.1.1 y₁
          have hd2 : g₂ ∣ t₂.1.1 := hg₂_2 ▸ Nat.gcd_dvd_left t₂.1.1 y₁
          have hdiv : t₁.1.1 / g₂ = t₂.1.1 / g₂ := Int.ofNat.inj heq
          rw [← Nat.mul_div_cancel' hd1, hdiv, Nat.mul_div_cancel' hd2]
        set q : ℕ := t₁.1.1
        have hpr1 := hhit_props t₁ h1H; have hpr2 := hhit_props t₂ h2H
        have hqI : m ≤ q ∧ q ≤ M := by
          have h0 := h1H; rcases t₁ with ⟨⟨_, _⟩, ⟨_, _⟩⟩
          exact Finset.mem_Icc.mp (Finset.mem_filter.mp (mem_hit h0).1).1
        have hh₂_eq : t₁.2.2 = t₂.2.2 :=
          caseD_h2_eq hX1 hXpos hDpos hm_pos_r hT_pos_r.le (by omega) hΔ₀_pos hy'_pos_r
            hM5 rfl rfl rfl hWmax_le_W₀ hqI (Finset.mem_Icc.mp hyI).2 (by simpa [q, hy1] using hgap1)
            hy'_ge rfl hg₂_1 hg_pos rfl hy_gy'
            (by have h := hpr1.2.2.2.2; rwa [hy1, hvu1.2] at h)
            (by have h := hpr2.2.2.2.2; rwa [hy2, hvu2.2, ← hq_eq] at h)
            (by have h := hpr1.2.2.2.1; rwa [hy1, hvu1.1, hvu1.2] at h)
            (by have h := hpr2.2.2.2.1; rwa [hy2, hvu2.1, hvu2.2, ← hq_eq] at h)
        exact hh₁_uniq t₁ h1H t₂ h2H (Prod.ext hq_eq (hy1.trans hy2.symm)) hh₂_eq
          (hvu1.1.trans hvu2.1.symm) (hvu1.2.trans hvu2.2.symm)
    exact card_caseD_fejer_kloost hCdiv1 hCdiv hXr1 hXpos hXbig hD hDle hm_ge hM_le hV_le hU_le hvI huI rfl rfl
      (Finset.mem_Icc.mp hyI) hypos_r (Nat.gcd_dvd_left D y) hg₂_pos hg₂_pos_r
      ((Nat.cast_le.mpr hg₂_le).trans (hG₀_le.trans ((rpow_mono (show (15 : ℝ) / 1000 ≤ 1 / 3 by norm_num)).trans (by linarith))))
      hg_pos rfl hy_gy' hy'_sqf hy'_gt1 hy'_pos_r
      hy'_le_M hy'_ge hc_cop hc_inv_mod hu'_eq hu'_ne rfl rfl (Nat.cast_nonneg _) (Nat.cast_le.mpr hF_le_Q)
  have hidxD : (idxD.card : ℝ) ≤ 325 * C_div * (X : ℝ) ^ ((1 : ℝ) / 3 + 415 / 100000) := by
    simp only [idxD, Finset.card_sigma, Nat.cast_sum]
    have hdiv_le : ∀ p ∈ VU ×ˢ B,
        ((((p.2 / Nat.gcd D p.2).divisors).filter
          (fun g₂ => g₂ ≤ G₀ ∧ ((Nat.gcd D p.2 * g₂ : ℕ) : ℤ) ∣ p.1.2)).card : ℝ) ≤
          C_div * (X : ℝ) ^ ((1 : ℝ) / 4000) := by
      rintro ⟨_, y⟩ hp
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hypos : 0 < y := by omega
      set y₁ := y / Nat.gcd D y
      have hy₁_pos : 1 ≤ y₁ := Nat.div_pos (Nat.le_of_dvd hypos (Nat.gcd_dvd_right D y))
        (Nat.gcd_pos_of_pos_left y hD)
      have hy₁_X : (y₁ : ℝ) ≤ (X : ℝ) :=
        (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans hyI.2)).trans
          (hM_le.trans ((rpow_mono (by norm_num)).trans_eq (Real.rpow_one _)))
      exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        ((hCdiv y₁ hy₁_pos).trans (by gcongr))
    calc _ ≤ ((VU.card : ℝ) * (B.card : ℝ)) * (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) :=
          (Finset.sum_le_sum hdiv_le).trans (by simp [Finset.card_product, mul_assoc])
      _ ≤ ((325 * (X : ℝ) ^ ((34 : ℝ) / 10000)) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) *
          (C_div * (X : ℝ) ^ ((1 : ℝ) / 4000)) := by gcongr; exact hBc.trans hM_le
      _ = 325 * C_div * ((X : ℝ) ^ ((34 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) *
          (X : ℝ) ^ ((1 : ℝ) / 4000)) := by ring
      _ = 325 * C_div * (X : ℝ) ^ ((1 : ℝ) / 3 + 415 / 100000) := by
          simp only [← Real.rpow_add hXpos]; norm_num
  calc (H_D.card : ℝ)
      ≤ (idxD.card : ℝ) * (5000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000)) := by
        have : (H_D.card : ℝ) = ∑ idx ∈ idxD, ((H_D.filter (fun t => projD t = idx)).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
        rw [this]; exact (Finset.sum_le_sum hfibD).trans (by simp)
    _ ≤ (325 * C_div * (X : ℝ) ^ ((1 : ℝ) / 3 + 415 / 100000)) *
        (5000 * C_div ^ 2 * (X : ℝ) ^ ((315 : ℝ) / 1000)) := by gcongr
    _ = 1625000 * C_div ^ 3 * ((X : ℝ) ^ ((1 : ℝ) / 3 + 415 / 100000) * (X : ℝ) ^ ((315 : ℝ) / 1000)) := by ring
    _ = 1625000 * C_div ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 3 + 31915 / 100000) := by
        rw [← Real.rpow_add hXpos]; norm_num
    _ ≤ 10 ^ 7 * C_div ^ 3 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
        calc 1625000 * C_div ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 3 + 31915 / 100000)
            ≤ 10 ^ 7 * C_div ^ 3 * (X : ℝ) ^ ((1 : ℝ) / 3 + 31915 / 100000) := by gcongr; norm_num
          _ ≤ 10 ^ 7 * C_div ^ 3 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by gcongr; norm_num

private lemma card_hitSet_le :
    ∃ C_hit : ℝ, 1 ≤ C_hit ∧ ∃ X₀ : ℕ, 1000 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) →
        ((hitSet X D).card : ℝ) ≤ C_hit * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by
  obtain ⟨C_div, hCdiv1, hCdiv⟩ := divisors_card_le_rpow (1 / 4000) (by norm_num) (by norm_num)
  obtain ⟨X₀, hX₀_lo, hX₀_big⟩ : ∃ X₀ : ℕ, 1000 ≤ X₀ ∧ (1000 : ℝ) ^ (10000 : ℝ) ≤ (X₀ : ℝ) :=
    ⟨Nat.ceil ((1000 : ℝ) ^ (10000 : ℝ)) + 1000, Nat.le_add_left 1000 _,
     (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1000)⟩
  refine ⟨10 ^ 8 * C_div ^ 3, by nlinarith [pow_le_pow_left₀ zero_le_one hCdiv1 3], X₀, hX₀_lo, ?_⟩
  intro X hX D hD hDle
  have hX1 : 1000 ≤ X := hX₀_lo.trans hX
  have hXbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := by
    have h1 : (1000 : ℝ) ^ (10000 : ℝ) ≤ (X : ℝ) := hX₀_big.trans (Nat.cast_le.mpr hX)
    calc (1000 : ℝ) = ((1000 : ℝ) ^ (10000 : ℝ)) ^ ((1 : ℝ) / 10000) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  clear hX₀_big
  set Δ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 3 - 15 / 1000)
  set G₀ : ℕ := ⌊(X : ℝ) ^ ((15 : ℝ) / 1000)⌋₊
  let H_A := (hitSet X D).filter (fun t => hitU D t = 0)
  let H_B := (hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ (t.1.2 : ℝ) - (t.1.1 : ℝ) < Δ₀)
  let H_C := (hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ G₀ < Nat.gcd t.1.1 t.1.2)
  let H_D := (hitSet X D).filter (fun t => hitU D t ≠ 0 ∧ Δ₀ ≤ (t.1.2 : ℝ) - (t.1.1 : ℝ) ∧ Nat.gcd t.1.1 t.1.2 ≤ G₀)
  have hcover : hitSet X D ⊆ H_A ∪ H_B ∪ H_C ∪ H_D := by
    intro t ht
    by_cases hu : hitU D t = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hu⟩)))
    · by_cases hgap : (t.1.2 : ℝ) - (t.1.1 : ℝ) < Δ₀
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hu, hgap⟩)))
      · push Not at hgap
        by_cases hgcd : G₀ < Nat.gcd t.1.1 t.1.2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hu, hgap, hgcd⟩))
        · push Not at hgcd
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hu, hgap, hgcd⟩)
  have hcard_split : ((hitSet X D).card : ℝ) ≤
      (H_A.card : ℝ) + (H_B.card : ℝ) + (H_C.card : ℝ) + (H_D.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hcard_A : (H_A.card : ℝ) ≤ 10 ^ 5 * C_div * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
    card_hitSet_caseA hCdiv1 hCdiv hX1 hXbig hD hDle
  have hcard_B : (H_B.card : ℝ) ≤ 10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
    card_hitSet_caseB hX1 hXbig hD hDle
  have hcard_C : (H_C.card : ℝ) ≤ 10 ^ 5 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
    card_hitSet_caseC hX1 hXbig hD hDle
  have hcard_D : (H_D.card : ℝ) ≤ 10 ^ 7 * C_div ^ 3 * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) :=
    card_hitSet_caseD hCdiv1 hCdiv hX1 hXbig hD hDle
  have hC3 : C_div ≤ C_div ^ 3 := by nlinarith [sq_nonneg (C_div - 1)]
  have h1C3 : (1 : ℝ) ≤ C_div ^ 3 := by linarith
  have hXp : 0 < (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) := by positivity
  nlinarith [hcard_split, hcard_A, hcard_B, hcard_C, hcard_D]

/-! ### Section 5: High-order box-convolution kernels, second moment, and summability -/

/-- `r`-fold modular box-convolution kernel on `ℤ / q ℤ` supported in `{0, ..., r*(H-1)}`. -/
private noncomputable def modCoeff (r q H : ℕ) (h : ℤ) : ℂ :=
  (1 / ((q : ℂ) * (H : ℂ) ^ (r - 1))) *
    (∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))) ^ r

private noncomputable def modKernel (r q H : ℕ) (x : ℤ) : ℂ :=
  ∑ h ∈ symRange q, modCoeff r q H h * e ((h : ℝ) * (x : ℝ) / q)

private lemma modKernel_props (r : ℕ) (hr : 2 ≤ r) {b : ℕ} (hb : 5 * r ≤ b) :
    let q : ℕ := b ^ 2 + 1
    let H : ℕ := b / r
    (∀ x : ℤ, (x % (q : ℤ) ≥ (b : ℤ)) → modKernel r q H x = 0) ∧
    modCoeff r q H 0 = ((H : ℝ) / (q : ℝ) : ℂ) ∧
    (1 / (3 * (r : ℝ) * (b : ℝ)) ≤ (H : ℝ) / (q : ℝ)) ∧
    (∀ h : ℤ, ‖modCoeff r q H h‖ ≤ 1 / (b : ℝ)) ∧
    (∀ h ∈ symRange q, h ≠ 0 →
      ‖modCoeff r q H h‖ ≤ ((r : ℝ) * (b : ℝ)) ^ (r - 1) / |(h : ℝ)| ^ r) := by
  intro q H
  have hH_pos : 1 ≤ H := Nat.div_pos (by omega) (by omega)
  have hH_r : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hq_pos : 1 ≤ q := by dsimp only [q]; omega
  have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrH_le : r * H ≤ b := Nat.mul_div_le b r
  have hH_ge : (4 / 5 : ℝ) * ((b : ℝ) / r) ≤ (H : ℝ) := by
    have h1 := (Nat.sub_one_lt_floor ((b : ℝ) / r)).le
    have hfl : ⌊(b : ℝ) / r⌋₊ = H := Nat.floor_div_eq_div (K := ℝ) b r
    rw [hfl] at h1
    have hbr : (5 : ℝ) ≤ (b : ℝ) / r := by
      rw [le_div_iff₀ hr_r]; exact_mod_cast hb
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Support in [0, b - 1] mod q
    intro x hx
    have hexp : modKernel r q H x =
        (1 / ((H : ℂ) ^ (r - 1))) *
          ∑ f : Fin r → Fin H,
            if (q : ℤ) ∣ x - ∑ i : Fin r, ((f i : ℕ) : ℤ) then (1 : ℂ) else 0 := by
      simp only [modKernel, modCoeff, mul_assoc, ← Finset.mul_sum]
      have hpow : ∀ h ∈ symRange q,
          (∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))) ^ r * e ((h : ℝ) * (x : ℝ) / q) =
          ∑ f : Fin r → Fin H, e ((h : ℝ) * (((x - ∑ i : Fin r, ((f i : ℕ) : ℤ)) : ℤ) : ℝ) / q) := by
        intro h _
        have h1 : (∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))) ^ r =
            ∏ _i : Fin r, ∑ u : Fin H, e (((u : ℕ) : ℝ) * (-(h : ℝ) / q)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          exact (Finset.sum_bij (fun (u : Fin H) _ => (u : ℕ))
            (fun u _ => Finset.mem_range.mpr u.2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        rw [h1, Fintype.prod_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        have hpr : ∏ i : Fin r, e (((f i : ℕ) : ℝ) * (-(h : ℝ) / q)) =
            e (∑ i : Fin r, ((f i : ℕ) : ℝ) * (-(h : ℝ) / q)) := by
          induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
          | empty => simp [e_zero]
          | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, e_add, ih]
        rw [hpr, ← e_add]; congr 1
        rw [← Finset.sum_mul]; push_cast; ring
      rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
      simp_rw [sum_symRange_e_div q hq_pos]
      rw [show (1 : ℂ) / ((q : ℂ) * (H : ℂ) ^ (r - 1)) =
          (1 / (H : ℂ) ^ (r - 1)) * (1 / (q : ℂ)) by ring, mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs
      · exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
      · simp
    rw [hexp]
    have hnone : ∀ f : Fin r → Fin H, ¬ ((q : ℤ) ∣ x - ∑ i : Fin r, ((f i : ℕ) : ℤ)) := by
      intro f hd
      set s : ℕ := ∑ i : Fin r, (f i : ℕ)
      have hs_lt : s < b := by
        have h1 : s ≤ ∑ _i : Fin r, (H - 1) := Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (f i).2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        have h2 : r * (H - 1) < r * H := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      have hsq : s < q := by dsimp only [q]; nlinarith
      have hmod : x % (q : ℤ) = (s : ℤ) % (q : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (by simpa [s] using hd))
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg s) (Nat.cast_lt.mpr hsq)] at hmod
      exact (not_le_of_gt hs_lt) (Int.ofNat_le.mp (hmod ▸ hx))
    simp [hnone]
  · -- modCoeff 0 = H / q
    simp only [modCoeff, Int.cast_zero, neg_zero, zero_div, mul_zero, e_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hpow : (H : ℂ) ^ r = (H : ℂ) ^ (r - 1) * (H : ℂ) := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpow]; push_cast; field_simp
  · -- H / q ≥ 1 / (3 r b)
    have hq_le : (q : ℝ) ≤ 2 * (b : ℝ) ^ 2 := by
      dsimp only [q]; push_cast; nlinarith [show (1 : ℝ) ≤ b by exact_mod_cast (show 1 ≤ b by omega)]
    calc 1 / (3 * (r : ℝ) * (b : ℝ))
        ≤ ((4 / 5 : ℝ) * ((b : ℝ) / r)) / (2 * (b : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (4 / 5 : ℝ) * ((b : ℝ) / r) * (3 * (r : ℝ) * b) = (12 / 5 : ℝ) * (b : ℝ) ^ 2 := by
            field_simp; ring
          rw [this]; nlinarith [sq_pos_of_pos hb_r]
      _ ≤ (H : ℝ) / q := div_le_div₀ (by positivity) hH_ge hq_r hq_le
  · -- ‖modCoeff h‖ ≤ 1 / b
    intro h
    rw [modCoeff, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_natCast, norm_pow]
    have hsum : ‖∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))‖ ≤ (H : ℝ) :=
      (norm_sum_le _ _).trans (by simp [norm_e])
    have hpow : (H : ℝ) ^ r = (H : ℝ) ^ (r - 1) * (H : ℝ) := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    calc ((q : ℝ) * (H : ℝ) ^ (r - 1))⁻¹ * ‖∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))‖ ^ r
        ≤ ((q : ℝ) * (H : ℝ) ^ (r - 1))⁻¹ * (H : ℝ) ^ r := by gcongr
      _ = (H : ℝ) / q := by rw [hpow]; field_simp
      _ ≤ (b : ℝ) / (b : ℝ) ^ 2 := by
          refine div_le_div₀ hb_r.le (Nat.cast_le.mpr (Nat.div_le_self b r)) (by positivity) ?_
          dsimp only [q]; push_cast; linarith
      _ = 1 / (b : ℝ) := by field_simp
  · -- Decay for h ≠ 0 in symRange q
    intro h hh hne
    have hdist : distInt (-(h : ℝ) / q) = |(h : ℝ)| / q := by
      rw [neg_div, distInt_neg, distInt_div_of_mem_symRange hq_pos hh]
    have hdpos : 0 < distInt (-(h : ℝ) / q) := by
      rw [hdist]; exact div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hne)) hq_r
    have hgs : ‖∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))‖ ≤ (q : ℝ) / (2 * |(h : ℝ)|) := by
      refine (norm_sum_range_e_le H _ hdpos).trans_eq ?_
      rw [hdist]; field_simp
    have hq_2H : (q : ℝ) / (2 * (H : ℝ)) ≤ (r : ℝ) * b := by
      rw [div_le_iff₀ (by positivity)]
      have hq_le : (q : ℝ) ≤ (6 / 5 : ℝ) * (b : ℝ) ^ 2 := by
        dsimp only [q]; push_cast
        have : (10 : ℝ) ≤ b := by exact_mod_cast (show 10 ≤ b by omega)
        nlinarith
      have h2 : 2 * (H : ℝ) * ((r : ℝ) * b) ≥ (8 / 5 : ℝ) * (b : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hH_ge (show (0 : ℝ) ≤ 2 * (r : ℝ) * b by positivity)
        have hs : (4 / 5 : ℝ) * ((b : ℝ) / r) * (2 * (r : ℝ) * b) = (8 / 5 : ℝ) * (b : ℝ) ^ 2 := by
          field_simp; ring
        linarith
      linarith
    have habs_pos : 0 < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
    rw [modCoeff, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_natCast, norm_pow]
    have hqr : (q : ℝ) ^ r = (q : ℝ) * (q : ℝ) ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    calc ((q : ℝ) * (H : ℝ) ^ (r - 1))⁻¹ * ‖∑ u ∈ Finset.range H, e ((u : ℝ) * (-(h : ℝ) / q))‖ ^ r
        ≤ ((q : ℝ) * (H : ℝ) ^ (r - 1))⁻¹ * ((q : ℝ) / (2 * |(h : ℝ)|)) ^ r := by gcongr
      _ = (1 / 2 : ℝ) * ((q : ℝ) / (2 * (H : ℝ))) ^ (r - 1) / |(h : ℝ)| ^ r := by
          rw [div_pow, mul_pow, div_pow, mul_pow, hqr, h2r]; field_simp
      _ ≤ 1 * ((r : ℝ) * b) ^ (r - 1) / |(h : ℝ)| ^ r := by gcongr; norm_num
      _ = ((r : ℝ) * b) ^ (r - 1) / |(h : ℝ)| ^ r := by rw [one_mul]

private lemma sum_inv_pow_tail_le (r : ℕ) (hr : 2 ≤ r) (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    ∑ k ∈ Finset.Icc (N + 1) M, (1 : ℝ) / (k : ℝ) ^ r ≤ 1 / (N : ℝ) ^ (r - 1) := by
  have htele : ∀ K : ℕ, N ≤ K →
      ∑ k ∈ Finset.Icc (N + 1) K, (1 : ℝ) / (k : ℝ) ^ r ≤
        1 / (N : ℝ) ^ (r - 1) - 1 / (K : ℝ) ^ (r - 1) := by
    intro K hK
    induction K with
    | zero => omega
    | succ j ih =>
      by_cases hj : N ≤ j
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
        have hstep : 1 / ((j : ℝ) + 1) ^ r ≤ 1 / (j : ℝ) ^ (r - 1) - 1 / ((j : ℝ) + 1) ^ (r - 1) := by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          -- ((j+1)^(r-1) - j^(r-1)) ≥ j^(r-2), times (j+1)^r ≥ (j+1)^(r-1) * j^(r-1)
          have hsub : (j : ℝ) ^ (r - 2) ≤ ((j : ℝ) + 1) ^ (r - 1) - (j : ℝ) ^ (r - 1) := by
            have hr1 : r - 1 = (r - 2) + 1 := by omega
            rw [hr1, pow_succ ((j : ℝ) + 1), pow_succ (j : ℝ)]
            have hle : (j : ℝ) ^ (r - 2) ≤ ((j : ℝ) + 1) ^ (r - 2) :=
              pow_le_pow_left₀ hjpos.le (by linarith) _
            nlinarith
          have hpow : (j : ℝ) ^ (r - 1) * ((j : ℝ) + 1) ^ (r - 1) ≤ (j : ℝ) ^ (r - 2) * ((j : ℝ) + 1) ^ r := by
            calc (j : ℝ) ^ (r - 1) * ((j : ℝ) + 1) ^ (r - 1)
                = ((j : ℝ) ^ (r - 2) * ((j : ℝ) + 1) ^ (r - 1)) * (j : ℝ) := by
                  have : (j : ℝ) ^ (r - 1) = (j : ℝ) ^ (r - 2) * (j : ℝ) := by
                    rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
                  rw [this]; ring
              _ ≤ ((j : ℝ) ^ (r - 2) * ((j : ℝ) + 1) ^ (r - 1)) * ((j : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = (j : ℝ) ^ (r - 2) * ((j : ℝ) + 1) ^ r := by
                  have : ((j : ℝ) + 1) ^ r = ((j : ℝ) + 1) ^ (r - 1) * ((j : ℝ) + 1) := by
                    rw [← pow_succ, show r - 1 + 1 = r by omega]
                  rw [this]; ring
          simpa using hpow.trans (mul_le_mul_of_nonneg_right hsub (show (0 : ℝ) ≤ ((j : ℝ) + 1) ^ r by positivity))
        have := ih hj; push_cast at *; linarith
      · have : j + 1 = N := by omega
        rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
  by_cases hNM : N ≤ M
  · exact (htele M hNM).trans (by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) ^ (r - 1) by positivity])
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

private lemma modCoeff_tail_and_l1 (r : ℕ) (hr : 2 ≤ r) {b : ℕ} (hb : 5 * r ≤ b) (T : ℕ) (hT : 1 ≤ T) :
    let q : ℕ := b ^ 2 + 1
    let H : ℕ := b / r
    (∑ h ∈ (symRange q).filter (fun h => ((b * T : ℕ) : ℤ) < |h|), ‖modCoeff r q H h‖ ≤
      2 * (r : ℝ) ^ (r - 1) / (T : ℝ) ^ (r - 1)) ∧
    (∑ h ∈ symRange q, ‖modCoeff r q H h‖ ≤ 3 + 2 * (r : ℝ) ^ (r - 1)) := by
  intro q H
  have hp := modKernel_props r hr hb
  have hbpos : 1 ≤ b := by omega
  have htail : ∀ K : ℕ, 1 ≤ K →
      ∑ h ∈ (symRange q).filter (fun h => ((b * K : ℕ) : ℤ) < |h|), ‖modCoeff r q H h‖ ≤
        2 * (r : ℝ) ^ (r - 1) / (K : ℝ) ^ (r - 1) := by
    intro K hK
    set S := (symRange q).filter (fun h => ((b * K : ℕ) : ℤ) < |h|)
    have hmaps : ∀ h ∈ S, h.natAbs ∈ Finset.Icc (b * K + 1) q := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hs, hgt⟩
      simp only [symRange, Finset.mem_Ico] at hs
      have : (b * K : ℕ) < h.natAbs := by
        have : ((b * K : ℕ) : ℤ) < (h.natAbs : ℤ) := by rwa [← Int.abs_eq_natAbs]
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm : ∀ h ∈ S, ‖modCoeff r q H h‖ ≤ ((r : ℝ) * b) ^ (r - 1) / (h.natAbs : ℝ) ^ r := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hs, hgt⟩
      have hne : h ≠ 0 := fun h0 => by rw [h0, abs_zero] at hgt; exact (not_lt_of_ge (Nat.cast_nonneg _)) hgt
      have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← habs]; exact hp.2.2.2.2 h hs hne
    calc ∑ h ∈ S, ‖modCoeff r q H h‖
        ≤ ∑ h ∈ S, ((r : ℝ) * b) ^ (r - 1) / (h.natAbs : ℝ) ^ r := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.Icc (b * K + 1) q,
            ∑ _h ∈ S.filter (fun h => h.natAbs = k), ((r : ℝ) * b) ^ (r - 1) / (k : ℝ) ^ r := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h hh => by
            rw [(Finset.mem_filter.mp hh).2]
      _ ≤ 2 * ((r : ℝ) * b) ^ (r - 1) * ∑ k ∈ Finset.Icc (b * K + 1) q, (1 : ℝ) / (k : ℝ) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : S.filter (fun h => h.natAbs = k) ⊆ {(k : ℤ), -(k : ℤ)} := fun h hh => by
            have := (Finset.mem_filter.mp hh).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have hc : ((S.filter (fun h => h.natAbs = k)).card : ℝ) ≤ 2 := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [Finset.sum_const, nsmul_eq_mul]
          calc ((S.filter (fun h => h.natAbs = k)).card : ℝ) * (((r : ℝ) * b) ^ (r - 1) / (k : ℝ) ^ r)
              ≤ 2 * (((r : ℝ) * b) ^ (r - 1) / (k : ℝ) ^ r) := by gcongr
            _ = 2 * ((r : ℝ) * b) ^ (r - 1) * ((1 : ℝ) / (k : ℝ) ^ r) := by ring
      _ ≤ 2 * ((r : ℝ) * b) ^ (r - 1) * (1 / ((b * K : ℕ) : ℝ) ^ (r - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_tail_le r hr (b * K) (Nat.mul_pos hbpos hK) q) (by positivity)
      _ = 2 * (r : ℝ) ^ (r - 1) / (K : ℝ) ^ (r - 1) := by
          have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; rw [mul_pow, mul_pow]; field_simp
  refine ⟨htail T hT, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not (symRange q) (fun h => ((b * 1 : ℕ) : ℤ) < |h|)]
  have h1 : ∑ h ∈ (symRange q).filter (fun h => ((b * 1 : ℕ) : ℤ) < |h|), ‖modCoeff r q H h‖ ≤ 2 * (r : ℝ) ^ (r - 1) := (htail 1 le_rfl).trans_eq (by simp)
  have h2 : ∑ h ∈ (symRange q).filter (fun h => ¬ ((b * 1 : ℕ) : ℤ) < |h|), ‖modCoeff r q H h‖ ≤ 3 := by
    have hsub : (symRange q).filter (fun h => ¬ ((b * 1 : ℕ) : ℤ) < |h|) ⊆ Finset.Icc (-(b : ℤ)) (b : ℤ) := by
      intro h hh
      have hle : |h| ≤ (b : ℤ) := by
        have := (Finset.mem_filter.mp hh).2; push Not at this; simpa using this
      exact Finset.mem_Icc.mpr (abs_le.mp hle)
    have hcard : (((symRange q).filter (fun h => ¬ ((b * 1 : ℕ) : ℤ) < |h|)).card : ℝ) ≤ 2 * (b : ℝ) + 1 := by
      have hc := (Finset.card_le_card hsub).trans_eq (Int.card_Icc (-(b : ℤ)) (b : ℤ))
      have : ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 := by omega
      rw [this] at hc; exact_mod_cast hc
    calc _ ≤ ∑ _h ∈ (symRange q).filter (fun h => ¬ ((b * 1 : ℕ) : ℤ) < |h|), (1 / (b : ℝ)) :=
          Finset.sum_le_sum fun h _ => hp.2.2.2.1 h
      _ ≤ (2 * (b : ℝ) + 1) * (1 / (b : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
      _ ≤ 3 := by
          have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hbpos
          rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  linarith

/-- Smooth archimedean window `W_{k, X} : ℤ → ℝ` equal to `1` on `[X, 2X)`, nonnegative everywhere,
    supported in `winSupp k X`, with order-`(k+1)` Fourier decay. -/
private noncomputable def winSupp (k X : ℕ) : Finset ℤ :=
  Finset.Icc (-((k * X : ℕ) : ℤ)) (((k + 3) * X : ℕ) : ℤ)

private noncomputable def winWeight (k X : ℕ) (n : ℤ) : ℝ :=
  (1 / (X : ℝ) ^ k) *
    (((Finset.univ : Finset (Fin k → Fin X)).filter (fun u =>
      0 ≤ n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) ∧
      n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) < (((k + 3) * X : ℕ) : ℤ))).card : ℝ)

private lemma winWeight_props (k : ℕ) (hk : 1 ≤ k) {X : ℕ} (hX : 1 ≤ X) :
    (∀ n : ℤ, 0 ≤ winWeight k X n) ∧
    (∀ n ∈ Finset.Ico X (2 * X), winWeight k X (n : ℤ) = 1) ∧
    (∀ D : ℕ, 1 ≤ D → |(∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) -
        ((k + 3 : ℝ) * (X : ℝ) / (D : ℝ))| ≤
        if (D : ℝ) * (freqCut X : ℝ) < (X : ℝ) ∧ (X : ℝ) ≤ (freqCut X : ℝ) ^ (k + 1) then 1 else
          (k + 3 : ℝ) * X) ∧
    (∀ D : ℕ, 1 ≤ D → 2 * (D : ℝ) * (freqCut X : ℝ) < (X : ℝ) →
      (X : ℝ) ≤ (freqCut X : ℝ) ^ (k + 1) → ∀ γ : ℝ,
      ‖∑ n ∈ winSupp k X,
          (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * e (γ * (n : ℝ))‖ ≤
        if distInt ((D : ℝ) * γ) ≤ (D : ℝ) * (freqCut X : ℝ) / (X : ℝ) then
          ((k + 4 : ℝ) * (X : ℝ) / (D : ℝ))
        else 1) := by
  have hX_r : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  let W_hat : ℝ → ℂ := fun α =>
    (e (-(((k * X : ℕ) : ℝ) * α)) / ((X : ℂ) ^ k)) *
      (∑ u₀ ∈ Finset.range ((k + 3) * X), e ((u₀ : ℝ) * α)) *
      (∑ u ∈ Finset.range X, e ((u : ℝ) * α)) ^ k
  have hWhat_0 : W_hat 0 = (((k + 3 : ℝ) * (X : ℝ) : ℝ) : ℂ) := by
    simp only [W_hat, mul_zero, neg_zero, e_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_div]
    have hX0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp
  have hWhat_triv : ∀ α : ℝ, ‖W_hat α‖ ≤ (k + 3 : ℝ) * (X : ℝ) := by
    intro α
    simp only [W_hat, norm_mul, norm_div, norm_e, norm_pow, Complex.norm_natCast, one_div]
    have h1 : ‖∑ u₀ ∈ Finset.range ((k + 3) * X), e ((u₀ : ℝ) * α)‖ ≤ ((k + 3 : ℝ) * X) :=
      (norm_sum_le _ _).trans (by simp [norm_e])
    have h2 : ‖∑ u ∈ Finset.range X, e ((u : ℝ) * α)‖ ≤ (X : ℝ) :=
      (norm_sum_le _ _).trans (by simp [norm_e])
    calc ((X : ℝ) ^ k)⁻¹ * ‖∑ u₀ ∈ Finset.range ((k + 3) * X), e ((u₀ : ℝ) * α)‖ *
          ‖∑ u ∈ Finset.range X, e ((u : ℝ) * α)‖ ^ k
        ≤ ((X : ℝ) ^ k)⁻¹ * ((k + 3 : ℝ) * X) * (X : ℝ) ^ k := by gcongr
      _ = (k + 3 : ℝ) * (X : ℝ) := by field_simp
  have hWhat_decay : ∀ α : ℝ, (freqCut X : ℝ) / (X : ℝ) < distInt α →
      (X : ℝ) ≤ (freqCut X : ℝ) ^ (k + 1) → ‖W_hat α‖ ≤ 1 := by
    intro α hgt hpow
    have hdpos : 0 < distInt α := lt_of_le_of_lt (by positivity) hgt
    have h1 := norm_sum_range_e_le ((k + 3) * X) α hdpos
    have h2 := norm_sum_range_e_le X α hdpos
    have hT_le : (freqCut X : ℝ) ≤ 2 * (X : ℝ) * distInt α := by
      rw [div_lt_iff₀ hX_r] at hgt; linarith
    simp only [W_hat, norm_mul, norm_div, norm_e, norm_pow, Complex.norm_natCast]
    calc 1 / (X : ℝ) ^ k * ‖∑ u₀ ∈ Finset.range ((k + 3) * X), e ((u₀ : ℝ) * α)‖ *
          ‖∑ u ∈ Finset.range X, e ((u : ℝ) * α)‖ ^ k
        ≤ 1 / (X : ℝ) ^ k * (1 / (2 * distInt α)) * (1 / (2 * distInt α)) ^ k := by gcongr
      _ = (X : ℝ) / (2 * (X : ℝ) * distInt α) ^ (k + 1) := by
          rw [one_div_pow, pow_succ (2 * (X : ℝ) * distInt α),
            show (2 * (X : ℝ) * distInt α) ^ k = (X : ℝ) ^ k * (2 * distInt α) ^ k by ring]
          field_simp
      _ ≤ (X : ℝ) / (freqCut X : ℝ) ^ (k + 1) := by
          refine div_le_div_of_nonneg_left hX_r.le ?_ (pow_le_pow_left₀ (by positivity) hT_le _)
          exact lt_of_lt_of_le hX_r hpow
      _ ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
  have hFour : ∀ γ : ℝ,
      ∑ n ∈ winSupp k X, (winWeight k X n : ℂ) * e (γ * (n : ℝ)) = W_hat γ := by
    intro γ
    simp only [winWeight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
    have hcard_sum : ∀ n ∈ winSupp k X,
        ((((Finset.univ : Finset (Fin k → Fin X)).filter (fun u =>
          0 ≤ n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) ∧
          n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) < (((k + 3) * X : ℕ) : ℤ))).card : ℂ)) *
          e (γ * (n : ℝ)) =
        ∑ u : Fin k → Fin X,
          if 0 ≤ n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) ∧
             n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) < (((k + 3) * X : ℕ) : ℤ)
          then e (γ * (n : ℝ)) else 0 := by
      intro n _; simp [Finset.sum_ite]
    rw [Finset.sum_congr rfl hcard_sum, Finset.sum_comm]
    have hinner : ∀ u : Fin k → Fin X,
        (∑ n ∈ winSupp k X,
          if 0 ≤ n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) ∧
             n + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) < (((k + 3) * X : ℕ) : ℤ)
          then e (γ * (n : ℝ)) else 0) =
        e (-(((k * X : ℕ) : ℝ) * γ)) *
          (∑ u₀ ∈ Finset.range ((k + 3) * X), e ((u₀ : ℝ) * γ)) *
          ∏ i : Fin k, e (((u i : ℕ) : ℝ) * γ) := by
      intro u
      set s : ℕ := ∑ i : Fin k, (u i : ℕ)
      have hs_le : s ≤ k * X := by
        calc s ≤ ∑ _i : Fin k, X := Finset.sum_le_sum fun i _ => (u i).2.le
          _ = k * X := by simp
      have hpr : ∏ i : Fin k, e (((u i : ℕ) : ℝ) * γ) = e ((s : ℝ) * γ) := by
        simp only [s]
        induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
        | empty => simp [e_zero]
        | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, Nat.cast_add, add_mul, e_add, ih]
      rw [hpr, mul_comm _ (∑ u₀ ∈ _, _), mul_assoc, ← e_add, Finset.sum_mul, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (u₀ : ℕ) _ => (u₀ : ℤ) + (s : ℤ) - ((k * X : ℕ) : ℤ)) ?_ ?_ ?_ ?_
      · intro u₀ hu₀
        rw [Finset.mem_range] at hu₀
        have hs_z : ∑ i : Fin k, ((u i : ℕ) : ℤ) = (s : ℤ) := by simp [s]
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
          have : (u₀ : ℤ) + (s : ℤ) - ((k * X : ℕ) : ℤ) ≤ (((k + 3) * X : ℕ) : ℤ) := by
            push_cast at *; nlinarith
          exact this⟩, ?_⟩
        rw [hs_z]; omega
      · intro _ _ _ _ h; omega
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, h0, hlt⟩
        have hs_z : ∑ i : Fin k, ((u i : ℕ) : ℤ) = (s : ℤ) := by simp [s]
        rw [hs_z] at h0 hlt
        exact ⟨(n + ((k * X : ℕ) : ℤ) - (s : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro u₀ _; rw [← e_add]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl (fun u _ => hinner u), ← Finset.mul_sum]
    have hprod : (∑ u : Fin k → Fin X, ∏ i : Fin k, e (((u i : ℕ) : ℝ) * γ)) =
        (∑ v ∈ Finset.range X, e ((v : ℝ) * γ)) ^ k := by
      have hps := (Fintype.prod_sum (fun (_ : Fin k) (v : Fin X) => e (((v : ℕ) : ℝ) * γ))).symm
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
      rw [hps]; congr 1
      exact Finset.sum_bij (fun (v : Fin X) _ => (v : ℕ))
        (fun v _ => Finset.mem_range.mpr v.2) (fun _ _ _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hprod]; simp only [W_hat]; ring
  have hFourD : ∀ (D : ℕ), 1 ≤ D → ∀ γ : ℝ,
      ∑ n ∈ winSupp k X, (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * e (γ * (n : ℝ)) =
        (1 / (D : ℂ)) * ∑ j ∈ Finset.range D, W_hat (γ + (j : ℝ) / D) := by
    intro D hD γ
    have hterm : ∀ n ∈ winSupp k X,
        (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * e (γ * (n : ℝ)) =
          (1 / (D : ℂ)) * ∑ j ∈ Finset.range D,
            (winWeight k X n : ℂ) * e ((γ + (j : ℝ) / D) * (n : ℝ)) := by
      intro n _
      have horth := sum_range_e_div D hD n
      have hrew : ∑ j ∈ Finset.range D, (winWeight k X n : ℂ) * e ((γ + (j : ℝ) / D) * (n : ℝ)) =
          (winWeight k X n : ℂ) * e (γ * (n : ℝ)) * ∑ j ∈ Finset.range D, e ((j : ℝ) * (n : ℝ) / D) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← e_add]; congr 2; ring
      rw [hrew, horth]
      split_ifs
      · have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hFour]
  refine ⟨fun _ => by unfold winWeight; positivity, ?_, ?_, ?_⟩
  · -- W(n) = 1 for n ∈ [X, 2X)
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
    unfold winWeight
    have hall : (Finset.univ : Finset (Fin k → Fin X)).filter (fun u =>
        0 ≤ (n : ℤ) + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) ∧
        (n : ℤ) + ((k * X : ℕ) : ℤ) - ∑ i : Fin k, ((u i : ℕ) : ℤ) < (((k + 3) * X : ℕ) : ℤ)) =
        Finset.univ := by
      refine Finset.filter_true_of_mem fun u _ => ?_
      have hs : ∑ i : Fin k, (u i : ℕ) ≤ k * X :=
        (Finset.sum_le_sum fun i _ => (u i).2.le).trans_eq (by simp)
      have hsz : ∑ i : Fin k, ((u i : ℕ) : ℤ) ≤ ((k * X : ℕ) : ℤ) := by exact_mod_cast hs
      have hsnn : (0 : ℤ) ≤ ∑ i : Fin k, ((u i : ℕ) : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      have hk3 : (((k + 3) * X : ℕ) : ℤ) = ((k * X : ℕ) : ℤ) + 3 * (X : ℤ) := by push_cast; ring
      omega
    rw [hall, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact one_div_mul_cancel (pow_ne_zero k hX_r.ne')
  · -- γ = 0 in AP mod D
    intro D hD
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    split_ifs with hcond
    · rcases hcond with ⟨hDT, hpow⟩
      have h0 := hFourD D hD 0
      simp only [zero_mul, e_zero, mul_one, zero_add] at h0
      have hsplit : ∑ j ∈ Finset.range D, W_hat ((j : ℝ) / D) =
          W_hat 0 + ∑ j ∈ (Finset.range D).erase 0, W_hat ((j : ℝ) / D) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hD)]; simp
      rw [hsplit, hWhat_0, mul_add] at h0
      have hmain : (1 / (D : ℂ)) * (((k + 3 : ℝ) * (X : ℝ) : ℝ) : ℂ) =
          ((((k + 3 : ℝ) * (X : ℝ) / (D : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      have hsum_c : (∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) =
          (((∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) : ℝ) : ℂ) := by
        push_cast; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
      rw [hsum_c, hmain] at h0
      have hdiff_c : ((((∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) -
          (k + 3 : ℝ) * X / D : ℝ)) : ℂ) =
          (1 / (D : ℂ)) * ∑ j ∈ (Finset.range D).erase 0, W_hat ((j : ℝ) / D) := by
        rw [Complex.ofReal_sub, h0, add_sub_cancel_left]
      have hnorm := congrArg norm hdiff_c
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, one_div, norm_inv, Complex.norm_natCast] at hnorm
      rw [hnorm]
      have hj_le : ∀ j ∈ (Finset.range D).erase 0, ‖W_hat ((j : ℝ) / D)‖ ≤ 1 := by
        intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hjne, hjr⟩
        rw [Finset.mem_range] at hjr
        refine hWhat_decay ((j : ℝ) / D) ?_ hpow
        have hd_ge : 1 / (D : ℝ) ≤ distInt ((j : ℝ) / D) := by
          by_cases h2 : 2 * j ≤ D
          · have habs : |(j : ℝ) / D| ≤ 1 / 2 := by
              rw [abs_of_pos (by positivity), div_le_div_iff₀ hD_r two_pos]
              have : (2 : ℝ) * j ≤ D := by exact_mod_cast h2
              linarith
            rw [distInt_eq_abs_of_le_half habs, abs_of_pos (by positivity)]
            exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ j by omega)) hD_r.le
          · have hsub : distInt ((j : ℝ) / D) = distInt (((j : ℝ) - D) / D) := by
              have : ((j : ℝ) - D) / D = (j : ℝ) / D + ((-1 : ℤ) : ℝ) := by push_cast; field_simp; ring
              rw [this, distInt_add_int]
            have habs : |((j : ℝ) - D) / D| ≤ 1 / 2 := by
              have hneg : (j : ℝ) - D < 0 := sub_neg.mpr (Nat.cast_lt.mpr hjr)
              rw [abs_div, abs_of_neg hneg, abs_of_pos hD_r, div_le_div_iff₀ hD_r two_pos]
              have : (D : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (show D < 2 * j by omega)
              linarith
            rw [hsub, distInt_eq_abs_of_le_half habs, abs_div,
              abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hjr)), abs_of_pos hD_r]
            refine div_le_div_of_nonneg_right ?_ hD_r.le
            have : (j : ℝ) + 1 ≤ D := by exact_mod_cast hjr
            linarith
        exact (div_lt_div_iff₀ hX_r hD_r |>.mpr (by linarith)).trans_le hd_ge
      calc (D : ℝ)⁻¹ * ‖∑ j ∈ (Finset.range D).erase 0, W_hat ((j : ℝ) / D)‖
          ≤ (D : ℝ)⁻¹ * ∑ _j ∈ (Finset.range D).erase 0, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hj_le)) (by positivity)
        _ ≤ (D : ℝ)⁻¹ * (D : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            gcongr; exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_range D)
        _ = 1 := inv_mul_cancel₀ hD_r.ne'
    · -- Unused branch
      have h0 := hFourD D hD 0
      simp only [zero_mul, e_zero, mul_one, zero_add] at h0
      have hnn : 0 ≤ ∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0 :=
        Finset.sum_nonneg fun n _ => by split_ifs; exact (by unfold winWeight; positivity); exact le_rfl
      have hle : (∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) ≤ (k + 3 : ℝ) * X := by
        have hsum_c : (∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) =
            (((∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) : ℝ) : ℂ) := by
          push_cast; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        rw [hsum_c] at h0
        have hn := congrArg norm h0
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_mul, one_div, norm_inv,
          Complex.norm_natCast] at hn
        rw [hn]
        calc (D : ℝ)⁻¹ * ‖∑ j ∈ Finset.range D, W_hat ((j : ℝ) / D)‖
            ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ((k + 3 : ℝ) * X)) :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hWhat_triv _).trans (by simp)))
                (by positivity)
          _ = (k + 3 : ℝ) * X := inv_mul_cancel_left₀ hD_r.ne' _
      have hmain_le : (k + 3 : ℝ) * X / D ≤ (k + 3 : ℝ) * X :=
        div_le_self (by positivity) (Nat.one_le_cast.mpr hD)
      have hmain_nn : 0 ≤ (k + 3 : ℝ) * X / D := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- General γ in AP mod D
    intro D hD h2DT hpow γ
    have hD_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    rw [hFourD D hD γ, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    split_ifs with hhit
    · -- At most one j ∈ range D has distInt (γ + j/D) ≤ T / X
      set bad := (Finset.range D).filter (fun j : ℕ => distInt (γ + (j : ℝ) / D) ≤ (freqCut X : ℝ) / X)
      have hbad_le1 : bad.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
        by_contra hne
        have h1 := Finset.mem_filter.mp hj₁; have h2 := Finset.mem_filter.mp hj₂
        have hr1 := Finset.mem_range.mp h1.1; have hr2 := Finset.mem_range.mp h2.1
        -- |(j₁ - j₂)/D - (k₁ - k₂)| ≤ 2 T / X < 1 / D, contradiction!
        set k₁ := round (γ + (j₁ : ℝ) / D); set k₂ := round (γ + (j₂ : ℝ) / D)
        have hd1 : |γ + (j₁ : ℝ) / D - k₁| ≤ (freqCut X : ℝ) / X := h1.2
        have hd2 : |γ + (j₂ : ℝ) / D - k₂| ≤ (freqCut X : ℝ) / X := h2.2
        set z₀ : ℤ := (j₁ : ℤ) - (j₂ : ℤ) - (D : ℤ) * (k₁ - k₂)
        have hdiff : |(z₀ : ℝ)| / D ≤ 2 * (freqCut X : ℝ) / X := by
          have heq : (z₀ : ℝ) / D = (γ + (j₁ : ℝ) / D - k₁) - (γ + (j₂ : ℝ) / D - k₂) := by
            simp only [z₀]; push_cast; field_simp; ring
          rw [← abs_of_pos hD_r, ← abs_div, heq]
          have htri := abs_sub_le (γ + (j₁ : ℝ) / D - k₁) 0 (γ + (j₂ : ℝ) / D - k₂)
          simp only [sub_zero, zero_sub, abs_neg] at htri
          linarith [show (freqCut X : ℝ) / X + (freqCut X : ℝ) / X = 2 * (freqCut X : ℝ) / X by ring]
        have hlt1 : |(z₀ : ℝ)| < 1 := by
          rw [div_le_iff₀ hD_r] at hdiff
          calc |(z₀ : ℝ)| ≤ 2 * (D : ℝ) * (freqCut X : ℝ) / X := by
                linarith [show 2 * (freqCut X : ℝ) / X * D = 2 * (D : ℝ) * (freqCut X : ℝ) / X by ring]
            _ < 1 := (div_lt_one hX_r).mpr h2DT
        have hz0 : (j₁ : ℤ) - (j₂ : ℤ) = (D : ℤ) * (k₁ - k₂) := by
          have hzi : |z₀| < 1 := by exact_mod_cast hlt1
          have : z₀ = 0 := by have := abs_lt.mp hzi; omega
          dsimp only [z₀] at this; omega
        have hk0 : k₁ - k₂ = 0 := by
          by_contra hkn
          have h1k : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs hkn
          have hge : (D : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := by
            rw [hz0, abs_mul, abs_of_nonneg (by omega)]
            exact le_mul_of_one_le_right (by omega) h1k
          have hltD : |(j₁ : ℤ) - (j₂ : ℤ)| < (D : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          omega
        rw [hk0, mul_zero] at hz0; omega
      calc (D : ℝ)⁻¹ * ‖∑ j ∈ Finset.range D, W_hat (γ + (j : ℝ) / D)‖
          ≤ (D : ℝ)⁻¹ * ∑ j ∈ Finset.range D, ‖W_hat (γ + (j : ℝ) / D)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (D : ℝ)⁻¹ * ((∑ j ∈ bad, ‖W_hat (γ + (j : ℝ) / D)‖) +
              ∑ j ∈ (Finset.range D).filter (fun j : ℕ => ¬ distInt (γ + (j : ℝ) / D) ≤ (freqCut X : ℝ) / X),
                ‖W_hat (γ + (j : ℝ) / D)‖) := by
            rw [Finset.sum_filter_add_sum_filter_not (Finset.range D)
              (fun j : ℕ => distInt (γ + (j : ℝ) / D) ≤ (freqCut X : ℝ) / X)]
        _ ≤ (D : ℝ)⁻¹ * ((1 * ((k + 3 : ℝ) * X)) + (D : ℝ) * 1) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · refine ((Finset.sum_le_sum fun j _ => hWhat_triv _).trans
                (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
              gcongr; exact_mod_cast hbad_le1
            · refine ((Finset.sum_le_sum fun j hj => hWhat_decay _
                (lt_of_not_ge (Finset.mem_filter.mp hj).2) hpow).trans
                (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
              gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range D)
        _ ≤ (k + 4 : ℝ) * (X : ℝ) / D := by
            rw [inv_mul_eq_div]
            refine div_le_div_of_nonneg_right ?_ hD_r.le
            have : (D : ℝ) ≤ (X : ℝ) := by
              have hT1 : (1 : ℝ) ≤ freqCut X := by
                exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h0 => by
                  simp [h0, zero_pow (Nat.succ_ne_zero k)] at hpow; linarith)
              nlinarith
            linarith
    · -- Every j has distInt (γ + j/D) > T / X
      push Not at hhit
      have hall : ∀ j ∈ Finset.range D, ‖W_hat (γ + (j : ℝ) / D)‖ ≤ 1 := by
        intro j _
        refine hWhat_decay _ ?_ hpow
        have hmul : distInt ((D : ℝ) * γ) ≤ (D : ℝ) * distInt (γ + (j : ℝ) / D) := by
          have : (D : ℝ) * (γ + (j : ℝ) / D) = (D : ℝ) * γ + ((j : ℤ) : ℝ) := by push_cast; field_simp
          have h1 := distInt_nat_mul_le D (γ + (j : ℝ) / D)
          rwa [this, distInt_add_int] at h1
        exact lt_of_mul_lt_mul_left ((mul_div_assoc (D : ℝ) (freqCut X : ℝ) (X : ℝ)).symm.trans_lt (hhit.trans_le hmul)) hD_r.le
      calc (D : ℝ)⁻¹ * ‖∑ j ∈ Finset.range D, W_hat (γ + (j : ℝ) / D)‖
          ≤ (D : ℝ)⁻¹ * ((D : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans ((Finset.sum_le_sum hall).trans (by simp))) (by positivity)
        _ = 1 := by field_simp

/-! ### Dyadic count `#{n ∈ [X, 2X) : SNP(n)} ≤ C * X / (log X)^2` and summability -/

private lemma no_same_base_hit {X D m M T b : ℕ} {h₁ h₂ : ℤ}
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hD : 1 ≤ D) (hDle : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000))
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hT_le : (T : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000))
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ)) (hbI : m ≤ b ∧ b ≤ M)
    (hh₁ : h₁ ∈ freqSet b T) (hh₂ : h₂ ∈ freqSet b T) (hne : h₁ ≠ h₂) :
    ¬ distInt ((D : ℝ) * (-(h₁ : ℝ) * b / ((b ^ 2 + 1 : ℕ) : ℝ) -
        -(h₂ : ℝ) * b / ((b ^ 2 + 1 : ℕ) : ℝ))) ≤ (D : ℝ) * T / X := by
  intro hdist
  have hh1I := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₁).2
  have hh2I := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₂).2
  set q : ℕ := b ^ 2 + 1
  have hqpos : (0 : ℝ) < q := by positivity
  set N : ℤ := (D : ℤ) * (h₂ - h₁) * (b : ℤ)
  have hph : (D : ℝ) * (-(h₁ : ℝ) * b / ((b ^ 2 + 1 : ℕ) : ℝ) -
      -(h₂ : ℝ) * b / ((b ^ 2 + 1 : ℕ) : ℝ)) = (N : ℝ) / q := by
    simp only [N, q]; push_cast; ring
  have hnot_dvd : ¬ ((q : ℤ) ∣ N) := by
    intro hd
    have hcop : IsCoprime (q : ℤ) (b : ℤ) := ⟨1, -(b : ℤ), by push_cast [q]; ring⟩
    have hd2 : (q : ℤ) ∣ (D : ℤ) * (h₂ - h₁) := hcop.dvd_of_dvd_mul_right hd
    have hne0 : (D : ℤ) * (h₂ - h₁) ≠ 0 := mul_ne_zero (by omega) (sub_ne_zero.mpr hne.symm)
    have hle : (q : ℝ) ≤ |(D : ℝ) * ((h₂ : ℝ) - h₁)| := by
      have hz : (q : ℤ) ≤ |(D : ℤ) * (h₂ - h₁)| := Int.le_of_dvd (abs_pos.mpr hne0) (by rwa [dvd_abs])
      exact_mod_cast hz
    have hdiff_le : |(h₂ : ℝ) - h₁| ≤ 2 * (b : ℝ) * T := by
      have : |h₂ - h₁| ≤ 2 * ((b * T : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hr : |(h₂ : ℝ) - h₁| ≤ ((2 * ((b * T : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    have h1 : (b : ℝ) ^ 2 < (q : ℝ) := by dsimp only [q]; push_cast; linarith
    have h2 : |(D : ℝ) * ((h₂ : ℝ) - h₁)| ≤ 2 * (D : ℝ) * T * b := by
      rw [abs_mul, abs_of_pos (Nat.cast_pos.mpr hD)]
      nlinarith [show (0 : ℝ) < D by positivity]
    have hb_pos : (0 : ℝ) < b := by
      have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
      exact lt_of_lt_of_le this (Nat.cast_le.mpr hbI.1)
    have hb_le : (b : ℝ) ≤ 2 * (D : ℝ) * T := by nlinarith
    have h2DT : 2 * (D : ℝ) * T < (b : ℝ) := by
      calc 2 * (D : ℝ) * T
          ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
        _ = 4 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by
            have he : (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000) = (X : ℝ) ^ ((12 : ℝ) / 10000) := by
              rw [← Real.rpow_add hXpos]; norm_num
            linarith
        _ < (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((12 : ℝ) / 10000) := by gcongr; linarith
        _ = (X : ℝ) ^ ((13 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num)
        _ < 2 * (X : ℝ) ^ ((1 : ℝ) / 3) := by linarith [show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 3) by positivity]
        _ ≤ (m : ℝ) := hm_ge
        _ ≤ (b : ℝ) := Nat.cast_le.mpr hbI.1
    linarith
  set rk : ℤ := round ((N : ℝ) / q)
  have hne_z : N - (q : ℤ) * rk ≠ 0 := fun h0 => hnot_dvd ⟨rk, sub_eq_zero.mp h0⟩
  have h1 : (1 : ℝ) ≤ |(N : ℝ) - (q : ℝ) * rk| := by exact_mod_cast Int.one_le_abs hne_z
  have hge : 1 / (q : ℝ) ≤ distInt ((N : ℝ) / q) := by
    change 1 / (q : ℝ) ≤ |(N : ℝ) / q - rk|
    have heq : (N : ℝ) / q - rk = ((N : ℝ) - (q : ℝ) * rk) / q := by field_simp
    rw [heq, abs_div, abs_of_pos hqpos]; exact div_le_div_of_nonneg_right h1 hqpos.le
  rw [hph] at hdist
  have hlt : (D : ℝ) * T / X < 1 / (q : ℝ) := by
    rw [div_lt_div_iff₀ hXpos hqpos, one_mul]
    have hq_le : (q : ℝ) ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by
      have hbr : (b : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := (Nat.cast_le.mpr hbI.2).trans hM_le
      have hb2 : (b : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) :=
        (pow_le_pow_left₀ (by positivity) hbr 2).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num)
      dsimp only [q]; push_cast
      linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 2 / 3 + 1 / 1000 by norm_num)]
    calc (D : ℝ) * T * q
        ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) *
            (2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000)) := by gcongr
      _ = 4 * (X : ℝ) ^ ((2 : ℝ) / 3 + 22 / 10000) := by
          have he : (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000) *
              (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) = (X : ℝ) ^ ((2 : ℝ) / 3 + 22 / 10000) := by
            simp only [← Real.rpow_add hXpos]; norm_num
          linarith
      _ < (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((2 : ℝ) / 3 + 22 / 10000) := by gcongr; linarith
      _ = (X : ℝ) ^ ((2 : ℝ) / 3 + 23 / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  linarith

private lemma dyadic_main_second_moment
    {X r k z m M T : ℕ} {B : Finset ℕ} {C_L1 C_hit μ : ℝ} {lam : ℕ → ℝ} {w : ℤ → ℝ}
    (hr_eq : r = 400) (hk_eq : k = 999)
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hlogX_pos : 0 < Real.log (X : ℝ))
    (hCL1_pos : 1 ≤ C_L1) (hCL1_eq : 3 + 2 * (r : ℝ) ^ (r - 1) = C_L1)
    (hChit1 : 1 ≤ C_hit)
    (hhitX : ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) →
      ((hitSet X D).card : ℝ) ≤ C_hit * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200))
    (hz_le : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ))
    (hm_5r : 5 * r ≤ m)
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hT_le : (T : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000))
    (hT_pos : 1 ≤ T) (hT_pow : (X : ℝ) ≤ (T : ℝ) ^ (k + 1))
    (hB_mem : ∀ {b : ℕ}, b ∈ B → m ≤ b ∧ b ≤ M ∧ Squarefree b)
    (hB_card : (B.card : ℝ) ≤ (M : ℝ))
    (hT_def : freqCut X = T) (hB_def : baseSet X = B)
    (hfreq_sub : ∀ b ∈ B, freqSet b T ⊆ symRange (b ^ 2 + 1))
    (hlam_le : ∀ d ∈ Finset.Icc 1 z, |lam d| ≤ 1)
    (hD_le_X : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
      1 ≤ Nat.lcm d₁ d₂ ∧ (Nat.lcm d₁ d₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) ∧
      2 * (Nat.lcm d₁ d₂ : ℝ) * (T : ℝ) < (X : ℝ))
    (hW_osc : ∀ D : ℕ, 1 ≤ D → 2 * (D : ℝ) * (T : ℝ) < (X : ℝ) → (X : ℝ) ≤ (T : ℝ) ^ (k + 1) →
      ∀ γ : ℝ, ‖∑ n ∈ winSupp k X, (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * e (γ * (n : ℝ))‖ ≤
        if distInt ((D : ℝ) * γ) ≤ (D : ℝ) * (T : ℝ) / (X : ℝ) then ((k : ℝ) + 4) * (X : ℝ) / (D : ℝ) else 1)
    (hWw_expand : ∀ g : ℤ → ℂ, ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * g n =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, ((lam d₁ * lam d₂ : ℝ) : ℂ) *
        ∑ n ∈ winSupp k X, (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * g n)
    (hWw_nn : 0 ≤ ∑ n ∈ winSupp k X, winWeight k X n * w n)
    (hWw_total : ∑ n ∈ winSupp k X, winWeight k X n * w n ≤ 3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ))
    (hμ_eq : μ = ∑ b ∈ B, ((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
    (hμ_pos : 0 < μ) :
    let S_main : ℤ → ℂ := fun n =>
      ∑ b ∈ B, ∑ h ∈ freqSet b T,
        modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
    ∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_main n‖ ^ 2 ≤
      (4 * 10 ^ 10 * C_L1) * μ * (X : ℝ) / Real.log (X : ℝ) +
      (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300) := by
  intro S_main
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have hmem_hit : ∀ {D q y : ℕ} {h₁ h₂ : ℤ},
      q ∈ B ∧ y ∈ B ∧ q < y ∧ h₁ ∈ freqSet q T ∧ h₂ ∈ freqSet y T ∧
      distInt ((D : ℝ) * ((h₁ : ℝ) * q / ((q : ℝ) ^ 2 + 1) - (h₂ : ℝ) * y / ((y : ℝ) ^ 2 + 1))) ≤
        (D : ℝ) * T / X → ((q, y), (h₁, h₂)) ∈ hitSet X D := by
    intro D q y h₁ h₂ h; apply mem_hitSet_iff.mpr; rwa [hB_def, hT_def]
  -- Flatten index set J = B.sigma (fun b => freqSet b T)
  let J := B.sigma (fun b => freqSet b T)
  let coeff : (Σ _ : ℕ, ℤ) → ℂ := fun u => modCoeff r (u.1 ^ 2 + 1) (u.1 / r) u.2
  let phase : (Σ _ : ℕ, ℤ) → ℝ := fun u => -(u.2 : ℝ) * (u.1 : ℝ) / ((u.1 ^ 2 + 1 : ℕ) : ℝ)
  have hco_le : ∀ u ∈ J, ‖coeff u‖ ≤ 1 / (u.1 : ℝ) := fun u hu => by
    have hb5 : 5 * r ≤ u.1 := hm_5r.trans (hB_mem (Finset.mem_sigma.mp hu).1).1
    exact (modKernel_props r (by omega) hb5).2.2.2.1 u.2
  have hco_l1 : ∀ b ∈ B, ∑ h ∈ freqSet b T, ‖modCoeff r (b ^ 2 + 1) (b / r) h‖ ≤ C_L1 := fun b hb => by
    have hb5 : 5 * r ≤ b := hm_5r.trans (hB_mem hb).1
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (hfreq_sub b hb) (fun _ _ _ => norm_nonneg _)).trans
      (modCoeff_tail_and_l1 r (by omega) hb5 T hT_pos).2).trans_eq hCL1_eq
  have hJ_l1 : ∑ u ∈ J, ‖coeff u‖ ≤ C_L1 * (M : ℝ) := by
    rw [Finset.sum_sigma]
    exact ((Finset.sum_le_sum hco_l1).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans (by gcongr)
  have hSm_eq : ∀ n : ℤ, S_main n = ∑ u ∈ J, coeff u * e (phase u * (n : ℝ)) := fun n => by
    simp only [S_main, J, coeff, phase, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 2; ring
  -- Split J ×ˢ J into diagonal (u = v) and off-diagonal (u ≠ v)
  have hexp : (∑ n ∈ winSupp k X, ((winWeight k X n * w n * ‖S_main n‖ ^ 2 : ℝ) : ℂ)) =
      (∑ u ∈ J, ((‖coeff u‖ ^ 2 : ℝ) : ℂ) * ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ)) +
      ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
        coeff p.1 * starRingEnd ℂ (coeff p.2) *
          ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * e ((phase p.1 - phase p.2) * (n : ℝ)) := by
    have hpt : ∀ n ∈ winSupp k X, ((winWeight k X n * w n * ‖S_main n‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ J ×ˢ J, coeff p.1 * starRingEnd ℂ (coeff p.2) *
          (((winWeight k X n * w n : ℝ) : ℂ) * e ((phase p.1 - phase p.2) * (n : ℝ))) := by
      intro n _
      have hsq : ((‖S_main n‖ ^ 2 : ℝ) : ℂ) = S_main n * starRingEnd ℂ (S_main n) := by
        simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj (S_main n)).symm
      rw [Complex.ofReal_mul, hsq, hSm_eq n, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
      simp only [map_mul, e_conj]
      have : e (phase u * n) * e (-(phase v * n)) = e ((phase u - phase v) * n) := by
        rw [← e_add]; congr 1; ring
      calc ((winWeight k X n * w n : ℝ) : ℂ) * (coeff u * e (phase u * n) * (starRingEnd ℂ (coeff v) * e (-(phase v * n))))
          = coeff u * starRingEnd ℂ (coeff v) * (((winWeight k X n * w n : ℝ) : ℂ) * (e (phase u * n) * e (-(phase v * n)))) := by ring
        _ = _ := by rw [this]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (J ×ˢ J) (fun p => p.1 = p.2)]
    congr 1
    refine Finset.sum_bij (fun p _ => p.1)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ h₁ p₂ h₂ heq => by
        have e1 := (Finset.mem_filter.mp h₁).2; have e2 := (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (e1.symm.trans (heq.trans e2)))
      (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
      (fun ⟨u, v⟩ hp => by
        have huv : u = v := (Finset.mem_filter.mp hp).2
        subst huv
        simp only [sub_self, zero_mul, e_zero, mul_one]
        congr 1
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (coeff u))
  -- Diagonal bound: (∑_{u ∈ J} ‖coeff u‖^2) * (∑ W w) ≤ (1200 * C_L1 * μ) * (3 * 10^7 * X / log X)
  have hdiag : (∑ u ∈ J, ‖coeff u‖ ^ 2) * (∑ n ∈ winSupp k X, winWeight k X n * w n) ≤
      (4 * 10 ^ 10 * C_L1) * μ * (X : ℝ) / Real.log (X : ℝ) := by
    have hco2 : ∑ u ∈ J, ‖coeff u‖ ^ 2 ≤ 3 * (r : ℝ) * C_L1 * μ := by
      rw [Finset.sum_sigma]
      have hb2 : ∀ b ∈ B, ∑ h ∈ freqSet b T, ‖coeff ⟨b, h⟩‖ ^ 2 ≤
          3 * (r : ℝ) * C_L1 * (((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ)) := by
        intro b hb
        have hb5 : 5 * r ≤ b := hm_5r.trans (hB_mem hb).1
        have h1 : ∑ h ∈ freqSet b T, ‖coeff ⟨b, h⟩‖ ^ 2 ≤ (1 / (b : ℝ)) * C_L1 := by
          calc ∑ h ∈ freqSet b T, ‖coeff ⟨b, h⟩‖ ^ 2
              ≤ ∑ h ∈ freqSet b T, (1 / (b : ℝ)) * ‖coeff ⟨b, h⟩‖ :=
                Finset.sum_le_sum fun h hh => by
                  rw [sq]; exact mul_le_mul_of_nonneg_right
                    (hco_le ⟨b, h⟩ (Finset.mem_sigma.mpr ⟨hb, hh⟩)) (norm_nonneg _)
            _ = (1 / (b : ℝ)) * ∑ h ∈ freqSet b T, ‖coeff ⟨b, h⟩‖ := (Finset.mul_sum _ _ _).symm
            _ ≤ (1 / (b : ℝ)) * C_L1 := mul_le_mul_of_nonneg_left (hco_l1 b hb) (by positivity)
        have h2 := (modKernel_props r (by omega) hb5).2.2.1
        have h3 : 1 / (b : ℝ) ≤ 3 * (r : ℝ) * (((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * (r : ℝ) by positivity)
          have hs : 3 * (r : ℝ) * (1 / (3 * (r : ℝ) * b)) = 1 / (b : ℝ) := by rw [hr_eq]; field_simp
          linarith
        calc ∑ h ∈ freqSet b T, ‖coeff ⟨b, h⟩‖ ^ 2 ≤ (1 / (b : ℝ)) * C_L1 := h1
          _ ≤ (3 * (r : ℝ) * (((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))) * C_L1 :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
      rw [hμ_eq]; exact (Finset.sum_le_sum hb2).trans_eq (by rw [← Finset.mul_sum])
    have hprod := mul_le_mul hco2 hWw_total
      hWw_nn (by positivity)
    refine hprod.trans ?_
    have : (3 * (r : ℝ) * C_L1 * μ) * (3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ)) =
        (3.6 * 10 ^ 10 * C_L1) * μ * (X : ℝ) / Real.log (X : ℝ) := by
      rw [hr_eq]; push_cast; ring
    rw [this]; gcongr; norm_num
  -- Off-diagonal bound via hWw_expand + hW_osc + card_hitSet_le!
  have hoff : ‖∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
      coeff p.1 * starRingEnd ℂ (coeff p.2) *
        ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * e ((phase p.1 - phase p.2) * (n : ℝ))‖ ≤
      (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300) := by
    -- For fixed D = lcm(d₁, d₂), bound ∑_{p off-diag} ‖coeff p.1‖ ‖coeff p.2‖ ‖∑_{D|n} W(n) e(...)‖
    have hper_D : ∀ D : ℕ, 1 ≤ D → (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) → 2 * (D : ℝ) * T < X →
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
          ‖coeff p.1‖ * ‖coeff p.2‖ *
            ‖∑ n ∈ winSupp k X, (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) *
              e ((phase p.1 - phase p.2) * (n : ℝ))‖ ≤
        C_L1 ^ 2 * (M : ℝ) ^ 2 + 502 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
      intro D hDp hDle h2DT
      have hptD : ∀ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
          ‖coeff p.1‖ * ‖coeff p.2‖ *
            ‖∑ n ∈ winSupp k X, (if (D : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) *
              e ((phase p.1 - phase p.2) * (n : ℝ))‖ ≤
          ‖coeff p.1‖ * ‖coeff p.2‖ +
            if distInt ((D : ℝ) * (phase p.1 - phase p.2)) ≤ (D : ℝ) * T / X then
              ((k + 4 : ℝ) * X / (m : ℝ) ^ 2) else 0 := by
        intro p hp
        have hwγ := hW_osc D hDp h2DT hT_pow (phase p.1 - phase p.2)
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hu, hv⟩
        split_ifs at hwγ ⊢ with hh
        · have hc1 : ‖coeff p.1‖ ≤ 1 / (m : ℝ) := (hco_le p.1 hu).trans
            (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
              (Nat.cast_le.mpr (hB_mem (Finset.mem_sigma.mp hu).1).1))
          have hc2 : ‖coeff p.2‖ ≤ 1 / (m : ℝ) := (hco_le p.2 hv).trans
            (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
              (Nat.cast_le.mpr (hB_mem (Finset.mem_sigma.mp hv).1).1))
          have hle1 : (k + 4 : ℝ) * X / D ≤ (k + 4 : ℝ) * X :=
            div_le_self (by positivity) (by exact_mod_cast hDp)
          have hprod : ‖coeff p.1‖ * ‖coeff p.2‖ * ((k + 4 : ℝ) * X / D) ≤ (k + 4 : ℝ) * X / (m : ℝ) ^ 2 := by
            calc ‖coeff p.1‖ * ‖coeff p.2‖ * ((k + 4 : ℝ) * X / D)
                ≤ (1 / (m : ℝ)) * (1 / (m : ℝ)) * ((k + 4 : ℝ) * X) :=
                  mul_le_mul (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)) hle1 (by positivity) (by positivity)
              _ = (k + 4 : ℝ) * X / (m : ℝ) ^ 2 := by ring
          linarith [mul_le_mul_of_nonneg_left hwγ (mul_nonneg (norm_nonneg (coeff p.1)) (norm_nonneg (coeff p.2))),
            mul_nonneg (norm_nonneg (coeff p.1)) (norm_nonneg (coeff p.2))]
        · linarith [mul_le_mul_of_nonneg_left hwγ (mul_nonneg (norm_nonneg (coeff p.1)) (norm_nonneg (coeff p.2)))]
      -- No hits when p.1.1 = p.2.1 and p.1 ≠ p.2!
      have hno_same_base : ∀ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
          distInt ((D : ℝ) * (phase p.1 - phase p.2)) ≤ (D : ℝ) * T / X → p.1.1 ≠ p.2.1 := by
        rintro ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩ hp hdist hbeq
        dsimp only at hbeq; subst hbeq
        have hne : h₁ ≠ h₂ := fun hh => (Finset.mem_filter.mp hp).2 (by rw [hh])
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hu, hv⟩
        have hbB := (Finset.mem_sigma.mp hu).1
        exact no_same_base_hit hXr1 hXpos hXbig hDp hDle hM_le hT_le hm_ge
          ⟨(hB_mem hbB).1, (hB_mem hbB).2.1⟩ (Finset.mem_sigma.mp hu).2 (Finset.mem_sigma.mp hv).2 hne hdist
      let offHits := ((J ×ˢ J).filter (fun p => p.1 ≠ p.2)).filter
        (fun p => distInt ((D : ℝ) * (phase p.1 - phase p.2)) ≤ (D : ℝ) * T / X)
      have hoffHits_card : (offHits.card : ℝ) ≤ 2 * ((hitSet X D).card : ℝ) := by
        have hsplit_lt : offHits.card =
            (offHits.filter (fun p => p.1.1 < p.2.1)).card +
            (offHits.filter (fun p => ¬ p.1.1 < p.2.1)).card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have h1 : (offHits.filter (fun p => p.1.1 < p.2.1)).card ≤ (hitSet X D).card :=
          Finset.card_le_card_of_injOn (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
            (fun p hp => by
              rcases p with ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩
              rcases Finset.mem_filter.mp hp with ⟨hoh, hlt⟩
              rcases Finset.mem_filter.mp hoh with ⟨hoff', hdist⟩
              rcases Finset.mem_product.mp (Finset.mem_filter.mp hoff').1 with ⟨hu, hv⟩
              refine hmem_hit ⟨(Finset.mem_sigma.mp hu).1, (Finset.mem_sigma.mp hv).1,
                hlt, (Finset.mem_sigma.mp hu).2, (Finset.mem_sigma.mp hv).2, ?_⟩
              have heq : (D : ℝ) * ((h₁ : ℝ) * b₁ / ((b₁ : ℝ) ^ 2 + 1) - (h₂ : ℝ) * b₂ / ((b₂ : ℝ) ^ 2 + 1)) =
                  -((D : ℝ) * (phase ⟨b₁, h₁⟩ - phase ⟨b₂, h₂⟩)) := by
                simp only [phase]; push_cast; ring
              rwa [heq, distInt_neg])
            (fun p₁ _ p₂ _ h => by
              have h1 := Prod.mk.inj (Prod.mk.inj h).1; have h2 := Prod.mk.inj (Prod.mk.inj h).2
              exact Prod.ext (Sigma.ext h1.1 (heq_of_eq h2.1)) (Sigma.ext h1.2 (heq_of_eq h2.2)))
        have h2 : (offHits.filter (fun p => ¬ p.1.1 < p.2.1)).card ≤ (hitSet X D).card :=
          Finset.card_le_card_of_injOn (fun p => ((p.2.1, p.1.1), (p.2.2, p.1.2)))
            (fun p hp => by
              rcases p with ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩
              rcases Finset.mem_filter.mp hp with ⟨hoh, hnlt⟩
              rcases Finset.mem_filter.mp hoh with ⟨hoff', hdist⟩
              have hne_b := hno_same_base (⟨b₁, h₁⟩, ⟨b₂, h₂⟩) hoff' hdist
              dsimp only at hnlt hne_b
              rcases Finset.mem_product.mp (Finset.mem_filter.mp hoff').1 with ⟨hu, hv⟩
              refine hmem_hit ⟨(Finset.mem_sigma.mp hv).1, (Finset.mem_sigma.mp hu).1,
                Nat.lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne_b), (Finset.mem_sigma.mp hv).2, (Finset.mem_sigma.mp hu).2, ?_⟩
              have heq : (D : ℝ) * ((h₂ : ℝ) * b₂ / ((b₂ : ℝ) ^ 2 + 1) - (h₁ : ℝ) * b₁ / ((b₁ : ℝ) ^ 2 + 1)) =
                  (D : ℝ) * (phase ⟨b₁, h₁⟩ - phase ⟨b₂, h₂⟩) := by
                simp only [phase]; push_cast; ring
              rwa [heq])
            (fun p₁ _ p₂ _ h => by
              have h1 := Prod.mk.inj (Prod.mk.inj h).1; have h2 := Prod.mk.inj (Prod.mk.inj h).2
              exact Prod.ext (Sigma.ext h1.2 (heq_of_eq h2.2)) (Sigma.ext h1.1 (heq_of_eq h2.1)))
        exact_mod_cast (show offHits.card ≤ 2 * (hitSet X D).card by omega)
      have hl1_sq : ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2), ‖coeff p.1‖ * ‖coeff p.2‖ ≤
          C_L1 ^ 2 * (M : ℝ) ^ 2 := by
        calc _ ≤ ∑ p ∈ J ×ˢ J, ‖coeff p.1‖ * ‖coeff p.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (∑ u ∈ J, ‖coeff u‖) ^ 2 := by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          _ ≤ (C_L1 * (M : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hJ_l1 2
          _ = C_L1 ^ 2 * (M : ℝ) ^ 2 := by ring
      have hhit_part : (offHits.card : ℝ) * ((k + 4 : ℝ) * X / (m : ℝ) ^ 2) ≤
          502 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
        have hm2 : 4 * (X : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) ^ 2 := by
          calc 4 * (X : ℝ) ^ ((2 : ℝ) / 3) = (2 * (X : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hXpos.le]; norm_num
            _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge 2
        calc (offHits.card : ℝ) * ((k + 4 : ℝ) * X / (m : ℝ) ^ 2)
            ≤ (2 * (C_hit * (X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200))) *
                ((k + 4 : ℝ) * X / (4 * (X : ℝ) ^ ((2 : ℝ) / 3))) :=
              mul_le_mul (hoffHits_card.trans (mul_le_mul_of_nonneg_left (hhitX D hDp hDle) zero_le_two))
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hm2) (by positivity) (by positivity)
          _ = ((k + 4 : ℝ) / 2) * C_hit * ((X : ℝ) ^ ((2 : ℝ) / 3 - 1 / 200) * (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((2 : ℝ) / 3)) := by
              rw [Real.rpow_one]; ring
          _ = 501.5 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; rw [hk_eq]; push_cast; norm_num
          _ ≤ 502 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by gcongr; norm_num
      refine (Finset.sum_le_sum hptD).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add hl1_sq hhit_part
    -- Sum hper_D over d₁, d₂ ∈ Icc 1 z (at most z^2 ≤ X^(1/5000) pairs)
    have hswap : ‖∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
        coeff p.1 * starRingEnd ℂ (coeff p.2) *
          ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * e ((phase p.1 - phase p.2) * (n : ℝ))‖ ≤
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
            ‖coeff p.1‖ * ‖coeff p.2‖ *
              ‖∑ n ∈ winSupp k X, (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) *
                e ((phase p.1 - phase p.2) * (n : ℝ))‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ (J ×ˢ J).filter (fun p => p.1 ≠ p.2),
          ‖coeff p.1 * starRingEnd ℂ (coeff p.2) *
            ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * e ((phase p.1 - phase p.2) * (n : ℝ))‖ ≤
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            ‖coeff p.1‖ * ‖coeff p.2‖ *
              ‖∑ n ∈ winSupp k X, (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) *
                e ((phase p.1 - phase p.2) * (n : ℝ))‖ := by
        intro p _
        rw [norm_mul, norm_mul, RCLike.norm_conj, hWw_expand]
        calc ‖coeff p.1‖ * ‖coeff p.2‖ * ‖∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, _‖
            ≤ ‖coeff p.1‖ * ‖coeff p.2‖ * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
                ‖∑ n ∈ winSupp k X, (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) *
                  e ((phase p.1 - phase p.2) * (n : ℝ))‖ := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ hd₁ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_))) (by positivity)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have hl : |lam d₁| * |lam d₂| ≤ 1 :=
                (mul_le_mul (hlam_le d₁ hd₁) (hlam_le d₂ hd₂) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
              exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq (one_mul _)
          _ = _ := by simp_rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hM2_le : (M : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
      calc (M : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000)) ^ 2 := by gcongr
        _ = (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := rpow_mono (by norm_num)
    have hcomb : C_L1 ^ 2 * (M : ℝ) ^ 2 + 502 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) ≤
        10 ^ 4 * C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
      have h1 : C_L1 ^ 2 * (M : ℝ) ^ 2 ≤ C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
        calc C_L1 ^ 2 * (M : ℝ) ^ 2 ≤ C_L1 ^ 2 * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by gcongr
          _ ≤ C_L1 ^ 2 * (C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hChit1) (by positivity)
          _ = _ := by ring
      have h2 : 502 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) ≤
          502 * C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by
        have : (1 : ℝ) ≤ C_L1 ^ 2 := by nlinarith
        have hp : 0 ≤ C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := by positivity
        nlinarith
      nlinarith [show (0 : ℝ) ≤ C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) by positivity]
    calc _ ≤ (z : ℝ) ^ 2 * (10 ^ 4 * C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200)) := by
          refine hswap.trans ((Finset.sum_le_sum fun d₁ hd₁ =>
            (Finset.sum_le_sum fun d₂ hd₂ => ?_).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul])).trans_eq
            (by rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, sq, mul_assoc]))
          rcases hD_le_X d₁ hd₁ d₂ hd₂ with ⟨h1, h2, h3⟩
          exact (hper_D _ h1 h2 h3).trans hcomb
      _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 * (10 ^ 4 * C_L1 ^ 2 * C_hit * (X : ℝ) ^ ((1 : ℝ) - 1 / 200)) := by gcongr
      _ = (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 48 / 10000) := by
          have he : ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - 1 / 200) =
              (X : ℝ) ^ ((1 : ℝ) - 48 / 10000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; norm_num
          linear_combination (10 ^ 4 * C_L1 ^ 2 * C_hit) * he
      _ ≤ (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300) :=
          mul_le_mul_of_nonneg_left (rpow_mono (by norm_num)) (by positivity)
  have hre := congrArg Complex.re hexp
  have hlhs : (∑ n ∈ winSupp k X, ((winWeight k X n * w n * ‖S_main n‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_main n‖ ^ 2 := by
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  have hd_re : (∑ u ∈ J, ((‖coeff u‖ ^ 2 : ℝ) : ℂ) * ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ)).re =
      (∑ u ∈ J, ‖coeff u‖ ^ 2) * ∑ n ∈ winSupp k X, winWeight k X n * w n := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.add_re, hlhs, hd_re] at hre
  rw [hre]
  exact add_le_add hdiag ((Complex.re_le_norm _).trans hoff)

private lemma dyadic_endgame_arith {X : ℕ} {cardS C_L1 C_hit μ : ℝ}
    (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hlogX_pos : 0 < Real.log (X : ℝ))
    (hCL1_pos : 1 ≤ C_L1) (hChit1 : 1 ≤ C_hit)
    (hμ_ge : (1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ) ≤ μ) (hμ_pos : 0 < μ)
    (hchain : cardS * μ ^ 2 ≤
      2 * ((4 * 10 ^ 10 * C_L1) * μ * (X : ℝ) / Real.log (X : ℝ) +
        (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300)) +
      2 * (3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10))) :
    cardS ≤ (10 ^ 26 * C_L1 ^ 2 * C_hit) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  -- Convert each piece to ≤ ... * (X / (log X)^2) * μ^2
  have hlogX_small : Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h1 : Real.log (X : ℝ) ≤ 2000 * (X : ℝ) ^ ((1 : ℝ) / 2000) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 2000) by positivity)
      rw [Real.log_rpow hXpos] at this; linarith
    have h2 : (2000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2000) := by
      linarith [hXbig.trans (rpow_mono (show (1 : ℝ) / 10000 ≤ 1 / 2000 by norm_num))]
    calc Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2000) * (X : ℝ) ^ ((1 : ℝ) / 2000) := by
          nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2000) by positivity]
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000) := by rw [← Real.rpow_add hXpos]; norm_num
  have hX_pow_le : (X : ℝ) ^ ((1 : ℝ) - 1 / 300) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    calc (X : ℝ) ^ ((1 : ℝ) - 1 / 300) * (Real.log (X : ℝ)) ^ 2
        ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 300) * ((X : ℝ) ^ ((1 : ℝ) / 1000)) ^ 2 := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 300 + 2 / 1000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  have h1_div : (2 * ((4 * 10 ^ 10 * C_L1) * μ * X / Real.log (X : ℝ))) / μ ^ 2 ≤
      (16 * 10 ^ 18 * C_L1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have heq : (2 * ((4 * 10 ^ 10 * C_L1) * μ * X / Real.log (X : ℝ))) / μ ^ 2 =
        (8 * 10 ^ 10 * C_L1) * (X : ℝ) / (Real.log (X : ℝ) * μ) := by field_simp; ring
    rw [heq]
    calc (8 * 10 ^ 10 * C_L1) * X / (Real.log (X : ℝ) * μ)
        ≤ (8 * 10 ^ 10 * C_L1) * X / (Real.log (X : ℝ) * ((1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hμ_ge hlogX_pos.le)
      _ = (16 * 10 ^ 18 * C_L1) * X / (Real.log (X : ℝ)) ^ 2 := by field_simp; ring
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have : Real.exp 1 ≤ (X : ℝ) := (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 10000)).trans
      (hXbig.trans ((rpow_mono (by norm_num)).trans_eq (Real.rpow_one _)))
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have h2_div : (2 * ((10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300))) / μ ^ 2 ≤
      (8 * 10 ^ 20 * C_L1 ^ 2 * C_hit) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hμ2 : (1 / (4 * 10 ^ 16) : ℝ) ≤ μ ^ 2 := by
      have : (1 / (2 * 10 ^ 8) : ℝ) ≤ μ := (by nlinarith : (1 / (2 * 10 ^ 8) : ℝ) ≤ (1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ)).trans hμ_ge
      nlinarith
    calc _ ≤ (2 * ((10 ^ 4 * C_L1 ^ 2 * C_hit) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))) / (1 / (4 * 10 ^ 16) : ℝ) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) hμ2
      _ = (8 * 10 ^ 20 * C_L1 ^ 2 * C_hit) * X / (Real.log (X : ℝ)) ^ 2 := by ring
  have h3_div : (2 * (3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10))) / μ ^ 2 ≤
      (24 * 10 ^ 23) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hμ2 : (1 / (4 * 10 ^ 16) : ℝ) ≤ μ ^ 2 := by
      have : (1 / (2 * 10 ^ 8) : ℝ) ≤ μ := (by nlinarith : (1 / (2 * 10 ^ 8) : ℝ) ≤ (1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ)).trans hμ_ge
      nlinarith
    have hxp : (X : ℝ) / Real.log (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      calc (X : ℝ) / Real.log (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10)
          ≤ (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10) := by
            gcongr; exact div_le_self hXpos.le hlogX_ge1
        _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 10) := by
            have h1r := Real.rpow_add hXpos 1 (-(1 : ℝ) / 10); rw [Real.rpow_one] at h1r; rw [← h1r]
            norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) - 1 / 300) := rpow_mono (by norm_num)
        _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hX_pow_le
    calc _ ≤ (2 * (3 * 10 ^ 7 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2))) / (1 / (4 * 10 ^ 16) : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by rw [mul_div_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hxp (by norm_num)) zero_le_two) (by norm_num) hμ2
      _ = (24 * 10 ^ 23) * X / (Real.log (X : ℝ)) ^ 2 := by ring
  have htot : cardS ≤
      (16 * 10 ^ 18 * C_L1 + 8 * 10 ^ 20 * C_L1 ^ 2 * C_hit + 24 * 10 ^ 23) *
        ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    have hdiv2 := (le_div_iff₀ (sq_pos_of_pos hμ_pos)).mpr hchain
    rw [mul_add, add_div, add_div] at hdiv2
    calc cardS ≤ _ := hdiv2
      _ ≤ (16 * 10 ^ 18 * C_L1) * X / (Real.log (X : ℝ)) ^ 2 +
            (8 * 10 ^ 20 * C_L1 ^ 2 * C_hit) * X / (Real.log (X : ℝ)) ^ 2 +
            (24 * 10 ^ 23) * X / (Real.log (X : ℝ)) ^ 2 := add_le_add (add_le_add h1_div h2_div) h3_div
      _ = _ := by ring
  refine htot.trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : C_L1 ≤ C_L1 ^ 2 * C_hit := by
    calc C_L1 ≤ C_L1 ^ 2 := by nlinarith
      _ ≤ C_L1 ^ 2 * C_hit := le_mul_of_one_le_right (by positivity) hChit1
  have h2 : (1 : ℝ) ≤ C_L1 ^ 2 * C_hit := hCL1_pos.trans h1
  nlinarith

open Classical in
private lemma dyadic_snp_pointwise_lower
    {X r m M T : ℕ} {B : Finset ℕ}
    (hr2 : 2 ≤ r) (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ)) (hm_5r : 5 * r ≤ m)
    (hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000))
    (hB_mem : ∀ {b : ℕ}, b ∈ B → m ≤ b ∧ b ≤ M ∧ Squarefree b)
    (hfreq_sub : ∀ b ∈ B, freqSet b T ⊆ symRange (b ^ 2 + 1))
    (hμ_pos : 0 < ∑ b ∈ B, ((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ)) :
    let μ : ℝ := ∑ b ∈ B, ((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ)
    let S_main : ℤ → ℂ := fun n =>
      ∑ b ∈ B, ∑ h ∈ freqSet b T,
        modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
    let S_tail : ℤ → ℂ := fun n =>
      ∑ b ∈ B, ∑ h ∈ (symRange (b ^ 2 + 1)).filter (fun h => ((b * T : ℕ) : ℤ) < |h|),
        modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
    ∀ n ∈ (Finset.Ico X (2 * X)).filter StrictlyNonPalindromic,
      μ ^ 2 ≤ 2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2 := by
  intro μ S_main S_tail
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnI, hsnp⟩
  rcases Finset.mem_Ico.mp hnI with ⟨hnlo, hnhi⟩
  have hK0 : ∀ b ∈ B, modKernel r (b ^ 2 + 1) (b / r) (-(b : ℤ) * (n : ℤ)) = 0 := by
    intro b hb
    have hbI : m ≤ b ∧ b ≤ M := ⟨(hB_mem hb).1, (hB_mem hb).2.1⟩
    have hb5 : 5 * r ≤ b := hm_5r.trans hbI.1
    have hlo : b ^ 2 + 1 ≤ n := by
      have : (b : ℝ) ^ 2 + 1 ≤ (X : ℝ) := by
        have hbr : (b : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := (Nat.cast_le.mpr hbI.2).trans hM_le
        have h1 : (b : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) :=
          (pow_le_pow_left₀ (by positivity) hbr 2).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num)
        have h2 : 2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) ≤ (X : ℝ) := by
          calc 2 * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000)
              ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((2 : ℝ) / 3 + 1 / 1000) := by gcongr; linarith
            _ = (X : ℝ) ^ ((2 : ℝ) / 3 + 11 / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
            _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
            _ = (X : ℝ) := Real.rpow_one _
        linarith [Real.one_le_rpow hXr1 (show (0 : ℝ) ≤ 2 / 3 + 1 / 1000 by norm_num)]
      have hX_le : b ^ 2 + 1 ≤ X := by exact_mod_cast this
      omega
    have hhi : n < b ^ 3 := by
      have : 2 * (X : ℝ) ≤ (b : ℝ) ^ 3 := by
        have hbr : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (b : ℝ) := hm_ge.trans (Nat.cast_le.mpr hbI.1)
        calc 2 * (X : ℝ) ≤ 8 * (X : ℝ) := by linarith
          _ = (2 * (X : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
              rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hXpos.le]; norm_num
          _ ≤ (b : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hbr 3
      have h2X : 2 * X ≤ b ^ 3 := by exact_mod_cast this
      omega
    have hbn : b ≤ n - 2 := Nat.le_sub_of_add_le (by nlinarith [show 4 ≤ b by omega])
    have hnot := not_small_emod_of_strictlyNonPalindromic (by omega) hbn hlo hhi hsnp
    exact (modKernel_props r hr2 hb5).1 _ (not_lt.mp hnot)
  have hsplit : (μ : ℂ) + S_main (n : ℤ) + S_tail (n : ℤ) = 0 := by
    simp only [μ, S_main, S_tail, Complex.ofReal_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun b hb => ?_).trans Finset.sum_const_zero
    have hb5 : 5 * r ≤ b := hm_5r.trans (hB_mem hb).1
    have hc0 := (modKernel_props r hr2 hb5).2.1
    rw [← hK0 b hb, modKernel]
    -- Partition symRange (b^2+1) into {0}, freqSet b T, and |h| > b*T
    set q := b ^ 2 + 1
    have h0mem : (0 : ℤ) ∈ symRange q := zero_mem_symRange (by positivity)
    have hpart : symRange q = insert 0 (freqSet b T ∪ (symRange q).filter (fun h => ((b * T : ℕ) : ℤ) < |h|)) := by
      ext h; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh
        by_cases h0 : h = 0
        · exact Or.inl h0
        · right
          by_cases hle : |h| ≤ ((b * T : ℕ) : ℤ)
          · exact Or.inl (Finset.mem_erase.mpr ⟨h0, Finset.mem_Icc.mpr (abs_le.mp hle)⟩)
          · exact Or.inr ⟨hh, lt_of_not_ge hle⟩
      · rintro (rfl | hh | ⟨hh, _⟩)
        · exact h0mem
        · exact hfreq_sub b hb hh
        · exact hh
    have h0not : (0 : ℤ) ∉ freqSet b T ∪ (symRange q).filter (fun h => ((b * T : ℕ) : ℤ) < |h|) := by
      intro h0m; rcases Finset.mem_union.mp h0m with h1 | h2
      · exact (Finset.mem_erase.mp h1).1 rfl
      · have hlt := (Finset.mem_filter.mp h2).2; rw [abs_zero] at hlt
        exact (not_lt_of_ge (Nat.cast_nonneg _)) hlt
    have hdisj : Disjoint (freqSet b T) ((symRange q).filter (fun h => ((b * T : ℕ) : ℤ) < |h|)) :=
      Finset.disjoint_left.mpr fun h h1 h2 => by
        have ha := abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp h1).2)
        have hb' := (Finset.mem_filter.mp h2).2
        omega
    conv_rhs => rw [hpart]
    rw [Finset.sum_insert h0not, Finset.sum_union hdisj, hc0]
    simp only [Int.cast_zero, zero_mul, zero_div, e_zero, mul_one, ← add_assoc]
    have hrew : ∀ h : ℤ, e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / (q : ℝ)) =
        e ((h : ℝ) * ((-(b : ℤ) * (n : ℤ) : ℤ) : ℝ) / (q : ℝ)) := fun h => by
      congr 1; push_cast; ring
    simp only [Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast, hrew, add_assoc]
  have hnorm : μ ≤ ‖S_main (n : ℤ)‖ + ‖S_tail (n : ℤ)‖ := by
    have heq : (μ : ℂ) = -(S_main (n : ℤ) + S_tail (n : ℤ)) := by linear_combination hsplit
    have hn' := congrArg norm heq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos, norm_neg] at hn'
    change ∑ b ∈ B, _ ≤ _; rw [hn']; exact norm_add_le _ _
  nlinarith [sq_nonneg (‖S_main (n : ℤ)‖ - ‖S_tail (n : ℤ)‖), norm_nonneg (S_main (n : ℤ)),
    norm_nonneg (S_tail (n : ℤ))]

private lemma dyadic_Ww_total_le {X k z T : ℕ} {lam : ℕ → ℝ} {w : ℤ → ℝ}
    (hk_eq : k = 999) (hXr1 : (1 : ℝ) ≤ X) (hXpos : (0 : ℝ) < X)
    (hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hlogX_pos : 0 < Real.log (X : ℝ))
    (hz_le : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000))
    (hlogz_ge : (1 / 20000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hT_pow : (X : ℝ) ≤ (T : ℝ) ^ (k + 1))
    (hlam_le : ∀ d ∈ Finset.Icc 1 z, |lam d| ≤ 1)
    (hlam_quad : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
      lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) ≤ 1 / Real.log (z : ℝ))
    (hD_le_X : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
      1 ≤ Nat.lcm d₁ d₂ ∧ (Nat.lcm d₁ d₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) ∧
      2 * (Nat.lcm d₁ d₂ : ℝ) * (T : ℝ) < (X : ℝ))
    (hW_mean : ∀ D : ℕ, 1 ≤ D →
      |(∑ n ∈ winSupp k X, if (D : ℤ) ∣ n then winWeight k X n else 0) - ((k : ℝ) + 3) * (X : ℝ) / (D : ℝ)| ≤
        if (D : ℝ) * (T : ℝ) < (X : ℝ) ∧ (X : ℝ) ≤ (T : ℝ) ^ (k + 1) then 1 else ((k : ℝ) + 3) * (X : ℝ))
    (hWw_expand : ∀ g : ℤ → ℂ, ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * g n =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, ((lam d₁ * lam d₂ : ℝ) : ℂ) *
        ∑ n ∈ winSupp k X, (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * g n) :
    ∑ n ∈ winSupp k X, winWeight k X n * w n ≤ 3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) := by
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have hlogX_le : Real.log (X : ℝ) ≤ 100 * (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 100) by positivity)
    rw [Real.log_rpow hXpos] at this; linarith
  have hWw_total : ∑ n ∈ winSupp k X, winWeight k X n * w n ≤ 3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) := by
    have hc := congrArg Complex.re (hWw_expand (fun _ => 1))
    simp only [mul_one, Complex.ofReal_re, Complex.re_sum] at hc
    have hre : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
        (((lam d₁ * lam d₂ : ℝ) : ℂ) * ∑ n ∈ winSupp k X,
          if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0).re =
        lam d₁ * lam d₂ * ((k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ)) +
        lam d₁ * lam d₂ * ((∑ n ∈ winSupp k X,
          if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then winWeight k X n else 0) -
          (k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ)) := by
      intro d₁ _ d₂ _
      have hs : (∑ n ∈ winSupp k X, if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) =
          (((∑ n ∈ winSupp k X, if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then winWeight k X n else 0) : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hc, Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hre d₁ hd₁ d₂ hd₂]
    simp_rw [Finset.sum_add_distrib]
    have hmain : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ * ((k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ)) ≤
        ((k + 3 : ℝ) * X) * (20000 / Real.log (X : ℝ)) := by
      have heq : (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ * ((k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ))) =
          ((k + 3 : ℝ) * X) * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left (hlam_quad.trans ?_) (by positivity)
      exact (one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 20000) hlogX_pos) hlogz_ge).trans_eq (by field_simp)
    have herr : ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ * ((∑ n ∈ winSupp k X,
          if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then winWeight k X n else 0) -
          (k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ)) ≤ (z : ℝ) ^ 2 := by
      have ht : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ * ((∑ n ∈ winSupp k X,
            if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then winWeight k X n else 0) -
            (k + 3 : ℝ) * X / (Nat.lcm d₁ d₂ : ℝ)) ≤ 1 := by
        intro d₁ hd₁ d₂ hd₂
        rcases hD_le_X d₁ hd₁ d₂ hd₂ with ⟨hDp, _, h2DT⟩
        have hw0 := hW_mean (Nat.lcm d₁ d₂) hDp
        have hDT : (Nat.lcm d₁ d₂ : ℝ) * (T : ℝ) < (X : ℝ) := by linarith [show (0 : ℝ) ≤ (Nat.lcm d₁ d₂ : ℝ) * T by positivity]
        have hTp' : (X : ℝ) ≤ (T : ℝ) ^ (k + 1) := hT_pow
        have hw0' : |(∑ n ∈ winSupp k X,
            if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then winWeight k X n else 0) -
            ((k : ℝ) + 3) * (X : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
          rwa [if_pos ⟨hDT, hTp'⟩] at hw0
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul (hlam_le d₁ hd₁) (hlam_le d₂ hd₂) (abs_nonneg _) zero_le_one)
          hw0' (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      exact (Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ht d₁ hd₁ d₂ hd₂).trans
        (by simp [sq])
    have hz2_le : (z : ℝ) ^ 2 ≤ (X : ℝ) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlogX_pos]
      calc (z : ℝ) ^ 2 * Real.log (X : ℝ)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 * (100 * (X : ℝ) ^ ((1 : ℝ) / 100)) := by gcongr
        _ = 100 * (X : ℝ) ^ ((102 : ℝ) / 10000) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← mul_assoc, mul_comm _ (100 : ℝ),
              mul_assoc, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((102 : ℝ) / 10000) := by gcongr; linarith
        _ = (X : ℝ) ^ ((103 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    have hk3 : ((k + 3 : ℝ) * X) * (20000 / Real.log (X : ℝ)) = 20040000 * (X : ℝ) / Real.log (X : ℝ) := by
      rw [hk_eq]; push_cast; ring
    calc _ ≤ ((k + 3 : ℝ) * X) * (20000 / Real.log (X : ℝ)) + (z : ℝ) ^ 2 := add_le_add hmain herr
      _ ≤ 20040000 * (X : ℝ) / Real.log (X : ℝ) + (X : ℝ) / Real.log (X : ℝ) := by rw [hk3]; linarith
      _ = 20040001 * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

  exact hWw_total

open Classical in
private lemma dyadic_snp_card_le :
    ∃ C_main : ℝ, 0 < C_main ∧ ∃ X₁ : ℕ, 100 ≤ X₁ ∧
      ∀ X : ℕ, X₁ ≤ X →
        (((Finset.Ico X (2 * X)).filter StrictlyNonPalindromic).card : ℝ) ≤
          C_main * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_hit, hChit1, X₀, hX₀, hhit⟩ := card_hitSet_le
  let r : ℕ := 400
  have hr_eq : r = 400 := rfl
  let k : ℕ := 999
  have hk_eq : k = 999 := rfl
  obtain ⟨C_F, hCF_pos, hCF_eq⟩ : ∃ C_F : ℝ, 0 < C_F ∧ 2 * (r : ℝ) ^ (r - 1) = C_F :=
    ⟨2 * (r : ℝ) ^ (r - 1), by positivity, rfl⟩
  obtain ⟨C_L1, hCL1_pos, hCL1_eq⟩ : ∃ C_L1 : ℝ, 1 ≤ C_L1 ∧ 3 + 2 * (r : ℝ) ^ (r - 1) = C_L1 :=
    ⟨3 + C_F, by linarith, by rw [hCF_eq]⟩
  obtain ⟨X₁, hX₁_lo, hX₁_X₀, hX₁_big⟩ :
      ∃ X₁ : ℕ, 1000 ≤ X₁ ∧ X₀ ≤ X₁ ∧ (max (10000 : ℝ) (C_F + 1)) ^ (10000 : ℝ) ≤ (X₁ : ℝ) :=
    ⟨max X₀ (Nat.ceil ((max (10000 : ℝ) (C_F + 1)) ^ (10000 : ℝ)) + 1000),
     (Nat.le_add_left 1000 _).trans (le_max_right _ _), le_max_left _ _,
     (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 1000).trans (le_max_right X₀ _))⟩
  set C_main : ℝ := 10 ^ 26 * C_L1 ^ 2 * C_hit
  refine ⟨C_main, by positivity, X₁, by omega, ?_⟩
  intro X hX
  have hX_X₀ : X₀ ≤ X := hX₁_X₀.trans hX
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := by positivity
  have hXbig_all : max (10000 : ℝ) (C_F + 1) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := by
    have hle : (max (10000 : ℝ) (C_F + 1)) ^ (10000 : ℝ) ≤ (X : ℝ) := hX₁_big.trans (Nat.cast_le.mpr hX)
    calc max (10000 : ℝ) (C_F + 1)
        = ((max (10000 : ℝ) (C_F + 1)) ^ (10000 : ℝ)) ^ ((1 : ℝ) / 10000) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
  clear hX₁_big
  have hXbig : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := (le_max_left _ _).trans hXbig_all
  have hCF_le : C_F ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := by
    have h1 : C_F + 1 ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := (le_max_right (10000 : ℝ) _).trans hXbig_all
    linarith
  clear hXbig_all
  have rpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hXr1 hab
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set m := baseLo X
  set M := baseHi X
  set T := freqCut X
  set B := baseSet X
  set z : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 10000)⌋₊
  -- Basic parameter ranges
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hz_ge : (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10000) ≤ (z : ℝ) := by
    linarith [(Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 10000))).le]
  have hz2 : 2 ≤ z := by
    have : (2 : ℝ) ≤ z := by linarith
    exact_mod_cast this
  have hz_lt_X : z < X := by
    have : (z : ℝ) < X :=
      hz_le.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < X by omega)) (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hlogz_ge : (1 / 20000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := by
    have hzz : (X : ℝ) ^ ((1 : ℝ) / 20000) ≤ (z : ℝ) := by
      have h1 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20000) := by
        have hsq : ((X : ℝ) ^ ((1 : ℝ) / 20000)) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 10000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        nlinarith [show (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 20000) by positivity]
      calc (X : ℝ) ^ ((1 : ℝ) / 20000)
          ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 20000) * (X : ℝ) ^ ((1 : ℝ) / 20000)) := by nlinarith
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (z : ℝ) := hz_ge
    calc (1 / 20000 : ℝ) * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ ((1 : ℝ) / 20000)) :=
          (Real.log_rpow hXpos _).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (by positivity) hzz
  have hm_ge : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (m : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 3) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hXr1 (by norm_num)
    linarith
  have hm_5r : 5 * r ≤ m := by
    have : (2000 : ℝ) ≤ m := by linarith [hXbig.trans (rpow_mono (show (1 : ℝ) / 10000 ≤ 1 / 3 by norm_num))]
    exact_mod_cast this
  have hM_le : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := Nat.floor_le (by positivity)
  have hM_ge : (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) ≤ (M : ℝ) := by
    have h1 : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := hXbig.trans (rpow_mono (by norm_num))
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) - 1 ≤ (M : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith
  have h4m_M : 4 * m ≤ M := by
    have : 4 * (m : ℝ) ≤ (M : ℝ) := by
      have h5 : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2000) := hXbig.trans (rpow_mono (by norm_num))
      have he : (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) = (X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 2000) :=
        Real.rpow_add hXpos _ _
      nlinarith [show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 3) by positivity]
    exact_mod_cast this
  have hT_ge : (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_le : (T : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h1 : (T : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := Real.one_le_rpow hXr1 (by norm_num)
    linarith
  have hT_pos : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := (Real.one_le_rpow hXr1 (by norm_num)).trans hT_ge
    exact_mod_cast this
  have hT_pow : (X : ℝ) ≤ (T : ℝ) ^ (k + 1) := by
    calc (X : ℝ) = ((X : ℝ) ^ ((1 : ℝ) / 1000)) ^ (1000 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ (T : ℝ) ^ (k + 1) := by rw [hk_eq]; exact pow_le_pow_left₀ (by positivity) hT_ge 1000
  have hB_mem : ∀ {b : ℕ}, b ∈ B → m ≤ b ∧ b ≤ M ∧ Squarefree b := fun hb => by
    rcases Finset.mem_filter.mp hb with ⟨hI, hsq⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
    exact ⟨h1, h2, hsq⟩
  have hB_card : (B.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hB_eq : (Finset.Icc m M).filter Squarefree = B := rfl
  have hT_def : freqCut X = T := rfl
  have hB_def : baseSet X = B := rfl
  clear_value r k m M T z B
  -- Selberg sieve weights
  obtain ⟨lam, hlam1, hlam_le, hlam_quad⟩ := selberg_weights z hz2
  let w : ℤ → ℝ := fun n => (∑ d ∈ (Finset.Icc 1 z).filter (fun d : ℕ => (d : ℤ) ∣ n), lam d) ^ 2
  have hw_nn : ∀ n : ℤ, 0 ≤ w n := fun _ => sq_nonneg _
  have hw_prime : ∀ n ∈ Finset.Ico X (2 * X), StrictlyNonPalindromic n → w (n : ℤ) = 1 := by
    intro n hn hsnp
    have hnX := (Finset.mem_Ico.mp hn).1
    have hpr : n.Prime := prime_of_strictlyNonPalindromic (by omega) hsnp
    have hflt : (Finset.Icc 1 z).filter (fun d : ℕ => (d : ℤ) ∣ (n : ℤ)) = {1} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Int.natCast_dvd_natCast, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hdz⟩, hdn⟩
        exact (hpr.eq_one_or_self_of_dvd d hdn).resolve_right (by omega)
      · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, one_dvd n⟩
    simp only [w, hflt, Finset.sum_singleton, hlam1, one_pow]
  have hD_le_X : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
      1 ≤ Nat.lcm d₁ d₂ ∧ (Nat.lcm d₁ d₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) ∧
      2 * (Nat.lcm d₁ d₂ : ℝ) * (T : ℝ) < (X : ℝ) := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := Finset.mem_Icc.mp hd₁; have h2 := Finset.mem_Icc.mp hd₂
    have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_le : (Nat.lcm d₁ d₂ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5000) := by
      have : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos h1.1 h2.1) (Nat.lcm_dvd_mul d₁ d₂)
      calc (Nat.lcm d₁ d₂ : ℝ) ≤ (d₁ : ℝ) * d₂ := by exact_mod_cast this
        _ ≤ (z : ℝ) * z := mul_le_mul (Nat.cast_le.mpr h1.2) (Nat.cast_le.mpr h2.2) (by positivity) (by positivity)
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((1 : ℝ) / 10000) := mul_le_mul hz_le hz_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 5000) := by rw [← Real.rpow_add hXpos]; norm_num
    have h2DT : 2 * (Nat.lcm d₁ d₂ : ℝ) * (T : ℝ) < (X : ℝ) := by
      calc 2 * (Nat.lcm d₁ d₂ : ℝ) * T
          ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 5000) * (2 * (X : ℝ) ^ ((1 : ℝ) / 1000)) := by gcongr
        _ = 4 * (X : ℝ) ^ ((12 : ℝ) / 10000) := by
            have : (X : ℝ) ^ ((1 : ℝ) / 5000) * (X : ℝ) ^ ((1 : ℝ) / 1000) = (X : ℝ) ^ ((12 : ℝ) / 10000) := by
              rw [← Real.rpow_add hXpos]; norm_num
            linarith
        _ < (X : ℝ) ^ ((1 : ℝ) / 10000) * (X : ℝ) ^ ((12 : ℝ) / 10000) := by gcongr; linarith
        _ = (X : ℝ) ^ ((13 : ℝ) / 10000) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := rpow_mono (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact ⟨hlcm_pos, hlcm_le, h2DT⟩
  -- Window W properties + Selberg sum ∑ W(n) w(n) ≤ 3 * 10^7 * X / log X
  have hW := winWeight_props k (by omega) (X := X) (show 1 ≤ X by omega)
  simp only [hT_def] at hW
  have hWw_expand : ∀ (g : ℤ → ℂ),
      ∑ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * g n =
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, ((lam d₁ * lam d₂ : ℝ) : ℂ) *
          ∑ n ∈ winSupp k X,
            (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * g n := by
    intro g
    have hpt : ∀ n ∈ winSupp k X, ((winWeight k X n * w n : ℝ) : ℂ) * g n =
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z, ((lam d₁ * lam d₂ : ℝ) : ℂ) *
          ((if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then (winWeight k X n : ℂ) else 0) * g n) := by
      intro n _
      have hw_eq : w n = ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n then lam d₁ * lam d₂ else 0 := by
        simp only [w, sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
        have hiff : ((d₁ : ℤ) ∣ n ∧ (d₂ : ℤ) ∣ n) ↔ ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ n :=
          ⟨fun ⟨h1, h2⟩ => Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)),
           fun h => ⟨dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left d₁ d₂)) h,
             dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right d₁ d₂)) h⟩⟩
        by_cases h1 : (d₁ : ℤ) ∣ n
        · by_cases h2 : (d₂ : ℤ) ∣ n
          · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
          · rw [if_neg h2, mul_zero, if_neg (fun h => h2 (hiff.mpr h).2)]
        · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hiff.mpr h).1)]
      rw [hw_eq, Complex.ofReal_mul, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs
      · ring
      · simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d₂ _ => (Finset.mul_sum _ _ _).symm
  have hWw_total : ∑ n ∈ winSupp k X, winWeight k X n * w n ≤ 3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) :=
    dyadic_Ww_total_le hk_eq hXr1 hXpos hXbig hlogX_pos hz_le hlogz_ge hT_pow
      hlam_le hlam_quad hD_le_X hW.2.2.1 hWw_expand
  -- Define μ, S_main, S_tail
  let μ : ℝ := ∑ b ∈ B, ((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ)
  let S_main : ℤ → ℂ := fun n =>
    ∑ b ∈ B, ∑ h ∈ freqSet b T,
      modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
  let S_tail : ℤ → ℂ := fun n =>
    ∑ b ∈ B, ∑ h ∈ (symRange (b ^ 2 + 1)).filter (fun h => ((b * T : ℕ) : ℤ) < |h|),
      modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * (b : ℝ) * (n : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ))
  -- Lower bound on μ: μ ≥ (1 / 10^8) * log X
  have hμ_ge : (1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ) ≤ μ := by
    have hlog_Mm : (1 / 4000 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((M : ℝ) / m) := by
      have hrat : (X : ℝ) ^ ((1 : ℝ) / 4000) ≤ (M : ℝ) / m := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        calc (X : ℝ) ^ ((1 : ℝ) / 4000) * m
            ≤ (X : ℝ) ^ ((1 : ℝ) / 4000) * (3 * (X : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
          _ = 3 * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 4000) := by
              rw [← mul_assoc, mul_comm _ (3 : ℝ), mul_assoc, ← Real.rpow_add hXpos]; norm_num
          _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 4000) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 4000)) := by
              have : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4000) := hXbig.trans (rpow_mono (by norm_num))
              nlinarith [show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 4000) by positivity]
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ (M : ℝ) := hM_ge
      calc (1 / 4000 : ℝ) * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ ((1 : ℝ) / 4000)) :=
            (Real.log_rpow hXpos _).symm
        _ ≤ Real.log ((M : ℝ) / m) := Real.log_le_log (by positivity) hrat
    have hterm : ∀ b ∈ B, (1 / (3 * (r : ℝ))) * ((1 : ℝ) / b) ≤ ((b / r : ℕ) : ℝ) / ((b ^ 2 + 1 : ℕ) : ℝ) := by
      intro b hb
      have hb5 : 5 * r ≤ b := hm_5r.trans (hB_mem hb).1
      have hp := (modKernel_props r (by omega) hb5).2.2.1
      exact (show (1 / (3 * (r : ℝ))) * ((1 : ℝ) / b) = 1 / (3 * (r : ℝ) * b) by simp only [one_div, ← mul_inv, mul_assoc]).trans_le hp
    have hsqf := sum_sqfree_inv_ge m M (by omega) h4m_M; rw [hB_eq] at hsqf
    calc (1 / (2 * 10 ^ 8) : ℝ) * Real.log (X : ℝ)
        ≤ (1 / (3 * (r : ℝ))) * ((1 / 32 : ℝ) * ((1 / 4000 : ℝ) * Real.log (X : ℝ))) := by
          rw [hr_eq, ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hlogX_pos.le
      _ ≤ (1 / (3 * (r : ℝ))) * ∑ b ∈ B, (1 : ℝ) / b :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlog_Mm (by norm_num)).trans hsqf) (by positivity)
      _ ≤ μ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  -- For every b ∈ B: freqSet b T ⊆ symRange (b^2 + 1)
  have hfreq_sub : ∀ b ∈ B, freqSet b T ⊆ symRange (b ^ 2 + 1) := by
    intro b hb h hh
    have hbI : m ≤ b ∧ b ≤ M := ⟨(hB_mem hb).1, (hB_mem hb).2.1⟩
    have hI := Finset.mem_Icc.mp (Finset.mem_erase.mp hh).2
    have hbT_lt : 2 * (b * T) < b ^ 2 := by
      have : 2 * (T : ℝ) < (b : ℝ) := by
        calc 2 * (T : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 1000) := by linarith
          _ < 2 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
              have h1 : (X : ℝ) ^ ((1 : ℝ) / 3) = (X : ℝ) ^ ((1 : ℝ) / 3 - 1 / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) := by
                rw [← Real.rpow_add hXpos]; norm_num
              have h2 : (10000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3 - 1 / 1000) := hXbig.trans (rpow_mono (by norm_num))
              nlinarith [show (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 1000) by positivity]
          _ ≤ (m : ℝ) := hm_ge
          _ ≤ (b : ℝ) := Nat.cast_le.mpr hbI.1
      have h2T : 2 * T < b := by exact_mod_cast this
      have hb0 : 0 < b := by omega
      calc 2 * (b * T) = b * (2 * T) := by ring
        _ < b * b := Nat.mul_lt_mul_of_pos_left h2T hb0
        _ = b ^ 2 := by ring
    simp only [symRange, Finset.mem_Ico]; omega
  have hsnp_lower : ∀ n ∈ (Finset.Ico X (2 * X)).filter StrictlyNonPalindromic,
      μ ^ 2 ≤ 2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2 :=
    dyadic_snp_pointwise_lower (by omega) hXr1 hXpos hXbig
      hm_ge hm_5r hM_le hB_mem hfreq_sub hμ_pos
  -- Tail bound: pointwise ‖S_tail n‖ ≤ X^(-1/20)
  have htail_pt : ∀ n : ℤ, ‖S_tail n‖ ≤ (X : ℝ) ^ (-(1 : ℝ) / 20) := by
    intro n
    have htb : ∀ b ∈ B, ‖∑ h ∈ (symRange (b ^ 2 + 1)).filter (fun h => ((b * T : ℕ) : ℤ) < |h|),
        modCoeff r (b ^ 2 + 1) (b / r) h * e (-(h : ℝ) * b * n / ((b ^ 2 + 1 : ℕ) : ℝ))‖ ≤
        C_F / (T : ℝ) ^ (r - 1) := by
      intro b hb
      have hb5 : 5 * r ≤ b := hm_5r.trans (hB_mem hb).1
      refine (((norm_sum_le _ _).trans ?_).trans
        (modCoeff_tail_and_l1 r (by omega) hb5 T hT_pos).1).trans_eq (by rw [hCF_eq])
      exact Finset.sum_le_sum fun h _ => by rw [norm_mul, norm_e, mul_one]
    have hBc : (B.card : ℝ) ≤ M := hB_card
    have hT399 : (X : ℝ) ^ ((399 : ℝ) / 1000) ≤ (T : ℝ) ^ (r - 1) := by
      calc (X : ℝ) ^ ((399 : ℝ) / 1000) = ((X : ℝ) ^ ((1 : ℝ) / 1000)) ^ (399 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ (T : ℝ) ^ (r - 1) := by rw [hr_eq]; exact pow_le_pow_left₀ (by positivity) hT_ge 399
    calc ‖S_tail n‖ ≤ (B.card : ℝ) * (C_F / (T : ℝ) ^ (r - 1)) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum htb).trans (by simp))
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000) * ((X : ℝ) ^ ((1 : ℝ) / 10000) / (X : ℝ) ^ ((399 : ℝ) / 1000)) :=
          mul_le_mul (hBc.trans hM_le) (div_le_div₀ (by positivity) hCF_le (by positivity) hT399)
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 3 + 1 / 2000 + 1 / 10000 - 399 / 1000) := by
          rw [← mul_div_assoc, ← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]
      _ ≤ (X : ℝ) ^ (-(1 : ℝ) / 20) := rpow_mono (by norm_num)

  have htail_sum : ∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_tail n‖ ^ 2 ≤
      3 * 10 ^ 7 * (X : ℝ) / Real.log (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 10) := by
    have hsq : ∀ n ∈ winSupp k X, ‖S_tail n‖ ^ 2 ≤ (X : ℝ) ^ (-(1 : ℝ) / 10) := fun n _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (htail_pt n) 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num)
    calc ∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_tail n‖ ^ 2
        ≤ (∑ n ∈ winSupp k X, winWeight k X n * w n) * (X : ℝ) ^ (-(1 : ℝ) / 10) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hsq n hn) (mul_nonneg (hW.1 n) (hw_nn n))
      _ ≤ _ := by gcongr

  have hmain_sum : ∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_main n‖ ^ 2 ≤
      (4 * 10 ^ 10 * C_L1) * μ * (X : ℝ) / Real.log (X : ℝ) +
      (10 ^ 4 * C_L1 ^ 2 * C_hit) * (X : ℝ) ^ ((1 : ℝ) - 1 / 300) :=
    dyadic_main_second_moment hr_eq hk_eq hXr1 hXpos hXbig hlogX_pos hCL1_pos hCL1_eq hChit1 (hhit X hX_X₀)
      hz_le hm_ge hm_5r hM_le hT_le hT_pos hT_pow hB_mem hB_card hT_def hB_def hfreq_sub
      hlam_le hD_le_X hW.2.2.2 hWw_expand (Finset.sum_nonneg fun n _ => mul_nonneg (hW.1 n) (hw_nn n)) hWw_total rfl hμ_pos
  -- Combine everything to bound #{n ∈ [X, 2X) : SNP n}!
  set snpSet := (Finset.Ico X (2 * X)).filter StrictlyNonPalindromic
  have hchain : (snpSet.card : ℝ) * μ ^ 2 ≤
      2 * (∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_main n‖ ^ 2) +
      2 * (∑ n ∈ winSupp k X, winWeight k X n * w n * ‖S_tail n‖ ^ 2) := by
    have hmap : ∑ n ∈ snpSet, (2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2) ≤
        ∑ m ∈ winSupp k X, winWeight k X m * w m * (2 * ‖S_main m‖ ^ 2 + 2 * ‖S_tail m‖ ^ 2) := by
      have h1 : ∀ n ∈ snpSet, 2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2 =
          winWeight k X (n : ℤ) * w (n : ℤ) * (2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hsnp⟩
        rw [hW.2.1 n hnI, hw_prime n hnI hsnp, one_mul, one_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_image (g := fun n : ℕ => (n : ℤ))
        (f := fun m : ℤ => winWeight k X m * w m * (2 * ‖S_main m‖ ^ 2 + 2 * ‖S_tail m‖ ^ 2))
        (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun m _ _ => mul_nonneg (mul_nonneg (hW.1 m) (hw_nn m)) (by positivity))
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have : n ≤ (k + 3) * X := by rw [hk_eq]; omega
      exact_mod_cast this
    calc (snpSet.card : ℝ) * μ ^ 2 = ∑ _n ∈ snpSet, μ ^ 2 := by simp
      _ ≤ ∑ n ∈ snpSet, (2 * ‖S_main (n : ℤ)‖ ^ 2 + 2 * ‖S_tail (n : ℤ)‖ ^ 2) :=
          Finset.sum_le_sum hsnp_lower
      _ ≤ ∑ m ∈ winSupp k X, winWeight k X m * w m * (2 * ‖S_main m‖ ^ 2 + 2 * ‖S_tail m‖ ^ 2) := hmap
      _ = _ := by
          have : ∀ m ∈ winSupp k X, winWeight k X m * w m * (2 * ‖S_main m‖ ^ 2 + 2 * ‖S_tail m‖ ^ 2) =
              2 * (winWeight k X m * w m * ‖S_main m‖ ^ 2) + 2 * (winWeight k X m * w m * ‖S_tail m‖ ^ 2) :=
            fun _ _ => by ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact dyadic_endgame_arith hXr1 hXpos hXbig hlogX_pos hCL1_pos hChit1 hμ_ge hμ_pos
    (hchain.trans (add_le_add (mul_le_mul_of_nonneg_left hmain_sum zero_le_two)
      (mul_le_mul_of_nonneg_left htail_sum zero_le_two)))

private theorem summable_recip_snp :
    Summable (fun n : {n : ℕ // StrictlyNonPalindromic n} => (1 : ℝ) / ((n : ℕ) : ℝ)) := by
  classical
  obtain ⟨C_main, hCpos, X₁, hX₁, hdyad⟩ := dyadic_snp_card_le
  let g : ℕ → ℝ := fun n => if StrictlyNonPalindromic n then (1 : ℝ) / (n : ℝ) else 0
  suffices hg : Summable g by
    exact (hg.subtype {n : ℕ | StrictlyNonPalindromic n}).congr (fun ⟨n, hn⟩ => if_pos hn)
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n => by simp only [g]; split_ifs <;> positivity
  set k₁ : ℕ := X₁ + 1
  have h2k₁ : ∀ j : ℕ, k₁ ≤ j → X₁ ≤ 2 ^ j := fun j hj => by
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  set C' : ℝ := C_main / (Real.log 2) ^ 2
  have hblock : ∀ j : ℕ, k₁ ≤ j → ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g n ≤ C' * (1 / (j : ℝ) ^ 2) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hcard := hdyad (2 ^ j) (h2k₁ j hj)
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [h2]
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), g n
        = ∑ n ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter StrictlyNonPalindromic, (1 : ℝ) / n := by
          simp only [g, Finset.sum_filter]
      _ ≤ ∑ _n ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter StrictlyNonPalindromic, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
          Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le (by positivity)
            (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1)
      _ = (((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter StrictlyNonPalindromic).card : ℝ) *
            (1 / ((2 ^ j : ℕ) : ℝ)) := by simp
      _ ≤ (C_main * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2) * (1 / ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C' * (1 / (j : ℝ) ^ 2) := by
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          have h2j : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
          have hl : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by push_cast; exact Real.log_pow 2 j
          rw [hl]; simp only [C']; field_simp
  have hsum_inv_sq : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
    simp
  set B₀ : ℝ := (∑ n ∈ Finset.range (2 ^ k₁), g n) + C' * ∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ 2
  refine summable_of_sum_range_le hg_nn (c := B₀) fun N => ?_
  -- Embed range N ⊆ range (2^(k₁ + N))
  have hN_le : N ≤ 2 ^ (k₁ + N) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdecomp : ∀ m : ℕ, ∑ n ∈ Finset.range (2 ^ (k₁ + m)), g n =
      (∑ n ∈ Finset.range (2 ^ k₁), g n) +
        ∑ i ∈ Finset.range m, ∑ n ∈ Finset.Ico (2 ^ (k₁ + i)) (2 ^ (k₁ + i + 1)), g n := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      have hsp : Finset.range (2 ^ (k₁ + (t + 1))) =
          Finset.range (2 ^ (k₁ + t)) ∪ Finset.Ico (2 ^ (k₁ + t)) (2 ^ (k₁ + t + 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : 2 ^ (k₁ + t) ≤ 2 ^ (k₁ + t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h' : k₁ + (t + 1) = k₁ + t + 1 := by omega
        rw [h']; omega
      have hdisj : Disjoint (Finset.range (2 ^ (k₁ + t))) (Finset.Ico (2 ^ (k₁ + t)) (2 ^ (k₁ + t + 1))) :=
        Finset.disjoint_left.mpr fun n h1 h2 => by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hsp, Finset.sum_union hdisj, ih, Finset.sum_range_succ, add_assoc]
  have htail_le : ∑ i ∈ Finset.range N, (1 : ℝ) / ((k₁ + i : ℕ) : ℝ) ^ 2 ≤ ∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ 2 := by
    have himg : ∑ i ∈ Finset.range N, (1 : ℝ) / ((k₁ + i : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ (Finset.range N).image (fun i => k₁ + i), (1 : ℝ) / (j : ℝ) ^ 2 :=
      (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) (fun _ _ _ _ h => by omega)).symm
    rw [himg]
    exact hsum_inv_sq.sum_le_tsum _ (fun _ _ => by positivity)
  calc ∑ n ∈ Finset.range N, g n
      ≤ ∑ n ∈ Finset.range (2 ^ (k₁ + N)), g n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun n _ _ => hg_nn n)
    _ = (∑ n ∈ Finset.range (2 ^ k₁), g n) +
          ∑ i ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ (k₁ + i)) (2 ^ (k₁ + i + 1)), g n := hdecomp N
    _ ≤ (∑ n ∈ Finset.range (2 ^ k₁), g n) +
          C' * ∑ i ∈ Finset.range N, (1 : ℝ) / ((k₁ + i : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact add_le_add_right (Finset.sum_le_sum fun i _ => hblock (k₁ + i) (by omega)) _
    _ ≤ B₀ := add_le_add_right (mul_le_mul_of_nonneg_left htail_le (by positivity)) _

end Mo66013

theorem OMA.solution : type_of% @OMA.S_mo_66013.main :=
  Mo66013.summable_recip_snp
