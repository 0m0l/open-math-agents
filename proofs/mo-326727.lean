import OMAStatements.S_mo_326727
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-326727`: Palindromic Laurent loops in `SL_2(ℂ)`

We refute the conjectured dichotomy for `d = 2` by constructing an explicit Laurent polynomial loop
`f : Circle → SL_2(ℂ)` of the palindromic form
`f(z) = E_{12}(a(z)) * E_{21}(b(z)) * E_{12}(a(z))`,
where `a(z)` and `b(z)` are odd Laurent polynomials under `z ↦ z⁻¹` (each divisible by
`z - z⁻¹` times a polynomial in `(z + z⁻¹) / 2`):

1. **Identical cancellation of sampled products (`sampledProduct f n = 1`).**
   Since `a(z⁻¹) = -a(z)` and `b(z⁻¹) = -b(z)`, we have `f(z⁻¹) = (f z)⁻¹` for all `z ∈ Circle`
   and `f(1) = f(-1) = 1`. In the descending ordered product
   `P_n = f(ζ^{n-1}) f(ζ^{n-2}) ⋯ f(ζ^1) f(1)` (with `ζ = exp(2πi/n)`), outer pairs
   `f(ζ^{n-k}) = f(ζ^k)⁻¹` cancel from the inside out (with middle factor `f(-1) = 1` when `n`
   is even), yielding `sampledProduct f n = 1` for every `n : ℕ`. Consequently
   `spectralRadius ℂ (sampledProduct f n : Matrix (Fin 2) (Fin 2) ℂ) = 1`, ruling out
   exponential growth `r^n ≤ 1` for any `r > 1`.

2. **No proper closed subgroup contains `Set.range f`.**
   Choosing `a` and `b` via explicit interpolation in `(z + z⁻¹) / 2` at five rational points
   on the unit circle (`i`, `(3+4i)/5`, `(-3+4i)/5`, `(4+3i)/5`, `(-4+3i)/5`), the image
   `Set.range f` contains `E_{12}(1)`, `E_{12}(√2)`, `E_{12}(i)`, `E_{12}(√2 * i)`, and
   `E_{21}(-1)`. For any closed subgroup `H ≤ SL_2(ℂ)` containing `Set.range f`,
   `AddSubgroup.dense_xor_cyclic` and `irrational_sqrt_two` force `E_{12}(t) ∈ H` and
   `E_{12}(t * i) ∈ H` for all `t : ℝ`, hence `E_{12}(w) ∈ H` for all `w : ℂ`. Conjugating by
   `W = E_{12}(1) * E_{21}(-1) * E_{12}(1)` gives `E_{21}(w) ∈ H` for all `w : ℂ`, and
   Gaussian elimination in `SL_2(ℂ)` yields `H = ⊤`.
-/

open scoped ENNReal NNReal

private abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ

private def e12 (w : ℂ) : SL2C :=
  ⟨!![1, w; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private def e21 (w : ℂ) : SL2C :=
  ⟨!![1, 0; w, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma e12_zero : e12 0 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  rfl

private lemma e21_zero : e21 0 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  rfl

private lemma e12_mul (u v : ℂ) : e12 u * e12 v = e12 (u + v) := by
  apply Subtype.ext
  change !![(1 : ℂ), u; 0, 1] * !![(1 : ℂ), v; 0, 1] = !![(1 : ℂ), u + v; 0, 1]
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> ring

private lemma e21_mul (u v : ℂ) : e21 u * e21 v = e21 (u + v) := by
  apply Subtype.ext
  change !![(1 : ℂ), 0; u, 1] * !![(1 : ℂ), 0; v, 1] = !![(1 : ℂ), 0; u + v, 1]
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> ring

private lemma e12_inv (w : ℂ) : (e12 w)⁻¹ = e12 (-w) := by
  symm
  refine eq_inv_of_mul_eq_one_left ?_
  rw [e12_mul, neg_add_cancel, e12_zero]

private lemma e21_inv (w : ℂ) : (e21 w)⁻¹ = e21 (-w) := by
  symm
  refine eq_inv_of_mul_eq_one_left ?_
  rw [e21_mul, neg_add_cancel, e21_zero]

private lemma continuous_e12 : Continuous e12 := by
  refine continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private noncomputable def ev (z : Circle) (p : LaurentPolynomial ℂ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p

private noncomputable def sL : LaurentPolynomial ℂ :=
  LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)

private noncomputable def xL : LaurentPolynomial ℂ :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

private noncomputable def lin (r : ℂ) : LaurentPolynomial ℂ :=
  xL - LaurentPolynomial.C r

private noncomputable def bL : LaurentPolynomial ℂ :=
  LaurentPolynomial.C ((3125 : ℂ) * Complex.I / 1344) * sL *
    lin 0 * lin (3 / 5) * lin (-3 / 5) * lin (4 / 5)

private noncomputable def aL : LaurentPolynomial ℂ :=
  sL * (
    LaurentPolynomial.C (-(625 : ℂ) * Complex.I / 576) *
      lin (-4 / 5) * lin (3 / 5) * lin (-3 / 5) * lin (4 / 5) +
    LaurentPolynomial.C ((3125 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ) / 2016) *
      lin (-4 / 5) * lin 0 * lin (-3 / 5) * lin (4 / 5) +
    LaurentPolynomial.C (-(3125 : ℂ) / 2016) *
      lin (-4 / 5) * lin 0 * lin (3 / 5) * lin (4 / 5) +
    LaurentPolynomial.C ((3125 : ℂ) * (Real.sqrt 2 : ℂ) / 2688) *
      lin (-4 / 5) * lin 0 * lin (3 / 5) * lin (-3 / 5))

private lemma ev_T_one (z : Circle) : ev z (LaurentPolynomial.T 1) = (z : ℂ) := by
  rw [ev, LaurentPolynomial.eval₂_T, zpow_one, Circle.toUnits_apply, Units.val_mk0]

private lemma ev_T_neg_one (z : Circle) : ev z (LaurentPolynomial.T (-1)) = (z : ℂ)⁻¹ := by
  rw [ev, LaurentPolynomial.eval₂_T, zpow_neg_one, ← map_inv, Circle.toUnits_apply,
    Units.val_mk0, Circle.coe_inv]

private lemma ev_sL (z : Circle) : ev z sL = (z : ℂ) - (z : ℂ)⁻¹ := by
  rw [sL, ev, map_sub]
  exact congrArg₂ (· - ·) (ev_T_one z) (ev_T_neg_one z)

private lemma ev_xL (z : Circle) : ev z xL = (1 / 2 : ℂ) * ((z : ℂ) + (z : ℂ)⁻¹) := by
  rw [xL, ev, map_mul, map_add, LaurentPolynomial.eval₂_C, RingHom.id_apply]
  exact congrArg ((1 / 2 : ℂ) * ·) (congrArg₂ (· + ·) (ev_T_one z) (ev_T_neg_one z))

private lemma ev_sL_inv (z : Circle) : ev z⁻¹ sL = -ev z sL := by
  rw [ev_sL, ev_sL, Circle.coe_inv, inv_inv]
  ring

private lemma ev_xL_inv (z : Circle) : ev z⁻¹ xL = ev z xL := by
  rw [ev_xL, ev_xL, Circle.coe_inv, inv_inv]
  ring

private lemma ev_lin (z : Circle) (r : ℂ) : ev z (lin r) = ev z xL - r := by
  rw [lin, ev, map_sub, LaurentPolynomial.eval₂_C, RingHom.id_apply]
  rfl

private lemma ev_add (z : Circle) (p q : LaurentPolynomial ℂ) : ev z (p + q) = ev z p + ev z q :=
  map_add _ p q

private lemma ev_mul (z : Circle) (p q : LaurentPolynomial ℂ) : ev z (p * q) = ev z p * ev z q :=
  map_mul _ p q

private lemma ev_one (z : Circle) : ev z 1 = 1 :=
  map_one _

private lemma ev_C (z : Circle) (c : ℂ) : ev z (LaurentPolynomial.C c) = c := by
  rw [ev, LaurentPolynomial.eval₂_C, RingHom.id_apply]

private lemma ev_bL (z : Circle) :
    ev z bL = ((3125 : ℂ) * Complex.I / 1344) * ev z sL *
      (ev z xL - 0) * (ev z xL - 3 / 5) * (ev z xL - -3 / 5) * (ev z xL - 4 / 5) := by
  simp only [bL, ev_mul, ev_C, ev_lin]

private lemma ev_aL (z : Circle) :
    ev z aL = ev z sL * (
      (-(625 : ℂ) * Complex.I / 576) *
        (ev z xL - -4 / 5) * (ev z xL - 3 / 5) * (ev z xL - -3 / 5) * (ev z xL - 4 / 5) +
      ((3125 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ) / 2016) *
        (ev z xL - -4 / 5) * (ev z xL - 0) * (ev z xL - -3 / 5) * (ev z xL - 4 / 5) +
      (-(3125 : ℂ) / 2016) *
        (ev z xL - -4 / 5) * (ev z xL - 0) * (ev z xL - 3 / 5) * (ev z xL - 4 / 5) +
      ((3125 : ℂ) * (Real.sqrt 2 : ℂ) / 2688) *
        (ev z xL - -4 / 5) * (ev z xL - 0) * (ev z xL - 3 / 5) * (ev z xL - -3 / 5)) := by
  simp only [aL, ev_mul, ev_add, ev_C, ev_lin]

private lemma ev_bL_inv (z : Circle) : ev z⁻¹ bL = -ev z bL := by
  rw [ev_bL, ev_bL, ev_sL_inv, ev_xL_inv]
  ring

private lemma ev_aL_inv (z : Circle) : ev z⁻¹ aL = -ev z aL := by
  rw [ev_aL, ev_aL, ev_sL_inv, ev_xL_inv]
  ring

private noncomputable def counterexample (z : Circle) : SL2C :=
  e12 (ev z aL) * e21 (ev z bL) * e12 (ev z aL)

private lemma counterexample_coe (z : Circle) :
    (counterexample z : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1 + ev z aL * ev z bL, 2 * ev z aL + ev z aL ^ 2 * ev z bL;
         ev z bL, 1 + ev z aL * ev z bL] := by
  change (!![(1 : ℂ), ev z aL; 0, 1] * !![(1 : ℂ), 0; ev z bL, 1]) *
      !![(1 : ℂ), ev z aL; 0, 1] = _
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> ring

private lemma counterexample_laurent (i j : Fin 2) :
    ∃ p : LaurentPolynomial ℂ, ∀ z : Circle,
      counterexample z i j = LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p := by
  fin_cases i <;> fin_cases j
  · refine ⟨1 + aL * bL, fun z => ?_⟩
    change (counterexample z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = ev z (1 + aL * bL)
    rw [counterexample_coe, ev_add, ev_one, ev_mul]
    rfl
  · refine ⟨LaurentPolynomial.C 2 * aL + aL * aL * bL, fun z => ?_⟩
    change (counterexample z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ev z (LaurentPolynomial.C 2 * aL + aL * aL * bL)
    rw [counterexample_coe, ev_add, ev_mul, ev_mul, ev_mul, ev_C]
    change 2 * ev z aL + ev z aL ^ 2 * ev z bL = 2 * ev z aL + ev z aL * ev z aL * ev z bL
    ring
  · refine ⟨bL, fun z => ?_⟩
    change (counterexample z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = ev z bL
    rw [counterexample_coe]
    rfl
  · refine ⟨1 + aL * bL, fun z => ?_⟩
    change (counterexample z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = ev z (1 + aL * bL)
    rw [counterexample_coe, ev_add, ev_one, ev_mul]
    rfl

private lemma counterexample_inv (z : Circle) :
    counterexample z⁻¹ = (counterexample z)⁻¹ := by
  rw [counterexample, counterexample, ev_aL_inv, ev_bL_inv,
    ← e12_inv, ← e21_inv, mul_inv_rev, mul_inv_rev, mul_assoc]

private lemma counterexample_eq_one_of_sL_zero {z : Circle} (hz : ev z sL = 0) :
    counterexample z = 1 := by
  have ha : ev z aL = 0 := by rw [ev_aL, hz]; ring
  have hb : ev z bL = 0 := by rw [ev_bL, hz]; ring
  rw [counterexample, ha, hb, e12_zero, e21_zero, mul_one, mul_one]

private lemma counterexample_one : counterexample 1 = 1 := by
  refine counterexample_eq_one_of_sL_zero ?_
  rw [ev_sL, Circle.coe_one, inv_one, sub_self]

private lemma counterexample_exp_pi : counterexample (Circle.exp Real.pi) = 1 := by
  refine counterexample_eq_one_of_sL_zero ?_
  rw [ev_sL, Circle.coe_exp, Complex.exp_pi_mul_I]
  norm_num

private lemma range'_append_one (a d : ℕ) :
    List.range' a (d + 1) = List.range' a d ++ [a + d] := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [List.range'_succ, ih (a + 1)]
    conv_rhs => rw [List.range'_succ]
    rw [List.cons_append]
    have hidx : a + 1 + d = a + (d + 1) := by omega
    rw [hidx]

private lemma palindromic_range'_prod {G : Type*} [Group G] (u : ℕ → G) (n : ℕ)
    (hinv : ∀ k, 1 ≤ k → k < n → u (n - k) = (u k)⁻¹)
    (hmid : ∀ m, 2 * m = n → u m = 1) :
    ∀ d a : ℕ, 1 ≤ a → 2 * a + d = n + 1 →
      (((List.range' a d).reverse).map u).prod = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha hsum
    match d with
    | 0 => rfl
    | 1 =>
      change u a * 1 = 1
      rw [mul_one]
      exact hmid a (by omega)
    | k + 2 =>
      have hdecomp : List.range' a (k + 2) = a :: (List.range' (a + 1) k ++ [a + 1 + k]) := by
        rw [List.range'_succ, range'_append_one]
      rw [hdecomp, List.reverse_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_append, List.map_cons, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      have hrec : (((List.range' (a + 1) k).reverse).map u).prod = 1 :=
        ih k (by omega) (a + 1) (by omega) (by omega)
      have heq : a + 1 + k = n - a := by omega
      have ha_lt : a < n := by omega
      rw [hrec, mul_one, heq, hinv a ha ha_lt, inv_mul_cancel]

private lemma sampledProduct_eq_one (n : ℕ) :
    OMA.S_mo_326727.sampledProduct counterexample n = 1 := by
  cases n with
  | zero => rfl
  | succ m =>
    let u : ℕ → SL2C := fun k =>
      counterexample (Circle.exp (2 * Real.pi * (k : ℝ) / ((m + 1 : ℕ) : ℝ)))
    have hflat : ∀ (f : ℝ → SL2C) (l : List ℕ),
        List.map f (do let a ← l; pure (a : ℝ)) = l.map (fun k : ℕ => f (k : ℝ)) := by
      intro f l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def,
          List.singleton_append, List.map_cons] at ih ⊢
        rw [ih]
    have hmap : OMA.S_mo_326727.sampledProduct counterexample (m + 1) =
        (((List.range (m + 1)).reverse).map u).prod := by
      dsimp only [OMA.S_mo_326727.sampledProduct, u]
      rw [hflat]
    rw [hmap]
    have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h0 : u 0 = 1 := by
      dsimp only [u]
      rw [Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero]
      exact counterexample_one
    have hinv : ∀ k, 1 ≤ k → k < m + 1 → u (m + 1 - k) = (u k)⁻¹ := by
      intro k _ hk
      dsimp only [u]
      have hsub : ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) :=
        Nat.cast_sub (le_of_lt hk)
      have hang : 2 * Real.pi * ((m + 1 - k : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
          2 * Real.pi + -(2 * Real.pi * (k : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [hsub, mul_sub, sub_div, mul_div_cancel_right₀ _ hpos, sub_eq_add_neg]
      rw [hang, Circle.exp_add, Circle.exp_two_pi, one_mul, Circle.exp_neg, counterexample_inv]
    have hmid : ∀ j, 2 * j = m + 1 → u j = 1 := by
      intro j h2j
      dsimp only [u]
      have hcast : (2 : ℝ) * (j : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2j
      have hang : 2 * Real.pi * (j : ℝ) / ((m + 1 : ℕ) : ℝ) = Real.pi := by
        rw [div_eq_iff hpos, ← hcast]
        ring
      rw [hang]
      exact counterexample_exp_pi
    have hrange : List.range (m + 1) = 0 :: List.range' 1 m := by
      rw [List.range_eq_range', List.range'_succ]
    rw [hrange, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, h0, mul_one]
    exact palindromic_range'_prod u (m + 1) hinv hmid m 1 (le_refl 1) (by omega)

private def mkCircle (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : Circle :=
  ⟨(u : ℂ) + (v : ℂ) * Complex.I, by
    change dist ((u : ℂ) + (v : ℂ) * Complex.I) 0 = 1
    rw [dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have him : ((u : ℂ) + (v : ℂ) * Complex.I).im = v := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [hre, him, h, Real.sqrt_one]⟩

private lemma mkCircle_inv (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    ((mkCircle u v h : Circle) : ℂ)⁻¹ = (u : ℂ) - (v : ℂ) * Complex.I := by
  refine inv_eq_of_mul_eq_one_right ?_
  change ((u : ℂ) + (v : ℂ) * Complex.I) * ((u : ℂ) - (v : ℂ) * Complex.I) = 1
  have hc : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast h
  linear_combination hc - (v : ℂ) ^ 2 * Complex.I_sq

private lemma ev_sL_mkCircle (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    ev (mkCircle u v h) sL = 2 * (v : ℂ) * Complex.I := by
  rw [ev_sL, mkCircle_inv]
  change ((u : ℂ) + (v : ℂ) * Complex.I) - ((u : ℂ) - (v : ℂ) * Complex.I) = _
  ring

private lemma ev_xL_mkCircle (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    ev (mkCircle u v h) xL = (u : ℂ) := by
  rw [ev_xL, mkCircle_inv]
  change (1 / 2 : ℂ) * (((u : ℂ) + (v : ℂ) * Complex.I) + ((u : ℂ) - (v : ℂ) * Complex.I)) = _
  ring

private lemma counterexample_at_b_zero {z : Circle} (hb : ev z bL = 0) {w : ℂ}
    (ha : 2 * ev z aL = w) : counterexample z = e12 w := by
  rw [counterexample, hb, e21_zero, mul_one, e12_mul, ← two_mul, ha]

private lemma e12_one_mem_range : e12 1 ∈ Set.range counterexample := by
  refine ⟨mkCircle 0 1 (by norm_num), counterexample_at_b_zero ?_ ?_⟩
  · rw [ev_bL, ev_xL_mkCircle]
    push_cast
    ring
  · rw [ev_aL, ev_sL_mkCircle, ev_xL_mkCircle]
    push_cast
    linear_combination -Complex.I_sq

private lemma e12_sqrt_two_mem_range :
    e12 (Real.sqrt 2 : ℂ) ∈ Set.range counterexample := by
  refine ⟨mkCircle (3 / 5) (4 / 5) (by norm_num), counterexample_at_b_zero ?_ ?_⟩
  · rw [ev_bL, ev_xL_mkCircle]
    push_cast
    ring
  · rw [ev_aL, ev_sL_mkCircle, ev_xL_mkCircle]
    push_cast
    linear_combination -(Real.sqrt 2 : ℂ) * Complex.I_sq

private lemma e12_I_mem_range : e12 Complex.I ∈ Set.range counterexample := by
  refine ⟨mkCircle (-3 / 5) (4 / 5) (by norm_num), counterexample_at_b_zero ?_ ?_⟩
  · rw [ev_bL, ev_xL_mkCircle]
    push_cast
    ring
  · rw [ev_aL, ev_sL_mkCircle, ev_xL_mkCircle]
    push_cast
    ring

private lemma e12_sqrt_two_I_mem_range :
    e12 ((Real.sqrt 2 : ℂ) * Complex.I) ∈ Set.range counterexample := by
  refine ⟨mkCircle (4 / 5) (3 / 5) (by norm_num), counterexample_at_b_zero ?_ ?_⟩
  · rw [ev_bL, ev_xL_mkCircle]
    push_cast
    ring
  · rw [ev_aL, ev_sL_mkCircle, ev_xL_mkCircle]
    push_cast
    ring

private lemma e21_neg_one_mem_range : e21 (-1) ∈ Set.range counterexample := by
  refine ⟨mkCircle (-4 / 5) (3 / 5) (by norm_num), ?_⟩
  have ha : ev (mkCircle (-4 / 5) (3 / 5) (by norm_num)) aL = 0 := by
    rw [ev_aL, ev_xL_mkCircle]
    push_cast
    ring
  have hb : ev (mkCircle (-4 / 5) (3 / 5) (by norm_num)) bL = -1 := by
    rw [ev_bL, ev_sL_mkCircle, ev_xL_mkCircle]
    push_cast
    linear_combination Complex.I_sq
  rw [counterexample, ha, hb, e12_zero, one_mul, mul_one]

private lemma mem_e12_real_mul {H : Subgroup SL2C} (hclosed : IsClosed (H : Set SL2C))
    (u : ℂ) (h1 : e12 u ∈ H) (h2 : e12 ((Real.sqrt 2 : ℂ) * u) ∈ H) :
    ∀ t : ℝ, e12 ((t : ℂ) * u) ∈ H := by
  let G : AddSubgroup ℝ :=
    { carrier := {t : ℝ | e12 ((t : ℂ) * u) ∈ H}
      add_mem' := fun {t₁ t₂} ht₁ ht₂ => by
        show e12 (((t₁ + t₂ : ℝ) : ℂ) * u) ∈ H
        rw [Complex.ofReal_add, add_mul, ← e12_mul]
        exact H.mul_mem ht₁ ht₂
      zero_mem' := by
        show e12 (((0 : ℝ) : ℂ) * u) ∈ H
        rw [Complex.ofReal_zero, zero_mul, e12_zero]
        exact H.one_mem
      neg_mem' := fun {t} ht => by
        show e12 (((-t : ℝ) : ℂ) * u) ∈ H
        rw [Complex.ofReal_neg, neg_mul, ← e12_inv]
        exact H.inv_mem ht }
  have hG_closed : IsClosed (G : Set ℝ) :=
    hclosed.preimage (continuous_e12.comp (Complex.continuous_ofReal.mul continuous_const))
  have h1G : (1 : ℝ) ∈ G := by
    show e12 (((1 : ℝ) : ℂ) * u) ∈ H
    rw [Complex.ofReal_one, one_mul]
    exact h1
  have h2G : Real.sqrt 2 ∈ G := h2
  rcases AddSubgroup.dense_xor_cyclic G with ⟨hdense, _⟩ | ⟨⟨a, ha⟩, _⟩
  · intro t
    have hcl : (G : Set ℝ) = Set.univ := by
      rw [← hG_closed.closure_eq]
      exact hdense.closure_eq
    have ht : t ∈ (G : Set ℝ) := by
      rw [hcl]
      trivial
    exact ht
  · have h1m : (1 : ℝ) ∈ AddSubgroup.zmultiples a := ha ▸ h1G
    have h2m : Real.sqrt 2 ∈ AddSubgroup.zmultiples a := ha ▸ h2G
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1m
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h2m
    rw [zsmul_eq_mul] at hm hk
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul] at hm
      norm_num at hm
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hrat : Real.sqrt 2 = (k : ℝ) / (m : ℝ) := by
      rw [eq_div_iff hmR, ← hk, mul_assoc, mul_comm a, hm, mul_one]
    exact False.elim ((irrational_iff_ne_rational (Real.sqrt 2)).mp irrational_sqrt_two k m hm0 hrat)

private lemma mem_e12_all {H : Subgroup SL2C} (hclosed : IsClosed (H : Set SL2C))
    (hrange : Set.range counterexample ⊆ (H : Set SL2C)) :
    ∀ w : ℂ, e12 w ∈ H := by
  have hre : ∀ t : ℝ, e12 ((t : ℂ) * 1) ∈ H :=
    mem_e12_real_mul hclosed 1 (hrange e12_one_mem_range) (by
      rw [mul_one]
      exact hrange e12_sqrt_two_mem_range)
  have him : ∀ t : ℝ, e12 ((t : ℂ) * Complex.I) ∈ H :=
    mem_e12_real_mul hclosed Complex.I (hrange e12_I_mem_range) (hrange e12_sqrt_two_I_mem_range)
  intro w
  have hw : w = (w.re : ℂ) * 1 + (w.im : ℂ) * Complex.I := by
    rw [mul_one]
    exact (Complex.re_add_im w).symm
  rw [hw, ← e12_mul]
  exact H.mul_mem (hre w.re) (him w.im)

private lemma mem_e21_all {H : Subgroup SL2C} (he12 : ∀ w : ℂ, e12 w ∈ H)
    (he21 : e21 (-1) ∈ H) : ∀ w : ℂ, e21 w ∈ H := by
  let W : SL2C := e12 1 * e21 (-1) * e12 1
  have hW : W ∈ H := H.mul_mem (H.mul_mem (he12 1) he21) (he12 1)
  have hW_inv : W⁻¹ = e12 (-1) * e21 1 * e12 (-1) := by
    dsimp only [W]
    rw [mul_inv_rev, mul_inv_rev, e12_inv, e21_inv, neg_neg, mul_assoc]
  intro w
  have hconj : W * e12 (-w) * W⁻¹ = e21 w := by
    rw [hW_inv]
    apply Subtype.ext
    change (((!![(1 : ℂ), 1; 0, 1] * !![(1 : ℂ), 0; -1, 1]) * !![(1 : ℂ), 1; 0, 1]) *
        !![(1 : ℂ), -w; 0, 1]) *
      ((!![(1 : ℂ), -1; 0, 1] * !![(1 : ℂ), 0; 1, 1]) * !![(1 : ℂ), -1; 0, 1]) =
      !![(1 : ℂ), 0; w, 1]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  rw [← hconj]
  exact H.mul_mem (H.mul_mem hW (he12 (-w))) (H.inv_mem hW)

private lemma mem_of_top_left_ne_zero {H : Subgroup SL2C}
    (he12 : ∀ w : ℂ, e12 w ∈ H) (he21 : ∀ w : ℂ, e21 w ∈ H)
    (A : SL2C) (ha : A 0 0 ≠ 0) : A ∈ H := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hdet : a * d - b * c = 1 := by
    have h := A.prop
    rw [Matrix.det_fin_two] at h
    exact h
  let W₁ : SL2C := e12 a * e21 (-a⁻¹) * e12 a
  let W₂ : SL2C := e12 (-1) * e21 1 * e12 (-1)
  let D : SL2C := W₁ * W₂
  have hD : D ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (he12 a) (he21 (-a⁻¹))) (he12 a))
      (H.mul_mem (H.mul_mem (he12 (-1)) (he21 1)) (he12 (-1)))
  have hW₁ : (W₁ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, a; -a⁻¹, 0] := by
    change (!![(1 : ℂ), a; 0, 1] * !![(1 : ℂ), 0; -a⁻¹, 1]) * !![(1 : ℂ), a; 0, 1] =
      !![0, a; -a⁻¹, 0]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · linear_combination -mul_inv_cancel₀ ha
    · linear_combination -a * mul_inv_cancel₀ ha
    · ring
    · linear_combination -inv_mul_cancel₀ ha
  have hW₂ : (W₂ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := by
    change (!![(1 : ℂ), -1; 0, 1] * !![(1 : ℂ), 0; 1, 1]) * !![(1 : ℂ), -1; 0, 1] =
      !![0, -1; 1, 0]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  have hD_coe : (D : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, a⁻¹] := by
    change (W₁ : Matrix (Fin 2) (Fin 2) ℂ) * (W₂ : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, a⁻¹]
    rw [hW₁, hW₂, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;> ring
  have hfact : e21 (c / a) * D * e12 (b / a) = A := by
    apply Subtype.ext
    change (!![(1 : ℂ), 0; c / a, 1] * (D : Matrix (Fin 2) (Fin 2) ℂ)) *
        !![(1 : ℂ), b / a; 0, 1] = (A : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hD_coe, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp
    · change (1 * a + 0 * 0) * 1 + (1 * 0 + 0 * a⁻¹) * 0 = a
      ring
    · change (1 * a + 0 * 0) * (b / a) + (1 * 0 + 0 * a⁻¹) * 1 = b
      have h1 : (1 * a + 0 * 0) * (b / a) + (1 * 0 + 0 * a⁻¹) * 1 = a * (b / a) := by ring
      rw [h1, mul_div_cancel₀ b ha]
    · change (c / a * a + 1 * 0) * 1 + (c / a * 0 + 1 * a⁻¹) * 0 = c
      have h1 : (c / a * a + 1 * 0) * 1 + (c / a * 0 + 1 * a⁻¹) * 0 = c / a * a := by ring
      rw [h1, div_mul_cancel₀ c ha]
    · change (c / a * a + 1 * 0) * (b / a) + (c / a * 0 + 1 * a⁻¹) * 1 = d
      have h1 : (c / a * a + 1 * 0) * (b / a) + (c / a * 0 + 1 * a⁻¹) * 1 =
          (c / a * a) * (b / a) + 1 / a := by
        rw [one_div]
        ring
      rw [h1, div_mul_cancel₀ c ha, ← mul_div_assoc, ← add_div, div_eq_iff ha]
      linear_combination -hdet
  rw [← hfact]
  exact H.mul_mem (H.mul_mem (he21 (c / a)) hD) (he12 (b / a))

private lemma subgroup_eq_top {H : Subgroup SL2C} (hclosed : IsClosed (H : Set SL2C))
    (hrange : Set.range counterexample ⊆ (H : Set SL2C)) : H = ⊤ := by
  have he12 : ∀ w : ℂ, e12 w ∈ H := mem_e12_all hclosed hrange
  have he21 : ∀ w : ℂ, e21 w ∈ H := mem_e21_all he12 (hrange e21_neg_one_mem_range)
  rw [eq_top_iff]
  intro A _
  by_cases ha : A 0 0 ≠ 0
  · exact mem_of_top_left_ne_zero he12 he21 A ha
  · push Not at ha
    have hc : A 1 0 ≠ 0 := by
      intro hc0
      have hdet := A.prop
      rw [Matrix.det_fin_two] at hdet
      change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hdet
      rw [ha, hc0] at hdet
      norm_num at hdet
    have h10 : (e12 1 * A) 0 0 ≠ 0 := by
      have heq : (e12 1 * A) 0 0 = A 0 0 + A 1 0 := by
        change (!![(1 : ℂ), 1; 0, 1] * (A : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = A 0 0 + A 1 0
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        dsimp
        ring
      rw [heq, ha, zero_add]
      exact hc
    have hprod : e12 1 * A ∈ H := mem_of_top_left_ne_zero he12 he21 (e12 1 * A) h10
    have hA : A = e12 (-1) * (e12 1 * A) := by
      rw [← mul_assoc, e12_mul, neg_add_cancel, e12_zero, one_mul]
    rw [hA]
    exact H.mul_mem (he12 (-1)) hprod

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326727.main) := by
  intro hmain
  rcases hmain 2 (by norm_num) counterexample counterexample_laurent with
    ⟨r, hr, hgrow⟩ | ⟨H, hH_ne, hH_closed, hH_range⟩
  · rw [Filter.eventually_atTop] at hgrow
    obtain ⟨N, hN⟩ := hgrow
    let n := max N 1
    have hle := hN n (le_max_left N 1)
    rw [sampledProduct_eq_one, Matrix.SpecialLinearGroup.coe_one, spectrum.spectralRadius_one] at hle
    have h1_lt : (1 : ℝ≥0) < r ^ n := one_lt_pow₀ hr (by omega)
    have hgt : (1 : ℝ≥0∞) < (r : ℝ≥0∞) ^ n := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.one_lt_coe_iff.mpr h1_lt
    exact not_lt_of_ge hle hgt
  · exact hH_ne (subgroup_eq_top hH_closed hH_range)
