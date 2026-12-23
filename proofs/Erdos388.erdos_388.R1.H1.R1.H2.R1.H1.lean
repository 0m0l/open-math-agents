import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1_H2_R1

-- Step Erdos388.erdos_388.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ d : ℕ, 3 ≤ d → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d), (x + i)) + 1 = z^2}.Finite

namespace OMAErdos388Aux

open Polynomial

/-- The polynomial `(X + 1) (X + 2) ⋯ (X + n) + 1` with rational coefficients. -/
noncomputable def F (n : ℕ) : ℚ[X] := (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))) + 1

/-- `F n` is monic of degree `n` when `n` is positive. -/
lemma F_monic_aux1 (n : ℕ) : (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))).Monic :=
  monic_prod_of_monic (Finset.Icc 1 n) (fun i : ℕ => (X + C (i : ℚ)))
    (fun i _ => monic_X_add_C (i : ℚ))

lemma F_monic_aux2 (n : ℕ) : (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))).natDegree = n := by
  have h1 : (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))).natDegree
      = ∑ i ∈ Finset.Icc 1 n, (X + C ((i : ℕ) : ℚ)).natDegree :=
    natDegree_prod_of_monic (Finset.Icc 1 n) (fun i : ℕ => (X + C (i : ℚ)))
      (fun i _ => monic_X_add_C (i : ℚ))
  have h2 : ∑ i ∈ Finset.Icc 1 n, (X + C ((i : ℕ) : ℚ)).natDegree
      = ∑ i ∈ Finset.Icc 1 n, (1 : ℕ) :=
    Finset.sum_congr rfl (fun i _ => natDegree_X_add_C ((i : ℕ) : ℚ))
  have h3 : ∑ i ∈ Finset.Icc 1 n, (1 : ℕ) = n + 1 - 1 := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  have h4 : (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))).natDegree = n + 1 - 1 :=
    h1.trans (h2.trans h3)
  omega

lemma F_monic (n : ℕ) (hn : 0 < n) : (F n).Monic ∧ (F n).natDegree = n := by
  have hP := F_monic_aux1 n
  have hd := F_monic_aux2 n
  have hlt : (1 : ℚ[X]).natDegree
      < (∏ i ∈ Finset.Icc 1 n, (X + C (i : ℚ))).natDegree := by
    rw [hd, natDegree_one]
    exact hn
  unfold F
  exact ⟨hP.add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

/-- The value of `F n` at a rational point. -/
lemma F_eval (n : ℕ) (x : ℚ) :
    (F n).eval x = (∏ i ∈ Finset.Icc 1 n, (x + (i : ℚ))) + 1 := by
  unfold F
  simp only [eval_add, eval_one, eval_prod, eval_X, eval_C]

/-- For `d ≥ 3` the value of `F (2 d)` at `-3/2` is negative, so `F (2 d)` is not a square. -/
lemma F_neg_aux1 (Q a b : ℚ) (hQ : Q ≤ -945 / 64) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Q * a * b ≤ -945 / 64 := by
  have h1 : 0 ≤ (a - 1) * (b - 1) := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have h2 : 0 ≤ a * b - 1 := by nlinarith
  have h3 : 0 ≤ -Q := by linarith
  have h4 : 0 ≤ -Q * (a * b - 1) := mul_nonneg h3 h2
  nlinarith

lemma F_neg_aux2 :
    ∏ i ∈ Finset.Icc (1 : ℕ) 6, ((-3 / 2 : ℚ) + (i : ℚ)) = -945 / 64 := by
  norm_num [Finset.prod_Icc_succ_top]

lemma F_neg_aux3 (e : ℕ) :
    ∏ i ∈ Finset.Icc 1 (2 * (e + 3)), ((-3 / 2 : ℚ) + (i : ℚ)) ≤ -945 / 64 := by
  induction e with
  | zero =>
    have h6 : 2 * (0 + 3) = 6 := by norm_num
    rw [h6]
    exact le_of_eq F_neg_aux2
  | succ e ih =>
    have h2 : 2 * (e + 1 + 3) = 2 * (e + 3) + 1 + 1 := by omega
    rw [h2, Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have he : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg e
    refine F_neg_aux1 _ _ _ ih ?_ ?_
    · push_cast
      linarith
    · push_cast
      linarith

lemma F_neg (d : ℕ) (hd : 3 ≤ d) : (F (2 * d)).eval (-3 / 2 : ℚ) < 0 := by
  obtain ⟨e, he⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
  subst he
  rw [F_eval]
  have h := F_neg_aux3 e
  linarith

/-- Polynomial square root: a monic polynomial of degree `2 d` differs from the square of a monic
polynomial of degree `d` by a polynomial with no coefficient in degree `d` or above. -/
lemma sqrt_poly_aux1 (d : ℕ) (f : ℚ[X]) (hf : f.Monic) (hdeg : f.natDegree = 2 * d) :
    ∀ j m : ℕ, m + j = 2 * d → j ≤ d →
      ∃ g : ℚ[X], g.Monic ∧ g.natDegree = d ∧ ∀ k, m ≤ k → (f - g ^ 2).coeff k = 0 := by
  intro j
  induction j with
  | zero =>
    intro m hm _
    refine ⟨X ^ d, monic_X_pow d, natDegree_X_pow d, ?_⟩
    intro k hk
    have h1 : ((X : ℚ[X]) ^ d) ^ 2 = X ^ (2 * d) := by
      rw [← pow_mul, Nat.mul_comm d 2]
    rw [h1, coeff_sub, coeff_X_pow]
    rcases Nat.eq_or_lt_of_le hk with h2 | h2
    · have h3 : k = 2 * d := by omega
      have h4 : f.coeff k = 1 := by
        rw [h3, ← hdeg]
        exact hf.coeff_natDegree
      rw [h4, if_pos h3, sub_self]
    · have h3 : ¬ k = 2 * d := by omega
      have h4 : f.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h4, if_neg h3, sub_zero]
  | succ j ih =>
    intro m hm hj
    obtain ⟨g, hg, hgd, hk⟩ := ih (m + 1) (by omega) (by omega)
    obtain ⟨e, he⟩ : ∃ e, m = d + e := ⟨m - d, by omega⟩
    have hed : e < d := by omega
    obtain ⟨r, hr⟩ : ∃ r : ℚ[X], r = f - g ^ 2 := ⟨f - g ^ 2, rfl⟩
    rw [← hr] at hk
    obtain ⟨a, ha⟩ : ∃ a : ℚ, r.coeff m = 2 * a := ⟨r.coeff m / 2, by ring⟩
    have hq : (C a * X ^ e : ℚ[X]).natDegree < g.natDegree :=
      lt_of_le_of_lt (natDegree_C_mul_X_pow_le a e) (by omega)
    refine ⟨g + C a * X ^ e, hg.add_of_left (degree_lt_degree hq), ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt hq, hgd]
    · intro k hmk
      have halg : f - (g + C a * X ^ e) ^ 2
          = r - (C a * (X ^ e * g) + C a * (X ^ e * g)) - C a * (C a * X ^ (e + e)) := by
        rw [hr]
        ring
      rw [halg]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul' ]
      rcases Nat.eq_or_lt_of_le hmk with h2 | h2
      · have h3 : e ≤ k := by omega
        have h4 : ¬ k = e + e := by omega
        have h5 : k - e = g.natDegree := by omega
        have h6 : g.coeff (k - e) = 1 := by
          rw [h5]
          exact hg.coeff_natDegree
        rw [if_pos h3, if_neg h4, h6, ← h2, ha]
        ring
      · have h3 : e ≤ k := by omega
        have h4 : ¬ k = e + e := by omega
        have h6 : g.coeff (k - e) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [if_pos h3, if_neg h4, h6, hk k (by omega)]
        ring

lemma sqrt_poly (d : ℕ) (f : ℚ[X]) (hf : f.Monic) (hdeg : f.natDegree = 2 * d) :
    ∃ g : ℚ[X], g.Monic ∧ g.natDegree = d ∧ ∀ k, d ≤ k → (f - g ^ 2).coeff k = 0 := by
  exact sqrt_poly_aux1 d f hf hdeg d d (by omega) (le_refl d)

/-- A common denominator for the values of a rational polynomial at natural numbers. -/
lemma denom (g : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : ℕ, ∃ m : ℤ, (D : ℚ) * g.eval (x : ℚ) = (m : ℚ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D1, hD1, h1⟩ := hp
    obtain ⟨D2, hD2, h2⟩ := hq
    refine ⟨D1 * D2, Nat.mul_pos hD1 hD2, fun x => ?_⟩
    obtain ⟨m1, hm1⟩ := h1 x
    obtain ⟨m2, hm2⟩ := h2 x
    refine ⟨(D2 : ℤ) * m1 + (D1 : ℤ) * m2, ?_⟩
    rw [Polynomial.eval_add]
    push_cast
    linear_combination (D2 : ℚ) * hm1 + (D1 : ℚ) * hm2
  | monomial n a =>
    refine ⟨a.den, Rat.den_pos a, fun x => ⟨a.num * (x : ℤ) ^ n, ?_⟩⟩
    rw [Polynomial.eval_monomial]
    have h := Rat.den_mul_eq_num a
    push_cast
    linear_combination ((x : ℚ) ^ n) * h

/-- For large `x` the monic polynomial `g` of degree `d ≥ 1` dominates `D` times the nonzero
polynomial `r` of smaller degree, and `r` does not vanish. -/
lemma eventually_bounds (d : ℕ) (hd : 1 ≤ d) (g r : ℚ[X]) (D : ℕ) (hg : g.Monic)
    (hgd : g.natDegree = d) (hr : r ≠ 0) (hcoef : ∀ k, d ≤ k → r.coeff k = 0) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      0 < g.eval (x : ℚ) ∧ r.eval (x : ℚ) ≠ 0 ∧ (D : ℚ) * |r.eval (x : ℚ)| < g.eval (x : ℚ) := by
  have hlt : r.degree < g.degree := by
    rw [Polynomial.degree_eq_natDegree hg.ne_zero, hgd]
    exact (Polynomial.degree_lt_iff_coeff_zero r d).mpr hcoef
  have hnat : 0 < g.natDegree := by omega
  have hpos : 0 < g.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hnat
  have hlead : (0 : ℚ) ≤ g.leadingCoeff := by
    rw [hg.leadingCoeff]
    exact zero_le_one
  have t1 : Filter.Tendsto (fun y : ℚ => Polynomial.eval y g) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg g hpos hlead
  have t2 : Filter.Tendsto (fun y : ℚ => Polynomial.eval y r / Polynomial.eval y g)
      Filter.atTop (nhds 0) :=
    Polynomial.div_tendsto_atTop_zero_of_degree_lt r g hlt
  have e1 : ∀ᶠ y : ℚ in Filter.atTop, 0 < Polynomial.eval y g :=
    t1.eventually (Filter.eventually_gt_atTop 0)
  have e2 : ∀ᶠ y : ℚ in Filter.atTop, ¬ r.IsRoot y :=
    Polynomial.eventually_atTop_not_isRoot r hr
  have hD1 : (0 : ℚ) < (D : ℚ) + 1 := by positivity
  have heps : (0 : ℚ) < 1 / ((D : ℚ) + 1) := by positivity
  have hneg : -(1 / ((D : ℚ) + 1)) < 0 := by linarith
  have e3 : ∀ᶠ y : ℚ in Filter.atTop,
      |Polynomial.eval y r / Polynomial.eval y g| < 1 / ((D : ℚ) + 1) := by
    have h3 := tendsto_order.1 t2
    have ha := h3.1 (-(1 / ((D : ℚ) + 1))) hneg
    have hb := h3.2 (1 / ((D : ℚ) + 1)) heps
    filter_upwards [ha, hb] with y hya hyb
    exact abs_lt.mpr ⟨hya, hyb⟩
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨Nat.ceil a, fun x hx => ?_⟩
  have hcast : ((Nat.ceil a : ℕ) : ℚ) ≤ (x : ℚ) := Nat.cast_le.mpr hx
  have hax : a ≤ (x : ℚ) := le_trans (Nat.le_ceil a) hcast
  obtain ⟨h1, h2, h3⟩ := ha (x : ℚ) hax
  refine ⟨h1, ?_, ?_⟩
  · intro h0
    exact h2 h0
  · rw [abs_div, abs_of_pos h1, div_lt_div_iff₀ h1 hD1] at h3
    nlinarith [abs_nonneg (Polynomial.eval (x : ℚ) r)]

/-- The arithmetic heart of Runge's method: `z ^ 2 = gx ^ 2 + rx` is impossible when `D * gx` is
an integer, `rx` is not zero and `D * |rx| < gx`. -/
lemma core (D : ℕ) (hD : 0 < D) (z : ℕ) (m : ℤ) (gx rx : ℚ) (hg : 0 < gx) (hr : rx ≠ 0)
    (hlt : (D : ℚ) * |rx| < gx) (hm : (D : ℚ) * gx = (m : ℚ)) (hz : (z : ℚ) ^ 2 = gx ^ 2 + rx) :
    False := by
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hzq : (0 : ℚ) ≤ (z : ℚ) := Nat.cast_nonneg z
  have hpos : (0 : ℚ) < (z : ℚ) + gx := by linarith
  have hrx : rx = ((z : ℚ) - gx) * ((z : ℚ) + gx) := by
    linear_combination (-1 : ℚ) * hz
  have ht : (z : ℚ) - gx ≠ 0 := by
    intro h0
    apply hr
    rw [hrx, h0, zero_mul]
  have hn : (D : ℚ) * ((z : ℚ) - gx) = (((D : ℤ) * (z : ℤ) - m : ℤ) : ℚ) := by
    push_cast
    linear_combination (-1 : ℚ) * hm
  have hn0 : (D : ℤ) * (z : ℤ) - m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hn
    exact (mul_ne_zero (ne_of_gt hDq) ht) hn
  have h1z : (1 : ℤ) ≤ |(D : ℤ) * (z : ℤ) - m| := Int.one_le_abs hn0
  have h1q : (1 : ℚ) ≤ |(((D : ℤ) * (z : ℤ) - m : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1z
  have h1 : (1 : ℚ) ≤ (D : ℚ) * |(z : ℚ) - gx| := by
    rw [← hn, abs_mul, abs_of_pos hDq] at h1q
    exact h1q
  have habs : |rx| = |(z : ℚ) - gx| * ((z : ℚ) + gx) := by
    rw [hrx, abs_mul, abs_of_pos hpos]
  have hprod : 1 * ((z : ℚ) + gx) ≤ (D : ℚ) * |(z : ℚ) - gx| * ((z : ℚ) + gx) :=
    mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
  rw [habs] at hlt
  nlinarith [hprod, hzq]

/-- The step itself, for one `d`. -/
theorem main_aux (d : ℕ) (hd : 3 ≤ d) :
    {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2 * d), (x + i)) + 1 = z ^ 2}.Finite := by
  obtain ⟨hmon, hdeg⟩ := F_monic (2 * d) (by omega)
  obtain ⟨g, hgm, hgd, hcoef⟩ := sqrt_poly d (F (2 * d)) hmon hdeg
  have hr : F (2 * d) - g ^ 2 ≠ 0 := by
    intro h0
    have h1 : (F (2 * d)).eval (-3 / 2 : ℚ) = (g.eval (-3 / 2 : ℚ)) ^ 2 := by
      have h := congrArg (Polynomial.eval (-3 / 2 : ℚ)) (sub_eq_zero.mp h0)
      simpa using h
    have h2 := F_neg d hd
    rw [h1] at h2
    exact absurd h2 (not_lt.mpr (sq_nonneg _))
  obtain ⟨D, hD, hint⟩ := denom g
  obtain ⟨N, hN⟩ := eventually_bounds d (by omega) g (F (2 * d) - g ^ 2) D hgm hgd hr hcoef
  apply Set.Finite.subset (Set.finite_Iio N)
  rintro x ⟨z, hz⟩
  simp only [Set.mem_Iio]
  by_contra hx
  obtain ⟨hg0, hr0, hlt⟩ := hN x (not_lt.mp hx)
  obtain ⟨m, hm⟩ := hint x
  refine core D hD z m (g.eval (x : ℚ)) ((F (2 * d) - g ^ 2).eval (x : ℚ)) hg0 hr0 hlt hm ?_
  have hF := F_eval (2 * d) (x : ℚ)
  have hzq : ((z : ℚ)) ^ 2 = (∏ i ∈ Finset.Icc 1 (2 * d), ((x : ℚ) + (i : ℚ))) + 1 := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hz
    push_cast at h
    exact h.symm
  simp only [Polynomial.eval_sub, Polynomial.eval_pow]
  rw [hF, ← hzq]
  ring

end OMAErdos388Aux

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1.H1 :=
  fun d hd => OMAErdos388Aux.main_aux d hd
