import OMAReductions.R_arxiv_2208_14359_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 (Non-Convergent Regime of Conjecture C3 via Legendre's Theorem)

Complete proof of `OMA.R_arxiv_2208_14359_R1.H1`: if `a : ℝ` is algebraic over `ℚ` of degree
greater than 2 and `A n / B n → a` is a sequence of rational approximations with `0 < B n`
none of which is a continued-fraction convergent of `a`, then
`|a - A n / B n| * B n ^ 2 * Real.log (B n) → +∞`.

Proof structure:
1. `irrational_of_two_lt_minpoly_natDegree`: an algebraic real whose minimal polynomial over `ℚ`
   has degree greater than 2 is irrational (any rational `q` has minimal polynomial `X - C q`
   of degree 1).
2. `tendsto_den_atTop_of_irrational`: if `a` is irrational, `0 < B n`, and `A n / B n → a`,
   then `B n → ∞` (for every cutoff `M`, the minimum distance from `a` to rationals with
   denominator in `[1, M]` is strictly positive).
3. `exists_convs_eq_div_of_abs_sub_lt`: Legendre's theorem (1798) for unreduced fractions:
   if `0 < q` and `|a - p / q| < 1 / (2 * q ^ 2)`, then reducing `p / q` to lowest terms `r`
   satisfies `r.den ≤ q`, so `Real.exists_convs_eq_rat` yields `k` with
   `(p : ℝ) / (q : ℝ) = (GenContFract.of a).convs k`.
4. Combining (3) with the non-convergent assumption gives `1 / (2 * (B n) ^ 2) ≤ |a - A n / B n|`
   for all `n`, hence `(1 / 2) * Real.log (B n) ≤ |a - A n / B n| * (B n) ^ 2 * Real.log (B n)`.
   By (2), `Real.log (B n) → +∞`, completing the proof.
-/

open Filter

/-- Step 1: Any real number whose minimal polynomial over `ℚ` has degree greater than 2
is irrational. -/
private lemma irrational_of_two_lt_minpoly_natDegree {a : ℝ}
    (hdeg : 2 < (minpoly ℚ a).natDegree) : Irrational a := by
  rintro ⟨q, rfl⟩
  have hmp : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q :=
    minpoly.eq_X_sub_C ℝ q
  rw [hmp, Polynomial.natDegree_X_sub_C] at hdeg
  omega

/-- For an irrational `a` and a positive denominator `q`, the distance from `a` to the nearest
fraction with denominator `q` is strictly positive. -/
private lemma nearest_frac_dist_pos {a : ℝ} (ha : Irrational a) {q : ℕ} (hq : 0 < q) :
    0 < |(q : ℝ) * a - (round ((q : ℝ) * a) : ℝ)| / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine div_pos (abs_pos.mpr (sub_ne_zero.mpr ?_)) hqpos
  intro heq
  apply ha
  refine ⟨(round ((q : ℝ) * a) : ℚ) / (q : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hqpos.ne']
  linarith

/-- For every integer `p` and positive denominator `q`, `|a - p / q|` is at least the distance
from `a` to the nearest integer multiple of `1 / q`. -/
private lemma nearest_frac_dist_le {a : ℝ} (p : ℤ) {q : ℕ} (hq : 0 < q) :
    |(q : ℝ) * a - (round ((q : ℝ) * a) : ℝ)| / (q : ℝ) ≤ |a - (p : ℝ) / (q : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrew : |a - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * a - (p : ℝ)| / (q : ℝ) := by
    have hsub : a - (p : ℝ) / (q : ℝ) = ((q : ℝ) * a - (p : ℝ)) / (q : ℝ) := by
      field_simp [hqpos.ne']
    rw [hsub, abs_div, abs_of_pos hqpos]
  rw [hrew]
  exact div_le_div_of_nonneg_right (round_le ((q : ℝ) * a) p) hqpos.le

/-- Step 2: If `a` is irrational and `A n / B n → a` with positive denominators `B n`,
then `B n → ∞`. -/
private lemma tendsto_den_atTop_of_irrational {a : ℝ} (ha : Irrational a)
    {A : ℕ → ℤ} {B : ℕ → ℕ} (hB : ∀ n, 0 < B n)
    (hlim : Tendsto (OMA.S_arxiv_2208_14359.approximation A B) atTop (nhds a)) :
    Tendsto B atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exact ⟨0, fun n _ => Nat.zero_le (B n)⟩
  · let S : Finset ℕ := Finset.Icc 1 M
    have hSne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hMpos⟩⟩
    let d : ℕ → ℝ := fun q => |(q : ℝ) * a - (round ((q : ℝ) * a) : ℝ)| / (q : ℝ)
    let δ : ℝ := S.inf' hSne d
    have hδpos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro q hq
      exact nearest_frac_dist_pos ha (Finset.mem_Icc.mp hq).1
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim δ hδpos
    refine ⟨N, fun n hn => le_of_not_gt fun hlt => ?_⟩
    have hmem : B n ∈ S := Finset.mem_Icc.mpr ⟨hB n, le_of_lt hlt⟩
    have hge : δ ≤ |a - OMA.S_arxiv_2208_14359.approximation A B n| :=
      (Finset.inf'_le d hmem).trans (nearest_frac_dist_le (A n) (hB n))
    have hlt' : |a - OMA.S_arxiv_2208_14359.approximation A B n| < δ := by
      have hd := hN n hn
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd
    linarith

/-- Step 3 (Legendre's theorem for unreduced fractions): if `0 < q` and
`|a - p / q| < 1 / (2 * q ^ 2)`, then `p / q` is a continued-fraction convergent of `a`. -/
private lemma exists_convs_eq_div_of_abs_sub_lt {a : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : |a - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2)) :
    ∃ k : ℕ, (p : ℝ) / (q : ℝ) = (GenContFract.of a).convs k := by
  let r : ℚ := (p : ℚ) / (q : ℚ)
  have hr_cast : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    dsimp [r]
    push_cast
    rfl
  have hr_divInt : r = Rat.divInt p (q : ℤ) := by
    dsimp [r]
    simpa using Rat.intCast_div_eq_divInt p (q : ℤ)
  have hden_le : r.den ≤ q := by
    have hdvd : (r.den : ℤ) ∣ (q : ℤ) := by
      rw [hr_divInt]
      exact Rat.den_dvd p (q : ℤ)
    have hle : (r.den : ℤ) ≤ (q : ℤ) := Int.le_of_dvd (Int.natCast_pos.mpr hq) hdvd
    exact Int.ofNat_le.mp hle
  have hr_den_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hr_den_le : (r.den : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hden_le
  have hbound : |a - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hr_cast]
    refine h.trans_le ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat hbound
  exact ⟨k, hr_cast ▸ hk.symm⟩

/-- Non-convergent rational approximations satisfy Legendre's lower bound
`1 / (2 * q ^ 2) ≤ |a - p / q|`. -/
private lemma one_div_two_mul_sq_le_of_not_convs {a : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hnc : ¬ ∃ k : ℕ, (p : ℝ) / (q : ℝ) = (GenContFract.of a).convs k) :
    1 / (2 * (q : ℝ) ^ 2) ≤ |a - (p : ℝ) / (q : ℝ)| :=
  le_of_not_gt fun hlt => hnc (exists_convs_eq_div_of_abs_sub_lt hq hlt)

theorem OMA.solution : OMA.R_arxiv_2208_14359_R1.H1 := by
  intro a _halg hdeg A B hB hlim hnc
  have ha : Irrational a := irrational_of_two_lt_minpoly_natDegree hdeg
  have hBtop : Tendsto B atTop atTop := tendsto_den_atTop_of_irrational ha hB hlim
  have hlog : Tendsto (fun n : ℕ => Real.log (B n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hBtop)
  rw [tendsto_atTop_atTop] at hlog ⊢
  intro M
  obtain ⟨N, hN⟩ := hlog (2 * M)
  refine ⟨N, fun n hn => ?_⟩
  have hleg : 1 / (2 * (B n : ℝ) ^ 2) ≤ |a - OMA.S_arxiv_2208_14359.approximation A B n| :=
    one_div_two_mul_sq_le_of_not_convs (hB n) (hnc n)
  have hBpos : (0 : ℝ) < (B n : ℝ) := Nat.cast_pos.mpr (hB n)
  have hBge1 : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hB n
  have hlog_nonneg : 0 ≤ Real.log (B n : ℝ) := Real.log_nonneg hBge1
  have hmul1 : (1 / 2 : ℝ) ≤
      |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 := by
    have hstep := mul_le_mul_of_nonneg_right hleg (sq_nonneg (B n : ℝ))
    have hsimp : 1 / (2 * (B n : ℝ) ^ 2) * (B n : ℝ) ^ 2 = 1 / 2 := by
      field_simp [hBpos.ne']
    rwa [hsimp] at hstep
  have hmul2 : (1 / 2 : ℝ) * Real.log (B n : ℝ) ≤
      |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 * Real.log (B n : ℝ) :=
    mul_le_mul_of_nonneg_right hmul1 hlog_nonneg
  have hlogM : 2 * M ≤ Real.log (B n : ℝ) := hN n hn
  linarith
