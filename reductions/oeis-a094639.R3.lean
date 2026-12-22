import OMAStatements.S_oeis_a094639

/-!
# Reduction R3 for OEIS A094639: irreducibility of squared Catalan polynomials

Unconditionally proves:
1. `catalanSqPoly n` has degree `n` and is nonzero/non-unit for `n > 0`.
2. Catalan strict log-convexity `C_{r+1}^2 < C_r * C_{r+2}` for all `r : ℕ`.
3. Strict positivity `(catalanSqPoly (2 * m)).eval x > 0` for all `m : ℕ` and all `x : ℚ`,
   eliminating all rational roots and linear factors over `ℚ` for every even `n`
   (and proving `n = 1` and `n = 2` irreducible unconditionally).

Splits the remaining cases of `OMA.S_oeis_a094639.main` into two independent hypotheses:
- `H1`: `catalanSqPoly (2 * m + 1)` has no rational root for all `m ≥ 1` (odd `n ≥ 3`).
- `H2`: `catalanSqPoly n` admits no factorization `f * g` in `ℚ[X]` with
  `2 ≤ f.natDegree` and `2 ≤ g.natDegree` for all `n ≥ 4`.
-/

namespace OMA.R_oeis_a094639_R3

open Polynomial OMA.S_oeis_a094639

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  by_contra h
  have h0 : catalan n = 0 := Nat.eq_zero_of_not_pos h
  have hc := succ_mul_catalan_eq_centralBinom n
  rw [h0, mul_zero] at hc
  exact (Nat.centralBinom_pos n).ne hc

private lemma catalan_succ_mul (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := succ_mul_catalan_eq_centralBinom k
  have hcb := Nat.succ_mul_centralBinom_succ k
  have hmul : (k + 1) * ((k + 2) * catalan (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc
      (k + 1) * ((k + 2) * catalan (k + 1))
          = (k + 1) * Nat.centralBinom (k + 1) := by rw [h1]
      _ = 2 * (2 * k + 1) * Nat.centralBinom k := hcb
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [← h2]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma catalan_sq_lt_mul (r : ℕ) :
    catalan (r + 1) ^ 2 < catalan r * catalan (r + 2) := by
  have h1 := catalan_succ_mul r
  have h2 : (r + 3) * catalan (r + 2) = 2 * (2 * r + 3) * catalan (r + 1) := by
    have := catalan_succ_mul (r + 1)
    have ha : r + 1 + 2 = r + 3 := by omega
    have hb : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
    rw [ha, hb] at this; exact this
  have hid : (r + 2) * (r + 3) * catalan (r + 1) ^ 2 + 6 * (catalan r * catalan (r + 1)) =
      (r + 2) * (r + 3) * (catalan r * catalan (r + 2)) := by
    calc
      (r + 2) * (r + 3) * catalan (r + 1) ^ 2 + 6 * (catalan r * catalan (r + 1))
          = (r + 3) * ((r + 2) * catalan (r + 1)) * catalan (r + 1) +
              6 * (catalan r * catalan (r + 1)) := by ring
      _ = (r + 3) * (2 * (2 * r + 1) * catalan r) * catalan (r + 1) +
            6 * (catalan r * catalan (r + 1)) := by rw [h1]
      _ = (r + 2) * catalan r * (2 * (2 * r + 3) * catalan (r + 1)) := by ring
      _ = (r + 2) * catalan r * ((r + 3) * catalan (r + 2)) := by rw [← h2]
      _ = (r + 2) * (r + 3) * (catalan r * catalan (r + 2)) := by ring
  have hpos : 0 < catalan r * catalan (r + 1) :=
    Nat.mul_pos (catalan_pos r) (catalan_pos (r + 1))
  have hlt : (r + 2) * (r + 3) * catalan (r + 1) ^ 2 <
      (r + 2) * (r + 3) * (catalan r * catalan (r + 2)) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma eval_catalanSqPoly (n : ℕ) (x : ℚ) :
    (catalanSqPoly n).eval x =
      ∑ k ∈ Finset.range (n + 1), (catalan k : ℚ) ^ 2 * x ^ k := by
  unfold catalanSqPoly
  simp [eval_finsetSum]

private lemma eval_catalanSqPoly_pos_of_nonneg (n : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 < (catalanSqPoly n).eval x := by
  rw [eval_catalanSqPoly, Finset.sum_range_succ']
  have hsum : 0 ≤ ∑ k ∈ Finset.range n, (catalan (k + 1) : ℚ) ^ 2 * x ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hx _)
  simp only [catalan_zero, Nat.cast_one, one_pow, pow_zero, mul_one]
  linarith

private lemma two_mul_sum_even (m : ℕ) (x : ℚ) :
    2 * ∑ k ∈ Finset.range (2 * m + 1), (catalan k : ℚ) ^ 2 * x ^ k =
      (catalan 0 : ℚ) ^ 2 + (catalan (2 * m) : ℚ) ^ 2 * x ^ (2 * m) +
        ∑ j ∈ Finset.range m,
          ((catalan (2 * j) : ℚ) ^ 2 + 2 * (catalan (2 * j + 1) : ℚ) ^ 2 * x +
            (catalan (2 * j + 2) : ℚ) ^ 2 * x ^ 2) * x ^ (2 * j) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [Finset.sum_range_succ (f := fun j =>
      ((catalan (2 * j) : ℚ) ^ 2 + 2 * (catalan (2 * j + 1) : ℚ) ^ 2 * x +
        (catalan (2 * j + 2) : ℚ) ^ 2 * x ^ 2) * x ^ (2 * j))]
    have h2m1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m1, h2m2]
    have hx1 : x ^ (2 * m + 1) = x * x ^ (2 * m) := by ring
    have hx2 : x ^ (2 * m + 2) = x ^ 2 * x ^ (2 * m) := by ring
    rw [hx1, hx2]
    linear_combination ih

private lemma eval_catalanSqPoly_even_pos (m : ℕ) (x : ℚ) :
    0 < (catalanSqPoly (2 * m)).eval x := by
  by_cases hx : 0 ≤ x
  · exact eval_catalanSqPoly_pos_of_nonneg (2 * m) hx
  · push Not at hx
    rw [eval_catalanSqPoly]
    have htwo := two_mul_sum_even m x
    have htail : 0 ≤ (catalan (2 * m) : ℚ) ^ 2 * x ^ (2 * m) := by
      rw [pow_mul]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg x) m)
    have hblocks : 0 ≤ ∑ j ∈ Finset.range m,
        ((catalan (2 * j) : ℚ) ^ 2 + 2 * (catalan (2 * j + 1) : ℚ) ^ 2 * x +
          (catalan (2 * j + 2) : ℚ) ^ 2 * x ^ 2) * x ^ (2 * j) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have hlc_nat : catalan (2 * j + 1) ^ 2 < catalan (2 * j) * catalan (2 * j + 2) :=
        catalan_sq_lt_mul (2 * j)
      have hlc : (catalan (2 * j + 1) : ℚ) ^ 2 ≤
          (catalan (2 * j) : ℚ) * (catalan (2 * j + 2) : ℚ) := by
        exact_mod_cast hlc_nat.le
      have hquad : 0 ≤ (catalan (2 * j) : ℚ) ^ 2 + 2 * (catalan (2 * j + 1) : ℚ) ^ 2 * x +
          (catalan (2 * j + 2) : ℚ) ^ 2 * x ^ 2 := by
        nlinarith [sq_nonneg ((catalan (2 * j) : ℚ) + (catalan (2 * j + 2) : ℚ) * x), hlc, hx]
      have hpow : 0 ≤ x ^ (2 * j) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg x) j
      exact mul_nonneg hquad hpow
    have hc0 : (catalan 0 : ℚ) ^ 2 = 1 := by simp [catalan_zero]
    linarith

private lemma coeff_catalanSqPoly (n k : ℕ) :
    (catalanSqPoly n).coeff k = if k ≤ n then (catalan k : ℚ) ^ 2 else 0 := by
  unfold catalanSqPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma natDegree_catalanSqPoly (n : ℕ) : (catalanSqPoly n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_catalanSqPoly, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [coeff_catalanSqPoly, if_pos le_rfl]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (catalan_pos n).ne')

private lemma catalanSqPoly_ne_zero (n : ℕ) : catalanSqPoly n ≠ 0 := by
  intro h
  have hc := coeff_catalanSqPoly n 0
  rw [h, coeff_zero, if_pos (Nat.zero_le n)] at hc
  simp [catalan_zero] at hc

private lemma not_isUnit_catalanSqPoly {n : ℕ} (hn : 0 < n) :
    ¬ IsUnit (catalanSqPoly n) := by
  intro hu
  have h0 : (catalanSqPoly n).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_catalanSqPoly] at h0
  omega

private lemma isUnit_of_natDegree_eq_zero {f : ℚ[X]}
    (hf0 : f.natDegree = 0) (hf_ne : f ≠ 0) : IsUnit f := by
  have heq : C (f.coeff 0) = f := (eq_C_of_natDegree_eq_zero hf0).symm
  refine isUnit_iff.mpr ⟨f.coeff 0, isUnit_iff_ne_zero.mpr ?_, heq⟩
  intro hc0
  rw [hc0, map_zero] at heq
  exact hf_ne heq.symm

private lemma exists_root_of_natDegree_eq_one {f : ℚ[X]} (hf : f.natDegree = 1) :
    ∃ r : ℚ, f.eval r = 0 := by
  have hf_ne : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hlc : f.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hf_ne
    rwa [leadingCoeff, hf] at this
  refine ⟨-(f.coeff 0) / f.coeff 1, ?_⟩
  rw [eval_eq_sum_range, hf, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one]
  field_simp
  ring

private lemma no_rat_root_of_odd_hyp
    (h1 : ∀ m : ℕ, 1 ≤ m → ∀ r : ℚ, (catalanSqPoly (2 * m + 1)).eval r ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) (r : ℚ) : (catalanSqPoly n).eval r ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : n = 2 * m := by omega
    rw [h2m]
    exact (eval_catalanSqPoly_even_pos m r).ne'
  · rw [hm]
    exact h1 m (by omega) r

/-- `H1`: For every odd `n = 2 * m + 1 ≥ 3`, `catalanSqPoly (2 * m + 1)` has no rational root. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ r : ℚ, (catalanSqPoly (2 * m + 1)).eval r ≠ 0

/-- `H2`: For every `n ≥ 4`, `catalanSqPoly n` does not factor into two polynomials
of degree at least `2` over `ℚ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ f g : ℚ[X],
    catalanSqPoly n = f * g → 2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094639.main := by
  intro h1 h2 n hn
  refine ⟨not_isUnit_catalanSqPoly hn, ?_⟩
  intro f g hfg
  have hp_ne : catalanSqPoly n ≠ 0 := catalanSqPoly_ne_zero n
  have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hp_ne)
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hp_ne)
  have hsum : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf_ne hg_ne, ← hfg, natDegree_catalanSqPoly]
  by_cases hf0 : f.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero hf0 hf_ne)
  · by_cases hg0 : g.natDegree = 0
    · exact Or.inr (isUnit_of_natDegree_eq_zero hg0 hg_ne)
    · exfalso
      by_cases hf1 : f.natDegree = 1
      · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hf1
        exact no_rat_root_of_odd_hyp h1 n (by omega) r (by rw [hfg, eval_mul, hr, zero_mul])
      · by_cases hg1 : g.natDegree = 1
        · obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hg1
          exact no_rat_root_of_odd_hyp h1 n (by omega) r (by rw [hfg, eval_mul, hr, mul_zero])
        · exact h2 n (by omega) f g hfg (by omega) (by omega)

end OMA.R_oeis_a094639_R3
