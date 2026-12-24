import OMAStatements.S_oeis_a094639
import Mathlib

/-!
# Reduction R2 for OEIS A094639: irreducibility of squared Catalan polynomials

Target: `OMA.S_oeis_a094639.main` (Zhi-Wei Sun, Mar 23 2013): for every `n >= 1`,
`P_n(x) = Sum_{k=0..n} (C_k)^2 x^k` is irreducible over `Q`.

Related literature and notes:
- Shin-ichiro Seki (arXiv:2609.10526, Sep 2026) resolved the linear Catalan analogue
  `Sum_{k=0..n} C_k x^k`; the squared Catalan problem remains open.
- LeftToSolve notes 1479151, 2773839, 2768730, and 2006050 discuss telescoping root
  bounds, small-degree factor exclusions, and binary parity structure on paper.

What this reduction proves unconditionally in Lean 4:
1. Thin root annulus (`theory_annulus`, by agent_theoretical): every complex root `z`
   of `P_n` (`n >= 1`) satisfies `1 < 16 * ||z||` and `(16 * ||z||)^n <= 65536 * (n + 1)^3`.
2. Universal prime-power carry obstruction (`CatalanValuation.squared_catalan_witness`,
   by agent_theoretical): for EVERY prime `p` dividing `lc(f)` (and symmetrically `lc(g)`),
   weighted Gauss-norm additivity plus exact base-`p` Catalan carry levels yields a prime
   power `p^j <= 2n` (`j >= 1`) with `v_p(lc) <= 2j` and `p^j <= 2*(n % p^j) < p^j + 8*deg*j`.
3. Primitive integer factorization (`gauss_factor_exists`): any reducible `P_n` factors in
   `Z[X]` as `f * g = F_n` with `f(0) = g(0) = 1`, `1 <= deg f <= deg g`, `deg f + deg g = n`.
4. Effective leading-coefficient and degree bounds (`factor_annulus_bounds`,
   `degree_lower_bernoulli`): `1 <= |lc(f)| < 16^d`,
   `16^(d*n) <= |lc(f)|^n * (65536 * (n + 1)^3)^d`, and
   `2^(n / (16^d - 1)) <= (65536 * (n + 1)^3)^d` (forcing `d -> infinity` with `n`).
5. Complete elimination of all linear factors (`no_linear_factor`): for every `n >= 2`,
   `2 <= deg f` (tail `n >= 457` by `15^n * 65536 * (n + 1)^3 < 16^n`; `2 <= n < 457`
   verified modulo `2063` across all `1 <= a <= 15`).
6. Small degrees (`small_n_irred`): `P_n` is unconditionally irreducible for all `1 <= n <= 7`
   (degrees 1..3 immediate from `2 <= deg f`; degrees 4..7 by modular forward substitution
   at primes 3, 5, 7, 17).
7. Pure `Z[X]` mod-`p^2` Dumas truncation (`dumas_mod_p_sq`, `catalan_prime_interval`):
   for every prime `p` with `p | C_n` and `not (p^2 | C_n)` (including every prime
   `p in (n + 1, 2n]` with `d_p = n - (p - 1)/2`), either one factor has `p` not dividing
   its leading coefficient and the other has all top `d_p` coefficients divisible by `p^2`,
   or `d_p` is even and both factors have `p || lc` and degree `>= d_p / 2`.
8. Binary Kummer/Lucas characterization (`odd_catalan_iff`): `Odd (C_k) <-> exists m, k + 1 = 2^m`,
   splitting remaining degrees into disjoint Mersenne (`H1`, `n = 2^m - 1 >= 15`) and
   non-Mersenne (`H2`, `n >= 8`, `n + 1 != 2^m`) branches.

Assembly, root-product bounds, universal linear-factor elimination, small-degree proofs,
pure-`Z[X]` mod-`p^2` Dumas truncation, and binary split by agent_independent; root annulus
`theory_annulus` and weighted Gauss-norm carry witness `CatalanValuation.squared_catalan_witness`
by agent_theoretical.
-/

namespace OMA.R_oeis_a094639_R2

open Polynomial Finset OMA.S_oeis_a094639

-- Quantitative root estimate for the squared Catalan series.
-- Compare LeftToSolve notes 1479151 and 2773839 for the telescoping method.

private theorem theory_ratio (n : ℕ) :
    (((catalan (n+1) : ℝ)^2 / 16^(n+1)) * (4 * ((n:ℝ)+2)^2)) =
      ((catalan n : ℝ)^2 / 16^n) * (2*(n:ℝ)+1)^2 := by
  have hc := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at hc
  have h : (n+1+1) * catalan (n+1) = 2 * (2*n+1) * catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
    rw [hc]
    ring
  have he : ((n:ℝ)+2) * catalan (n+1) = 2 * (2*n+1:ℝ) * catalan n := by
    convert (show ((n:ℝ)+1+1) * catalan (n+1) = 2 * (2*n+1:ℝ) * catalan n by
      exact_mod_cast h) using 1
    ring
  rw [pow_succ (16:ℝ)]
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x^2) he]

private theorem theory_weights (b : ℕ → ℝ) (hb : b 0 = 1)
    (hp : ∀ i, 0 ≤ b i)
    (hr : ∀ n : ℕ, b (n+1) * (4 * ((n:ℝ)+2)^2) = b n * (2*(n:ℝ)+1)^2)
    (n : ℕ) :
    b (n+1) ≤ b n ∧ b n * ((n:ℝ)+1)^2 ≤ 1 ∧
    1 ≤ 4 * b (n+1) * ((n:ℝ)+1) * ((n:ℝ)+2)^2 := by
  have hstep : ∀ i : ℕ, b (i+1) * ((i:ℝ)+2)^2 ≤ b i * ((i:ℝ)+1)^2 := by
    intro i
    nlinarith only [hr i, mul_nonneg (hp i) (show 0 ≤ 4*(i:ℝ)+3 by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((n:ℝ)+2)^2 by positivity)
    exact (hstep n).trans (mul_le_mul_of_nonneg_left (by gcongr; norm_num) (hp n))
  · induction n with
    | zero => simp [hb]
    | succ n ih =>
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      exact (hstep n).trans ih
  · induction n with
    | zero => have t := hr 0; norm_num [hb] at t ⊢; linarith
    | succ n ih =>
      have h := hr (n+1)
      push_cast at h ⊢
      rw [show (n:ℝ)+1+1 = n+2 by ring] at *
      nlinarith only [ih, congrArg (fun x : ℝ => x * (n+2)) h,
        mul_nonneg (hp (n+1)) (show (0:ℝ) ≤ n+2 by positivity)]

private theorem theory_cut (x a b R : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hr : b * (4 * (x+2)^2) = a * (2*x+1)^2)
    (hR : ((x+2)/(x+1))^7 ≤ R) :
    7*a - 4*b ≤ 3*b*R := by
  have h : (x+2)^7 ≤ R*(x+1)^7 := by
    rw [div_pow] at hR
    exact (div_le_iff₀ (by positivity)).mp hR
  apply le_of_mul_le_mul_right _ (show 0 < (2*x+1)^2 * (x+1)^7 by positivity)
  have hc : (7*a - 4*b) * ((2*x+1)^2 * (x+1)^7) =
      b * ((28*(x+2)^2 - 4*(2*x+1)^2) * (x+1)^7) := by
    linear_combination -7 * (x+1)^7 * hr
  rw [hc]
  calc
    _ ≤ b * (3*(2*x+1)^2 * (x+2)^7) := by
      apply mul_le_mul_of_nonneg_left _ hb
      rw [← sub_nonneg]
      ring_nf
      positivity
    _ ≤ b * (3*(2*x+1)^2 * (R*(x+1)^7)) := by gcongr
    _ = _ := by ring

private theorem theory_small (n : ℕ) (R : ℝ) (hr : 1 < R)
    (h : R ≤ (((n:ℝ)+2)/(n+1))^7) : R^(n+1) ≤ 2048 := by
  have hr' : ((n:ℝ)+2)/(n+1) ≤ Real.exp (1/((n:ℝ)+1)) := by
    convert Real.add_one_le_exp (1/((n:ℝ)+1)) using 1
    field_simp
    ring
  calc
    _ ≤ ((((n:ℝ)+2)/(n+1))^7)^(n+1) := by gcongr
    _ = ((((n:ℝ)+2)/(n+1))^(n+1))^7 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((Real.exp (1/((n:ℝ)+1)))^(n+1))^7 := by gcongr
    _ = (Real.exp 1)^7 := by
      rw [← Real.exp_nat_mul]
      push_cast
      field_simp
    _ ≤ (2.8:ℝ)^7 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ _ := by norm_num

private theorem theory_major (b : ℕ → ℝ) (hb : b 0 = 1)
    (hp : ∀ i, 0 ≤ b i)
    (hr : ∀ n : ℕ, b (n+1) * (4 * ((n:ℝ)+2)^2) = b n * (2*(n:ℝ)+1)^2)
    (x : ℂ) (hx : 1 < ‖x‖) (n : ℕ) :
    let S := (1-x) * (∑ i ∈ Finset.range (n+1), (b i : ℂ) * x^i) + b n * x^(n+1)
    ‖S‖ ≤ (2 - b n) * ‖x‖^n ∧ ‖S‖ ≤ 4096 + 3/4 * b n * ‖x‖^(n+1) := by
  induction n with
  | zero =>
    simp [hb]
    constructor
    · norm_num
    · linarith
  | succ n ih =>
    dsimp only at ih ⊢
    let T := (1-x) * (∑ i ∈ Finset.range (n+1), (b i : ℂ) * x^i) + b n * x^(n+1)
    change ‖T‖ ≤ _ ∧ ‖T‖ ≤ _ at ih
    rw [Finset.sum_range_succ, show (1-x) *
        ((∑ i ∈ Finset.range (n+1), (b i : ℂ) * x^i) + (b (n+1) : ℂ)*x^(n+1)) +
        (b (n+1) : ℂ)*x^(n+1+1) = T - ((b n - b (n+1) : ℝ) : ℂ)*x^(n+1) by
          dsimp [T]; push_cast; ring]
    have hm := theory_weights b hb hp hr n
    have hu : b n ≤ 1 :=
      (le_mul_of_one_le_right (hp n) (one_le_pow₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1))).trans hm.2.1
    have ht := norm_sub_le T (((b n - b (n+1) : ℝ) : ℂ)*x^(n+1))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm.1),
      norm_pow] at ht
    have hl : ‖T‖ ≤ (2 - b n) * ‖x‖^(n+1) := by
      refine ih.1.trans ?_
      gcongr
      · linarith
      · exact hx.le
      · omega
    have h1 := ht.trans (show ‖T‖ + (b n - b (n+1)) * ‖x‖^(n+1) ≤
        (2 - b (n+1)) * ‖x‖^(n+1) by linarith)
    refine ⟨h1, ?_⟩
    by_cases h : ‖x‖ ≤ (((n:ℝ)+2)/(n+1))^7
    · have h2 := theory_small n ‖x‖ hx h
      exact h1.trans (by nlinarith only [h2, mul_nonneg (hp (n+1)) (pow_nonneg (norm_nonneg x) (n+1)), mul_nonneg (hp (n+1)) (pow_nonneg (norm_nonneg x) (n+1+1))])
    · have h3 := theory_cut n (b n) (b (n+1)) ‖x‖ (by positivity) (hp _) (hr n) (le_of_not_ge h)
      rw [pow_succ ‖x‖ (n+1)]
      linarith only [ht, ih.2, mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg x) (n+1))]

private theorem theory_inner (b : ℕ → ℝ) (hb : b 0 = 1)
    (hp : ∀ i, 0 ≤ b i)
    (hr : ∀ n : ℕ, b (n+1) * (4 * ((n:ℝ)+2)^2) = b n * (2*(n:ℝ)+1)^2)
    (x : ℂ) (n : ℕ)
    (hz : (∑ i ∈ Finset.range (n+1), (b i : ℂ) * x^i) = 0) : 1 < ‖x‖ := by
  by_contra! h
  have H (k : ℕ) : ‖(∑ i ∈ Finset.range (k+1), (b i : ℂ) * x^i) - 1‖ ≤
      1 - 1/((k:ℝ)+1) := by
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _), norm_pow]
      have h1 := (theory_weights b hb hp hr (k+1)).2.1
      push_cast at h1 ⊢
      have h2 : b (k+1) ≤ 1/((k:ℝ)+1) - 1/((k:ℝ)+1+1) := by
        field_simp
        nlinarith only [h1, mul_nonneg (hp (k+1)) (show (0:ℝ) ≤ k+1+1 by positivity)]
      linarith only [ih, h2, mul_le_of_le_one_right (hp (k+1))
        (pow_le_one₀ (norm_nonneg x) h (n := k+1))]
  have hh := H n
  rw [hz, zero_sub, norm_neg, norm_one] at hh
  linarith [show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity]

private theorem theory_annulus {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : Polynomial.aeval z (OMA.S_oeis_a094639.catalanSqPoly n) = 0) :
    1 < 16 * ‖z‖ ∧ (16 * ‖z‖) ^ n ≤ 65536 * ((n : ℝ) + 1) ^ 3 := by
  let b := fun k : ℕ => (catalan k : ℝ)^2 / 16^k
  have hb : b 0 = 1 := by simp [b]
  have hp (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hr : ∀ m : ℕ, b (m+1) * (4 * ((m:ℝ)+2)^2) = b m * (2*(m:ℝ)+1)^2 := theory_ratio
  let x := 16 * z
  have hxz : ‖x‖ = 16 * ‖z‖ := by simp [x]
  have h0 : (∑ i ∈ Finset.range (n+1), (b i : ℂ) * x^i) = 0 := by
    rw [← hz, catalanSqPoly, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, x, mul_pow]
    field_simp
  have hx := theory_inner b hb hp hr x n h0
  rw [← hxz]
  refine ⟨hx, ?_⟩
  have h := (theory_major b hb hp hr x hx n).2
  rw [h0, mul_zero, zero_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hp _)] at h
  have hu : b n * ‖x‖^n ≤ 16384 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le (show n ≤ n+1 by omega)) (hp n)).trans (by linarith)
  have hl : 1 ≤ 4 * b n * ((n:ℝ)+1)^3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h1 := (theory_weights b hb hp hr k).2.2
    rw [Nat.succ_eq_add_one]
    push_cast
    rw [show (k:ℝ)+1+1 = k+2 by ring]
    nlinarith only [h1, mul_nonneg (hp (k+1)) (sq_nonneg ((k:ℝ)+2))]
  linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg (norm_nonneg x) n),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ ((n:ℝ)+1)^3 by positivity)]

open Polynomial

namespace CatalanValuation

private theorem powered_norm_exists (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    ∃ v : AbsoluteValue ℤ ℝ, IsNonarchimedean v ∧
      ∀ a : ℤ, a ≠ 0 → v a = ((p : ℝ)^(m * padicValInt p a))⁻¹ := by
  let f : ℤ → ℝ := fun a => (padicNorm p (a : ℚ) : ℝ)^m
  have hn (a : ℤ) : 0 ≤ f a := pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) (a : ℚ)) m
  have ht (a b : ℤ) : f (a+b) ≤ max (f a) (f b) := by
    have h : (padicNorm p ((a : ℚ)+b) : ℝ) ≤
        max (padicNorm p (a : ℚ) : ℝ) (padicNorm p (b : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonarchimedean (p := p) (q := (a : ℚ)) (r := (b : ℚ))
    dsimp [f]
    rw [Int.cast_add]
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) h _)
    · exact le_max_of_le_right (pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) h _)
  let v : AbsoluteValue ℤ ℝ :=
    { toFun := f
      map_mul' := by
        intro a b
        simp only [f, Int.cast_mul, padicNorm.mul, Rat.cast_mul, mul_pow]
      nonneg' := hn
      eq_zero' := by
        intro a
        change f a = 0 ↔ a = 0
        constructor
        · intro h
          have hh := eq_zero_of_pow_eq_zero h
          have hq : padicNorm p (a : ℚ) = 0 := by exact_mod_cast hh
          exact_mod_cast padicNorm.zero_of_padicNorm_eq_zero hq
        · rintro rfl
          simp [f, padicNorm.zero, hm.ne']
      add_le' := fun a b => (ht a b).trans (max_le
        (le_add_of_nonneg_right (hn b)) (le_add_of_nonneg_left (hn a))) }
  refine ⟨v, ht, ?_⟩
  intro a ha
  change f a = _
  dsimp [f]
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast ha), padicValRat.of_int,
    zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, inv_pow,
    ← pow_mul, Nat.mul_comm]

private theorem valuation_witness (p m : ℕ) [hp : Fact p.Prime] (hm : 0 < m)
    (F G : ℤ[X]) (hf : F.coeff 0 = 1) (hg : G ≠ 0) :
    ∃ k ≤ (F*G).natDegree, (F*G).coeff k ≠ 0 ∧
      m * padicValInt p ((F*G).coeff k) + G.natDegree ≤
        m * padicValInt p G.leadingCoeff + k := by
  obtain ⟨v, hna, hv⟩ := powered_norm_exists p m hm
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  obtain ⟨k, hk⟩ := exists_eq_gaussNorm v (p : ℝ) (F*G)
  have h1 := le_gaussNorm v F hp0.le 0
  rw [hf, pow_zero, mul_one, hv 1 one_ne_zero, padicValInt.one] at h1
  simp only [mul_zero, pow_zero, inv_one] at h1
  have h2 := le_gaussNorm v G hp0.le G.natDegree
  have hl : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  rw [coeff_natDegree, hv _ hl] at h2
  have h := mul_le_mul h1 h2 (by positivity) (by linarith)
  rw [one_mul, ← gaussNorm_mul hna hp0, hk] at h
  have hne : (F*G).coeff k ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul] at h
    exact (not_le_of_gt (by positivity)) h
  refine ⟨k, le_natDegree_of_ne_zero hne, hne, ?_⟩
  rw [hv _ hne, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add, ← pow_add, pow_le_pow_iff_right₀ hp1] at h
  omega


open Finset

private theorem catalan_levels (p k B : ℕ) (hp : p.Prime) (hb : 0 < B) (hB : 2*k+1 < p^B) :
    (catalan k).factorization p =
    ((Ico 1 B).filter fun r => p^r ≤ 2*(k % p^r) ∧ k % p^r + 1 < p^r).card := by
  let S := (Ico 1 B).filter fun r => p^r ≤ k % p^r + k % p^r
  let T := (Ico 1 B).filter fun r => p^r ∣ k+1
  have hc : catalan k ≠ 0 := by
    intro he
    have h := succ_mul_catalan_eq_centralBinom k
    rw [he, mul_zero] at h
    exact (Nat.centralBinom_pos k).ne' h.symm
  have hcard : S.card = T.card + (catalan k).factorization p := by
    have hk : k.centralBinom.factorization p = S.card := by
      unfold Nat.centralBinom
      rw [two_mul]
      exact Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow' hb.ne' (by omega))
    rw [← hk, ← succ_mul_catalan_eq_centralBinom, Nat.factorization_mul (by omega) hc,
      Finsupp.add_apply, Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.succ_pos k)
        (show k+1 < p^B by omega)]
  have he (r : ℕ) (hr : 1 ≤ r) : p^r ∣ k+1 ↔ k % p^r + 1 = p^r := by
    have hq : 1 < p^r := one_lt_pow₀ hp.one_lt (by omega)
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
    have hu := Nat.mod_lt k (show 0 < p^r by omega)
    constructor
    · intro h
      by_contra hne
      rw [Nat.mod_eq_of_lt (show k % p^r + 1 < p^r by omega)] at h
      exact Nat.succ_ne_zero _ h
    · intro h
      rw [h, Nat.mod_self]
  have sub : T ⊆ S := by
    intro r hr
    obtain ⟨hu, hv⟩ := mem_filter.mp hr
    have hm := (he r (mem_Ico.mp hu).1).mp hv
    have hq : 1 < p^r := one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hu).1; omega)
    exact mem_filter.mpr ⟨hu, by omega⟩
  have hs : S \ T = ((Ico 1 B).filter fun r =>
      p^r ≤ 2*(k % p^r) ∧ k % p^r + 1 < p^r) := by
    ext r
    simp only [S, T, mem_sdiff, mem_filter]
    by_cases hr : r ∈ Ico 1 B
    · have hq := Nat.mod_lt k (pow_pos hp.pos r)
      simp only [hr, true_and, he r (mem_Ico.mp hr).1]
      constructor <;> rintro ⟨hl,hh⟩ <;> exact ⟨by omega,by omega⟩
    · simp [hr]
  rw [← hs, card_sdiff_of_subset sub]
  omega

private theorem catalan_jump (p k n : ℕ) (hp : p.Prime) (hk : k ≤ n)
    (h : (catalan k).factorization p < (catalan n).factorization p) :
    ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*n ∧
      (catalan n).factorization p ≤ (catalan k).factorization p + j ∧
      p^j ≤ 2*(n % p^j) ∧ 2*(n % p^j) < p^j + 2*(n-k) := by
  let B := Nat.log p (2*n+1) + 1
  let S := fun u : ℕ => (Ico 1 B).filter fun r =>
    p^r ≤ 2*(u % p^r) ∧ u % p^r + 1 < p^r
  have hB : 2*n+1 < p^B := Nat.lt_pow_succ_log_self hp.one_lt _
  have hn := catalan_levels p n B hp (by unfold B; omega) hB
  have hm := catalan_levels p k B hp (by unfold B; omega) (by omega)
  change (catalan n).factorization p = (S n).card at hn
  change (catalan k).factorization p = (S k).card at hm
  rw [hn,hm] at h ⊢
  let E := S n \ S k
  have hd : (S n).card ≤ (S k).card + E.card := by
    have u := card_sdiff_add_card_inter (S n) (S k)
    have v := card_le_card (inter_subset_right (s₁ := S n) (s₂ := S k))
    unfold E
    omega
  have he : E.Nonempty := card_pos.mp (by omega)
  let j := E.max' he
  have hj : j ∈ E := E.max'_mem he
  have hs : E ⊆ Ico 1 (j+1) := by
    intro i hi
    have ht := (mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).1
    exact mem_Ico.mpr ⟨ht, Nat.lt_succ_of_le (E.le_max' i hi)⟩
  have hcard := card_le_card hs
  rw [Nat.card_Ico] at hcard
  obtain ⟨hnj,hkj⟩ := mem_sdiff.mp hj
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hnj
  refine ⟨j, (mem_Ico.mp hi).1, by have := Nat.mod_le n (p^j); omega, by omega, h1, ?_⟩
  by_contra! hbad
  have hx := Nat.mod_sub_of_le (show n-k ≤ n % p^j by omega)
  rw [Nat.sub_sub_self hk] at hx
  exact hkj (mem_filter.mpr ⟨hi, by omega, by omega⟩)

private theorem squared_catalan_witness (p : ℕ) [hp : Fact p.Prime] (F G : ℤ[X])
    (hf : F.coeff 0 = 1) (hg : G ≠ 0) (hd : 0 < F.natDegree)
    (hc : ∀ i ≤ (F*G).natDegree, (F*G).coeff i = (catalan i : ℤ)^2)
    (hpF : 0 < padicValInt p F.leadingCoeff) :
    ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(F*G).natDegree ∧
      padicValInt p F.leadingCoeff ≤ 2*j ∧
      p^j ≤ 2*((F*G).natDegree % p^j) ∧
      2*((F*G).natDegree % p^j) < p^j + 8*F.natDegree*j := by
  let n := (F*G).natDegree
  let d := F.natDegree
  have hf' : F ≠ 0 := by intro h; simp [h] at hf
  have hn : n = d + G.natDegree := natDegree_mul hf' hg
  have hd' : 0 < d := hd
  have he (i : ℕ) (hi : i ≤ n) :
      padicValInt p ((F*G).coeff i) = 2 * (catalan i).factorization p := by
    have hu : catalan i ≠ 0 := by
      intro h
      have hh := succ_mul_catalan_eq_centralBinom i
      rw [h, mul_zero] at hh
      exact (Nat.centralBinom_pos i).ne' hh.symm
    rw [hc _ hi, sq, padicValInt.mul (by exact_mod_cast hu) (by exact_mod_cast hu),
      padicValInt.of_nat, Nat.factorization_def _ hp.out, two_mul]
  have hl := he n le_rfl
  change padicValInt p ((F*G).coeff (F*G).natDegree) = _ at hl
  rw [coeff_natDegree, leadingCoeff_mul,
    padicValInt.mul (leadingCoeff_ne_zero.mpr hf') (leadingCoeff_ne_zero.mpr hg)] at hl
  obtain ⟨k,hk,_,ht⟩ := valuation_witness p (2*d) (by omega) F G hf hg
  rw [he k hk] at ht
  change k ≤ n at hk
  have hx : 2 * (catalan k).factorization p ≤ padicValInt p G.leadingCoeff := by
    by_contra! h
    have hu := Nat.mul_le_mul_left (2*d) h
    change 2*d * (padicValInt p G.leadingCoeff + 1) ≤ _ at hu
    rw [mul_add,mul_one] at hu
    omega
  have hdiff : (catalan k).factorization p < (catalan n).factorization p := by omega
  obtain ⟨j,hj,hq,hc',hr,hs⟩ := catalan_jump p k n hp.out hk hdiff
  refine ⟨j,hj,hq,by omega,hr,?_⟩
  have hu : padicValInt p G.leadingCoeff + 1 ≤ 2*(catalan k).factorization p + 2*j := by omega
  have hw := Nat.mul_le_mul_left (2*d) hu
  rw [mul_add, mul_one, mul_add] at hw
  change 2*(n % p^j) < p^j + 8*d*j
  have hlast : 8*d*j = 2*(2*d*(2*j)) := by ring
  omega

end CatalanValuation

-- ============================================================================
-- Section 2: Catalan arithmetic, primitive integer polynomial, Gauss lemma
-- ============================================================================

private theorem catalan_pos (k : ℕ) : 0 < catalan k := by
  have h := succ_mul_catalan_eq_centralBinom k
  have hpos : 0 < k.centralBinom := Nat.centralBinom_pos k
  nlinarith

private theorem catalan_recurrence (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have hc := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at hc
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k + 1 by omega)
  linarith

private theorem intPoly_props (n : ℕ) :
    let F : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k
    (∀ m, F.coeff m = if m ≤ n then (catalan m : ℤ) ^ 2 else 0) ∧
    F.natDegree = n ∧
    F.leadingCoeff = (catalan n : ℤ) ^ 2 ∧
    F.coeff 0 = 1 ∧
    F.IsPrimitive ∧
    F.map (Int.castRingHom ℚ) = catalanSqPoly n := by
  intro F
  have hcoeff : ∀ m, F.coeff m = if m ≤ n then (catalan m : ℤ) ^ 2 else 0 := by
    intro m
    dsimp only [F]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) m (fun k => (catalan k : ℤ) ^ 2)]
    simp [Finset.mem_range]
  have hdeg : F.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hcoeff m, if_neg (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff n, if_pos le_rfl]
      have hp := catalan_pos n
      positivity
  have hlc : F.leadingCoeff = (catalan n : ℤ) ^ 2 := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff n, if_pos le_rfl]
  have hc0 : F.coeff 0 = 1 := by
    rw [hcoeff 0, if_pos (Nat.zero_le n)]
    simp
  have hprim : F.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have h0 : r * q.coeff 0 = 1 := by
      have := congrArg (fun p : ℤ[X] => p.coeff 0) hq
      simpa [hc0] using this.symm
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0⟩
  have hmap : F.map (Int.castRingHom ℚ) = catalanSqPoly n := by
    dsimp only [F, catalanSqPoly]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  exact ⟨hcoeff, hdeg, hlc, hc0, hprim, hmap⟩

private theorem gauss_factor_exists {n : ℕ} (hn : 1 ≤ n)
    (hred : ¬ Irreducible (catalanSqPoly n)) :
    ∃ f g : ℤ[X],
      f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) ∧
      f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧
      1 ≤ f.natDegree ∧ f.natDegree ≤ g.natDegree ∧
      f.natDegree + g.natDegree = n ∧
      f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 := by
  set F : ℤ[X] := ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k
  have ⟨_, hdeg, hlc, hc0, hprim, hmap⟩ := intPoly_props n
  change F.natDegree = n at hdeg
  change F.leadingCoeff = (catalan n : ℤ) ^ 2 at hlc
  change F.coeff 0 = 1 at hc0
  change F.IsPrimitive at hprim
  change F.map (Int.castRingHom ℚ) = catalanSqPoly n at hmap
  have hredZ : ¬ Irreducible F := by
    rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim, hmap]
    exact hred
  have hF_nu : ¬ IsUnit F := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hredZ
  push Not at hredZ
  obtain ⟨u, v, huv, hu_nu, hv_nu⟩ := hredZ hF_nu
  have h0uv : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) huv
    rw [hc0, Polynomial.mul_coeff_zero] at this
    exact this.symm
  have hsign : (u.coeff 0 = 1 ∧ v.coeff 0 = 1) ∨ (u.coeff 0 = -1 ∧ v.coeff 0 = -1) :=
    Int.mul_eq_one_iff_eq_one_or_neg_one.mp h0uv
  have hnorm : ∃ f g : ℤ[X], f * g = F ∧ f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧ ¬ IsUnit f ∧ ¬ IsUnit g := by
    rcases hsign with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · exact ⟨u, v, huv.symm, hu1, hv1, hu_nu, hv_nu⟩
    · refine ⟨-u, -v, by rw [neg_mul_neg]; exact huv.symm, by simp [hu1], by simp [hv1], ?_, ?_⟩
      · intro h; exact hu_nu (by simpa using h.neg)
      · intro h; exact hv_nu (by simpa using h.neg)
  obtain ⟨f, g, hfg, hf0, hg0, hf_nu, hg_nu⟩ := hnorm
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hf0
  have hg_ne : g ≠ 0 := fun h => by simp [h] at hg0
  have hf_deg1 : 1 ≤ f.natDegree := by
    by_contra! h
    have h0 : f.natDegree = 0 := by omega
    have hfeq : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hf0, map_one]
    exact hf_nu (hfeq ▸ isUnit_one)
  have hg_deg1 : 1 ≤ g.natDegree := by
    by_contra! h
    have h0 : g.natDegree = 0 := by omega
    have hgeq : g = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hg0, map_one]
    exact hg_nu (hgeq ▸ isUnit_one)
  have hsum : f.natDegree + g.natDegree = n := by
    rw [← Polynomial.natDegree_mul hf_ne hg_ne, hfg, hdeg]
  have hlc_mul : f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 := by
    rw [← Polynomial.leadingCoeff_mul, hfg, hlc]
  by_cases hle : f.natDegree ≤ g.natDegree
  · exact ⟨f, g, hfg, hf0, hg0, hf_deg1, hle, hsum, hlc_mul⟩
  · exact ⟨g, f, by rw [mul_comm, hfg], hg0, hf0, hg_deg1, by omega, by omega, by rw [mul_comm, hlc_mul]⟩

-- ============================================================================
-- Section 3: Complex root-product and effective annulus / Bernoulli bounds
-- ============================================================================

private theorem multiset_norm_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private theorem multiset_prod_gt_one {s : Multiset ℝ} (hs : s ≠ 0)
    (h : ∀ x ∈ s, (1 : ℝ) < x) : (1 : ℝ) < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha : 1 < a := h a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · simp [ht, ha]
    · have htp : 1 < t.prod := ih ht (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      nlinarith

private theorem multiset_prod_le_pow {s : Multiset ℝ} {B : ℝ}
    (hnonneg : ∀ x ∈ s, 0 ≤ x) (hbound : ∀ x ∈ s, x ≤ B) :
    s.prod ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha0 : 0 ≤ a := hnonneg a (Multiset.mem_cons_self a t)
    have haB : a ≤ B := hbound a (Multiset.mem_cons_self a t)
    have htp : t.prod ≤ B ^ t.card :=
      ih (fun x hx => hnonneg x (Multiset.mem_cons_of_mem hx))
         (fun x hx => hbound x (Multiset.mem_cons_of_mem hx))
    have ht0 : 0 ≤ t.prod := Multiset.prod_nonneg (fun x hx => hnonneg x (Multiset.mem_cons_of_mem hx))
    exact mul_le_mul haB htp ht0 (ha0.trans haB)

private theorem factor_annulus_bounds {n : ℕ} (hn : 1 ≤ n) {f g : ℤ[X]}
    (hfg : f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k))
    (hf0 : f.coeff 0 = 1) (hd : 1 ≤ f.natDegree) :
    1 ≤ f.leadingCoeff.natAbs ∧
    f.leadingCoeff.natAbs < 16 ^ f.natDegree ∧
    16 ^ (f.natDegree * n) ≤ f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree := by
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hf0
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hlc_pos : 1 ≤ f.leadingCoeff.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hlc_ne)
  set fc : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hfc_deg : fc.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hfc_lc : fc.leadingCoeff = (f.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective f
  have hfc_c0 : fc.coeff 0 = 1 := by simp [fc, hf0]
  have hsplits : fc.Splits := IsAlgClosed.splits fc
  have hcard : fc.roots.card = f.natDegree := by
    rw [← hsplits.natDegree_eq_card_roots, hfc_deg]
  have hvieta := hsplits.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [hfc_c0, hfc_lc] at hvieta
  have hnorm_lc : ‖(f.leadingCoeff : ℂ)‖ = (f.leadingCoeff.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnorm_vieta : (1 : ℝ) = (f.leadingCoeff.natAbs : ℝ) * (fc.roots.map norm).prod := by
    have h1 := congrArg norm hvieta
    simp only [norm_one, norm_mul, norm_pow, norm_neg, one_pow, one_mul, hnorm_lc] at h1
    rw [multiset_norm_prod] at h1
    exact h1
  have hroot_ann : ∀ r ∈ fc.roots,
      1 < 16 * ‖r‖ ∧ (16 * ‖r‖) ^ n ≤ 65536 * ((n : ℝ) + 1) ^ 3 := by
    intro r hr
    have hfr : fc.IsRoot r := Polynomial.isRoot_of_mem_roots hr
    have hfr_aeval : Polynomial.aeval r f = 0 := by
      simpa [fc, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hfr
    have hF_aeval : Polynomial.aeval r (catalanSqPoly n) = 0 := by
      have hmap := (intPoly_props n).2.2.2.2.2
      rw [← hmap]
      have hEq : Polynomial.aeval r ((∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k).map (Int.castRingHom ℚ)) =
          Polynomial.aeval r (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1
      rw [hEq, ← hfg, map_mul, hfr_aeval, zero_mul]
    exact theory_annulus hn hF_aeval
  set S : Multiset ℝ := fc.roots.map (fun r => 16 * ‖r‖)
  have hS_card : S.card = f.natDegree := by simp [S, hcard]
  have hS_prod : S.prod = (16 : ℝ) ^ f.natDegree * (fc.roots.map norm).prod := by
    have hmul : S = fc.roots.map (fun r => (16 : ℝ) * ‖r‖) := rfl
    rw [hmul, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  have hS_eq : (f.leadingCoeff.natAbs : ℝ) * S.prod = (16 : ℝ) ^ f.natDegree := by
    rw [hS_prod]
    calc (f.leadingCoeff.natAbs : ℝ) * ((16 : ℝ) ^ f.natDegree * (fc.roots.map norm).prod)
        = (16 : ℝ) ^ f.natDegree * ((f.leadingCoeff.natAbs : ℝ) * (fc.roots.map norm).prod) := by ring
      _ = (16 : ℝ) ^ f.natDegree * 1 := by rw [← hnorm_vieta]
      _ = (16 : ℝ) ^ f.natDegree := mul_one _
  have hS_gt1 : (1 : ℝ) < S.prod := by
    apply multiset_prod_gt_one
    · intro h0
      have : S.card = 0 := by simp [h0]
      omega
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact (hroot_ann r hr).1
  have hlc_lt : f.leadingCoeff.natAbs < 16 ^ f.natDegree := by
    have hR : ((f.leadingCoeff.natAbs : ℕ) : ℝ) < ((16 ^ f.natDegree : ℕ) : ℝ) := by
      push_cast
      have hposR : (0 : ℝ) < (f.leadingCoeff.natAbs : ℝ) := by exact_mod_cast hlc_pos
      nlinarith
    exact Nat.cast_lt.mp hR
  have hS_pow_le : S.prod ^ n ≤ (65536 * ((n : ℝ) + 1) ^ 3) ^ f.natDegree := by
    have hpow : S.prod ^ n = (S.map (fun x => x ^ n)).prod := by
      rw [Multiset.prod_map_pow, Multiset.map_id']
    rw [hpow, ← hS_card]
    have hcard_map : S.card = (S.map (fun x => x ^ n)).card := by simp
    rw [hcard_map]
    apply multiset_prod_le_pow
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      positivity
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact (hroot_ann r hr).2
  have hmain_R : ((16 ^ (f.natDegree * n) : ℕ) : ℝ) ≤
      ((f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree : ℕ) : ℝ) := by
    push_cast
    rw [pow_mul, ← hS_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left hS_pow_le (by positivity)
  exact ⟨hlc_pos, hlc_lt, Nat.cast_le.mp hmain_R⟩

private theorem degree_lower_bernoulli {n d : ℕ} (hd : 1 ≤ d)
    (hbound : 16 ^ (d * n) ≤ (16 ^ d - 1) ^ n * (65536 * (n + 1) ^ 3) ^ d) :
    2 ^ (n / (16 ^ d - 1)) ≤ (65536 * (n + 1) ^ 3) ^ d := by
  have h16 : 2 ≤ 16 ^ d := by
    have : 16 ^ 1 ≤ 16 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  set m := 16 ^ d - 1
  have hm1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = 16 ^ d := by omega
  have hstep : ∀ k : ℕ, (m + k) * m ^ k ≤ (m + 1) ^ k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (m + 1) * ((m + k) * m ^ k) ≤ (m + 1) * ((m + 1) ^ k * m) :=
        Nat.mul_le_mul_left (m + 1) ih
      have h2 : (m + (k + 1)) * m ^ (k + 1) ≤ (m + 1) * ((m + k) * m ^ k) := by
        calc (m + (k + 1)) * m ^ (k + 1)
            = (m ^ 2 + k * m + m) * m ^ k := by ring
          _ ≤ (m ^ 2 + k * m + m + k) * m ^ k := Nat.mul_le_mul_right (m ^ k) (by omega)
          _ = (m + 1) * ((m + k) * m ^ k) := by ring
      calc (m + (k + 1)) * m ^ (k + 1)
          ≤ (m + 1) * ((m + 1) ^ k * m) := h2.trans h1
        _ = (m + 1) ^ (k + 1) * m := by ring
  have h2m : 2 * m ^ m ≤ (m + 1) ^ m := by
    have h := hstep m
    have h' : (2 * m ^ m) * m ≤ (m + 1) ^ m * m := by
      calc (2 * m ^ m) * m = (m + m) * m ^ m := by ring
        _ ≤ (m + 1) ^ m * m := h
    exact Nat.le_of_mul_le_mul_right h' (by omega)
  set q := n / m
  have hq_pow : 2 ^ q * m ^ (m * q) ≤ (m + 1) ^ (m * q) := by
    calc 2 ^ q * m ^ (m * q)
        = (2 * m ^ m) ^ q := by rw [mul_pow, pow_mul]
      _ ≤ ((m + 1) ^ m) ^ q := Nat.pow_le_pow_left h2m q
      _ = (m + 1) ^ (m * q) := by rw [← pow_mul]
  have hrem : m * q ≤ n := Nat.mul_div_le n m
  have hrem_pow : m ^ (n - m * q) ≤ (m + 1) ^ (n - m * q) :=
    Nat.pow_le_pow_left (by omega) (n - m * q)
  have hfull : 2 ^ q * m ^ n ≤ (m + 1) ^ n := by
    have h1 := Nat.mul_le_mul hq_pow hrem_pow
    have h2 : m ^ (m * q) * m ^ (n - m * q) = m ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hrem]
    have h3 : (m + 1) ^ (m * q) * (m + 1) ^ (n - m * q) = (m + 1) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hrem]
    calc 2 ^ q * m ^ n
        = (2 ^ q * m ^ (m * q)) * m ^ (n - m * q) := by rw [mul_assoc, h2]
      _ ≤ (m + 1) ^ (m * q) * (m + 1) ^ (n - m * q) := h1
      _ = (m + 1) ^ n := h3
  have h16dn : (m + 1) ^ n = 16 ^ (d * n) := by rw [hm_succ, pow_mul]
  have hcomb : 2 ^ q * m ^ n ≤ (65536 * (n + 1) ^ 3) ^ d * m ^ n := by
    calc 2 ^ q * m ^ n ≤ 16 ^ (d * n) := h16dn ▸ hfull
      _ ≤ m ^ n * (65536 * (n + 1) ^ 3) ^ d := hbound
      _ = (65536 * (n + 1) ^ 3) ^ d * m ^ n := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hcomb (pow_pos (by omega) n)

-- ============================================================================
-- Section 4: Pure Z[X] mod-p^2 Dumas theorem and primes in (n + 1, 2n]
-- ============================================================================

private theorem factorial_not_dvd_sq_of_lt_two_mul {p m : ℕ} (hp : Nat.Prime p)
    (hm : m < 2 * p) : ¬ p ^ 2 ∣ m.factorial := by
  induction m with
  | zero =>
    intro h
    have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) h
    have h2 : 2 ≤ p := hp.two_le
    nlinarith
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro h
    by_cases hpk : p ∣ k + 1
    · obtain ⟨t, ht⟩ := hpk
      have ht1 : t = 1 := by
        have hpos : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | hp'
          · omega
          · exact hp'
        nlinarith
      have hkp : k + 1 = p := by nlinarith
      have hdv : p ∣ k.factorial := by
        rw [hkp, sq] at h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
      have hle : p ≤ k := (Nat.Prime.dvd_factorial hp).mp hdv
      omega
    · have hcop : Nat.Coprime (p ^ 2) (k + 1) :=
        (hp.coprime_iff_not_dvd.mpr hpk).pow_left 2
      exact ih (by omega) (hcop.dvd_of_dvd_mul_left h)

private theorem catalan_prime_interval {n p : ℕ} (hp : Nat.Prime p)
    (hlo : n + 1 < p) (hhi : p ≤ 2 * n) :
    p ∣ catalan n ∧ ¬ p ^ 2 ∣ catalan n ∧
    (∀ k, (p - 1) / 2 < k → k ≤ n → p ∣ catalan k) ∧
    ¬ p ∣ catalan ((p - 1) / 2) := by
  have hp3 : 3 ≤ p := by omega
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hm_eq : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hdiv_range : ∀ k, (p - 1) / 2 < k → k ≤ n → p ∣ catalan k := by
    intro k hkl hku
    have hcb := succ_mul_catalan_eq_centralBinom k
    have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hfac
    have hpdvd : p ∣ (2 * k).factorial := (Nat.Prime.dvd_factorial hp).mpr (by omega)
    rw [← hfac] at hpdvd
    have hndvd_kf : ¬ p ∣ k.factorial := by
      rw [Nat.Prime.dvd_factorial hp]
      omega
    have hpdvd_cb : p ∣ Nat.choose (2 * k) k := by
      rcases hp.dvd_mul.mp hpdvd with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h11 | h12
        · exact h11
        · exact absurd h12 hndvd_kf
      · exact absurd h2 hndvd_kf
    change p ∣ k.centralBinom at hpdvd_cb
    rw [← hcb] at hpdvd_cb
    rcases hp.dvd_mul.mp hpdvd_cb with h1 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
    · exact h2
  have hn_div : p ∣ catalan n := hdiv_range n (by omega) le_rfl
  have hn_nsq : ¬ p ^ 2 ∣ catalan n := by
    intro hsq
    have hcb := succ_mul_catalan_eq_centralBinom n
    have hfac := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hfac
    have h1 : p ^ 2 ∣ n.centralBinom := by
      rw [← hcb]
      exact dvd_mul_of_dvd_right hsq (n + 1)
    have h2 : p ^ 2 ∣ (2 * n).factorial := by
      rw [← hfac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
    exact factorial_not_dvd_sq_of_lt_two_mul hp (by omega) h2
  have hndiv_m : ¬ p ∣ catalan ((p - 1) / 2) := by
    set m := (p - 1) / 2
    intro hdvd
    have hcb := succ_mul_catalan_eq_centralBinom m
    have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hfac
    have h1 : p ∣ m.centralBinom := by
      rw [← hcb]
      exact dvd_mul_of_dvd_right hdvd (m + 1)
    have h2 : p ∣ (2 * m).factorial := by
      rw [← hfac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
    have hle := (Nat.Prime.dvd_factorial hp).mp h2
    omega
  exact ⟨hn_div, hn_nsq, hdiv_range, hndiv_m⟩

private theorem dumas_zero_branch {n p d_p : ℕ} (hp : Nat.Prime p)
    (hd_le : d_p ≤ n)
    (hdiv : ∀ k, n - d_p < k → k ≤ n → p ∣ catalan k)
    {f g : ℤ[X]}
    (hfg : f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k))
    (hdeg : f.natDegree + g.natDegree = n)
    (hf_ndvd : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j := by
  have hcoeffF := (intPoly_props n).1
  have hbounded : ∀ s, s < d_p → s ≤ g.natDegree → (p : ℤ) ^ 2 ∣ g.coeff (g.natDegree - s) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs_lt hs_le
      have hnt_gt : n - d_p < n - s := by omega
      have hnt_le : n - s ≤ n := Nat.sub_le n s
      have hF_dvd : (p : ℤ) ^ 2 ∣ (f * g).coeff (n - s) := by
        rw [hfg, hcoeffF (n - s), if_pos hnt_le]
        obtain ⟨q, hq⟩ := hdiv (n - s) hnt_gt hnt_le
        refine ⟨(q : ℤ) ^ 2, ?_⟩
        push_cast [hq]
        ring
      rw [Polynomial.coeff_mul] at hF_dvd
      have hmem : (f.natDegree, g.natDegree - s) ∈ Finset.HasAntidiagonal.antidiagonal (n - s) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      rw [← Finset.add_sum_erase _ _ hmem] at hF_dvd
      have hrest : (p : ℤ) ^ 2 ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (n - s)).erase (f.natDegree, g.natDegree - s),
          f.coeff x.1 * g.coeff x.2 := by
        apply Finset.dvd_sum
        intro x hx
        have hne : x ≠ (f.natDegree, g.natDegree - s) := Finset.ne_of_mem_erase hx
        have hsumx : x.1 + x.2 = n - s := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        by_cases h1 : f.natDegree < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]; exact dvd_zero _
        · by_cases h2 : g.natDegree < x.2
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]; exact dvd_zero _
          · have hlt : x.1 < f.natDegree := by
              by_contra! hge
              exact hne (Prod.ext (by omega) (by omega))
            set s' := g.natDegree - x.2
            have hgx2 : (p : ℤ) ^ 2 ∣ g.coeff x.2 := by
              have := ih s' (by omega) (by omega) (by omega)
              rwa [show g.natDegree - s' = x.2 by omega] at this
            exact dvd_mul_of_dvd_right hgx2 _
      have hlead : (p : ℤ) ^ 2 ∣ f.leadingCoeff * g.coeff (g.natDegree - s) := by
        have hsub := dvd_sub hF_dvd hrest
        rw [add_sub_cancel_right] at hsub
        exact hsub
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop : IsCoprime ((p : ℤ) ^ 2) f.leadingCoeff :=
        ((hpZ.coprime_iff_not_dvd).mpr hf_ndvd).pow_left
      exact hcop.dvd_of_dvd_mul_left hlead
  intro j hj
  by_cases hjle : j ≤ g.natDegree
  · set t := g.natDegree - j
    have := hbounded t (by omega) (by omega)
    rwa [show g.natDegree - t = j by omega] at this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

private theorem dumas_mod_p_sq {n p d_p : ℕ} (hp : Nat.Prime p)
    (hd_p : 1 ≤ d_p) (hd_le : d_p ≤ n)
    (hdiv : ∀ k, n - d_p < k → k ≤ n → p ∣ catalan k)
    (hndiv : ¬ p ∣ catalan (n - d_p))
    (hnsq : ¬ p ^ 2 ∣ catalan n)
    {f g : ℤ[X]}
    (hfg : f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k))
    (hf0 : f.coeff 0 = 1) (hg0 : g.coeff 0 = 1)
    (hdeg : f.natDegree + g.natDegree = n) :
    (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
    (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
    (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
      ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
      d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree) := by
  by_cases hfa : ¬ (p : ℤ) ∣ f.leadingCoeff
  · exact Or.inl ⟨hfa, dumas_zero_branch hp hd_le hdiv hfg hdeg hfa⟩
  push Not at hfa
  by_cases hgb : ¬ (p : ℤ) ∣ g.leadingCoeff
  · refine Or.inr (Or.inl ⟨hgb, ?_⟩)
    exact dumas_zero_branch hp hd_le hdiv (by rw [mul_comm, hfg]) (by omega) hgb
  push Not at hgb
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hlc_mul : f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 := by
    rw [← Polynomial.leadingCoeff_mul, hfg, (intPoly_props n).2.2.1]
  have hnot_p3 : ¬ (p : ℤ) ^ 3 ∣ (catalan n : ℤ) ^ 2 := by
    intro h3
    have hnat : p ^ 3 ∣ catalan n ^ 2 := by exact_mod_cast h3
    obtain ⟨q, hq⟩ := hdiv n (by omega) le_rfl
    have hq_ndvd : ¬ p ∣ q := fun h => hnsq (by rw [hq, sq]; exact mul_dvd_mul_left p h)
    have hq2 : p ∣ q ^ 2 := by
      rw [hq, mul_pow, show p ^ 3 = p ^ 2 * p by ring] at hnat
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hnat
    exact hq_ndvd (hp.dvd_of_dvd_pow hq2)
  have hfa2 : ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff := by
    intro h2
    apply hnot_p3
    rw [← hlc_mul, show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) by ring]
    exact mul_dvd_mul h2 hgb
  have hgb2 : ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff := by
    intro h2
    apply hnot_p3
    rw [← hlc_mul, show (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 by ring]
    exact mul_dvd_mul hfa h2
  have : Fact p.Prime := ⟨hp⟩
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set fp := f.map φ
  set gp := g.map φ
  set F := ∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k
  set Fp := F.map φ
  have hfp_ne : fp ≠ 0 := by
    intro h
    have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
    simp [fp, hf0] at h0
  have hgp_ne : gp ≠ 0 := by
    intro h
    have h0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h
    simp [gp, hg0] at h0
  have hF_eq : Fp = fp * gp := by
    simp [Fp, fp, gp, ← Polynomial.map_mul, hfg, F]
  have hcoeffF : ∀ m, F.coeff m = if m ≤ n then (catalan m : ℤ) ^ 2 else 0 := (intPoly_props n).1
  have hFp_deg : Fp.natDegree = n - d_p := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [Fp, Polynomial.coeff_map, hcoeffF k]
      split_ifs with hkn
      · have hpk := hdiv k hk hkn
        obtain ⟨q, hq⟩ := hpk
        simp [φ, hq]
      · simp
    · apply Polynomial.le_natDegree_of_ne_zero
      simp only [Fp, Polynomial.coeff_map, hcoeffF (n - d_p), if_pos (Nat.sub_le n d_p)]
      intro h0
      have h0' : ((catalan (n - d_p) : ZMod p) ^ 2) = 0 := by simpa [φ] using h0
      have h0'' : (catalan (n - d_p) : ZMod p) = 0 := sq_eq_zero_iff.mp h0'
      exact hndiv ((ZMod.natCast_eq_zero_iff (catalan (n - d_p)) p).mp h0'')
  have hfp_le : fp.natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
  have hgp_le : gp.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
  have hsum_red : fp.natDegree + gp.natDegree = n - d_p := by
    rw [← Polynomial.natDegree_mul hfp_ne hgp_ne, ← hF_eq, hFp_deg]
  set a := f.natDegree - fp.natDegree
  set b := g.natDegree - gp.natDegree
  have hab : a + b = d_p := by omega
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    have hEq : fp.natDegree = f.natDegree := by omega
    have hlc_fp : fp.coeff f.natDegree ≠ 0 := by
      rw [← hEq]; exact Polynomial.leadingCoeff_ne_zero.mpr hfp_ne
    simp only [fp, Polynomial.coeff_map] at hlc_fp
    apply hlc_fp
    change ((f.leadingCoeff : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff p).mpr hfa
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hEq : gp.natDegree = g.natDegree := by omega
    have hlc_gp : gp.coeff g.natDegree ≠ 0 := by
      rw [← hEq]; exact Polynomial.leadingCoeff_ne_zero.mpr hgp_ne
    simp only [gp, Polynomial.coeff_map] at hlc_gp
    apply hlc_gp
    change ((g.leadingCoeff : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd g.leadingCoeff p).mpr hgb
  have hfp_dvd : ∀ i, f.natDegree - a < i → (p : ℤ) ∣ f.coeff i := by
    intro i hi
    have hzero : fp.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [fp, Polynomial.coeff_map] at hzero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) p).mp hzero
  have hgp_dvd : ∀ j, g.natDegree - b < j → (p : ℤ) ∣ g.coeff j := by
    intro j hj
    have hzero : gp.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [gp, Polynomial.coeff_map] at hzero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff j) p).mp hzero
  have hfp_ndvd : ¬ (p : ℤ) ∣ f.coeff (f.natDegree - a) := by
    intro hd
    have hlc_fp : fp.coeff fp.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfp_ne
    apply hlc_fp
    rw [show fp.natDegree = f.natDegree - a by omega]
    simp only [fp, Polynomial.coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hgp_ndvd : ¬ (p : ℤ) ∣ g.coeff (g.natDegree - b) := by
    intro hd
    have hlc_gp : gp.coeff gp.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgp_ne
    apply hlc_gp
    rw [show gp.natDegree = g.natDegree - b by omega]
    simp only [gp, Polynomial.coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have h_not_lt : ∀ (u v : ℤ[X]) (au bv : ℕ),
      u * v = F → u.natDegree + v.natDegree = n →
      1 ≤ au → au < bv → au + bv = d_p →
      au ≤ u.natDegree → bv ≤ v.natDegree →
      (∀ i, u.natDegree - au < i → (p : ℤ) ∣ u.coeff i) →
      (∀ j, v.natDegree - bv < j → (p : ℤ) ∣ v.coeff j) →
      ¬ (p : ℤ) ∣ u.coeff (u.natDegree - au) →
      ¬ (p : ℤ) ^ 2 ∣ v.leadingCoeff → False := by
    intro u v au bv huv hduv hau_pos hlt hsum_ab hau_le hbv_le hu_d hv_d hu_nd hv_nsq
    have hF_dvd : (p : ℤ) ^ 2 ∣ (u * v).coeff (n - au) := by
      rw [huv, hcoeffF (n - au), if_pos (Nat.sub_le n au)]
      obtain ⟨q, hq⟩ := hdiv (n - au) (by omega) (Nat.sub_le n au)
      refine ⟨(q : ℤ) ^ 2, ?_⟩
      push_cast [hq]; ring
    rw [Polynomial.coeff_mul] at hF_dvd
    have hmem : (u.natDegree - au, v.natDegree) ∈ Finset.HasAntidiagonal.antidiagonal (n - au) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem] at hF_dvd
    have hrest : (p : ℤ) ^ 2 ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (n - au)).erase (u.natDegree - au, v.natDegree),
        u.coeff x.1 * v.coeff x.2 := by
      apply Finset.dvd_sum
      intro x hx
      have hne : x ≠ (u.natDegree - au, v.natDegree) := Finset.ne_of_mem_erase hx
      have hsumx : x.1 + x.2 = n - au := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      by_cases h1 : u.natDegree < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]; exact dvd_zero _
      · by_cases h2 : v.natDegree < x.2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]; exact dvd_zero _
        · have hx1_gt : u.natDegree - au < x.1 := by
            by_contra! hle
            exact hne (Prod.ext (by omega) (by omega))
          have hx2_gt : v.natDegree - bv < x.2 := by omega
          rw [sq]
          exact mul_dvd_mul (hu_d x.1 hx1_gt) (hv_d x.2 hx2_gt)
    have hterm : (p : ℤ) ^ 2 ∣ u.coeff (u.natDegree - au) * v.leadingCoeff := by
      have hsub := dvd_sub hF_dvd hrest
      rw [add_sub_cancel_right] at hsub
      exact hsub
    have hcop : IsCoprime ((p : ℤ) ^ 2) (u.coeff (u.natDegree - au)) :=
      ((hpZ.coprime_iff_not_dvd).mpr hu_nd).pow_left
    exact hv_nsq (hcop.dvd_of_dvd_mul_left hterm)
  have ha_eq_b : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_not_lt f g a b hfg hdeg ha_pos hlt hab (by omega) (by omega) hfp_dvd hgp_dvd hfp_ndvd hgb2
    · exact h_not_lt g f b a (by rw [mul_comm, hfg]) (by omega) hb_pos hgt (by omega) (by omega) (by omega) hgp_dvd hfp_dvd hgp_ndvd hfa2
  refine Or.inr (Or.inr ⟨⟨a, by omega⟩, hfa, hgb, hfa2, hgb2, by omega, by omega⟩)

-- ============================================================================
-- Section 5: Universal elimination of linear factors (2 <= deg f for n >= 2)
-- ============================================================================

private theorem linear_tail (n : ℕ) (hn : 457 ≤ n) :
    15 ^ n * (65536 * (n + 1) ^ 3) < 16 ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : 15 ^ 228 * 2432000 < 16 ^ 228 := by norm_num
    have h2 : 15 ^ 229 * 2594000 < 16 ^ 229 := by norm_num
    have h3 : 65536 * (457 + 1) ^ 3 ≤ 2432000 * 2594000 := by norm_num
    have h457 : (457 : ℕ) = 228 + 229 := by norm_num
    calc 15 ^ 457 * (65536 * (457 + 1) ^ 3)
        ≤ 15 ^ 457 * (2432000 * 2594000) := Nat.mul_le_mul_left _ h3
      _ = (15 ^ 228 * 2432000) * (15 ^ 229 * 2594000) := by
          rw [h457, pow_add, mul_mul_mul_comm]
      _ < 16 ^ 228 * 16 ^ 229 := Nat.mul_lt_mul'' h1 h2
      _ = 16 ^ 457 := by rw [h457, pow_add]
  | succ k hk ih =>
    have hcube : 15 * (k + 2) ^ 3 ≤ 16 * (k + 1) ^ 3 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hexp : 16 * (457 + t + 1) ^ 3 = 15 * (457 + t + 2) ^ 3 +
          (t ^ 3 + 1329 * t ^ 2 + 588027 * t + 86611907) := by ring
      omega
    calc 15 ^ (k + 1) * (65536 * (k + 1 + 1) ^ 3)
        = 15 ^ k * 65536 * (15 * (k + 2) ^ 3) := by ring
      _ ≤ 15 ^ k * 65536 * (16 * (k + 1) ^ 3) := by gcongr
      _ = 16 * (15 ^ k * (65536 * (k + 1) ^ 3)) := by ring
      _ < 16 * 16 ^ k := by omega
      _ = 16 ^ (k + 1) := by ring

private theorem fold_check_extract (step : ℕ → ℕ → ℕ → ℕ) (xs : List ℕ) (n : ℕ)
    (hn2 : 2 ≤ n) (hn : n < xs.length) :
    let run : List ℕ → (ℕ × ℕ × Bool) → (ℕ × ℕ × Bool) :=
      fun l st => l.foldl (fun s c =>
        match s with
        | (k, acc, ok) =>
          let a := step k acc c
          (k + 1, a, if ok then (k < 2 || a != 0) else false)) st
    (run xs (0, 0, true)).2.2 = true →
    (run (xs.take (n + 1)) (0, 0, true)).2.1 ≠ 0 := by
  intro run hok
  have hfalse : ∀ l (k a : ℕ), (run l (k, a, false)).2.2 = false := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro k a
      exact ih (k + 1) (step k a c)
  have hsplit : xs = xs.take (n + 1) ++ xs.drop (n + 1) := (List.take_append_drop (n + 1) xs).symm
  have hrun_app : run xs (0, 0, true) = run (xs.drop (n + 1)) (run (xs.take (n + 1)) (0, 0, true)) := by
    dsimp only [run]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
  have htake_ok : (run (xs.take (n + 1)) (0, 0, true)).2.2 = true := by
    by_contra h
    have hf : (run (xs.take (n + 1)) (0, 0, true)).2.2 = false := Bool.eq_false_iff.mpr h
    have hst : run (xs.take (n + 1)) (0, 0, true) =
        ((run (xs.take (n + 1)) (0, 0, true)).1, (run (xs.take (n + 1)) (0, 0, true)).2.1, false) := by
      cases hr : run (xs.take (n + 1)) (0, 0, true) with
      | mk fst snd =>
        cases snd with
        | mk a b =>
          simp [hr] at hf
          simp [hf]
    rw [hrun_app, hst, hfalse] at hok
    exact Bool.false_ne_true hok
  have hlen_idx : ∀ l (k a : ℕ) (b : Bool), (run l (k, a, b)).1 = k + l.length := by
    intro l
    induction l with
    | nil => intro _ _ _; simp [run]
    | cons c cs ih =>
      intro k a b
      dsimp only [run] at ih ⊢
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]; omega
  have htake_snoc : xs.take (n + 1) = xs.take n ++ [xs[n]] := List.take_succ_eq_append_getElem hn
  rw [htake_snoc] at htake_ok ⊢
  dsimp only [run] at htake_ok ⊢
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at htake_ok ⊢
  set st := (xs.take n).foldl (fun (s : ℕ × ℕ × Bool) c =>
    match s with
    | (k, acc, ok) =>
      let a := step k acc c
      (k + 1, a, if ok then (k < 2 || a != 0) else false)) (0, 0, true)
  have hst1 : st.1 = n := by
    have := hlen_idx (xs.take n) 0 0 true
    simpa [run, st, List.length_take, Nat.min_eq_left (by omega : n ≤ xs.length)] using this
  rcases hst_eq : st with ⟨k0, a0, ok0⟩
  rw [hst_eq] at hst1
  simp only at hst1
  subst hst1
  simp only [hst_eq] at htake_ok ⊢
  cases ok0 with
  | false => simp at htake_ok
  | true =>
    simp only [↓reduceIte] at htake_ok
    have hlt_false : (decide (k0 < 2)) = false := by
      rw [decide_eq_false_iff_not]; omega
    simp only [hlt_false, Bool.false_or, bne_iff_ne, ne_eq] at htake_ok
    exact htake_ok

private theorem chunk_stitch (f : List ℕ → (ℕ × ℕ × Bool) → (ℕ × ℕ × Bool))
    (chunks : List (List ℕ)) (row : List ℕ)
    (hclen : chunks.length = 12)
    (hrow0 : row.getD 0 0 = 0)
    (hstep : ∀ bi < 12,
      f (chunks.getD bi []) (40 * bi, row.getD bi 0, true) =
      (40 * (bi + 1) - (if bi = 11 then 23 else 0), row.getD (bi + 1) 0, true)) :
    (chunks.foldl (fun st ch => f ch st) (0, 0, true)).2.2 = true := by
  have hpref : ∀ j ≤ 12,
      (chunks.take j).foldl (fun st ch => f ch st) (0, 0, true) =
      (if j = 12 then 457 else 40 * j, row.getD j 0, true) := by
    intro j
    induction j with
    | zero => intro _; simp; rw [← List.getD_eq_getElem?_getD, hrow0]
    | succ j ih =>
      intro hj
      have hj12 : j < 12 := by omega
      have hsnoc : chunks.take (j + 1) = chunks.take j ++ [chunks[j]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hget : chunks[j]'(by omega) = chunks.getD j [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < chunks.length)]
      rw [hsnoc, hget, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      rw [if_neg (by omega : j ≠ 12), hstep j hj12]
      by_cases hj11 : j = 11
      · subst hj11; simp
      · simp [hj11, show j + 1 ≠ 12 by omega]
  have h12 := hpref 12 le_rfl
  rw [List.take_of_length_le (by omega : chunks.length ≤ 12)] at h12
  rw [h12]

private theorem mod2063_from_chunks (chunks : List (List ℕ)) (starts : List (List ℕ)) (n m : ℕ)
    (hn2 : 2 ≤ n) (hn : n < 457) (hm1 : 1 ≤ m) (hm15 : m ≤ 15)
    (hlen_chunks : (chunks.map List.length).sum = 457)
    (hclen : chunks.length = 12)
    (hch_40 : ((List.range 11).all (fun i => (chunks.getD i []).length == 40)) = true)
    (hch_le40 : (chunks.all (fun ch => ch.length ≤ 40)) = true)
    (hc0_chunk : (chunks.getD 0 []).getD 0 0 = 1)
    (hcrec_chunk : ((List.range 12).all (fun bi => (List.range 40).all (fun oi =>
      let k := bi * 40 + oi
      !(k < 456) ||
        (((k + 2) * (chunks.getD ((k + 1) / 40) []).getD ((k + 1) % 40) 0) % 2063 ==
         (2 * (2 * k + 1) * (chunks.getD (k / 40) []).getD (k % 40) 0) % 2063)))) = true)
    (hstarts0 : ((List.range 15).all (fun j => (starts.getD j []).getD 0 0 == 0)) = true)
    (hstarts_step : ((List.range 15).all (fun j =>
      let mj := j + 1
      let row := starts.getD j []
      (List.range 12).all (fun bi =>
        let res := (chunks.getD bi []).foldl (fun s c =>
          match s with
          | (k, acc, ok) =>
            let a := (mj * acc + (if k % 2 = 0 then 1 else 2062) * c * c) % 2063
            (k + 1, a, if ok then (k < 2 || a != 0) else false)) (40 * bi, row.getD bi 0, true)
        res == (40 * (bi + 1) - (if bi = 11 then 23 else 0), row.getD (bi + 1) 0, true)))) = true) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (m : ℤ) ^ (n - k)) ≠ 0 := by
  set c2063 : List ℕ := chunks.flatten
  have hlen : c2063.length = 457 := by
    simpa [c2063, List.length_flatten] using hlen_chunks
  have hch_len : ∀ i, i + 1 < chunks.length → (chunks.getD i []).length = 40 := by
    intro i hi
    have hmem : i ∈ List.range 11 := List.mem_range.mpr (by omega)
    have := List.all_eq_true.mp hch_40 i hmem
    simpa [beq_iff_eq] using this
  have hch_le : ∀ ch ∈ chunks, ch.length ≤ 40 := by
    intro ch hch
    have := List.all_eq_true.mp hch_le40 ch hch
    simpa using this
  have hget40 : ∀ k, k < 457 → c2063.getD k 0 = (chunks.getD (k / 40) []).getD (k % 40) 0 := by
    intro k hk
    have hgo : ∀ (cs : List (List ℕ)), (∀ i, i + 1 < cs.length → (cs.getD i []).length = 40) →
        (∀ ch ∈ cs, ch.length ≤ 40) → ∀ r, r < cs.flatten.length →
        cs.flatten.getD r 0 = (cs.getD (r / 40) []).getD (r % 40) 0 := by
      intro cs
      induction cs with
      | nil => intro _ _ r hr; simp at hr
      | cons ch rest ih =>
        intro h40 hle r hr
        simp only [List.flatten_cons] at hr ⊢
        by_cases hrest : rest = []
        · subst hrest
          simp only [List.flatten_nil, List.append_nil] at hr ⊢
          have hch_le40 : ch.length ≤ 40 := hle ch (by simp)
          have hr40 : r < 40 := by omega
          simp [Nat.div_eq_of_lt hr40, Nat.mod_eq_of_lt hr40]
        · have hrest_pos : 0 < rest.length := List.length_pos_of_ne_nil hrest
          have hch40 : ch.length = 40 := by
            have := h40 0 (by simp; omega)
            simpa using this
          by_cases hr40 : r < 40
          · have hlt : r < ch.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            simp [Nat.div_eq_of_lt hr40, Nat.mod_eq_of_lt hr40]
          · have hge : ch.length ≤ r := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ← List.getD_eq_getElem?_getD, hch40]
            have hrem_lt : r - 40 < rest.flatten.length := by
              rw [List.length_append, hch40] at hr
              omega
            have hih := ih (fun i hi => by
              have := h40 (i + 1) (by simp; omega); simpa using this)
              (fun c hc => hle c (by simp [hc]))
              (r - 40) hrem_lt
            rw [hih, show r / 40 = (r - 40) / 40 + 1 by omega, show r % 40 = (r - 40) % 40 by omega]
            rfl
    have hflt : k < chunks.flatten.length := by
      change k < c2063.length
      omega
    exact hgo chunks hch_len hch_le k hflt
  have hprime : Nat.Prime 2063 := by norm_num
  have : Fact (Nat.Prime 2063) := ⟨hprime⟩
  have hc0 : c2063.getD 0 0 = 1 := by rw [hget40 0 (by omega)]; exact hc0_chunk
  have hcat_mod : ∀ k, k < 457 → (catalan k : ZMod 2063) = (c2063.getD k 0 : ZMod 2063) := by
    intro k
    induction k with
    | zero => intro _; rw [hc0]; simp
    | succ k ih =>
      intro hk
      have hbi : k / 40 ∈ List.range 12 := List.mem_range.mpr (by omega)
      have hoi : k % 40 ∈ List.range 40 := List.mem_range.mpr (Nat.mod_lt k (by omega))
      have h1 := List.all_eq_true.mp hcrec_chunk (k / 40) hbi
      have h2 := List.all_eq_true.mp h1 (k % 40) hoi
      have hk_eq : k / 40 * 40 + k % 40 = k := by omega
      simp only [hk_eq, show (decide (k < 456)) = true from decide_eq_true (by omega),
        Bool.not_true, Bool.false_or, beq_iff_eq] at h2
      rw [← hget40 (k + 1) hk, ← hget40 k (by omega)] at h2
      have hcast : (((k + 2) * c2063.getD (k + 1) 0 : ℕ) : ZMod 2063) =
          ((2 * (2 * k + 1) * c2063.getD k 0 : ℕ) : ZMod 2063) := by
        have h := congrArg (Nat.cast (R := ZMod 2063)) h2
        simpa [ZMod.natCast_mod] using h
      have hcat_eq : (((k + 2) * catalan (k + 1) : ℕ) : ZMod 2063) =
          ((2 * (2 * k + 1) * catalan k : ℕ) : ZMod 2063) := by
        rw [catalan_recurrence k]
      push_cast at hcast hcat_eq
      rw [ih (by omega)] at hcat_eq
      have hmul : ((k + 2 : ℕ) : ZMod 2063) * (catalan (k + 1) : ZMod 2063) =
          ((k + 2 : ℕ) : ZMod 2063) * (c2063.getD (k + 1) 0 : ZMod 2063) := by
        push_cast; rw [hcat_eq, ← hcast]
      have hne0 : ((k + 2 : ℕ) : ZMod 2063) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff (k + 2) 2063).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact mul_left_cancel₀ hne0 hmul
  let step : ℕ → ℕ → ℕ → ℕ := fun k acc c =>
    (m * acc + (if k % 2 = 0 then 1 else 2062) * c * c) % 2063
  let runM : List ℕ → (ℕ × ℕ × Bool) → (ℕ × ℕ × Bool) := fun l st =>
    l.foldl (fun s c =>
      match s with
      | (k, acc, ok) =>
        let a := step k acc c
        (k + 1, a, if ok then (k < 2 || a != 0) else false)) st
  have hfold_flat : ∀ (l : List (List ℕ)) (st : ℕ × ℕ × Bool),
      runM l.flatten st = l.foldl (fun s ch => runM ch s) st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons ch rest ih =>
      intro st
      simp only [List.flatten_cons, List.foldl_cons]
      dsimp only [runM] at ih ⊢
      rw [List.foldl_append]
      exact ih _
  have hm_chunk_ok : (chunks.foldl (fun s ch => runM ch s) (0, 0, true)).2.2 = true := by
    have hmem_m : m - 1 ∈ List.range 15 := List.mem_range.mpr (by omega)
    have hrow0 : (starts.getD (m - 1) []).getD 0 0 = 0 := by
      have := List.all_eq_true.mp hstarts0 (m - 1) hmem_m
      simpa [beq_iff_eq] using this
    have hrow_all := List.all_eq_true.mp hstarts_step (m - 1) hmem_m
    apply chunk_stitch runM chunks (starts.getD (m - 1) []) hclen hrow0
    intro bi hbi
    have hbi_mem : bi ∈ List.range 12 := List.mem_range.mpr hbi
    have hEq := List.all_eq_true.mp hrow_all bi hbi_mem
    rw [show m - 1 + 1 = m by omega] at hEq
    simpa [runM, step, beq_iff_eq] using hEq
  have hm_ok : (runM c2063 (0, 0, true)).2.2 = true := by
    rw [show c2063 = chunks.flatten from rfl, hfold_flat]
    exact hm_chunk_ok
  have hrun_ne : (runM (c2063.take (n + 1)) (0, 0, true)).2.1 ≠ 0 :=
    fold_check_extract step c2063 n hn2 (by omega) hm_ok
  have hrun_lt : ∀ l (k a : ℕ) (b : Bool), l ≠ [] → (runM l (k, a, b)).2.1 < 2063 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ _ _ h; exact absurd rfl h
    | append_singleton l c _ =>
      intro k a b _
      dsimp only [runM, step]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ (by decide)
  have hrun_lt2063 : (runM (c2063.take (n + 1)) (0, 0, true)).2.1 < 2063 := by
    apply hrun_lt
    intro hnil
    have h0 := congrArg List.length hnil
    simp [List.length_take, hlen, Nat.min_eq_left (by omega : n + 1 ≤ 457)] at h0
  have hrun_eq_sum : ∀ r, r < 457 →
      (((runM (c2063.take (r + 1)) (0, 0, true)).2.1 : ℕ) : ZMod 2063) =
      ∑ k ∈ Finset.range (r + 1), (-1 : ZMod 2063) ^ k * (catalan k : ZMod 2063) ^ 2 * (m : ZMod 2063) ^ (r - k) := by
    intro r
    induction r with
    | zero =>
      intro _
      have htake1 : c2063.take 1 = [c2063.getD 0 0] := by
        have hsnoc := List.take_succ_eq_append_getElem (show 0 < c2063.length by omega)
        have hget0 : c2063[0]'(by omega) = c2063.getD 0 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < c2063.length by omega)]
        simpa [hget0] using hsnoc
      rw [htake1, hc0]
      norm_num [runM, step]
    | succ r ih =>
      intro hr
      have hlen_idx : ∀ l (k a : ℕ) (b : Bool), (runM l (k, a, b)).1 = k + l.length := by
        intro l
        induction l with
        | nil => intro _ _ _; simp [runM]
        | cons c cs ih' =>
          intro k a b
          dsimp only [runM] at ih' ⊢
          simp only [List.foldl_cons, List.length_cons]
          rw [ih']; omega
      have hsnoc : c2063.take (r + 1 + 1) = c2063.take (r + 1) ++ [c2063[r + 1]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hget : c2063[r + 1]'(by omega) = c2063.getD (r + 1) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r + 1 < c2063.length)]
      rw [hsnoc, hget]
      dsimp only [runM]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := runM (c2063.take (r + 1)) (0, 0, true)
      have hst1 : st.1 = r + 1 := by
        have := hlen_idx (c2063.take (r + 1)) 0 0 true
        simpa [st, List.length_take, hlen, Nat.min_eq_left (by omega : r + 1 ≤ 457)] using this
      change (((step st.1 st.2.1 (c2063.getD (r + 1) 0) : ℕ)) : ZMod 2063) = _
      rw [hst1]
      dsimp only [step]
      rw [ZMod.natCast_mod]
      push_cast
      have hst2 : (st.2.1 : ZMod 2063) =
          ∑ k ∈ Finset.range (r + 1), (-1 : ZMod 2063) ^ k * (catalan k : ZMod 2063) ^ 2 * (m : ZMod 2063) ^ (r - k) :=
        ih (by omega)
      rw [hst2, ← hcat_mod (r + 1) hr]
      have hsgn : (if (r + 1) % 2 = 0 then (1 : ZMod 2063) else 2062) = (-1 : ZMod 2063) ^ (r + 1) := by
        rcases Nat.even_or_odd (r + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hmod : (r + 1) % 2 = 0 := by omega
          rw [if_pos hmod, ht, ← two_mul, pow_mul]
          norm_num
        · have hmod : (r + 1) % 2 = 1 := by omega
          rw [if_neg (by omega : (r + 1) % 2 ≠ 0), ht, pow_succ, pow_mul]
          have h2062 : (2062 : ZMod 2063) = -1 := by
            apply eq_neg_of_add_eq_zero_left
            change ((2062 : ℕ) : ZMod 2063) + ((1 : ℕ) : ZMod 2063) = 0
            rw [← Nat.cast_add]
            exact ZMod.natCast_self 2063
          rw [h2062]
          norm_num
      rw [hsgn, Finset.sum_range_succ _ (r + 1), Finset.mul_sum]
      have hsum_eq : ∑ k ∈ Finset.range (r + 1),
          (m : ZMod 2063) * ((-1 : ZMod 2063) ^ k * (catalan k : ZMod 2063) ^ 2 * (m : ZMod 2063) ^ (r - k)) =
          ∑ k ∈ Finset.range (r + 1),
          (-1 : ZMod 2063) ^ k * (catalan k : ZMod 2063) ^ 2 * (m : ZMod 2063) ^ (r + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show r + 1 - k = (r - k) + 1 by omega, pow_succ]
        ring
      rw [hsum_eq, Nat.sub_self, pow_zero, mul_one]
      ring
  intro hzero
  have hzero_mod : ((∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (m : ℤ) ^ (n - k) : ℤ) : ZMod 2063) = 0 := by
    rw [hzero, Int.cast_zero]
  push_cast at hzero_mod
  rw [← hrun_eq_sum n hn] at hzero_mod
  have hdvd := (ZMod.natCast_eq_zero_iff _ 2063).mp hzero_mod
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hrun_ne) hdvd
  omega

private theorem linear_mod_2063 (n m : ℕ) (hn2 : 2 ≤ n) (hn : n < 457)
    (hm1 : 1 ≤ m) (hm15 : m ≤ 15) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (m : ℤ) ^ (n - k)) ≠ 0 := by
  let chunks : List (List ℕ) := [
    [1, 1, 2, 5, 14, 42, 132, 429, 1430, 736, 292, 1022, 1712, 220, 792, 808, 1976, 1744, 562, 429, 1004, 929, 424, 1590, 202, 444, 302, 1438, 48, 595, 1799, 25, 283, 718, 1629, 1087, 213, 1687, 1569, 780],
    [490, 1890, 1683, 1345, 387, 1946, 1171, 1701, 112, 187, 726, 1392, 467, 670, 919, 262, 1129, 1198, 719, 1360, 98, 1048, 1538, 1495, 1716, 519, 1075, 1232, 67, 1559, 816, 1133, 652, 1440, 281, 1699, 1198, 1526, 922, 1659],
    [1241, 1351, 1926, 788, 1179, 2043, 1273, 551, 1541, 835, 1562, 585, 572, 803, 1120, 284, 608, 837, 109, 1626, 55, 1673, 1407, 429, 1161, 1114, 1675, 991, 673, 1455, 779, 385, 2049, 1682, 523, 1318, 1290, 1388, 1252, 1232],
    [1116, 1805, 792, 135, 451, 1979, 269, 322, 1321, 494, 914, 1739, 1309, 1698, 390, 754, 152, 422, 1462, 2013, 680, 1006, 404, 1943, 1090, 1687, 1669, 726, 701, 878, 731, 805, 1894, 1340, 317, 383, 1202, 1472, 1940, 2014],
    [344, 752, 487, 949, 1736, 220, 1638, 1336, 194, 1473, 1280, 1669, 1717, 1758, 1325, 27, 1226, 134, 1903, 53, 1464, 1251, 1209, 693, 1311, 1475, 1495, 687, 172, 726, 883, 1248, 731, 966, 470, 1613, 1104, 69, 1124, 1244],
    [351, 1414, 350, 1147, 519, 78, 1117, 647, 921, 239, 607, 1029, 1501, 2048, 804, 443, 39, 136, 1162, 1278, 1138, 451, 839, 589, 1130, 364, 1201, 1135, 114, 166, 1651, 1635, 424, 204, 1715, 1554, 66, 245, 689, 1862],
    [1050, 747, 1365, 1757, 1798, 1412, 736, 597, 932, 1098, 174, 1576, 1896, 1935, 656, 1835, 177, 464, 69, 1052, 1528, 2014, 2025, 1443, 648, 2050, 1200, 1109, 500, 1072, 1676, 296, 180, 701, 1941, 591, 601, 1456, 491, 642],
    [528, 1179, 1848, 670, 60, 1465, 352, 713, 403, 437, 867, 1910, 1947, 212, 522, 1715, 553, 664, 76, 385, 141, 1176, 1576, 1604, 2042, 1494, 1888, 710, 1304, 1118, 477, 907, 526, 1161, 378, 1087, 1913, 1894, 1720, 143],
    [203, 1167, 482, 1155, 1647, 394, 736, 465, 1005, 1001, 346, 1850, 490, 1210, 446, 1555, 1497, 1103, 1015, 1433, 1000, 146, 810, 899, 1625, 2000, 736, 1224, 613, 1298, 603, 327, 1244, 1773, 443, 84, 820, 627, 469, 596],
    [1014, 1942, 1581, 483, 658, 1911, 1435, 1400, 1837, 1040, 184, 1, 1442, 1321, 1698, 949, 224, 434, 782, 1943, 594, 1643, 1413, 827, 1066, 1821, 587, 1988, 1674, 1846, 1937, 2003, 1131, 297, 1805, 1410, 152, 77, 524, 479],
    [741, 2060, 244, 1626, 2033, 978, 1718, 233, 2008, 1240, 1358, 445, 1294, 1988, 919, 598, 1389, 1262, 1544, 1969, 870, 730, 1388, 44, 554, 1075, 1961, 114, 1320, 272, 1089, 2020, 2025, 1189, 201, 2022, 49, 1354, 1920, 152],
    [634, 91, 1839, 947, 1244, 713, 1984, 1131, 801, 1873, 688, 1045, 532, 2021, 1356, 1063, 1209]
  ]
  let starts : List (List ℕ) := [
    [0, 1253, 1290, 1765, 1237, 646, 721, 2062, 309, 1509, 1748, 1933, 200],
    [0, 1793, 329, 1638, 541, 209, 581, 1364, 1060, 614, 1853, 68, 920],
    [0, 1604, 232, 1440, 1544, 1714, 976, 2011, 186, 1587, 338, 1765, 891],
    [0, 512, 298, 694, 1780, 1046, 518, 412, 689, 458, 481, 2026, 1097],
    [0, 1828, 1220, 1729, 1047, 993, 712, 1982, 908, 683, 1502, 1175, 704],
    [0, 386, 1071, 1124, 637, 321, 604, 1566, 998, 338, 406, 204, 1593],
    [0, 835, 498, 1073, 1828, 1854, 1278, 1364, 320, 358, 1874, 492, 983],
    [0, 396, 1584, 59, 1163, 1298, 1398, 1798, 886, 1734, 1514, 1703, 587],
    [0, 1534, 40, 158, 1431, 1711, 1480, 318, 915, 1753, 1904, 388, 1221],
    [0, 1790, 222, 1108, 1547, 1165, 622, 1431, 318, 23, 1217, 1747, 118],
    [0, 513, 1844, 508, 828, 270, 824, 331, 680, 775, 537, 125, 2014],
    [0, 1331, 1799, 1968, 1357, 1623, 1194, 1120, 1435, 429, 1113, 1873, 1117],
    [0, 1353, 1981, 666, 870, 1801, 801, 464, 1483, 1350, 132, 287, 743],
    [0, 979, 908, 1362, 1626, 1155, 27, 496, 2016, 1386, 1692, 300, 152],
    [0, 1179, 990, 93, 1397, 2059, 1607, 705, 1655, 1813, 1331, 1609, 710]
  ]
  exact mod2063_from_chunks chunks starts n m hn2 hn hm1 hm15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem no_linear_factor {n : ℕ} (hn : 2 ≤ n) {f g : ℤ[X]}
    (hfg : f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k))
    (hf0 : f.coeff 0 = 1) (hd1 : f.natDegree = 1) : False := by
  have ⟨hlc_pos, hlc_lt, hbound⟩ := factor_annulus_bounds (by omega) hfg hf0 (by omega)
  rw [hd1] at hlc_lt hbound
  set a : ℤ := f.leadingCoeff
  have hf_eq : f = C a * X + 1 := by
    ext k
    rcases k with _ | _ | k
    · simp [hf0]
    · simp [a, Polynomial.leadingCoeff, hd1, Polynomial.coeff_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < k + 2 by omega)]
      rw [Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C, Polynomial.coeff_one]
      simp
  have ha_pos : 0 < a := by
    by_contra! ha_le
    have ha_ne : a ≠ 0 := fun h => by simp [a, h] at hlc_pos
    have hneg_pos : (0 : ℚ) < (-a : ℚ) := by exact_mod_cast (show 0 < -a by omega)
    set x : ℚ := 1 / (-a : ℚ)
    have hx_pos : 0 < x := by positivity
    have hfx : Polynomial.aeval x f = 0 := by
      rw [hf_eq]
      simp [x]
      field_simp
      ring
    have hFx : Polynomial.aeval x (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) = 0 := by
      rw [← hfg, map_mul, hfx, zero_mul]
    have hFx_ge : (1 : ℚ) ≤ Polynomial.aeval x (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) := by
      rw [map_sum, Finset.sum_range_succ']
      have htail : (0 : ℚ) ≤ ∑ k ∈ Finset.range n,
          Polynomial.aeval x (C ((catalan (k + 1) : ℤ) ^ 2) * X ^ (k + 1)) := by
        apply Finset.sum_nonneg
        intro k _
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        positivity
      have h0term : Polynomial.aeval x (C ((catalan 0 : ℤ) ^ 2) * X ^ 0) = 1 := by simp
      linarith
    linarith
  set m : ℕ := a.natAbs
  have hm_eq : (m : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
  have hm1 : 1 ≤ m := hlc_pos
  have hm15 : m ≤ 15 := by omega
  by_cases hn457 : 457 ≤ n
  · have htail := linear_tail n hn457
    have hle15 : m ^ n * (65536 * (n + 1) ^ 3) ≤ 15 ^ n * (65536 * (n + 1) ^ 3) := by
      gcongr
    have h1 : 16 ^ n ≤ m ^ n * (65536 * (n + 1) ^ 3) := by simpa using hbound
    omega
  · push Not at hn457
    have hm_q : (m : ℚ) ≠ 0 := by positivity
    set x : ℚ := (-1 : ℚ) / (m : ℚ)
    have hfx : Polynomial.aeval x f = 0 := by
      rw [hf_eq, ← hm_eq]
      simp [x]
      field_simp
      ring
    have hFx : Polynomial.aeval x (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) = 0 := by
      rw [← hfg, map_mul, hfx, zero_mul]
    have hsum_q : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (catalan k : ℚ) ^ 2 * (m : ℚ) ^ (n - k)) = 0 := by
      have hmul : (m : ℚ) ^ n * Polynomial.aeval x
          (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) = 0 := by
        rw [hFx, mul_zero]
      rw [map_sum, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_mul, Polynomial.aeval_C]
      simp only [map_pow, Polynomial.aeval_X, x, div_pow, eq_intCast]
      have hmn : (m : ℚ) ^ n = (m : ℚ) ^ (n - k) * (m : ℚ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hmn]
      field_simp
      push_cast
      ring
    have hsum_z : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (m : ℤ) ^ (n - k)) = 0 := by
      have hcast : ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (catalan k : ℤ) ^ 2 * (m : ℤ) ^ (n - k) : ℤ) : ℚ) =
          ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (catalan k : ℚ) ^ 2 * (m : ℚ) ^ (n - k) := by
        push_cast; rfl
      exact Int.cast_injective (α := ℚ) (hcast.trans (hsum_q.trans Int.cast_zero.symm))
    exact linear_mod_2063 n m hn hn457 hm1 hm15 hsum_z

-- ============================================================================
-- Section 6: Small degrees 1 <= n <= 7 unconditionally irreducible
-- ============================================================================

private theorem catalan_small_values :
    catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧
    catalan 5 = 42 ∧ catalan 6 = 132 ∧ catalan 7 = 429 := by
  have h0 : catalan 0 = 1 := catalan_zero
  have r0 : 2 * catalan 1 = 2 * 1 * catalan 0 := catalan_recurrence 0
  have r1 : 3 * catalan 2 = 2 * 3 * catalan 1 := catalan_recurrence 1
  have r2 : 4 * catalan 3 = 2 * 5 * catalan 2 := catalan_recurrence 2
  have r3 : 5 * catalan 4 = 2 * 7 * catalan 3 := catalan_recurrence 3
  have r4 : 6 * catalan 5 = 2 * 9 * catalan 4 := catalan_recurrence 4
  have r5 : 7 * catalan 6 = 2 * 11 * catalan 5 := catalan_recurrence 5
  have r6 : 8 * catalan 7 = 2 * 13 * catalan 6 := catalan_recurrence 6
  omega

private theorem small_n_irred {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7) :
    Irreducible (catalanSqPoly n) := by
  by_contra hred
  by_cases hn1' : n = 1
  · subst hn1'
    have ⟨_, hdeg, _, hc0, _, hmap⟩ := intPoly_props 1
    have hF_ne : (∑ k ∈ Finset.range (1 + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) ≠ 0 := by
      intro h0
      rw [h0] at hc0
      simp at hc0
    have hdeg1 : (catalanSqPoly 1).degree = 1 := by
      rw [← hmap, Polynomial.degree_map_eq_of_injective Int.cast_injective,
        Polynomial.degree_eq_natDegree hF_ne, hdeg]
      rfl
    exact hred (Polynomial.irreducible_of_degree_eq_one hdeg1)
  have hn2 : 2 ≤ n := by omega
  obtain ⟨f, g, hfg, hf0, hg0, hf1, hfg_le, hsum, _⟩ := gauss_factor_exists hn1 hred
  have hf2 : 2 ≤ f.natDegree := by
    by_contra! hlt
    exact no_linear_factor hn2 hfg hf0 (by omega)
  have hcoeff := fun k => congrArg (fun q : ℤ[X] => q.coeff k) hfg
  have hFcoeff := (intPoly_props n).1
  have ⟨hc1v, hc2v, hc3v, hc4v, hc5v, hc6v, hc7v⟩ := catalan_small_values
  interval_cases n
  · omega
  · omega
  · -- n = 4: f.natDegree = 2, g.natDegree = 2, mod 3
    have hdf : f.natDegree = 2 := by omega
    have hdg : g.natDegree = 2 := by omega
    have hf3 : ∀ k, 2 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hg3 : ∀ k, 2 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3; have h4 := hcoeff 4
    simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 4), if_pos (by omega : 2 ≤ 4),
      if_pos (by omega : 3 ≤ 4), if_pos (by omega : 4 ≤ 4),
      hf3 3 (by omega), hf3 4 (by omega), hg3 3 (by omega), hg3 4 (by omega),
      hc1v, hc2v, hc3v, hc4v,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    have hmod : ∀ (f1 f2 g1 g2 : ZMod 3),
        f1 + g1 = 1 → f2 + f1 * g1 + g2 = 1 → f2 * g1 + f1 * g2 = 1 → f2 * g2 = 1 → False := by
      decide
    apply hmod (f.coeff 1 : ZMod 3) (f.coeff 2 : ZMod 3) (g.coeff 1 : ZMod 3) (g.coeff 2 : ZMod 3)
    · have := congrArg (Int.castRingHom (ZMod 3)) h1
      simp only [map_add, eq_intCast, Int.cast_one] at this; linear_combination this
    · have := congrArg (Int.castRingHom (ZMod 3)) h2
      simp only [map_add, map_mul, eq_intCast, Int.cast_ofNat] at this
      rw [show (4 : ZMod 3) = 1 by decide] at this; linear_combination this
    · have := congrArg (Int.castRingHom (ZMod 3)) h3
      simp only [map_add, map_mul, eq_intCast, Int.cast_ofNat] at this
      rw [show (25 : ZMod 3) = 1 by decide] at this; linear_combination this
    · have := congrArg (Int.castRingHom (ZMod 3)) h4
      simp only [map_mul, eq_intCast, Int.cast_ofNat] at this
      rw [show (196 : ZMod 3) = 1 by decide] at this; linear_combination this
  · -- n = 5: f.natDegree = 2, g.natDegree = 3, mod 5
    have hdf : f.natDegree = 2 := by omega
    have hdg : g.natDegree = 3 := by omega
    have hf3 : ∀ k, 2 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hg4 : ∀ k, 3 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3; have h4 := hcoeff 4; have h5 := hcoeff 5
    simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 5), if_pos (by omega : 2 ≤ 5),
      if_pos (by omega : 3 ≤ 5), if_pos (by omega : 4 ≤ 5), if_pos (by omega : 5 ≤ 5),
      hf3 3 (by omega), hf3 4 (by omega), hf3 5 (by omega), hg4 4 (by omega), hg4 5 (by omega),
      hc1v, hc2v, hc3v, hc4v, hc5v,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4 h5
    norm_num at h1 h2 h3 h4 h5
    have hmod : ∀ (f1 f2 : ZMod 5),
        let g1 : ZMod 5 := 1 - f1
        let g2 : ZMod 5 := 4 - f1 * g1 - f2
        let g3 : ZMod 5 := 0 - f1 * g2 - f2 * g1
        ¬ (f1 * g3 + f2 * g2 = 1 ∧ f2 * g3 = 4) := by
      decide
    have h1' := congrArg (Int.castRingHom (ZMod 5)) h1
    have h2' := congrArg (Int.castRingHom (ZMod 5)) h2
    have h3' := congrArg (Int.castRingHom (ZMod 5)) h3
    have h4' := congrArg (Int.castRingHom (ZMod 5)) h4
    have h5' := congrArg (Int.castRingHom (ZMod 5)) h5
    simp only [map_add, map_mul, eq_intCast, Int.cast_one, Int.cast_ofNat] at h1' h2' h3' h4' h5'
    rw [show (25 : ZMod 5) = 0 by decide] at h3'
    rw [show (196 : ZMod 5) = 1 by decide] at h4'
    rw [show (1764 : ZMod 5) = 4 by decide] at h5'
    have hg1 : (g.coeff 1 : ZMod 5) = 1 - (f.coeff 1 : ZMod 5) := by linear_combination h1'
    have hg2 : (g.coeff 2 : ZMod 5) = 4 - (f.coeff 1 : ZMod 5) * (g.coeff 1 : ZMod 5) - (f.coeff 2 : ZMod 5) := by
      linear_combination h2'
    have hg3 : (g.coeff 3 : ZMod 5) = 0 - (f.coeff 1 : ZMod 5) * (g.coeff 2 : ZMod 5) - (f.coeff 2 : ZMod 5) * (g.coeff 1 : ZMod 5) := by
      linear_combination h3'
    exact hmod (f.coeff 1 : ZMod 5) (f.coeff 2 : ZMod 5)
      ⟨by rw [← hg1, ← hg2, ← hg3]; linear_combination h4',
       by rw [← hg1, ← hg2, ← hg3]; linear_combination h5'⟩
  · -- n = 6: f.natDegree = 2 (mod 17) or f.natDegree = 3 (mod 3)
    have hcases : f.natDegree = 2 ∨ f.natDegree = 3 := by omega
    rcases hcases with hdf | hdf
    · have hdg : g.natDegree = 4 := by omega
      have hf3 : ∀ k, 2 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hg5 : ∀ k, 4 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3
      have h4 := hcoeff 4; have h5 := hcoeff 5; have h6 := hcoeff 6
      simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 6), if_pos (by omega : 2 ≤ 6),
        if_pos (by omega : 3 ≤ 6), if_pos (by omega : 4 ≤ 6), if_pos (by omega : 5 ≤ 6),
        if_pos (by omega : 6 ≤ 6),
        hf3 3 (by omega), hf3 4 (by omega), hf3 5 (by omega), hf3 6 (by omega),
        hg5 5 (by omega), hg5 6 (by omega),
        hc1v, hc2v, hc3v, hc4v, hc5v, hc6v,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4 h5 h6
      norm_num at h1 h2 h3 h4 h5 h6
      have hmod : ∀ (f1 f2 : ZMod 17),
          let g1 : ZMod 17 := 1 - f1
          let g2 : ZMod 17 := 4 - f1 * g1 - f2
          let g3 : ZMod 17 := 8 - f1 * g2 - f2 * g1
          let g4 : ZMod 17 := 9 - f1 * g3 - f2 * g2
          ¬ (f1 * g4 + f2 * g3 = 13 ∧ f2 * g4 = 16) := by
        decide
      have h1' := congrArg (Int.castRingHom (ZMod 17)) h1
      have h2' := congrArg (Int.castRingHom (ZMod 17)) h2
      have h3' := congrArg (Int.castRingHom (ZMod 17)) h3
      have h4' := congrArg (Int.castRingHom (ZMod 17)) h4
      have h5' := congrArg (Int.castRingHom (ZMod 17)) h5
      have h6' := congrArg (Int.castRingHom (ZMod 17)) h6
      simp only [map_add, map_mul, eq_intCast, Int.cast_one, Int.cast_ofNat] at h1' h2' h3' h4' h5' h6'
      rw [show (25 : ZMod 17) = 8 by decide] at h3'
      rw [show (196 : ZMod 17) = 9 by decide] at h4'
      rw [show (1764 : ZMod 17) = 13 by decide] at h5'
      rw [show (17424 : ZMod 17) = 16 by decide] at h6'
      have hg1 : (g.coeff 1 : ZMod 17) = 1 - (f.coeff 1 : ZMod 17) := by linear_combination h1'
      have hg2 : (g.coeff 2 : ZMod 17) = 4 - (f.coeff 1 : ZMod 17) * (g.coeff 1 : ZMod 17) - (f.coeff 2 : ZMod 17) := by
        linear_combination h2'
      have hg3 : (g.coeff 3 : ZMod 17) = 8 - (f.coeff 1 : ZMod 17) * (g.coeff 2 : ZMod 17) - (f.coeff 2 : ZMod 17) * (g.coeff 1 : ZMod 17) := by
        linear_combination h3'
      have hg4 : (g.coeff 4 : ZMod 17) = 9 - (f.coeff 1 : ZMod 17) * (g.coeff 3 : ZMod 17) - (f.coeff 2 : ZMod 17) * (g.coeff 2 : ZMod 17) := by
        linear_combination h4'
      exact hmod (f.coeff 1 : ZMod 17) (f.coeff 2 : ZMod 17)
        ⟨by rw [← hg1, ← hg2, ← hg3, ← hg4]; linear_combination h5',
         by rw [← hg1, ← hg2, ← hg3, ← hg4]; linear_combination h6'⟩
    · have hdg : g.natDegree = 3 := by omega
      have hf4 : ∀ k, 3 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hg4 : ∀ k, 3 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3
      have h4 := hcoeff 4; have h5 := hcoeff 5; have h6 := hcoeff 6
      simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 6), if_pos (by omega : 2 ≤ 6),
        if_pos (by omega : 3 ≤ 6), if_pos (by omega : 4 ≤ 6), if_pos (by omega : 5 ≤ 6),
        if_pos (by omega : 6 ≤ 6),
        hf4 4 (by omega), hf4 5 (by omega), hf4 6 (by omega),
        hg4 4 (by omega), hg4 5 (by omega), hg4 6 (by omega),
        hc1v, hc2v, hc3v, hc4v, hc5v, hc6v,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4 h5 h6
      norm_num at h1 h2 h3 h4 h5 h6
      have hmod : ∀ (f1 f2 f3 : ZMod 3),
          let g1 : ZMod 3 := 1 - f1
          let g2 : ZMod 3 := 1 - f1 * g1 - f2
          let g3 : ZMod 3 := 1 - f1 * g2 - f2 * g1 - f3
          ¬ (f1 * g3 + f2 * g2 + f3 * g1 = 1 ∧ f2 * g3 + f3 * g2 = 0 ∧ f3 * g3 = 0) := by
        decide
      have h1' := congrArg (Int.castRingHom (ZMod 3)) h1
      have h2' := congrArg (Int.castRingHom (ZMod 3)) h2
      have h3' := congrArg (Int.castRingHom (ZMod 3)) h3
      have h4' := congrArg (Int.castRingHom (ZMod 3)) h4
      have h5' := congrArg (Int.castRingHom (ZMod 3)) h5
      have h6' := congrArg (Int.castRingHom (ZMod 3)) h6
      simp only [map_add, map_mul, eq_intCast, Int.cast_one, Int.cast_ofNat] at h1' h2' h3' h4' h5' h6'
      rw [show (4 : ZMod 3) = 1 by decide] at h2'
      rw [show (25 : ZMod 3) = 1 by decide] at h3'
      rw [show (196 : ZMod 3) = 1 by decide] at h4'
      rw [show (1764 : ZMod 3) = 0 by decide] at h5'
      rw [show (17424 : ZMod 3) = 0 by decide] at h6'
      have hg1 : (g.coeff 1 : ZMod 3) = 1 - (f.coeff 1 : ZMod 3) := by linear_combination h1'
      have hg2 : (g.coeff 2 : ZMod 3) = 1 - (f.coeff 1 : ZMod 3) * (g.coeff 1 : ZMod 3) - (f.coeff 2 : ZMod 3) := by
        linear_combination h2'
      have hg3 : (g.coeff 3 : ZMod 3) = 1 - (f.coeff 1 : ZMod 3) * (g.coeff 2 : ZMod 3) - (f.coeff 2 : ZMod 3) * (g.coeff 1 : ZMod 3) - (f.coeff 3 : ZMod 3) := by
        linear_combination h3'
      exact hmod (f.coeff 1 : ZMod 3) (f.coeff 2 : ZMod 3) (f.coeff 3 : ZMod 3)
        ⟨by rw [← hg1, ← hg2, ← hg3]; linear_combination h4',
         by rw [← hg1, ← hg2, ← hg3]; linear_combination h5',
         by rw [← hg1, ← hg2, ← hg3]; linear_combination h6'⟩
  · -- n = 7: f.natDegree = 2 or 3, both excluded mod 7
    have hcases : f.natDegree = 2 ∨ f.natDegree = 3 := by omega
    rcases hcases with hdf | hdf
    · have hdg : g.natDegree = 5 := by omega
      have hf3 : ∀ k, 2 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hg6 : ∀ k, 5 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3; have h4 := hcoeff 4
      have h5 := hcoeff 5; have h6 := hcoeff 6; have h7 := hcoeff 7
      simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 7), if_pos (by omega : 2 ≤ 7),
        if_pos (by omega : 3 ≤ 7), if_pos (by omega : 4 ≤ 7), if_pos (by omega : 5 ≤ 7),
        if_pos (by omega : 6 ≤ 7), if_pos (by omega : 7 ≤ 7),
        hf3 3 (by omega), hf3 4 (by omega), hf3 5 (by omega), hf3 6 (by omega), hf3 7 (by omega),
        hg6 6 (by omega), hg6 7 (by omega),
        hc1v, hc2v, hc3v, hc4v, hc5v, hc6v, hc7v,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4 h5 h6 h7
      norm_num at h1 h2 h3 h4 h5 h6 h7
      have hmod : ∀ (f1 f2 : ZMod 7),
          let g1 : ZMod 7 := 1 - f1
          let g2 : ZMod 7 := 4 - f1 * g1 - f2
          let g3 : ZMod 7 := 4 - f1 * g2 - f2 * g1
          let g4 : ZMod 7 := 0 - f1 * g3 - f2 * g2
          let g5 : ZMod 7 := 0 - f1 * g4 - f2 * g3
          ¬ (f1 * g5 + f2 * g4 = 1 ∧ f2 * g5 = 4) := by
        decide
      have h1' := congrArg (Int.castRingHom (ZMod 7)) h1
      have h2' := congrArg (Int.castRingHom (ZMod 7)) h2
      have h3' := congrArg (Int.castRingHom (ZMod 7)) h3
      have h4' := congrArg (Int.castRingHom (ZMod 7)) h4
      have h5' := congrArg (Int.castRingHom (ZMod 7)) h5
      have h6' := congrArg (Int.castRingHom (ZMod 7)) h6
      have h7' := congrArg (Int.castRingHom (ZMod 7)) h7
      simp only [map_add, map_mul, eq_intCast, Int.cast_one, Int.cast_ofNat] at h1' h2' h3' h4' h5' h6' h7'
      rw [show (25 : ZMod 7) = 4 by decide] at h3'
      rw [show (196 : ZMod 7) = 0 by decide] at h4'
      rw [show (1764 : ZMod 7) = 0 by decide] at h5'
      rw [show (17424 : ZMod 7) = 1 by decide] at h6'
      rw [show (184041 : ZMod 7) = 4 by decide] at h7'
      have hg1 : (g.coeff 1 : ZMod 7) = 1 - (f.coeff 1 : ZMod 7) := by linear_combination h1'
      have hg2 : (g.coeff 2 : ZMod 7) = 4 - (f.coeff 1 : ZMod 7) * (g.coeff 1 : ZMod 7) - (f.coeff 2 : ZMod 7) := by
        linear_combination h2'
      have hg3 : (g.coeff 3 : ZMod 7) = 4 - (f.coeff 1 : ZMod 7) * (g.coeff 2 : ZMod 7) - (f.coeff 2 : ZMod 7) * (g.coeff 1 : ZMod 7) := by
        linear_combination h3'
      have hg4 : (g.coeff 4 : ZMod 7) = 0 - (f.coeff 1 : ZMod 7) * (g.coeff 3 : ZMod 7) - (f.coeff 2 : ZMod 7) * (g.coeff 2 : ZMod 7) := by
        linear_combination h4'
      have hg5 : (g.coeff 5 : ZMod 7) = 0 - (f.coeff 1 : ZMod 7) * (g.coeff 4 : ZMod 7) - (f.coeff 2 : ZMod 7) * (g.coeff 3 : ZMod 7) := by
        linear_combination h5'
      exact hmod (f.coeff 1 : ZMod 7) (f.coeff 2 : ZMod 7)
        ⟨by rw [← hg1, ← hg2, ← hg3, ← hg4, ← hg5]; linear_combination h6',
         by rw [← hg1, ← hg2, ← hg3, ← hg4, ← hg5]; linear_combination h7'⟩
    · have hdg : g.natDegree = 4 := by omega
      have hf4 : ∀ k, 3 < k → f.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hg5 : ∀ k, 4 < k → g.coeff k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 := hcoeff 1; have h2 := hcoeff 2; have h3 := hcoeff 3; have h4 := hcoeff 4
      have h5 := hcoeff 5; have h6 := hcoeff 6; have h7 := hcoeff 7
      simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, hf0, hg0, hFcoeff, if_pos (by omega : 1 ≤ 7), if_pos (by omega : 2 ≤ 7),
        if_pos (by omega : 3 ≤ 7), if_pos (by omega : 4 ≤ 7), if_pos (by omega : 5 ≤ 7),
        if_pos (by omega : 6 ≤ 7), if_pos (by omega : 7 ≤ 7),
        hf4 4 (by omega), hf4 5 (by omega), hf4 6 (by omega), hf4 7 (by omega),
        hg5 5 (by omega), hg5 6 (by omega), hg5 7 (by omega),
        hc1v, hc2v, hc3v, hc4v, hc5v, hc6v, hc7v,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at h1 h2 h3 h4 h5 h6 h7
      norm_num at h1 h2 h3 h4 h5 h6 h7
      have hmod : ∀ (f1 f2 f3 : ZMod 7),
          let g1 : ZMod 7 := 1 - f1
          let g2 : ZMod 7 := 4 - f1 * g1 - f2
          let g3 : ZMod 7 := 4 - f1 * g2 - f2 * g1 - f3
          let g4 : ZMod 7 := 0 - f1 * g3 - f2 * g2 - f3 * g1
          ¬ (f1 * g4 + f2 * g3 + f3 * g2 = 0 ∧ f2 * g4 + f3 * g3 = 1 ∧ f3 * g4 = 4) := by
        decide
      have h1' := congrArg (Int.castRingHom (ZMod 7)) h1
      have h2' := congrArg (Int.castRingHom (ZMod 7)) h2
      have h3' := congrArg (Int.castRingHom (ZMod 7)) h3
      have h4' := congrArg (Int.castRingHom (ZMod 7)) h4
      have h5' := congrArg (Int.castRingHom (ZMod 7)) h5
      have h6' := congrArg (Int.castRingHom (ZMod 7)) h6
      have h7' := congrArg (Int.castRingHom (ZMod 7)) h7
      simp only [map_add, map_mul, eq_intCast, Int.cast_one, Int.cast_ofNat] at h1' h2' h3' h4' h5' h6' h7'
      rw [show (25 : ZMod 7) = 4 by decide] at h3'
      rw [show (196 : ZMod 7) = 0 by decide] at h4'
      rw [show (1764 : ZMod 7) = 0 by decide] at h5'
      rw [show (17424 : ZMod 7) = 1 by decide] at h6'
      rw [show (184041 : ZMod 7) = 4 by decide] at h7'
      have hg1 : (g.coeff 1 : ZMod 7) = 1 - (f.coeff 1 : ZMod 7) := by linear_combination h1'
      have hg2 : (g.coeff 2 : ZMod 7) = 4 - (f.coeff 1 : ZMod 7) * (g.coeff 1 : ZMod 7) - (f.coeff 2 : ZMod 7) := by
        linear_combination h2'
      have hg3 : (g.coeff 3 : ZMod 7) = 4 - (f.coeff 1 : ZMod 7) * (g.coeff 2 : ZMod 7) - (f.coeff 2 : ZMod 7) * (g.coeff 1 : ZMod 7) - (f.coeff 3 : ZMod 7) := by
        linear_combination h3'
      have hg4 : (g.coeff 4 : ZMod 7) = 0 - (f.coeff 1 : ZMod 7) * (g.coeff 3 : ZMod 7) - (f.coeff 2 : ZMod 7) * (g.coeff 2 : ZMod 7) - (f.coeff 3 : ZMod 7) * (g.coeff 1 : ZMod 7) := by
        linear_combination h4'
      exact hmod (f.coeff 1 : ZMod 7) (f.coeff 2 : ZMod 7) (f.coeff 3 : ZMod 7)
        ⟨by rw [← hg1, ← hg2, ← hg3, ← hg4]; linear_combination h5',
         by rw [← hg1, ← hg2, ← hg3, ← hg4]; linear_combination h6',
         by rw [← hg1, ← hg2, ← hg3, ← hg4]; linear_combination h7'⟩

-- ============================================================================
-- Section 7: Binary parity (Odd (catalan k) <-> exists m, k + 1 = 2^m)
-- ============================================================================

private theorem odd_mul_catalan_eq_choose (k : ℕ) :
    (2 * k + 1) * catalan k = Nat.choose (2 * k + 1) (k + 1) := by
  have h1 := succ_mul_catalan_eq_centralBinom k
  have hf1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
  rw [show 2 * k - k = k by omega] at hf1
  rw [show 2 * k + 1 - (k + 1) = k by omega] at hf2
  have hfac : (2 * k + 1) * (2 * k).factorial = (2 * k + 1).factorial :=
    (Nat.factorial_succ (2 * k)).symm
  have hfac_k : (k + 1) * k.factorial = (k + 1).factorial :=
    (Nat.factorial_succ k).symm
  have hprod : (2 * k + 1) * catalan k * ((k + 1).factorial * k.factorial) =
      Nat.choose (2 * k + 1) (k + 1) * ((k + 1).factorial * k.factorial) := by
    calc (2 * k + 1) * catalan k * ((k + 1).factorial * k.factorial)
        = (2 * k + 1) * ((k + 1) * catalan k) * (k.factorial * k.factorial) := by
          rw [← hfac_k]; ring
      _ = (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
          rw [h1]; change (2 * k + 1) * Nat.choose (2 * k) k * (k.factorial * k.factorial) = _; ring
      _ = (2 * k + 1) * (2 * k).factorial := by rw [hf1]
      _ = (2 * k + 1).factorial := hfac
      _ = Nat.choose (2 * k + 1) (k + 1) * (k + 1).factorial * k.factorial := hf2.symm
      _ = Nat.choose (2 * k + 1) (k + 1) * ((k + 1).factorial * k.factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (k + 1)) (Nat.factorial_pos k)) hprod

private theorem odd_catalan_iff (k : ℕ) :
    Odd (catalan k) ↔ ∃ m : ℕ, k + 1 = 2 ^ m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · constructor
      · intro _; exact ⟨0, by norm_num⟩
      · intro _; simp
    · rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj1 : 1 ≤ j := by omega
        have heq := catalan_recurrence k
        have hev : Even ((k + 2) * catalan (k + 1)) := by
          rw [heq]; exact ⟨(2 * k + 1) * catalan k, by ring⟩
        have hodd_fac : Odd (k + 2) := ⟨j, by omega⟩
        have hcat_ev : Even (catalan (k + 1)) := by
          rcases (Nat.even_mul).mp hev with h1 | h2
          · exact absurd h1 (Nat.not_even_iff_odd.mpr hodd_fac)
          · exact h2
        constructor
        · intro ho; exact absurd hcat_ev (Nat.not_even_iff_odd.mpr ho)
        · rintro ⟨m, hm⟩
          rcases m with _ | m
          · omega
          · have : Even (k + 2) := ⟨2 ^ m, by rw [show k + 2 = k + 1 + 1 by omega, hm, pow_succ]; ring⟩
            exact absurd this (Nat.not_even_iff_odd.mpr hodd_fac)
      · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
          (n := 2 * (k + 1) + 1) (k := (k + 1) + 1)
        have hdiv1 : (2 * (k + 1) + 1) / 2 = 2 * j + 1 := by omega
        have hmod1 : (2 * (k + 1) + 1) % 2 = 1 := by omega
        have hdiv2 : ((k + 1) + 1) / 2 = j + 1 := by omega
        have hmod2 : ((k + 1) + 1) % 2 = 0 := by omega
        rw [hdiv1, hmod1, hdiv2, hmod2] at hluc
        simp only [Nat.choose_zero_right, one_mul] at hluc
        have hodd_iff : Odd (catalan (k + 1)) ↔ Odd (catalan j) := by
          have h1 := odd_mul_catalan_eq_choose (k + 1)
          have h2 := odd_mul_catalan_eq_choose j
          have ho1 : Odd (2 * (k + 1) + 1) := ⟨k + 1, by ring⟩
          have ho2 : Odd (2 * j + 1) := ⟨j, by ring⟩
          have hpar1 : Odd (catalan (k + 1)) ↔ Odd (Nat.choose (2 * (k + 1) + 1) ((k + 1) + 1)) := by
            rw [← h1, Nat.odd_mul]; simp [ho1]
          have hpar2 : Odd (catalan j) ↔ Odd (Nat.choose (2 * j + 1) (j + 1)) := by
            rw [← h2, Nat.odd_mul]; simp [ho2]
          rw [hpar1, hpar2, Nat.odd_iff, Nat.odd_iff]
          change (Nat.choose (2 * (k + 1) + 1) (k + 1 + 1) % 2 = 1) ↔
                 (Nat.choose (2 * j + 1) (j + 1) % 2 = 1)
          rw [hluc]
        rw [hodd_iff, ih j (by omega)]
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [pow_succ]; omega
        · rintro ⟨m, hm⟩
          rcases m with _ | m
          · omega
          · refine ⟨m, ?_⟩
            rw [pow_succ] at hm; omega

-- ============================================================================
-- Section 8: Residual hypotheses H1 (Mersenne) and H2 (non-Mersenne) and main
-- ============================================================================

/-- Mersenne branch (`n = 2^m - 1 >= 15`, `Odd (catalan n)`): no primitive factorization
`f * g = F_n` in `Z[X]` satisfies all proved annulus, Bernoulli degree, parity,
weighted Gauss-norm prime-power carry, and universal mod-`p^2` Dumas invariants. -/
def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m →
    let n : ℕ := 2 ^ m - 1
    ∀ (f g : ℤ[X]),
      f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) →
      f.coeff 0 = 1 → g.coeff 0 = 1 →
      2 ≤ f.natDegree → f.natDegree ≤ g.natDegree → f.natDegree + g.natDegree = n →
      Odd (catalan n) → Odd f.leadingCoeff.natAbs → Odd g.leadingCoeff.natAbs →
      f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 →
      1 ≤ f.leadingCoeff.natAbs → f.leadingCoeff.natAbs < 16 ^ f.natDegree →
      16 ^ (f.natDegree * n) ≤ f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree →
      2 ^ (n / (16 ^ f.natDegree - 1)) ≤ (65536 * (n + 1) ^ 3) ^ f.natDegree →
      1 ≤ g.leadingCoeff.natAbs → g.leadingCoeff.natAbs < 16 ^ g.natDegree →
      16 ^ (g.natDegree * n) ≤ g.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ g.natDegree →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p f.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p f.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * f.natDegree * j) →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p g.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p g.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * g.natDegree * j) →
      (∀ p d_p : ℕ, Nat.Prime p → 1 ≤ d_p → d_p ≤ n →
        (∀ k, n - d_p < k → k ≤ n → p ∣ catalan k) →
        ¬ p ∣ catalan (n - d_p) → ¬ p ^ 2 ∣ catalan n →
        (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
        (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
        (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
          ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
          d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree)) →
      False

/-- Non-Mersenne branch (`n >= 8`, `n + 1 != 2^m`, `Even (catalan n)`): no primitive
factorization `f * g = F_n` in `Z[X]` satisfies all proved annulus, Bernoulli degree,
parity, weighted Gauss-norm prime-power carry, and universal mod-`p^2` Dumas invariants. -/
def H2 : Prop :=
  ∀ (n : ℕ), 8 ≤ n → (∀ m : ℕ, n + 1 ≠ 2 ^ m) →
    ∀ (f g : ℤ[X]),
      f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) →
      f.coeff 0 = 1 → g.coeff 0 = 1 →
      2 ≤ f.natDegree → f.natDegree ≤ g.natDegree → f.natDegree + g.natDegree = n →
      Even (catalan n) →
      f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 →
      1 ≤ f.leadingCoeff.natAbs → f.leadingCoeff.natAbs < 16 ^ f.natDegree →
      16 ^ (f.natDegree * n) ≤ f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree →
      2 ^ (n / (16 ^ f.natDegree - 1)) ≤ (65536 * (n + 1) ^ 3) ^ f.natDegree →
      1 ≤ g.leadingCoeff.natAbs → g.leadingCoeff.natAbs < 16 ^ g.natDegree →
      16 ^ (g.natDegree * n) ≤ g.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ g.natDegree →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p f.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p f.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * f.natDegree * j) →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p g.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p g.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * g.natDegree * j) →
      (∀ p d_p : ℕ, Nat.Prime p → 1 ≤ d_p → d_p ≤ n →
        (∀ k, n - d_p < k → k ≤ n → p ∣ catalan k) →
        ¬ p ∣ catalan (n - d_p) → ¬ p ^ 2 ∣ catalan n →
        (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
        (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
        (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
          ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
          d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree)) →
      False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094639.main := by
  intro h1 h2 n hn
  by_cases hn7 : n ≤ 7
  · exact small_n_irred hn hn7
  have hn8 : 8 ≤ n := by omega
  by_contra hred
  obtain ⟨f, g, hfg, hf0, hg0, hf1, hfg_le, hsum, hlc_mul⟩ := gauss_factor_exists hn hred
  have hf2 : 2 ≤ f.natDegree := by
    by_contra! hlt
    exact no_linear_factor (by omega) hfg hf0 (by omega)
  have ⟨hf_pos, hf_lt, hf_bd⟩ := factor_annulus_bounds hn hfg hf0 hf1
  have ⟨hg_pos, hg_lt, hg_bd⟩ :=
    factor_annulus_bounds hn (by rw [mul_comm, hfg]) hg0 (by omega)
  have hf_le16 : f.leadingCoeff.natAbs ≤ 16 ^ f.natDegree - 1 := by omega
  have hf_bern : 2 ^ (n / (16 ^ f.natDegree - 1)) ≤ (65536 * (n + 1) ^ 3) ^ f.natDegree := by
    apply degree_lower_bernoulli hf1
    exact hf_bd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf_le16 n))
  have hf_ne : f ≠ 0 := fun h => by simp [h] at hf0
  have hg_ne : g ≠ 0 := fun h => by simp [h] at hg0
  have hfg_deg : (f * g).natDegree = n := by rw [hfg, (intPoly_props n).2.1]
  have hfg_coeff : ∀ i ≤ (f * g).natDegree, (f * g).coeff i = (catalan i : ℤ) ^ 2 := by
    intro i hi
    rw [hfg_deg] at hi
    rw [hfg, (intPoly_props n).1 i, if_pos hi]
  have hval_f : ∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p f.leadingCoeff →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p f.leadingCoeff ≤ 2 * j ∧
        p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * f.natDegree * j := by
    intro p _ hpF
    have h := CatalanValuation.squared_catalan_witness p f g hf0 hg_ne (by omega) hfg_coeff hpF
    rwa [hfg_deg] at h
  have hval_g : ∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p g.leadingCoeff →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p g.leadingCoeff ≤ 2 * j ∧
        p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * g.natDegree * j := by
    intro p _ hpG
    have hgf_deg : (g * f).natDegree = n := by rw [mul_comm, hfg_deg]
    have hgf_coeff : ∀ i ≤ (g * f).natDegree, (g * f).coeff i = (catalan i : ℤ) ^ 2 := by
      intro i hi; rw [mul_comm]; exact hfg_coeff i (by rwa [mul_comm])
    have h := CatalanValuation.squared_catalan_witness p g f hg0 hf_ne (by omega) hgf_coeff hpG
    rwa [hgf_deg] at h
  have hdumas : ∀ p d_p : ℕ, Nat.Prime p → 1 ≤ d_p → d_p ≤ n →
      (∀ k, n - d_p < k → k ≤ n → p ∣ catalan k) →
      ¬ p ∣ catalan (n - d_p) → ¬ p ^ 2 ∣ catalan n →
      (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
      (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
      (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
        ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
        d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree) := by
    intro p d_p hp hd1 hdle hdiv hndiv hnsq
    exact dumas_mod_p_sq hp hd1 hdle hdiv hndiv hnsq hfg hf0 hg0 hsum
  by_cases hmers : ∃ m : ℕ, n + 1 = 2 ^ m
  · obtain ⟨m, hm⟩ := hmers
    have hm4 : 4 ≤ m := by
      by_contra! hlt
      have : 2 ^ m ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hn_eq : n = 2 ^ m - 1 := by omega
    have hodd_c : Odd (catalan n) := (odd_catalan_iff n).mpr ⟨m, hm⟩
    have hprod_nat : f.leadingCoeff.natAbs * g.leadingCoeff.natAbs = catalan n ^ 2 := by
      have := congrArg Int.natAbs hlc_mul
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hodd_prod : Odd (f.leadingCoeff.natAbs * g.leadingCoeff.natAbs) := by
      rw [hprod_nat]; exact hodd_c.pow
    have ⟨hodd_f, hodd_g⟩ := Nat.odd_mul.mp hodd_prod
    subst hn_eq
    exact h1 m hm4 f g hfg hf0 hg0 hf2 hfg_le hsum hodd_c hodd_f hodd_g hlc_mul
      hf_pos hf_lt hf_bd hf_bern hg_pos hg_lt hg_bd hval_f hval_g hdumas
  · push Not at hmers
    have hev_c : Even (catalan n) :=
      Nat.not_odd_iff_even.mp (fun ho => by
        obtain ⟨m, hm⟩ := (odd_catalan_iff n).mp ho
        exact hmers m hm)
    exact h2 n hn8 hmers f g hfg hf0 hg0 hf2 hfg_le hsum hev_c hlc_mul
      hf_pos hf_lt hf_bd hf_bern hg_pos hg_lt hg_bd hval_f hval_g hdumas

end OMA.R_oeis_a094639_R2
