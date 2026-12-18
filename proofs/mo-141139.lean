import OMAStatements.S_mo_141139
import Mathlib

/-!
# Proof of an effective test for linear independence of principal complex logarithms

Given nonzero algebraic numbers `α_1, ..., α_n ∈ ℂ` annihilated by nonzero integer
polynomials of degree and coefficient height at most `H`, we prove that if their
principal complex logarithms are `ℚ`-linearly dependent, then there exists a nonzero
integer relation `β ∈ ℤ^n` with `‖β‖_∞ ≤ explicitBound (n, H)`, where `explicitBound`
is an explicit primitive recursive (hence `Computable`) function of `(n, H)`.

The proof applies Dirichlet's simultaneous approximation theorem to a normalized integer
relation `b / ‖b‖_∞` inside the number field `K = ℚ(α_1, ..., α_n)` of degree `≤ D = H^n`:
1. At every finite place `v` of `𝒪_K`, `|v(α_i)| ≤ H^D`, so an approximation `p` with
   error `< 1 / N` yields an integer valuation exponent `v(γ)` of magnitude `< 1`, hence
   `v(γ) = 0`, where `γ = ∏ α_i^{p_i}`. Thus `γ ∈ 𝒪_K`.
2. At every complex embedding `σ : K →ₐ[ℚ] ℂ`, Cauchy's root bound gives
   `|log ‖σ(α_i)‖| ≤ H`, so `‖σ(γ^k)‖ ≤ exp(1) < 3` for all `1 ≤ k ≤ R + 1`.
3. Every `γ^k` (`1 ≤ k ≤ R + 1`) is a root of a monic integer polynomial of degree `≤ D`
   whose complex roots all have norm `≤ 3`, hence whose coefficients all have absolute
   value `≤ 4^D`. By the pigeonhole principle, `γ^m = 1` for some `1 ≤ m ≤ R`.
4. Finally, `‖∑ (m * p_i) log(α_i)‖ < 1 < 2π` while `exp(∑ (m * p_i) log(α_i)) = γ^m = 1`,
   forcing `∑ (m * p_i) log(α_i) = 0`.
-/

open scoped BigOperators
open Polynomial Complex

namespace Mo141139Proof

/-- Explicit primitive recursive bound for linear relations among logarithms of algebraic numbers. -/
private def explicitBound (p : ℕ × ℕ) : ℕ :=
  let n := p.1
  let H := p.2
  let D := H ^ n
  let R := D * (2 * 4 ^ D + 1) ^ (D + 1)
  let N := 2 + n * H ^ D + (R + 1) * n * H + R * n * (H + 4) + 1
  R * N ^ n

private lemma primrec₂_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have hnat : Nat.Primrec (Nat.unpaired fun z n => z ^ n) := by
    have hf : Nat.Primrec (fun _ => 1) := Primrec.nat_iff.mp (Primrec.const 1)
    have hg0 := Nat.Primrec.mul.comp
      (Nat.Primrec.pair (Nat.Primrec.right.comp Nat.Primrec.right) Nat.Primrec.left)
    have hg : Nat.Primrec (fun u => u.unpair.2.unpair.2 * u.unpair.1) := by
      simpa [Nat.unpaired, Nat.unpair_pair] using hg0
    have hp := Nat.Primrec.prec hf hg
    convert hp using 1
    funext u
    simp only [Nat.unpaired]
    induction u.unpair.2 with
    | zero => simp
    | succ y ih =>
      simp only [Nat.pow_succ, Nat.unpair_pair] at ih ⊢
      rw [← ih]
  refine Primrec.of_eq ((Primrec.nat_iff.mpr hnat).comp Primrec.encode) ?_
  intro ⟨a, b⟩
  change Nat.unpaired (fun z n => z ^ n) (Nat.pair a b) = a ^ b
  simp [Nat.unpaired]

private lemma computable_explicitBound : Computable explicitBound := by
  have hD : Primrec (fun p : ℕ × ℕ => p.2 ^ p.1) :=
    primrec₂_pow.comp Primrec.snd Primrec.fst
  have h4D : Primrec (fun p : ℕ × ℕ => 4 ^ (p.2 ^ p.1)) :=
    primrec₂_pow.comp (Primrec.const 4) hD
  have hbase : Primrec (fun p : ℕ × ℕ => 2 * 4 ^ (p.2 ^ p.1) + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h4D) (Primrec.const 1)
  have hR : Primrec (fun p : ℕ × ℕ => p.2 ^ p.1 * (2 * 4 ^ (p.2 ^ p.1) + 1) ^ (p.2 ^ p.1 + 1)) :=
    Primrec.nat_mul.comp hD
      (primrec₂_pow.comp hbase (Primrec.nat_add.comp hD (Primrec.const 1)))
  have hHD : Primrec (fun p : ℕ × ℕ => p.2 ^ (p.2 ^ p.1)) :=
    primrec₂_pow.comp Primrec.snd hD
  have hN1 : Primrec (fun p : ℕ × ℕ => 2 + p.1 * p.2 ^ (p.2 ^ p.1)) :=
    Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.fst hHD)
  have hN2 : Primrec (fun p : ℕ × ℕ =>
      (p.2 ^ p.1 * (2 * 4 ^ (p.2 ^ p.1) + 1) ^ (p.2 ^ p.1 + 1) + 1) * p.1 * p.2) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.nat_add.comp hR (Primrec.const 1)) Primrec.fst) Primrec.snd
  have hN3 : Primrec (fun p : ℕ × ℕ =>
      p.2 ^ p.1 * (2 * 4 ^ (p.2 ^ p.1) + 1) ^ (p.2 ^ p.1 + 1) * p.1 * (p.2 + 4)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp hR Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 4))
  have hN : Primrec (fun p : ℕ × ℕ =>
      2 + p.1 * p.2 ^ (p.2 ^ p.1) +
        (p.2 ^ p.1 * (2 * 4 ^ (p.2 ^ p.1) + 1) ^ (p.2 ^ p.1 + 1) + 1) * p.1 * p.2 +
        p.2 ^ p.1 * (2 * 4 ^ (p.2 ^ p.1) + 1) ^ (p.2 ^ p.1 + 1) * p.1 * (p.2 + 4) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp hN1 hN2) hN3) (Primrec.const 1)
  have hmain : Primrec explicitBound :=
    Primrec.nat_mul.comp hR (primrec₂_pow.comp hN Primrec.fst)
  exact hmain.to_comp

private lemma abs_real_intCast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma norm_intCast_eq_natAbs (m : ℤ) : ‖(m : ℂ)‖ = (m.natAbs : ℝ) := by
  rw [Complex.norm_intCast, abs_real_intCast_eq_natAbs]

private lemma exp_log_of_ne_zero {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    WithZero.exp x.log = x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

/-- Cauchy upper bound for complex roots of a nonzero integer polynomial. -/
private lemma norm_le_of_eval₂_eq_zero {P : Polynomial ℤ} {H : ℕ} {z : ℂ}
    (hP : P ≠ 0) (hcoeff : ∀ j, (P.coeff j).natAbs ≤ H)
    (hz : P.eval₂ (Int.castRingHom ℂ) z = 0) : ‖z‖ ≤ (H : ℝ) + 1 := by
  by_contra hlt
  push Not at hlt
  set d := P.natDegree
  have h1z : (1 : ℝ) < ‖z‖ := by
    have : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    linarith
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd : d = 0 := by omega
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hP0, h, map_zero])
    rw [hP0, Polynomial.eval₂_C] at hz
    exact hc0 (Int.cast_eq_zero.mp hz)
  have hsum : ∑ j ∈ Finset.range (d + 1), (P.coeff j : ℂ) * z ^ j = 0 := by
    simpa [Polynomial.eval₂_eq_sum_range, d] using hz
  rw [Finset.sum_range_succ] at hsum
  have hlead : (P.leadingCoeff : ℂ) * z ^ d =
      - ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * z ^ j := by
    rw [Polynomial.leadingCoeff]
    linear_combination hsum
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlead_norm : (1 : ℝ) ≤ ‖(P.leadingCoeff : ℂ)‖ := by
    rw [norm_intCast_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hlead_ne
  have hlhs : ‖z‖ ^ d ≤ ‖(P.leadingCoeff : ℂ) * z ^ d‖ := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ d = 1 * ‖z‖ ^ d := (one_mul _).symm
      _ ≤ ‖(P.leadingCoeff : ℂ)‖ * ‖z‖ ^ d := by gcongr
  have hrhs : ‖- ∑ j ∈ Finset.range d, (P.coeff j : ℂ) * z ^ j‖ ≤
      (H : ℝ) * ∑ j ∈ Finset.range d, ‖z‖ ^ j := by
    rw [norm_neg, Finset.mul_sum]
    calc ‖∑ j ∈ Finset.range d, (P.coeff j : ℂ) * z ^ j‖
        ≤ ∑ j ∈ Finset.range d, ‖(P.coeff j : ℂ) * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range d, ‖(P.coeff j : ℂ)‖ * ‖z‖ ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range d, (H : ℝ) * ‖z‖ ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hc : ‖(P.coeff j : ℂ)‖ ≤ (H : ℝ) := by
            rw [norm_intCast_eq_natAbs]
            exact_mod_cast hcoeff j
          gcongr
  have hineq : ‖z‖ ^ d ≤ (H : ℝ) * ∑ j ∈ Finset.range d, ‖z‖ ^ j := by
    rw [← hlead] at hrhs
    exact hlhs.trans hrhs
  have hgeom : (∑ j ∈ Finset.range d, ‖z‖ ^ j) * (‖z‖ - 1) = ‖z‖ ^ d - 1 :=
    geom_sum_mul ‖z‖ d
  have hsub_nonneg : 0 ≤ ‖z‖ - 1 := by linarith
  have hmul : ‖z‖ ^ d * (‖z‖ - 1) ≤ (H : ℝ) * (‖z‖ ^ d - 1) := by
    calc ‖z‖ ^ d * (‖z‖ - 1)
        ≤ ((H : ℝ) * ∑ j ∈ Finset.range d, ‖z‖ ^ j) * (‖z‖ - 1) :=
          mul_le_mul_of_nonneg_right hineq hsub_nonneg
      _ = (H : ℝ) * ((∑ j ∈ Finset.range d, ‖z‖ ^ j) * (‖z‖ - 1)) := by ring
      _ = (H : ℝ) * (‖z‖ ^ d - 1) := by rw [hgeom]
  have hzd : (1 : ℝ) < ‖z‖ ^ d := one_lt_pow₀ h1z (by omega)
  nlinarith

private lemma abs_log_norm_le_of_eval₂_eq_zero {P : Polynomial ℤ} {H : ℕ} {z : ℂ}
    (hP : P ≠ 0) (hz0 : z ≠ 0) (hcoeff : ∀ j, (P.coeff j).natAbs ≤ H)
    (hz : P.eval₂ (Int.castRingHom ℂ) z = 0) : |Real.log ‖z‖| ≤ (H : ℝ) := by
  have hup : ‖z‖ ≤ (H : ℝ) + 1 := norm_le_of_eval₂_eq_zero hP hcoeff hz
  have hrev_ne : P.reverse ≠ 0 := by
    intro h
    have hc : P.reverse.coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
    rw [Polynomial.coeff_zero_reverse] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hP hc
  have hrev_coeff : ∀ j, (P.reverse.coeff j).natAbs ≤ H := by
    intro j
    rw [Polynomial.coeff_reverse]
    exact hcoeff _
  have hrev_root : P.reverse.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0 := by
    let : Invertible z := invertibleOfNonzero hz0
    have := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z P).mpr hz
    simpa [invOf_eq_inv] using this
  have hinv : ‖z⁻¹‖ ≤ (H : ℝ) + 1 := norm_le_of_eval₂_eq_zero hrev_ne hrev_coeff hrev_root
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hlogH : Real.log ((H : ℝ) + 1) ≤ (H : ℝ) := by
    have := Real.log_le_sub_one_of_pos hH1
    linarith
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz0)
  rw [abs_le]
  constructor
  · have h1 : Real.log ‖z⁻¹‖ ≤ Real.log ((H : ℝ) + 1) := Real.log_le_log hinv_pos hinv
    rw [norm_inv, Real.log_inv] at h1
    linarith
  · exact (Real.log_le_log hnorm_pos hup).trans hlogH

/-- If `P ∈ ℤ[X]` is nonzero and `P(x) = 0` in a field `K` of characteristic zero,
then `P.leadingCoeff * x` is integral over `ℤ`. -/
private lemma isIntegral_leadingCoeff_mul_of_eval₂_eq_zero {K : Type*} [Field K] [CharZero K]
    {P : Polynomial ℤ} {x : K} (hP : P ≠ 0) (hx : P.eval₂ (Int.castRingHom K) x = 0) :
    IsIntegral ℤ ((P.leadingCoeff : K) * x) := by
  set d := P.natDegree
  set a := P.leadingCoeff
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd : d = 0 := by omega
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hP0, h, map_zero])
    rw [hP0, Polynomial.eval₂_C] at hx
    exact hc0 (Int.cast_eq_zero.mp hx)
  let Q : Polynomial ℤ :=
    Polynomial.X ^ d +
      ∑ j ∈ Finset.range d, Polynomial.C (P.coeff j * a ^ (d - 1 - j)) * Polynomial.X ^ j
  refine ⟨Q, ?_, ?_⟩
  · refine (Polynomial.monic_X_pow d).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j hj => ?_
    have hjd : j < d := Finset.mem_range.mp hj
    calc (Polynomial.C (P.coeff j * a ^ (d - 1 - j)) * Polynomial.X ^ j).degree
        ≤ (j : WithBot ℕ) := Polynomial.degree_C_mul_X_pow_le j _
      _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjd
  · have hmul : (a : K) ^ (d - 1) * P.eval₂ (Int.castRingHom K) x = 0 := by
      rw [hx, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum] at hmul
    show Polynomial.eval₂ (algebraMap ℤ K) ((a : K) * x) Q = 0
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    have hterm_top : ((a : K) * x) ^ d = (a : K) ^ (d - 1) * ((P.coeff d : K) * x ^ d) := by
      rw [mul_pow]
      have hcd : P.coeff d = a := rfl
      rw [hcd, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
    have hterm_rest : ∀ j ∈ Finset.range d,
        Polynomial.eval₂ (algebraMap ℤ K) ((a : K) * x)
          (Polynomial.C (P.coeff j * a ^ (d - 1 - j)) * Polynomial.X ^ j) =
        (a : K) ^ (d - 1) * ((P.coeff j : K) * x ^ j) := by
      intro j hj
      have hjd : j < d := Finset.mem_range.mp hj
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow]
      have hexp : d - 1 - j + j = d - 1 := by omega
      calc (P.coeff j : K) * (a : K) ^ (d - 1 - j) * ((a : K) ^ j * x ^ j)
          = ((a : K) ^ (d - 1 - j) * (a : K) ^ j) * ((P.coeff j : K) * x ^ j) := by ring
        _ = (a : K) ^ (d - 1 - j + j) * ((P.coeff j : K) * x ^ j) := by rw [← pow_add]
        _ = (a : K) ^ (d - 1) * ((P.coeff j : K) * x ^ j) := by rw [hexp]
    rw [hterm_top, Finset.sum_congr rfl hterm_rest, add_comm]
    exact hmul

/-- Coefficient norm bound for a monic split polynomial whose complex roots have norm `≤ 3`. -/
private lemma norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 3) (j : ℕ) :
    ‖(s.map (fun z => Polynomial.X - Polynomial.C z)).prod.coeff j‖ ≤ (4 : ℝ) ^ s.card := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons r t ih =>
    have hr : ‖r‖ ≤ 3 := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ z ∈ t, ‖z‖ ≤ 3 := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    set P := (t.map (fun z => Polynomial.X - Polynomial.C z)).prod
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX : ‖(Polynomial.X * P).coeff j‖ ≤ (4 : ℝ) ^ t.card := by
      cases j with
      | zero => simp
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih ht k
    have hC : ‖r * P.coeff j‖ ≤ 3 * (4 : ℝ) ^ t.card := by
      rw [norm_mul]
      exact mul_le_mul hr (ih ht j) (norm_nonneg _) (by norm_num)
    calc ‖(Polynomial.X * P).coeff j - r * P.coeff j‖
        ≤ ‖(Polynomial.X * P).coeff j‖ + ‖r * P.coeff j‖ := norm_sub_le _ _
      _ ≤ (4 : ℝ) ^ t.card + 3 * (4 : ℝ) ^ t.card := add_le_add hX hC
      _ = (4 : ℝ) ^ t.card * 4 := by ring

/-- Dirichlet's simultaneous approximation theorem for a normalized integer vector `b / M`. -/
private lemma dirichlet_approx {n N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (b : Fin n → ℤ) (hble : ∀ i, (b i).natAbs ≤ M)
    (i₀ : Fin n) (hbi₀ : (b i₀).natAbs = M) :
    ∃ (q : ℕ) (p : Fin n → ℤ),
      1 ≤ q ∧ q ≤ N ^ n ∧ p ≠ 0 ∧ (∀ i, (p i).natAbs ≤ q) ∧
      ∀ i, |(q : ℝ) * (b i : ℝ) / (M : ℝ) - (p i : ℝ)| < 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let x : ℕ → Fin n → ℝ := fun q i => (q : ℝ) * (b i : ℝ) / (M : ℝ)
  let box : Fin (N ^ n + 1) → (Fin n → Fin N) := fun q i =>
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract (x q.1 i)⌋, by
      have hfr_lt : Int.fract (x q.1 i) < 1 := Int.fract_lt_one _
      have hlt : (N : ℝ) * Int.fract (x q.1 i) < (N : ℝ) := by nlinarith
      have hfl : ⌊(N : ℝ) * Int.fract (x q.1 i)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      omega⟩
  have hcard : Fintype.card (Fin n → Fin N) < Fintype.card (Fin (N ^ n + 1)) := by
    simp
  obtain ⟨q₁, q₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hdiff_lt : ∀ (a c : Fin (N ^ n + 1)), a.1 < c.1 → box a = box c →
      ∃ (q : ℕ) (p : Fin n → ℤ),
        1 ≤ q ∧ q ≤ N ^ n ∧ p ≠ 0 ∧ (∀ i, (p i).natAbs ≤ q) ∧
        ∀ i, |(q : ℝ) * (b i : ℝ) / (M : ℝ) - (p i : ℝ)| < 1 / (N : ℝ) := by
    intro a c hac hbox
    have herr : ∀ i, |((c.1 - a.1 : ℕ) : ℝ) * (b i : ℝ) / (M : ℝ) -
        ((⌊x c.1 i⌋ - ⌊x a.1 i⌋ : ℤ) : ℝ)| < 1 / (N : ℝ) := by
      intro i
      have hi := congr_arg (fun f => (f i).1) hbox
      simp only [box] at hi
      have ha0 : 0 ≤ ⌊(N : ℝ) * Int.fract (x a.1 i)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hNpos.le (Int.fract_nonneg _))
      have hc0 : 0 ≤ ⌊(N : ℝ) * Int.fract (x c.1 i)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hNpos.le (Int.fract_nonneg _))
      have hfl_eq : ⌊(N : ℝ) * Int.fract (x a.1 i)⌋ = ⌊(N : ℝ) * Int.fract (x c.1 i)⌋ := by omega
      have h1 : (⌊(N : ℝ) * Int.fract (x a.1 i)⌋ : ℝ) ≤ (N : ℝ) * Int.fract (x a.1 i) :=
        Int.floor_le _
      have h2 : (N : ℝ) * Int.fract (x a.1 i) < (⌊(N : ℝ) * Int.fract (x a.1 i)⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have h3 : (⌊(N : ℝ) * Int.fract (x a.1 i)⌋ : ℝ) ≤ (N : ℝ) * Int.fract (x c.1 i) := by
        rw [hfl_eq]; exact Int.floor_le _
      have h4 : (N : ℝ) * Int.fract (x c.1 i) < (⌊(N : ℝ) * Int.fract (x a.1 i)⌋ : ℝ) + 1 := by
        rw [hfl_eq]; exact Int.lt_floor_add_one _
      have hsub : ((c.1 - a.1 : ℕ) : ℝ) * (b i : ℝ) / (M : ℝ) -
          ((⌊x c.1 i⌋ - ⌊x a.1 i⌋ : ℤ) : ℝ) =
          Int.fract (x c.1 i) - Int.fract (x a.1 i) := by
        rw [Nat.cast_sub hac.le, Int.cast_sub]
        simp only [Int.fract, x]
        ring
      rw [hsub, abs_lt]
      constructor
      · rw [neg_lt, lt_div_iff₀ hNpos]; nlinarith
      · rw [lt_div_iff₀ hNpos]; nlinarith
    have hN1 : (1 : ℝ) / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]; exact_mod_cast (show 1 < N by omega)
    refine ⟨c.1 - a.1, fun i => ⌊x c.1 i⌋ - ⌊x a.1 i⌋, by omega, by omega, ?_, ?_, herr⟩
    · intro hp0
      have hi0 := herr i₀
      have hpi0 : ⌊x c.1 i₀⌋ - ⌊x a.1 i₀⌋ = 0 := congr_fun hp0 i₀
      rw [hpi0, Int.cast_zero, sub_zero] at hi0
      have habs : |((c.1 - a.1 : ℕ) : ℝ) * (b i₀ : ℝ) / (M : ℝ)| = ((c.1 - a.1 : ℕ) : ℝ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hMpos,
          abs_real_intCast_eq_natAbs, hbi₀, mul_div_cancel_right₀ _ hMpos.ne']
      rw [habs] at hi0
      have hq1 : (1 : ℝ) ≤ ((c.1 - a.1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ c.1 - a.1 by omega)
      linarith
    · intro i
      have hi := herr i
      have hbm : |(b i : ℝ)| ≤ (M : ℝ) := by
        rw [abs_real_intCast_eq_natAbs]; exact_mod_cast hble i
      have hqbm : |((c.1 - a.1 : ℕ) : ℝ) * (b i : ℝ) / (M : ℝ)| ≤ ((c.1 - a.1 : ℕ) : ℝ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hMpos,
          div_le_iff₀ hMpos]
        exact mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg _)
      have hp_lt : |((⌊x c.1 i⌋ - ⌊x a.1 i⌋ : ℤ) : ℝ)| < ((c.1 - a.1 : ℕ) : ℝ) + 1 := by
        have htri := abs_sub_abs_le_abs_sub ((⌊x c.1 i⌋ - ⌊x a.1 i⌋ : ℤ) : ℝ)
          (((c.1 - a.1 : ℕ) : ℝ) * (b i : ℝ) / (M : ℝ))
        rw [abs_sub_comm] at htri
        linarith
      rw [abs_real_intCast_eq_natAbs] at hp_lt
      have hp_int : (⌊x c.1 i⌋ - ⌊x a.1 i⌋).natAbs < (c.1 - a.1) + 1 := by
        exact_mod_cast hp_lt
      dsimp only
      omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hdiff_lt q₁ q₂ hlt heq
  · exact hdiff_lt q₂ q₁ hgt heq.symm

/-- Adjoining one algebraic element of degree `≤ H` over `k₀` to a finite-dimensional intermediate
field `E` multiplies the degree over `k₀` by at most `H`. -/
private lemma finrank_sup_adjoin_simple_le {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    (E : IntermediateField k₀ L) [FiniteDimensional k₀ ↥E] {x : L} {H : ℕ}
    {P : Polynomial k₀} (hP : P ≠ 0) (hx : Polynomial.aeval x P = 0) (hdeg : P.natDegree ≤ H) :
    FiniteDimensional k₀ ↥(E ⊔ IntermediateField.adjoin k₀ {x}) ∧
      Module.finrank k₀ ↥(E ⊔ IntermediateField.adjoin k₀ {x}) ≤ Module.finrank k₀ ↥E * H := by
  have hx_int : IsIntegral k₀ x := isAlgebraic_iff_isIntegral.mp ⟨P, hP, hx⟩
  let Kx : IntermediateField k₀ L := IntermediateField.adjoin k₀ {x}
  have : FiniteDimensional k₀ ↥Kx := IntermediateField.adjoin.finiteDimensional hx_int
  have hKx_deg : Module.finrank k₀ ↥Kx ≤ H := by
    rw [IntermediateField.adjoin.finrank hx_int]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k₀ x hx) hP).trans hdeg
  let φ : TensorProduct k₀ ↥E ↥Kx →ₐ[k₀] L :=
    Algebra.TensorProduct.productMap E.val Kx.val
  let A : Subalgebra k₀ L := φ.range
  have : FiniteDimensional k₀ ↥A := Module.Finite.range φ.toLinearMap
  have hA_inv : ∀ a : L, a ∈ A → a⁻¹ ∈ A := by
    intro a ha
    by_cases ha0 : a = 0
    · rw [ha0, inv_zero]; exact A.zero_mem
    · let a' : ↥A := ⟨a, ha⟩
      have ha'_ne : a' ≠ 0 := fun h => ha0 (congr_arg Subtype.val h)
      have hint_a' : IsIntegral k₀ a' := Algebra.IsIntegral.isIntegral a'
      let p : Polynomial k₀ := minpoly k₀ a'
      have hp_irr : Irreducible p := minpoly.irreducible hint_a'
      have hp_monic : p.Monic := minpoly.monic hint_a'
      have hc0_ne : p.coeff 0 ≠ 0 := by
        intro hc0
        have hdvdX : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨r, hr⟩ := hdvdX
        rcases hp_irr.isUnit_or_isUnit hr with hX | hr_u
        · exact Polynomial.not_isUnit_X hX
        · have hdeg_r : r.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hr_u
          have hp_deg : p.natDegree = 1 := by
            rw [hr, Polynomial.natDegree_mul Polynomial.X_ne_zero hr_u.ne_zero,
              Polynomial.natDegree_X, hdeg_r]
          have hp_eq : p = Polynomial.X := by
            ext j
            cases j with
            | zero => simp [hc0]
            | succ m =>
              cases m with
              | zero =>
                have : p.coeff 1 = p.leadingCoeff := by rw [Polynomial.leadingCoeff, hp_deg]
                simp [this, hp_monic.leadingCoeff]
              | succ m' =>
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m' + 2 by omega),
                  Polynomial.coeff_X]
                simp
          have hev : Polynomial.aeval a' p = 0 := minpoly.aeval k₀ a'
          rw [hp_eq, Polynomial.aeval_X] at hev
          exact ha'_ne hev
      have hdecomp : p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
        ext j
        cases j with
        | zero => simp
        | succ m => simp [Polynomial.coeff_divX]
      let q : ↥A := Polynomial.aeval a' p.divX
      have hrel : algebraMap k₀ ↥A (p.coeff 0) + a' * q = 0 := by
        have hev : Polynomial.aeval a' p = 0 := minpoly.aeval k₀ a'
        conv_lhs at hev => rw [hdecomp]
        simpa [q] using hev
      have hrelL : algebraMap k₀ L (p.coeff 0) + a * (q : L) = 0 := by
        have := congr_arg Subtype.val hrel
        simpa [a'] using this
      have hinv_eq : a⁻¹ = (-(p.coeff 0)⁻¹) • (q : L) := by
        have hcL : algebraMap k₀ L (p.coeff 0) ≠ 0 :=
          (map_ne_zero_iff (algebraMap k₀ L) (algebraMap k₀ L).injective).mpr hc0_ne
        rw [Algebra.smul_def, map_neg, map_inv₀]
        apply mul_left_cancel₀ ha0
        rw [mul_inv_cancel₀ ha0]
        apply mul_left_cancel₀ hcL
        have : a * (q : L) = -algebraMap k₀ L (p.coeff 0) := by
          linear_combination hrelL
        calc algebraMap k₀ L (p.coeff 0) * 1
            = algebraMap k₀ L (p.coeff 0) := mul_one _
          _ = -(-algebraMap k₀ L (p.coeff 0)) := (neg_neg _).symm
          _ = -(a * (q : L)) := by rw [this]
          _ = algebraMap k₀ L (p.coeff 0) * (a * (-(algebraMap k₀ L (p.coeff 0))⁻¹ * (q : L))) := by
              field_simp
      rw [hinv_eq]
      exact A.smul_mem q.2 _
  let AF : IntermediateField k₀ L :=
    { carrier := (A : Set L)
      mul_mem' := A.mul_mem'
      add_mem' := A.add_mem'
      inv_mem' := hA_inv
      algebraMap_mem' := A.algebraMap_mem' }
  have hE_le : E ≤ AF := by
    intro e he
    exact ⟨TensorProduct.tmul k₀ ⟨e, he⟩ 1, by simp [φ]⟩
  have hKx_le : Kx ≤ AF := by
    intro y hy
    exact ⟨TensorProduct.tmul k₀ 1 ⟨y, hy⟩, by simp [φ]⟩
  have hsup_le : (E ⊔ Kx).toSubmodule ≤ A.toSubmodule := by
    intro z hz
    exact (sup_le hE_le hKx_le) hz
  have hfin_sup : FiniteDimensional k₀ ↥(E ⊔ Kx) := by
    let incl : ↥(E ⊔ Kx) →ₗ[k₀] ↥A :=
      { toFun := fun z => ⟨z.1, hsup_le z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective incl
      (fun _ _ h => Subtype.ext (congr_arg (fun y : ↥A => (y : L)) h))
  have hdeg_sup : Module.finrank k₀ ↥(E ⊔ Kx) ≤ Module.finrank k₀ ↥E * H := by
    calc Module.finrank k₀ ↥(E ⊔ Kx)
        = Module.finrank k₀ (E ⊔ Kx).toSubmodule := rfl
      _ ≤ Module.finrank k₀ A.toSubmodule := Submodule.finrank_mono hsup_le
      _ = Module.finrank k₀ (LinearMap.range φ.toLinearMap) := rfl
      _ ≤ Module.finrank k₀ (TensorProduct k₀ ↥E ↥Kx) := LinearMap.finrank_range_le φ.toLinearMap
      _ = Module.finrank k₀ ↥E * Module.finrank k₀ ↥Kx := Module.finrank_tensorProduct
      _ ≤ Module.finrank k₀ ↥E * H := Nat.mul_le_mul_left _ hKx_deg
  exact ⟨hfin_sup, hdeg_sup⟩

/-- Adjoining `n` algebraic elements of degree `≤ H` over a field `k₀` yields a finite extension
of degree `≤ H^n`. -/
private lemma finrank_adjoin_range_le {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    {n H : ℕ} (α : Fin n → L)
    (hα : ∀ i, ∃ P : Polynomial k₀, P ≠ 0 ∧ Polynomial.aeval (α i) P = 0 ∧ P.natDegree ≤ H) :
    FiniteDimensional k₀ ↥(IntermediateField.adjoin k₀ (Set.range α)) ∧
      Module.finrank k₀ ↥(IntermediateField.adjoin k₀ (Set.range α)) ≤ H ^ n := by
  have hstep : ∀ k (hk : k ≤ n),
      FiniteDimensional k₀ ↥(IntermediateField.adjoin k₀ {z : L | ∃ i : Fin n, i.1 < k ∧ z = α i}) ∧
        Module.finrank k₀ ↥(IntermediateField.adjoin k₀ {z : L | ∃ i : Fin n, i.1 < k ∧ z = α i}) ≤
          H ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hS : ({z : L | ∃ i : Fin n, i.1 < 0 ∧ z = α i}) = ∅ := by ext z; simp
      rw [hS, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by rw [IntermediateField.finrank_bot]; simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hfin_k, hdeg_k⟩ := ih (by omega)
      have : FiniteDimensional k₀
          ↥(IntermediateField.adjoin k₀ {z : L | ∃ i : Fin n, i.1 < k ∧ z = α i}) := hfin_k
      obtain ⟨P, hPne, hProot, hPdeg⟩ := hα ⟨k, hk⟩
      obtain ⟨hfin_sup, hdeg_sup⟩ :=
        finrank_sup_adjoin_simple_le
          (IntermediateField.adjoin k₀ {z : L | ∃ i : Fin n, i.1 < k ∧ z = α i})
          hPne hProot hPdeg
      have hSet : ({z : L | ∃ i : Fin n, i.1 < k + 1 ∧ z = α i}) =
          ({z : L | ∃ i : Fin n, i.1 < k ∧ z = α i}) ∪ {α ⟨k, hk⟩} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hik : i.1 < k
          · exact Or.inl ⟨i, hik, rfl⟩
          · exact Or.inr (congr_arg α (Fin.ext (show i.1 = k by omega)))
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨i, by omega, rfl⟩
          · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
      rw [hSet, IntermediateField.adjoin_union]
      refine ⟨hfin_sup, hdeg_sup.trans ?_⟩
      rw [pow_succ]
      exact Nat.mul_le_mul_right H hdeg_k
  have hS : ({z : L | ∃ i : Fin n, i.1 < n ∧ z = α i}) = Set.range α := by
    ext z
    simp [Fin.is_lt, eq_comm]
  have h := hstep n le_rfl
  rwa [hS] at h

/-- Every root `z ∈ M` (for `M` algebraically closed) of `minpoly F y` (for `y` in a finite
extension `K/F`) is the image of `y` under some `F`-algebra embedding `K →ₐ[F] M`. -/
private lemma exists_algHom_eq_of_isRoot_minpoly {F K M : Type*} [Field F] [Field K] [Field M]
    [Algebra F K] [Algebra F M] [FiniteDimensional F K] [IsAlgClosed M]
    (y : K) (z : M) (hz : Polynomial.aeval z (minpoly F y) = 0) :
    ∃ σ : K →ₐ[F] M, σ y = z := by
  have hy_int : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  let E : IntermediateField F K := IntermediateField.adjoin F {y}
  let pb : PowerBasis F ↥E := IntermediateField.adjoin.powerBasis hy_int
  have hgen : pb.gen = IntermediateField.AdjoinSimple.gen F y :=
    IntermediateField.adjoin.powerBasis_gen hy_int
  have hmp : minpoly F pb.gen = minpoly F y := by
    rw [hgen]
    exact (minpoly.algHom_eq E.val E.val.injective _).symm
  let φ : ↥E →ₐ[F] M := pb.lift z (by rwa [hmp])
  let : Algebra ↥E M := φ.toRingHom.toAlgebra
  have : FiniteDimensional ↥E K := FiniteDimensional.right F ↥E K
  have : Algebra.IsIntegral ↥E K := Algebra.IsIntegral.of_finite ↥E K
  have : Algebra.IsAlgebraic ↥E K := Algebra.IsIntegral.isAlgebraic
  let ψ : K →ₐ[↥E] M := IsAlgClosed.lift
  let σ : K →ₐ[F] M :=
    { toRingHom := ψ.toRingHom
      commutes' := fun q => by
        change ψ (algebraMap F K q) = algebraMap F M q
        rw [IsScalarTower.algebraMap_apply F ↥E K q, ψ.commutes]
        exact φ.commutes q }
  refine ⟨σ, ?_⟩
  change ψ (algebraMap ↥E K (IntermediateField.AdjoinSimple.gen F y)) = z
  rw [ψ.commutes]
  change φ (IntermediateField.AdjoinSimple.gen F y) = z
  rw [← hgen]
  exact pb.lift_gen z _

/-- Bounding the integer exponent `log (v m)` for a nonzero rational integer `m` with `|m| ≤ H`. -/
private lemma neg_log_valuation_intCast_le {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {H D : ℕ} (hD : Module.finrank ℚ K ≤ D) {m : ℤ} (hm : m ≠ 0) (hmH : m.natAbs ≤ H) :
    -(H ^ D : ℤ) ≤ (v.valuation K (m : K)).log := by
  let r : NumberField.RingOfIntegers K := (m : NumberField.RingOfIntegers K)
  have hr_eq : (m : K) = algebraMap (NumberField.RingOfIntegers K) K r := by simp [r]
  have hval_eq : v.valuation K (m : K) = v.intValuation r := by
    rw [hr_eq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hval_ne : v.valuation K (m : K) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact_mod_cast hm
  have hrval_ne : v.intValuation r ≠ 0 := hval_eq ▸ hval_ne
  have hle1 : v.intValuation r ≤ 1 := v.intValuation_le_one r
  rw [hval_eq]
  have hlog_le0 : (v.intValuation r).log ≤ 0 := by
    rw [← WithZero.exp_le_exp, exp_log_of_ne_zero hrval_ne]
    simpa using hle1
  set k : ℕ := (-(v.intValuation r).log).toNat
  have hk_eq : (v.intValuation r).log = -(k : ℤ) := by omega
  have hval_le : v.intValuation r ≤ WithZero.exp (-(k : ℤ)) := by
    rw [← hk_eq, exp_log_of_ne_zero hrval_ne]
  have hdvd : v.asIdeal ^ k ∣ Ideal.span {r} :=
    (v.intValuation_le_pow_iff_dvd r k).mp hval_le
  have hnorm_dvd : Ideal.absNorm (v.asIdeal ^ k) ∣ Ideal.absNorm (Ideal.span {r}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [map_pow, Ideal.absNorm_span_singleton] at hnorm_dvd
  have hr_alg : r = algebraMap ℤ (NumberField.RingOfIntegers K) m := rfl
  rw [hr_alg, Algebra.norm_algebraMap, Int.natAbs_pow] at hnorm_dvd
  have hrank : Module.finrank ℤ (NumberField.RingOfIntegers K) ≤ D := by
    rwa [NumberField.RingOfIntegers.rank]
  have hm_pos : 0 < m.natAbs ^ Module.finrank ℤ (NumberField.RingOfIntegers K) :=
    pow_pos (Int.natAbs_pos.mpr hm) _
  have hnorm_le : (Ideal.absNorm v.asIdeal) ^ k ≤ H ^ D := by
    calc (Ideal.absNorm v.asIdeal) ^ k
        ≤ m.natAbs ^ Module.finrank ℤ (NumberField.RingOfIntegers K) :=
          Nat.le_of_dvd hm_pos hnorm_dvd
      _ ≤ H ^ Module.finrank ℤ (NumberField.RingOfIntegers K) :=
          Nat.pow_le_pow_left hmH _
      _ ≤ H ^ D := by
          have hH1 : 1 ≤ H := by
            have := Int.natAbs_pos.mpr hm; omega
          exact Nat.pow_le_pow_right hH1 hrank
  have h2le : 2 ≤ Ideal.absNorm v.asIdeal := by
    have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      intro h0
      exact v.ne_bot ((Ideal.absNorm_eq_zero_iff).mp h0)
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      intro h1
      exact v.isPrime.ne_top ((Ideal.absNorm_eq_one_iff).mp h1)
    omega
  have hk_le : k ≤ H ^ D := by
    calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (Ideal.absNorm v.asIdeal) ^ k := Nat.pow_le_pow_left h2le k
      _ ≤ H ^ D := hnorm_le
  have hk_le_Z : (k : ℤ) ≤ ((H ^ D : ℕ) : ℤ) := Int.ofNat_le.mpr hk_le
  push_cast at hk_le_Z
  linarith

private lemma valuation_log_mul {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (v (x * y)).log = (v x).log + (v y).log := by
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [map_mul]
  have hx' : v x = WithZero.exp (v x).log := (exp_log_of_ne_zero hvx).symm
  have hy' : v y = WithZero.exp (v y).log := (exp_log_of_ne_zero hvy).symm
  conv_lhs => rw [hx', hy', ← WithZero.exp_add]
  exact WithZero.log_exp _

private lemma valuation_log_zpow {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K} (hx : x ≠ 0) (k : ℤ) :
    (v (x ^ k)).log = k * (v x).log := by
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  set e : ℤ := (v x).log
  have hx' : v x = WithZero.exp e := (exp_log_of_ne_zero hvx).symm
  rw [map_zpow₀, hx']
  have hexp_ne : WithZero.exp e ≠ 0 := WithZero.coe_ne_zero
  induction k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hexp_ne, ← exp_log_of_ne_zero (zpow_ne_zero _ hexp_ne), ih,
      ← WithZero.exp_add, WithZero.log_exp]
    ring
  | pred n ih =>
    rw [zpow_sub_one₀ hexp_ne, ← exp_log_of_ne_zero (zpow_ne_zero _ hexp_ne), ih]
    have hinv : (WithZero.exp e)⁻¹ = WithZero.exp (-e) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← WithZero.exp_add, add_neg_cancel]; rfl
    rw [hinv, ← WithZero.exp_add, WithZero.log_exp]
    ring

private lemma valuation_log_prod {K ι : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (v (∏ i ∈ s, f i)).log = ∑ i ∈ s, (v (f i)).log := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      valuation_log_mul v (hf a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end Mo141139Proof

theorem OMA.solution : type_of% @OMA.S_mo_141139.main := by
  refine ⟨Mo141139Proof.explicitBound, Mo141139Proof.computable_explicitBound, ?_⟩
  intro n H α hα hsmall
  by_cases hn0 : n = 0
  · subst hn0
    exact linearIndependent_empty_type
  have hn_pos : 1 ≤ n := by omega
  by_cases hH0 : H = 0
  · subst hH0
    obtain ⟨_, P, hPne, _, _, hPcoeff⟩ := hα ⟨0, hn_pos⟩
    exfalso
    apply hPne
    ext j
    have := hPcoeff j
    simp only [Nat.le_zero, Int.natAbs_eq_zero] at this
    simp [this]
  have hH_pos : 1 ≤ H := by omega
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hcsum, i_nz, hci_nz⟩ := hdep
  -- Clear denominators to obtain a nonzero integer relation b : Fin n → ℤ.
  let denom : ℕ := ∏ i : Fin n, (c i).den
  have hdenom_pos : 0 < denom := Finset.prod_pos fun i _ => (c i).pos
  let b : Fin n → ℤ := fun i => (c i).num * ((denom / (c i).den : ℕ) : ℤ)
  have hb_cast : ∀ i, (b i : ℚ) = (denom : ℚ) * c i := by
    intro i
    have hdvd : (c i).den ∣ denom := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
    simp only [b, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden_ne]
    field_simp
    have hq := (c i).mul_den_eq_num
    linarith [mul_comm (c i) ((c i).den : ℚ)]
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : (b i_nz : ℚ) = 0 := by rw [congr_fun hb0 i_nz]; simp
    rw [hb_cast i_nz] at h0
    have hd_ne : (denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
    exact hci_nz ((mul_eq_zero.mp h0).resolve_left hd_ne)
  have hbsum : ∑ i : Fin n, (b i : ℂ) * Complex.log (α i) = 0 := by
    have h1 : (denom : ℂ) * ∑ i : Fin n, (c i : ℂ) * Complex.log (α i) = 0 := by
      have hcs : ∑ i : Fin n, (c i : ℂ) * Complex.log (α i) = 0 := by
        simpa [Rat.smul_def] using hcsum
      rw [hcs, mul_zero]
    rw [Finset.mul_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    congr 1
    have := congr_arg (algebraMap ℚ ℂ) (hb_cast i)
    simpa using this
  -- Define explicit constants D, R, N matching explicitBound.
  set D : ℕ := H ^ n
  set B : ℕ := 4 ^ D
  set R : ℕ := D * (2 * B + 1) ^ (D + 1)
  set N : ℕ := 2 + n * H ^ D + (R + 1) * n * H + R * n * (H + 4) + 1
  have hD_pos : 1 ≤ D := Nat.one_le_pow n H hH_pos
  have hR_pos : 1 ≤ R := Nat.mul_pos hD_pos (pow_pos (by positivity) _)
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbound_eq : Mo141139Proof.explicitBound (n, H) = R * N ^ n := rfl
  -- Maximum coordinate M = max_i |b i|.
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => (b i).natAbs)
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  set M : ℕ := (b i₀).natAbs
  have hM_pos : 1 ≤ M := by
    by_contra hM0
    apply hb_ne; funext i
    have hi : (b i).natAbs ≤ M := hi₀_max i (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.mp (by omega)
  -- Case 1: M ≤ N^n (then b itself violates hsmall).
  by_cases hM_small : M ≤ N ^ n
  · refine hsmall b hb_ne (fun i => ?_) hbsum
    rw [hbound_eq]
    calc (b i).natAbs ≤ M := hi₀_max i (Finset.mem_univ i)
      _ ≤ N ^ n := hM_small
      _ = 1 * N ^ n := (one_mul _).symm
      _ ≤ R * N ^ n := Nat.mul_le_mul_right _ hR_pos
  -- Case 2: M > N^n — apply Dirichlet simultaneous approximation.
  obtain ⟨q, p, hq1, hq_le, hp_ne, hp_le, hp_approx⟩ :=
    Mo141139Proof.dirichlet_approx hN_ge2 hM_pos b (fun i => hi₀_max i (Finset.mem_univ i)) i₀ rfl
  -- Build the number field K = ℚ(α_0, ..., α_{n-1}) ⊆ ℂ.
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range α)
  have hK_data := Mo141139Proof.finrank_adjoin_range_le (k₀ := ℚ) α (fun i => by
    obtain ⟨_, P, hPne, hProot, hPdeg, _⟩ := hα i
    have hPQ_ne : P.map (Int.castRingHom ℚ) ≠ 0 := fun h => hPne (by
      ext j
      have := congr_arg (fun q => q.coeff j) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
      exact Int.cast_eq_zero.mp this)
    refine ⟨P.map (Int.castRingHom ℚ), hPQ_ne, ?_,
      Polynomial.natDegree_map_le.trans hPdeg⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp]
    exact hProot)
  have : FiniteDimensional ℚ ↥K := hK_data.1
  have : NumberField ↥K := ⟨⟩
  have hK_deg : Module.finrank ℚ ↥K ≤ D := hK_data.2
  let αK : Fin n → ↥K := fun i => ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hαK_ne : ∀ i, αK i ≠ 0 := fun i h => (hα i).1 (congr_arg Subtype.val h)
  -- Multiplicative relation ∏ α_i^{b_i} = 1 in ℂ and hence in K.
  have hprod_C : ∏ i : Fin n, (α i) ^ (b i) = 1 := by
    have h1 : Complex.exp (∑ i : Fin n, (b i : ℂ) * Complex.log (α i)) = 1 := by
      rw [hbsum, Complex.exp_zero]
    rw [Complex.exp_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_int_mul, Complex.exp_log (hα i).1]
  have hprod_K : ∏ i : Fin n, (αK i) ^ (b i) = 1 := by
    apply Subtype.ext
    have hcoe : K.val (∏ i : Fin n, (αK i) ^ (b i)) = ∏ i : Fin n, (α i) ^ (b i) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀]; rfl
    exact hcoe.trans hprod_C
  -- Candidate algebraic integer γ = ∏ α_i^{p_i} ∈ K.
  let γ : ↥K := ∏ i : Fin n, (αK i) ^ (p i)
  have hγ_ne : γ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hαK_ne i)
  -- Helper: each P_i vanishes at αK i inside K.
  have eval₂_K_eq_zero : ∀ (i : Fin n) (P : Polynomial ℤ),
      P.eval₂ (Int.castRingHom ℂ) (α i) = 0 → P.eval₂ (Int.castRingHom ↥K) (αK i) = 0 := by
    intro i P hProot
    apply Subtype.ext
    have hcoe : K.val.toRingHom (P.eval₂ (Int.castRingHom ↥K) (αK i)) =
        P.eval₂ (Int.castRingHom ℂ) (α i) := by
      rw [Polynomial.hom_eval₂]
      have hcomp : K.val.toRingHom.comp (Int.castRingHom ↥K) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [hcomp]; rfl
    exact hcoe.trans hProot
  -- Step 1: Show γ ∈ 𝒪_K by verifying v(γ) ≤ 1 at every finite place v of 𝒪_K.
  have hγ_mem : γ ∈ (algebraMap (NumberField.RingOfIntegers ↥K) ↥K).range := by
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    have he_bound : ∀ i, |((v.valuation ↥K (αK i)).log : ℝ)| ≤ (H ^ D : ℝ) := by
      intro i
      obtain ⟨_, P, hPne, hProot, _, hPcoeff⟩ := hα i
      have hProotK : P.eval₂ (Int.castRingHom ↥K) (αK i) = 0 := eval₂_K_eq_zero i P hProot
      have hint1 : IsIntegral ℤ ((P.leadingCoeff : ↥K) * αK i) :=
        Mo141139Proof.isIntegral_leadingCoeff_mul_of_eval₂_eq_zero hPne hProotK
      let r1 : NumberField.RingOfIntegers ↥K := ⟨(P.leadingCoeff : ↥K) * αK i, hint1⟩
      have hle1 : v.valuation ↥K ((P.leadingCoeff : ↥K) * αK i) ≤ 1 := by
        change v.valuation ↥K (algebraMap _ _ r1) ≤ 1
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one r1
      have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
      have hprod_ne1 : (P.leadingCoeff : ↥K) * αK i ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hlead_ne) (hαK_ne i)
      have hlog1 : (v.valuation ↥K (P.leadingCoeff : ↥K)).log + (v.valuation ↥K (αK i)).log ≤ 0 := by
        rw [← Mo141139Proof.valuation_log_mul (v.valuation ↥K) (by exact_mod_cast hlead_ne) (hαK_ne i)]
        rw [← WithZero.exp_le_exp,
          Mo141139Proof.exp_log_of_ne_zero ((Valuation.ne_zero_iff _).mpr hprod_ne1)]
        simpa using hle1
      have hlow1 : -(H ^ D : ℤ) ≤ (v.valuation ↥K (P.leadingCoeff : ↥K)).log :=
        Mo141139Proof.neg_log_valuation_intCast_le v hK_deg hlead_ne (hPcoeff P.natDegree)
      -- Reciprocal polynomial for lower bound on log(v(αK i)).
      have hrev_ne : P.reverse ≠ 0 := by
        intro h
        have hc : P.reverse.coeff 0 = 0 := by rw [h, Polynomial.coeff_zero]
        rw [Polynomial.coeff_zero_reverse] at hc
        exact hlead_ne hc
      have hrev_rootK : P.reverse.eval₂ (Int.castRingHom ↥K) (αK i)⁻¹ = 0 := by
        let : Invertible (αK i) := invertibleOfNonzero (hαK_ne i)
        have := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom ↥K) (αK i) P).mpr hProotK
        simpa [invOf_eq_inv] using this
      have hint2 : IsIntegral ℤ ((P.reverse.leadingCoeff : ↥K) * (αK i)⁻¹) :=
        Mo141139Proof.isIntegral_leadingCoeff_mul_of_eval₂_eq_zero hrev_ne hrev_rootK
      let r2 : NumberField.RingOfIntegers ↥K := ⟨(P.reverse.leadingCoeff : ↥K) * (αK i)⁻¹, hint2⟩
      have hle2 : v.valuation ↥K ((P.reverse.leadingCoeff : ↥K) * (αK i)⁻¹) ≤ 1 := by
        change v.valuation ↥K (algebraMap _ _ r2) ≤ 1
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one r2
      have hrl_ne : P.reverse.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hrev_ne
      have hprod_ne2 : (P.reverse.leadingCoeff : ↥K) * (αK i)⁻¹ ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hrl_ne) (inv_ne_zero (hαK_ne i))
      have hlog_inv : (v.valuation ↥K ((αK i)⁻¹)).log = -(v.valuation ↥K (αK i)).log := by
        have := Mo141139Proof.valuation_log_zpow (v.valuation ↥K) (hαK_ne i) (-1)
        simpa using this
      have hlog2 : (v.valuation ↥K (P.reverse.leadingCoeff : ↥K)).log -
          (v.valuation ↥K (αK i)).log ≤ 0 := by
        rw [sub_eq_add_neg, ← hlog_inv,
          ← Mo141139Proof.valuation_log_mul (v.valuation ↥K) (by exact_mod_cast hrl_ne)
            (inv_ne_zero (hαK_ne i)),
          ← WithZero.exp_le_exp,
          Mo141139Proof.exp_log_of_ne_zero ((Valuation.ne_zero_iff _).mpr hprod_ne2)]
        simpa using hle2
      have hrl_H : P.reverse.leadingCoeff.natAbs ≤ H := by
        rw [Polynomial.leadingCoeff, Polynomial.coeff_reverse]
        exact hPcoeff _
      have hlow2 : -(H ^ D : ℤ) ≤ (v.valuation ↥K (P.reverse.leadingCoeff : ↥K)).log :=
        Mo141139Proof.neg_log_valuation_intCast_le v hK_deg hrl_ne hrl_H
      have hlo_Z : -(H ^ D : ℤ) ≤ (v.valuation ↥K (αK i)).log := by linarith
      have hhi_Z : (v.valuation ↥K (αK i)).log ≤ (H ^ D : ℤ) := by linarith
      rw [abs_le]
      constructor
      · exact_mod_cast hlo_Z
      · exact_mod_cast hhi_Z
    have hlog_b : ∑ i : Fin n, (b i : ℝ) * ((v.valuation ↥K (αK i)).log : ℝ) = 0 := by
      have h0 : (v.valuation ↥K (∏ i : Fin n, (αK i) ^ (b i))).log = 0 := by
        rw [hprod_K, map_one]; rfl
      rw [Mo141139Proof.valuation_log_prod (v.valuation ↥K) _ _
        (fun i _ => zpow_ne_zero _ (hαK_ne i))] at h0
      have h0' : ∑ i : Fin n, b i * (v.valuation ↥K (αK i)).log = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
        exact (Mo141139Proof.valuation_log_zpow (v.valuation ↥K) (hαK_ne i) (b i)).symm
      exact_mod_cast h0'
    have hlog_γ : (v.valuation ↥K γ).log = ∑ i : Fin n, p i * (v.valuation ↥K (αK i)).log := by
      rw [Mo141139Proof.valuation_log_prod (v.valuation ↥K) _ _
        (fun i _ => zpow_ne_zero _ (hαK_ne i))]
      exact Finset.sum_congr rfl fun i _ =>
        Mo141139Proof.valuation_log_zpow (v.valuation ↥K) (hαK_ne i) (p i)
    have hlog_γ_lt : |((v.valuation ↥K γ).log : ℝ)| < 1 := by
      have heq_sub : ((v.valuation ↥K γ).log : ℝ) =
          ∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) *
            ((v.valuation ↥K (αK i)).log : ℝ) := by
        have hzero : ((q : ℝ) / (M : ℝ)) *
            ∑ i : Fin n, (b i : ℝ) * ((v.valuation ↥K (αK i)).log : ℝ) = 0 := by
          rw [hlog_b, mul_zero]
        rw [hlog_γ, Int.cast_sum]
        have : ∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) *
            ((v.valuation ↥K (αK i)).log : ℝ) =
            (∑ i : Fin n, (p i : ℝ) * ((v.valuation ↥K (αK i)).log : ℝ)) -
              ((q : ℝ) / (M : ℝ)) *
                ∑ i : Fin n, (b i : ℝ) * ((v.valuation ↥K (αK i)).log : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hzero, sub_zero]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [heq_sub]
      calc |∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) *
              ((v.valuation ↥K (αK i)).log : ℝ)|
          ≤ ∑ i : Fin n, |((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) *
              ((v.valuation ↥K (αK i)).log : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 / (N : ℝ)) * (H ^ D : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul (hp_approx i).le (he_bound i) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (H ^ D : ℝ) / (N : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ < 1 := by
            rw [div_lt_one hN_pos]
            exact_mod_cast (show n * H ^ D < N by omega)
    have hlog_γ_zero : (v.valuation ↥K γ).log = 0 := by
      rw [Mo141139Proof.abs_real_intCast_eq_natAbs] at hlog_γ_lt
      have : (v.valuation ↥K γ).log.natAbs < 1 := by exact_mod_cast hlog_γ_lt
      omega
    rw [← Mo141139Proof.exp_log_of_ne_zero ((Valuation.ne_zero_iff _).mpr hγ_ne), hlog_γ_zero]
    rfl
  obtain ⟨γ₀, hγ₀⟩ := hγ_mem
  -- Step 2: Bound all complex embeddings of γ^k for 1 ≤ k ≤ R + 1.
  have hconj_bound : ∀ (σ : ↥K →ₐ[ℚ] ℂ) (k : ℕ), k ≤ R + 1 → ‖σ (γ ^ k)‖ ≤ 3 := by
    intro σ k hk
    have hσα_ne : ∀ i, σ (αK i) ≠ 0 := fun i => (map_ne_zero_iff σ σ.injective).mpr (hαK_ne i)
    have hlog_σα : ∀ i, |Real.log ‖σ (αK i)‖| ≤ (H : ℝ) := by
      intro i
      obtain ⟨_, P, hPne, hProot, _, hPcoeff⟩ := hα i
      have hProotK : P.eval₂ (Int.castRingHom ↥K) (αK i) = 0 := eval₂_K_eq_zero i P hProot
      have hProotC : P.eval₂ (Int.castRingHom ℂ) (σ (αK i)) = 0 := by
        have h1 : σ.toRingHom (P.eval₂ (Int.castRingHom ↥K) (αK i)) = 0 := by
          rw [hProotK, map_zero]
        rw [Polynomial.hom_eval₂] at h1
        have hcomp : σ.toRingHom.comp (Int.castRingHom ↥K) = Int.castRingHom ℂ :=
          RingHom.ext_int _ _
        rw [hcomp] at h1
        exact h1
      exact Mo141139Proof.abs_log_norm_le_of_eval₂_eq_zero hPne (hσα_ne i) hPcoeff hProotC
    have hprod_σ : ∏ i : Fin n, ‖σ (αK i)‖ ^ (b i) = 1 := by
      have := congr_arg (fun z => ‖σ z‖) hprod_K
      simp only [map_one, norm_one, map_prod, map_zpow₀, norm_prod, norm_zpow] at this
      exact this
    have hlog_bσ : ∑ i : Fin n, (b i : ℝ) * Real.log ‖σ (αK i)‖ = 0 := by
      have := congr_arg Real.log hprod_σ
      rw [Real.log_one, Real.log_prod (fun i _ => zpow_ne_zero _ (norm_pos_iff.mpr (hσα_ne i)).ne')]
        at this
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
      exact (Real.log_zpow ‖σ (αK i)‖ (b i)).symm
    have hlog_γσ : Real.log ‖σ γ‖ = ∑ i : Fin n, (p i : ℝ) * Real.log ‖σ (αK i)‖ := by
      have : ‖σ γ‖ = ∏ i : Fin n, ‖σ (αK i)‖ ^ (p i) := by
        simp only [γ, map_prod, map_zpow₀, norm_prod, norm_zpow]
      rw [this, Real.log_prod (fun i _ => zpow_ne_zero _ (norm_pos_iff.mpr (hσα_ne i)).ne')]
      exact Finset.sum_congr rfl fun i _ => Real.log_zpow ‖σ (αK i)‖ (p i)
    have hlog_γσ_le : |Real.log ‖σ γ‖| ≤ (n : ℝ) * (H : ℝ) / (N : ℝ) := by
      have heq_sub : Real.log ‖σ γ‖ =
          ∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) * Real.log ‖σ (αK i)‖ := by
        have hzero : ((q : ℝ) / (M : ℝ)) *
            ∑ i : Fin n, (b i : ℝ) * Real.log ‖σ (αK i)‖ = 0 := by
          rw [hlog_bσ, mul_zero]
        rw [hlog_γσ]
        have : ∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) * Real.log ‖σ (αK i)‖ =
            (∑ i : Fin n, (p i : ℝ) * Real.log ‖σ (αK i)‖) -
              ((q : ℝ) / (M : ℝ)) * ∑ i : Fin n, (b i : ℝ) * Real.log ‖σ (αK i)‖ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hzero, sub_zero]
      rw [heq_sub]
      calc |∑ i : Fin n, ((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) * Real.log ‖σ (αK i)‖|
          ≤ ∑ i : Fin n, |((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ)) * Real.log ‖σ (αK i)‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (1 / (N : ℝ)) * (H : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul (hp_approx i).le (hlog_σα i) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * (H : ℝ) / (N : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hσγ_pos : 0 < ‖σ γ‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hγ_ne)
    rw [map_pow, norm_pow, ← Real.exp_log (pow_pos hσγ_pos k), Real.log_pow]
    have hexp_le : (k : ℝ) * Real.log ‖σ γ‖ ≤ 1 := by
      calc (k : ℝ) * Real.log ‖σ γ‖
          ≤ (k : ℝ) * |Real.log ‖σ γ‖| := by gcongr; exact le_abs_self _
        _ ≤ ((R + 1 : ℕ) : ℝ) * ((n : ℝ) * (H : ℝ) / (N : ℝ)) := by gcongr
        _ = (((R + 1) * n * H : ℕ) : ℝ) / (N : ℝ) := by push_cast; ring
        _ ≤ 1 := by
            rw [div_le_one hN_pos]
            exact_mod_cast (show (R + 1) * n * H ≤ N by omega)
    calc Real.exp ((k : ℝ) * Real.log ‖σ γ‖) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  -- Step 3: Pigeonhole on γ^1, ..., γ^(R+1) inside the finite set of roots of bounded integer polys.
  let mkPoly : (Fin (D + 1) → Fin (2 * B + 1)) → Polynomial ℤ := fun f =>
    ∑ j : Fin (D + 1), Polynomial.C ((f j : ℤ) - (B : ℤ)) * Polynomial.X ^ (j : ℕ)
  let S_poly : Finset (Polynomial ℤ) := Finset.univ.image mkPoly
  have hS_poly_deg : ∀ Q ∈ S_poly, Q.natDegree ≤ D := by
    intro Q hQ
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hQ
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ j.1).trans (by omega)
  let S_roots : Finset ℂ := S_poly.biUnion fun Q => (Q.map (Int.castRingHom ℂ)).roots.toFinset
  have hS_roots_card : S_roots.card ≤ R := by
    calc S_roots.card
        ≤ ∑ Q ∈ S_poly, ((Q.map (Int.castRingHom ℂ)).roots.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ S_poly, D := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          calc ((Q.map (Int.castRingHom ℂ)).roots.toFinset).card
              ≤ (Q.map (Int.castRingHom ℂ)).roots.card := Multiset.toFinset_card_le _
            _ ≤ (Q.map (Int.castRingHom ℂ)).natDegree := Polynomial.card_roots' _
            _ ≤ Q.natDegree := Polynomial.natDegree_map_le
            _ ≤ D := hS_poly_deg Q hQ
      _ = S_poly.card * D := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * B + 1) ^ (D + 1) * D := by
          gcongr
          calc S_poly.card ≤ Fintype.card (Fin (D + 1) → Fin (2 * B + 1)) :=
                Finset.card_image_le
            _ = (2 * B + 1) ^ (D + 1) := by simp
      _ = R := by ring
  have hpow_mem : ∀ k : Fin (R + 1), ((γ ^ (k.1 + 1) : ↥K) : ℂ) ∈ S_roots := by
    intro k
    let y : ↥K := γ ^ (k.1 + 1)
    let y₀ : NumberField.RingOfIntegers ↥K := γ₀ ^ (k.1 + 1)
    have hy_eq : (y₀ : ↥K) = y := by
      change algebraMap (NumberField.RingOfIntegers ↥K) ↥K y₀ = y
      simp [y, y₀, hγ₀]
    have hy_int : IsIntegral ℤ y := by
      rw [← hy_eq]
      exact y₀.2
    let Q : Polynomial ℤ := minpoly ℤ y
    have hQ_map : minpoly ℚ y = Q.map (Int.castRingHom ℚ) := by
      simpa [Q] using minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy_int
    have hQ_monic : Q.Monic := minpoly.monic hy_int
    have hQ_deg : Q.natDegree ≤ D := by
      have hd1 : Q.natDegree = (minpoly ℚ y).natDegree := by
        rw [hQ_map, hQ_monic.natDegree_map]
      rw [hd1]
      have hd2 : (minpoly ℚ y).natDegree ≤ Module.finrank ℚ ↥K := by
        rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y)]
        exact Submodule.finrank_le (IntermediateField.adjoin ℚ {y}).toSubmodule
      exact hd2.trans hK_deg
    have hQC_monic : (Q.map (Int.castRingHom ℂ)).Monic := hQ_monic.map _
    have hQC_ne : Q.map (Int.castRingHom ℂ) ≠ 0 := hQC_monic.ne_zero
    have hQC_roots : ∀ z ∈ (Q.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 3 := by
      intro z hz
      have hzr : (Q.map (Int.castRingHom ℂ)).IsRoot z := (Polynomial.mem_roots hQC_ne).mp hz
      have hmp_z : Polynomial.aeval z (minpoly ℚ y) = 0 := by
        rw [hQ_map, Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
          RingHom.ext_int _ _
        rw [hcomp]
        simpa [Polynomial.IsRoot, Polynomial.eval_map] using hzr
      obtain ⟨σ, hσ⟩ := Mo141139Proof.exists_algHom_eq_of_isRoot_minpoly y z hmp_z
      rw [← hσ]
      exact hconj_bound σ (k.1 + 1) (by omega)
    have hQ_coeff : ∀ j, (Q.coeff j).natAbs ≤ B := by
      intro j
      have hsplit : (Q.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
      have heq_prod := hsplit.eq_prod_roots
      rw [hQC_monic.leadingCoeff, map_one, one_mul] at heq_prod
      have hcard_r : (Q.map (Int.castRingHom ℂ)).roots.card ≤ D := by
        rw [← hsplit.natDegree_eq_card_roots, hQ_monic.natDegree_map]; exact hQ_deg
      have hnorm : ‖(Q.coeff j : ℂ)‖ ≤ (B : ℝ) := by
        have hc : (Q.coeff j : ℂ) = (Q.map (Int.castRingHom ℂ)).coeff j := by simp
        rw [hc, heq_prod]
        calc ‖(((Q.map (Int.castRingHom ℂ)).roots).map
                (fun z => Polynomial.X - Polynomial.C z)).prod.coeff j‖
            ≤ (4 : ℝ) ^ (Q.map (Int.castRingHom ℂ)).roots.card :=
              Mo141139Proof.norm_coeff_prod_X_sub_C_le _ hQC_roots j
          _ ≤ (4 : ℝ) ^ D := by gcongr; norm_num
          _ = (B : ℝ) := by simp [B]
      rw [Mo141139Proof.norm_intCast_eq_natAbs] at hnorm
      exact_mod_cast hnorm
    have hQ_mem : Q ∈ S_poly := by
      refine Finset.mem_image.mpr ⟨fun j => ⟨(Q.coeff j.1 + (B : ℤ)).toNat, by
        have hcj := hQ_coeff j.1
        have hlo : -(B : ℤ) ≤ Q.coeff j.1 := by omega
        have hhi : Q.coeff j.1 ≤ (B : ℤ) := by omega
        omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp only [mkPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j < D + 1
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp only [↓reduceIte]
          have hcj := hQ_coeff j
          omega
        · intro b _ hb
          have : j ≠ b.1 := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro b _
          have : j ≠ b.1 := by omega
          simp [this]
    refine Finset.mem_biUnion.mpr ⟨Q, hQ_mem, Multiset.mem_toFinset.mpr ?_⟩
    rw [Polynomial.mem_roots hQC_ne, Polynomial.IsRoot, Polynomial.eval_map]
    have hQy : Polynomial.eval₂ (algebraMap ℤ ↥K) y Q = 0 := by
      simpa [Polynomial.aeval_def] using minpoly.aeval ℤ y
    have h1 : K.val.toRingHom (Polynomial.eval₂ (algebraMap ℤ ↥K) y Q) = 0 := by
      rw [hQy, map_zero]
    rw [Polynomial.hom_eval₂] at h1
    have hcomp : K.val.toRingHom.comp (algebraMap ℤ ↥K) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hcomp] at h1
    exact h1
  let g_map : Fin (R + 1) → S_roots := fun k => ⟨((γ ^ (k.1 + 1) : ↥K) : ℂ), hpow_mem k⟩
  have hcard_lt : Fintype.card S_roots < Fintype.card (Fin (R + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]; omega
  obtain ⟨k₁, k₂, hk_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g_map hcard_lt
  have hγ_pow_one : ∃ m : ℕ, 1 ≤ m ∧ m ≤ R ∧ (γ : ℂ) ^ m = 1 := by
    have hval : (γ : ℂ) ^ (k₁.1 + 1) = (γ : ℂ) ^ (k₂.1 + 1) := by
      have := congr_arg Subtype.val hk_eq
      simpa [g_map] using this
    have hγC_ne : (γ : ℂ) ≠ 0 := fun h => hγ_ne (Subtype.ext h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hgt
    · refine ⟨k₂.1 - k₁.1, by omega, by omega, ?_⟩
      have hexp : k₁.1 + 1 + (k₂.1 - k₁.1) = k₂.1 + 1 := by omega
      apply mul_left_cancel₀ (pow_ne_zero (k₁.1 + 1) hγC_ne)
      rw [← pow_add, hexp, mul_one, hval]
    · refine ⟨k₁.1 - k₂.1, by omega, by omega, ?_⟩
      have hexp : k₂.1 + 1 + (k₁.1 - k₂.1) = k₁.1 + 1 := by omega
      apply mul_left_cancel₀ (pow_ne_zero (k₂.1 + 1) hγC_ne)
      rw [← pow_add, hexp, mul_one, ← hval]
  obtain ⟨m, hm1, hmR, hγm⟩ := hγ_pow_one
  -- Step 4: Set β = m * p and conclude ∑ β_i log(α_i) = 0.
  let β : Fin n → ℤ := fun i => (m : ℤ) * p i
  have hβ_ne : β ≠ 0 := by
    intro h
    apply hp_ne; funext i
    have hi : (m : ℤ) * p i = 0 := congr_fun h i
    exact (mul_eq_zero.mp hi).resolve_left (by omega)
  have hβ_le : ∀ i, (β i).natAbs ≤ Mo141139Proof.explicitBound (n, H) := by
    intro i
    rw [hbound_eq]
    simp only [β, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hmR ((hp_le i).trans hq_le)
  have hsum_exp : Complex.exp (∑ i : Fin n, (β i : ℂ) * Complex.log (α i)) = 1 := by
    rw [Complex.exp_sum]
    have h1 : ∏ i : Fin n, Complex.exp ((β i : ℂ) * Complex.log (α i)) =
        (∏ i : Fin n, (α i) ^ (p i)) ^ m := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_int_mul, Complex.exp_log (hα i).1]
      simp only [β]
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [h1]
    have hγ_coe : (γ : ℂ) = ∏ i : Fin n, (α i) ^ (p i) := by
      change K.val (∏ i : Fin n, (αK i) ^ (p i)) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀]; rfl
    rw [← hγ_coe, hγm]
  have hlog_norm_le : ∀ i, ‖Complex.log (α i)‖ ≤ (H : ℝ) + 4 := by
    intro i
    obtain ⟨hα0, P, hPne, hProot, _, hPcoeff⟩ := hα i
    have hre : |Real.log ‖α i‖| ≤ (H : ℝ) :=
      Mo141139Proof.abs_log_norm_le_of_eval₂_eq_zero hPne hα0 hPcoeff hProot
    have him : |(α i).arg| ≤ Real.pi := Complex.abs_arg_le_pi (α i)
    have hsplit : Complex.log (α i) = (Real.log ‖α i‖ : ℂ) + ((α i).arg : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im]
    calc ‖Complex.log (α i)‖
        = ‖(Real.log ‖α i‖ : ℂ) + ((α i).arg : ℂ) * Complex.I‖ := by rw [hsplit]
      _ ≤ ‖(Real.log ‖α i‖ : ℂ)‖ + ‖((α i).arg : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log ‖α i‖| + |(α i).arg| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (H : ℝ) + Real.pi := add_le_add hre him
      _ ≤ (H : ℝ) + 4 := by linarith [Real.pi_lt_four]
  have hsum_norm_lt : ‖∑ i : Fin n, (β i : ℂ) * Complex.log (α i)‖ < 2 * Real.pi := by
    have heq_sub : ∑ i : Fin n, (β i : ℂ) * Complex.log (α i) =
        (m : ℂ) * ∑ i : Fin n, (((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          Complex.log (α i) := by
      have hzero : ((q : ℂ) / (M : ℂ)) * ∑ i : Fin n, (b i : ℂ) * Complex.log (α i) = 0 := by
        rw [hbsum, mul_zero]
      have hinner : ∑ i : Fin n, (((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.log (α i) =
          (∑ i : Fin n, (p i : ℂ) * Complex.log (α i)) -
            ((q : ℂ) / (M : ℂ)) * ∑ i : Fin n, (b i : ℂ) * Complex.log (α i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      rw [hinner, hzero, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [β, Int.cast_mul, Int.cast_natCast]; ring
    rw [heq_sub, norm_mul, Complex.norm_natCast]
    calc (m : ℝ) * ‖∑ i : Fin n, (((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.log (α i)‖
        ≤ (m : ℝ) * ∑ i : Fin n, ‖(((p i : ℝ) - (q : ℝ) * (b i : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            Complex.log (α i)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (m : ℝ) * ∑ _i : Fin n, (1 / (N : ℝ)) * ((H : ℝ) + 4) := by
          gcongr with i _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul (hp_approx i).le (hlog_norm_le i) (norm_nonneg _) (by positivity)
      _ ≤ (R : ℝ) * ((n : ℝ) * ((1 / (N : ℝ)) * ((H : ℝ) + 4))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
      _ = ((R * n * (H + 4) : ℕ) : ℝ) / (N : ℝ) := by push_cast; ring
      _ < 1 := by
          rw [div_lt_one hN_pos]
          exact_mod_cast (show R * n * (H + 4) < N by omega)
      _ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsum_exp
  have hk0 : k = 0 := by
    rw [hk] at hsum_norm_lt
    have hnormk : ‖(k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [hnormk] at hsum_norm_lt
    have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    rw [Mo141139Proof.abs_real_intCast_eq_natAbs] at hk_lt
    have : k.natAbs < 1 := by exact_mod_cast hk_lt
    omega
  have hβ_sum : ∑ i : Fin n, (β i : ℂ) * Complex.log (α i) = 0 := by
    rw [hk, hk0, Int.cast_zero, zero_mul]
  exact hsmall β hβ_ne hβ_le hβ_sum
