import OMAStatements.S_mo_396787
import Mathlib

/-!
# Proof for MO 396787: Continuous Fejér–Riesz Factorization

This file proves `OMA.S_mo_396787.main`: for any compact topological space `X` and any
degree-`N` Laurent polynomial `p(x, z) = ∑_{|k| ≤ N} c_k(x) z^k` with continuous
coefficients `c_k ∈ C(X, ℂ)` satisfying `p(x, z) ∈ [0, ∞)` on `X × Circle`, there exists
a polynomial `q(x, z) = ∑_{0 ≤ k ≤ N} d_k(x) z^k` with `d_k ∈ C(X, ℂ)` such that
`p(x, z) = ‖q(x, z)‖^2` everywhere on `X × Circle`.
-/

namespace OMA.P_mo_396787

open scoped BigOperators
open Polynomial Complex Filter Topology
open OMA.S_mo_396787

section DiscreteFourier

private lemma star_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  change (starRingEnd ℂ) (∑ i ∈ s, f i) = ∑ i ∈ s, (starRingEnd ℂ) (f i)
  exact map_sum (starRingEnd ℂ) f s

private lemma poly_eval_sum_range (P : ℂ[X]) (n : ℕ) (hn : P.natDegree < n) (x : ℂ) :
    P.eval x = ∑ i ∈ Finset.range n, P.coeff i * x ^ i := by
  have h := Polynomial.as_sum_range' P n hn
  conv_lhs => rw [h]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Scalar evaluation of a degree-`N` Laurent polynomial on `Circle`. -/
private noncomputable def laurentPolyVal (N : ℕ) (c : laurentExponents N → ℂ) (z : Circle) : ℂ :=
  ∑ k : laurentExponents N, c k * (z : ℂ) ^ (k : ℤ)

private lemma mem_laurent_zero (N : ℕ) : (0 : ℤ) ∈ laurentExponents N := by
  simp only [laurentExponents, Finset.mem_Icc]
  omega

private lemma mem_laurent_neg {N : ℕ} {k : ℤ} (hk : k ∈ laurentExponents N) :
    -k ∈ laurentExponents N := by
  simp only [laurentExponents, Finset.mem_Icc] at hk ⊢
  omega

private lemma circle_coe_norm (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  Circle.norm_coe z

private lemma circle_coe_inv_eq_star (z : Circle) : (z : ℂ)⁻¹ = star (z : ℂ) := by
  let w : ℂ := (z : ℂ)
  change w⁻¹ = star w
  have hw : ‖w‖ = 1 := circle_coe_norm z
  have h1 : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  exact inv_eq_of_mul_eq_one_right h1

private lemma circle_coe_zpow_star (z : Circle) (k : ℤ) :
    star ((z : ℂ) ^ k) = (z : ℂ) ^ (-k) := by
  rw [star_zpow₀, ← circle_coe_inv_eq_star, inv_zpow, zpow_neg]

private lemma circle_coe_pow_star (z : Circle) (k : ℕ) :
    star ((z : ℂ) ^ k) = (z : ℂ) ^ (-(k : ℤ)) := by
  simpa using circle_coe_zpow_star z k

/-- Primitive `(2N + 1)`-th root of unity on `Circle`. -/
private noncomputable def zeta (N m : ℕ) : Circle :=
  Circle.exp (2 * Real.pi * m / (2 * N + 1))

private lemma zeta_coe (N m : ℕ) :
    (zeta N m : ℂ) = Complex.exp (((2 * Real.pi * m / (2 * N + 1) : ℝ) : ℂ) * Complex.I) := by
  simp [zeta, Circle.coe_exp]

private lemma zeta_pow_eq (N m : ℕ) :
    (zeta N m : ℂ) = (zeta N 1 : ℂ) ^ m := by
  simp only [zeta_coe, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma zeta_one_pow_period (N : ℕ) :
    (zeta N 1 : ℂ) ^ (2 * N + 1) = 1 := by
  simp only [zeta_coe, ← Complex.exp_nat_mul]
  have h : ((2 * N + 1 : ℕ) : ℂ) * (((2 * Real.pi * (1 : ℕ) / (2 * N + 1) : ℝ) : ℂ) * Complex.I) =
      (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have hne : (2 * (N : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < 2 * N + 1 := by positivity
      exact_mod_cast this.ne'
    field_simp [hne]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma zeta_one_pow_ne_one {N : ℕ} {k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 * N) :
    (zeta N 1 : ℂ) ^ k ≠ 1 := by
  simp only [zeta_coe, ← Complex.exp_nat_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.natCast_re, Complex.ofReal_re,
    Complex.natCast_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul,
    Nat.cast_one] at him
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (k : ℝ) * (2 * Real.pi / (2 * N + 1)) = (n : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using him
  have h2 : (k : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) * (2 * N + 1) := by
    calc (k : ℝ) * (2 * Real.pi)
        = (k : ℝ) * (2 * Real.pi / (2 * N + 1)) * (2 * N + 1) := by
          rw [mul_assoc, div_mul_cancel₀ _ hden]
      _ = (n : ℝ) * (2 * Real.pi) * (2 * N + 1) := by rw [h1]
  have heq : (k : ℝ) = (n : ℝ) * (2 * N + 1) :=
    mul_right_cancel₀ hpi (by linarith)
  have heqZ : (k : ℤ) = n * (2 * N + 1 : ℤ) := by exact_mod_cast heq
  rcases le_or_gt n 0 with hn0 | hn1
  · have : n * (2 * N + 1 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by omega)
    omega
  · have : (2 * N + 1 : ℤ) ≤ n * (2 * N + 1 : ℤ) := le_mul_of_one_le_left (by omega) hn1
    omega

private lemma zeta_zpow_sum (N : ℕ) (k : ℤ) (hk1 : -((2 * N : ℤ)) ≤ k) (hk2 : k ≤ 2 * N) :
    ∑ m : Fin (2 * N + 1), (zeta N m : ℂ) ^ k =
      if k = 0 then ((2 * N + 1 : ℕ) : ℂ) else 0 := by
  by_cases h0 : k = 0
  · subst h0
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · simp only [h0, ↓reduceIte]
    have hrewrite : ∀ m : Fin (2 * N + 1),
        (zeta N m : ℂ) ^ k = ((zeta N 1 : ℂ) ^ k) ^ (m : ℕ) := by
      intro m
      rw [zeta_pow_eq, ← zpow_natCast, ← zpow_mul, mul_comm (m : ℤ) k, zpow_mul, zpow_natCast]
    simp_rw [hrewrite, Fin.sum_univ_eq_sum_range]
    have hwk : (zeta N 1 : ℂ) ^ k ≠ 1 := by
      rcases Int.lt_or_lt_of_ne h0 with hneg | hpos
      · have hkpos : 0 < (-k).toNat := by omega
        have hkle : (-k).toNat ≤ 2 * N := by omega
        have hne := zeta_one_pow_ne_one hkpos hkle
        intro heq
        apply hne
        have hkk : ((-k).toNat : ℤ) = -k := by omega
        rw [← zpow_natCast, hkk, zpow_neg, heq, inv_one]
      · have hkpos : 0 < k.toNat := by omega
        have hkle : k.toNat ≤ 2 * N := by omega
        have hne := zeta_one_pow_ne_one hkpos hkle
        have hkk : (k.toNat : ℤ) = k := by omega
        simpa [← zpow_natCast, hkk] using hne
    rw [geom_sum_eq hwk]
    have hpow : ((zeta N 1 : ℂ) ^ k) ^ (2 * N + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k _, zpow_mul, zpow_natCast,
        zeta_one_pow_period, one_zpow]
    rw [hpow, sub_self, zero_div]

private lemma laurent_coeff_fourier (N : ℕ) (c : laurentExponents N → ℂ) (j : laurentExponents N) :
    ∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) * (zeta N m : ℂ) ^ (-(j : ℤ)) =
      ((2 * N + 1 : ℕ) : ℂ) * c j := by
  simp only [laurentPolyVal, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ k : laurentExponents N,
      ∑ m : Fin (2 * N + 1), c k * (zeta N m : ℂ) ^ (k : ℤ) * (zeta N m : ℂ) ^ (-(j : ℤ)) =
        if k = j then ((2 * N + 1 : ℕ) : ℂ) * c j else 0 := by
    intro k
    have hmul : ∀ m : Fin (2 * N + 1),
        c k * (zeta N m : ℂ) ^ (k : ℤ) * (zeta N m : ℂ) ^ (-(j : ℤ)) =
          c k * (zeta N m : ℂ) ^ ((k : ℤ) - (j : ℤ)) := by
      intro m
      rw [mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero _), sub_eq_add_neg]
    simp_rw [hmul, ← Finset.mul_sum]
    have hk := k.2
    have hj := j.2
    simp only [laurentExponents, Finset.mem_Icc] at hk hj
    rw [zeta_zpow_sum N ((k : ℤ) - (j : ℤ)) (by omega) (by omega)]
    by_cases hkj : k = j
    · subst hkj
      simp only [sub_self, ↓reduceIte]
      ring
    · have hsub : (k : ℤ) - (j : ℤ) ≠ 0 := fun h => hkj (Subtype.ext (sub_eq_zero.mp h))
      simp [hkj, hsub]
  simp_rw [hterm]
  simp

private lemma laurent_c_neg_eq_star {N : ℕ} {c : laurentExponents N → ℂ}
    (him : ∀ z : Circle, (laurentPolyVal N c z).im = 0) (j : laurentExponents N) :
    c ⟨-(j : ℤ), mem_laurent_neg j.2⟩ = star (c j) := by
  have h2N : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * N + 1 := by positivity
    exact_mod_cast this.ne'
  apply mul_left_cancel₀ h2N
  have h1 := laurent_coeff_fourier N c ⟨-(j : ℤ), mem_laurent_neg j.2⟩
  have h2 := congrArg star (laurent_coeff_fourier N c j)
  have hstar_nat : star ((2 * N + 1 : ℕ) : ℂ) = ((2 * N + 1 : ℕ) : ℂ) := by simp
  rw [star_mul, hstar_nat] at h2
  calc ((2 * N + 1 : ℕ) : ℂ) * c ⟨-(j : ℤ), mem_laurent_neg j.2⟩
      = ∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) *
          (zeta N m : ℂ) ^ (-(-(j : ℤ))) := h1.symm
    _ = ∑ m : Fin (2 * N + 1), star (laurentPolyVal N c (zeta N m) * (zeta N m : ℂ) ^ (-(j : ℤ))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have him_m : star (laurentPolyVal N c (zeta N m)) = laurentPolyVal N c (zeta N m) :=
          Complex.conj_eq_iff_im.mpr (him (zeta N m))
        have hstar_pow : star ((zeta N m : ℂ) ^ (-(j : ℤ))) = (zeta N m : ℂ) ^ (-(-(j : ℤ))) :=
          circle_coe_zpow_star (zeta N m) (-(j : ℤ))
        rw [star_mul, him_m, hstar_pow, mul_comm]
    _ = star (∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) * (zeta N m : ℂ) ^ (-(j : ℤ))) :=
        (star_sum_finset _ _).symm
    _ = star (c j) * ((2 * N + 1 : ℕ) : ℂ) := h2
    _ = ((2 * N + 1 : ℕ) : ℂ) * star (c j) := mul_comm _ _

private lemma laurent_c_zero_nonneg {N : ℕ} {c : laurentExponents N → ℂ}
    (hnonneg : ∀ z : Circle, 0 ≤ (laurentPolyVal N c z).re ∧ (laurentPolyVal N c z).im = 0) :
    0 ≤ (c ⟨0, mem_laurent_zero N⟩).re ∧ (c ⟨0, mem_laurent_zero N⟩).im = 0 := by
  have h := laurent_coeff_fourier N c ⟨0, mem_laurent_zero N⟩
  simp only [neg_zero, zpow_zero, mul_one] at h
  have hre : (∑ m : Fin (2 * N + 1), (laurentPolyVal N c (zeta N m)).re) =
      ((2 * N + 1 : ℕ) : ℝ) * (c ⟨0, mem_laurent_zero N⟩).re := by
    have := congrArg Complex.re h
    simpa [Complex.mul_re] using this
  have him : (∑ m : Fin (2 * N + 1), (laurentPolyVal N c (zeta N m)).im) =
      ((2 * N + 1 : ℕ) : ℝ) * (c ⟨0, mem_laurent_zero N⟩).im := by
    have := congrArg Complex.im h
    simpa [Complex.mul_im] using this
  have hden : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hsum_nonneg : 0 ≤ ∑ m : Fin (2 * N + 1), (laurentPolyVal N c (zeta N m)).re :=
      Finset.sum_nonneg fun m _ => (hnonneg (zeta N m)).1
    nlinarith
  · have hsum_zero : (∑ m : Fin (2 * N + 1), (laurentPolyVal N c (zeta N m)).im) = 0 :=
      Finset.sum_eq_zero fun m _ => (hnonneg (zeta N m)).2
    nlinarith

private lemma laurent_eq_zero_of_c_zero {N : ℕ} {c : laurentExponents N → ℂ}
    (hnonneg : ∀ z : Circle, 0 ≤ (laurentPolyVal N c z).re ∧ (laurentPolyVal N c z).im = 0)
    (hc0 : (c ⟨0, mem_laurent_zero N⟩).re = 0) :
    ∀ k : laurentExponents N, c k = 0 := by
  have h := laurent_coeff_fourier N c ⟨0, mem_laurent_zero N⟩
  simp only [neg_zero, zpow_zero, mul_one] at h
  have him0 := (laurent_c_zero_nonneg hnonneg).2
  have hc0_eq : c ⟨0, mem_laurent_zero N⟩ = 0 := Complex.ext hc0 him0
  rw [hc0_eq, mul_zero] at h
  have hre_sum : ∑ m : Fin (2 * N + 1), (laurentPolyVal N c (zeta N m)).re = 0 := by
    simpa using congrArg Complex.re h
  have hzeta_zero : ∀ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) = 0 := by
    intro m
    have hre_m : (laurentPolyVal N c (zeta N m)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin (2 * N + 1)) _ => (hnonneg (zeta N i)).1)).mp
        hre_sum m (Finset.mem_univ m)
    exact Complex.ext hre_m (hnonneg (zeta N m)).2
  intro k
  have hk := laurent_coeff_fourier N c k
  have hsum0 : (∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) * (zeta N m : ℂ) ^ (-(k : ℤ))) = 0 :=
    Finset.sum_eq_zero fun m _ => by simp [hzeta_zero m]
  rw [hsum0] at hk
  have h2N : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * N + 1 := by positivity
    exact_mod_cast this.ne'
  exact (mul_eq_zero.mp hk.symm).resolve_left h2N

private lemma parseval_poly {N : ℕ} (c : laurentExponents N → ℂ) (Q : ℂ[X]) (hdeg : Q.natDegree ≤ N)
    (hmatch : ∀ z : Circle, laurentPolyVal N c z = Complex.ofReal (‖Q.eval (z : ℂ)‖ ^ 2)) :
    ∑ k ∈ Finset.range (N + 1), ‖Q.coeff k‖ ^ 2 = (c ⟨0, mem_laurent_zero N⟩).re := by
  have hsq : ∀ z : Circle, Complex.ofReal (‖Q.eval (z : ℂ)‖ ^ 2) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        Q.coeff i * star (Q.coeff j) * (z : ℂ) ^ ((i : ℤ) - j) := by
    intro z
    let w : ℂ := (z : ℂ)
    change Complex.ofReal (‖Q.eval w‖ ^ 2) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        Q.coeff i * star (Q.coeff j) * w ^ ((i : ℤ) - j)
    have hnorm : Complex.ofReal (‖Q.eval w‖ ^ 2) = Q.eval w * star (Q.eval w) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have heval : Q.eval w = ∑ i ∈ Finset.range (N + 1), Q.coeff i * w ^ i :=
      poly_eval_sum_range Q (N + 1) (Nat.lt_succ_of_le hdeg) w
    rw [hnorm, heval, star_sum_finset, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hstar_w : star (w ^ j) = w ^ (-(j : ℤ)) := circle_coe_pow_star z j
    rw [star_mul, hstar_w, zpow_neg, ← zpow_natCast w i, zpow_sub₀ (Circle.coe_ne_zero z) i j]
    dsimp only [w]
    ring
  have hsum_zeta : ∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) =
      ((2 * N + 1 : ℕ) : ℂ) * c ⟨0, mem_laurent_zero N⟩ := by
    simpa using laurent_coeff_fourier N c ⟨0, mem_laurent_zero N⟩
  have hsum_q : ∑ m : Fin (2 * N + 1), Complex.ofReal (‖Q.eval (zeta N m : ℂ)‖ ^ 2) =
      ((2 * N + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range (N + 1), Complex.ofReal (‖Q.coeff k‖ ^ 2) := by
    have h1 : ∑ m : Fin (2 * N + 1), Complex.ofReal (‖Q.eval (zeta N m : ℂ)‖ ^ 2) =
        ∑ m : Fin (2 * N + 1), ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          Q.coeff i * star (Q.coeff j) * (zeta N m : ℂ) ^ ((i : ℤ) - j) :=
      Finset.sum_congr rfl fun m _ => hsq (zeta N m)
    have h2 : (∑ m : Fin (2 * N + 1), ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          Q.coeff i * star (Q.coeff j) * (zeta N m : ℂ) ^ ((i : ℤ) - j)) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          Q.coeff i * star (Q.coeff j) * ∑ m : Fin (2 * N + 1), (zeta N m : ℂ) ^ ((i : ℤ) - j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have hinner : ∀ i ∈ Finset.range (N + 1), ∀ j ∈ Finset.range (N + 1),
        Q.coeff i * star (Q.coeff j) * ∑ m : Fin (2 * N + 1), (zeta N m : ℂ) ^ ((i : ℤ) - j) =
          if j = i then ((2 * N + 1 : ℕ) : ℂ) * Complex.ofReal (‖Q.coeff i‖ ^ 2) else 0 := by
      intro i hi j hj
      rw [Finset.mem_range] at hi hj
      rw [zeta_zpow_sum N ((i : ℤ) - j) (by omega) (by omega)]
      by_cases hji : j = i
      · subst hji
        simp only [sub_self, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        ring
      · have hsub : (i : ℤ) - j ≠ 0 := by omega
        simp [hji, hsub]
    calc ∑ m : Fin (2 * N + 1), Complex.ofReal (‖Q.eval (zeta N m : ℂ)‖ ^ 2)
        = _ := h1
      _ = _ := h2
      _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            if j = i then ((2 * N + 1 : ℕ) : ℂ) * Complex.ofReal (‖Q.coeff i‖ ^ 2) else 0 :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
      _ = ∑ i ∈ Finset.range (N + 1), ((2 * N + 1 : ℕ) : ℂ) * Complex.ofReal (‖Q.coeff i‖ ^ 2) :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = ((2 * N + 1 : ℕ) : ℂ) * ∑ i ∈ Finset.range (N + 1), Complex.ofReal (‖Q.coeff i‖ ^ 2) :=
          (Finset.mul_sum _ _ _).symm
  have heq : ∑ m : Fin (2 * N + 1), laurentPolyVal N c (zeta N m) =
      ∑ m : Fin (2 * N + 1), Complex.ofReal (‖Q.eval (zeta N m : ℂ)‖ ^ 2) :=
    Finset.sum_congr rfl fun m _ => hmatch (zeta N m)
  rw [hsum_zeta, hsum_q] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.ofReal_re] at hre
  have hpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  nlinarith

end DiscreteFourier

section ScalarFejerRiesz

/-- Convert Laurent coefficients on `[-N, N]` to the polynomial `∑_{j=0}^{2N} c_{j-N} X^j`. -/
private noncomputable def laurentToPoly (N : ℕ) (c : laurentExponents N → ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (2 * N + 1),
    C (if hj : j < 2 * N + 1 then
      c ⟨(j : ℤ) - N, by simp only [laurentExponents, Finset.mem_Icc]; omega⟩ else 0) * X ^ j

private lemma laurentToPoly_eval (N : ℕ) (c : laurentExponents N → ℂ) (z : Circle) :
    (laurentToPoly N c).eval (z : ℂ) = (z : ℂ) ^ N * laurentPolyVal N c z := by
  simp only [laurentToPoly, laurentPolyVal, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum]
  have hclean : ∑ j ∈ Finset.range (2 * N + 1),
      (if hj : j < 2 * N + 1 then
        c ⟨(j : ℤ) - N, by simp only [laurentExponents, Finset.mem_Icc]; omega⟩ else 0) *
      (z : ℂ) ^ j =
      ∑ j ∈ (Finset.range (2 * N + 1)).attach,
        c ⟨(j.1 : ℤ) - N, by
          have hj := j.2; rw [Finset.mem_range] at hj
          simp only [laurentExponents, Finset.mem_Icc]; omega⟩ * (z : ℂ) ^ j.1 := by
    rw [← Finset.sum_attach (Finset.range (2 * N + 1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.2; rw [Finset.mem_range] at hj
    simp [hj]
  rw [hclean]
  refine Finset.sum_bij (fun (j : {x : ℕ // x ∈ Finset.range (2 * N + 1)}) _ =>
      (⟨(j.1 : ℤ) - N, by
        have hj := j.2; rw [Finset.mem_range] at hj
        simp only [laurentExponents, Finset.mem_Icc]; omega⟩ : laurentExponents N))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ _ j₂ _ h
    have h' : (j₁.1 : ℤ) - N = (j₂.1 : ℤ) - N := congrArg Subtype.val h
    exact Subtype.ext (by omega)
  · intro k _
    have hk := k.2
    simp only [laurentExponents, Finset.mem_Icc] at hk
    refine ⟨⟨(k.1 + N).toNat, Finset.mem_range.mpr (by omega)⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext (by simp only []; omega)
  · intro j _
    rw [mul_left_comm, ← zpow_natCast (z : ℂ) j.1, ← zpow_natCast (z : ℂ) N,
      ← zpow_add₀ (Circle.coe_ne_zero z)]
    congr 2
    ring

private lemma laurentToPoly_coeff {N : ℕ} (c : laurentExponents N → ℂ) (j : ℕ) :
    (laurentToPoly N c).coeff j =
      if hj : j < 2 * N + 1 then
        c ⟨(j : ℤ) - N, by simp only [laurentExponents, Finset.mem_Icc]; omega⟩
      else 0 := by
  simp only [laurentToPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hne : j ≠ b := by omega
    simp [hne]

private lemma laurentToPoly_natDegree_le (N : ℕ) (c : laurentExponents N → ℂ) :
    (laurentToPoly N c).natDegree ≤ 2 * N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [laurentToPoly_coeff]
  split_ifs with hlt
  · omega
  · rfl

private lemma laurentToPoly_palindromic {N : ℕ} {c : laurentExponents N → ℂ}
    (him : ∀ z : Circle, (laurentPolyVal N c z).im = 0) :
    ∀ j ≤ 2 * N, (laurentToPoly N c).coeff (2 * N - j) = star ((laurentToPoly N c).coeff j) := by
  intro j hj
  rw [laurentToPoly_coeff, laurentToPoly_coeff]
  have h1 : 2 * N - j < 2 * N + 1 := by omega
  have h2 : j < 2 * N + 1 := by omega
  simp only [h1, h2, ↓reduceDIte]
  have heq := laurent_c_neg_eq_star him ⟨(j : ℤ) - N, by simp only [laurentExponents, Finset.mem_Icc]; omega⟩
  convert heq using 2
  ext
  simp only []
  omega

/-- Conjugate-palindromic quadratic factor `(1 - β X) * (X - star β)` for `β : ℂ`. -/
private noncomputable def quadFactor (β : ℂ) : ℂ[X] :=
  (1 - C β * X) * (X - C (star β))

private lemma quadFactor_zero : quadFactor 0 = X := by
  simp [quadFactor]

private lemma quadFactor_ne_zero (β : ℂ) : quadFactor β ≠ 0 := by
  rw [quadFactor]
  refine mul_ne_zero ?_ (X_sub_C_ne_zero _)
  intro h
  have := congrArg (fun p : ℂ[X] => p.eval 0) h
  simp at this

private lemma quadFactor_eq_poly (β : ℂ) :
    quadFactor β = -C β * X ^ 2 + C (1 + β * star β) * X - C (star β) := by
  simp only [quadFactor, map_add, map_one, map_mul]
  ring

private lemma quadFactor_coeff (β : ℂ) :
    (quadFactor β).coeff 0 = -star β ∧
    (quadFactor β).coeff 1 = 1 + β * star β ∧
    (quadFactor β).coeff 2 = -β ∧
    ∀ m : ℕ, 2 < m → (quadFactor β).coeff m = 0 := by
  rw [quadFactor_eq_poly]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [coeff_X_pow]
  · simp [coeff_X_pow]
  · simp [coeff_X_pow, coeff_one]
  · intro m hm
    rcases m with _ | _ | _ | k
    · omega
    · omega
    · omega
    · simp [coeff_mul_X, coeff_one]

private lemma quadFactor_natDegree {β : ℂ} (hβ : β ≠ 0) : (quadFactor β).natDegree = 2 := by
  have hc := quadFactor_coeff β
  have hle : (quadFactor β).natDegree ≤ 2 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hc.2.2.2
  have hge : 2 ≤ (quadFactor β).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc.2.2.1]; simp [hβ])
  omega

private lemma quadFactor_palindromic (β : ℂ) :
    ∀ j ≤ 2, (quadFactor β).coeff (2 - j) = star ((quadFactor β).coeff j) := by
  have hc := quadFactor_coeff β
  intro j hj
  rcases j with _ | _ | _ | j
  · simp [hc.1, hc.2.2.1]
  · simp [hc.2.1, mul_comm]
  · simp [hc.1, hc.2.2.1]
  · omega

private lemma quadFactor_eval_circle (β : ℂ) (z : Circle) :
    (quadFactor β).eval (z : ℂ) = (z : ℂ) * Complex.ofReal (‖1 - β * (z : ℂ)‖ ^ 2) := by
  let w : ℂ := (z : ℂ)
  change (quadFactor β).eval w = w * Complex.ofReal (‖1 - β * w‖ ^ 2)
  simp only [quadFactor, eval_mul, eval_sub, eval_one, eval_C, eval_X]
  have hnorm : Complex.ofReal (‖1 - β * w‖ ^ 2) =
      (1 - β * w) * (1 - star β * star w) := by
    have hconj : 1 - star β * star w = (starRingEnd ℂ) (1 - β * w) := by
      simp
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinv : w⁻¹ = star w := circle_coe_inv_eq_star z
  rw [hnorm, ← hinv]
  have hz : w ≠ 0 := Circle.coe_ne_zero z
  field_simp [hz]

private lemma palRev_eval (k : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ 2 * k) (w : ℂ) (hw : w ≠ 0) :
    (∑ j ∈ Finset.range (2 * k + 1), C (star (P.coeff (2 * k - j))) * X ^ j).eval w =
      w ^ (2 * k) * star (P.eval (star w⁻¹)) := by
  rw [eval_finsetSum, poly_eval_sum_range P (2 * k + 1) (Nat.lt_succ_of_le hdeg),
    star_sum_finset, Finset.mul_sum]
  refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.range (2 * k + 1)) => 2 * k - j)
    (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega)) ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨2 * k - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    simp only [eval_mul, eval_C, eval_pow, eval_X, star_mul, star_pow, star_inv₀, star_star]
    have hjpow : w ^ j = w ^ (2 * k) * (w⁻¹) ^ (2 * k - j) := by
      rw [← zpow_natCast w j, ← zpow_natCast w (2 * k), ← zpow_natCast w⁻¹ (2 * k - j),
        inv_zpow, ← zpow_neg, ← zpow_add₀ hw]
      congr 1
      omega
    rw [hjpow]
    ring

private lemma eval_palindromic (k : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ 2 * k)
    (hpal : ∀ j ≤ 2 * k, P.coeff (2 * k - j) = star (P.coeff j)) (w : ℂ) (hw : w ≠ 0) :
    P.eval w = w ^ (2 * k) * star (P.eval (star w⁻¹)) := by
  have hrev : (∑ j ∈ Finset.range (2 * k + 1), C (star (P.coeff (2 * k - j))) * X ^ j) = P := by
    conv_rhs => rw [Polynomial.as_sum_range' P (2 * k + 1) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hpal j (by omega), star_star, C_mul_X_pow_eq_monomial]
  rw [← palRev_eval k P hdeg w hw, hrev]

/-- At a root `α` on `Circle` of a nonnegative conjugate-palindromic polynomial, the root has
multiplicity at least `2`. -/
private lemma circle_root_sq_dvd (k : ℕ) (P : ℂ[X])
    (hpos : ∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ)).re ∧
      ((z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ)).im = 0)
    {α : ℂ} (hnorm : ‖α‖ = 1) (hroot : P.eval α = 0) :
    (X - C α) ^ 2 ∣ P := by
  obtain ⟨S, hP⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  suffices hS : S.eval α = 0 by
    obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hS
    refine ⟨T, ?_⟩
    rw [hP, hT]
    ring
  set θ₀ : ℝ := Complex.arg α
  have hα_exp : Complex.exp ((θ₀ : ℂ) * Complex.I) = α := by
    have := Complex.norm_mul_exp_arg_mul_I α
    simpa [hnorm, θ₀] using this
  let z : ℝ → Circle := fun t => Circle.exp (θ₀ + t)
  have hz_coe : ∀ t : ℝ, (z t : ℂ) = Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) := fun t =>
    Circle.coe_exp (θ₀ + t)
  have hz_tendsto : Tendsto (fun t : ℝ => (z t : ℂ)) (𝓝 0) (𝓝 α) := by
    simp_rw [hz_coe]
    have hcont : Continuous (fun t : ℝ => Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
    simpa [hα_exp] using hcont.tendsto 0
  have hderiv : HasDerivAt (fun t : ℝ => (z t : ℂ)) (Complex.I * α) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (((θ₀ + t : ℝ) : ℂ) * Complex.I)) Complex.I 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (θ₀ + t : ℝ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add θ₀
      have h2 : HasDerivAt (fun t : ℝ => ((θ₀ + t : ℝ) : ℂ)) 1 0 := h1.ofReal_comp
      simpa using h2.mul_const Complex.I
    have he := hlin.cexp
    have he' : HasDerivAt (fun t : ℝ => Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((θ₀ : ℂ) * Complex.I)) 0 := by
      convert he using 1
      simp [mul_comm]
    simp_rw [hz_coe]
    simpa [hα_exp] using he'
  have hq : Tendsto (fun t : ℝ => ((z t : ℂ) - α) / (t : ℂ)) (𝓝[≠] 0) (𝓝 (Complex.I * α)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hslope : ∀ t : ℝ, t ≠ 0 → slope (fun s : ℝ => (z s : ℂ)) 0 t = ((z t : ℂ) - α) / (t : ℂ) := by
      intro t _
      simp [slope, sub_zero, hz_coe, hα_exp, Complex.real_smul, div_eq_inv_mul]
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hslope t ht
  let f : ℝ → ℂ := fun t => ((z t : ℂ)⁻¹) ^ (k + 1) * S.eval (z t : ℂ)
  have hf_cont : Tendsto f (𝓝 0) (𝓝 (α⁻¹ ^ (k + 1) * S.eval α)) := by
    have h1 : Tendsto (fun t : ℝ => ((z t : ℂ)⁻¹) ^ (k + 1)) (𝓝 0) (𝓝 (α⁻¹ ^ (k + 1))) :=
      ((hz_tendsto.inv₀ (by intro h0; simp [h0] at hnorm)).pow (k + 1))
    have h2 : Tendsto (fun t : ℝ => S.eval (z t : ℂ)) (𝓝 0) (𝓝 (S.eval α)) :=
      S.continuous.continuousAt.tendsto.comp hz_tendsto
    exact h1.mul h2
  have hprod : Tendsto (fun t : ℝ => (((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α))) := by
    have hmul := hq.mul (hf_cont.mono_left nhdsWithin_le_nhds)
    refine hmul.congr fun t => ?_
    simp only [hP, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, f]
    ring
  have hprod_r : Tendsto (fun t : ℝ => (((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)) / (t : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α))) :=
    hprod.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_gt ht)
  have hprod_l : Tendsto (fun t : ℝ => (((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)) / (t : ℂ))
      (𝓝[<] 0) (𝓝 (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α))) :=
    hprod.mono_left (nhdsWithin_mono _ fun _ ht => ne_of_lt ht)
  have hre_nonneg : 0 ≤ (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α)).re := by
    refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hprod_r) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    let num : ℂ := ((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)
    have hpt := hpos (z t)
    change 0 ≤ (num / (t : ℂ)).re
    rw [Complex.div_ofReal_re]
    exact div_nonneg hpt.1 ht.le
  have hre_nonpos : (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α)).re ≤ 0 := by
    refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hprod_l) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    dsimp only [Function.comp_apply]
    let num : ℂ := ((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)
    have hpt := hpos (z t)
    change (num / (t : ℂ)).re ≤ 0
    rw [Complex.div_ofReal_re]
    exact div_nonpos_of_nonneg_of_nonpos hpt.1 ht.le
  have him_zero : (Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α)).im = 0 := by
    refine tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hprod_r) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp only [Function.comp_apply]
    let num : ℂ := ((z t : ℂ)⁻¹) ^ (k + 1) * P.eval (z t : ℂ)
    have hpt := hpos (z t)
    change 0 = (num / (t : ℂ)).im
    rw [Complex.div_ofReal_im, hpt.2, zero_div]
  have hL0 : Complex.I * α * (α⁻¹ ^ (k + 1) * S.eval α) = 0 :=
    Complex.ext (le_antisymm hre_nonpos hre_nonneg) him_zero
  have hα0 : α ≠ 0 := by intro h; simp [h] at hnorm
  rcases mul_eq_zero.mp hL0 with h1 | h2
  · exfalso
    rcases mul_eq_zero.mp h1 with hI | hα
    · exact Complex.I_ne_zero hI
    · exact hα0 hα
  · rcases mul_eq_zero.mp h2 with hpow | hS0
    · exact absurd hpow (pow_ne_zero (k + 1) (inv_ne_zero hα0))
    · exact hS0

/-- Outer polynomial associated to `(a, β) ∈ ℝ × (Fin k → ℂ)`. -/
private noncomputable def outerEval (k : ℕ) (a : ℝ) (β : Fin k → ℂ) : ℂ[X] :=
  C (a : ℂ) * ∏ j : Fin k, (1 - C (β j) * X)

/-- Double (palindromic) polynomial `a^2 * ∏ (1 - β_j X)(X - star β_j)`. -/
private noncomputable def outerDouble (k : ℕ) (a : ℝ) (β : Fin k → ℂ) : ℂ[X] :=
  C ((a ^ 2 : ℝ) : ℂ) * ∏ j : Fin k, quadFactor (β j)

private lemma outerEval_coeff_zero (k : ℕ) (a : ℝ) (β : Fin k → ℂ) :
    (outerEval k a β).coeff 0 = (a : ℂ) := by
  rw [coeff_zero_eq_eval_zero]
  simp [outerEval, eval_prod]

private lemma outerEval_natDegree_le (k : ℕ) (a : ℝ) (β : Fin k → ℂ) :
    (outerEval k a β).natDegree ≤ k := by
  rw [outerEval]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ (Finset.univ : Finset (Fin k)), (1 - C (β j) * X).natDegree
      ≤ ∑ _j ∈ (Finset.univ : Finset (Fin k)), 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [natDegree_one, zero_le, max_eq_right]
        exact (natDegree_C_mul_le _ _).trans (by simp)
    _ = k := by simp

private lemma outerDouble_eval_circle (k : ℕ) (a : ℝ) (β : Fin k → ℂ) (z : Circle) :
    (outerDouble k a β).eval (z : ℂ) =
      (z : ℂ) ^ k * Complex.ofReal (‖(outerEval k a β).eval (z : ℂ)‖ ^ 2) := by
  let w : ℂ := (z : ℂ)
  change (outerDouble k a β).eval w = w ^ k * Complex.ofReal (‖(outerEval k a β).eval w‖ ^ 2)
  simp only [outerDouble, outerEval, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X]
  have hqf : (∏ j : Fin k, (quadFactor (β j)).eval w) =
      (∏ j : Fin k, w) * ∏ j : Fin k, Complex.ofReal (‖1 - β j * w‖ ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa [w] using quadFactor_eval_circle (β j) z
  rw [hqf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnorm_prod : ‖(a : ℂ) * ∏ j : Fin k, (1 - β j * w)‖ ^ 2 =
      a ^ 2 * ∏ j : Fin k, ‖1 - β j * w‖ ^ 2 := by
    rw [norm_mul, norm_prod, mul_pow, Finset.prod_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_prod]
  push_cast
  ring

private lemma quadFactor_star_eq_circle {α : ℂ} (hnorm : ‖α‖ = 1) :
    quadFactor (star α) = -C (star α) * (X - C α) ^ 2 := by
  have hβα : star α * α = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have h1 : 1 - C (star α) * X = -C (star α) * (X - C α) := by
    calc 1 - C (star α) * X = C (star α * α) - C (star α) * X := by rw [hβα, map_one]
      _ = -C (star α) * (X - C α) := by simp [map_mul]; ring
  rw [quadFactor, star_star, h1]
  ring

private lemma palindromic_nonzero_step (k : ℕ) (P : ℂ[X])
    (hdeg : P.natDegree ≤ 2 * (k + 1)) (hP0 : P ≠ 0) (h0 : P.eval 0 ≠ 0)
    (hpal : ∀ j ≤ 2 * (k + 1), P.coeff (2 * (k + 1) - j) = star (P.coeff j))
    (hpos : ∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ)).re ∧
      ((z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ)).im = 0) :
    ∃ (β₀ : ℂ) (R : ℂ[X]), ‖β₀‖ ≤ 1 ∧ P = quadFactor β₀ * R ∧ R ≠ 0 ∧
      R.natDegree ≤ 2 * k ∧
      (∀ j ≤ 2 * k, R.coeff (2 * k - j) = star (R.coeff j)) ∧
      (∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).re ∧
        ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).im = 0) := by
  have hc0 : P.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have hc2k : P.coeff (2 * (k + 1)) ≠ 0 := by
    have h2k := hpal 0 (by omega)
    simp only [Nat.sub_zero] at h2k
    rw [h2k]
    exact star_ne_zero.mpr hc0
  have hdegP : P.natDegree = 2 * (k + 1) :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hc2k)
  have hdeg_pos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP0, hdegP]
    exact_mod_cast (by omega : 0 < 2 * (k + 1))
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_root P (ne_of_gt hdeg_pos)
  have hα₀_root : P.eval α₀ = 0 := hα₀
  have hα₀_ne : α₀ ≠ 0 := fun h => h0 (by simpa [h] using hα₀_root)
  obtain ⟨α, hα_ne, hα_norm, hα_root⟩ : ∃ α : ℂ, α ≠ 0 ∧ ‖α‖ ≤ 1 ∧ P.eval α = 0 := by
    by_cases hle : ‖α₀‖ ≤ 1
    · exact ⟨α₀, hα₀_ne, hle, hα₀_root⟩
    · have hgt : 1 < ‖α₀‖ := lt_of_not_ge hle
      refine ⟨(star α₀)⁻¹, inv_ne_zero (star_ne_zero.mpr hα₀_ne), ?_, ?_⟩
      · rw [norm_inv, norm_star]
        exact inv_le_one_of_one_le₀ hgt.le
      · rw [eval_palindromic (k + 1) P hdeg hpal _ (inv_ne_zero (star_ne_zero.mpr hα₀_ne))]
        simp [hα₀_root]
  have hα_conj_inv_root : P.eval ((star α)⁻¹) = 0 := by
    rw [eval_palindromic (k + 1) P hdeg hpal _ (inv_ne_zero (star_ne_zero.mpr hα_ne))]
    simp [hα_root]
  let β₀ : ℂ := star α
  have hβ₀_ne : β₀ ≠ 0 := star_ne_zero.mpr hα_ne
  have hβ₀_norm : ‖β₀‖ ≤ 1 := by simpa [β₀, norm_star] using hα_norm
  have hdvd : quadFactor β₀ ∣ P := by
    by_cases hnorm1 : ‖α‖ = 1
    · obtain ⟨T, hT⟩ := circle_root_sq_dvd k P hpos hnorm1 hα_root
      refine ⟨-C β₀⁻¹ * T, ?_⟩
      have hq : quadFactor β₀ = -C β₀ * (X - C α) ^ 2 := quadFactor_star_eq_circle hnorm1
      have hinv : C β₀ * C β₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hβ₀_ne, map_one]
      rw [hT, hq]
      calc (X - C α) ^ 2 * T
          = (C β₀ * C β₀⁻¹) * ((X - C α) ^ 2 * T) := by rw [hinv, one_mul]
        _ = (-C β₀ * (X - C α) ^ 2) * (-C β₀⁻¹ * T) := by ring
    · have hlt1 : ‖α‖ < 1 := lt_of_le_of_ne hα_norm hnorm1
      have hne_pair : β₀⁻¹ ≠ α := by
        intro h
        have hn : ‖β₀⁻¹‖ = ‖α‖ := congrArg norm h
        rw [norm_inv] at hn
        have hnβ : ‖β₀‖ = ‖α‖ := by simp [β₀]
        rw [hnβ] at hn
        have : ‖α‖ ^ 2 = 1 := by
          calc ‖α‖ ^ 2 = ‖α‖ * ‖α‖ := sq _
            _ = ‖α‖ * ‖α‖⁻¹ := by conv_rhs => rw [hn]
            _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hα_ne)
        nlinarith [norm_nonneg α]
      obtain ⟨S, hPS⟩ := Polynomial.dvd_iff_isRoot.mpr hα_root
      have hS_root : S.eval β₀⁻¹ = 0 := by
        have hev := hα_conj_inv_root
        change P.eval β₀⁻¹ = 0 at hev
        rw [hPS, eval_mul, eval_sub, eval_X, eval_C] at hev
        exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne_pair)
      obtain ⟨T, hST⟩ := Polynomial.dvd_iff_isRoot.mpr hS_root
      refine ⟨-C β₀⁻¹ * T, ?_⟩
      have h1 : 1 - C β₀ * X = -C β₀ * (X - C β₀⁻¹) := by
        calc 1 - C β₀ * X = C (β₀ * β₀⁻¹) - C β₀ * X := by rw [mul_inv_cancel₀ hβ₀_ne, map_one]
          _ = -C β₀ * (X - C β₀⁻¹) := by simp [map_mul]; ring
      have hstar_β₀ : star β₀ = α := by simp [β₀]
      have hinv : C β₀ * C β₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hβ₀_ne, map_one]
      rw [hPS, hST, quadFactor, h1, hstar_β₀]
      calc (X - C α) * ((X - C β₀⁻¹) * T)
          = (C β₀ * C β₀⁻¹) * ((X - C α) * ((X - C β₀⁻¹) * T)) := by rw [hinv, one_mul]
        _ = (-C β₀ * (X - C β₀⁻¹) * (X - C α)) * (-C β₀⁻¹ * T) := by ring
  obtain ⟨R, hPR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h => hP0 (by rw [hPR, h, mul_zero])
  have hdegR : R.natDegree = 2 * k := by
    have hnat : P.natDegree = (quadFactor β₀).natDegree + R.natDegree := by
      rw [hPR, Polynomial.natDegree_mul (quadFactor_ne_zero β₀) hR0]
    rw [hdegP, quadFactor_natDegree hβ₀_ne] at hnat
    omega
  have hpalR : ∀ j ≤ 2 * k, R.coeff (2 * k - j) = star (R.coeff j) := by
    let R_rev : ℂ[X] := ∑ j ∈ Finset.range (2 * k + 1), C (star (R.coeff (2 * k - j))) * X ^ j
    let Q_rev : ℂ[X] := ∑ j ∈ Finset.range 3, C (star ((quadFactor β₀).coeff (2 - j))) * X ^ j
    have hQ_rev : Q_rev = quadFactor β₀ := by
      dsimp only [Q_rev]
      conv_rhs => rw [Polynomial.as_sum_range' (quadFactor β₀) 3 (by rw [quadFactor_natDegree hβ₀_ne]; omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [quadFactor_palindromic β₀ j (by omega), star_star, C_mul_X_pow_eq_monomial]
    have heval_nz : ∀ w : ℂ, w ≠ 0 → (quadFactor β₀ * R_rev).eval w = (quadFactor β₀ * R).eval w := by
      intro w hw
      have h1 := palRev_eval 1 (quadFactor β₀) (by rw [quadFactor_natDegree hβ₀_ne]) w hw
      have h2 := palRev_eval k R (by omega) w hw
      have h3 := eval_palindromic (k + 1) P hdeg hpal w hw
      calc (quadFactor β₀ * R_rev).eval w
          = Q_rev.eval w * R_rev.eval w := by rw [hQ_rev, eval_mul]
        _ = (w ^ 2 * star ((quadFactor β₀).eval (star w⁻¹))) * (w ^ (2 * k) * star (R.eval (star w⁻¹))) := by
          rw [h1, h2]
        _ = w ^ (2 * (k + 1)) * star ((quadFactor β₀ * R).eval (star w⁻¹)) := by
          rw [eval_mul, star_mul]
          ring
        _ = P.eval w := by rw [← hPR, ← h3]
        _ = (quadFactor β₀ * R).eval w := by rw [hPR]
    have hmul_eq : quadFactor β₀ * R_rev = quadFactor β₀ * R := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : (Set.range (fun n : ℕ => ((n : ℂ) + 1))).Infinite := by
        refine Set.infinite_range_of_injective fun m n h => ?_
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at this
        exact_mod_cast add_right_cancel this
      refine hinf.mono ?_
      rintro _ ⟨n, rfl⟩
      exact heval_nz ((n : ℂ) + 1) (by
        intro h
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n])
    have hR_rev : R_rev = R := mul_left_cancel₀ (quadFactor_ne_zero β₀) hmul_eq
    intro j hj
    have hc := congrArg (fun q : ℂ[X] => q.coeff j) hR_rev
    have hj' : j ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    simp only [R_rev, finsetSum_coeff, coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j] at hc
    · have hc' : star (R.coeff (2 * k - j)) = R.coeff j := by simpa using hc
      calc R.coeff (2 * k - j) = star (star (R.coeff (2 * k - j))) := (star_star _).symm
        _ = star (R.coeff j) := by rw [hc']
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exact absurd hj' hnot
  have hposR : ∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).re ∧
      ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).im = 0 := by
    have haway : ∀ z : Circle, 1 - β₀ * (z : ℂ) ≠ 0 →
        0 ≤ ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).re ∧ ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).im = 0 := by
      intro z hnz
      have hpos_norm : 0 < ‖1 - β₀ * (z : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
      have hrel : (z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ) =
          ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)) * Complex.ofReal (‖1 - β₀ * (z : ℂ)‖ ^ 2) := by
        rw [hPR, eval_mul, quadFactor_eval_circle]
        have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
        rw [pow_succ']
        field_simp [hz]
      let A : ℂ := (z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)
      have hA : (z : ℂ)⁻¹ ^ (k + 1) * P.eval (z : ℂ) = A * Complex.ofReal (‖1 - β₀ * (z : ℂ)‖ ^ 2) := hrel
      have hp1 : 0 ≤ A.re * ‖1 - β₀ * (z : ℂ)‖ ^ 2 := by
        have h := (hpos z).1
        rw [hA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
        exact h
      have hp2 : A.im * ‖1 - β₀ * (z : ℂ)‖ ^ 2 = 0 := by
        have h := (hpos z).2
        rw [hA, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h
        exact h
      exact ⟨nonneg_of_mul_nonneg_left hp1 hpos_norm, (mul_eq_zero.mp hp2).resolve_right hpos_norm.ne'⟩
    intro z
    by_cases hnz : 1 - β₀ * (z : ℂ) ≠ 0
    · exact haway z hnz
    · push Not at hnz
      have hβz : β₀ * (z : ℂ) = 1 := (sub_eq_zero.mp hnz).symm
      set θ₀ : ℝ := Complex.arg (z : ℂ)
      have hz_norm : ‖(z : ℂ)‖ = 1 := circle_coe_norm z
      have hz_exp : Complex.exp ((θ₀ : ℂ) * Complex.I) = (z : ℂ) := by
        simpa [hz_norm, θ₀] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      let γc : ℝ → Circle := fun t => Circle.exp (θ₀ + t)
      have hγ_coe : ∀ t : ℝ, (γc t : ℂ) = Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) := fun t =>
        Circle.coe_exp (θ₀ + t)
      have hγ_tendsto : Tendsto (fun t : ℝ => (γc t : ℂ)) (𝓝[>] 0) (𝓝 (z : ℂ)) := by
        simp_rw [hγ_coe]
        have hcont : Continuous (fun t : ℝ => Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
        simpa [hz_exp] using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have hγ_ne : ∀ t : ℝ, 0 < t → t < 1 → 1 - β₀ * (γc t : ℂ) ≠ 0 := by
        intro t ht0 ht1 heq
        have h1 : β₀ * (γc t : ℂ) = 1 := (sub_eq_zero.mp heq).symm
        have h2 : (γc t : ℂ) = (z : ℂ) := by
          calc (γc t : ℂ) = 1 * (γc t : ℂ) := (one_mul _).symm
            _ = ((z : ℂ) * β₀) * (γc t : ℂ) := by rw [mul_comm (z : ℂ) β₀, hβz]
            _ = (z : ℂ) * (β₀ * (γc t : ℂ)) := by ring
            _ = (z : ℂ) := by rw [h1, mul_one]
        rw [← hz_exp, hγ_coe] at h2
        simp only [Complex.ofReal_add, add_mul, Complex.exp_add] at h2
        have hexp_ne : Complex.exp ((θ₀ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        have ht1' : Complex.exp ((t : ℂ) * Complex.I) = 1 := (mul_eq_left₀ hexp_ne).mp h2
        rw [Complex.exp_eq_one_iff] at ht1'
        obtain ⟨n, hn⟩ := ht1'
        have him : t = (n : ℝ) * (2 * Real.pi) := by
          have h := congrArg Complex.im hn
          simp at h
          linarith
        rcases le_or_gt n 0 with hn0 | hn1
        · have : (n : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn0) (by positivity)
          linarith
        · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have : 2 * Real.pi ≤ (n : ℝ) * (2 * Real.pi) := le_mul_of_one_le_left (by positivity) hn_ge
          linarith [Real.pi_gt_three]
      let val : ℝ → ℂ := fun t => (γc t : ℂ)⁻¹ ^ k * R.eval (γc t : ℂ)
      have hval_tendsto : Tendsto val (𝓝[>] 0) (𝓝 ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ))) := by
        have h1 : Tendsto (fun t : ℝ => (γc t : ℂ)⁻¹ ^ k) (𝓝[>] 0) (𝓝 ((z : ℂ)⁻¹ ^ k)) :=
          (hγ_tendsto.inv₀ (Circle.coe_ne_zero z)).pow k
        have h2 : Tendsto (fun t : ℝ => R.eval (γc t : ℂ)) (𝓝[>] 0) (𝓝 (R.eval (z : ℂ))) :=
          R.continuous.continuousAt.tendsto.comp hγ_tendsto
        exact h1.mul h2
      constructor
      · refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hval_tendsto) ?_
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [hIoo] with t ht
        exact (haway (γc t) (hγ_ne t ht.1 ht.2)).1
      · refine tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hval_tendsto) ?_
        refine tendsto_const_nhds.congr' ?_
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [hIoo] with t ht
        exact (haway (γc t) (hγ_ne t ht.1 ht.2)).2.symm
  exact ⟨β₀, R, hβ₀_norm, hPR, hR0, hdegR.le, hpalR, hposR⟩

/-- Core palindromic factorization: every nonzero conjugate-palindromic polynomial of degree `≤ 2k`
that is nonnegative on `Circle` (when divided by `z^k`) factors as `outerDouble k a β` with
`0 < a` and `∀ j, ‖β j‖ ≤ 1`. -/
private lemma palindromic_factor :
    ∀ (k : ℕ) (P : ℂ[X]),
      P.natDegree ≤ 2 * k → P ≠ 0 →
      (∀ j ≤ 2 * k, P.coeff (2 * k - j) = star (P.coeff j)) →
      (∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ k * P.eval (z : ℂ)).re ∧
        ((z : ℂ)⁻¹ ^ k * P.eval (z : ℂ)).im = 0) →
      ∃ (a : ℝ) (β : Fin k → ℂ), 0 < a ∧ (∀ j, ‖β j‖ ≤ 1) ∧ P = outerDouble k a β
  | 0, P, hdeg, hP0, _, hpos => by
    rw [Nat.mul_zero, Nat.le_zero] at hdeg
    have hP : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have h1 := hpos 1
    simp only [Circle.coe_one, inv_one, one_pow, one_mul] at h1
    rw [hP, eval_C] at h1
    have hc_ne : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hP, h, map_zero])
    have hre_pos : 0 < (P.coeff 0).re := by
      rcases lt_or_eq_of_le h1.1 with hlt | heq
      · exact hlt
      · exfalso; exact hc_ne (Complex.ext heq.symm h1.2)
    refine ⟨Real.sqrt (P.coeff 0).re, Fin.elim0, Real.sqrt_pos.mpr hre_pos, fun j => Fin.elim0 j, ?_⟩
    rw [outerDouble]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    conv_lhs => rw [hP]
    congr 1
    rw [Real.sq_sqrt hre_pos.le]
    exact Complex.ext rfl (by simpa using h1.2)
  | k + 1, P, hdeg, hP0, hpal, hpos => by
    by_cases h0 : P.eval 0 = 0
    · obtain ⟨R, hPR⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      simp only [map_zero, sub_zero] at hPR
      have hR0 : R ≠ 0 := fun h => hP0 (by rw [hPR, h, mul_zero])
      have hc0 : P.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
      have hc2k : P.coeff (2 * (k + 1)) = 0 := by
        have := hpal 0 (by omega)
        simpa [hc0] using this
      have hdegP : P.natDegree ≤ 2 * k + 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        by_cases hjeq : j = 2 * (k + 1)
        · subst hjeq; exact hc2k
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hdegR : R.natDegree ≤ 2 * k := by
        have hnat : P.natDegree = 1 + R.natDegree := by
          rw [hPR, Polynomial.natDegree_mul X_ne_zero hR0, Polynomial.natDegree_X]
        omega
      have hpalR : ∀ j ≤ 2 * k, R.coeff (2 * k - j) = star (R.coeff j) := by
        intro j hj
        have h1 : P.coeff (2 * k + 1 - j) = R.coeff (2 * k - j) := by
          have hk1 : 2 * k + 1 - j = (2 * k - j) + 1 := by omega
          rw [hk1, hPR, Polynomial.coeff_X_mul]
        have h2 : P.coeff (j + 1) = R.coeff j := by
          rw [hPR, Polynomial.coeff_X_mul]
        rw [← h1, ← h2]
        have := hpal (j + 1) (by omega)
        convert this using 2
        omega
      have hposR : ∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).re ∧
          ((z : ℂ)⁻¹ ^ k * R.eval (z : ℂ)).im = 0 := by
        intro z
        let w : ℂ := (z : ℂ)
        have heq : w⁻¹ ^ k * R.eval w = w⁻¹ ^ (k + 1) * P.eval w := by
          rw [hPR, eval_mul, eval_X]
          have hz : w ≠ 0 := Circle.coe_ne_zero z
          rw [pow_succ']
          field_simp [hz]
        change 0 ≤ (w⁻¹ ^ k * R.eval w).re ∧ (w⁻¹ ^ k * R.eval w).im = 0
        rw [heq]
        exact hpos z
      obtain ⟨a, β, ha, hβ, hReq⟩ := palindromic_factor k R hdegR hR0 hpalR hposR
      refine ⟨a, Fin.cons 0 β, ha, Fin.cases (by simp) hβ, ?_⟩
      rw [hPR, hReq, outerDouble, outerDouble, Fin.prod_univ_succ, Fin.cons_zero, quadFactor_zero]
      simp only [Fin.cons_succ]
      ring
    · obtain ⟨β₀, R, hβ₀_norm, hPR, hR0, hdegR, hpalR, hposR⟩ :=
        palindromic_nonzero_step k P hdeg hP0 h0 hpal hpos
      obtain ⟨a, β, ha, hβ, hReq⟩ := palindromic_factor k R hdegR hR0 hpalR hposR
      refine ⟨a, Fin.cons β₀ β, ha, Fin.cases hβ₀_norm hβ, ?_⟩
      rw [hPR, hReq, outerDouble, outerDouble, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      ring

private lemma scalar_fejer_riesz {N : ℕ} {c : laurentExponents N → ℂ}
    (hnonneg : ∀ z : Circle, 0 ≤ (laurentPolyVal N c z).re ∧ (laurentPolyVal N c z).im = 0)
    (hc0 : 0 < (c ⟨0, mem_laurent_zero N⟩).re) :
    ∃ (a : ℝ) (β : Fin N → ℂ), 0 < a ∧ (∀ j, ‖β j‖ ≤ 1) ∧
      ∀ z : Circle, laurentPolyVal N c z = Complex.ofReal (‖(outerEval N a β).eval (z : ℂ)‖ ^ 2) := by
  let P := laurentToPoly N c
  have hP0 : P ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q : ℂ[X] => q.coeff N) h
    rw [laurentToPoly_coeff] at hcoeff
    have hlt : N < 2 * N + 1 := by omega
    simp only [hlt, ↓reduceDIte, sub_self, coeff_zero] at hcoeff
    rw [hcoeff] at hc0
    simp at hc0
  have hdeg : P.natDegree ≤ 2 * N := laurentToPoly_natDegree_le N c
  have hpal : ∀ j ≤ 2 * N, P.coeff (2 * N - j) = star (P.coeff j) :=
    laurentToPoly_palindromic (fun z => (hnonneg z).2)
  have hpos : ∀ z : Circle, 0 ≤ ((z : ℂ)⁻¹ ^ N * P.eval (z : ℂ)).re ∧
      ((z : ℂ)⁻¹ ^ N * P.eval (z : ℂ)).im = 0 := by
    intro z
    let w : ℂ := (z : ℂ)
    have hev : w⁻¹ ^ N * P.eval w = laurentPolyVal N c z := by
      change w⁻¹ ^ N * (laurentToPoly N c).eval w = laurentPolyVal N c z
      rw [laurentToPoly_eval]
      have hz : w ≠ 0 := Circle.coe_ne_zero z
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero N hz)]
    change 0 ≤ (w⁻¹ ^ N * P.eval w).re ∧ (w⁻¹ ^ N * P.eval w).im = 0
    rw [hev]
    exact hnonneg z
  obtain ⟨a, β, ha, hβ, hPeq⟩ := palindromic_factor N P hdeg hP0 hpal hpos
  refine ⟨a, β, ha, hβ, fun z => ?_⟩
  have h1 := laurentToPoly_eval N c z
  have h2 := outerDouble_eval_circle N a β z
  change P.eval (z : ℂ) = (z : ℂ) ^ N * laurentPolyVal N c z at h1
  rw [hPeq, h2] at h1
  exact mul_left_cancel₀ (pow_ne_zero N (Circle.coe_ne_zero z)) h1.symm

end ScalarFejerRiesz

section UniquenessAndContinuity

private lemma outerDouble_unique :
    ∀ (k : ℕ) (a₁ a₂ : ℝ) (β₁ β₂ : Fin k → ℂ),
      0 < a₁ → 0 < a₂ → (∀ j, ‖β₁ j‖ ≤ 1) → (∀ j, ‖β₂ j‖ ≤ 1) →
      outerDouble k a₁ β₁ = outerDouble k a₂ β₂ →
      outerEval k a₁ β₁ = outerEval k a₂ β₂
  | 0, a₁, a₂, _, _, ha₁, ha₂, _, _, heq => by
    simp only [outerDouble, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at heq
    have hc := congrArg (fun p : ℂ[X] => (p.coeff 0).re) heq
    simp only [coeff_C_zero, Complex.ofReal_re] at hc
    have haeq : a₁ = a₂ := by nlinarith
    simp only [outerEval, Finset.univ_eq_empty, Finset.prod_empty, mul_one, haeq]
  | k + 1, a₁, a₂, β₁, β₂, ha₁, ha₂, hβ₁, hβ₂, heq => by
    have hex_match : ∃ j : Fin (k + 1), β₂ j = β₁ 0 := by
      by_cases h0 : β₁ 0 = 0
      · have hev0 : (outerDouble (k + 1) a₁ β₁).eval 0 = 0 := by
          simp [outerDouble, Fin.prod_univ_succ, h0, quadFactor_zero]
        rw [heq] at hev0
        simp only [outerDouble, eval_mul, eval_C, eval_prod, Complex.ofReal_pow] at hev0
        have ha2_ne : (a₂ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha₂.ne')
        have hprod0 := (mul_eq_zero.mp hev0).resolve_left ha2_ne
        rw [Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨j, _, hj0⟩ := hprod0
        refine ⟨j, ?_⟩
        simp only [quadFactor, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero, sub_zero,
          one_mul, zero_sub, neg_eq_zero] at hj0
        simpa [h0] using star_eq_zero.mp hj0
      · have hw_norm : 0 < ‖star (β₁ 0)‖ ∧ ‖star (β₁ 0)‖ ≤ 1 := by
          simpa using And.intro (norm_pos_iff.mpr h0) (hβ₁ 0)
        have hevw : (outerDouble (k + 1) a₁ β₁).eval (star (β₁ 0)) = 0 := by
          simp only [outerDouble, Fin.prod_univ_succ, eval_mul, eval_C, eval_prod]
          have hq : (quadFactor (β₁ 0)).eval (star (β₁ 0)) = 0 := by simp [quadFactor]
          rw [hq, zero_mul, mul_zero]
        rw [heq] at hevw
        simp only [outerDouble, eval_mul, eval_C, eval_prod, Complex.ofReal_pow] at hevw
        have ha2_ne : (a₂ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ha₂.ne')
        have hprod0 := (mul_eq_zero.mp hevw).resolve_left ha2_ne
        rw [Finset.prod_eq_zero_iff] at hprod0
        obtain ⟨j, _, hj0⟩ := hprod0
        refine ⟨j, ?_⟩
        simp only [quadFactor, eval_mul, eval_sub, eval_one, eval_C, eval_X] at hj0
        rcases mul_eq_zero.mp hj0 with hleft | hright
        · have hmul1 : β₂ j * star (β₁ 0) = 1 := (sub_eq_zero.mp hleft).symm
          have hnorm1 : ‖β₂ j‖ * ‖star (β₁ 0)‖ = 1 := by
            simpa [norm_mul] using congrArg norm hmul1
          have hw1 : ‖star (β₁ 0)‖ = 1 := by
            nlinarith [hβ₂ j, norm_nonneg (β₂ j), hw_norm.1, hw_norm.2]
          have h1 : ‖β₁ 0‖ = 1 := by simpa using hw1
          have hstarw : β₁ 0 * star (β₁ 0) = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
            norm_num
          have hmul_eq : β₂ j * star (β₁ 0) = β₁ 0 * star (β₁ 0) := by
            rw [hmul1, hstarw]
          exact mul_right_cancel₀ (star_ne_zero.mpr h0) hmul_eq
        · have := sub_eq_zero.mp hright
          exact star_inj.mp this.symm
    obtain ⟨j₀, hj₀⟩ := hex_match
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j₀
    let β₂' : Fin (k + 1) → ℂ := β₂ ∘ σ
    have hβ₂'_zero : β₂' 0 = β₁ 0 := by simp [β₂', σ, hj₀]
    have hprod_perm : ∏ j : Fin (k + 1), quadFactor (β₂ j) = ∏ j : Fin (k + 1), quadFactor (β₂' j) :=
      (Equiv.prod_comp σ (fun j => quadFactor (β₂ j))).symm
    have hprod_perm_eval : ∏ j : Fin (k + 1), (1 - C (β₂ j) * X) =
        ∏ j : Fin (k + 1), (1 - C (β₂' j) * X) :=
      (Equiv.prod_comp σ (fun j => 1 - C (β₂ j) * X)).symm
    have heq' : outerDouble (k + 1) a₁ β₁ = outerDouble (k + 1) a₂ β₂' := by
      rw [heq, outerDouble, outerDouble, hprod_perm]
    simp only [outerDouble, Fin.prod_univ_succ, hβ₂'_zero] at heq'
    have hcancel : quadFactor (β₁ 0) * (C ((a₁ ^ 2 : ℝ) : ℂ) * ∏ j : Fin k, quadFactor (β₁ j.succ)) =
        quadFactor (β₁ 0) * (C ((a₂ ^ 2 : ℝ) : ℂ) * ∏ j : Fin k, quadFactor (β₂' j.succ)) := by
      calc quadFactor (β₁ 0) * (C ((a₁ ^ 2 : ℝ) : ℂ) * ∏ j : Fin k, quadFactor (β₁ j.succ))
          = C ((a₁ ^ 2 : ℝ) : ℂ) * (quadFactor (β₁ 0) * ∏ j : Fin k, quadFactor (β₁ j.succ)) := by ring
        _ = C ((a₂ ^ 2 : ℝ) : ℂ) * (quadFactor (β₁ 0) * ∏ j : Fin k, quadFactor (β₂' j.succ)) := heq'
        _ = quadFactor (β₁ 0) * (C ((a₂ ^ 2 : ℝ) : ℂ) * ∏ j : Fin k, quadFactor (β₂' j.succ)) := by ring
    have htail := mul_left_cancel₀ (quadFactor_ne_zero (β₁ 0)) hcancel
    change outerDouble k a₁ (fun j => β₁ j.succ) = outerDouble k a₂ (fun j => β₂' j.succ) at htail
    have hIH := outerDouble_unique k a₁ a₂ (fun j => β₁ j.succ) (fun j => β₂' j.succ)
      ha₁ ha₂ (fun j => hβ₁ j.succ) (fun j => hβ₂ (σ j.succ)) htail
    simp only [outerEval] at hIH ⊢
    rw [hprod_perm_eval, Fin.prod_univ_succ, Fin.prod_univ_succ, hβ₂'_zero]
    calc C (a₁ : ℂ) * ((1 - C (β₁ 0) * X) * ∏ j : Fin k, (1 - C (β₁ j.succ) * X))
        = (1 - C (β₁ 0) * X) * (C (a₁ : ℂ) * ∏ j : Fin k, (1 - C (β₁ j.succ) * X)) := by ring
      _ = (1 - C (β₁ 0) * X) * (C (a₂ : ℂ) * ∏ j : Fin k, (1 - C (β₂' j.succ) * X)) := by rw [hIH]
      _ = C (a₂ : ℂ) * ((1 - C (β₁ 0) * X) * ∏ j : Fin k, (1 - C (β₂' j.succ) * X)) := by ring

private lemma outer_poly_unique {N : ℕ} {a₁ a₂ : ℝ} {β₁ β₂ : Fin N → ℂ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hβ₁ : ∀ j, ‖β₁ j‖ ≤ 1) (hβ₂ : ∀ j, ‖β₂ j‖ ≤ 1)
    (heq : ∀ z : Circle, ‖(outerEval N a₁ β₁).eval (z : ℂ)‖ ^ 2 =
      ‖(outerEval N a₂ β₂).eval (z : ℂ)‖ ^ 2) :
    outerEval N a₁ β₁ = outerEval N a₂ β₂ := by
  apply outerDouble_unique N a₁ a₂ β₁ β₂ ha₁ ha₂ hβ₁ hβ₂
  apply Polynomial.eq_of_infinite_eval_eq
  let pt : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hpt_inj : Function.Injective (fun n : ℕ => Complex.exp ((pt n : ℂ) * Complex.I)) := by
    intro m n hmn
    dsimp only at hmn
    have hexp : Complex.exp (((pt m - pt n : ℝ) : ℂ) * Complex.I) = 1 := by
      calc Complex.exp (((pt m - pt n : ℝ) : ℂ) * Complex.I)
          = Complex.exp ((pt m : ℂ) * Complex.I - (pt n : ℂ) * Complex.I) := by
            congr 1; push_cast; ring
        _ = Complex.exp ((pt m : ℂ) * Complex.I) / Complex.exp ((pt n : ℂ) * Complex.I) :=
            Complex.exp_sub _ _
        _ = 1 := by rw [hmn, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨k, hk⟩ := hexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im] at him
    have hdiff : pt m - pt n = (k : ℝ) * (2 * Real.pi) := by simpa using him
    have hm1 : 0 < pt m ∧ pt m ≤ 1 / 2 := by
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hn1 : 0 < pt n ∧ pt n ≤ 1 / 2 := by
      constructor
      · positivity
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk0 : k = 0 := by
      by_contra hne
      rcases Int.lt_or_lt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_gt_three]
        linarith [hm1.1, hn1.2, Real.pi_gt_three]
      · have hge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_gt_three]
        linarith [hm1.2, hn1.1, Real.pi_gt_three]
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hdiff
    have hden_eq : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hsub : pt m = pt n := sub_eq_zero.mp hdiff
      have := congrArg Inv.inv hsub
      simpa [pt] using this
    exact_mod_cast add_right_cancel hden_eq
  have hinf : (Set.range (fun n : ℕ => Complex.exp ((pt n : ℂ) * Complex.I))).Infinite :=
    Set.infinite_range_of_injective hpt_inj
  refine hinf.mono ?_
  rintro _ ⟨n, rfl⟩
  let z : Circle := Circle.exp (pt n)
  have hz : (z : ℂ) = Complex.exp ((pt n : ℂ) * Complex.I) := Circle.coe_exp (pt n)
  change (outerDouble N a₁ β₁).eval (Complex.exp ((pt n : ℂ) * Complex.I)) =
    (outerDouble N a₂ β₂).eval (Complex.exp ((pt n : ℂ) * Complex.I))
  rw [← hz, outerDouble_eval_circle, outerDouble_eval_circle, heq z]

private noncomputable def coeffVec (N : ℕ) (Q : ℂ[X]) : Fin (N + 1) → ℂ :=
  fun k => Q.coeff k

private noncomputable def paramToVec (N : ℕ) (p : ℝ × (Fin N → ℂ)) : Fin (N + 1) → ℂ :=
  coeffVec N (outerEval N p.1 p.2)

private noncomputable def prodPoly : (k : ℕ) → (Fin k → ℂ) → ℂ[X]
  | 0, _ => 1
  | k + 1, β => (1 - C (β 0) * X) * prodPoly k (fun j => β j.succ)

private lemma prodPoly_eq_prod : ∀ (k : ℕ) (β : Fin k → ℂ),
    prodPoly k β = ∏ j : Fin k, (1 - C (β j) * X)
  | 0, _ => by simp [prodPoly]
  | k + 1, β => by
    rw [prodPoly, Fin.prod_univ_succ, prodPoly_eq_prod k]

private lemma prodPoly_coeff_continuous : ∀ (k m : ℕ),
    Continuous (fun β : Fin k → ℂ => (prodPoly k β).coeff m)
  | 0, m => by
    simp only [prodPoly]
    exact continuous_const
  | k + 1, 0 => by
    have heq : (fun β : Fin (k + 1) → ℂ => (prodPoly (k + 1) β).coeff 0) =
        fun β => (prodPoly k (fun j => β j.succ)).coeff 0 := by
      ext β
      simp [prodPoly, sub_mul, mul_assoc]
    rw [heq]
    exact (prodPoly_coeff_continuous k 0).comp (continuous_pi fun j => continuous_apply j.succ)
  | k + 1, m + 1 => by
    have heq : (fun β : Fin (k + 1) → ℂ => (prodPoly (k + 1) β).coeff (m + 1)) =
        fun β => (prodPoly k (fun j => β j.succ)).coeff (m + 1) -
          β 0 * (prodPoly k (fun j => β j.succ)).coeff m := by
      ext β
      simp only [prodPoly, sub_mul, one_mul, coeff_sub]
      rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [heq]
    have h1 : Continuous (fun β : Fin (k + 1) → ℂ => (prodPoly k (fun j => β j.succ)).coeff (m + 1)) :=
      (prodPoly_coeff_continuous k (m + 1)).comp (continuous_pi fun j => continuous_apply j.succ)
    have h2 : Continuous (fun β : Fin (k + 1) → ℂ => β 0 * (prodPoly k (fun j => β j.succ)).coeff m) :=
      (continuous_apply 0).mul
        ((prodPoly_coeff_continuous k m).comp (continuous_pi fun j => continuous_apply j.succ))
    exact h1.sub h2

private lemma paramToVec_continuous (N : ℕ) : Continuous (paramToVec N) := by
  refine continuous_pi fun k => ?_
  have heq : (fun p : ℝ × (Fin N → ℂ) => paramToVec N p k) =
      fun p => (p.1 : ℂ) * (prodPoly N p.2).coeff k.1 := by
    ext p
    simp [paramToVec, coeffVec, outerEval, prodPoly_eq_prod]
  rw [heq]
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    ((prodPoly_coeff_continuous N k.1).comp continuous_snd)

private lemma outerEval_eval_eq_sum (N : ℕ) (a : ℝ) (β : Fin N → ℂ) (z : ℂ) :
    (outerEval N a β).eval z = ∑ k : Fin (N + 1), paramToVec N (a, β) k * z ^ k.1 := by
  rw [poly_eval_sum_range (outerEval N a β) (N + 1) (Nat.lt_succ_of_le (outerEval_natDegree_le N a β)) z]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

private noncomputable def outParam {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    (x : X) : ℝ × (Fin N → ℂ) :=
  if hx : 0 < (c ⟨0, mem_laurent_zero N⟩ x).re then
    let hpoly : ∀ z : Circle, 0 ≤ (laurentPolyVal N (fun k => c k x) z).re ∧
        (laurentPolyVal N (fun k => c k x) z).im = 0 := by
      intro z; simpa [laurentPolyVal, evalLaurent] using hnonneg x z
    let h := scalar_fejer_riesz hpoly hx
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else
    (0, fun _ => 0)

private lemma outParam_pos_spec {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    {x : X} (hx : 0 < (c ⟨0, mem_laurent_zero N⟩ x).re) :
    0 < (outParam c hnonneg x).1 ∧
    (∀ j, ‖(outParam c hnonneg x).2 j‖ ≤ 1) ∧
    ∀ z : Circle, evalLaurent c x z =
      Complex.ofReal (‖(outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).eval (z : ℂ)‖ ^ 2) := by
  let hpoly : ∀ z : Circle, 0 ≤ (laurentPolyVal N (fun k => c k x) z).re ∧
      (laurentPolyVal N (fun k => c k x) z).im = 0 := fun z => by
    simpa [laurentPolyVal, evalLaurent] using hnonneg x z
  have hspec := Classical.choose_spec (Classical.choose_spec (scalar_fejer_riesz hpoly hx))
  have hout : outParam c hnonneg x =
      (Classical.choose (scalar_fejer_riesz hpoly hx),
       Classical.choose (Classical.choose_spec (scalar_fejer_riesz hpoly hx))) := dif_pos hx
  rw [hout]
  refine ⟨hspec.1, hspec.2.1, fun z => ?_⟩
  simpa [laurentPolyVal, evalLaurent] using hspec.2.2 z

private lemma outParam_match {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    (x : X) (z : Circle) :
    evalLaurent c x z =
      Complex.ofReal (‖(outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).eval (z : ℂ)‖ ^ 2) := by
  by_cases hx : 0 < (c ⟨0, mem_laurent_zero N⟩ x).re
  · exact (outParam_pos_spec c hnonneg hx).2.2 z
  · have hpoly : ∀ w : Circle, 0 ≤ (laurentPolyVal N (fun k => c k x) w).re ∧
        (laurentPolyVal N (fun k => c k x) w).im = 0 := fun w => by
      simpa [laurentPolyVal, evalLaurent] using hnonneg x w
    have hc0_nonneg := (laurent_c_zero_nonneg hpoly).1
    have hc0_zero : (c ⟨0, mem_laurent_zero N⟩ x).re = 0 :=
      le_antisymm (le_of_not_gt hx) hc0_nonneg
    have hczero := laurent_eq_zero_of_c_zero hpoly hc0_zero
    have hl0 : evalLaurent c x z = 0 := by
      simp [evalLaurent, hczero]
    have hout0 : (outParam c hnonneg x).1 = 0 := by simp [outParam, hx]
    have hQ0 : (outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).eval (z : ℂ) = 0 := by
      simp [outerEval, hout0]
    rw [hl0, hQ0]
    simp

private lemma outParam_parseval {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    (x : X) :
    ∑ k : Fin (N + 1), ‖paramToVec N (outParam c hnonneg x) k‖ ^ 2 =
      (c ⟨0, mem_laurent_zero N⟩ x).re := by
  dsimp only [paramToVec, coeffVec]
  rw [Fin.sum_univ_eq_sum_range (fun k => ‖(outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).coeff k‖ ^ 2)]
  refine parseval_poly (fun k => c k x) _ (outerEval_natDegree_le N _ _) fun z => ?_
  simpa [laurentPolyVal, evalLaurent] using outParam_match c hnonneg x z

private lemma outVec_cluster_eq_pos {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    (dVec : X → Fin (N + 1) → ℂ)
    (hdVec : dVec = fun x => paramToVec N (outParam c hnonneg x))
    {x₀ : X} (hx₀ : 0 < (c ⟨0, mem_laurent_zero N⟩ x₀).re)
    {a_w : ℝ} {β_w : Fin N → ℂ} (ha_w_nonneg : 0 ≤ a_w) (hβ_w_le : ∀ j, ‖β_w j‖ ≤ 1)
    (hw : ClusterPt (paramToVec N (a_w, β_w)) (Filter.map dVec (𝓝 x₀))) :
    paramToVec N (a_w, β_w) = dVec x₀ := by
  subst hdVec
  set R₀ : ℝ := (c ⟨0, mem_laurent_zero N⟩ x₀).re
  have hc0_cont : Continuous (fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re) :=
    Complex.continuous_re.comp (c ⟨0, mem_laurent_zero N⟩).continuous
  let ℱ : Filter X := 𝓝 x₀ ⊓ Filter.comap (fun x => paramToVec N (outParam c hnonneg x))
    (𝓝 (paramToVec N (a_w, β_w)))
  have hℱ_ne : ℱ.NeBot := by
    rw [← Filter.map_neBot_iff (fun x => paramToVec N (outParam c hnonneg x)), Filter.push_pull, inf_comm]
    exact hw.neBot
  have hℱ_x : Tendsto id ℱ (𝓝 x₀) := tendsto_id.mono_left inf_le_left
  have hℱ_d : Tendsto (fun x => paramToVec N (outParam c hnonneg x)) ℱ (𝓝 (paramToVec N (a_w, β_w))) :=
    tendsto_comap.mono_left inf_le_right
  have hsum_eq : ∑ k : Fin (N + 1), ‖paramToVec N (a_w, β_w) k‖ ^ 2 = R₀ := by
    have ht1 : Tendsto (fun x : X => ∑ k : Fin (N + 1), ‖paramToVec N (outParam c hnonneg x) k‖ ^ 2) ℱ
        (𝓝 (∑ k : Fin (N + 1), ‖paramToVec N (a_w, β_w) k‖ ^ 2)) :=
      tendsto_finsetSum Finset.univ fun k _ => ((tendsto_pi_nhds.mp hℱ_d k).norm).pow 2
    have ht2 : Tendsto (fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re) ℱ (𝓝 R₀) :=
      hc0_cont.continuousAt.tendsto.comp hℱ_x
    have hcon : (fun x : X => ∑ k : Fin (N + 1), ‖paramToVec N (outParam c hnonneg x) k‖ ^ 2) =
        fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re := by
      ext x; exact outParam_parseval c hnonneg x
    rw [hcon] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have ha_w_pos : 0 < a_w := by
    by_contra hnot
    have ha_w0 : a_w = 0 := le_antisymm (le_of_not_gt hnot) ha_w_nonneg
    have hw0 : ∀ k, paramToVec N (a_w, β_w) k = 0 := by
      intro k; simp [paramToVec, coeffVec, outerEval, ha_w0]
    simp only [hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum_eq
    linarith [hx₀]
  have hnorm_match : ∀ z : Circle,
      ‖(outerEval N a_w β_w).eval (z : ℂ)‖ ^ 2 =
      ‖(outerEval N (outParam c hnonneg x₀).1 (outParam c hnonneg x₀).2).eval (z : ℂ)‖ ^ 2 := by
    intro z
    let g : (Fin (N + 1) → ℂ) → ℂ := fun v =>
      Complex.ofReal (‖∑ k : Fin (N + 1), v k * (z : ℂ) ^ k.1‖ ^ 2)
    have ht1_sum : Tendsto (fun x : X => ∑ k : Fin (N + 1), paramToVec N (outParam c hnonneg x) k * (z : ℂ) ^ k.1) ℱ
        (𝓝 (∑ k : Fin (N + 1), paramToVec N (a_w, β_w) k * (z : ℂ) ^ k.1)) :=
      tendsto_finsetSum Finset.univ fun k _ => (tendsto_pi_nhds.mp hℱ_d k).mul_const _
    have ht1 : Tendsto (fun x : X => g (paramToVec N (outParam c hnonneg x))) ℱ
        (𝓝 (g (paramToVec N (a_w, β_w)))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ((ht1_sum.norm).pow 2)
    have ht2 : Tendsto (fun x : X => evalLaurent c x z) ℱ (𝓝 (evalLaurent c x₀ z)) := by
      have hc_eval : Continuous (fun x : X => evalLaurent c x z) :=
        continuous_finsetSum Finset.univ fun k _ => (c k).continuous.mul continuous_const
      exact hc_eval.continuousAt.tendsto.comp hℱ_x
    have hcon : (fun x : X => g (paramToVec N (outParam c hnonneg x))) =
        fun x : X => evalLaurent c x z := by
      ext x
      simp only [g]
      have hx_eq : (outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).eval (z : ℂ) =
          ∑ k : Fin (N + 1), paramToVec N (outParam c hnonneg x) k * (z : ℂ) ^ k.1 := by
        simpa using outerEval_eval_eq_sum N (outParam c hnonneg x).1 (outParam c hnonneg x).2 (z : ℂ)
      rw [← hx_eq]
      exact (outParam_match c hnonneg x z).symm
    rw [hcon] at ht1
    have heqC := tendsto_nhds_unique ht1 ht2
    have haw_eq : (outerEval N a_w β_w).eval (z : ℂ) =
        ∑ k : Fin (N + 1), paramToVec N (a_w, β_w) k * (z : ℂ) ^ k.1 :=
      outerEval_eval_eq_sum N a_w β_w (z : ℂ)
    simp only [g] at heqC
    rw [← haw_eq, outParam_match c hnonneg x₀ z] at heqC
    exact Complex.ofReal_injective heqC
  have hx₀_spec := outParam_pos_spec c hnonneg hx₀
  have hpoly_eq := outer_poly_unique ha_w_pos hx₀_spec.1 hβ_w_le hx₀_spec.2.1 hnorm_match
  ext k
  change (outerEval N a_w β_w).coeff k.1 =
    (outerEval N (outParam c hnonneg x₀).1 (outParam c hnonneg x₀).2).coeff k.1
  rw [hpoly_eq]

private lemma outVec_continuousAt_pos {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0)
    {x₀ : X} (hx₀ : 0 < (c ⟨0, mem_laurent_zero N⟩ x₀).re) :
    ContinuousAt (fun x => paramToVec N (outParam c hnonneg x)) x₀ := by
  let dVec : X → Fin (N + 1) → ℂ := fun x => paramToVec N (outParam c hnonneg x)
  set R₀ : ℝ := (c ⟨0, mem_laurent_zero N⟩ x₀).re
  let U : Set X := {x : X | 0 < (c ⟨0, mem_laurent_zero N⟩ x).re ∧
    (c ⟨0, mem_laurent_zero N⟩ x).re < R₀ + 1}
  have hc0_cont : Continuous (fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re) :=
    Complex.continuous_re.comp (c ⟨0, mem_laurent_zero N⟩).continuous
  have hU_mem : U ∈ 𝓝 x₀ := by
    have hopen : IsOpen U :=
      (isOpen_lt continuous_const hc0_cont).inter (isOpen_lt hc0_cont continuous_const)
    exact hopen.mem_nhds ⟨hx₀, by linarith⟩
  let K : Set (ℝ × (Fin N → ℂ)) :=
    Set.Icc 0 (Real.sqrt (R₀ + 1)) ×ˢ Set.univ.pi (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hK_cpt : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hU_sub : ∀ x ∈ U, outParam c hnonneg x ∈ K := by
    intro x hx
    have hspec := outParam_pos_spec c hnonneg hx.1
    have ha_pos : 0 < (outParam c hnonneg x).1 := hspec.1
    have hβ_le : ∀ j, ‖(outParam c hnonneg x).2 j‖ ≤ 1 := hspec.2.1
    have ha_sq : ((outParam c hnonneg x).1) ^ 2 ≤ R₀ + 1 := by
      have h0le : ‖dVec x 0‖ ^ 2 ≤ ∑ k : Fin (N + 1), ‖dVec x k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin (N + 1) => ‖dVec x k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (N + 1)))
      have h0val : dVec x 0 = ((outParam c hnonneg x).1 : ℂ) := by
        simp [dVec, paramToVec, coeffVec, outerEval_coeff_zero]
      rw [outParam_parseval c hnonneg x, h0val, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h0le
      linarith [hx.2]
    have ha_le : (outParam c hnonneg x).1 ≤ Real.sqrt (R₀ + 1) := by
      rw [← Real.sqrt_sq ha_pos.le]
      exact Real.sqrt_le_sqrt ha_sq
    exact ⟨⟨ha_pos.le, ha_le⟩, fun j _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hβ_le j⟩
  let S : Set (Fin (N + 1) → ℂ) := paramToVec N '' K
  have hS_cpt : IsCompact S := hK_cpt.image (paramToVec_continuous N)
  have hS_closed : IsClosed S := hS_cpt.isClosed
  have hS_mem : S ∈ Filter.map dVec (𝓝 x₀) := by
    rw [Filter.mem_map]
    filter_upwards [hU_mem] with x hx
    exact ⟨outParam c hnonneg x, hU_sub x hx, rfl⟩
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro V hV
  obtain ⟨V', hV'_sub, hV'_open, hV'_mem⟩ := mem_nhds_iff.mp hV
  suffices hmemV' : dVec ⁻¹' V' ∈ 𝓝 x₀ from Filter.mem_of_superset hmemV' (Set.preimage_mono hV'_sub)
  by_contra hnot
  have hne_compl : (Filter.map dVec (𝓝 x₀) ⊓ 𝓟 V'ᶜ).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_principal_eq_bot, compl_compl, Filter.mem_map] at hbot
    exact hnot hbot
  have hS_inf : Filter.map dVec (𝓝 x₀) ⊓ 𝓟 V'ᶜ ≤ 𝓟 S :=
    le_trans inf_le_left (Filter.le_principal_iff.mpr hS_mem)
  obtain ⟨w, _, hw_cl⟩ := hS_cpt.exists_clusterPt hS_inf
  have hw_cl1 : ClusterPt w (Filter.map dVec (𝓝 x₀)) := hw_cl.mono inf_le_left
  have hw_mem : w ∈ S := by
    rw [← hS_closed.closure_eq, mem_closure_iff_clusterPt]
    exact hw_cl1.mono (Filter.le_principal_iff.mpr hS_mem)
  obtain ⟨⟨a_w, β_w⟩, hpK, rfl⟩ := hw_mem
  have hw_eq := outVec_cluster_eq_pos c hnonneg dVec rfl hx₀ hpK.1.1
    (fun j => by simpa [Metric.mem_closedBall, dist_zero_right] using hpK.2 j (Set.mem_univ j))
    hw_cl1
  rw [hw_eq] at hw_cl
  have hw_cl2 : ClusterPt (dVec x₀) (𝓟 V'ᶜ) := hw_cl.mono inf_le_right
  have hmem_c : dVec x₀ ∈ V'ᶜ := by
    rw [← hV'_open.isClosed_compl.closure_eq, mem_closure_iff_clusterPt]
    exact hw_cl2
  exact hmem_c hV'_mem

private lemma outVec_continuous {X : Type*} [TopologicalSpace X] {N : ℕ}
    (c : laurentExponents N → C(X, ℂ))
    (hnonneg : ∀ (x : X) (z : Circle), 0 ≤ (evalLaurent c x z).re ∧ (evalLaurent c x z).im = 0) :
    Continuous (fun x => paramToVec N (outParam c hnonneg x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : 0 < (c ⟨0, mem_laurent_zero N⟩ x₀).re
  · exact outVec_continuousAt_pos c hnonneg hx₀
  · let dVec : X → Fin (N + 1) → ℂ := fun x => paramToVec N (outParam c hnonneg x)
    have hpoly₀ : ∀ z : Circle, 0 ≤ (laurentPolyVal N (fun k => c k x₀) z).re ∧
        (laurentPolyVal N (fun k => c k x₀) z).im = 0 := fun z => by
      simpa [laurentPolyVal, evalLaurent] using hnonneg x₀ z
    have hc0_nonneg := (laurent_c_zero_nonneg hpoly₀).1
    have hc0_zero : (c ⟨0, mem_laurent_zero N⟩ x₀).re = 0 :=
      le_antisymm (le_of_not_gt hx₀) hc0_nonneg
    have hc0_tendsto : Tendsto (fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re) (𝓝 x₀) (𝓝 0) := by
      have hcont : Continuous (fun x : X => (c ⟨0, mem_laurent_zero N⟩ x).re) :=
        Complex.continuous_re.comp (c ⟨0, mem_laurent_zero N⟩).continuous
      simpa [hc0_zero] using (hcont.continuousAt (x := x₀)).tendsto
    have hdVec₀ : dVec x₀ = 0 := by
      ext k
      simp [dVec, paramToVec, coeffVec, outParam, hx₀, outerEval]
    change ContinuousAt dVec x₀
    rw [ContinuousAt, hdVec₀, tendsto_pi_nhds]
    intro k
    have hnorm_le : ∀ x : X, ‖dVec x k‖ ^ 2 ≤ (c ⟨0, mem_laurent_zero N⟩ x).re := by
      intro x
      rw [← outParam_parseval c hnonneg x]
      exact Finset.single_le_sum (f := fun j : Fin (N + 1) => ‖dVec x j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have hnorm_tendsto : Tendsto (fun x : X => ‖dVec x k‖ ^ 2) (𝓝 x₀) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0_tendsto
        (fun _ => sq_nonneg _) hnorm_le
    have hnorm_abs : Tendsto (fun x : X => ‖dVec x k‖) (𝓝 x₀) (𝓝 0) := by
      have hsqrt : Tendsto (fun x : X => Real.sqrt (‖dVec x k‖ ^ 2)) (𝓝 x₀) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_tendsto
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_abs

private lemma proof_of_main : type_of% @OMA.S_mo_396787.main := by
  intro X _ _ N c hnonneg
  have hcont := outVec_continuous c hnonneg
  let d : laurentExponents N → C(X, ℂ) := fun k =>
    ⟨fun x => if hk : (0 : ℤ) ≤ k.1 then
      paramToVec N (outParam c hnonneg x) ⟨k.1.toNat, by
        have hk2 := k.2
        simp only [laurentExponents, Finset.mem_Icc] at hk2
        omega⟩ else 0, by
      by_cases hk : (0 : ℤ) ≤ k.1
      · simp only [hk, ↓reduceDIte]
        exact (continuous_apply _).comp hcont
      · simp only [hk, ↓reduceDIte]
        exact continuous_const⟩
  refine ⟨N, d, fun x z => ?_⟩
  rw [outParam_match c hnonneg x z]
  have heval_eq : (outerEval N (outParam c hnonneg x).1 (outParam c hnonneg x).2).eval (z : ℂ) =
      evalLaurent d x z := by
    rw [outerEval_eval_eq_sum N (outParam c hnonneg x).1 (outParam c hnonneg x).2 (z : ℂ)]
    change ∑ k : Fin (N + 1), paramToVec N (outParam c hnonneg x) k * (z : ℂ) ^ k.1 =
      ∑ k : laurentExponents N, d k x * (z : ℂ) ^ (k : ℤ)
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : laurentExponents N => (0 : ℤ) ≤ k.1)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : laurentExponents N => ¬ (0 : ℤ) ≤ k.1),
        d k x * (z : ℂ) ^ (k : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [d, hk]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (k : laurentExponents N)
        (hk : k ∈ Finset.univ.filter (fun k : laurentExponents N => (0 : ℤ) ≤ k.1)) =>
        (⟨k.1.toNat, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hk2 := k.2
          simp only [laurentExponents, Finset.mem_Icc] at hk2
          omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hval : k₁.1.toNat = k₂.1.toNat := congrArg Fin.val heq
      have h1 : (k₁.1.toNat : ℤ) = k₁.1 := Int.toNat_of_nonneg hk₁
      have h2 : (k₂.1.toNat : ℤ) = k₂.1 := Int.toNat_of_nonneg hk₂
      exact Subtype.ext (by omega)
    · intro j _
      refine ⟨⟨(j.1 : ℤ), by simp only [laurentExponents, Finset.mem_Icc]; omega⟩,
        by simp, Fin.ext (by simp)⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [d, ContinuousMap.coe_mk, hk, ↓reduceDIte]
      congr 1
      have hkz : ((k.1.toNat : ℕ) : ℤ) = k.1 := Int.toNat_of_nonneg hk
      rw [← zpow_natCast (z : ℂ) k.1.toNat, hkz]
  rw [heval_eq]

end UniquenessAndContinuity

end OMA.P_mo_396787

/-- Final OMA solution theorem matching `OMA.S_mo_396787.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_396787.main :=
  OMA.P_mo_396787.proof_of_main
