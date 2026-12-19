import OMAReductions.R_arxiv_2611_24563_R1_H1_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of `OMA.R_arxiv_2611_24563_R1.H1` (Dong & Zhao, arXiv:2611.24563, Section 2):
- Section 1: Self-contained formal power series calculus (`psDeriv`, `psInt`, `psInv`,
  `psExp`, `psLog`, `psPowR`, `psComp`, `psRev`) and an elementary proof of Lagrange
  inversion (`lagrange_master`).
- Section 2: Elementary γ-to-Schur positivity (`schurDiff`, `GammaHom`) and bivariate
  polynomial uniqueness from `x ≠ y` evaluations.
- Section 3: Explicit ODE power series `φ, Q, T, V, C, H` over `ℚ[σ, ρ]`, `e^C = V e^{-σ T}`,
  and positive γ-support of `V, C, e^C`.
- Section 4: Exact identification of `chernAtOne k d` with `(d+1)_{↓k} [t^k] e^{-(X+1)t} Q(t)^{d+2}`.
- Section 5: Generalized Bernoulli polynomial `B_n^{(n)}`, real-rootedness and symmetry via
  `intervalIntegral` + IVT, and strictly positive γ-expansion of `H_n`.
- Section 6: Assembly of `OMA.solution : OMA.R_arxiv_2611_24563_R1.H1`.
-/

namespace Arxiv261124563H1

open scoped BigOperators
open PowerSeries

noncomputable section

/-! ### 1. Self-contained Formal Power Series Calculus & Lagrange Inversion -/

private def qCast (R : Type*) [CommRing R] [Algebra ℚ R] (q : ℚ) : R :=
  algebraMap ℚ R q

private def psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f

private def psInt {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff k f

private def psShift {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f

@[simp] private lemma coeff_psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

@[simp] private lemma coeff_psShift {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psShift f) = PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

@[simp] private lemma coeff_zero_psInt {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (psInt f) = 0 :=
  PowerSeries.coeff_mk 0 _

@[simp] private lemma coeff_succ_psInt {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (psInt f) = qCast R (((n + 1 : ℕ) : ℚ)⁻¹) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk (n + 1) _

private lemma natCast_mul_qCast_inv {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : n ≠ 0) :
    ((n : ℕ) : R) * qCast R ((n : ℚ)⁻¹) = 1 := by
  unfold qCast
  rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]

private lemma qCast_inv_mul_natCast {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : n ≠ 0) :
    qCast R ((n : ℚ)⁻¹) * ((n : ℕ) : R) = 1 := by
  rw [mul_comm]; exact natCast_mul_qCast_inv n hn

private lemma coeff_mul_range {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma poly_coeff_mul_range {R : Type*} [Semiring R] (p q : Polynomial R) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n

private lemma coeff_X_mul {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [coeff_mul_range, Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro i _ hi; simp [PowerSeries.coeff_X, hi]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma X_mul_psShift {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) : PowerSeries.X * psShift f = f := by
  ext n
  cases n with
  | zero =>
    rw [coeff_mul_range, Finset.sum_range_one, PowerSeries.coeff_X, if_neg (by omega), zero_mul, hf0]
  | succ k => rw [coeff_X_mul, coeff_psShift]

private lemma psDeriv_add {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n; simp [map_add, mul_add]

private lemma psDeriv_sub {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n; simp [map_sub, mul_sub]

private lemma psDeriv_neg {R : Type*} [CommRing R] (f : PowerSeries R) :
    psDeriv (-f) = -psDeriv f := by
  ext n; simp [map_neg]

private lemma psDeriv_C {R : Type*} [CommRing R] (c : R) :
    psDeriv (PowerSeries.C c) = 0 := by
  ext n; simp

private lemma psDeriv_one {R : Type*} [CommRing R] :
    psDeriv (1 : PowerSeries R) = 0 := by
  rw [← map_one PowerSeries.C]; exact psDeriv_C 1

private lemma psDeriv_zero {R : Type*} [CommRing R] :
    psDeriv (0 : PowerSeries R) = 0 := by
  ext n; simp

private lemma psDeriv_X {R : Type*} [CommRing R] :
    psDeriv (PowerSeries.X : PowerSeries R) = 1 := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_X]
  | succ k => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

private lemma psDeriv_C_mul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    psDeriv (PowerSeries.C c * f) = PowerSeries.C c * psDeriv f := by
  ext n; simp [PowerSeries.coeff_C_mul]; ring

private lemma coeff_X_mul_psDeriv {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * psDeriv f) = (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_psDeriv]

private lemma psDeriv_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  rw [coeff_psDeriv, map_add, coeff_mul_range, coeff_mul_range, coeff_mul_range]
  have h1 : ((n + 1 : ℕ) : R) *
      ∑ i ∈ Finset.range (n + 2), PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g =
      ∑ i ∈ Finset.range (n + 2),
        ((i : R) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g +
          PowerSeries.coeff i f * (((n + 1 - i : ℕ) : R) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((n + 1 : ℕ) : R) = (i : R) + ((n + 1 - i : ℕ) : R) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hle]
    rw [hcast]; ring
  rw [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_psDeriv, Nat.succ_sub_succ_eq_sub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < n + 1 := Finset.mem_range.mp hi
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub, coeff_psDeriv]

private lemma psDeriv_pow {R : Type*} [CommRing R] (f : PowerSeries R) :
    ∀ k : ℕ, psDeriv (f ^ (k + 1)) = PowerSeries.C ((k + 1 : ℕ) : R) * f ^ k * psDeriv f
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, psDeriv_mul, psDeriv_pow f k]
    push_cast
    simp only [map_add, map_one]
    ring

private lemma psDeriv_psInt {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    psDeriv (psInt f) = f := by
  ext n
  rw [coeff_psDeriv, coeff_succ_psInt, ← mul_assoc,
    natCast_mul_qCast_inv (n + 1) (Nat.succ_ne_zero n), one_mul]

private lemma psDeriv_eq_iff {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g) (hd : psDeriv f = psDeriv g) :
    f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ k =>
    have h := congrArg (PowerSeries.coeff k) hd
    simp only [coeff_psDeriv] at h
    have h1 := congrArg (qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * ·) h
    simp only [← mul_assoc, qCast_inv_mul_natCast (k + 1) (Nat.succ_ne_zero k), one_mul] at h1
    exact h1

private lemma psDeriv_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → PowerSeries R) :
    psDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, psDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psDeriv_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, psDeriv_add, ih, Finset.sum_insert ha]

private lemma ode1_unique {R : Type*} [CommRing R] [Algebra ℚ R]
    {a y₁ y₂ : PowerSeries R}
    (h0 : PowerSeries.coeff 0 y₁ = PowerSeries.coeff 0 y₂)
    (h1 : psDeriv y₁ = a * y₁) (h2 : psDeriv y₂ = a * y₂) : y₁ = y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have hd1 := congrArg (PowerSeries.coeff k) h1
      have hd2 := congrArg (PowerSeries.coeff k) h2
      rw [coeff_psDeriv, coeff_mul_range] at hd1 hd2
      have hsum : ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i a * PowerSeries.coeff (k - i) y₁ =
          ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i a * PowerSeries.coeff (k - i) y₂ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : k - i < k + 1 := by
          have := Finset.mem_range.mp hi; omega
        rw [ih (k - i) hlt]
      have heq : ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) y₁ =
          ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) y₂ := by rw [hd1, hd2, hsum]
      have hmul := congrArg (qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * ·) heq
      simp only [← mul_assoc, qCast_inv_mul_natCast (k + 1) (Nat.succ_ne_zero k), one_mul] at hmul
      exact hmul

private lemma ode2_unique {R : Type*} [CommRing R] [Algebra ℚ R]
    {s r : R} {y₁ y₂ : PowerSeries R}
    (h0 : PowerSeries.coeff 0 y₁ = PowerSeries.coeff 0 y₂)
    (h1 : PowerSeries.coeff 1 y₁ = PowerSeries.coeff 1 y₂)
    (heq1 : psDeriv (psDeriv y₁) + PowerSeries.C s * psDeriv y₁ + PowerSeries.C r * y₁ = 0)
    (heq2 : psDeriv (psDeriv y₂) + PowerSeries.C s * psDeriv y₂ + PowerSeries.C r * y₂ = 0) :
    y₁ = y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      have c1 := congrArg (PowerSeries.coeff k) heq1
      have c2 := congrArg (PowerSeries.coeff k) heq2
      simp only [map_add, coeff_psDeriv, PowerSeries.coeff_C_mul, map_zero] at c1 c2
      rw [ih k (by omega), ih (k + 1) (by omega)] at c1
      have hdiff : ((k + 1 : ℕ) : R) * (((k + 2 : ℕ) : R) * PowerSeries.coeff (k + 2) y₁) =
          ((k + 1 : ℕ) : R) * (((k + 2 : ℕ) : R) * PowerSeries.coeff (k + 2) y₂) := by
        have hsub := congrArg₂ (· - ·) c1 c2
        linear_combination hsub
      have hstep1 := congrArg (qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * ·) hdiff
      simp only [← mul_assoc, qCast_inv_mul_natCast (k + 1) (Nat.succ_ne_zero k), one_mul] at hstep1
      have hstep2 := congrArg (qCast R (((k + 2 : ℕ) : ℚ)⁻¹) * ·) hstep1
      simp only [← mul_assoc, qCast_inv_mul_natCast (k + 2) (Nat.succ_ne_zero _), one_mul] at hstep2
      exact hstep2

/-! #### Multiplicative inverse `psInv` -/

private def psInvCoeff {R : Type*} [CommRing R] (f : PowerSeries R) (c0_inv : R) : ℕ → R
  | 0 => c0_inv
  | n + 1 =>
    -c0_inv * ∑ i : Fin (n + 1),
      PowerSeries.coeff (n + 1 - i.1) f * psInvCoeff f c0_inv i.1

private def psInv {R : Type*} [CommRing R] (f : PowerSeries R) (c0_inv : R) : PowerSeries R :=
  PowerSeries.mk (psInvCoeff f c0_inv)

private lemma coeff_zero_psInv {R : Type*} [CommRing R] (f : PowerSeries R) (c0_inv : R) :
    PowerSeries.coeff 0 (psInv f c0_inv) = c0_inv := by
  simp [psInv, psInvCoeff]

private lemma mul_psInv {R : Type*} [CommRing R] {f : PowerSeries R} {c0_inv : R}
    (hc : PowerSeries.coeff 0 f * c0_inv = 1) : f * psInv f c0_inv = 1 := by
  ext n
  rw [coeff_mul_range]
  cases n with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero, coeff_zero_psInv, PowerSeries.coeff_one, if_pos rfl, hc]
  | succ k =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, psInv, PowerSeries.coeff_mk]
    have hreidx : ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff (i + 1) f * psInvCoeff f c0_inv (k + 1 - (i + 1)) =
        ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j := by
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have h1 : k + 1 - (i + 1) = k - i := by omega
        have h2 : k + 1 - (k - i) = i + 1 := by omega
        rw [h1, h2]
    rw [hreidx]
    have hstep : psInvCoeff f c0_inv (k + 1) =
        -c0_inv * ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j := by
      rw [psInvCoeff, Fin.sum_univ_eq_sum_range (fun j => PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j)]
    rw [hstep]
    calc (∑ j ∈ Finset.range (k + 1), PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j) +
            PowerSeries.coeff 0 f * (-c0_inv * ∑ j ∈ Finset.range (k + 1),
              PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j)
        = (1 - PowerSeries.coeff 0 f * c0_inv) * ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff (k + 1 - j) f * psInvCoeff f c0_inv j := by ring
      _ = 0 := by rw [hc, sub_self, zero_mul]

private lemma psInv_mul {R : Type*} [CommRing R] {f : PowerSeries R} {c0_inv : R}
    (hc : PowerSeries.coeff 0 f * c0_inv = 1) : psInv f c0_inv * f = 1 := by
  rw [mul_comm]; exact mul_psInv hc

/-! #### Exponential `psExp`, Logarithm `psLog`, and Power `psPowR` -/

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) :
    ∀ m n : ℕ, n < m → PowerSeries.coeff n (f ^ m) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n, h => by
    rw [pow_succ', coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    cases i with
    | zero => rw [hf0, zero_mul]
    | succ j =>
      have hlt : n - (j + 1) < m := by
        have := Finset.mem_range.mp hi; omega
      rw [coeff_pow_eq_zero_of_lt hf0 m (n - (j + 1)) hlt, mul_zero]

private def psExp {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (f ^ m)

private lemma coeff_psExp {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psExp f) =
      ∑ m ∈ Finset.range (n + 1), qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (f ^ m) :=
  PowerSeries.coeff_mk n _

private lemma coeff_zero_psExp {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (psExp f) = 1 := by
  simp [coeff_psExp, qCast]

private lemma psDeriv_psExp {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) :
    psDeriv (psExp f) = psDeriv f * psExp f := by
  ext n
  rw [coeff_psDeriv, coeff_psExp, coeff_mul_range]
  have h1 : ((n + 1 : ℕ) : R) * ∑ m ∈ Finset.range (n + 2),
      qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff (n + 1) (f ^ m) =
      ∑ m ∈ Finset.range (n + 1),
        qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (psDeriv f * f ^ m) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have h0 : ((n + 1 : ℕ) : R) *
        (qCast R (((0 : ℕ).factorial : ℚ)⁻¹) * PowerSeries.coeff (n + 1) (f ^ 0)) = 0 := by
      simp [pow_zero, PowerSeries.coeff_one]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdp := congrArg (PowerSeries.coeff n) (psDeriv_pow f m)
    rw [coeff_psDeriv, mul_assoc, PowerSeries.coeff_C_mul] at hdp
    have hfac : ((m + 1 : ℕ) : R) * qCast R ((((m + 1).factorial : ℕ) : ℚ)⁻¹) =
        qCast R ((m.factorial : ℚ)⁻¹) := by
      unfold qCast
      rw [← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have h1' : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [h1']
    calc ((n + 1 : ℕ) : R) *
            (qCast R ((((m + 1).factorial : ℕ) : ℚ)⁻¹) * PowerSeries.coeff (n + 1) (f ^ (m + 1)))
        = qCast R ((((m + 1).factorial : ℕ) : ℚ)⁻¹) *
            (((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) (f ^ (m + 1))) := by ring
      _ = qCast R ((((m + 1).factorial : ℕ) : ℚ)⁻¹) *
            (((m + 1 : ℕ) : R) * PowerSeries.coeff n (f ^ m * psDeriv f)) := by
              rw [hdp]
      _ = (((m + 1 : ℕ) : R) * qCast R ((((m + 1).factorial : ℕ) : ℚ)⁻¹)) *
            PowerSeries.coeff n (psDeriv f * f ^ m) := by rw [mul_comm (f ^ m) (psDeriv f)]; ring
      _ = qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (psDeriv f * f ^ m) := by rw [hfac]
  rw [h1]
  have h2 : ∑ m ∈ Finset.range (n + 1),
      qCast R ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff n (psDeriv f * f ^ m) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i (psDeriv f) *
        ∑ m ∈ Finset.range (n + 1), qCast R ((m.factorial : ℚ)⁻¹) *
          PowerSeries.coeff (n - i) (f ^ m) := by
    simp_rw [coeff_mul_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_psExp]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
  rw [Finset.mem_range] at hm hnot
  rw [coeff_pow_eq_zero_of_lt hf0 m (n - i) (by omega), mul_zero]

private lemma psExp_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    psExp (0 : PowerSeries R) = 1 := by
  apply ode1_unique (a := 0)
  · simp [coeff_zero_psExp]
  · rw [psDeriv_psExp (by simp), psDeriv_zero, zero_mul]
  · rw [psDeriv_one, zero_mul]

private lemma psExp_add {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) (hg0 : PowerSeries.coeff 0 g = 0) :
    psExp (f + g) = psExp f * psExp g := by
  apply ode1_unique (a := psDeriv f + psDeriv g)
  · simp [coeff_zero_psExp, PowerSeries.coeff_mul]
  · rw [psDeriv_psExp (by rw [map_add, hf0, hg0, add_zero]), psDeriv_add]
  · rw [psDeriv_mul, psDeriv_psExp hf0, psDeriv_psExp hg0]; ring

private lemma psExp_C_mul_X {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (psExp (PowerSeries.C a * PowerSeries.X)) =
      qCast R ((n.factorial : ℚ)⁻¹) * a ^ n := by
  rw [coeff_psExp, Finset.sum_eq_single n]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
  · intro m _ hmn
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hmn.symm,
      mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private def psLog {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) : PowerSeries R :=
  psInt (psDeriv f * psInv f 1)

private lemma coeff_zero_psLog {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    PowerSeries.coeff 0 (psLog f) = 0 :=
  coeff_zero_psInt _

private lemma psDeriv_psLog {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) :
    psDeriv (psLog f) = psDeriv f * psInv f 1 :=
  psDeriv_psInt _

private lemma psExp_psLog {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 1) : psExp (psLog f) = f := by
  apply ode1_unique (a := psDeriv f * psInv f 1)
  · rw [coeff_zero_psExp, hf0]
  · rw [psDeriv_psExp (coeff_zero_psLog f), psDeriv_psLog]
  · have hinv : psInv f 1 * f = 1 := psInv_mul (by rw [hf0, mul_one])
    rw [mul_assoc, hinv, mul_one]

private lemma psLog_psExp {R : Type*} [CommRing R] [Algebra ℚ R] {f : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) : psLog (psExp f) = f := by
  apply psDeriv_eq_iff
  · rw [coeff_zero_psLog, hf0]
  · rw [psDeriv_psLog, psDeriv_psExp hf0, mul_assoc,
      mul_psInv (by rw [coeff_zero_psExp, mul_one]), mul_one]

private lemma psLog_mul {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 1) (hg0 : PowerSeries.coeff 0 g = 1) :
    psLog (f * g) = psLog f + psLog g := by
  have h1 := psExp_psLog hf0
  have h2 := psExp_psLog hg0
  have h0 : PowerSeries.coeff 0 (psLog f + psLog g) = 0 := by
    rw [map_add, coeff_zero_psLog, coeff_zero_psLog, add_zero]
  conv_lhs => rw [← h1, ← h2, ← psExp_add (coeff_zero_psLog f) (coeff_zero_psLog g)]
  exact psLog_psExp h0

private def psPowR {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (s : R) : PowerSeries R :=
  psExp (PowerSeries.C s * psLog f)

private lemma coeff_zero_psPowR {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (s : R) : PowerSeries.coeff 0 (psPowR f s) = 1 :=
  coeff_zero_psExp _

private lemma psPowR_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (s t : R) :
    psPowR f (s + t) = psPowR f s * psPowR f t := by
  unfold psPowR
  rw [map_add, add_mul, psExp_add]
  · simp [PowerSeries.coeff_C_mul, coeff_zero_psLog]
  · simp [PowerSeries.coeff_C_mul, coeff_zero_psLog]

private lemma psPowR_natCast {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : PowerSeries R} (hf0 : PowerSeries.coeff 0 f = 1) :
    ∀ k : ℕ, psPowR f (k : R) = f ^ k
  | 0 => by simp [psPowR, psExp_zero]
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one, psPowR_add, psPowR_natCast hf0 k, pow_succ]
    congr 1
    unfold psPowR
    rw [map_one, one_mul, psExp_psLog hf0]

private lemma psPowR_one_add_X {R : Type*} [CommRing R] [Algebra ℚ R] (β : R) (n : ℕ) :
    PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β) =
      qCast R ((n.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range n, (β - (i : R)) := by
  have h0 : PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries R) = 1 := by simp
  have hode : (1 + PowerSeries.X) * psDeriv (psPowR (1 + PowerSeries.X) β) =
      PowerSeries.C β * psPowR (1 + PowerSeries.X) β := by
    unfold psPowR
    rw [psDeriv_psExp (by simp [PowerSeries.coeff_C_mul, coeff_zero_psLog]),
      psDeriv_C_mul, psDeriv_psLog, psDeriv_add, psDeriv_one, psDeriv_X, zero_add, one_mul]
    have hinv : (1 + PowerSeries.X : PowerSeries R) * psInv (1 + PowerSeries.X) 1 = 1 :=
      mul_psInv (by rw [h0, mul_one])
    calc (1 + PowerSeries.X) * (PowerSeries.C β * psInv (1 + PowerSeries.X) 1 *
            psExp (PowerSeries.C β * psLog (1 + PowerSeries.X)))
        = PowerSeries.C β * ((1 + PowerSeries.X) * psInv (1 + PowerSeries.X) 1) *
            psExp (PowerSeries.C β * psLog (1 + PowerSeries.X)) := by ring
      _ = PowerSeries.C β * psExp (PowerSeries.C β * psLog (1 + PowerSeries.X)) := by
            rw [hinv, mul_one]
  induction n with
  | zero => simp [coeff_zero_psPowR, qCast]
  | succ k ih =>
    have hc := congrArg (PowerSeries.coeff k) hode
    rw [add_mul, one_mul, map_add, coeff_psDeriv, coeff_X_mul_psDeriv, PowerSeries.coeff_C_mul] at hc
    have hstep : ((k + 1 : ℕ) : R) * PowerSeries.coeff (k + 1) (psPowR (1 + PowerSeries.X) β) =
        (β - (k : R)) * PowerSeries.coeff k (psPowR (1 + PowerSeries.X) β) := by
      linear_combination hc
    have hmul := congrArg (qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * ·) hstep
    simp only [← mul_assoc, qCast_inv_mul_natCast (k + 1) (Nat.succ_ne_zero k), one_mul] at hmul
    rw [hmul, ih, Finset.prod_range_succ]
    have hfac : qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * qCast R ((k.factorial : ℚ)⁻¹) =
        qCast R (((k + 1).factorial : ℚ)⁻¹) := by
      unfold qCast; rw [← map_mul]; congr 1
      rw [Nat.factorial_succ]; push_cast; rw [mul_inv]
    calc qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * (β - (k : R)) *
            (qCast R ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (β - (i : R)))
        = (qCast R (((k + 1 : ℕ) : ℚ)⁻¹) * qCast R ((k.factorial : ℚ)⁻¹)) *
            ((∏ i ∈ Finset.range k, (β - (i : R))) * (β - (k : R))) := by ring
      _ = qCast R (((k + 1).factorial : ℚ)⁻¹) *
            ((∏ i ∈ Finset.range k, (β - (i : R))) * (β - (k : R))) := by rw [hfac]

/-! #### Composition `psComp`, Reversion `psRev`, and Lagrange Inversion `lagrange_master` -/

private def psComp {R : Type*} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m f * PowerSeries.coeff n (g ^ m)

private lemma coeff_psComp {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psComp f g) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m f * PowerSeries.coeff n (g ^ m) :=
  PowerSeries.coeff_mk n _

private lemma coeff_zero_psComp {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.coeff 0 (psComp f g) = PowerSeries.coeff 0 f := by
  simp [coeff_psComp]

private lemma psComp_add {R : Type*} [CommRing R] (f₁ f₂ g : PowerSeries R) :
    psComp (f₁ + f₂) g = psComp f₁ g + psComp f₂ g := by
  ext n; simp [coeff_psComp, map_add, add_mul, Finset.sum_add_distrib]

private lemma psComp_C {R : Type*} [CommRing R] (c : R) (g : PowerSeries R) :
    psComp (PowerSeries.C c) g = PowerSeries.C c := by
  ext n
  rw [coeff_psComp, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  · intro m _ hm0; simp [PowerSeries.coeff_C, hm0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

private lemma psComp_X {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.coeff 0 g = 0) : psComp PowerSeries.X g = g := by
  ext n
  cases n with
  | zero => simp [coeff_psComp, hg0]
  | succ k =>
    rw [coeff_psComp, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro m _ hm1; simp [PowerSeries.coeff_X, hm1]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma psComp_mul {R : Type*} [CommRing R] (f₁ f₂ : PowerSeries R)
    {g : PowerSeries R} (hg0 : PowerSeries.coeff 0 g = 0) :
    psComp (f₁ * f₂) g = psComp f₁ g * psComp f₂ g := by
  ext n
  rw [coeff_psComp, coeff_mul_range]
  have hrhs : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (psComp f₁ g) * PowerSeries.coeff (n - i) (psComp f₂ g) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        PowerSeries.coeff a f₁ * PowerSeries.coeff b f₂ *
          PowerSeries.coeff n (g ^ (a + b)) := by
    have h1 : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (psComp f₁ g) * PowerSeries.coeff (n - i) (psComp f₂ g) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          PowerSeries.coeff a f₁ * PowerSeries.coeff b f₂ *
            (PowerSeries.coeff i (g ^ a) * PowerSeries.coeff (n - i) (g ^ b)) := by
      intro i hi
      rw [coeff_psComp, coeff_psComp]
      have ha : ∑ a ∈ Finset.range (i + 1), PowerSeries.coeff a f₁ * PowerSeries.coeff i (g ^ a) =
          ∑ a ∈ Finset.range (n + 1), PowerSeries.coeff a f₁ * PowerSeries.coeff i (g ^ a) := by
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hi; omega)) ?_
        intro a ha hnot; rw [Finset.mem_range] at ha hnot
        rw [coeff_pow_eq_zero_of_lt hg0 a i (by omega), mul_zero]
      have hb : ∑ b ∈ Finset.range (n - i + 1), PowerSeries.coeff b f₂ * PowerSeries.coeff (n - i) (g ^ b) =
          ∑ b ∈ Finset.range (n + 1), PowerSeries.coeff b f₂ * PowerSeries.coeff (n - i) (g ^ b) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro b hb hnot; rw [Finset.mem_range] at hb hnot
        rw [coeff_pow_eq_zero_of_lt hg0 b (n - i) (by omega), mul_zero]
      rw [ha, hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, pow_add, coeff_mul_range]
  rw [hrhs]
  have hlhs : ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (f₁ * f₂) * PowerSeries.coeff n (g ^ m) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if a + b ≤ n then
          PowerSeries.coeff a f₁ * PowerSeries.coeff b f₂ * PowerSeries.coeff n (g ^ (a + b))
        else 0 := by
    have hsplit : ∀ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (f₁ * f₂) * PowerSeries.coeff n (g ^ m) =
        ∑ a ∈ Finset.range (m + 1),
          PowerSeries.coeff a f₁ * PowerSeries.coeff (m - a) f₂ * PowerSeries.coeff n (g ^ m) := by
      intro m _; rw [coeff_mul_range, Finset.sum_mul]
    rw [Finset.sum_congr rfl hsplit]
    symm
    have hswap : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        if a + b ≤ n then
          PowerSeries.coeff a f₁ * PowerSeries.coeff b f₂ * PowerSeries.coeff n (g ^ (a + b))
        else 0) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
          PowerSeries.coeff p.1 f₁ * PowerSeries.coeff p.2 f₂ * PowerSeries.coeff n (g ^ (p.1 + p.2)) := by
      rw [Finset.sum_filter, Finset.sum_product]
    rw [hswap, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      ext <;> omega
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(b, a - b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · simp only [Nat.add_sub_of_le (show b ≤ a by omega)]
    · intro p _; simp only [Nat.add_sub_cancel_left]
  rw [hlhs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · rw [coeff_pow_eq_zero_of_lt hg0 (a + b) n (by omega), mul_zero]

private lemma psComp_pow {R : Type*} [CommRing R] (f : PowerSeries R) {g : PowerSeries R}
    (hg0 : PowerSeries.coeff 0 g = 0) : ∀ k : ℕ, psComp (f ^ k) g = (psComp f g) ^ k
  | 0 => by rw [pow_zero, pow_zero, ← map_one PowerSeries.C, psComp_C, map_one]
  | k + 1 => by rw [pow_succ, psComp_mul _ _ hg0, psComp_pow f hg0 k, pow_succ]

private lemma psDeriv_psComp {R : Type*} [CommRing R] (f : PowerSeries R) {g : PowerSeries R}
    (hg0 : PowerSeries.coeff 0 g = 0) :
    psDeriv (psComp f g) = psComp (psDeriv f) g * psDeriv g := by
  ext n
  rw [coeff_psDeriv, coeff_psComp, coeff_mul_range]
  have hlhs : ((n + 1 : ℕ) : R) *
      ∑ m ∈ Finset.range (n + 2), PowerSeries.coeff m f * PowerSeries.coeff (n + 1) (g ^ m) =
      ∑ m ∈ Finset.range (n + 1),
        ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f *
          PowerSeries.coeff n (g ^ m * psDeriv g) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have h0 : ((n + 1 : ℕ) : R) *
        (PowerSeries.coeff 0 f * PowerSeries.coeff (n + 1) (g ^ 0)) = 0 := by
      simp [pow_zero, PowerSeries.coeff_one]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdp := congrArg (PowerSeries.coeff n) (psDeriv_pow g m)
    rw [coeff_psDeriv, mul_assoc, PowerSeries.coeff_C_mul] at hdp
    calc ((n + 1 : ℕ) : R) * (PowerSeries.coeff (m + 1) f * PowerSeries.coeff (n + 1) (g ^ (m + 1)))
        = PowerSeries.coeff (m + 1) f * (((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) (g ^ (m + 1))) := by ring
      _ = PowerSeries.coeff (m + 1) f * (((m + 1 : ℕ) : R) * PowerSeries.coeff n (g ^ m * psDeriv g)) := by
            rw [hdp]
      _ = ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f * PowerSeries.coeff n (g ^ m * psDeriv g) := by ring
  rw [hlhs]
  have hrhs : ∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (psComp (psDeriv f) g) * PowerSeries.coeff (n - i) (psDeriv g) =
      ∑ m ∈ Finset.range (n + 1),
        ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f *
          PowerSeries.coeff n (g ^ m * psDeriv g) := by
    have h1 : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (psComp (psDeriv f) g) * PowerSeries.coeff (n - i) (psDeriv g) =
        ∑ m ∈ Finset.range (n + 1),
          ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) f *
            (PowerSeries.coeff i (g ^ m) * PowerSeries.coeff (n - i) (psDeriv g)) := by
      intro i hi
      rw [coeff_psComp]
      have hsub : ∑ m ∈ Finset.range (i + 1),
          PowerSeries.coeff m (psDeriv f) * PowerSeries.coeff i (g ^ m) =
          ∑ m ∈ Finset.range (n + 1),
            PowerSeries.coeff m (psDeriv f) * PowerSeries.coeff i (g ^ m) := by
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hi; omega)) ?_
        intro m hm hnot; rw [Finset.mem_range] at hm hnot
        rw [coeff_pow_eq_zero_of_lt hg0 m i (by omega), mul_zero]
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by rw [coeff_psDeriv]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, coeff_mul_range]
  exact hrhs.symm

private lemma psComp_psExp {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 0) (hg0 : PowerSeries.coeff 0 g = 0) :
    psComp (psExp f) g = psExp (psComp f g) := by
  apply ode1_unique (a := psDeriv (psComp f g))
  · rw [coeff_zero_psComp, coeff_zero_psExp, coeff_zero_psExp]
  · rw [psDeriv_psComp (psExp f) hg0, psDeriv_psExp hf0, psComp_mul _ _ hg0, psDeriv_psComp f hg0]
    ring
  · exact psDeriv_psExp (by rw [coeff_zero_psComp, hf0])

private lemma psComp_psLog {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 1) (hg0 : PowerSeries.coeff 0 g = 0) :
    psComp (psLog f) g = psLog (psComp f g) := by
  have h1 := psComp_psExp (coeff_zero_psLog f) hg0
  rw [psExp_psLog hf0] at h1
  rw [h1, psLog_psExp (by rw [coeff_zero_psComp, coeff_zero_psLog])]

private lemma psComp_psPowR {R : Type*} [CommRing R] [Algebra ℚ R] {f g : PowerSeries R}
    (hf0 : PowerSeries.coeff 0 f = 1) (hg0 : PowerSeries.coeff 0 g = 0) (s : R) :
    psComp (psPowR f s) g = psPowR (psComp f g) s := by
  unfold psPowR
  rw [psComp_psExp (by simp [PowerSeries.coeff_C_mul, coeff_zero_psLog]) hg0,
    psComp_mul _ _ hg0, psComp_C, psComp_psLog hf0 hg0]

private lemma coeff_pow_congr_lt {R : Type*} [CommRing R] {f₁ f₂ : PowerSeries R}
    (hf1 : PowerSeries.coeff 0 f₁ = 0) (hf2 : PowerSeries.coeff 0 f₂ = 0)
    {N : ℕ} (hagree : ∀ k < N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂) :
    ∀ m n : ℕ, 2 ≤ m → n ≤ N → PowerSeries.coeff n (f₁ ^ m) = PowerSeries.coeff n (f₂ ^ m) := by
  have hle : ∀ m n : ℕ, 1 ≤ m → n < N →
      PowerSeries.coeff n (f₁ ^ m) = PowerSeries.coeff n (f₂ ^ m) := by
    intro m
    induction m with
    | zero => intro _ hm; omega
    | succ m ih =>
      intro n _ hn
      cases m with
      | zero => simpa using hagree n hn
      | succ m =>
        conv_lhs => rw [pow_succ', coeff_mul_range]
        conv_rhs => rw [pow_succ', coeff_mul_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < N := by have := Finset.mem_range.mp hi; omega
        rw [hagree i hi_lt, ih (n - i) (by omega) (by omega)]
  intro m n hm hn
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', pow_succ', coeff_mul_range, coeff_mul_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  cases i with
  | zero => rw [hf1, hf2, zero_mul, zero_mul]
  | succ j =>
    have h1 : j + 1 < N ∨ j + 1 = N := by have := Finset.mem_range.mp hi; omega
    rcases h1 with hlt | heq
    · rw [hagree (j + 1) hlt, hle m' (n - (j + 1)) (by omega) (by omega)]
    · have h0 : n - (j + 1) = 0 := by omega
      rw [h0, coeff_pow_eq_zero_of_lt hf1 m' 0 (by omega),
        coeff_pow_eq_zero_of_lt hf2 m' 0 (by omega), mul_zero, mul_zero]

private def psRevCoeff {R : Type*} [CommRing R] (g : PowerSeries R) (c1_inv : R) : ℕ → R
  | 0 => 0
  | 1 => c1_inv
  | n + 2 =>
    -c1_inv * ∑ m ∈ Finset.Icc 2 (n + 2),
      PowerSeries.coeff m g *
        PowerSeries.coeff (n + 2)
          ((PowerSeries.mk fun k => if k < n + 2 then psRevCoeff g c1_inv k else 0) ^ m)

private def psRev {R : Type*} [CommRing R] (g : PowerSeries R) (c1_inv : R) : PowerSeries R :=
  PowerSeries.mk (psRevCoeff g c1_inv)

private lemma coeff_zero_psRev {R : Type*} [CommRing R] (g : PowerSeries R) (c1_inv : R) :
    PowerSeries.coeff 0 (psRev g c1_inv) = 0 := by
  simp [psRev, psRevCoeff]

private lemma psComp_psRev {R : Type*} [CommRing R] {g : PowerSeries R} {c1_inv : R}
    (hg0 : PowerSeries.coeff 0 g = 0) (hc1 : PowerSeries.coeff 1 g * c1_inv = 1) :
    psComp g (psRev g c1_inv) = PowerSeries.X := by
  set T := psRev g c1_inv
  have hT0 : PowerSeries.coeff 0 T = 0 := coeff_zero_psRev g c1_inv
  ext n
  rw [coeff_psComp]
  match n with
  | 0 => simp [hg0, PowerSeries.coeff_X]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, hg0, zero_mul, zero_add]
    simp only [pow_one, PowerSeries.coeff_X, ↓reduceIte, T, psRev, PowerSeries.coeff_mk, psRevCoeff]
    exact hc1
  | k + 2 =>
    rw [PowerSeries.coeff_X, if_neg (by omega)]
    have hsplit : ∑ m ∈ Finset.range (k + 3), PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (T ^ m) =
        PowerSeries.coeff 1 g * PowerSeries.coeff (k + 2) T +
          ∑ m ∈ Finset.Icc 2 (k + 2), PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (T ^ m) := by
      have h0 : PowerSeries.coeff 0 g * PowerSeries.coeff (k + 2) (T ^ 0) = 0 := by rw [hg0, zero_mul]
      rw [Finset.sum_range_succ', h0, add_zero, Finset.sum_range_succ', pow_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hsplit]
    let Ttrunc : PowerSeries R :=
      PowerSeries.mk fun j => if j < k + 2 then psRevCoeff g c1_inv j else 0
    have hTr0 : PowerSeries.coeff 0 Ttrunc = 0 := by simp [Ttrunc, psRevCoeff]
    have hsum_eq : ∑ m ∈ Finset.Icc 2 (k + 2), PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (T ^ m) =
        ∑ m ∈ Finset.Icc 2 (k + 2), PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (Ttrunc ^ m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      refine coeff_pow_congr_lt hT0 hTr0 ?_ m (k + 2) (Finset.mem_Icc.mp hm).1 le_rfl
      intro j hj; simp [T, psRev, Ttrunc, hj]
    have hT_k2 : PowerSeries.coeff (k + 2) T =
        -c1_inv * ∑ m ∈ Finset.Icc 2 (k + 2),
          PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (Ttrunc ^ m) := by
      simp [T, psRev, psRevCoeff, Ttrunc]
    rw [hsum_eq, hT_k2]
    calc PowerSeries.coeff 1 g * (-c1_inv * ∑ m ∈ Finset.Icc 2 (k + 2),
            PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (Ttrunc ^ m)) +
            ∑ m ∈ Finset.Icc 2 (k + 2), PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (Ttrunc ^ m)
        = (1 - PowerSeries.coeff 1 g * c1_inv) * ∑ m ∈ Finset.Icc 2 (k + 2),
            PowerSeries.coeff m g * PowerSeries.coeff (k + 2) (Ttrunc ^ m) := by ring
      _ = 0 := by rw [hc1, sub_self, zero_mul]

private theorem lagrange_master {R : Type*} [CommRing R] [Algebra ℚ R]
    {g U Q T : PowerSeries R}
    (hgU : g = PowerSeries.X * U) (hQU : Q * U = 1)
    (hT0 : PowerSeries.coeff 0 T = 0) (hgT : psComp g T = PowerSeries.X) :
    ∀ (k : ℕ) (f : PowerSeries R),
      PowerSeries.coeff k (psComp f T * psDeriv T) =
        PowerSeries.coeff k (f * Q ^ (k + 1)) := by
  have hg0 : PowerSeries.coeff 0 g = 0 := by rw [hgU]; simp
  have hQg : Q * g = PowerSeries.X := by rw [hgU, mul_left_comm, hQU, mul_one]
  have hQ0_U0 : PowerSeries.coeff 0 Q * PowerSeries.coeff 0 U = 1 := by
    have := congrArg (PowerSeries.coeff 0) hQU
    simpa [PowerSeries.coeff_mul] using this
  have hg1 : PowerSeries.coeff 1 g = PowerSeries.coeff 0 U := by
    rw [hgU, coeff_X_mul]
  have hzero_res : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m (Q ^ (m + 1) * psDeriv g) = 0 := by
    intro m hm
    have hdQg : psDeriv Q * g + Q * psDeriv g = 1 := by
      rw [← psDeriv_mul, hQg, psDeriv_X]
    have hrel : Q ^ (m + 1) * psDeriv g = Q ^ m - PowerSeries.X * (Q ^ (m - 1) * psDeriv Q) := by
      have hm1 : m = (m - 1) + 1 := by omega
      calc Q ^ (m + 1) * psDeriv g
          = Q ^ m * (Q * psDeriv g) := by rw [pow_succ]; ring
        _ = Q ^ m * (1 - psDeriv Q * g) := by congr 1; linear_combination hdQg
        _ = Q ^ m - Q ^ (m - 1) * (Q * g) * psDeriv Q := by
              rw [mul_sub, mul_one]
              congr 1
              conv_lhs => rw [hm1, pow_succ]
              ring
        _ = Q ^ m - PowerSeries.X * (Q ^ (m - 1) * psDeriv Q) := by rw [hQg]; ring
    have hQm : psDeriv (Q ^ m) = PowerSeries.C (m : R) * Q ^ (m - 1) * psDeriv Q := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      rw [psDeriv_pow, ← hm1]
    have hrel2 : PowerSeries.coeff m (PowerSeries.X * (Q ^ (m - 1) * psDeriv Q)) =
        PowerSeries.coeff m (Q ^ m) := by
      have h1 := congrArg (PowerSeries.coeff m) (congrArg (PowerSeries.X * ·) hQm)
      rw [coeff_X_mul_psDeriv] at h1
      have h2 : PowerSeries.X * (PowerSeries.C (m : R) * Q ^ (m - 1) * psDeriv Q) =
          PowerSeries.C (m : R) * (PowerSeries.X * (Q ^ (m - 1) * psDeriv Q)) := by ring
      rw [h2, PowerSeries.coeff_C_mul] at h1
      have h3 := congrArg (qCast R ((m : ℚ)⁻¹) * ·) h1
      simp only [← mul_assoc, qCast_inv_mul_natCast m (by omega), one_mul] at h3
      rw [mul_assoc] at h3
      exact h3.symm
    rw [hrel, map_sub, hrel2, sub_self]
  have hCA : ∀ i r : ℕ, 1 ≤ i → 1 ≤ r → r ≤ i →
      ∑ j ∈ Finset.Icc 1 i,
        qCast R ((i : ℚ)⁻¹) * ((j : R) * PowerSeries.coeff (i - j) (Q ^ i)) *
          PowerSeries.coeff j (g ^ r) = if i = r then 1 else 0 := by
    intro i r hi hr hri
    have hsum0 : ∑ j ∈ Finset.Icc 1 i,
        qCast R ((i : ℚ)⁻¹) * ((j : R) * PowerSeries.coeff (i - j) (Q ^ i)) *
          PowerSeries.coeff j (g ^ r) =
        qCast R ((i : ℚ)⁻¹) *
          PowerSeries.coeff i (PowerSeries.X * psDeriv (g ^ r) * Q ^ i) := by
      rw [coeff_mul_range, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, coeff_X_mul_psDeriv, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro a ha; rw [Finset.mem_range] at ha
        exact ⟨a + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : j - 1 + 1 = j := by omega
        rw [h1]
        ring
    rw [hsum0]
    have hgr : PowerSeries.X * psDeriv (g ^ r) * Q ^ i =
        PowerSeries.C (r : R) * (PowerSeries.X ^ r * (Q ^ (i - r + 1) * psDeriv g)) := by
      have hr1 : r = (r - 1) + 1 := by omega
      have hdg : psDeriv (g ^ r) = PowerSeries.C (r : R) * g ^ (r - 1) * psDeriv g := by
        conv_lhs => rw [hr1]
        rw [psDeriv_pow, ← hr1]
      have hQi : Q ^ i = Q ^ (i - r + 1) * Q ^ (r - 1) := by
        rw [← pow_add]; congr 1; omega
      have hQgr : g ^ (r - 1) * Q ^ (r - 1) = PowerSeries.X ^ (r - 1) := by
        rw [← mul_pow, mul_comm g Q, hQg]
      calc PowerSeries.X * psDeriv (g ^ r) * Q ^ i
          = PowerSeries.C (r : R) * (PowerSeries.X * (g ^ (r - 1) * Q ^ (r - 1)) *
              (Q ^ (i - r + 1) * psDeriv g)) := by rw [hdg, hQi]; ring
        _ = PowerSeries.C (r : R) * (PowerSeries.X ^ r * (Q ^ (i - r + 1) * psDeriv g)) := by
              have hXr : PowerSeries.X * (PowerSeries.X : PowerSeries R) ^ (r - 1) = PowerSeries.X ^ r := by
                rw [← pow_succ', ← hr1]
              rw [hQgr, ← hXr]
    rw [hgr, PowerSeries.coeff_C_mul]
    have hshift : PowerSeries.coeff i (PowerSeries.X ^ r * (Q ^ (i - r + 1) * psDeriv g)) =
        PowerSeries.coeff (i - r) (Q ^ (i - r + 1) * psDeriv g) := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [hri]
    rw [hshift]
    by_cases hir : i = r
    · subst hir
      rw [if_pos rfl, Nat.sub_self, pow_one]
      have hc0 : PowerSeries.coeff 0 (Q * psDeriv g) = 1 := by
        have hdQg : psDeriv Q * g + Q * psDeriv g = 1 := by rw [← psDeriv_mul, hQg, psDeriv_X]
        have := congrArg (PowerSeries.coeff 0) hdQg
        simp only [map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton, hg0, mul_zero, zero_add, PowerSeries.coeff_one, ↓reduceIte] at this
        rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        exact this
      rw [hc0, mul_one, qCast_inv_mul_natCast i (by omega)]
    · rw [if_neg hir, hzero_res (i - r) (by omega), mul_zero, mul_zero]
  have hBA : ∀ i r : ℕ, 1 ≤ i → 1 ≤ r → r ≤ i →
      ∑ j ∈ Finset.Icc 1 i, PowerSeries.coeff i (T ^ j) * PowerSeries.coeff j (g ^ r) =
        if i = r then 1 else 0 := by
    intro i r hi hr hri
    have hcomp : psComp (g ^ r) T = PowerSeries.X ^ r := by
      rw [psComp_pow g hT0 r, hgT]
    have hc := congrArg (PowerSeries.coeff i) hcomp
    rw [coeff_psComp, PowerSeries.coeff_X_pow] at hc
    rw [Finset.sum_range_succ'] at hc
    have h0 : PowerSeries.coeff 0 (g ^ r) = 0 := coeff_pow_eq_zero_of_lt hg0 r 0 (by omega)
    rw [h0, zero_mul, add_zero] at hc
    have hre : ∑ j ∈ Finset.Icc 1 i, PowerSeries.coeff i (T ^ j) * PowerSeries.coeff j (g ^ r) =
        ∑ x ∈ Finset.range i, PowerSeries.coeff (x + 1) (g ^ r) * PowerSeries.coeff i (T ^ (x + 1)) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨x + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        have h1 : j - 1 + 1 = j := by omega
        rw [h1, mul_comm]
    rw [hre, hc]
  have hdiag : ∀ r : ℕ, PowerSeries.coeff r (g ^ r) * PowerSeries.coeff 0 Q ^ r = 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', coeff_mul_range, Finset.sum_eq_single 1]
      · simp only [Nat.add_sub_cancel, hg1, pow_succ']
        calc PowerSeries.coeff 0 U * PowerSeries.coeff r (g ^ r) *
                (PowerSeries.coeff 0 Q * PowerSeries.coeff 0 Q ^ r)
            = (PowerSeries.coeff 0 Q * PowerSeries.coeff 0 U) *
                (PowerSeries.coeff r (g ^ r) * PowerSeries.coeff 0 Q ^ r) := by ring
          _ = 1 := by rw [hQ0_U0, ih, mul_one]
      · intro a ha ha1
        cases a with
        | zero => rw [hg0, zero_mul]
        | succ b =>
          have hlt : r + 1 - (b + 1) < r := by
            have := Finset.mem_range.mp ha; omega
          rw [coeff_pow_eq_zero_of_lt hg0 r (r + 1 - (b + 1)) hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hBC : ∀ i r : ℕ, 1 ≤ i → 1 ≤ r → r ≤ i →
      PowerSeries.coeff i (T ^ r) =
        qCast R ((i : ℚ)⁻¹) * ((r : R) * PowerSeries.coeff (i - r) (Q ^ i)) := by
    intro i
    have hind : ∀ d : ℕ, ∀ r : ℕ, 1 ≤ i → 1 ≤ r → r ≤ i → i - r = d →
        PowerSeries.coeff i (T ^ r) =
          qCast R ((i : ℚ)⁻¹) * ((r : R) * PowerSeries.coeff (i - r) (Q ^ i)) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro r hi hr hri hd
        have hdiff : ∑ j ∈ Finset.Icc 1 i,
            (PowerSeries.coeff i (T ^ j) -
              qCast R ((i : ℚ)⁻¹) * ((j : R) * PowerSeries.coeff (i - j) (Q ^ i))) *
              PowerSeries.coeff j (g ^ r) = 0 := by
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, hBA i r hi hr hri, hCA i r hi hr hri, sub_self]
        rw [Finset.sum_eq_single r] at hdiff
        · have hmul := congrArg (· * PowerSeries.coeff 0 Q ^ r) hdiff
          rw [zero_mul, mul_assoc, hdiag r, mul_one] at hmul
          exact sub_eq_zero.mp hmul
        · intro j hj hjr
          rw [Finset.mem_Icc] at hj
          by_cases hlt : j < r
          · rw [coeff_pow_eq_zero_of_lt hg0 r j hlt, mul_zero]
          · have hgt : r < j := by omega
            have hih := ih (i - j) (by omega) j hi hj.1 hj.2 rfl
            rw [hih, sub_self, zero_mul]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hr, hri⟩) hnot
    intro r hi hr hri
    exact hind (i - r) r hi hr hri rfl
  have hmono : ∀ (k m : ℕ),
      PowerSeries.coeff k (T ^ m * psDeriv T) =
        PowerSeries.coeff k (PowerSeries.X ^ m * Q ^ (k + 1)) := by
    intro k m
    by_cases hmk : m ≤ k
    · have hdp := congrArg (PowerSeries.coeff k) (psDeriv_pow T m)
      rw [coeff_psDeriv, mul_assoc, PowerSeries.coeff_C_mul] at hdp
      have hT := hBC (k + 1) (m + 1) (by omega) (by omega) (by omega)
      rw [Nat.succ_sub_succ_eq_sub] at hT
      have h1 : ((m + 1 : ℕ) : R) * PowerSeries.coeff k (T ^ m * psDeriv T) =
          ((m + 1 : ℕ) : R) * PowerSeries.coeff (k - m) (Q ^ (k + 1)) := by
        rw [← hdp, hT, ← mul_assoc, natCast_mul_qCast_inv (k + 1) (Nat.succ_ne_zero k), one_mul]
      have h2 := congrArg (qCast R (((m + 1 : ℕ) : ℚ)⁻¹) * ·) h1
      simp only [← mul_assoc, qCast_inv_mul_natCast (m + 1) (Nat.succ_ne_zero m), one_mul] at h2
      rw [h2, PowerSeries.coeff_X_pow_mul']
      simp [hmk]
    · have hlt : k < m := by omega
      have hrhs : PowerSeries.coeff k (PowerSeries.X ^ m * Q ^ (k + 1)) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']; simp [hmk]
      have hlhs : PowerSeries.coeff k (T ^ m * psDeriv T) = 0 := by
        rw [coeff_mul_range]
        apply Finset.sum_eq_zero; intro i hi
        have hi_lt : i < m := by have := Finset.mem_range.mp hi; omega
        rw [coeff_pow_eq_zero_of_lt hT0 m i hi_lt, zero_mul]
      rw [hlhs, hrhs]
  intro k f
  have htrunc : PowerSeries.coeff k (psComp f T * psDeriv T) =
      ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff m f * PowerSeries.coeff k (T ^ m * psDeriv T) := by
    rw [coeff_mul_range]
    have h1 : ∀ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (psComp f T) * PowerSeries.coeff (k - i) (psDeriv T) =
        ∑ m ∈ Finset.range (k + 1),
          PowerSeries.coeff m f *
            (PowerSeries.coeff i (T ^ m) * PowerSeries.coeff (k - i) (psDeriv T)) := by
      intro i hi
      rw [coeff_psComp]
      have hsub : ∑ m ∈ Finset.range (i + 1), PowerSeries.coeff m f * PowerSeries.coeff i (T ^ m) =
          ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff m f * PowerSeries.coeff i (T ^ m) := by
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hi; omega)) ?_
        intro m hm hnot; rw [Finset.mem_range] at hm hnot
        rw [coeff_pow_eq_zero_of_lt hT0 m i (by omega), mul_zero]
      rw [hsub, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, coeff_mul_range]
  rw [htrunc]
  simp_rw [hmono k]
  rw [coeff_mul_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_X_pow_mul', if_pos hmk]

/-! #### Functoriality under `PowerSeries.map` -/

private lemma map_psDeriv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (psDeriv f) = psDeriv (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map]

private lemma map_psShift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (psShift f) = psShift (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map]

private lemma map_qCast {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (q : ℚ) : φ (qCast R q) = qCast S q := by
  unfold qCast
  have hcomp : φ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  exact congrArg (fun g : ℚ →+* S => g q) hcomp

private lemma map_psInt {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (psInt f) = psInt (PowerSeries.map φ f) := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_map]
  | succ k => simp [PowerSeries.coeff_map, map_mul, map_qCast]

private lemma map_psInv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) (c0_inv : R) :
    PowerSeries.map φ (psInv f c0_inv) = psInv (PowerSeries.map φ f) (φ c0_inv) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [psInv, PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [psInvCoeff]
    | succ k =>
      simp only [psInvCoeff, map_mul, map_neg, map_sum, PowerSeries.coeff_map]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i.1 i.isLt]

private lemma map_psExp {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (psExp f) = psExp (PowerSeries.map φ f) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_psExp, map_sum, map_mul, map_qCast]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, PowerSeries.coeff_map]

private lemma map_psLog {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (psLog f) = psLog (PowerSeries.map φ f) := by
  unfold psLog
  rw [map_psInt, map_mul, map_psDeriv, map_psInv, map_one]

private lemma map_psPowR {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →+* S) (f : PowerSeries R) (s : R) :
    PowerSeries.map φ (psPowR f s) = psPowR (PowerSeries.map φ f) (φ s) := by
  unfold psPowR
  rw [map_psExp, map_mul, PowerSeries.map_C, map_psLog]

private lemma map_psComp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f g : PowerSeries R) :
    PowerSeries.map φ (psComp f g) = psComp (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_psComp, map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, PowerSeries.coeff_map]

private lemma map_psRev {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : PowerSeries R) (c1_inv : R) :
    PowerSeries.map φ (psRev g c1_inv) = psRev (PowerSeries.map φ g) (φ c1_inv) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [psRev, PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [psRevCoeff]
    | 1 => simp [psRevCoeff]
    | k + 2 =>
      simp only [psRevCoeff, map_mul, map_neg, map_sum, PowerSeries.coeff_map]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [← PowerSeries.coeff_map φ, map_pow]
      congr 2
      ext j
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs with hj
      · exact ih j hj
      · exact map_zero φ

/-! ### 2. γ-to-Schur Positivity & Bivariate Polynomial Uniqueness -/

private def schurDiff {R : Type*} [Ring R] (P : Polynomial R) (j : ℕ) : R :=
  P.coeff j - if j = 0 then 0 else P.coeff (j - 1)

private lemma schurDiff_add {R : Type*} [Ring R] (P Q : Polynomial R) (j : ℕ) :
    schurDiff (P + Q) j = schurDiff P j + schurDiff Q j := by
  unfold schurDiff
  split_ifs
  · simp
  · simp; abel

private lemma schurDiff_C_mul {R : Type*} [CommRing R] (c : R) (P : Polynomial R) (j : ℕ) :
    schurDiff (Polynomial.C c * P) j = c * schurDiff P j := by
  unfold schurDiff
  split_ifs
  · simp
  · simp; ring

private lemma schurDiff_sum {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → Polynomial R) (j : ℕ) :
    schurDiff (∑ i ∈ s, f i) j = ∑ i ∈ s, schurDiff (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [schurDiff]
  | @insert a s ha ih => rw [Finset.sum_insert ha, schurDiff_add, ih, Finset.sum_insert ha]

private lemma choose_lt_choose_succ_of_two_mul_le {m r : ℕ} (hr : 2 * (r + 1) ≤ m) :
    m.choose r < m.choose (r + 1) := by
  have h1 : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) := by
    have := Nat.choose_succ_right_eq m r
    linarith
  have hpos : 0 < m.choose r := Nat.choose_pos (by omega)
  have hgt : r + 1 < m - r := by omega
  nlinarith

private lemma coeff_X_pow_mul_X_add_one_pow (p m j : ℕ) :
    (Polynomial.X ^ p * (Polynomial.X + 1) ^ m : Polynomial ℚ).coeff j =
      if p ≤ j then (m.choose (j - p) : ℚ) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · rw [add_comm, Polynomial.coeff_one_add_X_pow]
  · rfl

private lemma schurDiff_gamma_basis {k p j : ℕ} (h2p : 2 * p ≤ k) (h2j : 2 * j ≤ k) :
    0 ≤ schurDiff (Polynomial.X ^ p * (Polynomial.X + 1) ^ (k - 2 * p) : Polynomial ℚ) j ∧
    (p ≤ j → 0 < schurDiff (Polynomial.X ^ p * (Polynomial.X + 1) ^ (k - 2 * p) : Polynomial ℚ) j) := by
  unfold schurDiff
  rw [coeff_X_pow_mul_X_add_one_pow, coeff_X_pow_mul_X_add_one_pow]
  by_cases hpj : p ≤ j
  · rw [if_pos hpj]
    have hpos : 0 < ((k - 2 * p).choose (j - p) : ℚ) -
        (if j = 0 then 0 else if p ≤ j - 1 then ((k - 2 * p).choose (j - 1 - p) : ℚ) else 0) := by
      split_ifs with hj0 hpj1
      · have : j - p = 0 := by omega
        rw [this, Nat.choose_zero_right]; norm_num
      · have hsub : j - p = (j - 1 - p) + 1 := by omega
        rw [hsub]
        have hlt := choose_lt_choose_succ_of_two_mul_le (m := k - 2 * p) (r := j - 1 - p) (by omega)
        have hlt_q : ((k - 2 * p).choose (j - 1 - p) : ℚ) < ((k - 2 * p).choose (j - 1 - p + 1) : ℚ) := by
          exact_mod_cast hlt
        linarith
      · have hpos' : 0 < (k - 2 * p).choose (j - p) := Nat.choose_pos (by omega)
        have : (0 : ℚ) < ((k - 2 * p).choose (j - p) : ℚ) := by exact_mod_cast hpos'
        linarith
    exact ⟨hpos.le, fun _ => hpos⟩
  · rw [if_neg hpj]
    have hnot : ¬ (p ≤ j - 1) := by omega
    by_cases hj0 : j = 0
    · simp [hj0]; omega
    · simp [hj0, hnot, hpj]

private abbrev Poly2Q := Polynomial (Polynomial ℚ)
private abbrev Poly2R := Polynomial (Polynomial ℝ)

private def σA : Poly2Q := Polynomial.C Polynomial.X
private def ρA : Poly2Q := Polynomial.X

private def specX : Poly2Q →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)) Polynomial.X

private def mapQR : Poly2Q →+* Poly2R :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℝ))

private def evalXY (x y : ℝ) : Poly2R →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (RingHom.id ℝ) (x + y)) (x * y)

private lemma specX_σA : specX σA = Polynomial.X + 1 := by
  simp [specX, σA]

private lemma specX_ρA : specX ρA = Polynomial.X := by
  simp [specX, ρA]

private lemma evalXY_mapQR_σA (x y : ℝ) : evalXY x y (mapQR σA) = x + y := by
  simp [evalXY, mapQR, σA]

private lemma evalXY_mapQR_ρA (x y : ℝ) : evalXY x y (mapQR ρA) = x * y := by
  simp [evalXY, mapQR, ρA]

private def GammaHom (k : ℕ) (P : Poly2Q) : Prop :=
  (∀ p q : ℕ, (P.coeff p).coeff q ≠ 0 → 2 * p + q = k) ∧
  (∀ p q : ℕ, 0 ≤ (P.coeff p).coeff q)

private lemma GammaHom_zero (k : ℕ) : GammaHom k 0 := by
  refine ⟨fun p q h => by simp at h, fun p q => by simp⟩

private lemma GammaHom_one : GammaHom 0 1 := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · by_cases hp : p = 0
    · subst hp; simp only [Polynomial.coeff_one_zero] at h
      by_cases hq : q = 0
      · omega
      · simp [Polynomial.coeff_one, hq] at h
    · simp [Polynomial.coeff_one, hp] at h
  · by_cases hp : p = 0
    · subst hp; rw [Polynomial.coeff_one_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp [Polynomial.coeff_one, hp]

private lemma GammaHom_σA : GammaHom 1 σA := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · unfold σA at h
    by_cases hp : p = 0
    · subst hp; simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X] at h
      split_ifs at h with hq
      · omega
      · exact absurd rfl h
    · simp [Polynomial.coeff_C, hp] at h
  · unfold σA
    by_cases hp : p = 0
    · subst hp; simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X]; split_ifs <;> norm_num
    · simp [Polynomial.coeff_C, hp]

private lemma GammaHom_ρA : GammaHom 2 ρA := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · unfold ρA at h
    by_cases hp : p = 1
    · subst hp; simp only [Polynomial.coeff_X_one, Polynomial.coeff_one] at h
      split_ifs at h with hq
      · omega
      · exact absurd rfl h
    · simp [Polynomial.coeff_X, Ne.symm hp] at h
  · unfold ρA
    by_cases hp : p = 1
    · subst hp; rw [Polynomial.coeff_X_one, Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp [Polynomial.coeff_X, Ne.symm hp]

private lemma GammaHom_add {k : ℕ} {P Q : Poly2Q} (hP : GammaHom k P) (hQ : GammaHom k Q) :
    GammaHom k (P + Q) := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_add] at h
    by_cases h1 : (P.coeff p).coeff q = 0
    · rw [h1, zero_add] at h; exact hQ.1 p q h
    · exact hP.1 p q h1
  · rw [Polynomial.coeff_add, Polynomial.coeff_add]
    exact add_nonneg (hP.2 p q) (hQ.2 p q)

private lemma GammaHom_qCast_mul {k : ℕ} {c : ℚ} (hc : 0 ≤ c) {P : Poly2Q} (hP : GammaHom k P) :
    GammaHom k (qCast Poly2Q c * P) := by
  have hcast : qCast Poly2Q c = Polynomial.C (Polynomial.C c) := rfl
  rw [hcast]
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · simp only [Polynomial.coeff_C_mul] at h
    exact hP.1 p q (right_ne_zero_of_mul h)
  · simp only [Polynomial.coeff_C_mul]
    exact mul_nonneg hc (hP.2 p q)

private lemma GammaHom_mul {k₁ k₂ : ℕ} {P₁ P₂ : Poly2Q}
    (h1 : GammaHom k₁ P₁) (h2 : GammaHom k₂ P₂) :
    GammaHom (k₁ + k₂) (P₁ * P₂) := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · rw [poly_coeff_mul_range, Polynomial.finsetSum_coeff] at h
    obtain ⟨p₁, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp_le : p₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [poly_coeff_mul_range] at hne
    obtain ⟨q₁, hq, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hq_le : q₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have e1 := h1.1 p₁ q₁ (left_ne_zero_of_mul hne')
    have e2 := h2.1 (p - p₁) (q - q₁) (right_ne_zero_of_mul hne')
    omega
  · rw [poly_coeff_mul_range, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun p₁ _ => ?_
    rw [poly_coeff_mul_range]
    exact Finset.sum_nonneg fun q₁ _ => mul_nonneg (h1.2 p₁ q₁) (h2.2 (p - p₁) (q - q₁))

private lemma GammaHom_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → Poly2Q)
    (hf : ∀ i ∈ s, GammaHom k (f i)) : GammaHom k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GammaHom_zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact GammaHom_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma specX_of_GammaHom {k : ℕ} {P : Poly2Q} (hP : GammaHom k P) :
    specX P = ∑ p ∈ Finset.range (k / 2 + 1),
      Polynomial.C ((P.coeff p).coeff (k - 2 * p)) *
        (Polynomial.X ^ p * (Polynomial.X + 1) ^ (k - 2 * p)) := by
  have hP_eq : P = ∑ p ∈ Finset.range (k / 2 + 1),
      Polynomial.C (Polynomial.C ((P.coeff p).coeff (k - 2 * p)) * Polynomial.X ^ (k - 2 * p)) *
        Polynomial.X ^ p := by
    ext p q
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    by_cases h2p : 2 * p ≤ k
    · rw [Finset.sum_eq_single p]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        by_cases hq : q = k - 2 * p
        · simp [hq]
        · rw [if_neg hq]
          by_contra hne
          have := hP.1 p q hne
          omega
      · intro p' _ hp'
        simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hp'), Polynomial.coeff_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hzero : (P.coeff p).coeff q = 0 := by
        by_contra hne; have := hP.1 p q hne; omega
      rw [hzero]
      symm
      apply Finset.sum_eq_zero; intro p' hp'
      have hp'ne : p' ≠ p := by rw [Finset.mem_range] at hp'; omega
      simp only [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hp'ne), Polynomial.coeff_zero]
  conv_lhs => rw [hP_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [specX, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  ring

private lemma schurDiff_specX_pos {k j p₀ : ℕ} {P : Poly2Q}
    (hP : GammaHom k P) (h2j : 2 * j ≤ k) (hp₀j : p₀ ≤ j)
    (hpos : 0 < (P.coeff p₀).coeff (k - 2 * p₀)) :
    0 < schurDiff (specX P) j := by
  rw [specX_of_GammaHom hP, schurDiff_sum]
  have hp₀_mem : p₀ ∈ Finset.range (k / 2 + 1) := Finset.mem_range.mpr (by omega)
  have hterm : 0 < schurDiff (Polynomial.C ((P.coeff p₀).coeff (k - 2 * p₀)) *
      (Polynomial.X ^ p₀ * (Polynomial.X + 1) ^ (k - 2 * p₀))) j := by
    rw [schurDiff_C_mul]
    exact mul_pos hpos ((schurDiff_gamma_basis (by omega) h2j).2 hp₀j)
  have hnn : ∀ p ∈ Finset.range (k / 2 + 1),
      0 ≤ schurDiff (Polynomial.C ((P.coeff p).coeff (k - 2 * p)) *
        (Polynomial.X ^ p * (Polynomial.X + 1) ^ (k - 2 * p))) j := by
    intro p hp
    rw [schurDiff_C_mul]
    exact mul_nonneg (hP.2 p (k - 2 * p))
      (schurDiff_gamma_basis (by rw [Finset.mem_range] at hp; omega) h2j).1
  exact Finset.sum_pos' hnn ⟨p₀, hp₀_mem, hterm⟩

private lemma poly_eq_of_eval_gt {f : Polynomial ℝ} {M : ℝ}
    (h : ∀ x : ℝ, M < x → f.eval x = 0) : f = 0 := by
  by_contra hne
  have hinf : Set.Infinite {x : ℝ | f.eval x = 0} := by
    refine (Set.Ioi_infinite M).mono ?_
    intro x hx; exact h x hx
  have hfin : {x : ℝ | f.eval x = 0}.Finite := by
    have : {x : ℝ | f.eval x = 0} = (f.roots.toFinset : Set ℝ) := by
      ext x; simp [Polynomial.mem_roots hne]
    rw [this]; exact Finset.finite_toSet _
  exact hinf hfin

private lemma eq_of_evalXY_eq {P Q : Poly2R}
    (h : ∀ x y : ℝ, x ≠ y → evalXY x y P = evalXY x y Q) : P = Q := by
  suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
  set D := P - Q
  have hD : ∀ x y : ℝ, x ≠ y → evalXY x y D = 0 := fun x y hxy => by
    dsimp [D]; rw [map_sub, h x y hxy, sub_self]
  have hsr : ∀ r s : ℝ, 2 * Real.sqrt (|r| + 1) < s →
      (D.map (Polynomial.evalRingHom s)).eval r = 0 := by
    intro r s hs
    have hsq : 4 * (|r| + 1) < s ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (|r| + 1) := Real.sqrt_nonneg _
      have hmul : (2 * Real.sqrt (|r| + 1)) ^ 2 < s ^ 2 := by nlinarith
      have hsq' : (2 * Real.sqrt (|r| + 1)) ^ 2 = 4 * (|r| + 1) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hdisc : 0 < s ^ 2 - 4 * r := by linarith [le_abs_self r]
    set x := (s + Real.sqrt (s ^ 2 - 4 * r)) / 2
    set y := (s - Real.sqrt (s ^ 2 - 4 * r)) / 2
    have hxy : x ≠ y := by
      have hpos : 0 < Real.sqrt (s ^ 2 - 4 * r) := Real.sqrt_pos.mpr hdisc
      dsimp [x, y]; linarith
    have hsum : x + y = s := by dsimp [x, y]; ring
    have hprod : x * y = r := by
      dsimp [x, y]
      have h1 : (s + Real.sqrt (s ^ 2 - 4 * r)) / 2 * ((s - Real.sqrt (s ^ 2 - 4 * r)) / 2) =
          (s ^ 2 - Real.sqrt (s ^ 2 - 4 * r) ^ 2) / 4 := by ring
      rw [h1, Real.sq_sqrt hdisc.le]; ring
    have hev := hD x y hxy
    dsimp [evalXY] at hev
    rw [hsum, hprod] at hev
    rw [Polynomial.eval_map]
    exact hev
  have hEr : ∀ r : ℝ, ∑ p ∈ D.support, Polynomial.C (r ^ p) * D.coeff p = 0 := by
    intro r
    apply poly_eq_of_eval_gt (M := 2 * Real.sqrt (|r| + 1))
    intro s hs
    rw [Polynomial.eval_finsetSum]
    have h1 := hsr r s hs
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
  ext p q
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  have hpoly_r : ∀ r : ℝ, (∑ k ∈ D.support, Polynomial.C ((D.coeff k).coeff q) * Polynomial.X ^ k).eval r = 0 := by
    intro r
    have h0 := congrArg (fun f : Polynomial ℝ => f.coeff q) (hEr r)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h0
    rw [Polynomial.eval_finsetSum, ← h0]
    refine Finset.sum_congr rfl fun k _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hzero_poly : ∑ k ∈ D.support, Polynomial.C ((D.coeff k).coeff q) * Polynomial.X ^ k = 0 :=
    poly_eq_of_eval_gt (M := 0) fun r _ => hpoly_r r
  have hc := congrArg (fun f : Polynomial ℝ => f.coeff p) hzero_poly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  by_cases hp : p ∈ D.support
  · rw [Finset.sum_eq_single p] at hc
    · simpa using hc
    · intro k _ hkp; simp [Ne.symm hkp]
    · intro hnot; exact absurd hp hnot
  · rw [Polynomial.notMem_support_iff.mp hp]; simp

/-! ### 3. ODE Power Series `φ, Q, T, V, C, H` over `Poly2Q` and γ-positivity of `V, C, e^C` -/

private def phiACoeff : ℕ → Poly2Q
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    -(qCast Poly2Q (((k + 2 : ℕ) : ℚ)⁻¹) * σA * phiACoeff (k + 1) +
      qCast Poly2Q ((((k + 1) * (k + 2) : ℕ) : ℚ)⁻¹) * ρA * phiACoeff k)

private def phiA : PowerSeries Poly2Q := PowerSeries.mk phiACoeff
private def QA : PowerSeries Poly2Q := psInv (psShift phiA) 1
private def TA : PowerSeries Poly2Q := psRev phiA 1
private def VA : PowerSeries Poly2Q := psDeriv TA
private def CA : PowerSeries Poly2Q := psInt (PowerSeries.C ρA * PowerSeries.X * VA ^ 2)
private def HA : PowerSeries Poly2Q := psLog (psComp QA TA)

private lemma coeff_zero_phiA : PowerSeries.coeff 0 phiA = 0 := by simp [phiA, phiACoeff]
private lemma coeff_one_phiA : PowerSeries.coeff 1 phiA = 1 := by simp [phiA, phiACoeff]

private lemma phiA_ode :
    psDeriv (psDeriv phiA) + PowerSeries.C σA * psDeriv phiA + PowerSeries.C ρA * phiA = 0 := by
  refine PowerSeries.ext fun k => ?_
  simp only [map_add, coeff_psDeriv, PowerSeries.coeff_C_mul, map_zero, phiA, PowerSeries.coeff_mk]
  simp only [phiACoeff]
  have h1 : ((k + 2 : ℕ) : Poly2Q) * qCast Poly2Q (((k + 2 : ℕ) : ℚ)⁻¹) = 1 :=
    natCast_mul_qCast_inv (k + 2) (Nat.succ_ne_zero _)
  have h2 : ((k + 1 : ℕ) : Poly2Q) * ((k + 2 : ℕ) : Poly2Q) *
      qCast Poly2Q ((((k + 1) * (k + 2) : ℕ) : ℚ)⁻¹) = 1 := by
    have := natCast_mul_qCast_inv (R := Poly2Q) ((k + 1) * (k + 2)) (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    rw [Nat.cast_mul] at this
    exact this
  calc ((k + 1 : ℕ) : Poly2Q) * (((k + 2 : ℕ) : Poly2Q) *
          -(qCast Poly2Q (((k + 2 : ℕ) : ℚ)⁻¹) * σA * phiACoeff (k + 1) +
            qCast Poly2Q ((((k + 1) * (k + 2) : ℕ) : ℚ)⁻¹) * ρA * phiACoeff k)) +
          σA * (((k + 1 : ℕ) : Poly2Q) * phiACoeff (k + 1)) + ρA * phiACoeff k
      = -((((k + 2 : ℕ) : Poly2Q) * qCast Poly2Q (((k + 2 : ℕ) : ℚ)⁻¹)) *
            σA * (((k + 1 : ℕ) : Poly2Q) * phiACoeff (k + 1))) -
          ((((k + 1 : ℕ) : Poly2Q) * ((k + 2 : ℕ) : Poly2Q) *
            qCast Poly2Q ((((k + 1) * (k + 2) : ℕ) : ℚ)⁻¹)) * (ρA * phiACoeff k)) +
          σA * (((k + 1 : ℕ) : Poly2Q) * phiACoeff (k + 1)) + ρA * phiACoeff k := by ring
    _ = 0 := by rw [h1, h2]; ring

private lemma QA_mul_shift : QA * psShift phiA = 1 :=
  psInv_mul (by simp [coeff_one_phiA])

private lemma coeff_zero_QA : PowerSeries.coeff 0 QA = 1 :=
  coeff_zero_psInv _ _

private lemma coeff_zero_TA : PowerSeries.coeff 0 TA = 0 :=
  coeff_zero_psRev _ _

private lemma phiA_comp_TA : psComp phiA TA = PowerSeries.X :=
  psComp_psRev coeff_zero_phiA (by simp [coeff_one_phiA])

private lemma coeff_zero_VA : PowerSeries.coeff 0 VA = 1 := by
  unfold VA TA; simp [psRev, psRevCoeff]

private lemma VA_ode :
    psDeriv VA = PowerSeries.C σA * VA ^ 2 + PowerSeries.C ρA * PowerSeries.X * VA ^ 3 := by
  have hd1 : psComp (psDeriv phiA) TA * VA = 1 := by
    have h := congrArg psDeriv phiA_comp_TA
    rw [psDeriv_psComp phiA coeff_zero_TA, psDeriv_X] at h
    exact h
  have hd2 : psComp (psDeriv (psDeriv phiA)) TA * VA ^ 2 +
      psComp (psDeriv phiA) TA * psDeriv VA = 0 := by
    have h := congrArg psDeriv hd1
    rw [psDeriv_mul, psDeriv_psComp (psDeriv phiA) coeff_zero_TA, psDeriv_one] at h
    change psComp (psDeriv (psDeriv phiA)) TA * VA * VA +
      psComp (psDeriv phiA) TA * psDeriv VA = 0 at h
    calc psComp (psDeriv (psDeriv phiA)) TA * VA ^ 2 + psComp (psDeriv phiA) TA * psDeriv VA
        = psComp (psDeriv (psDeriv phiA)) TA * VA * VA + psComp (psDeriv phiA) TA * psDeriv VA := by ring
      _ = 0 := h
  have hcomp_ode : psComp (psDeriv (psDeriv phiA)) TA =
      -(PowerSeries.C σA * psComp (psDeriv phiA) TA + PowerSeries.C ρA * PowerSeries.X) := by
    have h0 := congrArg (fun f => psComp f TA) phiA_ode
    rw [psComp_add, psComp_add, psComp_mul _ _ coeff_zero_TA, psComp_mul _ _ coeff_zero_TA,
      psComp_C, psComp_C, phiA_comp_TA] at h0
    have hzero : psComp (0 : PowerSeries Poly2Q) TA = 0 := by
      rw [← map_zero PowerSeries.C, psComp_C, map_zero]
    rw [hzero] at h0
    linear_combination h0
  have hmul := congrArg (VA * ·) hd2
  rw [mul_zero, mul_add, hcomp_ode] at hmul
  calc psDeriv VA
      = (psComp (psDeriv phiA) TA * VA) * psDeriv VA := by rw [hd1, one_mul]
    _ = VA * (psComp (psDeriv phiA) TA * psDeriv VA) := by ring
    _ = VA * ((PowerSeries.C σA * psComp (psDeriv phiA) TA + PowerSeries.C ρA * PowerSeries.X) * VA ^ 2) := by
          linear_combination hmul
    _ = PowerSeries.C σA * (psComp (psDeriv phiA) TA * VA) * VA ^ 2 +
          PowerSeries.C ρA * PowerSeries.X * VA ^ 3 := by ring
    _ = PowerSeries.C σA * VA ^ 2 + PowerSeries.C ρA * PowerSeries.X * VA ^ 3 := by rw [hd1, mul_one]

private lemma coeff_zero_CA : PowerSeries.coeff 0 CA = 0 :=
  coeff_zero_psInt _

private lemma psDeriv_CA : psDeriv CA = PowerSeries.C ρA * PowerSeries.X * VA ^ 2 :=
  psDeriv_psInt _

private lemma psExp_CA_eq :
    psExp CA = VA * psExp (-(PowerSeries.C σA * TA)) := by
  have hneg0 : PowerSeries.coeff 0 (-(PowerSeries.C σA * TA)) = 0 := by
    rw [map_neg, PowerSeries.coeff_C_mul, coeff_zero_TA, mul_zero, neg_zero]
  apply ode1_unique (a := PowerSeries.C ρA * PowerSeries.X * VA ^ 2)
  · simp [coeff_zero_psExp, PowerSeries.coeff_mul, coeff_zero_VA]
  · rw [psDeriv_psExp coeff_zero_CA, psDeriv_CA]
  · rw [psDeriv_mul, psDeriv_psExp hneg0, psDeriv_neg, psDeriv_C_mul]
    change psDeriv VA * psExp (-(PowerSeries.C σA * TA)) +
        VA * (-(PowerSeries.C σA * VA) * psExp (-(PowerSeries.C σA * TA))) =
      PowerSeries.C ρA * PowerSeries.X * VA ^ 2 * (VA * psExp (-(PowerSeries.C σA * TA)))
    rw [VA_ode]; ring

private lemma coeff_zero_HA : PowerSeries.coeff 0 HA = 0 :=
  coeff_zero_psLog _

private lemma GammaHom_pow_series {f : PowerSeries Poly2Q}
    (hf : ∀ n, GammaHom n (PowerSeries.coeff n f)) :
    ∀ m n, GammaHom n (PowerSeries.coeff n (f ^ m))
  | 0, n => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; exact GammaHom_one
    · exact GammaHom_zero n
  | m + 1, n => by
    rw [pow_succ', coeff_mul_range]
    refine GammaHom_sum _ n _ fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := GammaHom_mul (hf i) (GammaHom_pow_series hf m (n - i))
    rwa [Nat.add_sub_of_le hle] at h

private lemma VA_gamma_pos :
    ∀ n : ℕ, GammaHom n (PowerSeries.coeff n VA) ∧
      0 < ((PowerSeries.coeff n VA).coeff 0).coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_VA]
      refine ⟨GammaHom_one, ?_⟩
      simp
    | succ e =>
      have hode := congrArg (PowerSeries.coeff e) VA_ode
      rw [coeff_psDeriv, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul] at hode
      have hmul := congrArg (qCast Poly2Q (((e + 1 : ℕ) : ℚ)⁻¹) * ·) hode
      simp only [← mul_assoc, qCast_inv_mul_natCast (e + 1) (Nat.succ_ne_zero e), one_mul] at hmul
      have hVA_e : PowerSeries.coeff (e + 1) VA =
          qCast Poly2Q (((e + 1 : ℕ) : ℚ)⁻¹) *
            (σA * PowerSeries.coeff e (VA ^ 2) + ρA * PowerSeries.coeff e (PowerSeries.X * VA ^ 3)) := by
        linear_combination hmul
      have hmul_le : ∀ (f g : PowerSeries Poly2Q) (k : ℕ),
          (∀ i ≤ k, GammaHom i (PowerSeries.coeff i f)) →
          (∀ i ≤ k, GammaHom i (PowerSeries.coeff i g)) →
          GammaHom k (PowerSeries.coeff k (f * g)) := by
        intro f g k hf hg
        rw [coeff_mul_range]
        refine GammaHom_sum _ k _ fun i hi => ?_
        have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h := GammaHom_mul (hf i hle) (hg (k - i) (by omega))
        rwa [Nat.add_sub_of_le hle] at h
      have hVA2 : ∀ k ≤ e, GammaHom k (PowerSeries.coeff k (VA ^ 2)) := fun k hk => by
        rw [sq]
        exact hmul_le VA VA k (fun i hi => (ih i (by omega)).1) (fun i hi => (ih i (by omega)).1)
      have hVA3 : ∀ k ≤ e, GammaHom k (PowerSeries.coeff k (VA ^ 3)) := fun k hk => by
        rw [pow_succ']
        exact hmul_le VA (VA ^ 2) k (fun i hi => (ih i (by omega)).1)
          (fun i hi => hVA2 i (by omega))
      have hterm1 : GammaHom (e + 1) (σA * PowerSeries.coeff e (VA ^ 2)) := by
        have h := GammaHom_mul GammaHom_σA (hVA2 e le_rfl)
        rwa [Nat.add_comm] at h
      have hterm2 : GammaHom (e + 1) (ρA * PowerSeries.coeff e (PowerSeries.X * VA ^ 3)) := by
        cases e with
        | zero => simp [GammaHom_zero]
        | succ e' =>
          rw [coeff_X_mul]
          have h := GammaHom_mul GammaHom_ρA (hVA3 e' (by omega))
          rwa [show 2 + e' = e' + 1 + 1 by omega] at h
      have hGH : GammaHom (e + 1) (PowerSeries.coeff (e + 1) VA) := by
        rw [hVA_e]
        exact GammaHom_qCast_mul (by positivity) (GammaHom_add hterm1 hterm2)
      refine ⟨hGH, ?_⟩
      rw [hVA_e]
      have hcast : qCast Poly2Q (((e + 1 : ℕ) : ℚ)⁻¹) = Polynomial.C (Polynomial.C (((e + 1 : ℕ) : ℚ)⁻¹)) := rfl
      rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add]
      have hinv_pos : (0 : ℚ) < (((e + 1 : ℕ) : ℚ)⁻¹) := by positivity
      have hterm2_nn : 0 ≤ ((ρA * PowerSeries.coeff e (PowerSeries.X * VA ^ 3)).coeff 0).coeff (e + 1) :=
        hterm2.2 0 (e + 1)
      have hterm1_pos : 0 < ((σA * PowerSeries.coeff e (VA ^ 2)).coeff 0).coeff (e + 1) := by
        unfold σA
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        rw [sq, coeff_mul_range, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        have hnn : ∀ i ∈ Finset.range (e + 1),
            0 ≤ ((PowerSeries.coeff i VA * PowerSeries.coeff (e - i) VA).coeff 0).coeff e := by
          intro i hi
          have hle : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h := GammaHom_mul (ih i (by omega)).1 (ih (e - i) (by omega)).1
          exact h.2 0 e
        refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ e), ?_⟩
        rw [Nat.sub_zero, coeff_zero_VA, one_mul]
        exact (ih e (Nat.lt_succ_self e)).2
      nlinarith

private lemma CA_gamma_pos :
    (∀ n : ℕ, GammaHom n (PowerSeries.coeff n CA)) ∧
    (∀ k : ℕ, 2 ≤ k → 0 < ((PowerSeries.coeff k CA).coeff 1).coeff (k - 2)) := by
  have hVA : ∀ n, GammaHom n (PowerSeries.coeff n VA) := fun n => (VA_gamma_pos n).1
  have hVA2 : ∀ n, GammaHom n (PowerSeries.coeff n (VA ^ 2)) := GammaHom_pow_series hVA 2
  have hcoeff : ∀ k : ℕ, 2 ≤ k →
      PowerSeries.coeff k CA =
        qCast Poly2Q ((k : ℚ)⁻¹) * (ρA * PowerSeries.coeff (k - 2) (VA ^ 2)) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    unfold CA
    rw [coeff_succ_psInt, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul]
    rw [show m + 2 - 2 = m by omega]
  refine ⟨fun n => ?_, fun k hk => ?_⟩
  · match n with
    | 0 => rw [coeff_zero_CA]; exact GammaHom_zero 0
    | 1 =>
      unfold CA; rw [coeff_succ_psInt, mul_assoc, PowerSeries.coeff_C_mul]
      simp [GammaHom_zero]
    | m + 2 =>
      rw [hcoeff (m + 2) (by omega)]
      have h := GammaHom_mul GammaHom_ρA (hVA2 m)
      have hm : 2 + m = m + 2 := by omega
      rw [hm] at h
      exact GammaHom_qCast_mul (by positivity) h
  · rw [hcoeff k hk]
    have hcast : qCast Poly2Q ((k : ℚ)⁻¹) = Polynomial.C (Polynomial.C ((k : ℚ)⁻¹)) := rfl
    rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    unfold ρA
    rw [Polynomial.coeff_X_mul]
    have hinv_pos : (0 : ℚ) < (k : ℚ)⁻¹ := by positivity
    have hVA2_pos : 0 < ((PowerSeries.coeff (k - 2) (VA ^ 2)).coeff 0).coeff (k - 2) := by
      rw [sq, coeff_mul_range, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      have hnn : ∀ i ∈ Finset.range (k - 2 + 1),
          0 ≤ ((PowerSeries.coeff i VA * PowerSeries.coeff (k - 2 - i) VA).coeff 0).coeff (k - 2) := by
        intro i hi
        have hle : i ≤ k - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (GammaHom_mul (hVA i) (hVA (k - 2 - i))).2 0 (k - 2)
      refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
      rw [Nat.sub_zero, coeff_zero_VA, one_mul]
      exact (VA_gamma_pos (k - 2)).2
    exact mul_pos hinv_pos hVA2_pos

private lemma expCA_gamma_pos :
    (∀ n : ℕ, GammaHom n (PowerSeries.coeff n (psExp CA))) ∧
    (∀ k : ℕ, 2 ≤ k → 0 < ((PowerSeries.coeff k (psExp CA)).coeff 1).coeff (k - 2)) := by
  have hCA := CA_gamma_pos.1
  have hCApow := GammaHom_pow_series hCA
  refine ⟨fun n => ?_, fun k hk => ?_⟩
  · rw [coeff_psExp]
    refine GammaHom_sum _ n _ fun m _ => GammaHom_qCast_mul (by positivity) (hCApow m n)
  · rw [coeff_psExp, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hnn : ∀ m ∈ Finset.range (k + 1),
        0 ≤ ((qCast Poly2Q ((m.factorial : ℚ)⁻¹) * PowerSeries.coeff k (CA ^ m)).coeff 1).coeff (k - 2) := by
      intro m _
      exact (GammaHom_qCast_mul (by positivity) (hCApow m k)).2 1 (k - 2)
    refine Finset.sum_pos' hnn ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, qCast, map_one, one_mul]
    exact CA_gamma_pos.2 k hk

/-! ### 4. Exact Identification of `chernAtOne k d` -/

private lemma coeff_prod_X_add_C {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℚ) :
    ∀ ℓ : ℕ, ℓ ≤ s.card →
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff ℓ =
        ∑ I ∈ s.powersetCard (s.card - ℓ), ∏ i ∈ I, a i := by
  induction s using Finset.induction_on with
  | empty =>
    intro ℓ hℓ
    have h0 : ℓ = 0 := by simpa using hℓ
    subst h0; simp
  | @insert x s hxs ih =>
    intro ℓ hℓ
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      simp only [Polynomial.coeff_X_mul_zero, zero_add, Nat.sub_zero]
      have hci : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hxs
      rw [ih 0 (Nat.zero_le _), Nat.sub_zero, ← hci, Finset.powersetCard_self, Finset.powersetCard_self,
        Finset.sum_singleton, Finset.sum_singleton, Finset.prod_insert hxs]
    · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      rw [Polynomial.coeff_X_mul]
      have hcard_eq : s.card + 1 - (m + 1) = s.card - m := by omega
      rw [hcard_eq]
      by_cases hms : m + 1 ≤ s.card
      · rw [ih m (by omega), ih (m + 1) hms]
        -- Partition (insert x s).powersetCard (s.card - m) into x ∉ I and x ∈ I
        rw [← Finset.sum_filter_add_sum_filter_not ((insert x s).powersetCard (s.card - m)) (fun I => x ∉ I)]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hsub, hc⟩
            exact ⟨⟨hsub.trans (Finset.subset_insert x s), hc⟩, fun hxI => hxs (hsub hxI)⟩
          · rintro ⟨⟨hsub, hc⟩, hxI⟩
            exact ⟨fun y hy => (Finset.mem_insert.mp (hsub hy)).resolve_left (fun h => hxI (h ▸ hy)), hc⟩
        · rw [Finset.mul_sum]
          refine Finset.sum_bij (fun I _ => insert x I) ?_ ?_ ?_ ?_
          · intro I hI
            rw [Finset.mem_powersetCard] at hI
            have hxI : x ∉ I := fun h => hxs (hI.1 h)
            simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not]
            refine ⟨⟨Finset.insert_subset_insert x hI.1, ?_⟩, Finset.mem_insert_self x I⟩
            rw [Finset.card_insert_of_notMem hxI]; omega
          · intro I₁ hI₁ I₂ hI₂ heq
            rw [Finset.mem_powersetCard] at hI₁ hI₂
            have hx1 : x ∉ I₁ := fun h => hxs (hI₁.1 h)
            have hx2 : x ∉ I₂ := fun h => hxs (hI₂.1 h)
            have h1 := congrArg (fun T => T.erase x) heq
            simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
          · intro J hJ
            simp only [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hJ
            refine ⟨J.erase x, ?_, Finset.insert_erase hJ.2⟩
            rw [Finset.mem_powersetCard]
            refine ⟨fun y hy => (Finset.mem_insert.mp (hJ.1.1 (Finset.mem_of_mem_erase hy))).resolve_left
              (Finset.ne_of_mem_erase hy), ?_⟩
            rw [Finset.card_erase_of_mem hJ.2]; omega
          · intro I hI
            rw [Finset.mem_powersetCard] at hI
            rw [Finset.prod_insert (fun h => hxs (hI.1 h))]
      · have hℓ' : m + 1 ≤ s.card + 1 := by rwa [Finset.card_insert_of_notMem hxs] at hℓ
        have hm_eq : m = s.card := by omega
        subst hm_eq
        have hdeg : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i) : Polynomial ℚ)).natDegree ≤ s.card := by
          refine (Polynomial.natDegree_prod_le s (fun i => (Polynomial.X + Polynomial.C (a i) : Polynomial ℚ))).trans ?_
          calc ∑ i ∈ s, (Polynomial.X + Polynomial.C (a i) : Polynomial ℚ).natDegree
              ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => by
                have := Polynomial.natDegree_X_add_C (a i); omega
            _ = s.card := by simp
        have hcoeff_zero : (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff_zero, mul_zero, add_zero, ih s.card le_rfl, Nat.sub_self]
        simp

private lemma coeff_exp_CA_add_HA (k : ℕ) (s : Poly2Q) :
    PowerSeries.coeff k (psExp (CA + PowerSeries.C s * HA)) =
      PowerSeries.coeff k (psExp (-(PowerSeries.C σA * PowerSeries.X)) *
        psPowR QA (s + ((k + 1 : ℕ) : Poly2Q))) := by
  have hQ0 : PowerSeries.coeff 0 QA = 1 := coeff_zero_QA
  have hcomp_exp : psComp (psExp (-(PowerSeries.C σA * PowerSeries.X))) TA =
      psExp (-(PowerSeries.C σA * TA)) := by
    rw [psComp_psExp (by simp) coeff_zero_TA]
    congr 1
    have hneg : -(PowerSeries.C σA * PowerSeries.X) = PowerSeries.C (-σA) * PowerSeries.X := by
      rw [map_neg]; ring
    have hneg2 : -(PowerSeries.C σA * TA) = PowerSeries.C (-σA) * TA := by
      rw [map_neg]; ring
    rw [hneg, hneg2, psComp_mul _ _ coeff_zero_TA, psComp_C, psComp_X coeff_zero_TA]
  have hcomp_pow : psComp (psPowR QA s) TA = psExp (PowerSeries.C s * HA) := by
    rw [psComp_psPowR hQ0 coeff_zero_TA s]
    rfl
  have hlhs_eq : psExp (CA + PowerSeries.C s * HA) =
      psComp (psExp (-(PowerSeries.C σA * PowerSeries.X)) * psPowR QA s) TA * VA := by
    rw [psExp_add coeff_zero_CA (by simp [PowerSeries.coeff_C_mul, coeff_zero_HA]),
      psExp_CA_eq, psComp_mul _ _ coeff_zero_TA, hcomp_exp, hcomp_pow]
    ring
  rw [hlhs_eq]
  have hlag := lagrange_master (X_mul_psShift coeff_zero_phiA).symm QA_mul_shift
    coeff_zero_TA phiA_comp_TA k (psExp (-(PowerSeries.C σA * PowerSeries.X)) * psPowR QA s)
  dsimp only [VA]
  rw [hlag, mul_assoc, ← psPowR_natCast hQ0 (k + 1), ← psPowR_add]

private lemma chernAtOne_eval_eq (k d : ℕ) (hk : k ≤ d + 1) (x : ℚ) (hx : x ≠ 1) :
    ((OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)).eval x =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        (specX (PowerSeries.coeff k
          (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2)))).eval x := by
  let ev : Poly2Q →+* ℚ := (Polynomial.evalRingHom x).comp specX
  have hev_σ : ev σA = x + 1 := by simp [ev, specX_σA]
  have hev_ρ : ev ρA = x := by simp [ev, specX_ρA]
  set δ : ℚ := 1 - x
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hx.symm
  -- Identify PowerSeries.map ev phiA = C δ⁻¹ * psExp (-X) * (psExp (C δ * X) - 1)
  let phiX : PowerSeries ℚ := PowerSeries.map ev phiA
  let gδ : PowerSeries ℚ := psExp (PowerSeries.C δ * PowerSeries.X) - 1
  have hgδ0 : PowerSeries.coeff 0 gδ = 0 := by
    rw [show gδ = psExp (PowerSeries.C δ * PowerSeries.X) - 1 from rfl, map_sub, coeff_zero_psExp,
      PowerSeries.coeff_one, if_pos rfl, sub_self]
  have hgδ1 : PowerSeries.coeff 1 gδ = δ := by
    simp [gδ, psExp_C_mul_X, qCast]
  have hphiX_eq : phiX = PowerSeries.C δ⁻¹ * psExp (-PowerSeries.X) * gδ := by
    have hrhs_alt : PowerSeries.C δ⁻¹ * psExp (-PowerSeries.X) * gδ =
        PowerSeries.C δ⁻¹ * (psExp (PowerSeries.C (-x) * PowerSeries.X) -
          psExp (PowerSeries.C (-1 : ℚ) * PowerSeries.X)) := by
      have hnegX : (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.C (-1 : ℚ) * PowerSeries.X := by
        simp
      have hadd : PowerSeries.C (-1 : ℚ) * PowerSeries.X + PowerSeries.C δ * PowerSeries.X =
          PowerSeries.C (-x) * PowerSeries.X := by
        rw [← add_mul, ← map_add]; congr 2; dsimp [δ]; ring
      dsimp [gδ]
      rw [hnegX, mul_sub, mul_one, mul_assoc, ← psExp_add (by simp)
        (by simp), hadd]
      ring
    rw [hrhs_alt]
    apply ode2_unique (s := x + 1) (r := x)
    · rw [PowerSeries.coeff_map, coeff_zero_phiA, map_zero, PowerSeries.coeff_C_mul, map_sub,
        coeff_zero_psExp, coeff_zero_psExp, sub_self, mul_zero]
    · simp only [phiX, PowerSeries.coeff_map, coeff_one_phiA, map_one, PowerSeries.coeff_C_mul,
        map_sub, psExp_C_mul_X, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, qCast, one_mul]
      field_simp [hδ]; dsimp [δ]; ring
    · have h := congrArg (PowerSeries.map ev) phiA_ode
      simp only [map_add, map_mul, map_zero, map_psDeriv, PowerSeries.map_C, hev_σ, hev_ρ] at h
      simpa only [phiX, map_add, map_one] using h
    · have hd1 : psDeriv (psExp (PowerSeries.C (-x) * PowerSeries.X)) =
          PowerSeries.C (-x) * psExp (PowerSeries.C (-x) * PowerSeries.X) := by
        rw [psDeriv_psExp (by simp), psDeriv_C_mul, psDeriv_X, mul_one]
      have hd2 : psDeriv (psExp (PowerSeries.C (-1 : ℚ) * PowerSeries.X)) =
          PowerSeries.C (-1 : ℚ) * psExp (PowerSeries.C (-1 : ℚ) * PowerSeries.X) := by
        rw [psDeriv_psExp (by simp), psDeriv_C_mul, psDeriv_X, mul_one]
      simp only [psDeriv_C_mul, psDeriv_sub, hd1, hd2]
      have hC : PowerSeries.C (x + 1 : ℚ) = PowerSeries.C x + 1 := by rw [map_add, map_one]
      rw [hC, map_neg, map_neg, map_one]
      ring
  -- Identify PowerSeries.map ev QA = C δ * psExp X * Qδ
  let Qδ : PowerSeries ℚ := psInv (psShift gδ) δ⁻¹
  have hQδ_mul : Qδ * psShift gδ = 1 := psInv_mul (by simp [hgδ1, mul_inv_cancel₀ hδ])
  have hQA_eq : PowerSeries.map ev QA = PowerSeries.C δ * psExp PowerSeries.X * Qδ := by
    have hQX : PowerSeries.map ev QA * psShift phiX = 1 := by
      have := congrArg (PowerSeries.map ev) QA_mul_shift
      rwa [map_mul, map_one, map_psShift] at this
    have hprod : psShift phiX * (PowerSeries.C δ * psExp PowerSeries.X * Qδ) = 1 := by
      have hXmul : PowerSeries.X * (psShift phiX * (PowerSeries.C δ * psExp PowerSeries.X * Qδ)) =
          PowerSeries.X * 1 := by
        have h1 : PowerSeries.X * psShift phiX = phiX :=
          X_mul_psShift (by simp [phiX, PowerSeries.coeff_map, coeff_zero_phiA])
        have hexp1 : psExp (-PowerSeries.X : PowerSeries ℚ) * psExp PowerSeries.X = 1 := by
          rw [← psExp_add (by simp) (by simp), neg_add_cancel, psExp_zero]
        have hδ1 : (PowerSeries.C δ⁻¹ : PowerSeries ℚ) * PowerSeries.C δ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hδ, map_one]
        have hQg : gδ * Qδ = PowerSeries.X := by
          rw [← X_mul_psShift hgδ0, mul_assoc, mul_comm (psShift gδ) Qδ, hQδ_mul, mul_one]
        calc PowerSeries.X * (psShift phiX * (PowerSeries.C δ * psExp PowerSeries.X * Qδ))
            = (PowerSeries.X * psShift phiX) * (PowerSeries.C δ * psExp PowerSeries.X * Qδ) := by ring
          _ = (PowerSeries.C δ⁻¹ * PowerSeries.C δ) *
                (psExp (-PowerSeries.X) * psExp PowerSeries.X) * (gδ * Qδ) := by
                  rw [h1, hphiX_eq]; ring
          _ = PowerSeries.X * 1 := by rw [hδ1, hexp1, hQg]; ring
      ext n
      have hc := congrArg (PowerSeries.coeff (n + 1)) hXmul
      rw [coeff_X_mul, coeff_X_mul] at hc
      exact hc
    calc PowerSeries.map ev QA
        = PowerSeries.map ev QA * (psShift phiX * (PowerSeries.C δ * psExp PowerSeries.X * Qδ)) := by
            rw [hprod, mul_one]
      _ = (PowerSeries.map ev QA * psShift phiX) * (PowerSeries.C δ * psExp PowerSeries.X * Qδ) := by ring
      _ = PowerSeries.C δ * psExp PowerSeries.X * Qδ := by rw [hQX, one_mul]
  -- Apply lagrange_master to gδ and Tδ := C δ⁻¹ * psLog (1 + X)
  let Tδ : PowerSeries ℚ := PowerSeries.C δ⁻¹ * psLog (1 + PowerSeries.X)
  have hTδ0 : PowerSeries.coeff 0 Tδ = 0 := by simp [Tδ, PowerSeries.coeff_C_mul, coeff_zero_psLog]
  have hgδ_Tδ : psComp gδ Tδ = PowerSeries.X := by
    dsimp [gδ]
    have hsub : psExp (PowerSeries.C δ * PowerSeries.X) - 1 =
        psExp (PowerSeries.C δ * PowerSeries.X) + PowerSeries.C (-1 : ℚ) := by
      rw [map_neg, map_one]; ring
    rw [hsub, psComp_add, psComp_C, psComp_psExp (by simp) hTδ0,
      psComp_mul _ _ hTδ0, psComp_C, psComp_X hTδ0]
    dsimp [Tδ]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hδ, map_one, one_mul, psExp_psLog (by simp)]
    rw [map_neg, map_one]; ring
  set n : ℕ := d + 1
  set ℓ : ℕ := n - k
  have hℓk : ℓ + k = n := Nat.sub_add_cancel hk
  let fδ : PowerSeries ℚ := PowerSeries.X ^ ℓ * psExp (PowerSeries.C ((n : ℚ) - x) * PowerSeries.X)
  have hlag := lagrange_master (X_mul_psShift hgδ0).symm hQδ_mul hTδ0 hgδ_Tδ n fδ
  -- Simplify RHS of hlag
  have hrhs_lag : δ ^ (n + 1) * PowerSeries.coeff n (fδ * Qδ ^ (n + 1)) =
      (specX (PowerSeries.coeff k
        (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2)))).eval x := by
    have hmap_k : (specX (PowerSeries.coeff k
        (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2)))).eval x =
        PowerSeries.coeff k (psExp (-(PowerSeries.C (x + 1) * PowerSeries.X)) *
          (PowerSeries.map ev QA) ^ (n + 1)) := by
      change ev (PowerSeries.coeff k (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (n + 1))) = _
      rw [← PowerSeries.coeff_map]
      congr 1
      rw [map_mul, map_pow, map_psExp, map_neg, map_mul, PowerSeries.map_C, PowerSeries.map_X, hev_σ]
    rw [hmap_k, hQA_eq]
    have hexp_pow : (psExp (PowerSeries.X : PowerSeries ℚ)) ^ (n + 1) =
        psExp (PowerSeries.C ((n + 1 : ℕ) : ℚ) * PowerSeries.X) := by
      have h1 : psPowR (psExp PowerSeries.X) ((n + 1 : ℕ) : ℚ) = (psExp PowerSeries.X) ^ (n + 1) :=
        psPowR_natCast (coeff_zero_psExp _) (n + 1)
      rw [← h1]; unfold psPowR; rw [psLog_psExp (by simp)]
    have hcombine : psExp (-(PowerSeries.C (x + 1) * PowerSeries.X)) *
        (PowerSeries.C δ * psExp PowerSeries.X * Qδ) ^ (n + 1) =
        PowerSeries.C (δ ^ (n + 1)) * (psExp (PowerSeries.C ((n : ℚ) - x) * PowerSeries.X) * Qδ ^ (n + 1)) := by
      rw [mul_pow, mul_pow, ← map_pow, hexp_pow]
      have hneg1 : -(PowerSeries.C (x + 1) * PowerSeries.X : PowerSeries ℚ) =
          PowerSeries.C (-(x + 1)) * PowerSeries.X := by rw [map_neg]; ring
      have hadd : PowerSeries.C (-(x + 1)) * PowerSeries.X + PowerSeries.C ((n + 1 : ℕ) : ℚ) * PowerSeries.X =
          PowerSeries.C ((n : ℚ) - x) * PowerSeries.X := by
        rw [← add_mul, ← map_add]; congr 2; push_cast; ring
      calc psExp (-(PowerSeries.C (x + 1) * PowerSeries.X)) *
              (PowerSeries.C (δ ^ (n + 1)) * psExp (PowerSeries.C ((n + 1 : ℕ) : ℚ) * PowerSeries.X) * Qδ ^ (n + 1))
          = PowerSeries.C (δ ^ (n + 1)) *
              ((psExp (PowerSeries.C (-(x + 1)) * PowerSeries.X) *
                psExp (PowerSeries.C ((n + 1 : ℕ) : ℚ) * PowerSeries.X)) * Qδ ^ (n + 1)) := by
              rw [hneg1]; ring
        _ = PowerSeries.C (δ ^ (n + 1)) * (psExp (PowerSeries.C ((n : ℚ) - x) * PowerSeries.X) * Qδ ^ (n + 1)) := by
              rw [← psExp_add (by simp) (by simp), hadd]
    rw [hcombine, PowerSeries.coeff_C_mul]
    congr 1
    dsimp [fδ]
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    have hsub : n - ℓ = k := by omega
    rw [hsub]
  -- Simplify LHS of hlag
  set β : ℚ := (d : ℚ) * δ⁻¹
  have hlhs_lag : δ ^ (n + 1) * PowerSeries.coeff n (psComp fδ Tδ * psDeriv Tδ) =
      δ ^ k * PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ ℓ) := by
    have hcomp_f : psComp fδ Tδ =
        PowerSeries.C ((δ⁻¹) ^ ℓ) * (psLog (1 + PowerSeries.X)) ^ ℓ *
          psPowR (1 + PowerSeries.X) (((n : ℚ) - x) * δ⁻¹) := by
      dsimp [fδ]
      rw [psComp_mul _ _ hTδ0, psComp_pow _ hTδ0 ℓ, psComp_X hTδ0,
        psComp_psExp (by simp) hTδ0,
        psComp_mul _ _ hTδ0, psComp_C, psComp_X hTδ0]
      dsimp [Tδ]
      rw [mul_pow, ← map_pow]
      unfold psPowR
      rw [← mul_assoc (PowerSeries.C ((n : ℚ) - x)), ← map_mul]
    have hdT : psDeriv Tδ = PowerSeries.C δ⁻¹ * psPowR (1 + PowerSeries.X : PowerSeries ℚ) (-1 : ℚ) := by
      dsimp [Tδ]
      rw [psDeriv_C_mul, psDeriv_psLog, psDeriv_add, psDeriv_one, psDeriv_X, zero_add, one_mul]
      congr 1
      have h1 : (1 + PowerSeries.X : PowerSeries ℚ) * psPowR (1 + PowerSeries.X : PowerSeries ℚ) (-1 : ℚ) = 1 := by
        have h1' : (1 + PowerSeries.X : PowerSeries ℚ) = psPowR (1 + PowerSeries.X : PowerSeries ℚ) ((1 : ℕ) : ℚ) := by
          rw [psPowR_natCast (by simp), pow_one]
        conv_lhs => arg 1; rw [h1']
        rw [← psPowR_add]
        have hsum0 : ((1 : ℕ) : ℚ) + (-1 : ℚ) = ((0 : ℕ) : ℚ) := by norm_num
        rw [hsum0, psPowR_natCast (by simp), pow_zero]
      calc psInv (1 + PowerSeries.X : PowerSeries ℚ) 1
          = psInv (1 + PowerSeries.X : PowerSeries ℚ) 1 *
              ((1 + PowerSeries.X : PowerSeries ℚ) * psPowR (1 + PowerSeries.X : PowerSeries ℚ) (-1 : ℚ)) := by
              rw [h1, mul_one]
        _ = (psInv (1 + PowerSeries.X : PowerSeries ℚ) 1 * (1 + PowerSeries.X : PowerSeries ℚ)) *
              psPowR (1 + PowerSeries.X : PowerSeries ℚ) (-1 : ℚ) := by ring
        _ = psPowR (1 + PowerSeries.X : PowerSeries ℚ) (-1 : ℚ) := by
              rw [psInv_mul (by simp), one_mul]
    have hβ_eq : ((n : ℚ) - x) * δ⁻¹ + (-1 : ℚ) = β := by
      dsimp [β, n, δ]; push_cast; field_simp [hδ]; ring
    rw [hcomp_f, hdT]
    have hprod : PowerSeries.C ((δ⁻¹) ^ ℓ) * (psLog (1 + PowerSeries.X)) ^ ℓ *
          psPowR (1 + PowerSeries.X) (((n : ℚ) - x) * δ⁻¹) *
          (PowerSeries.C δ⁻¹ * psPowR (1 + PowerSeries.X) (-1)) =
        PowerSeries.C ((δ⁻¹) ^ (ℓ + 1)) *
          (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ ℓ) := by
      rw [← hβ_eq, psPowR_add, pow_succ, map_mul]
      ring
    rw [hprod, PowerSeries.coeff_C_mul, ← mul_assoc]
    congr 1
    have hpow_n : n + 1 = k + (ℓ + 1) := by omega
    rw [hpow_n, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hδ), mul_one]
  -- Evaluate coeff n (psPowR (1 + X) β * (psLog (1 + X))^ℓ) via Polynomial ℚ expansion of (1 + X)^(β + Y)
  have hlog_id : ((n.factorial : ℚ) / (ℓ.factorial : ℚ)) *
      PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ ℓ) =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, (β - (i.val : ℚ)) := by
    -- Compare coeff ℓ of [u^n] (1 + u)^(C β + Y) in Polynomial ℚ
    have hpoly_eq : PowerSeries.coeff n
        (psPowR (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) (Polynomial.C β + Polynomial.X)) =
        Polynomial.C ((n.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (β - (i : ℚ))) := by
      rw [psPowR_one_add_X]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by simp [sub_eq_add_neg]; ring
    have hpoly_eq2 : PowerSeries.coeff n
        (psPowR (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) (Polynomial.C β + Polynomial.X)) =
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C ((m.factorial : ℚ)⁻¹ *
            PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ m)) *
            Polynomial.X ^ m := by
      rw [psPowR_add]
      have h1 : psPowR (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) (Polynomial.C β) =
          PowerSeries.map Polynomial.C (psPowR (1 + PowerSeries.X) β) := by
        rw [map_psPowR, map_add, map_one, PowerSeries.map_X]
      have h2 : psPowR (1 + PowerSeries.X : PowerSeries (Polynomial ℚ)) Polynomial.X =
          psExp (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (psLog (1 + PowerSeries.X))) := by
        unfold psPowR; rw [map_psLog, map_add, map_one, PowerSeries.map_X]
      rw [h1, h2, coeff_mul_range]
      have hexp_split : ∀ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (PowerSeries.map Polynomial.C (psPowR (1 + PowerSeries.X) β)) *
            PowerSeries.coeff (n - j)
              (psExp (PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (psLog (1 + PowerSeries.X)))) =
          ∑ m ∈ Finset.range (n + 1),
            Polynomial.C ((m.factorial : ℚ)⁻¹ *
              (PowerSeries.coeff j (psPowR (1 + PowerSeries.X) β) *
                PowerSeries.coeff (n - j) ((psLog (1 + PowerSeries.X)) ^ m))) *
              Polynomial.X ^ m := by
        intro j hj
        rw [coeff_psExp]
        have hsub : ∑ m ∈ Finset.range (n - j + 1),
            qCast (Polynomial ℚ) ((m.factorial : ℚ)⁻¹) *
              PowerSeries.coeff (n - j)
                ((PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (psLog (1 + PowerSeries.X))) ^ m) =
            ∑ m ∈ Finset.range (n + 1),
              qCast (Polynomial ℚ) ((m.factorial : ℚ)⁻¹) *
                PowerSeries.coeff (n - j)
                  ((PowerSeries.C Polynomial.X * PowerSeries.map Polynomial.C (psLog (1 + PowerSeries.X))) ^ m) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_
          rw [Finset.mem_range] at hm hnot
          have h0 : PowerSeries.coeff 0 (PowerSeries.C Polynomial.X *
              PowerSeries.map Polynomial.C (psLog (1 + PowerSeries.X : PowerSeries ℚ))) = 0 := by
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, coeff_zero_psLog, map_zero, mul_zero]
          rw [coeff_pow_eq_zero_of_lt h0 m (n - j) (by omega), mul_zero]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, ← map_pow, PowerSeries.coeff_map, PowerSeries.coeff_map]
        have hqc : qCast (Polynomial ℚ) ((m.factorial : ℚ)⁻¹) = Polynomial.C ((m.factorial : ℚ)⁻¹) := rfl
        rw [hqc, map_mul, map_mul]
        ring
      rw [Finset.sum_congr rfl hexp_split, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← coeff_mul_range]
    have hcoeff_ℓ := congrArg (fun P : Polynomial ℚ => P.coeff ℓ) (hpoly_eq2.symm.trans hpoly_eq)
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ] at hcoeff_ℓ
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff_ℓ
      rw [coeff_prod_X_add_C (Finset.range n) (fun i => β - (i : ℚ)) ℓ (by simp; omega)] at hcoeff_ℓ
      rw [Finset.card_range, show n - ℓ = k by omega] at hcoeff_ℓ
      have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfac_ℓ : (ℓ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
      have hsum_fin : ∑ I ∈ (Finset.range n).powersetCard k, ∏ i ∈ I, (β - (i : ℚ)) =
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, (β - (i.val : ℚ)) := by
        have hmap : (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n := by
          ext m; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩
        rw [← hmap, Finset.powersetCard_map]
        simp [Finset.prod_map]
      rw [← hsum_fin]
      calc (n.factorial : ℚ) / (ℓ.factorial : ℚ) *
              PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ ℓ)
          = (n.factorial : ℚ) * ((ℓ.factorial : ℚ)⁻¹ *
              PowerSeries.coeff n (psPowR (1 + PowerSeries.X) β * (psLog (1 + PowerSeries.X)) ^ ℓ)) := by
              field_simp [hfac_ℓ]
        _ = (n.factorial : ℚ) * ((n.factorial : ℚ)⁻¹ *
              ∑ I ∈ (Finset.range n).powersetCard k, ∏ i ∈ I, (β - (i : ℚ))) := by rw [hcoeff_ℓ]
        _ = ∑ I ∈ (Finset.range n).powersetCard k, ∏ i ∈ I, (β - (i : ℚ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hfac_n, one_mul]
    · intro m _ hmℓ; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hmℓ)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  -- Falling factorial = n! / ℓ!
  have hfall : (Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) =
      (n.factorial : ℚ) / (ℓ.factorial : ℚ) := by
    have hfac_ℓ : (ℓ.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    rw [eq_div_iff hfac_ℓ]
    have hnat : (Finset.range k).prod (fun i => n - i) * ℓ.factorial = n.factorial := by
      have hind : ∀ r : ℕ, r ≤ n → (Finset.range r).prod (fun i => n - i) * (n - r).factorial = n.factorial := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [Finset.prod_range_succ, mul_assoc]
          have hsub : n - r = (n - (r + 1)) + 1 := by omega
          have hfac_eq : (n - r) * (n - (r + 1)).factorial = (n - r).factorial := by
            conv_rhs => rw [hsub, Nat.factorial_succ]
            rw [← hsub]
          rw [hfac_eq]
          exact ih (by omega)
      exact hind k hk
    have hcast : (Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) =
        ((Finset.range k).prod (fun i => n - i) : ℕ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hle : i ≤ n := by rw [Finset.mem_range] at hi; omega
      rw [Nat.cast_sub hle]; dsimp [n]; push_cast; ring
    rw [hcast, ← Nat.cast_mul, hnat]
  -- Assemble the full identity at x!
  have hcomb : ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
      (specX (PowerSeries.coeff k
        (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2)))).eval x =
      δ ^ k * ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, (β - (i.val : ℚ)) := by
    rw [← hrhs_lag, ← hlag, hlhs_lag, hfall, ← hlog_id]
    ring
  rw [hcomb, Finset.mul_sum]
  -- Compare with chernAtOne k d evaluated at x via Fin.rev reindexing
  unfold OMA.S_arxiv_2611_24563.chernAtOne
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_bij (fun I _ => I.map ⟨Fin.rev, Fin.rev_injective⟩) ?_ ?_ ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by simp [hI.2]⟩
  · intro I₁ _ I₂ _ heq
    ext a
    have h1 := congrArg (fun S => Fin.rev a ∈ S) heq
    simpa [Finset.mem_map, Fin.rev_injective.eq_iff] using h1
  · intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    refine ⟨J.map ⟨Fin.rev, Fin.rev_injective⟩, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, by simp [hJ.2]⟩
    · ext a; simp [Finset.mem_map]
  · intro I hI
    rw [Finset.mem_powersetCard] at hI
    rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_map, ← hI.2,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_natCast,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_natCast,
      Function.Embedding.coeFn_mk, Fin.val_rev, eq_intCast, Int.cast_natCast]
    have hle : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
    dsimp [β, δ, n]
    rw [Nat.succ_sub_succ_eq_sub, Nat.cast_sub hle]
    field_simp [hδ]; ring

private lemma chernAtOne_poly_eq (k d : ℕ) (hk : k ≤ d + 1) :
    (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) =
      Polynomial.C ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        specX (PowerSeries.coeff k
          (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2))) := by
  set P := (OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ) -
      Polynomial.C ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        specX (PowerSeries.coeff k
          (psExp (-(PowerSeries.C σA * PowerSeries.X)) * QA ^ (d + 2)))
  suffices hP : P = 0 from sub_eq_zero.mp hP
  by_contra hne
  have hinf : Set.Infinite {x : ℚ | P.eval x = 0} := by
    refine ((Set.infinite_univ (α := ℚ)).sdiff (Set.finite_singleton (1 : ℚ))).mono ?_
    intro x hx
    have hx1 : x ≠ 1 := by simpa using hx.2
    dsimp [P]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      chernAtOne_eval_eq k d hk x hx1, sub_self]
  have hfin : {x : ℚ | P.eval x = 0}.Finite := by
    have : {x : ℚ | P.eval x = 0} = (P.roots.toFinset : Set ℚ) := by
      ext x; simp [Polynomial.mem_roots hne]
    rw [this]; exact Finset.finite_toSet _
  exact hinf hfin

/-! ### 5. Generalized Bernoulli Polynomial `B_n^{(n)}`, Real-Rootedness, and `H_n` γ-Positivity -/

private def gExp1 : PowerSeries ℝ := psExp PowerSeries.X - 1
private def QExp1 : PowerSeries ℝ := psInv (psShift gExp1) 1

private lemma coeff_zero_gExp1 : PowerSeries.coeff 0 gExp1 = 0 := by
  rw [show gExp1 = psExp PowerSeries.X - 1 from rfl, map_sub, coeff_zero_psExp,
    PowerSeries.coeff_one, if_pos rfl, sub_self]

private lemma coeff_one_gExp1 : PowerSeries.coeff 1 gExp1 = 1 := by
  have h1 : PowerSeries.coeff 1 (psExp (PowerSeries.X : PowerSeries ℝ)) = 1 := by
    have := psExp_C_mul_X (1 : ℝ) 1
    simp [qCast] at this
    exact this
  simp [gExp1, h1]

private lemma QExp1_mul_shift : QExp1 * psShift gExp1 = 1 :=
  psInv_mul (by simp [coeff_one_gExp1])

private lemma coeff_zero_QExp1 : PowerSeries.coeff 0 QExp1 = 1 :=
  coeff_zero_psInv _ _

private def bernoulliPoly (n m : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.factorial : ℝ) * ((j.factorial : ℝ)⁻¹) *
      PowerSeries.coeff (n - j) (QExp1 ^ m)) * Polynomial.X ^ j

private lemma bernoulliPoly_eval (n m : ℕ) (w : ℝ) :
    (bernoulliPoly n m).eval w =
      (n.factorial : ℝ) * PowerSeries.coeff n (QExp1 ^ m * psExp (PowerSeries.C w * PowerSeries.X)) := by
  unfold bernoulliPoly
  rw [Polynomial.eval_finsetSum, coeff_mul_range, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (n - j) = j := by omega
    rw [hsub, psExp_C_mul_X]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      qCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    ring

private lemma bernoulliPoly_monic (n : ℕ) :
    (bernoulliPoly n n).natDegree = n ∧ (bernoulliPoly n n).Monic := by
  have hdeg_le : (bernoulliPoly n n).natDegree ≤ n := by
    unfold bernoulliPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hjle
  have hcoeff_n : (bernoulliPoly n n).coeff n = 1 := by
    unfold bernoulliPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Nat.sub_self]
      have h0 : PowerSeries.coeff 0 (QExp1 ^ n) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
          coeff_zero_QExp1, one_pow]
      rw [h0, mul_one, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    · intro j _ hjn; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hjn)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hdeg_eq : (bernoulliPoly n n).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; norm_num))
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_n]

private lemma bernoulliPoly_succ_eval (n : ℕ) (w : ℝ) :
    (bernoulliPoly n (n + 1)).eval w = ∏ i ∈ Finset.Icc 1 n, (w - (i : ℝ)) := by
  rw [bernoulliPoly_eval]
  let T1 : PowerSeries ℝ := psLog (1 + PowerSeries.X)
  have hT1_0 : PowerSeries.coeff 0 T1 = 0 := coeff_zero_psLog _
  have hgT1 : psComp gExp1 T1 = PowerSeries.X := by
    dsimp [gExp1, T1]
    have hsub : psExp (PowerSeries.X : PowerSeries ℝ) - 1 =
        psExp PowerSeries.X + PowerSeries.C (-1 : ℝ) := by rw [map_neg, map_one]; ring
    rw [hsub, psComp_add, psComp_C, psComp_psExp (by simp) hT1_0, psComp_X hT1_0,
      psExp_psLog (by simp), map_neg, map_one]
    ring
  have hlag := lagrange_master (X_mul_psShift coeff_zero_gExp1).symm QExp1_mul_shift hT1_0 hgT1 n
    (psExp (PowerSeries.C w * PowerSeries.X))
  rw [mul_comm (QExp1 ^ (n + 1)), ← hlag]
  have hcomp_exp : psComp (psExp (PowerSeries.C w * PowerSeries.X)) T1 =
      psPowR (1 + PowerSeries.X) w := by
    rw [psComp_psExp (by simp) hT1_0, psComp_mul _ _ hT1_0,
      psComp_C, psComp_X hT1_0]
    rfl
  have hdT1 : psDeriv T1 = psPowR (1 + PowerSeries.X : PowerSeries ℝ) (-1 : ℝ) := by
    dsimp [T1]
    rw [psDeriv_psLog, psDeriv_add, psDeriv_one, psDeriv_X, zero_add, one_mul]
    have h1 : (1 + PowerSeries.X : PowerSeries ℝ) * psPowR (1 + PowerSeries.X : PowerSeries ℝ) (-1 : ℝ) = 1 := by
      have h1' : (1 + PowerSeries.X : PowerSeries ℝ) = psPowR (1 + PowerSeries.X : PowerSeries ℝ) ((1 : ℕ) : ℝ) := by
        rw [psPowR_natCast (by simp), pow_one]
      conv_lhs => arg 1; rw [h1']
      rw [← psPowR_add]
      have hsum0 : ((1 : ℕ) : ℝ) + (-1 : ℝ) = ((0 : ℕ) : ℝ) := by norm_num
      rw [hsum0, psPowR_natCast (by simp), pow_zero]
    calc psInv (1 + PowerSeries.X : PowerSeries ℝ) 1
        = psInv (1 + PowerSeries.X : PowerSeries ℝ) 1 *
            ((1 + PowerSeries.X : PowerSeries ℝ) * psPowR (1 + PowerSeries.X : PowerSeries ℝ) (-1 : ℝ)) := by
            rw [h1, mul_one]
      _ = (psInv (1 + PowerSeries.X : PowerSeries ℝ) 1 * (1 + PowerSeries.X : PowerSeries ℝ)) *
            psPowR (1 + PowerSeries.X : PowerSeries ℝ) (-1 : ℝ) := by ring
      _ = psPowR (1 + PowerSeries.X : PowerSeries ℝ) (-1 : ℝ) := by rw [psInv_mul (by simp), one_mul]
  rw [hcomp_exp, hdT1, ← psPowR_add, psPowR_one_add_X]
  simp only [qCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; push_cast; ring

private lemma bernoulliPoly_eq_integral (n : ℕ) (w : ℝ) :
    (bernoulliPoly n n).eval w = ∫ u in (0 : ℝ)..1, ∏ i ∈ Finset.Icc 1 n, (w + u - (i : ℝ)) := by
  have hexpand : ∀ u : ℝ,
      ∏ i ∈ Finset.Icc 1 n, (w + u - (i : ℝ)) =
        ∑ j ∈ Finset.range (n + 1),
          ((n.factorial : ℝ) * ((j.factorial : ℝ)⁻¹) *
            PowerSeries.coeff (n - j) (QExp1 ^ (n + 1) * psExp (PowerSeries.C w * PowerSeries.X))) *
            u ^ j := by
    intro u
    rw [← bernoulliPoly_succ_eval n (w + u), bernoulliPoly_eval]
    have hsplit : psExp (PowerSeries.C (w + u) * PowerSeries.X) =
        psExp (PowerSeries.C w * PowerSeries.X) * psExp (PowerSeries.C u * PowerSeries.X) := by
      rw [map_add, add_mul, psExp_add (by simp) (by simp)]
    rw [hsplit, ← mul_assoc, coeff_mul_range, Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hsub : n - (n - i) = i := by omega
      rw [hsub, psExp_C_mul_X]
      simp only [qCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow]
    have hshift_coeff : ∀ j : ℕ, PowerSeries.coeff j (psShift gExp1) = (((j + 1).factorial : ℕ) : ℝ)⁻¹ := by
      intro j
      rw [coeff_psShift]
      dsimp [gExp1]
      rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j), sub_zero]
      have h1 := psExp_C_mul_X (1 : ℝ) (j + 1)
      simp only [map_one, one_mul, one_pow, mul_one, qCast, eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at h1
      exact h1
    rw [bernoulliPoly_eval]
    have hmul_Q : QExp1 ^ n * psExp (PowerSeries.C w * PowerSeries.X) =
        psShift gExp1 * (QExp1 ^ (n + 1) * psExp (PowerSeries.C w * PowerSeries.X)) := by
      calc QExp1 ^ n * psExp (PowerSeries.C w * PowerSeries.X)
          = (QExp1 * psShift gExp1) * (QExp1 ^ n * psExp (PowerSeries.C w * PowerSeries.X)) := by
              rw [QExp1_mul_shift, one_mul]
        _ = psShift gExp1 * (QExp1 ^ (n + 1) * psExp (PowerSeries.C w * PowerSeries.X)) := by
              rw [pow_succ]; ring
    rw [hmul_Q, coeff_mul_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hshift_coeff j, one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ]
    push_cast
    rw [mul_inv]
    ring
  · intro j _
    exact (continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1

private lemma bernoulliPoly_sign_at_int {n m : ℕ} (_hn : 1 ≤ n) (hm : m ≤ n) :
    0 < (-1 : ℝ) ^ (n - m) * (bernoulliPoly n n).eval (m : ℝ) := by
  rw [bernoulliPoly_eq_integral, ← intervalIntegral.integral_const_mul]
  have hrew : ∀ u : ℝ,
      (-1 : ℝ) ^ (n - m) * ∏ i ∈ Finset.Icc 1 n, ((m : ℝ) + u - (i : ℝ)) =
        (∏ i ∈ Finset.Icc 1 m, ((m : ℝ) + u - (i : ℝ))) *
          (∏ i ∈ Finset.Icc (m + 1) n, ((i : ℝ) - (m : ℝ) - u)) := by
    intro u
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 m ∪ Finset.Icc (m + 1) n = Finset.Icc 1 n := by
      ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.prod_union hdisj]
    have hcard : (Finset.Icc (m + 1) n).card = n - m := by
      rw [Nat.card_Icc]; omega
    have hneg : (-1 : ℝ) ^ (n - m) * ∏ i ∈ Finset.Icc (m + 1) n, ((m : ℝ) + u - (i : ℝ)) =
        ∏ i ∈ Finset.Icc (m + 1) n, ((i : ℝ) - (m : ℝ) - u) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    calc (-1 : ℝ) ^ (n - m) * ((∏ i ∈ Finset.Icc 1 m, ((m : ℝ) + u - (i : ℝ))) *
            (∏ i ∈ Finset.Icc (m + 1) n, ((m : ℝ) + u - (i : ℝ))))
        = (∏ i ∈ Finset.Icc 1 m, ((m : ℝ) + u - (i : ℝ))) *
            ((-1 : ℝ) ^ (n - m) * ∏ i ∈ Finset.Icc (m + 1) n, ((m : ℝ) + u - (i : ℝ))) := by ring
      _ = (∏ i ∈ Finset.Icc 1 m, ((m : ℝ) + u - (i : ℝ))) *
            (∏ i ∈ Finset.Icc (m + 1) n, ((i : ℝ) - (m : ℝ) - u)) := by rw [hneg]
  simp_rw [hrew]
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) ?_ ?_ ?_
  · apply Continuous.continuousOn
    refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) (continuous_finsetProd _ fun i _ => ?_)
    · exact (continuous_const.add continuous_id).sub continuous_const
    · exact continuous_const.sub continuous_id
  · intro u hu
    refine mul_nonneg (Finset.prod_nonneg fun i hi => ?_) (Finset.prod_nonneg fun i hi => ?_)
    · rw [Finset.mem_Icc] at hi
      have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi.2
      linarith [hu.1]
    · rw [Finset.mem_Icc] at hi
      have : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi.1
      linarith [hu.2]
  · refine ⟨1 / 2, by norm_num, mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)⟩
    · rw [Finset.mem_Icc] at hi
      have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi.2
      linarith
    · rw [Finset.mem_Icc] at hi
      have : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi.1
      linarith

private lemma bernoulliPoly_symm (n : ℕ) (w : ℝ) :
    (bernoulliPoly n n).eval ((n : ℝ) - w) = (-1 : ℝ) ^ n * (bernoulliPoly n n).eval w := by
  rw [bernoulliPoly_eq_integral, bernoulliPoly_eq_integral, ← intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => ∏ i ∈ Finset.Icc 1 n, ((n : ℝ) - w + u - (i : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  congr 1; ext u
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  have hpow : (-1 : ℝ) ^ n = ∏ _x ∈ Finset.Icc 1 n, (-1 : ℝ) := by rw [Finset.prod_const, hcard]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨n + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi
    have hcast : ((n + 1 - i : ℕ) : ℝ) = (n : ℝ) + 1 - (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; ring

private lemma bernoulliPoly_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : Fin n → ℝ,
      (∀ i : Fin n, (i.val : ℝ) < r i ∧ r i < (i.val : ℝ) + 1) ∧
      (bernoulliPoly n n = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) ∧
      (∀ i : Fin n, r i + r (Fin.rev i) = (n : ℝ)) := by
  have hex : ∀ i : Fin n, ∃ ρ ∈ Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1),
      (bernoulliPoly n n).eval ρ = 0 := by
    intro i
    have hs1 := bernoulliPoly_sign_at_int hn (m := i.val) (by omega)
    have hs2 := bernoulliPoly_sign_at_int hn (m := i.val + 1) (by omega)
    have hcont : ContinuousOn (fun x => (bernoulliPoly n n).eval x)
        (Set.Icc (i.val : ℝ) ((i.val : ℝ) + 1)) :=
      (bernoulliPoly n n).continuous.continuousOn
    have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
    rw [hsub, pow_succ] at hs1
    by_cases hev : Even (n - (i.val + 1))
    · have hp1 : (-1 : ℝ) ^ (n - (i.val + 1)) = 1 := hev.neg_one_pow
      rw [hp1] at hs1 hs2
      have hlt : (bernoulliPoly n n).eval (i.val : ℝ) < 0 := by linarith
      have hgt : 0 < (bernoulliPoly n n).eval ((i.val : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hs2
      exact intermediate_value_Ioo (by linarith) hcont ⟨hlt, hgt⟩
    · have hp1 : (-1 : ℝ) ^ (n - (i.val + 1)) = -1 := (Nat.not_even_iff_odd.mp hev).neg_one_pow
      rw [hp1] at hs1 hs2
      have hgt : 0 < (bernoulliPoly n n).eval (i.val : ℝ) := by linarith
      have hlt : (bernoulliPoly n n).eval ((i.val : ℝ) + 1) < 0 := by
        have : 0 < -((bernoulliPoly n n).eval ((i.val + 1 : ℕ) : ℝ)) := by linarith
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hfa : (-fun x => (bernoulliPoly n n).eval x) (i.val : ℝ) < 0 := by dsimp; linarith
      have hfb : 0 < (-fun x => (bernoulliPoly n n).eval x) ((i.val : ℝ) + 1) := by dsimp; linarith
      obtain ⟨ρ, hρ, h0⟩ := intermediate_value_Ioo (by linarith) hcont.neg ⟨hfa, hfb⟩
      exact ⟨ρ, hρ, by dsimp at h0; linarith⟩
  choose r hr_oo hr_root using hex
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
      linarith [(hr_oo i).2, (hr_oo j).1]
    · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
      linarith [(hr_oo j).2, (hr_oo i).1]
  -- Factor bernoulliPoly n n = ∏ i, (X - C (r i))
  set P : Polynomial ℝ := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hP_dvd : P ∣ bernoulliPoly n n := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hr_root i))
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hr_inj h))))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hB_mon := bernoulliPoly_monic n
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ
    have := hB_mon.2; rw [hQ] at this; exact absurd this (by simp)
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hP_monic.ne_zero hQ_ne
    rw [← hQ, hB_mon.1, hP_deg] at hdeg
    omega
  have hQ_lead : Q.leadingCoeff = 1 := by
    have hlc : (P * Q).leadingCoeff = P.leadingCoeff * Q.leadingCoeff := Polynomial.leadingCoeff_mul P Q
    rw [← hQ, hB_mon.2, hP_monic, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg]
    have : Q.coeff 0 = 1 := by rw [← hQ_deg]; exact hQ_lead
    rw [this, map_one]
  have hfac : bernoulliPoly n n = P := by rw [hQ, hQ_one, mul_one]
  refine ⟨r, hr_oo, hfac, ?_⟩
  intro i
  have hsym := bernoulliPoly_symm n (r i)
  rw [hr_root i, mul_zero, hfac, Polynomial.eval_prod] at hsym
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hsym
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  have h1 : (j.val : ℝ) < (n : ℝ) - r i := hj ▸ (hr_oo j).1
  have h2 : (n : ℝ) - r i < (j.val : ℝ) + 1 := hj ▸ (hr_oo j).2
  have h3 : (n : ℝ) - (i.val : ℝ) - 1 < (n : ℝ) - r i := by linarith [(hr_oo i).2]
  have h4 : (n : ℝ) - r i < (n : ℝ) - (i.val : ℝ) := by linarith [(hr_oo i).1]
  have hlt1 : j.val < n - i.val := by
    have : (j.val : ℝ) < ((n - i.val : ℕ) : ℝ) := by rw [Nat.cast_sub i.isLt.le]; linarith
    exact_mod_cast this
  have hlt2 : n - 1 - i.val < j.val + 1 := by
    have : ((n - 1 - i.val : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; linarith
    exact_mod_cast this
  have hj_eq : j = Fin.rev i := Fin.ext (by rw [Fin.val_rev]; omega)
  rw [← hj_eq]
  linarith

private lemma HA_coeff_eq_QA_pow {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℕ) : Poly2Q) * PowerSeries.coeff n HA = PowerSeries.coeff n (QA ^ n) := by
  have hdHA : psDeriv HA = psComp (psDeriv QA * psInv QA 1) TA * VA := by
    unfold HA VA
    rw [psDeriv_psLog, psDeriv_psComp QA coeff_zero_TA]
    have hinv : psInv (psComp QA TA) 1 = psComp (psInv QA 1) TA := by
      have h1 : psComp QA TA * psComp (psInv QA 1) TA = 1 := by
        rw [← psComp_mul _ _ coeff_zero_TA, mul_psInv (by rw [coeff_zero_QA, mul_one]),
          ← map_one PowerSeries.C, psComp_C, map_one]
      calc psInv (psComp QA TA) 1
          = psInv (psComp QA TA) 1 * (psComp QA TA * psComp (psInv QA 1) TA) := by rw [h1, mul_one]
        _ = (psInv (psComp QA TA) 1 * psComp QA TA) * psComp (psInv QA 1) TA := by ring
        _ = psComp (psInv QA 1) TA := by
              rw [psInv_mul (by rw [coeff_zero_psComp, coeff_zero_QA, mul_one]), one_mul]
    rw [hinv, psComp_mul _ _ coeff_zero_TA]; ring
  have hlag := lagrange_master (X_mul_psShift coeff_zero_phiA).symm QA_mul_shift
    coeff_zero_TA phiA_comp_TA (n - 1) (psDeriv QA * psInv QA 1)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1] at hlag
  have h1 := congrArg (PowerSeries.coeff (n - 1)) hdHA
  dsimp only [VA] at h1
  rw [coeff_psDeriv, hn1, hlag] at h1
  rw [h1]
  have hQinv : psInv QA 1 * QA ^ n = QA ^ (n - 1) := by
    conv_lhs => rw [← hn1, pow_succ']
    rw [← mul_assoc, psInv_mul (by rw [coeff_zero_QA, mul_one]), one_mul]
  rw [mul_assoc, hQinv]
  have hdp := congrArg (PowerSeries.coeff (n - 1)) (psDeriv_pow QA (n - 1))
  rw [coeff_psDeriv, hn1, mul_assoc, PowerSeries.coeff_C_mul] at hdp
  have hmul := congrArg (qCast Poly2Q ((n : ℚ)⁻¹) * ·) hdp
  simp only [← mul_assoc, qCast_inv_mul_natCast n (by omega), one_mul] at hmul
  rw [mul_comm (psDeriv QA) (QA ^ (n - 1)), ← hmul]

private def GammaHomR (k : ℕ) (P : Poly2R) : Prop :=
  (∀ p q : ℕ, (P.coeff p).coeff q ≠ 0 → 2 * p + q = k) ∧
  (∀ p q : ℕ, 0 ≤ (P.coeff p).coeff q)

private lemma GammaHomR_one : GammaHomR 0 1 := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · by_cases hp : p = 0
    · subst hp; simp only [Polynomial.coeff_one_zero] at h
      by_cases hq : q = 0
      · omega
      · simp [Polynomial.coeff_one, hq] at h
    · simp [Polynomial.coeff_one, hp] at h
  · by_cases hp : p = 0
    · subst hp; rw [Polynomial.coeff_one_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp [Polynomial.coeff_one, hp]

private lemma GammaHomR_mul {k₁ k₂ : ℕ} {P₁ P₂ : Poly2R}
    (h1 : GammaHomR k₁ P₁) (h2 : GammaHomR k₂ P₂) :
    GammaHomR (k₁ + k₂) (P₁ * P₂) := by
  refine ⟨fun p q h => ?_, fun p q => ?_⟩
  · rw [poly_coeff_mul_range, Polynomial.finsetSum_coeff] at h
    obtain ⟨p₁, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp_le : p₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [poly_coeff_mul_range] at hne
    obtain ⟨q₁, hq, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hq_le : q₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have e1 := h1.1 p₁ q₁ (left_ne_zero_of_mul hne')
    have e2 := h2.1 (p - p₁) (q - q₁) (right_ne_zero_of_mul hne')
    omega
  · rw [poly_coeff_mul_range, Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun p₁ _ => ?_
    rw [poly_coeff_mul_range]
    exact Finset.sum_nonneg fun q₁ _ => mul_nonneg (h1.2 p₁ q₁) (h2.2 (p - p₁) (q - q₁))

private lemma HA_gamma_pos {n : ℕ} (hn : 1 ≤ n) :
    GammaHom n (PowerSeries.coeff n HA) ∧
      0 < ((PowerSeries.coeff n HA).coeff 0).coeff n := by
  obtain ⟨r, hr_oo, hB_fac, hr_sym⟩ := bernoulliPoly_roots hn
  -- Construct the explicit Poly2R polynomial Pn by pairing i with Fin.rev i
  let r' (i : ℕ) : ℝ := if hi : i < n then r ⟨i, hi⟩ else 0
  have hr'_eq : ∀ (i : ℕ) (hi : i < n), r' i = r ⟨i, hi⟩ := fun i hi => dif_pos hi
  let pairPoly (a b : ℝ) : Poly2R :=
    Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) + Polynomial.C (Polynomial.C b) * Polynomial.X ^ 1
  let midPoly : Poly2R :=
    if Odd n then Polynomial.C (Polynomial.C ((n : ℝ) / 2) * Polynomial.X ^ 1) else 1
  let scaleC : ℝ := ((n : ℝ) * (n.factorial : ℝ))⁻¹
  let Pn : Poly2R :=
    Polynomial.C (Polynomial.C scaleC) * (midPoly *
      ∏ i ∈ Finset.range (n / 2),
        pairPoly (r' i * ((n : ℝ) - r' i)) (((n : ℝ) - 2 * r' i) ^ 2))
  -- Step 1: Show GammaHomR n Pn and 0 < (Pn.coeff 0).coeff n
  have hpair_GH : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → GammaHomR 2 (pairPoly a b) := by
    intro a b ha hb
    refine ⟨fun p q h => ?_, fun p q => ?_⟩
    · dsimp [pairPoly] at h
      rw [Polynomial.coeff_add, Polynomial.coeff_add] at h
      by_cases hp0 : p = 0
      · subst hp0
        rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ 1), Polynomial.coeff_zero, add_zero] at h
        split_ifs at h with hq2
        · omega
        · exact absurd rfl h
      · by_cases hp1 : p = 1
        · subst hp1
          rw [Polynomial.coeff_C, if_neg (by omega : (1 : ℕ) ≠ 0), Polynomial.coeff_zero,
            zero_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_C] at h
          split_ifs at h with hq0
          · omega
          · exact absurd rfl h
        · rw [Polynomial.coeff_C, if_neg hp0, Polynomial.coeff_C_mul_X_pow, if_neg hp1,
            Polynomial.coeff_zero, add_zero] at h
          exact absurd rfl h
    · dsimp [pairPoly]
      rw [Polynomial.coeff_add, Polynomial.coeff_add]
      refine add_nonneg ?_ ?_
      · by_cases hp0 : p = 0
        · subst hp0; rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow]
          split_ifs <;> linarith
        · rw [Polynomial.coeff_C, if_neg hp0, Polynomial.coeff_zero]
      · by_cases hp1 : p = 1
        · subst hp1
          rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_C]
          split_ifs <;> linarith
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg hp1, Polynomial.coeff_zero]
  have hpair_c0 : ∀ (a b : ℝ), ((pairPoly a b).coeff 0).coeff 2 = a := by
    intro a b
    dsimp [pairPoly]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      if_neg (by omega : (0 : ℕ) ≠ 1), Polynomial.coeff_zero, add_zero, if_pos rfl]
  have hprod_GH : ∀ m : ℕ, m ≤ n / 2 →
      GammaHomR (2 * m) (∏ i ∈ Finset.range m,
        pairPoly (r' i * ((n : ℝ) - r' i)) (((n : ℝ) - 2 * r' i) ^ 2)) ∧
      0 < ((∏ i ∈ Finset.range m,
        pairPoly (r' i * ((n : ℝ) - r' i)) (((n : ℝ) - 2 * r' i) ^ 2)).coeff 0).coeff (2 * m) := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.prod_empty, mul_zero]
      exact ⟨GammaHomR_one, by simp⟩
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ]
      obtain ⟨hGH_m, hpos_m⟩ := ih (by omega)
      set a := r' m * ((n : ℝ) - r' m)
      set b := ((n : ℝ) - 2 * r' m) ^ 2
      have hm_lt : m < n := by omega
      have ha_pos : 0 < a := by
        have h1 := hr_oo ⟨m, hm_lt⟩
        have hr_m : r' m = r ⟨m, hm_lt⟩ := hr'_eq m hm_lt
        have h1' : (0 : ℝ) < r ⟨m, hm_lt⟩ := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
        have h2' : r ⟨m, hm_lt⟩ < (n : ℝ) := by
          have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at this; linarith
        dsimp [a]; rw [hr_m]; nlinarith
      have hb_nn : 0 ≤ b := sq_nonneg _
      have hGH_next := GammaHomR_mul hGH_m (hpair_GH a b ha_pos.le hb_nn)
      rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hGH_next
      refine ⟨hGH_next, ?_⟩
      rw [Polynomial.mul_coeff_zero, poly_coeff_mul_range]
      have hnn : ∀ j ∈ Finset.range (2 * (m + 1) + 1),
          0 ≤ ((∏ i ∈ Finset.range m,
            pairPoly (r' i * ((n : ℝ) - r' i)) (((n : ℝ) - 2 * r' i) ^ 2)).coeff 0).coeff j *
            ((pairPoly a b).coeff 0).coeff (2 * (m + 1) - j) := fun j _ =>
        mul_nonneg (hGH_m.2 0 j) ((hpair_GH a b ha_pos.le hb_nn).2 0 (2 * (m + 1) - j))
      refine Finset.sum_pos' hnn ⟨2 * m, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show 2 * (m + 1) - 2 * m = 2 by omega, hpair_c0]
      exact mul_pos hpos_m ha_pos
  have hmid_GH : GammaHomR (if Odd n then 1 else 0) midPoly ∧
      0 < (midPoly.coeff 0).coeff (if Odd n then 1 else 0) := by
    dsimp [midPoly]
    split_ifs with hodd
    · refine ⟨⟨fun p q h => ?_, fun p q => ?_⟩, ?_⟩
      · by_cases hp0 : p = 0
        · subst hp0; rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow] at h
          split_ifs at h with hq1
          · omega
          · exact absurd rfl h
        · rw [Polynomial.coeff_C, if_neg hp0, Polynomial.coeff_zero] at h
          exact absurd rfl h
      · by_cases hp0 : p = 0
        · subst hp0; rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow]
          split_ifs <;> positivity
        · rw [Polynomial.coeff_C, if_neg hp0, Polynomial.coeff_zero]
      · rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith
    · exact ⟨GammaHomR_one, by simp⟩
  have hPn_GH : GammaHomR n Pn ∧ 0 < (Pn.coeff 0).coeff n := by
    obtain ⟨hP1, hP1_pos⟩ := hprod_GH (n / 2) le_rfl
    have hsum_deg : (if Odd n then 1 else 0) + 2 * (n / 2) = n := by
      by_cases hodd : Odd n
      · rw [if_pos hodd]; obtain ⟨t, rfl⟩ := hodd; omega
      · rw [if_neg hodd]; obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
    have hmul_GH := GammaHomR_mul hmid_GH.1 hP1
    rw [hsum_deg] at hmul_GH
    have hscale_pos : 0 < scaleC := by
      dsimp [scaleC]
      have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      positivity
    have hGH_tot : GammaHomR n Pn := by
      dsimp [Pn]
      refine ⟨fun p q h => ?_, fun p q => ?_⟩
      · simp only [Polynomial.coeff_C_mul] at h
        exact hmul_GH.1 p q (right_ne_zero_of_mul h)
      · simp only [Polynomial.coeff_C_mul]
        exact mul_nonneg hscale_pos.le (hmul_GH.2 p q)
    refine ⟨hGH_tot, ?_⟩
    dsimp [Pn]
    simp only [Polynomial.coeff_C_mul]
    refine mul_pos hscale_pos ?_
    rw [Polynomial.mul_coeff_zero, poly_coeff_mul_range]
    have hnn : ∀ j ∈ Finset.range (n + 1),
        0 ≤ (midPoly.coeff 0).coeff j *
          ((∏ i ∈ Finset.range (n / 2),
            pairPoly (r' i * ((n : ℝ) - r' i))
              (((n : ℝ) - 2 * r' i) ^ 2)).coeff 0).coeff (n - j) := fun j _ =>
      mul_nonneg (hmid_GH.1.2 0 j) (hP1.2 0 (n - j))
    refine Finset.sum_pos' hnn ⟨if Odd n then 1 else 0, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show n - (if Odd n then 1 else 0) = 2 * (n / 2) by omega]
    exact mul_pos hmid_GH.2 hP1_pos
  -- Step 2: Prove evalXY x y (mapQR (coeff n HA)) = evalXY x y Pn for all x ≠ y in ℝ
  have heval_eq : ∀ x y : ℝ, x ≠ y →
      evalXY x y (mapQR (PowerSeries.coeff n HA)) = evalXY x y Pn := by
    intro x y hxy
    let ev : Poly2Q →+* ℝ := (evalXY x y).comp mapQR
    have hev_σ : ev σA = x + y := evalXY_mapQR_σA x y
    have hev_ρ : ev ρA = x * y := evalXY_mapQR_ρA x y
    set δ : ℝ := x - y
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hxy
    -- Identify map ev phiA = C δ⁻¹ * psExp (-(C x * X)) * (psExp (C δ * X) - 1)
    let phiR : PowerSeries ℝ := PowerSeries.map ev phiA
    have hphiR_eq : phiR = PowerSeries.C δ⁻¹ * psExp (-(PowerSeries.C x * PowerSeries.X)) *
        psComp gExp1 (PowerSeries.C δ * PowerSeries.X) := by
      have hg_comp : psComp gExp1 (PowerSeries.C δ * PowerSeries.X) =
          psExp (PowerSeries.C δ * PowerSeries.X) - 1 := by
        dsimp [gExp1]
        have hsub : psExp (PowerSeries.X : PowerSeries ℝ) - 1 =
            psExp PowerSeries.X + PowerSeries.C (-1 : ℝ) := by rw [map_neg, map_one]; ring
        rw [hsub, psComp_add, psComp_C, psComp_psExp (by simp) (by simp),
          psComp_X (by simp), map_neg, map_one]
        ring
      have hrhs_alt : PowerSeries.C δ⁻¹ * psExp (-(PowerSeries.C x * PowerSeries.X)) *
            psComp gExp1 (PowerSeries.C δ * PowerSeries.X) =
          PowerSeries.C δ⁻¹ * (psExp (PowerSeries.C (-y) * PowerSeries.X) -
            psExp (PowerSeries.C (-x) * PowerSeries.X)) := by
        rw [hg_comp]
        have hneg : -(PowerSeries.C x * PowerSeries.X) = PowerSeries.C (-x) * PowerSeries.X := by
          rw [map_neg]; ring
        have hadd : PowerSeries.C (-x) * PowerSeries.X + PowerSeries.C δ * PowerSeries.X =
            PowerSeries.C (-y) * PowerSeries.X := by
          rw [← add_mul, ← map_add]; congr 2; dsimp [δ]; ring
        rw [hneg, mul_sub, mul_one, mul_assoc,
          ← psExp_add (by simp) (by simp), hadd]
        ring
      rw [hrhs_alt]
      apply ode2_unique (s := x + y) (r := x * y)
      · rw [PowerSeries.coeff_map, coeff_zero_phiA, map_zero, PowerSeries.coeff_C_mul, map_sub,
          coeff_zero_psExp, coeff_zero_psExp, sub_self, mul_zero]
      · simp only [phiR, PowerSeries.coeff_map, coeff_one_phiA, map_one, PowerSeries.coeff_C_mul,
          map_sub, psExp_C_mul_X, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, qCast, one_mul]
        field_simp [hδ]; dsimp [δ]; ring
      · have h := congrArg (PowerSeries.map ev) phiA_ode
        simp only [map_add, map_mul, map_zero, map_psDeriv, PowerSeries.map_C, hev_σ, hev_ρ] at h
        simpa only [phiR, map_add, map_mul] using h
      · have hd1 : psDeriv (psExp (PowerSeries.C (-y) * PowerSeries.X)) =
            PowerSeries.C (-y) * psExp (PowerSeries.C (-y) * PowerSeries.X) := by
          rw [psDeriv_psExp (by simp), psDeriv_C_mul, psDeriv_X, mul_one]
        have hd2 : psDeriv (psExp (PowerSeries.C (-x) * PowerSeries.X)) =
            PowerSeries.C (-x) * psExp (PowerSeries.C (-x) * PowerSeries.X) := by
          rw [psDeriv_psExp (by simp), psDeriv_C_mul, psDeriv_X, mul_one]
        simp only [psDeriv_C_mul, psDeriv_sub, hd1, hd2]
        simp only [map_add, map_mul, map_neg]
        ring
    -- Identify map ev QA = psExp (C x * X) * psComp QExp1 (C δ * X)
    have hQA_eq : PowerSeries.map ev QA =
        psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X) := by
      have hQX : PowerSeries.map ev QA * psShift phiR = 1 := by
        have := congrArg (PowerSeries.map ev) QA_mul_shift
        rwa [map_mul, map_one, map_psShift] at this
      have hprod : psShift phiR *
          (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X)) = 1 := by
        have hXmul : PowerSeries.X * (psShift phiR *
            (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X))) =
            PowerSeries.X * 1 := by
          have h1 : PowerSeries.X * psShift phiR = phiR :=
            X_mul_psShift (by simp [phiR, PowerSeries.coeff_map, coeff_zero_phiA])
          have hexp1 : psExp (-(PowerSeries.C x * PowerSeries.X)) *
              psExp (PowerSeries.C x * PowerSeries.X) = 1 := by
            rw [← psExp_add (by simp) (by simp),
              neg_add_cancel, psExp_zero]
          have hQg1 : gExp1 * QExp1 = PowerSeries.X := by
            rw [← X_mul_psShift coeff_zero_gExp1, mul_assoc, mul_comm (psShift gExp1) QExp1,
              QExp1_mul_shift, mul_one]
          have hQg_comp : psComp gExp1 (PowerSeries.C δ * PowerSeries.X) *
              psComp QExp1 (PowerSeries.C δ * PowerSeries.X) = PowerSeries.C δ * PowerSeries.X := by
            rw [← psComp_mul _ _ (by simp), hQg1,
              psComp_X (by simp)]
          have hδ1 : (PowerSeries.C δ⁻¹ : PowerSeries ℝ) * PowerSeries.C δ = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hδ, map_one]
          calc PowerSeries.X * (psShift phiR *
                  (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X)))
              = (PowerSeries.X * psShift phiR) *
                  (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X)) := by ring
            _ = PowerSeries.C δ⁻¹ *
                  (psExp (-(PowerSeries.C x * PowerSeries.X)) * psExp (PowerSeries.C x * PowerSeries.X)) *
                  (psComp gExp1 (PowerSeries.C δ * PowerSeries.X) *
                    psComp QExp1 (PowerSeries.C δ * PowerSeries.X)) := by rw [h1, hphiR_eq]; ring
            _ = (PowerSeries.C δ⁻¹ * PowerSeries.C δ) * PowerSeries.X := by rw [hexp1, hQg_comp]; ring
            _ = PowerSeries.X * 1 := by rw [hδ1]; ring
        ext k
        have hc := congrArg (PowerSeries.coeff (k + 1)) hXmul
        rw [coeff_X_mul, coeff_X_mul] at hc
        exact hc
      calc PowerSeries.map ev QA
          = PowerSeries.map ev QA * (psShift phiR *
              (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X))) := by
                rw [hprod, mul_one]
        _ = (PowerSeries.map ev QA * psShift phiR) *
              (psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X)) := by ring
        _ = psExp (PowerSeries.C x * PowerSeries.X) * psComp QExp1 (PowerSeries.C δ * PowerSeries.X) := by
              rw [hQX, one_mul]
    -- Compute ev (coeff n HA) via HA_coeff_eq_QA_pow and bernoulliPoly_eval
    have hcoeff_scale : ∀ (f : PowerSeries ℝ),
        PowerSeries.coeff n (psComp f (PowerSeries.C δ * PowerSeries.X)) = δ ^ n * PowerSeries.coeff n f := by
      intro f
      rw [coeff_psComp, Finset.sum_eq_single n]
      · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one, mul_comm]
      · intro m _ hmn
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hmn.symm,
          mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
    have hQA_pow : (PowerSeries.map ev QA) ^ n =
        psComp (QExp1 ^ n * psExp (PowerSeries.C ((n : ℝ) * x / δ) * PowerSeries.X))
          (PowerSeries.C δ * PowerSeries.X) := by
      rw [hQA_eq, mul_pow, psComp_mul _ _ (by simp),
        psComp_pow _ (by simp) n,
        psComp_psExp (by simp) (by simp),
        psComp_mul _ _ (by simp), psComp_C,
        psComp_X (by simp)]
      have hexp_n : (psExp (PowerSeries.C x * PowerSeries.X)) ^ n =
          psExp (PowerSeries.C ((n : ℝ) * x) * PowerSeries.X) := by
        have h1 := psPowR_natCast (f := psExp (PowerSeries.C x * PowerSeries.X)) (coeff_zero_psExp _) n
        rw [← h1]; unfold psPowR; rw [psLog_psExp (by simp),
          ← mul_assoc, ← map_mul]
      rw [hexp_n, mul_comm (psExp _), ← mul_assoc (PowerSeries.C ((n : ℝ) * x / δ)), ← map_mul]
      congr 3
      field_simp [hδ]
    have hev_HA : ev (PowerSeries.coeff n HA) =
        scaleC * ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := by
      have h1 := congrArg ev (HA_coeff_eq_QA_pow hn)
      rw [map_mul, map_natCast,
        show ev (PowerSeries.coeff n (QA ^ n)) = PowerSeries.coeff n ((PowerSeries.map ev QA) ^ n) from by
          rw [← PowerSeries.coeff_map, map_pow],
        hQA_pow, hcoeff_scale] at h1
      have hB := bernoulliPoly_eval n n ((n : ℝ) * x / δ)
      have hfac_n : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hB_prod : δ ^ n * (bernoulliPoly n n).eval ((n : ℝ) * x / δ) =
          ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := by
        rw [hB_fac, Polynomial.eval_prod]
        have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
        have hpow : δ ^ n = ∏ _j : Fin n, δ := by rw [Finset.prod_const, hcard]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        dsimp [δ]; field_simp [hδ]; ring
      dsimp [scaleC]
      have hstep : (n : ℝ) * (n.factorial : ℝ) * ev (PowerSeries.coeff n HA) =
          ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := by
        calc (n : ℝ) * (n.factorial : ℝ) * ev (PowerSeries.coeff n HA)
            = (n.factorial : ℝ) * ((n : ℝ) * ev (PowerSeries.coeff n HA)) := by ring
          _ = δ ^ n * ((n.factorial : ℝ) *
                PowerSeries.coeff n (QExp1 ^ n * psExp (PowerSeries.C ((n : ℝ) * x / δ) * PowerSeries.X))) := by
                rw [h1]; ring
          _ = δ ^ n * (bernoulliPoly n n).eval ((n : ℝ) * x / δ) := by rw [← hB]
          _ = ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := hB_prod
      have hne_prod : (n : ℝ) * (n.factorial : ℝ) ≠ 0 := mul_ne_zero hn_ne hfac_n
      calc ev (PowerSeries.coeff n HA)
          = ((n : ℝ) * (n.factorial : ℝ))⁻¹ * ((n : ℝ) * (n.factorial : ℝ) * ev (PowerSeries.coeff n HA)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne_prod, one_mul]
        _ = ((n : ℝ) * (n.factorial : ℝ))⁻¹ * ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := by
              rw [hstep]
    -- Show evalXY x y Pn = scaleC * ∏ i : Fin n, ((n - r i) * x + r i * y) by pairing Fin n!
    have hPn_eval : evalXY x y Pn = scaleC * ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) := by
      dsimp [Pn]
      simp only [map_mul, map_prod, evalXY, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.id_apply]
      congr 1
      -- Pair each i < n/2 with Fin.rev i (and middle n/2 if Odd n)
      have hpair_ev : ∀ i (hi : i < n / 2),
          Polynomial.eval₂ (Polynomial.eval₂RingHom (RingHom.id ℝ) (x + y)) (x * y)
            (pairPoly (r' i * ((n : ℝ) - r' i)) (((n : ℝ) - 2 * r' i) ^ 2)) =
          (((n : ℝ) - r' i) * x + r' i * y) *
            (((n : ℝ) - r' (n - 1 - i)) * x + r' (n - 1 - i) * y) := by
        intro i hi
        have hi_lt : i < n := by omega
        have hrev_lt : n - 1 - i < n := by omega
        have hrev_fin : Fin.rev (⟨i, hi_lt⟩ : Fin n) = ⟨n - 1 - i, hrev_lt⟩ := by
          ext; rw [Fin.val_rev]; dsimp only; omega
        have hsym := hr_sym ⟨i, hi_lt⟩
        rw [hrev_fin] at hsym
        rw [hr'_eq i hi_lt, hr'_eq (n - 1 - i) hrev_lt]
        have hrev : r ⟨n - 1 - i, hrev_lt⟩ = (n : ℝ) - r ⟨i, hi_lt⟩ := by linarith
        rw [hrev]
        dsimp [pairPoly]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, RingHom.id_apply]
        ring
      have hprod_split :
          ∏ i : Fin n, (((n : ℝ) - r i) * x + r i * y) =
            (if Odd n then ((n : ℝ) / 2) * (x + y) else 1) *
              ∏ i ∈ Finset.range (n / 2),
                (((n : ℝ) - r' i) * x + r' i * y) *
                (((n : ℝ) - r' (n - 1 - i)) * x + r' (n - 1 - i) * y) := by
        let f : Fin n → ℝ := fun i => ((n : ℝ) - r i) * x + r i * y
        let f' : ℕ → ℝ := fun i => ((n : ℝ) - r' i) * x + r' i * y
        let S_lo : Finset (Fin n) := Finset.univ.filter fun i => i.val < n / 2
        let S_hi : Finset (Fin n) := Finset.univ.filter fun i => n - n / 2 ≤ i.val
        let S_mid : Finset (Fin n) := Finset.univ.filter fun i => n / 2 ≤ i.val ∧ i.val < n - n / 2
        have hd1 : Disjoint S_lo S_hi := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hd2 : Disjoint (S_lo ∪ S_hi) S_mid := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_union, S_lo, S_hi, S_mid, Finset.mem_filter, Finset.mem_univ,
            true_and] at h1 h2; omega
        have hunion : (S_lo ∪ S_hi) ∪ S_mid = Finset.univ := by
          ext i; simp only [Finset.mem_union, S_lo, S_hi, S_mid, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]; omega
        have hlo_eq : ∏ i ∈ S_lo, f i = ∏ i ∈ Finset.range (n / 2), f' i := by
          refine Finset.prod_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi; simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, by simp [S_lo, hj], rfl⟩
          · intro i _
            dsimp [f, f']; rw [hr'_eq i.val i.isLt]
        have hhi_eq : ∏ i ∈ S_hi, f i = ∏ i ∈ Finset.range (n / 2), f' (n - 1 - i) := by
          refine Finset.prod_bij (fun i _ => (Fin.rev i).val) ?_ ?_ ?_ ?_
          · intro i hi; simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range, Fin.val_rev]; omega
          · intro i₁ _ i₂ _ h; exact Fin.rev_injective (Fin.ext h)
          · intro j hj; rw [Finset.mem_range] at hj
            refine ⟨Fin.rev ⟨j, by omega⟩, ?_, by simp⟩
            simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]; omega
          · intro i _
            dsimp [f, f']
            have hsub : n - 1 - (n - (i.val + 1)) = i.val := by omega
            rw [hsub, hr'_eq i.val i.isLt]
        have hmid_eq : ∏ i ∈ S_mid, f i = if Odd n then ((n : ℝ) / 2) * (x + y) else 1 := by
          by_cases hodd : Odd n
          · rw [if_pos hodd]
            have hmid_card : S_mid = {⟨n / 2, by omega⟩} := by
              ext i; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]
              obtain ⟨t, rfl⟩ := hodd; omega
            rw [hmid_card, Finset.prod_singleton]
            have hrev_self : Fin.rev (⟨n / 2, by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ := by
              ext; rw [Fin.val_rev]; dsimp only; obtain ⟨t, rfl⟩ := hodd; omega
            have hsym := hr_sym ⟨n / 2, by omega⟩
            rw [hrev_self] at hsym
            have hr_half : r ⟨n / 2, by omega⟩ = (n : ℝ) / 2 := by linarith
            dsimp [f]; rw [hr_half]; ring
          · rw [if_neg hodd]
            have hmid_emp : S_mid = ∅ := by
              ext i; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hodd; omega
            rw [hmid_emp, Finset.prod_empty]
        calc ∏ i : Fin n, f i
            = ∏ i ∈ (S_lo ∪ S_hi) ∪ S_mid, f i := by rw [hunion]
          _ = (∏ i ∈ S_lo, f i) * (∏ i ∈ S_hi, f i) * (∏ i ∈ S_mid, f i) := by
                rw [Finset.prod_union hd2, Finset.prod_union hd1]
          _ = (if Odd n then ((n : ℝ) / 2) * (x + y) else 1) *
                ((∏ i ∈ Finset.range (n / 2), f' i) *
                  (∏ i ∈ Finset.range (n / 2), f' (n - 1 - i))) := by
                rw [hlo_eq, hhi_eq, hmid_eq]; ring
          _ = (if Odd n then ((n : ℝ) / 2) * (x + y) else 1) *
                ∏ i ∈ Finset.range (n / 2), f' i * f' (n - 1 - i) := by
                rw [Finset.prod_mul_distrib]
      rw [hprod_split]
      congr 1
      · dsimp [midPoly]
        split_ifs <;> simp [Polynomial.eval₂_C, Polynomial.eval₂_mul]
      · refine Finset.prod_congr rfl fun i hi => ?_
        exact hpair_ev i (Finset.mem_range.mp hi)
    rw [hPn_eval]
    exact hev_HA
  -- Step 3: Conclude mapQR (coeff n HA) = Pn and pull back GammaHom + positivity to Poly2Q!
  have hmap_eq : mapQR (PowerSeries.coeff n HA) = Pn := eq_of_evalXY_eq heval_eq
  have hcoeff_cast : ∀ p q : ℕ, (((PowerSeries.coeff n HA).coeff p).coeff q : ℝ) = (Pn.coeff p).coeff q := by
    intro p q
    have h1 := congrArg (fun P : Poly2R => (P.coeff p).coeff q) hmap_eq
    simpa [mapQR, Polynomial.coeff_map] using h1
  refine ⟨⟨fun p q h => ?_, fun p q => ?_⟩, ?_⟩
  · apply hPn_GH.1.1 p q
    rw [← hcoeff_cast p q]
    exact Rat.cast_ne_zero.mpr h
  · have hnn : (0 : ℝ) ≤ (((PowerSeries.coeff n HA).coeff p).coeff q : ℝ) := by
      rw [hcoeff_cast p q]; exact hPn_GH.1.2 p q
    exact_mod_cast hnn
  · have hpos : (0 : ℝ) < (((PowerSeries.coeff n HA).coeff 0).coeff n : ℝ) := by
      rw [hcoeff_cast 0 n]; exact hPn_GH.2
    exact_mod_cast hpos

/-! ### 6. Assembly of `OMA.solution : OMA.R_arxiv_2611_24563_R1.H1` -/

private lemma solve_H1 : OMA.R_arxiv_2611_24563_R1.H1 := by
  intro k j hj h2jk
  have hk2 : 2 ≤ k := by omega
  have hHA_GH : ∀ n : ℕ, GammaHom n (PowerSeries.coeff n HA) := by
    intro n
    cases n with
    | zero => rw [coeff_zero_HA]; exact GammaHom_zero 0
    | succ m => exact (HA_gamma_pos (Nat.succ_pos m)).1
  have hHA_pow_GH : ∀ r n : ℕ, GammaHom n (PowerSeries.coeff n (HA ^ r)) :=
    GammaHom_pow_series hHA_GH
  have hHA_pow_pos : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, r ≤ n →
      0 < ((PowerSeries.coeff n (HA ^ r)).coeff 0).coeff n := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      intro n hn
      cases r with
      | zero =>
        rw [pow_one]
        exact (HA_gamma_pos (by omega)).2
      | succ r' =>
        rw [pow_succ', coeff_mul_range, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        have hnn : ∀ i ∈ Finset.range (n + 1),
            0 ≤ ((PowerSeries.coeff i HA * PowerSeries.coeff (n - i) (HA ^ (r' + 1))).coeff 0).coeff n := by
          intro i _
          have h := GammaHom_mul (hHA_GH i) (hHA_pow_GH (r' + 1) (n - i))
          exact h.2 0 n
        refine Finset.sum_pos' hnn ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Polynomial.mul_coeff_zero, poly_coeff_mul_range]
        have hnn2 : ∀ j ∈ Finset.range (n + 1),
            0 ≤ ((PowerSeries.coeff 1 HA).coeff 0).coeff j *
              ((PowerSeries.coeff (n - 1) (HA ^ (r' + 1))).coeff 0).coeff (n - j) := fun j _ =>
          mul_nonneg ((hHA_GH 1).2 0 j) ((hHA_pow_GH (r' + 1) (n - 1)).2 0 (n - j))
        refine Finset.sum_pos' hnn2 ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        exact mul_pos (HA_gamma_pos le_rfl).2 (ih (by omega) (n - 1) (by omega))
  -- Define F : Polynomial ℚ explicitly
  let coeffA (r : ℕ) : Poly2Q :=
    qCast Poly2Q ((r.factorial : ℚ)⁻¹) * PowerSeries.coeff k (psExp CA * HA ^ r)
  let F : Polynomial ℚ :=
    ∑ r ∈ Finset.range (k + 1),
      Polynomial.C (schurDiff (specX (coeffA r)) j) * Polynomial.X ^ r
  have hF_deg : F.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hF_coeff : ∀ r : ℕ, r ≤ k → F.coeff r = schurDiff (specX (coeffA r)) j := by
    intro r hr
    dsimp [F]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
    · simp
    · intro m _ hmr; simp [Ne.symm hmr]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
  have hF_eval : ∀ s : ℚ,
      F.eval s = schurDiff (specX (PowerSeries.coeff k
        (psExp (CA + PowerSeries.C (qCast Poly2Q s) * HA)))) j := by
    intro s
    have hps_sum : PowerSeries.coeff k (psExp (CA + PowerSeries.C (qCast Poly2Q s) * HA)) =
        ∑ r ∈ Finset.range (k + 1), qCast Poly2Q (s ^ r) * coeffA r := by
      rw [psExp_add coeff_zero_CA (by simp [PowerSeries.coeff_C_mul, coeff_zero_HA]),
        coeff_mul_range]
      have hexp_split : ∀ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (psExp CA) *
            PowerSeries.coeff (k - i) (psExp (PowerSeries.C (qCast Poly2Q s) * HA)) =
          ∑ r ∈ Finset.range (k + 1),
            qCast Poly2Q (s ^ r) * qCast Poly2Q ((r.factorial : ℚ)⁻¹) *
              (PowerSeries.coeff i (psExp CA) * PowerSeries.coeff (k - i) (HA ^ r)) := by
        intro i hi
        rw [coeff_psExp (f := PowerSeries.C (qCast Poly2Q s) * HA)]
        have hsub : ∑ r ∈ Finset.range (k - i + 1),
            qCast Poly2Q ((r.factorial : ℚ)⁻¹) *
              PowerSeries.coeff (k - i) ((PowerSeries.C (qCast Poly2Q s) * HA) ^ r) =
            ∑ r ∈ Finset.range (k + 1),
              qCast Poly2Q ((r.factorial : ℚ)⁻¹) *
                PowerSeries.coeff (k - i) ((PowerSeries.C (qCast Poly2Q s) * HA) ^ r) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun r hr hnot => ?_
          rw [Finset.mem_range] at hr hnot
          have h0 : PowerSeries.coeff 0 (PowerSeries.C (qCast Poly2Q s) * HA) = 0 := by
            simp [PowerSeries.coeff_C_mul, coeff_zero_HA]
          rw [coeff_pow_eq_zero_of_lt h0 r (k - i) (by omega), mul_zero]
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
        have hpow_q : qCast Poly2Q (s ^ r) = (qCast Poly2Q s) ^ r := map_pow (algebraMap ℚ Poly2Q) s r
        rw [hpow_q]; ring
      rw [Finset.sum_congr rfl hexp_split, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [coeffA]
      rw [← Finset.mul_sum, ← coeff_mul_range]; ring
    rw [hps_sum, map_sum, schurDiff_sum]
    dsimp [F]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hspec_q : specX (qCast Poly2Q (s ^ r)) = Polynomial.C (s ^ r) := by
      simp [specX, qCast, Polynomial.eval₂_pow]
    rw [show specX (qCast Poly2Q (s ^ r) * coeffA r) = Polynomial.C (s ^ r) * specX (coeffA r) from by
        rw [map_mul, hspec_q],
      schurDiff_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  refine ⟨F, hF_deg, ?_, ?_⟩
  · intro d
    by_cases hk : k ≤ d + 1
    · rw [hF_eval, coeff_exp_CA_add_HA]
      have harg : qCast Poly2Q ((d : ℚ) + 1 - (k : ℚ)) + ((k + 1 : ℕ) : Poly2Q) =
          ((d + 2 : ℕ) : Poly2Q) := by
        unfold qCast
        have hq : (d : ℚ) + 1 - (k : ℚ) + ((k + 1 : ℕ) : ℚ) = ((d + 2 : ℕ) : ℚ) := by
          push_cast; ring
        rw [← map_natCast (algebraMap ℚ Poly2Q) (k + 1), ← map_add, hq, map_natCast]
      rw [harg, psPowR_natCast coeff_zero_QA (d + 2)]
      have hpoly := chernAtOne_poly_eq k d hk
      have hschur : (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
          schurDiff ((OMA.S_arxiv_2611_24563.chernAtOne k d).map (Int.castRingHom ℚ)) j := by
        unfold OMA.S_arxiv_2611_24563.schurCoefficient schurDiff
        split_ifs <;> simp
      rw [hschur, hpoly, schurDiff_C_mul]
    · push Not at hk
      have hprod0 : (Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_
        push_cast; ring
      have hchern0 : OMA.S_arxiv_2611_24563.chernAtOne k d = 0 := by
        unfold OMA.S_arxiv_2611_24563.chernAtOne
        have hemp : (Finset.univ : Finset (Fin (d + 1))).powersetCard k = ∅ := by
          rw [Finset.powersetCard_eq_empty]
          simp [hk]
        rw [hemp, Finset.sum_empty]
      have hschur0 : OMA.S_arxiv_2611_24563.schurCoefficient k j d = 0 := by
        unfold OMA.S_arxiv_2611_24563.schurCoefficient
        rw [hchern0]; simp
      rw [hprod0, zero_mul, hschur0, Int.cast_zero]
  · intro r hr
    rw [hF_coeff r hr]
    have hcoeffA_GH : GammaHom k (coeffA r) := by
      dsimp [coeffA]
      refine GammaHom_qCast_mul (by positivity) ?_
      rw [coeff_mul_range]
      refine GammaHom_sum _ k _ fun i hi => ?_
      have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h := GammaHom_mul (expCA_gamma_pos.1 i) (hHA_pow_GH r (k - i))
      rwa [Nat.add_sub_of_le hle] at h
    have hfac_pos : (0 : ℚ) < (r.factorial : ℚ)⁻¹ := by positivity
    by_cases hr0 : r = 0
    · subst hr0
      refine schurDiff_specX_pos (p₀ := 1) hcoeffA_GH h2jk hj ?_
      dsimp [coeffA]
      rw [inv_one, pow_zero, mul_one, qCast, map_one, one_mul]
      exact expCA_gamma_pos.2 k hk2
    · refine schurDiff_specX_pos (p₀ := 0) hcoeffA_GH h2jk (Nat.zero_le j) ?_
      dsimp [coeffA]
      have hcast : qCast Poly2Q ((r.factorial : ℚ)⁻¹) = Polynomial.C (Polynomial.C ((r.factorial : ℚ)⁻¹)) := rfl
      rw [hcast, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      refine mul_pos hfac_pos ?_
      rw [coeff_mul_range, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      have hnn : ∀ i ∈ Finset.range (k + 1),
          0 ≤ ((PowerSeries.coeff i (psExp CA) * PowerSeries.coeff (k - i) (HA ^ r)).coeff 0).coeff k := by
        intro i _
        exact (GammaHom_mul (expCA_gamma_pos.1 i) (hHA_pow_GH r (k - i))).2 0 k
      refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), ?_⟩
      rw [Nat.sub_zero, coeff_zero_psExp, one_mul]
      exact hHA_pow_pos r (by omega) k hr

end

end Arxiv261124563H1

theorem oma_parent_solve : ∀ k j : ℕ, 1 ≤ j → 2 * j ≤ k →
    ∃ F : Polynomial ℚ, F.natDegree ≤ k ∧
      (∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
        ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
          F.eval ((d : ℚ) + 1 - (k : ℚ))) ∧
      (∀ r : ℕ, r ≤ k → 0 < F.coeff r) :=
  Arxiv261124563H1.solve_H1

/-- Two polynomials satisfying the same Schur-coefficient identity for all `d` coincide.
Evaluate at the points `n + 1` (from `d = n + k`, where the product is nonzero). -/
theorem r109_schur_eval_unique (k j : ℕ) (F G : Polynomial ℚ)
    (hF : ∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        F.eval ((d : ℚ) + 1 - (k : ℚ)))
    (hG : ∀ d : ℕ, (OMA.S_arxiv_2611_24563.schurCoefficient k j d : ℚ) =
      ((Finset.range k).prod (fun i => ((d : ℚ) + 1 - (i : ℚ)))) *
        G.eval ((d : ℚ) + 1 - (k : ℚ))) :
    F = G := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ) + 1)
  · intro a b hab
    have hab' : (a : ℚ) = (b : ℚ) := by simpa using hab
    exact Nat.cast_injective hab'
  · intro n
    have hx : ((n + k : ℕ) : ℚ) + 1 - (k : ℚ) = (n : ℚ) + 1 := by
      rw [Nat.cast_add]; ring
    have hc : ((n + k : ℕ) : ℚ) = (n : ℚ) + (k : ℚ) := Nat.cast_add n k
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have hP : (Finset.range k).prod (fun i => ((n + k : ℕ) : ℚ) + 1 - (i : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have hik : (i : ℚ) < (k : ℚ) := by exact_mod_cast Finset.mem_range.mp hi
      show ((n + k : ℕ) : ℚ) + 1 - (i : ℚ) ≠ 0
      intro h
      linarith
    have h1 := hF (n + k)
    have h2 := hG (n + k)
    rw [hx] at h1 h2
    show F.eval ((n : ℚ) + 1) = G.eval ((n : ℚ) + 1)
    apply mul_left_cancel₀ hP
    exact h1.symm.trans h2

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H1_R1.H2 := by
  intro k j hk6 hj2 h2jk F hF r hr1 hrk
  obtain ⟨Fc, _, hFc, hFcpos⟩ := oma_parent_solve k j (by omega) h2jk
  have hEq : F = Fc := r109_schur_eval_unique k j F Fc hF hFc
  rw [hEq]
  exact hFcpos r (by omega)

