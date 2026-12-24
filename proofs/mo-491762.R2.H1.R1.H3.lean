import OMAReductions.R_mo_491762_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Exact 7D trigonometric integral representation for the Turán gap
`[x^m](a (T - 1) * a (T + 1) - a T ^ 2)` of `mo-491762`.
Zero Stirling approximations, zero Gamma functions, zero contour integrals.
-/

namespace Sun491762.H1

open Finset Polynomial Complex Real intervalIntegral
open OMA.S_mo_491762 (a)

noncomputable section

/-- Standard Fourier orthogonality on `[-π, π]`. -/
theorem fourier_ortho (k : ℤ) :
    (∫ x in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, integral_const, ↓reduceIte,
      sub_neg_eq_add, Complex.real_smul, mul_one, two_mul, Complex.ofReal_add]
  · simp only [hk, ↓reduceIte]
    have hki : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * I * (t : ℂ)) / ((k : ℂ) * I))
          (Complex.exp ((k : ℂ) * I * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * I * (t : ℂ)) ((k : ℂ) * I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((k : ℂ) * I)
      have h2 := h1.cexp.div_const ((k : ℂ) * I)
      simpa [mul_div_cancel_right₀ _ hki] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp ((k : ℂ) * I * (t : ℂ))) := by fun_prop
    rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hper : Complex.exp ((k : ℂ) * I * (Real.pi : ℂ)) =
        Complex.exp ((k : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
      have hsplit : (k : ℂ) * I * (Real.pi : ℂ) =
          (k : ℂ) * I * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hper]

/-- Fourier coefficient extraction for any integer polynomial `P` at radius `r`. -/
theorem poly_coeff_eq_fourier (P : Polynomial ℤ) (r : ℝ) (m : ℕ) :
    (P.coeff m : ℂ) * (r : ℂ) ^ m =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (P.map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            Complex.exp (-((m : ℂ) * I * (θ : ℂ))) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have heval (θ : ℝ) :
      (P.map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        Complex.exp (-((m : ℂ) * I * (θ : ℂ))) =
      ∑ k ∈ P.support, ((P.coeff k : ℂ) * (r : ℂ) ^ k) *
        Complex.exp (((k : ℤ) - (m : ℤ) : ℤ) * I * (θ : ℂ)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [Int.coe_castRingHom]
    rw [mul_pow, ← Complex.exp_nat_mul]
    rw [show (P.coeff k : ℂ) * ((r : ℂ) ^ k * Complex.exp (↑k * (I * ↑θ))) *
          Complex.exp (-(↑m * I * ↑θ)) =
        ((P.coeff k : ℂ) * (r : ℂ) ^ k) *
          (Complex.exp (↑k * (I * ↑θ)) * Complex.exp (-(↑m * I * ↑θ))) by ring]
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [heval]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, fourier_ortho]
    by_cases hm : m ∈ P.support
    · rw [sum_eq_single m]
      · simp only [sub_self, ↓reduceIte]
        field_simp [hpi]
      · intro k _ hkm
        have hne : (k : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
        simp [hne]
      · intro h; exact absurd hm h
    · have hzero : P.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [hzero, Int.cast_zero, zero_mul]
      symm
      rw [mul_eq_zero]
      right
      apply sum_eq_zero
      intro k hk
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      have hne : (k : ℤ) - (m : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkm)
      simp [hne]
  · intro k _
    exact (by fun_prop : Continuous fun θ : ℝ =>
      ((P.coeff k : ℂ) * (r : ℂ) ^ k) *
        Complex.exp (((k : ℤ) - (m : ℤ) : ℤ) * I * (θ : ℂ))).intervalIntegrable _ _

/-- Exact Laplace-Legendre integral for `∑ i, C(n, i)^2 * w^(2*i)`. -/
theorem legendre_laplace (n : ℕ) (w : ℂ) :
    (∑ i ∈ range (n + 1), (n.choose i : ℂ) ^ 2 * w ^ (2 * i)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ ψ in (-Real.pi)..Real.pi, (1 + w ^ 2 + 2 * w * (Real.cos ψ : ℂ)) ^ n := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac (ψ : ℝ) :
      1 + w ^ 2 + 2 * w * (Real.cos ψ : ℂ) =
        (1 + w * Complex.exp (I * (ψ : ℂ))) * (1 + w * Complex.exp (-(I * (ψ : ℂ)))) := by
    have hcos : (2 : ℂ) * (Real.cos ψ : ℂ) =
        Complex.exp (I * (ψ : ℂ)) + Complex.exp (-(I * (ψ : ℂ))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      rw [show (ψ : ℂ) * I = I * (ψ : ℂ) by ring, show (-↑ψ : ℂ) * I = -(I * ↑ψ) by ring]
      ring
    have hexp : Complex.exp (I * (ψ : ℂ)) * Complex.exp (-(I * (ψ : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      1 + w ^ 2 + 2 * w * (Real.cos ψ : ℂ)
          = 1 + w ^ 2 + w * (2 * (Real.cos ψ : ℂ)) := by ring
      _ = 1 + w ^ 2 + w * (Complex.exp (I * (ψ : ℂ)) + Complex.exp (-(I * (ψ : ℂ)))) := by
          rw [hcos]
      _ = (1 + w * Complex.exp (I * (ψ : ℂ))) * (1 + w * Complex.exp (-(I * (ψ : ℂ)))) := by
          linear_combination -w ^ 2 * hexp
  have hexpand (ψ : ℝ) :
      (1 + w ^ 2 + 2 * w * (Real.cos ψ : ℂ)) ^ n =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℂ) * (n.choose j : ℂ) * w ^ (i + j)) *
            Complex.exp (((i : ℤ) - (j : ℤ) : ℤ) * I * (ψ : ℂ)) := by
    rw [hfac, mul_pow, add_comm 1 (w * Complex.exp (I * (ψ : ℂ))),
      add_comm 1 (w * Complex.exp (-(I * (ψ : ℂ)))), add_pow, add_pow, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, mul_pow, ← Complex.exp_nat_mul]
    rw [show (w ^ i * Complex.exp (↑i * (I * ↑ψ)) * ↑(n.choose i)) *
        (w ^ j * Complex.exp (↑j * -(I * ↑ψ)) * ↑(n.choose j)) =
        (↑(n.choose i) * ↑(n.choose j) * (w ^ i * w ^ j)) *
          (Complex.exp (↑i * (I * ↑ψ)) * Complex.exp (↑j * -(I * ↑ψ))) by ring]
    rw [← pow_add, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, fourier_ortho]
      rw [sum_eq_single i]
      · simp only [sub_self, ↓reduceIte, pow_two, two_mul]
        field_simp [hpi]
      · intro j _ hji
        have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji.symm)
        simp [hne]
      · intro h; exact absurd hi h
    · intro j _
      exact (by fun_prop : Continuous fun ψ : ℝ =>
        ((n.choose i : ℂ) * (n.choose j : ℂ) * w ^ (i + j)) *
          Complex.exp (((i : ℤ) - (j : ℤ) : ℤ) * I * (ψ : ℂ))).intervalIntegrable _ _
  · intro i _
    exact (by fun_prop : Continuous fun ψ : ℝ =>
      ∑ j ∈ range (n + 1),
        ((n.choose i : ℂ) * (n.choose j : ℂ) * w ^ (i + j)) *
          Complex.exp (((i : ℤ) - (j : ℤ) : ℤ) * I * (ψ : ℂ))).intervalIntegrable _ _

/-- Fourier representation of `C(i + j, i)` via `(1 + e^{i φ})^i * (1 + e^{-i φ})^j`. -/
theorem choose_eq_fourier (i j : ℕ) :
    ((i + j).choose i : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi,
          (1 + Complex.exp (I * (φ : ℂ))) ^ i * (1 + Complex.exp (-(I * (φ : ℂ)))) ^ j := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexpand (φ : ℝ) :
      (1 + Complex.exp (I * (φ : ℂ))) ^ i * (1 + Complex.exp (-(I * (φ : ℂ)))) ^ j =
        ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
          ((i.choose a : ℂ) * (j.choose b : ℂ)) *
            Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * I * (φ : ℂ)) := by
    rw [add_comm 1 (Complex.exp (I * (φ : ℂ))), add_comm 1 (Complex.exp (-(I * (φ : ℂ)))),
      add_pow, add_pow, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [one_pow, mul_one, ← Complex.exp_nat_mul]
    rw [show (Complex.exp (↑a * (I * ↑φ)) * ↑(i.choose a)) *
        (Complex.exp (↑b * -(I * ↑φ)) * ↑(j.choose b)) =
        (↑(i.choose a) * ↑(j.choose b)) *
          (Complex.exp (↑a * (I * ↑φ)) * Complex.exp (↑b * -(I * ↑φ))) by ring]
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · have hnat : (i + j).choose i = ∑ a ∈ range (i + 1), i.choose a * j.choose a := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => i.choose k * j.choose l) i]
      rw [← Finset.sum_range_reflect (fun a => i.choose a * j.choose a) (i + 1)]
      refine sum_congr rfl fun a ha => ?_
      have hai : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
      rw [show i + 1 - 1 - a = i - a by omega, Nat.choose_symm hai]
    rw [hnat, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, fourier_ortho]
      by_cases haj : a ∈ range (j + 1)
      · rw [sum_eq_single a]
        · simp only [sub_self, ↓reduceIte, Nat.cast_mul]
          field_simp [hpi]
        · intro b _ hba
          have hne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hba.symm)
          simp [hne]
        · intro h; exact absurd haj h
      · have hjlt : j < a := by
          simp only [mem_range] at haj
          omega
        rw [Nat.choose_eq_zero_of_lt hjlt, mul_zero, Nat.cast_zero]
        symm
        rw [mul_eq_zero]
        right
        apply sum_eq_zero
        intro b hb
        have hba : b ≠ a := fun h => haj (h ▸ hb)
        have hne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hba.symm)
        simp [hne]
    · intro b _
      exact (by fun_prop : Continuous fun φ : ℝ =>
        ((i.choose a : ℂ) * (j.choose b : ℂ)) *
          Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * I * (φ : ℂ))).intervalIntegrable _ _
  · intro a _
    exact (by fun_prop : Continuous fun φ : ℝ =>
      ∑ b ∈ range (j + 1),
        ((i.choose a : ℂ) * (j.choose b : ℂ)) *
          Complex.exp (((a : ℤ) - (b : ℤ) : ℤ) * I * (φ : ℂ))).intervalIntegrable _ _

/-- The elementary complex kernel `H(p, a, ψ, c)` with `q = 1 - p`. -/
def Hker (p a ψ c : ℝ) : ℂ :=
  let q := 1 - p
  ((q : ℂ) * Complex.exp (-((p : ℂ) * (a : ℂ) * I)) +
      (p : ℂ) * (c : ℂ) * Complex.exp ((q : ℂ) * (a : ℂ) * I)) ^ 2 -
    4 * (p : ℂ) * (q : ℂ) * (c : ℂ) * Complex.exp (((q - p : ℝ) : ℂ) * (a : ℂ) * I) *
      ((Real.sin (ψ / 2) ^ 2 : ℝ) : ℂ)

/-- Normalized 4-angle kernel `g̃(p, θ, φ, ψ₁, ψ₂)`. -/
def gTilde (p θ φ ψ₁ ψ₂ : ℝ) : ℂ :=
  let c := Real.sqrt (Real.cos (φ / 2))
  Hker p (θ / 2 + φ / 4) ψ₁ c * Hker p (θ / 2 - φ / 4) ψ₂ c

/-- Algebraic link between `Hker` and the Laplace-Legendre integrand. -/
theorem Hker_eq {p : ℝ} (hp1 : p ≠ 1) (a ψ c : ℝ) :
    let q := 1 - p
    let s := p / q
    let w : ℂ := (s : ℂ) * (c : ℂ) * Complex.exp (I * (a : ℂ))
    ((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a : ℂ) * I))) *
      (1 + w ^ 2 + 2 * w * (Real.cos ψ : ℂ)) = Hker p a ψ c := by
  intro q s w
  have hq : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp1.symm)
  have hqs : (q : ℂ) * (s : ℂ) = (p : ℂ) := by
    dsimp [s]
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hq]
  have hcos : (Real.cos ψ : ℂ) = 1 - 2 * ((Real.sin (ψ / 2) ^ 2 : ℝ) : ℂ) := by
    have hr : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (ψ / 2)
      have h2 := Real.sin_sq_add_cos_sq (ψ / 2)
      rw [show 2 * (ψ / 2) = ψ by ring] at h
      linarith
    exact_mod_cast hr
  have hexp1 : Complex.exp (-((2 : ℂ) * (p : ℂ) * (a : ℂ) * I)) =
      Complex.exp (-((p : ℂ) * (a : ℂ) * I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-((p : ℂ) * (a : ℂ) * I)) * Complex.exp (I * (a : ℂ)) =
      Complex.exp ((q : ℂ) * (a : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; dsimp [q]; push_cast; ring
  have hexp3 : Complex.exp (-((2 : ℂ) * (p : ℂ) * (a : ℂ) * I)) * Complex.exp (I * (a : ℂ)) =
      Complex.exp (((q - p : ℝ) : ℂ) * (a : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; dsimp [q]; push_cast; ring
  have hexp4 : Complex.exp (-((2 : ℂ) * (p : ℂ) * (a : ℂ) * I)) * (Complex.exp (I * (a : ℂ)) ^ 2) =
      Complex.exp ((q : ℂ) * (a : ℂ) * I) ^ 2 := by
    rw [hexp1, ← mul_pow, hexp2]
  unfold Hker
  dsimp only [w]
  rw [hcos, mul_pow, mul_pow]
  have h1 : (q : ℂ) ^ 2 * Complex.exp (-(2 * ↑p * ↑a * I)) *
      (1 + ↑s ^ 2 * ↑c ^ 2 * Complex.exp (I * ↑a) ^ 2 +
        2 * (↑s * ↑c * Complex.exp (I * ↑a)) * (1 - 2 * ↑(Real.sin (ψ / 2) ^ 2))) =
      (q : ℂ) ^ 2 * Complex.exp (-(2 * ↑p * ↑a * I)) +
      ((q : ℂ) * ↑s) ^ 2 * ↑c ^ 2 * (Complex.exp (-(2 * ↑p * ↑a * I)) * Complex.exp (I * ↑a) ^ 2) +
      2 * (q : ℂ) * ((q : ℂ) * ↑s) * ↑c * (Complex.exp (-(2 * ↑p * ↑a * I)) * Complex.exp (I * ↑a)) -
      4 * ((q : ℂ) * ↑s) * (q : ℂ) * ↑c * (Complex.exp (-(2 * ↑p * ↑a * I)) * Complex.exp (I * ↑a)) *
        ↑(Real.sin (ψ / 2) ^ 2) := by ring
  rw [h1, hqs, hexp4, hexp3, hexp1]
  have hmid : Complex.exp (-((p : ℂ) * ↑a * I)) * Complex.exp ((q : ℂ) * ↑a * I) =
      Complex.exp (((q - p : ℝ) : ℂ) * ↑a * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hmid]
  ring

/-- For `φ ∈ [-π, π]`, `(√(cos(φ/2)) * e^{i φ/4})^2 = (1 + e^{i φ}) / 2`. -/
theorem half_cos_exp_sq {φ : ℝ} (hφ1 : -Real.pi ≤ φ) (hφ2 : φ ≤ Real.pi) :
    ((Real.sqrt (Real.cos (φ / 2)) : ℂ) * Complex.exp (I * ((φ / 4 : ℝ) : ℂ))) ^ 2 =
      (1 + Complex.exp (I * (φ : ℂ))) / 2 := by
  have hcos_nn : 0 ≤ Real.cos (φ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hcos_nn, ← Complex.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℂ) * (I * ((φ / 4 : ℝ) : ℂ)) = I * ((φ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.ofReal_cos, Complex.cos]
  have h3 : (((φ / 2 : ℝ) : ℂ) * I) = I * ((φ / 2 : ℝ) : ℂ) := mul_comm _ _
  have h4 : (-((φ / 2 : ℝ) : ℂ) * I) = -(I * ((φ / 2 : ℝ) : ℂ)) := by ring
  rw [h3, h4]
  have hmul1 : Complex.exp (I * ((φ / 2 : ℝ) : ℂ)) * Complex.exp (I * ((φ / 2 : ℝ) : ℂ)) =
      Complex.exp (I * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul2 : Complex.exp (-(I * ((φ / 2 : ℝ) : ℂ))) * Complex.exp (I * ((φ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    (Complex.exp (I * ↑(φ / 2)) + Complex.exp (-(I * ↑(φ / 2)))) / 2 * Complex.exp (I * ↑(φ / 2))
        = (Complex.exp (I * ↑(φ / 2)) * Complex.exp (I * ↑(φ / 2)) +
            Complex.exp (-(I * ↑(φ / 2))) * Complex.exp (I * ↑(φ / 2))) / 2 := by ring
    _ = (Complex.exp (I * ↑φ) + 1) / 2 := by rw [hmul1, hmul2]
    _ = (1 + Complex.exp (I * ↑φ)) / 2 := by ring

/-- Exact 3-angle integral formula for `a n` evaluated at `r * e^{i θ}` (with `r = (p/(1-p))^2 / 2`). -/
theorem a_eval_eq_trig {p : ℝ} (hp1 : p ≠ 1) (θ : ℝ) (n : ℕ) :
    let q : ℝ := 1 - p
    let s : ℝ := p / q
    let r : ℝ := s ^ 2 / 2
    ((a n).map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        ((q : ℂ) ^ (4 * n) * Complex.exp (-((2 * n : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
      (1 / (2 * Real.pi : ℂ) ^ 3) *
        ∫ φ in (-Real.pi)..Real.pi, ∫ ψ₁ in (-Real.pi)..Real.pi, ∫ ψ₂ in (-Real.pi)..Real.pi,
          (gTilde p θ φ ψ₁ ψ₂) ^ n := by
  intro q s r
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  -- Step 1: evaluate `a n` as double sum
  have ha_eval :
      ((a n).map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          (n.choose i : ℂ) ^ 2 * (n.choose j : ℂ) ^ 2 * ((i + j).choose i : ℂ) *
            ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (i + j) := by
    simp only [a, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast; rfl
  -- Step 2: substitute choose_eq_fourier and pull ∫_φ out
  have ha_phi :
      ((a n).map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ φ in (-Real.pi)..Real.pi,
            (∑ i ∈ range (n + 1), (n.choose i : ℂ) ^ 2 *
                (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (I * (φ : ℂ)))) ^ i) *
            (∑ j ∈ range (n + 1), (n.choose j : ℂ) ^ 2 *
                (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (-(I * (φ : ℂ))))) ^ j) := by
    rw [ha_eval]
    have hprod (φ : ℝ) :
        (∑ i ∈ range (n + 1), (n.choose i : ℂ) ^ 2 *
            (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (I * (φ : ℂ)))) ^ i) *
        (∑ j ∈ range (n + 1), (n.choose j : ℂ) ^ 2 *
            (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (-(I * (φ : ℂ))))) ^ j) =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℂ) ^ 2 * (n.choose j : ℂ) ^ 2 *
            ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (i + j)) *
          ((1 + Complex.exp (I * (φ : ℂ))) ^ i * (1 + Complex.exp (-(I * (φ : ℂ)))) ^ j) := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hprod]
    rw [integral_finsetSum]
    · rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, choose_eq_fourier]
        ring
      · intro j _
        exact (by fun_prop : Continuous fun φ : ℝ =>
          ((n.choose i : ℂ) ^ 2 * (n.choose j : ℂ) ^ 2 *
            ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (i + j)) *
          ((1 + Complex.exp (I * (φ : ℂ))) ^ i *
            (1 + Complex.exp (-(I * (φ : ℂ)))) ^ j)).intervalIntegrable _ _
    · intro i _
      exact (by fun_prop : Continuous fun φ : ℝ =>
        ∑ j ∈ range (n + 1),
          ((n.choose i : ℂ) ^ 2 * (n.choose j : ℂ) ^ 2 *
            ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (i + j)) *
          ((1 + Complex.exp (I * (φ : ℂ))) ^ i *
            (1 + Complex.exp (-(I * (φ : ℂ)))) ^ j)).intervalIntegrable _ _
  -- Step 3: apply legendre_laplace to both inner sums for φ ∈ [-π, π]
  rw [ha_phi, mul_comm _ ((q : ℂ) ^ (4 * n) * Complex.exp _), ← mul_assoc,
    mul_comm ((q : ℂ) ^ (4 * n) * Complex.exp _), mul_assoc, ← integral_const_mul]
  have hinner : ∀ φ ∈ Set.uIcc (-Real.pi) Real.pi,
      ((q : ℂ) ^ (4 * n) * Complex.exp (-((2 * n : ℕ) * (p : ℂ) * (θ : ℂ) * I))) *
        ((∑ i ∈ range (n + 1), (n.choose i : ℂ) ^ 2 *
            (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (I * (φ : ℂ)))) ^ i) *
         (∑ j ∈ range (n + 1), (n.choose j : ℂ) ^ 2 *
            (((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (-(I * (φ : ℂ))))) ^ j)) =
      (1 / (2 * Real.pi : ℂ) ^ 2) *
        ∫ ψ₁ in (-Real.pi)..Real.pi, ∫ ψ₂ in (-Real.pi)..Real.pi,
          (gTilde p θ φ ψ₁ ψ₂) ^ n := by
    intro φ hφ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
    let c := Real.sqrt (Real.cos (φ / 2))
    let a₁ := θ / 2 + φ / 4
    let a₂ := θ / 2 - φ / 4
    let w₁ : ℂ := (s : ℂ) * (c : ℂ) * Complex.exp (I * (a₁ : ℂ))
    let w₂ : ℂ := (s : ℂ) * (c : ℂ) * Complex.exp (I * (a₂ : ℂ))
    have hw₁ : w₁ ^ 2 = ((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (I * (φ : ℂ))) := by
      have hce := half_cos_exp_sq hφ.1 hφ.2
      have hth : Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) ^ 2 = Complex.exp (I * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have ha1 : Complex.exp (I * (a₁ : ℂ)) =
          Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) * Complex.exp (I * ((φ / 4 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [a₁]; push_cast; ring
      dsimp only [w₁, r]
      rw [ha1, show (s : ℂ) * (c : ℂ) * (Complex.exp (I * ↑(θ / 2)) * Complex.exp (I * ↑(φ / 4))) =
          ((s : ℂ) * Complex.exp (I * ↑(θ / 2))) * ((c : ℂ) * Complex.exp (I * ↑(φ / 4))) by ring,
        mul_pow, mul_pow, hth, hce]
      push_cast; ring
    have hw₂ : w₂ ^ 2 = ((r : ℂ) * Complex.exp (I * (θ : ℂ))) * (1 + Complex.exp (-(I * (φ : ℂ)))) := by
      have hce := half_cos_exp_sq (φ := -φ) (by linarith [hφ.2]) (by linarith [hφ.1])
      have hcos_neg : Real.cos ((-φ) / 2) = Real.cos (φ / 2) := by
        rw [neg_div, Real.cos_neg]
      rw [hcos_neg] at hce
      have hth : Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) ^ 2 = Complex.exp (I * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have ha2 : Complex.exp (I * (a₂ : ℂ)) =
          Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) * Complex.exp (I * (((-φ) / 4 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [a₂]; push_cast; ring
      dsimp only [w₂, r]
      rw [ha2, show (s : ℂ) * (c : ℂ) * (Complex.exp (I * ↑(θ / 2)) * Complex.exp (I * ↑((-φ) / 4))) =
          ((s : ℂ) * Complex.exp (I * ↑(θ / 2))) * ((c : ℂ) * Complex.exp (I * ↑((-φ) / 4))) by ring,
        mul_pow, mul_pow, hth, hce]
      have hneg : I * ((-φ : ℝ) : ℂ) = -(I * (φ : ℂ)) := by push_cast; ring
      rw [hneg]; push_cast; ring
    simp_rw [← hw₁, ← hw₂, ← pow_mul, legendre_laplace]
    have hpow_pref :
        ((q : ℂ) ^ (4 * n) * Complex.exp (-((2 * n : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
          ((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₁ : ℂ) * I))) ^ n *
          ((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₂ : ℂ) * I))) ^ n := by
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      rw [show ((q : ℂ) ^ 2) ^ n * Complex.exp (↑n * -(2 * ↑p * ↑a₁ * I)) *
          (((q : ℂ) ^ 2) ^ n * Complex.exp (↑n * -(2 * ↑p * ↑a₂ * I))) =
          (((q : ℂ) ^ 2) ^ n * ((q : ℂ) ^ 2) ^ n) *
            (Complex.exp (↑n * -(2 * ↑p * ↑a₁ * I)) * Complex.exp (↑n * -(2 * ↑p * ↑a₂ * I))) by ring]
      rw [← pow_mul, ← pow_add, ← Complex.exp_add]
      congr 1
      · congr 1; omega
      · congr 1; dsimp [a₁, a₂]; push_cast; ring
    have hpull1 :
        ((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₁ : ℂ) * I))) ^ n *
          (∫ ψ₁ in (-Real.pi)..Real.pi, (1 + w₁ ^ 2 + 2 * w₁ * (Real.cos ψ₁ : ℂ)) ^ n) =
        ∫ ψ₁ in (-Real.pi)..Real.pi, (Hker p a₁ ψ₁ c) ^ n := by
      rw [← integral_const_mul]
      refine intervalIntegral.integral_congr fun ψ₁ _ => ?_
      rw [← mul_pow, Hker_eq hp1]
    have hpull2 :
        ((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₂ : ℂ) * I))) ^ n *
          (∫ ψ₂ in (-Real.pi)..Real.pi, (1 + w₂ ^ 2 + 2 * w₂ * (Real.cos ψ₂ : ℂ)) ^ n) =
        ∫ ψ₂ in (-Real.pi)..Real.pi, (Hker p a₂ ψ₂ c) ^ n := by
      rw [← integral_const_mul]
      refine intervalIntegral.integral_congr fun ψ₂ _ => ?_
      rw [← mul_pow, Hker_eq hp1]
    have hprod_int :
        (∫ ψ₁ in (-Real.pi)..Real.pi, (Hker p a₁ ψ₁ c) ^ n) *
          (∫ ψ₂ in (-Real.pi)..Real.pi, (Hker p a₂ ψ₂ c) ^ n) =
        ∫ ψ₁ in (-Real.pi)..Real.pi, ∫ ψ₂ in (-Real.pi)..Real.pi,
          (gTilde p θ φ ψ₁ ψ₂) ^ n := by
      rw [← integral_mul_const]
      refine intervalIntegral.integral_congr fun ψ₁ _ => ?_
      rw [← integral_const_mul]
      refine intervalIntegral.integral_congr fun ψ₂ _ => ?_
      rw [gTilde, mul_pow]
    calc
      ((q : ℂ) ^ (4 * n) * Complex.exp (-((2 * n : ℕ) * (p : ℂ) * (θ : ℂ) * I))) *
          ((1 / (2 * Real.pi : ℂ) *
              ∫ ψ₁ in (-Real.pi)..Real.pi, (1 + w₁ ^ 2 + 2 * w₁ * (Real.cos ψ₁ : ℂ)) ^ n) *
           (1 / (2 * Real.pi : ℂ) *
              ∫ ψ₂ in (-Real.pi)..Real.pi, (1 + w₂ ^ 2 + 2 * w₂ * (Real.cos ψ₂ : ℂ)) ^ n))
          = (1 / (2 * Real.pi : ℂ) ^ 2) *
              ((((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₁ : ℂ) * I))) ^ n *
                  ∫ ψ₁ in (-Real.pi)..Real.pi, (1 + w₁ ^ 2 + 2 * w₁ * (Real.cos ψ₁ : ℂ)) ^ n) *
               (((q : ℂ) ^ 2 * Complex.exp (-((2 : ℂ) * (p : ℂ) * (a₂ : ℂ) * I))) ^ n *
                  ∫ ψ₂ in (-Real.pi)..Real.pi, (1 + w₂ ^ 2 + 2 * w₂ * (Real.cos ψ₂ : ℂ)) ^ n)) := by
            rw [hpow_pref]; ring
      _ = (1 / (2 * Real.pi : ℂ) ^ 2) *
            ∫ ψ₁ in (-Real.pi)..Real.pi, ∫ ψ₂ in (-Real.pi)..Real.pi,
              (gTilde p θ φ ψ₁ ψ₂) ^ n := by
            rw [hpull1, hpull2, hprod_int]
  rw [intervalIntegral.integral_congr hinner, integral_const_mul]
  ring

abbrev Ang3 := ℝ × ℝ × ℝ

def Ipi : Set ℝ := Set.Icc (-Real.pi) Real.pi
def B3 : Set Ang3 := Ipi ×ˢ (Ipi ×ˢ Ipi)

def g3 (p θ : ℝ) (u : Ang3) : ℂ := gTilde p θ u.1 u.2.1 u.2.2

def gapKernel (p : ℝ) (T : ℕ) (θ : ℝ) (u v : Ang3) : ℂ :=
  (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T - 1) * (g3 p θ u - g3 p θ v) ^ 2

theorem continuous_g3 (p θ : ℝ) : Continuous (g3 p θ) := by
  unfold g3 gTilde Hker
  fun_prop

private theorem intervalIntegral_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in Ipi, f x := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  rfl

private theorem integral_B3_eq {f : Ang3 → ℂ} (hf : Continuous f) :
    (∫ φ in (-Real.pi)..Real.pi, ∫ ψ₁ in (-Real.pi)..Real.pi, ∫ ψ₂ in (-Real.pi)..Real.pi,
      f (φ, ψ₁, ψ₂)) = ∫ u in B3, f u := by
  have hcomp3 : IsCompact (Ipi ×ˢ (Ipi ×ˢ Ipi)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcomp2 : IsCompact (Ipi ×ˢ Ipi) := isCompact_Icc.prod isCompact_Icc
  simp_rw [intervalIntegral_eq_Icc]
  rw [B3, MeasureTheory.Measure.volume_eq_prod]
  have hint3 : MeasureTheory.IntegrableOn f (Ipi ×ˢ (Ipi ×ˢ Ipi))
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume) :=
    hf.continuousOn.integrableOn_compact hcomp3
  rw [MeasureTheory.setIntegral_prod f hint3]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun φ _ => ?_
  have hf2 : Continuous (fun y : ℝ × ℝ => f (φ, y.1, y.2)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  rw [MeasureTheory.Measure.volume_eq_prod]
  have hint2 : MeasureTheory.IntegrableOn (fun y : ℝ × ℝ => f (φ, y.1, y.2)) (Ipi ×ˢ Ipi)
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume) :=
    hf2.continuousOn.integrableOn_compact hcomp2
  rw [MeasureTheory.setIntegral_prod _ hint2]

set_option maxHeartbeats 800000 in
/-- Symmetrization of `a(T-1)*a(T+1) - a(T)^2` at a fixed angle `θ` over `B3 × B3`. -/
theorem gap_at_angle_eq_symm {p : ℝ} (hp1 : p ≠ 1) {T : ℕ} (hT : 0 < T) (θ : ℝ) :
    let q : ℝ := 1 - p
    let s : ℝ := p / q
    let r : ℝ := s ^ 2 / 2
    (((a (T - 1) * a (T + 1) - a T ^ 2).map (Int.castRingHom ℂ)).eval
        ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
      ((q : ℂ) ^ (8 * T) * Complex.exp (-((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I)))) =
    (1 / (2 * (2 * Real.pi : ℂ) ^ 6)) *
      ∫ u in B3, ∫ v in B3, gapKernel p T θ u v := by
  intro q s r
  have hcomp3 : IsCompact B3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcg : Continuous (g3 p θ) := continuous_g3 p θ
  have ha (n : ℕ) :
      ((a n).map (Int.castRingHom ℂ)).eval ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        ((q : ℂ) ^ (4 * n) * Complex.exp (-((2 * n : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
      (1 / (2 * Real.pi : ℂ) ^ 3) * ∫ u in B3, (g3 p θ u) ^ n := by
    rw [a_eval_eq_trig hp1 θ n]
    congr 1
    exact integral_B3_eq (f := fun u => (g3 p θ u) ^ n) (hcg.pow n)
  have hmul1 :
      ((q : ℂ) ^ (8 * T) * Complex.exp (-((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
      ((q : ℂ) ^ (4 * (T - 1)) * Complex.exp (-((2 * (T - 1) : ℕ) * (p : ℂ) * (θ : ℂ) * I))) *
      ((q : ℂ) ^ (4 * (T + 1)) * Complex.exp (-((2 * (T + 1) : ℕ) * (p : ℂ) * (θ : ℂ) * I))) := by
    rw [show (q : ℂ) ^ (4 * (T - 1)) * Complex.exp (-(↑(2 * (T - 1)) * ↑p * ↑θ * I)) *
        ((q : ℂ) ^ (4 * (T + 1)) * Complex.exp (-(↑(2 * (T + 1)) * ↑p * ↑θ * I))) =
        ((q : ℂ) ^ (4 * (T - 1)) * (q : ℂ) ^ (4 * (T + 1))) *
          (Complex.exp (-(↑(2 * (T - 1)) * ↑p * ↑θ * I)) *
            Complex.exp (-(↑(2 * (T + 1)) * ↑p * ↑θ * I))) by ring,
      ← pow_add, ← Complex.exp_add]
    congr 1
    · congr 1; omega
    · congr 1
      have hnat : (2 * (T - 1) : ℕ) + (2 * (T + 1) : ℕ) = (4 * T : ℕ) := by omega
      have hcast : ((2 * (T - 1) : ℕ) : ℂ) + ((2 * (T + 1) : ℕ) : ℂ) = ((4 * T : ℕ) : ℂ) := by
        exact_mod_cast hnat
      rw [← hcast]; ring
  have hmul2 :
      ((q : ℂ) ^ (8 * T) * Complex.exp (-((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
      ((q : ℂ) ^ (4 * T) * Complex.exp (-((2 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I))) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    · congr 1; omega
    · congr 1; push_cast; ring
  have hpoly :
      ((a (T - 1) * a (T + 1) - a T ^ 2).map (Int.castRingHom ℂ)).eval
          ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        ((q : ℂ) ^ (8 * T) * Complex.exp (-((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I))) =
      (1 / (2 * Real.pi : ℂ) ^ 6) *
        ((∫ u in B3, (g3 p θ u) ^ (T - 1)) * (∫ v in B3, (g3 p θ v) ^ (T + 1)) -
          (∫ u in B3, (g3 p θ u) ^ T) * (∫ v in B3, (g3 p θ v) ^ T)) := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, sub_mul]
    conv_lhs => arg 1; rw [hmul1, mul_mul_mul_comm, ha (T - 1), ha (T + 1)]
    conv_lhs => arg 2; rw [hmul2, ← mul_pow, ha T, pow_two]
    ring
  rw [hpoly]
  have hint3 (n : ℕ) : MeasureTheory.IntegrableOn (fun u => (g3 p θ u) ^ n) B3 :=
    (hcg.pow n).continuousOn.integrableOn_compact hcomp3
  have hinner (u : Ang3) :
      (∫ v in B3, gapKernel p T θ u v) =
        (g3 p θ u) ^ (T + 1) * (∫ v in B3, (g3 p θ v) ^ (T - 1)) +
        (g3 p θ u) ^ (T - 1) * (∫ v in B3, (g3 p θ v) ^ (T + 1)) -
        2 * ((g3 p θ u) ^ T * (∫ v in B3, (g3 p θ v) ^ T)) := by
    have hpt (v : Ang3) :
        gapKernel p T θ u v =
          (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1) +
          (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1) -
          2 * ((g3 p θ u) ^ T * (g3 p θ v) ^ T) := by
      unfold gapKernel
      have h1 : T - 1 + 1 = T := by omega
      have h2 : T - 1 + 2 = T + 1 := by omega
      calc
        (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T - 1) * (g3 p θ u - g3 p θ v) ^ 2
            = (g3 p θ u) ^ (T - 1) * (g3 p θ u) ^ 2 * (g3 p θ v) ^ (T - 1) +
              (g3 p θ u) ^ (T - 1) * ((g3 p θ v) ^ (T - 1) * (g3 p θ v) ^ 2) -
              2 * (((g3 p θ u) ^ (T - 1) * g3 p θ u) *
                ((g3 p θ v) ^ (T - 1) * g3 p θ v)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, ← pow_succ, ← pow_succ, h1, h2]
    simp_rw [hpt]
    have hi1 : MeasureTheory.IntegrableOn (fun v => (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1)) B3 :=
      (hint3 (T - 1)).const_mul _
    have hi2 : MeasureTheory.IntegrableOn (fun v => (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1)) B3 :=
      (hint3 (T + 1)).const_mul _
    have hi3 : MeasureTheory.IntegrableOn (fun v => 2 * ((g3 p θ u) ^ T * (g3 p θ v) ^ T)) B3 :=
      ((hint3 T).const_mul _).const_mul 2
    have hi12 : MeasureTheory.IntegrableOn
        (fun v => (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1) +
          (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1)) B3 := hi1.add hi2
    rw [MeasureTheory.integral_sub hi12 hi3,
      MeasureTheory.integral_add hi1 hi2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  simp_rw [hinner]
  have ho1 : MeasureTheory.IntegrableOn (fun u => (g3 p θ u) ^ (T + 1) * ∫ v in B3, (g3 p θ v) ^ (T - 1)) B3 :=
    (hint3 (T + 1)).mul_const _
  have ho2 : MeasureTheory.IntegrableOn (fun u => (g3 p θ u) ^ (T - 1) * ∫ v in B3, (g3 p θ v) ^ (T + 1)) B3 :=
    (hint3 (T - 1)).mul_const _
  have ho3 : MeasureTheory.IntegrableOn (fun u => 2 * ((g3 p θ u) ^ T * ∫ v in B3, (g3 p θ v) ^ T)) B3 :=
    ((hint3 T).mul_const _).const_mul 2
  have ho12 : MeasureTheory.IntegrableOn
      (fun u => (g3 p θ u) ^ (T + 1) * (∫ v in B3, (g3 p θ v) ^ (T - 1)) +
        (g3 p θ u) ^ (T - 1) * (∫ v in B3, (g3 p θ v) ^ (T + 1))) B3 := ho1.add ho2
  rw [MeasureTheory.integral_sub ho12 ho3,
    MeasureTheory.integral_add ho1 ho2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
  ring

set_option maxHeartbeats 800000 in
/-- Master reduction for `H1`: to prove the coefficient gap is nonnegative, it suffices to prove
the iterated real trigonometric integral `∫ θ in Ipi, ∫ u in B3, ∫ v in B3, (gapKernel p T θ u v).re`
is nonnegative. -/
theorem gap_nonneg_of_trig7_integral {T m : ℕ} (hT : 0 < T) (hm0 : 0 < m) (hm4 : m < 4 * T) :
    let p : ℝ := (m : ℝ) / (4 * T)
    0 ≤ (∫ θ in Ipi, ∫ u in B3, ∫ v in B3, (gapKernel p T θ u v).re) →
    0 ≤ (a (T - 1) * a (T + 1) - a T ^ 2).coeff m := by
  intro p hint_nn
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    exact_mod_cast hm4
  have hq0 : 0 < 1 - p := by linarith
  let q : ℝ := 1 - p
  let s : ℝ := p / q
  let r : ℝ := s ^ 2 / 2
  have hr0 : 0 < r := by dsimp [r, s]; positivity
  have hcomp3 : IsCompact B3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h7 :
      (((a (T - 1) * a (T + 1) - a T ^ 2).coeff m : ℂ) * (r : ℂ) ^ m) * (q : ℂ) ^ (8 * T) =
        (1 / (2 * (2 * Real.pi : ℂ) ^ 7)) *
          ∫ θ in Ipi, ∫ u in B3, ∫ v in B3, gapKernel p T θ u v := by
    rw [poly_coeff_eq_fourier (a (T - 1) * a (T + 1) - a T ^ 2) r m]
    rw [mul_comm _ ((q : ℂ) ^ (8 * T)), ← mul_assoc, mul_comm ((q : ℂ) ^ (8 * T)), mul_assoc,
      ← integral_const_mul]
    have hcongr : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        (q : ℂ) ^ (8 * T) *
          (((a (T - 1) * a (T + 1) - a T ^ 2).map (Int.castRingHom ℂ)).eval
              ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
            Complex.exp (-((m : ℂ) * I * (θ : ℂ)))) =
        (1 / (2 * (2 * Real.pi : ℂ) ^ 6)) *
          ∫ u in B3, ∫ v in B3, gapKernel p T θ u v := by
      intro θ _
      have hm_eq : (m : ℂ) = ((4 * T : ℕ) : ℂ) * (p : ℂ) := by
        dsimp [p]
        have hT' : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
        push_cast
        field_simp [hT']
      have hexp_eq : -((m : ℂ) * I * (θ : ℂ)) = -((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I) := by
        rw [hm_eq]; ring
      rw [hexp_eq, mul_left_comm]
      exact gap_at_angle_eq_symm hp1.ne hT θ
    rw [intervalIntegral.integral_congr hcongr, integral_const_mul, intervalIntegral_eq_Icc]
    ring
  have hre := congrArg Complex.re h7
  have hre_lhs :
      ((((a (T - 1) * a (T + 1) - a T ^ 2).coeff m : ℂ) * (r : ℂ) ^ m) * (q : ℂ) ^ (8 * T)).re =
        (((a (T - 1) * a (T + 1) - a T ^ 2).coeff m : ℝ) * r ^ m) * q ^ (8 * T) := by
    norm_cast
  have hcont_uv (θ : ℝ) : Continuous (fun u : Ang3 => ∫ v in B3, gapKernel p T θ u v) := by
    -- Express via the polynomial formula from gap_at_angle_eq_symm or continuity of g3:
    have hcg : Continuous (g3 p θ) := continuous_g3 p θ
    have hint3 (n : ℕ) : MeasureTheory.IntegrableOn (fun v => (g3 p θ v) ^ n) B3 :=
      (hcg.pow n).continuousOn.integrableOn_compact hcomp3
    have hrewrite : (fun u : Ang3 => ∫ v in B3, gapKernel p T θ u v) =
        fun u : Ang3 =>
          (g3 p θ u) ^ (T + 1) * (∫ v in B3, (g3 p θ v) ^ (T - 1)) +
          (g3 p θ u) ^ (T - 1) * (∫ v in B3, (g3 p θ v) ^ (T + 1)) -
          2 * ((g3 p θ u) ^ T * (∫ v in B3, (g3 p θ v) ^ T)) := by
      ext u
      have hpt (v : Ang3) :
          gapKernel p T θ u v =
            (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1) +
            (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1) -
            2 * ((g3 p θ u) ^ T * (g3 p θ v) ^ T) := by
        unfold gapKernel
        have h1 : T - 1 + 1 = T := by omega
        have h2 : T - 1 + 2 = T + 1 := by omega
        calc
          (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T - 1) * (g3 p θ u - g3 p θ v) ^ 2
              = (g3 p θ u) ^ (T - 1) * (g3 p θ u) ^ 2 * (g3 p θ v) ^ (T - 1) +
                (g3 p θ u) ^ (T - 1) * ((g3 p θ v) ^ (T - 1) * (g3 p θ v) ^ 2) -
                2 * (((g3 p θ u) ^ (T - 1) * g3 p θ u) *
                  ((g3 p θ v) ^ (T - 1) * g3 p θ v)) := by ring
          _ = _ := by rw [← pow_add, ← pow_add, ← pow_succ, ← pow_succ, h1, h2]
      simp_rw [hpt]
      have hi1 : MeasureTheory.IntegrableOn (fun v => (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1)) B3 :=
        (hint3 (T - 1)).const_mul _
      have hi2 : MeasureTheory.IntegrableOn (fun v => (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1)) B3 :=
        (hint3 (T + 1)).const_mul _
      have hi3 : MeasureTheory.IntegrableOn (fun v => 2 * ((g3 p θ u) ^ T * (g3 p θ v) ^ T)) B3 :=
        ((hint3 T).const_mul _).const_mul 2
      have hi12 : MeasureTheory.IntegrableOn
          (fun v => (g3 p θ u) ^ (T + 1) * (g3 p θ v) ^ (T - 1) +
            (g3 p θ u) ^ (T - 1) * (g3 p θ v) ^ (T + 1)) B3 := hi1.add hi2
      rw [MeasureTheory.integral_sub hi12 hi3,
        MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hrewrite]
    fun_prop
  have hcont_th : Continuous (fun θ : ℝ => ∫ u in B3, ∫ v in B3, gapKernel p T θ u v) := by
    have hrewrite : (fun θ : ℝ => ∫ u in B3, ∫ v in B3, gapKernel p T θ u v) =
        fun θ : ℝ =>
          (2 * (2 * Real.pi : ℂ) ^ 6) *
            (((a (T - 1) * a (T + 1) - a T ^ 2).map (Int.castRingHom ℂ)).eval
                ((r : ℂ) * Complex.exp (I * (θ : ℂ))) *
              ((q : ℂ) ^ (8 * T) * Complex.exp (-((4 * T : ℕ) * (p : ℂ) * (θ : ℂ) * I)))) := by
      ext θ
      have h := gap_at_angle_eq_symm hp1.ne hT θ
      dsimp only at h
      have hpi : (2 * (2 * Real.pi : ℂ) ^ 6) ≠ 0 :=
        mul_ne_zero two_ne_zero (pow_ne_zero 6
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      rw [h]
      field_simp [hpi]
    rw [hrewrite]
    fun_prop
  have hre_int :
      (∫ θ in Ipi, ∫ u in B3, ∫ v in B3, gapKernel p T θ u v).re =
        ∫ θ in Ipi, ∫ u in B3, ∫ v in B3, (gapKernel p T θ u v).re := by
    have hcomp1 : IsCompact Ipi := isCompact_Icc
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hcont_th.continuousOn.integrableOn_compact hcomp1)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
    rw [← Complex.reCLM.integral_comp_comm ((hcont_uv θ).continuousOn.integrableOn_compact hcomp3)]
    refine MeasureTheory.setIntegral_congr_fun
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)) fun u _ => ?_
    have hcv : Continuous (fun v : Ang3 => gapKernel p T θ u v) := by
      unfold gapKernel
      have hcg : Continuous (g3 p θ) := continuous_g3 p θ
      fun_prop
    exact (Complex.reCLM.integral_comp_comm (hcv.continuousOn.integrableOn_compact hcomp3)).symm
  have hre_rhs :
      ((1 / (2 * (2 * Real.pi : ℂ) ^ 7)) *
          ∫ θ in Ipi, ∫ u in B3, ∫ v in B3, gapKernel p T θ u v).re =
        (1 / (2 * (2 * Real.pi) ^ 7)) *
          ∫ θ in Ipi, ∫ u in B3, ∫ v in B3, (gapKernel p T θ u v).re := by
    have h1 : (1 / (2 * (2 * Real.pi : ℂ) ^ 7)) = ((1 / (2 * (2 * Real.pi) ^ 7) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_int]
  rw [hre_lhs, hre_rhs] at hre
  have hpos_scale : 0 < r ^ m * q ^ (8 * T) := by positivity
  have hnn_rhs :
      0 ≤ (1 / (2 * (2 * Real.pi) ^ 7)) *
        ∫ θ in Ipi, ∫ u in B3, ∫ v in B3, (gapKernel p T θ u v).re := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_nonneg (by positivity) hint_nn
  have hnn_real : 0 ≤ ((a (T - 1) * a (T + 1) - a T ^ 2).coeff m : ℝ) := by
    nlinarith [hre, hnn_rhs, hpos_scale]
  exact_mod_cast hnn_real

end
end Sun491762.H1

theorem OMA.solution : OMA.R_mo_491762_R2_H1_R1.H3 := by
  intro T m hT hm hl
  exact Sun491762.H1.gap_nonneg_of_trig7_integral hT hm hl
