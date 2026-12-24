import OMAReductions.R_mo_461569_R1_H3_R1_H1_R1
import Mathlib

-- Reduction mo-461569.R1.H3.R1.H1.R1.H1.R1 of step mo-461569.R1.H3.R1.H1.R1.H1
-- Credit: @mradon1337

namespace OMA.R_mo_461569_R1_H3_R1_H1_R1_H1_R1

/-!
# Odd exponent gap for MathOverflow 461569

The sieve forces b-m to be divisible by a large modulus. A Jacobi symbol
picks the 2-adic sign compatible with the 5-adic sign. Truncating the Catalan series at an
even index then gives m² < b for m ≥ 12. This is incompatible with the
logarithmic bound for the balanced element of ℤ[√10] once b > 10^36.

The two inputs below isolate the finite computation and the analytic estimate.
See LTS notes 2891599 (Catalan convolution), 2907672 and 2907950.
-/

/-- Finite covering by quadratic nonresidues. For each period L one can
sieve the indicated residue pairs using primes q ≤ 34895261 with 10^L = 1
modulo q. For each q discard a pair if the displayed residue raised to
(q-1)/2 is -1. Zero must be kept. -/
def H1 : Prop :=
  let row : ℕ → ℕ → Prop := fun L step =>
    ∀ u v : ℕ, u < L → u%2=1 → v < L → 0 < v → step ∣ v →
      ∃ q : ℕ, (10:ZMod q)^L = 1 ∧
        ¬ IsSquare ((10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4)
  let periods : List ℕ :=
    [5,11,13,17,19,23,29,31,37,41,47,53,61,67,79,89,97,101,103,109,131].map
      (fun p : ℕ => 420*p)
  row 420 4 ∧ ∀ L ∈ periods, row L 420

/-- A special case of the real three-logarithm bound of Matveev.
See E. F. Bravo, J. J. Bravo and F. Luca, Theorem 2.2, Fibonacci Quarterly 52 (2014).
Use the unit 19+6√10, the integer 10 and (u+v√10)/(4√10), with exponents
j, -s and 1, degree 2, B = b, and height parameters 4, 5 and 8m. -/
def H2 : Prop :=
  ∀ (u v : ℤ) (m b j s : ℕ),
    3 ≤ m → 1 ≤ b → j ≤ b → s ≤ b →
    1 ≤ (u:ℝ) + v*Real.sqrt 10 → (u:ℝ) + v*Real.sqrt 10 < 38 →
    1 ≤ (u:ℝ) - v*Real.sqrt 10 →
    ((u:ℝ)+v*Real.sqrt 10)*((u:ℝ)-v*Real.sqrt 10) ≤ 2*10^(2*m) →
    let δ := ((19 + 6*Real.sqrt 10)^j / 10^s) * (((u:ℝ)+v*Real.sqrt 10)/(4*Real.sqrt 10)) - 1
    0 < δ → -(2*10^14*(m:ℝ)*(1+Real.log b)) < Real.log δ

open scoped NumberTheorySymbols

/-- The factor 2t+1+10^m/2 cannot be 31 modulo 40. -/
theorem jacobi_obstruction (y b : ℕ) (hy : y % 40 = 31) (hb : b % 2 = 1)
    (hd : y ∣ 10^b + 1) : False := by
  have neg : J(-10 | y) = -1 := by
    have yo : Odd y := by rw [Nat.odd_iff]; omega
    rw [jacobiSym.mod_right (-10) yo]
    change J(-10 | y % 40) = -1
    rw [hy]
    norm_num
  have hz : (10 : ZMod y)^b + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (10^b + 1) y).2 hd
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one neg
  refine ⟨(10 : ZMod y)^((b+1)/2), ?_⟩
  rw [← pow_add, show (b+1)/2 + (b+1)/2 = b+1 by omega, pow_succ]
  push_cast
  rw [eq_neg_of_add_eq_zero_left hz]
  ring

/-- Use the factorization of (2t+1)²-u² to recover the same sign at 2 and 5. -/
theorem choose_sign (t u b : ℕ) (hb : b % 2 = 1)
    (ht : 5 ∣ t) (hu : 40 ∣ u) (h4 : 4 ∣ t*(t+1))
    (he : (2*t+1)^2 = u^2 + 10^b + 1) : 2 ∣ t := by
  by_contra hn
  have ho : Odd t := by rw [Nat.odd_iff]; omega
  have hc : Nat.Coprime 4 t := (Nat.coprime_two_left.mpr ho).pow_left 2
  have h4' : 4 ∣ t+1 := hc.dvd_of_dvd_mul_left h4
  have hle : u ≤ 2*t+1 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [he]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  apply jacobi_obstruction (2*t+1+u) b (by omega) hb
  refine ⟨2*t+1-u, ?_⟩
  zify [hle] at he ⊢
  linarith

/-- A direct logarithmic comparison at the cutoff 10^36. -/
theorem log_barrier (B : ℝ) (hB : 10^36 < B) :
    2 * 10^14 * (1 + Real.log B) < Real.sqrt B := by
  have p : 0 < B := by linarith
  have s := Real.sq_sqrt p.le
  have sp := Real.sqrt_pos.2 p
  have sl : (10 : ℝ)^18 < Real.sqrt B := by nlinarith
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt B / 10^18 by positivity)
  rw [Real.log_div sp.ne' (by norm_num), Real.log_sqrt p.le, Real.log_pow] at h
  have h10 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
  norm_num at h
  linarith

/-- The analytic estimate from Matveev and the two arithmetic bounds conflict. -/
theorem final_contradiction (m b : ℕ) (hm : 0 < m)
    (hs : 10^36 < b) (hq : m^2 < b)
    (hlog : (b : ℝ) < 2 * 10^14 * m * (1 + Real.log b)) : False := by
  have hv : (10:ℝ)^36 < b := by exact_mod_cast hs
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hq' : (m:ℝ)^2 < b := by exact_mod_cast hq
  have s := Real.sq_sqrt (show (0:ℝ) ≤ b by positivity)
  have hc := mul_lt_mul_of_pos_left (log_barrier (b:ℝ) hv) hm'
  nlinarith [sq_nonneg ((m:ℝ) - Real.sqrt b)]

section
open PowerSeries
open scoped Polynomial

/-- The first k coefficients already solve the Catalan identity modulo X^k. -/
theorem truncation (k : ℕ) :
    trunc k ((((trunc k catalanSeries) ^ 2 * Polynomial.X + 1 : ℕ[X]) : PowerSeries ℕ)) =
      trunc k catalanSeries := by
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_one, map_add]
  rw [← trunc_trunc_mul ((↑(trunc k catalanSeries) : PowerSeries ℕ) ^ 2) X (n := k),
      trunc_trunc_pow, trunc_trunc_mul, ← map_add, catalanSeries_sq_mul_X_add_one]

theorem poly_div (k : ℕ) :
    (Polynomial.X : ℤ[X]) ^ k ∣
      ((trunc k catalanSeries).map (Nat.castRingHom ℤ)) ^ 2 * Polynomial.X + 1 -
      ((trunc k catalanSeries).map (Nat.castRingHom ℤ)) := by
  let R : ℕ[X] := (trunc k catalanSeries) ^ 2 * Polynomial.X + 1
  have hr : R.map (Nat.castRingHom ℤ) =
      ((trunc k catalanSeries).map (Nat.castRingHom ℤ)) ^ 2 * Polynomial.X + 1 := by
    simp [R]
  rw [← hr, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_map, Polynomial.coeff_map]
  have h : (trunc k (R : PowerSeries ℕ)) = (trunc k catalanSeries) := truncation k
  have hv := congrArg (fun p : ℕ[X] => p.coeff d) h
  simp only [coeff_trunc, if_pos hd, Polynomial.coeff_coe] at hv
  rw [hv, coeff_trunc, if_pos hd]

theorem T_sum (U : ℤ) (k : ℕ) :
    U * ((trunc k catalanSeries).map (Nat.castRingHom ℤ)).eval (-U) =
      U * ∑ i ∈ Finset.range k, (catalan i : ℤ) * (-U) ^ i := by
  rw [Polynomial.eval_map, eval₂_trunc_eq_sum_range]
  simp

/-- This identity is in the integers, including for negative T. -/
theorem catalan_congruence (U : ℤ) (k : ℕ) :
    let T := (U * ∑ i ∈ Finset.range k, (catalan i : ℤ) * (-U) ^ i)
    U^(k+1) ∣ T * (T + 1) - U := by
  dsimp only
  rw [← T_sum]
  obtain ⟨q,hq⟩ := poly_div k
  have h := congrArg (Polynomial.eval (-U)) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] at h
  refine ⟨-((-1)^k * q.eval (-U)), ?_⟩
  rw [show (-U)^k = (-1:ℤ)^k * U^k by rw [← mul_pow]; simp] at h
  rw [pow_succ]
  linear_combination -U * h

theorem cat_mono (n : ℕ) : catalan n ≤ catalan (n+1) := by
  rw [catalan_succ]
  simpa [catalan_zero] using Finset.single_le_sum
    (f := fun i : Fin (n+1) => catalan i.val * catalan (n - i.val))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (n+1)))

theorem cat_pos (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih => exact lt_of_lt_of_le ih (cat_mono n)

theorem cat_bounds (U : ℤ) (hu : 1 < U) (n : ℕ) :
    0 < (-1:ℤ)^n * (U * ∑ i ∈ Finset.range (n+1), (catalan i : ℤ) * (-U) ^ i) ∧
    (-1:ℤ)^n * (U * ∑ i ∈ Finset.range (n+1), (catalan i : ℤ) * (-U) ^ i) ≤ (catalan n : ℤ) * U^(n+1) := by
  have hp : 0 < U := by omega
  induction n with
  | zero => simp [catalan_zero, hp]
  | succ n ih =>
    have step : (-1:ℤ)^(n+1) * (U * ∑ i ∈ Finset.range (n+1+1), (catalan i : ℤ) * (-U) ^ i) =
        (catalan (n+1):ℤ) * U^(n+1+1) - (-1:ℤ)^n * (U * ∑ i ∈ Finset.range (n+1), (catalan i : ℤ) * (-U) ^ i) := by
      rw [Finset.sum_range_succ]
      have hmul : (-1:ℤ)^(n+1)*(-U)^(n+1) = U^(n+1) := by rw [← mul_pow]; simp
      have hsgn : (-1:ℤ)^(n+1) = -((-1:ℤ)^n) := by rw [pow_succ]; ring
      rw [hsgn] at hmul ⊢
      linear_combination U * (catalan (n+1):ℤ) * hmul
    have hc : (catalan n:ℤ) ≤ catalan (n+1) := by exact_mod_cast cat_mono n
    have hpos : (0:ℤ) < catalan (n+1) := by exact_mod_cast cat_pos (n+1)
    have hlt : (catalan n:ℤ) * U^(n+1) < (catalan (n+1):ℤ) * U^(n+1+1) := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [pow_succ U (n+1)]
      exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right (by positivity) hu) hpos
    rw [step]
    omega

end

/-- If the Catalan truncation is negative but both magnitudes are small,
the congruence cannot hold. -/
theorem exclusion (U t : ℤ) (k : ℕ) (hu : 1 < U) (ht : 0 < t)
    (htd : U ∣ t) (hk : k % 2 = 0) (hk0 : 0 < k)
    (hd : U^(k+1) ∣ t*(t+1) - U) (hst : 2*t < U^(k+1)) (hsk : 2*4^k < U) :
    False := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  change 2*t < U^(j+1+1) at hst
  have so : Odd j := by rw [Nat.odd_iff]; omega
  let T := (U * ∑ i ∈ Finset.range (j+1), (catalan i : ℤ) * (-U) ^ i)
  have bnd : 0 < (-1:ℤ)^j * T ∧ (-1:ℤ)^j * T ≤ (catalan j : ℤ) * U^(j+1) :=
    cat_bounds U hu j
  rw [so.neg_one_pow, neg_one_mul] at bnd
  have hcat : (catalan j:ℤ) ≤ 4^j := by
    exact_mod_cast (show catalan j ≤ 4^j by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow j))
  have small : 2 * -T < U^(j+1+1) := by
    have hu' : 0 < U := by omega
    rw [pow_succ 4 j] at hsk
    have h1 : 2 * (catalan j:ℤ) < U := by omega
    rw [pow_succ U (j+1)]
    linarith [mul_lt_mul_of_pos_right h1 (show 0 < U^(j+1) by positivity)]
  have sumdvd : U ∣ t+T := dvd_add htd (by unfold T; exact dvd_mul_right _ _)
  obtain ⟨w, hw⟩ := sumdvd
  have cp : IsCoprime U (t+T+1) := by
    refine ⟨-w, 1, ?_⟩
    rw [hw]
    ring
  have hdiff : U^(j+1+1) ∣ (t-T) * (t+T+1) := by
    rw [show (t-T) * (t+T+1) =
      t*(t+1) - U - (T*(T+1)-U) by ring]
    exact dvd_sub hd (catalan_congruence U (j+1))
  have hlast := (cp.pow_left.dvd_of_dvd_mul_right hdiff)
  have hle := Int.le_of_dvd (show 0 < t-T by omega) hlast
  omega

/-- Tight enough integral rounding for the Catalan truncation. -/
theorem pick_index (m b : ℕ) (hm : 12 ≤ m) (hlo : 6*m ≤ b) (hhi : b ≤ m^2) :
    ∃ k : ℕ, 0 < k ∧ k%2=0 ∧ b ≤ 4*m*k+2*m ∧ 2*m*(k+1) ≤ b ∧ 2*(k+1) ≤ m := by
  let r := (b-2*m-1)/(8*m)
  have he : b-2*m-1 = (b-2*m-1)%(8*m) + 8*m*r := (Nat.mod_add_div _ _).symm
  have hr := Nat.mod_lt (b-2*m-1) (show 0<8*m by omega)
  have low : 2*m + 8*m*r < b := by omega
  have high : b ≤ 2*m + 8*m*r + 8*m := by omega
  refine ⟨2*r+2, by omega, by omega, by nlinarith, ?_, ?_⟩
  · by_cases h : r = 0
    · rw [h]; nlinarith
    · nlinarith [Nat.mul_le_mul_left m (Nat.pos_of_ne_zero h)]
  · by_contra! h
    nlinarith [Nat.mul_le_mul_left m h, Nat.mul_le_mul_left m hm]

theorem powers (U m k b : ℕ) (hu : 16*U = 10^(2*m)) (hm : 12 ≤ m)
    (hk : 2*(k+1) ≤ m) (hb : b ≤ 4*m*k+2*m) :
    2*4^k < U ∧ 2*10^(2*m*k+m) < U^(k+1) ∧ 10^b ≤ (10^(2*m*k+m))^2 := by
  have h16 : 16^(k+1) ≤ 4^m := by
    calc
      _ = 4^(2*(k+1)) := by rw [pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  have h4 : 2*4^m < 10^m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
    calc
      _ ≤ 2^m * 4^m := Nat.mul_le_mul_right _ (by simpa using this)
      _ = 8^m := by rw [← mul_pow]; norm_num
      _ < _ := (Nat.pow_lt_pow_iff_left (by omega : m ≠ 0)).mpr (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have hs : 4^k ≤ 4^m := Nat.pow_le_pow_right (by decide) (by omega)
    have h10 : 10^(2*m) = 10^m * 10^m := by rw [two_mul, pow_add]
    have hle : 16 ≤ 10^m := le_trans (by decide : 16 ≤ 10^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    nlinarith [Nat.mul_le_mul_right (10^m) hle]
  · suffices 16^(k+1)*(2*10^(2*m*k+m)) < 16^(k+1)*U^(k+1) from Nat.lt_of_mul_lt_mul_left this
    rw [← mul_pow, hu, ← pow_mul, show 2*m*(k+1) = m + (2*m*k+m) by ring, pow_add 10 m (2*m*k+m)]
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_right (show 2*16^(k+1) < 10^m by omega) (show 0 < 10^(2*m*k+m) by positivity)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem no64 (a b : ℕ) (h : 10^a = 64 * 10^b) : False := by
  have hb : 0 < 10^b := by positivity
  have hlt : b < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a from hlt)
  rw [hj, add_assoc, pow_add, mul_comm 64] at h
  have h1 := Nat.eq_of_mul_eq_mul_left hb h
  rw [pow_add] at h1
  omega

/-- All short gaps are impossible once U divides t. -/
theorem short (U t m b : ℕ) (hm : 12 ≤ m) (hb : 2*m < b)
    (hu : 16*U = 10^(2*m)) (h4 : 4 ∣ U)
    (hc : U ∣ t) (ht : 4*(t*(t+1)) = 4*U + 10^b) :
    6*m ≤ b := by
  obtain ⟨c,rfl⟩ := hc
  have up : 0 < U := by have : 0 < 10^(2*m) := by positivity
                        omega
  have hb' : 10^b = 16*U * 10^(b-2*m) := by
    rw [hu, ← pow_add, Nat.add_sub_of_le hb.le]
  have h : U*c^2+c = 1+4*10^(b-2*m) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*U by positivity)
    rw [hb'] at ht
    nlinarith
  have h1 : c ≠ 1 := by
    intro he
    rw [he] at h
    apply no64 (2*m) (b-2*m)
    nlinarith
  have h5 : 5 ≤ c := by
    have := Nat.dvd_mul_right_of_dvd h4 (c^2)
    omega
  have hr : 2*m ≤ b-2*m := by
    by_contra! hlt
    have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (show b-2*m+1 ≤ 2*m by omega)
    rw [pow_succ] at hp
    have hh := Nat.mul_le_mul_left U (show 25 ≤ c^2 by nlinarith)
    nlinarith
  have hd : U ∣ 10^(b-2*m) := dvd_trans
    (show U ∣ 10^(2*m) by rw [← hu]; exact dvd_mul_left _ _) (Nat.pow_dvd_pow 10 hr)
  have hc : U ∣ c-1 := by
    have h' : U*c^2+(c-1) = 4*10^(b-2*m) := by omega
    have h'' : U ∣ U*c^2+(c-1) := by rw [h']; exact dvd_mul_of_dvd_right hd _
    exact (Nat.dvd_add_right (dvd_mul_right U (c^2))).mp h''
  have hcu := Nat.le_of_dvd (show 0 < c-1 by omega) hc
  by_contra! hlt
  have hle : U^2 < 10^(3*m) := by
    have hlow : U^2 ≤ U*c := by
      rw [sq]
      exact Nat.mul_le_mul_left U (by omega)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hlt.le
    have hsmall := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2*m ≤ 6*m by omega)
    apply lt_of_le_of_lt hlow
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, show 3*m*2 = 6*m by ring]
    nlinarith [show 0 < 10^(6*m) by positivity]
  have hpow : 256 * U^2 = 10^m * 10^(3*m) := by
    rw [← pow_add, show m+3*m = 2*m*2 by ring, pow_mul, ← hu]
    ring
  have h10 : 256 ≤ 10^m := le_trans (by decide : 256 ≤ 10^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  nlinarith [Nat.mul_le_mul_right (10^(3*m)) h10]

/-- Convert the square equation to the normalized product, without any modular assumptions
other than the ones in the original problem and m ≥ 12. -/
theorem normalize (x m b : ℕ) (hx : 375501 < x) (hm : 12 ≤ m)
    (hb : 2*m < b) (ho : b % 2 = 1) (hv : 5^(2*m) ∣ x-2)
    (he : x^2 = 10^(2*m)+4*10^b+4) :
    ∃ U t : ℕ, 1 < U ∧ 0 < t ∧ 16*U = 10^(2*m) ∧ 4 ∣ U ∧ U ∣ t ∧
      4*(t*(t+1)) = 4*U + 10^b := by
  let U := 2^(2*m-4)*5^(2*m)
  have hu : 16*U = 10^(2*m) := by
    unfold U
    rw [← mul_assoc, show 16 = (2:ℕ)^4 by decide, ← pow_add,
        Nat.add_sub_of_le (by omega : 4 ≤ 2*m), ← mul_pow]
    norm_num
  have h4 : 4 ∣ U := dvd_mul_of_dvd_left
    (Nat.pow_dvd_pow 2 (show 2 ≤ 2*m-4 by omega)) _
  have hu1 : 1 < U := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ 2*m by omega)
    omega
  have hd : 16 ∣ 10^b := dvd_trans
    (by rw [← hu]; exact dvd_mul_right _ _ : 16 ∣ 10^(2*m))
    (Nat.pow_dvd_pow 10 hb.le)
  have hmod : x^2 % 16 = 4 := by omega
  rw [Nat.pow_mod] at hmod
  have htx : x % 4 = 2 := by
    have : x%16=2 ∨ x%16=6 ∨ x%16=10 ∨ x%16=14 := by
      have hh := Nat.mod_lt x (by decide : 0 < 16)
      have enum : ∀ i : Fin 16, i.val^2 % 16 = 4 →
          i.val=2 ∨ i.val=6 ∨ i.val=10 ∨ i.val=14 := by decide
      exact enum ⟨x%16,hh⟩ hmod
    omega
  let t := x/4
  have xt : x = 4*t+2 := by unfold t; omega
  have tp : 0 < t := by omega
  have ht : 4*(t*(t+1)) = 4*U + 10^b := by
    rw [xt] at he
    linarith
  have prv : 5^(2*m) ∣ t := by
    have hv' : 5^(2*m) ∣ t*4 := by rw [show t*4 = x-2 by omega]; exact hv
    exact ((by decide : Nat.Coprime 5 4).pow_left (2*m)).dvd_of_dvd_mul_right hv'
  have ut : U ∣ t*(t+1) := by
    have d1 : 4*U ∣ 10^b := dvd_trans
      (by rw [← hu]; exact ⟨4, by ring⟩ : 4*U ∣ 10^(2*m)) (Nat.pow_dvd_pow 10 hb.le)
    have d2 : 4*U ∣ 4*(t*(t+1)) := by rw [ht]; exact dvd_add (dvd_refl _) d1
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp d2
  obtain ⟨u, hmu⟩ : 80 ∣ 10^m :=
    dvd_trans (by decide : 80 ∣ 10^4) (Nat.pow_dvd_pow 10 (by omega))
  have hv40 : 10^(2*m) = (80*u)^2 := by rw [mul_comm 2 m, pow_mul, hmu]
  have he2 : (2*t+1)^2 = (40*u)^2 + 10^b + 1 := by
    rw [xt, hv40] at he
    linarith
  have et : 2 ∣ t := choose_sign t (40*u) b ho
    (dvd_trans (by simpa using Nat.pow_dvd_pow 5 (show 1 ≤ 2*m by omega) : 5 ∣ 5^(2*m)) prv)
    (dvd_mul_right _ _) (dvd_trans h4 ut) he2
  have cp : Nat.Coprime (2^(2*m-4)) (t+1) :=
    (Nat.coprime_two_left.mpr (by rw [Nat.odd_iff]; omega)).pow_left _
  have p2 := cp.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ (5^(2*m))) ut)
  exact ⟨U,t,hu1,tp,hu,h4,(((by decide : Nat.Coprime 2 5).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd p2 prv,ht⟩

/-- Arithmetic lower bound. No sieve or logarithm theorem is used. -/
theorem quadratic_gap (x m b : ℕ) (hx : 375501 < x) (hm : 12 ≤ m)
    (hb : 2*m < b) (ho : b % 2 = 1) (hv : 5^(2*m) ∣ x-2)
    (he : x^2 = 10^(2*m)+4*10^b+4) : m^2 < b := by
  by_contra! hhi
  obtain ⟨U,t,hu1,htp,hu,h4,hd,ht⟩ := normalize x m b hx hm hb ho hv he
  have hlo := short U t m b hm hb hu h4 hd ht
  obtain ⟨k,hk,hke,hb1,hb2,hkm⟩ := pick_index m b hm hlo hhi
  obtain ⟨hs1,hs2,hs3⟩ := powers U m k b hu hm hkm hb1
  have hc : 16*U ≤ 10^b := by
    rw [hu]
    exact Nat.pow_le_pow_right (by decide) hb.le
  have hp : t < 10^(2*m*k+m) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith
  have ht2 : 2*t < U^(k+1) := by omega
  have hd1 : 4*U^(k+1) ∣ 10^b := by
    apply dvd_trans _ (Nat.pow_dvd_pow 10 hb2)
    rw [pow_mul, ← hu, mul_pow]
    exact mul_dvd_mul_right
      (dvd_trans (by decide : 4 ∣ 16^1) (Nat.pow_dvd_pow 16 (by omega))) _
  obtain ⟨w, hw⟩ := hd1
  have nd : t*(t+1) = U + U^(k+1)*w := by rw [hw] at ht; nlinarith
  have divided : (U:ℤ)^(k+1) ∣ (t:ℤ)*(t+1)-U := by
    refine ⟨w, ?_⟩
    have nd' : (t:ℤ)*(t+1) = U + (U:ℤ)^(k+1)*w := by exact_mod_cast nd
    rw [nd']; ring
  exact exclusion U t k (by exact_mod_cast hu1) (by exact_mod_cast htp)
    (by exact_mod_cast hd) hke hk divided (by exact_mod_cast ht2) (by exact_mod_cast hs1)

theorem row_dvd (m d x L step : ℕ) (hm : m%2=1) (hl : 0 < L)
    (he : 2 ∣ L) (hs : step ∣ L) (hd : step ∣ d)
    (hx : x^2 = 10^(2*m) + 4*10^(m+d)+4) (cover :
      ∀ u v : ℕ, u < L → u%2=1 → v < L → 0 < v → step ∣ v →
        ∃ q : ℕ, (10:ZMod q)^L = 1 ∧
          ¬ IsSquare ((10:ZMod q)^u * ((10:ZMod q)^u + 4*(10:ZMod q)^v) + 4)) :
    L ∣ d := by
  by_contra hn
  have hv : 0 < d % L := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have hu : m % L % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ he,hm]
  have hs' : step ∣ d % L := Nat.dvd_mod_iff hs |>.mpr hd
  obtain ⟨q,hq,hw⟩ := cover (m%L) (d%L) (Nat.mod_lt _ hl) hu (Nat.mod_lt _ hl) hv hs'
  have periodic (n : ℕ) : (10:ZMod q)^(n%L) = 10^n := by
    calc
      _ = (10:ZMod q)^(n%L + L*(n/L)) := by rw [pow_add,pow_mul,hq,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have eq : (x:ZMod q)^2 = 10^(2*m)+4*10^(m+d)+4 := by
    simpa using congrArg (fun n : ℕ => (n:ZMod q)) hx
  apply hw
  refine ⟨(x:ZMod q), ?_⟩
  rw [periodic, periodic, ← sq, eq, two_mul, pow_add, pow_add]
  ring

theorem combine (d : ℕ) (ls : List ℕ) (h : ∀ L ∈ ls, L ∣ d) :
    ls.foldr Nat.lcm 1 ∣ d := by
  induction ls with
  | nil => simp
  | cons a t ih => exact Nat.lcm_dvd (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sieve_bound (cover : H1) (m d x : ℕ) (hm : m%2=1) (hd : 4 ∣ d)
    (hp : 0 < d) (hx : x^2 = 10^(2*m) + 4*10^(m+d)+4) : 10^36 < d := by
  let periods : List ℕ :=
    [5,11,13,17,19,23,29,31,37,41,47,53,61,67,79,89,97,101,103,109,131].map
      (fun p : ℕ => 420*p)
  have base := row_dvd m d x 420 4 hm (by decide) (by decide) (by decide) hd hx cover.1
  have all : ∀ L ∈ periods, L ∣ d := by
    intro L hL
    have facts : ∀ l ∈ periods, 0 < l ∧ 2 ∣ l ∧ 420 ∣ l := by unfold periods; decide
    obtain ⟨p,e,s⟩ := facts L hL
    exact row_dvd m d x L 420 hm p e s base hx (cover.2 L hL)
  have size : 10^36 < periods.foldr Nat.lcm 1 := by unfold periods; decide
  exact lt_of_lt_of_le size (Nat.le_of_dvd hp (combine d periods all))

section
open Real

theorem unit_bounds : 10 < (19 + 6*√10 : ℝ) ∧ (19 + 6*√10 : ℝ) < 38 := by
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<10)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
  constructor <;> nlinarith

theorem conjugates (x y : ℕ) (j : ℕ) :
    ∃ u v : ℤ, ((u:ℝ)+v*√10)*(19 + 6*√10 : ℝ)^j = x+(y:ℝ)*√10 ∧
       ((u:ℝ)-v*√10) = (x-(y:ℝ)*√10)*(19 + 6*√10 : ℝ)^j := by
  induction j with
  | zero => exact ⟨x, y, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    refine ⟨19*u-60*v, 19*v-6*u, ?_, ?_⟩
    · have h1 : (((19*u-60*v:ℤ):ℝ)+((19*v-6*u:ℤ):ℝ)*√10)*(19 + 6*√10 : ℝ) =
          (u:ℝ)+v*√10 := by
        push_cast
        linear_combination (114*(v:ℝ)-36*(u:ℝ)) * Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
      rw [pow_succ', ← mul_assoc, h1, hu]
    · have h2 : (((19*u-60*v:ℤ):ℝ)-((19*v-6*u:ℤ):ℝ)*√10) =
          ((u:ℝ)-v*√10)*(19 + 6*√10 : ℝ) := by
        push_cast
        linear_combination (6*(v:ℝ)) * Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
      rw [h2, hv, pow_succ, mul_assoc]

theorem reduce_logs (M : H2) (m b s x : ℕ) (hm : 3 ≤ m)
    (hb : 2*m < b) (hbs : b=2*s+1) (hx : 375501 < x)
    (he : x^2 = 10^(2*m)+4*10^b+4) :
    ((b:ℝ)-2*m)*log 10 < 2*10^14*m*(1+log b) := by
  let y := 2*10^s
  let A : ℝ := x+(y:ℝ)*√10
  let Z : ℝ := 4*10^s*√10
  have sp := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<10)
  have sqr := Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
  have hpow : (10:ℝ)^b = 10*(10^s)^2 := by rw [hbs, pow_succ', mul_comm 2 s, pow_mul]
  have zsq : Z^2 = 16*10^b := by unfold Z; rw [mul_pow,sqr,hpow]; ring
  have xeq : (x:ℝ)^2 = 10^(2*m)+4*10^b+4 := by exact_mod_cast he
  have xp : (375501:ℝ) < x := by exact_mod_cast hx
  have hal : 2*((y:ℝ)*√10) = Z := by unfold Z y; push_cast; ring
  have zp : 0 < Z := by unfold Z; positivity
  have hnorm : A*(A-Z)=10^(2*m)+4 := by
    have ax : A = x+Z/2 := by unfold A; linarith
    rw [ax]
    nlinarith only [xeq,zsq]
  have a1 : 1 ≤ A := by unfold A; linarith
  have az : Z < A := by
    have h : 0 < A*(A-Z) := by rw [hnorm]; positivity
    nlinarith only [h, a1]
  have l4 : (4:ℝ) ≤ 10^(2*m) :=
    le_trans (by norm_num : (4:ℝ) ≤ 10^1)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have cmp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hb.le
  have large := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show 2 ≤ b by omega)
  have aa : A < (10:ℝ)^b := by
    have zl : Z < 10^b/2 := by nlinarith only [large, zsq]
    nlinarith only [large, zl, hnorm, cmp, a1]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near a1 (show 1 < (19 + 6*√10 : ℝ) by linarith only [unit_bounds.1])
  have ep : 0 < (19 + 6*√10 : ℝ) := by linarith only [unit_bounds.1]
  have pj : 0 < (19 + 6*√10 : ℝ)^j := by positivity
  have jb : j ≤ b := by
    by_contra! h
    have ij := pow_le_pow_right₀ (show 1 ≤ (19 + 6*√10 : ℝ) by linarith only [unit_bounds.1]) h.le
    have ij' := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) unit_bounds.1.le b
    linarith only [ij, ij', aa, hj]
  obtain ⟨u,v,eqp,eqn⟩ := conjugates x y j
  let V : ℝ := u+v*√10
  let W : ℝ := u-v*√10
  have eqv : V*(19 + 6*√10 : ℝ)^j=A := eqp
  have eqw : W=(A-Z)*(19 + 6*√10 : ℝ)^j := by unfold W A; rw [eqn]; congr 1; linarith
  have vw : V*W=10^(2*m)+4 := by
    rw [eqw, mul_comm (A-Z), ← mul_assoc, eqv, hnorm]
  have v1 : 1 ≤ V := (mul_le_mul_iff_left₀ pj).mp (by rw [one_mul,eqv];exact hj)
  have ves : V < (19 + 6*√10 : ℝ) := (mul_lt_mul_iff_left₀ pj).mp (by rw [eqv, ← pow_succ'];exact hj')
  have v38 : V < 38 := lt_trans ves unit_bounds.2
  have w1 : 1 ≤ W := by
    have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (show 2 ≤ 2*m by omega)
    nlinarith only [hl, v38, v1, vw]
  let δ : ℝ := ((19 + 6*√10 : ℝ)^j / 10^s) * (V/(4*√10)) - 1
  have rep : δ = A/Z-1 := by
    unfold δ
    rw [← eqv]
    unfold Z
    field_simp
  have fl : 0 < δ := by rw [rep]; exact sub_pos.mpr ((one_lt_div zp).mpr az)
  have ml := M u v m b j s hm (by omega) jb (by omega) v1 v38 w1
    (by change V*W ≤ _; rw [vw]; linarith only [l4]) fl
  change -(2*10^14*(m:ℝ)*(1+log b)) < log (δ) at ml
  have small : δ * 10^b < 10^(2*m) := by
    have rep' : δ * Z = A-Z := by rw [rep]; field_simp
    have dh : δ * Z * Z < 10^(2*m)+4 := by
      rw [rep', ← hnorm, mul_comm A]
      exact mul_lt_mul_of_pos_left az (by linarith only [az])
    rw [mul_assoc, ← sq, zsq] at dh
    linarith only [dh,l4]
  have lg := Real.log_lt_log (show 0 < δ * 10^b by positivity) small
  rw [Real.log_mul fl.ne' (by positivity), Real.log_pow, Real.log_pow] at lg
  push_cast at lg
  linarith only [lg,ml]

end

/-- All the arithmetic steps connect to the target, with the finite
certificate and the three-logarithm bound stated explicitly. -/
theorem main : H1 → H2 → OMA.R_mo_461569_R1_H3_R1_H1_R1.H1 := by
  intro C M x m b hx hm ho hb hd hv he
  rw [mul_comm m 2] at hb hv he
  have he' : x^2 = 10^(2*m)+4*10^(m+(b-m))+4 := by rw [Nat.add_sub_of_le (by omega : m ≤ b), he]
  have hs := sieve_bound C m (b-m) x ho hd (by omega) he'
  have hs' : 10^36 < b := by omega
  have bo : b % 2 = 1 := by omega
  have hq : m^2 < b := by
    by_cases h : 12 ≤ m
    · exact quadratic_gap x m b hx h hb bo hv he
    · have hsmall := Nat.pow_le_pow_left (by omega : m ≤ 12) 2
      omega
  have hr := reduce_logs M m b (b/2) x hm hb (by omega) hx he
  have lg : 2 < Real.log 10 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 10)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hmb : 4*m ≤ b := by
    by_cases h : 4 ≤ m
    · nlinarith
    · omega
  have hmb' : 4*(m:ℝ) ≤ b := by exact_mod_cast hmb
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply final_contradiction m b (by omega) hs' hq
  nlinarith [mul_lt_mul_of_pos_left lg (show 0 < (b:ℝ)-2*m by linarith)]

end OMA.R_mo_461569_R1_H3_R1_H1_R1_H1_R1
