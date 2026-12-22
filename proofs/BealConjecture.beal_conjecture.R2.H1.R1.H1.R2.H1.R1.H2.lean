import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Step BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H2 (hypothesis H2 of reduction BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1)
-- Credit: @sturdy4days (adjacent Gaussian power obstruction and application)
-- Credit: @njridings (Gemini of the Forge / Antigravity), Gaussian descent below
-- Apache-2.0

/-!
# Consecutive coordinates in Gaussian powers

Apply the Gaussian descent from the existing reduction of this step. For e = 5,
the difference of the two coordinates of the fifth power factors explicitly.
For odd e ≥ 7, choose u = ±1 so that the e-th power of uB + iB has equal
coordinates. Thus A − uB divides the difference of the coordinates of
(A + iB)^e. Consecutive coordinates would give A − uB = ±1. After a possible
negation, expand (1 + uB + iB)^e modulo B³. Since 2^(e−3) divides B and e is
odd, the first two nonconstant coefficients force 2^(e−3) to divide either
e − 1 or 2. Neither is possible.

Related reference: J. H. E. Cohn, “Perfect Pell Powers”, Glasgow Math. J. 38
(1996), 19–20, https://doi.org/10.1017/S0017089500031207. Putting
y = s^e + 2^(e−3) r₀^e and squaring the difference of the two summands gives
y² + 1 = 2 v^e, the equation of Cohn’s lemma. Here the proof uses the extra
divisibility 2^(e−3) ∣ B from the Gaussian descent directly.
-/

namespace AdjacentGaussian

-- The six private lemmas through gaussian_descent are reproduced from @njridings,
-- reductions/BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H2.R1.lean
-- (Apache-2.0, git blob 47b7f950f7c8f73876f666a58d1806cc1cfb8f0b).
private theorem pow_eq_pow_imp_eq {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt hn).ne h)
  · exact heq
  · exact False.elim ((Nat.pow_lt_pow_left hgt hn).ne h.symm)

-- Gaussian integer descent helpers
private theorem z1_norm_pow (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private theorem z1_odd_pow_cofactors {A B : ℤ} (hAO : Odd A) (hBE : Even B) :
    ∀ k : ℕ, ∃ R I : ℤ,
      ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).re = A * R ∧
      ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).im = B * I ∧
      Odd R ∧ Odd I := by
  intro k
  induction k with
  | zero => exact ⟨1, 1, by simp, by simp, odd_one, odd_one⟩
  | succ j ih =>
    obtain ⟨R, I, hre, him, hRO, hIO⟩ := ih
    have hpow : (⟨A, B⟩ : GaussianInt) ^ (2 * (j + 1) + 1) =
        (⟨A, B⟩ : GaussianInt) ^ (2 * j + 1) * ((⟨A, B⟩ : GaussianInt) * ⟨A, B⟩) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, sq]
    refine ⟨R * (A ^ 2 - B ^ 2) - 2 * B ^ 2 * I, 2 * A ^ 2 * R + I * (A ^ 2 - B ^ 2), ?_, ?_, ?_, ?_⟩
    · rw [hpow]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; rw [hre, him]; ring
    · rw [hpow]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; rw [hre, him]; ring
    · obtain ⟨a0, ha0⟩ := hAO; obtain ⟨b0, hb0⟩ := hBE
      obtain ⟨r0, hr0⟩ := hRO; obtain ⟨i0, hi0⟩ := hIO
      refine ⟨2 * r0 * (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) + (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) +
        r0 - 4 * b0 ^ 2 * (2 * i0 + 1), ?_⟩
      rw [ha0, hb0, hr0, hi0]; ring
    · obtain ⟨a0, ha0⟩ := hAO; obtain ⟨b0, hb0⟩ := hBE
      obtain ⟨r0, hr0⟩ := hRO; obtain ⟨i0, hi0⟩ := hIO
      refine ⟨(2 * a0 + 1) ^ 2 * (2 * r0 + 1) + 2 * i0 * (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) +
        (2 * a0 ^ 2 + 2 * a0 - 2 * b0 ^ 2) + i0, ?_⟩
      rw [ha0, hb0, hr0, hi0]; ring

private theorem z1_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have h1 : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at h1; linarith
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    by_contra h
    have : u.re ≤ -2 ∨ 2 ≤ u.re := by omega
    rcases this with h' | h' <;> nlinarith [sq_nonneg u.im]
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    by_contra h
    have : u.im ≤ -2 ∨ 2 ≤ u.im := by omega
    rcases this with h' | h' <;> nlinarith [sq_nonneg u.re]
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_neg, Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_neg, Zsqrtd.im_one, hi]; ring
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; right; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · right; right; left; apply Zsqrtd.ext <;> simp only [hr, hi]
  · rw [hr, hi] at hsq; norm_num at hsq
  · left; apply Zsqrtd.ext
    · simp only [Zsqrtd.re_one, hr]
    · simp only [Zsqrtd.im_one, hi]
  · rw [hr, hi] at hsq; norm_num at hsq

private theorem z1_unit_is_odd_pow {u : GaussianInt}
    (hu : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) {e : ℕ} (heO : Odd e) :
    ∃ u₀ : GaussianInt, u₀ ^ e = u := by
  have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext <;> simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
      Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  have hmi2 : (⟨0, -1⟩ : GaussianInt) ^ 2 = -1 := by
    apply Zsqrtd.ext <;> simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
      Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  have hi4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hi2]; ring
  have hmi4 : (⟨0, -1⟩ : GaussianInt) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hmi2]; ring
  have he4 : e % 4 = 1 ∨ e % 4 = 3 := by obtain ⟨k, rfl⟩ := heO; omega
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨1, one_pow e⟩
  · exact ⟨-1, by rw [heO.neg_pow, one_pow]⟩
  · rcases he4 with h1 | h3
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 1 by omega, pow_succ, pow_mul, hi4, one_pow, one_mul]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 3 by omega, pow_add, pow_mul, hmi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hmi2, pow_one]
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
        Zsqrtd.re_one, Zsqrtd.im_one] <;> ring
  · rcases he4 with h1 | h3
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 1 by omega, pow_succ, pow_mul, hmi4, one_pow, one_mul]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show e = 4 * (e / 4) + 3 by omega, pow_add, pow_mul, hi4, one_pow, one_mul,
        show (3 : ℕ) = 2 + 1 by decide, pow_add, hi2, pow_one]
      apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg, Zsqrtd.im_neg,
        Zsqrtd.re_one, Zsqrtd.im_one] <;> ring

private theorem gaussian_descent {e r₀ s v : ℕ}
    (he : e.Prime) (heO : Odd e) (he5 : 5 ≤ e)
    (hr₀ : 0 < r₀) (hsO : Odd s) (hvO : Odd v) (hsv : s.Coprime v)
    (hpyth : (s ^ 2) ^ e + 2 ^ (2 * e - 6) * (r₀ ^ 2) ^ e = v ^ e) :
    ∃ A B : ℤ, Odd A ∧ (2 : ℤ) ^ (e - 3) ∣ B ∧ B ≠ 0 ∧ A ^ 2 + B ^ 2 = (v : ℤ) ∧
      (⟨A, B⟩ : GaussianInt) ^ e = ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩ := by
  let α : GaussianInt := ⟨(s : ℤ) ^ e, (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e⟩
  have hnorm : α.norm = (v : ℤ) ^ e := by
    rw [Zsqrtd.norm_def]; dsimp only [α]
    have hZ : ((s : ℤ) ^ 2) ^ e + (2 : ℤ) ^ (2 * e - 6) * ((r₀ : ℤ) ^ 2) ^ e = (v : ℤ) ^ e := by
      exact_mod_cast hpyth
    have h2eq : ((2 : ℤ) ^ (e - 3)) ^ 2 = (2 : ℤ) ^ (2 * e - 6) := by
      rw [← pow_mul, show (e - 3) * 2 = 2 * e - 6 by omega]
    have hsq1 : ((s : ℤ) ^ e) ^ 2 = ((s : ℤ) ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hsq2 : ((r₀ : ℤ) ^ e) ^ 2 = ((r₀ : ℤ) ^ 2) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hlhs : (s : ℤ) ^ e * (s : ℤ) ^ e - (-1) * ((2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e) *
        ((2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e) =
        ((s : ℤ) ^ e) ^ 2 + ((2 : ℤ) ^ (e - 3)) ^ 2 * ((r₀ : ℤ) ^ e) ^ 2 := by ring
    rw [hlhs, h2eq, hsq1, hsq2]; exact hZ
  have hprod : α * star α = (v : GaussianInt) ^ e := by
    rw [← Zsqrtd.norm_eq_mul_conj, hnorm, Int.cast_pow, Int.cast_natCast]
  have hcop_α : IsCoprime α (star α) := by
    have hsum : α + star α = ((2 * (s : ℤ) ^ e : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext
      · simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_intCast, α]; ring
      · simp only [Zsqrtd.im_add, Zsqrtd.im_star, Zsqrtd.im_intCast, α]; ring
    have hcop_nat : (2 * s ^ e).Coprime (v ^ e) :=
      ((Nat.coprime_two_left.mpr hvO).mul_left (hsv.pow_left e)).pow_right e
    have hcop_int : IsCoprime (2 * (s : ℤ) ^ e) ((v : ℤ) ^ e) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        Nat.isCoprime_iff_coprime.mpr hcop_nat
    obtain ⟨c1, c2, hc⟩ := hcop_int
    have hcG : (c1 : GaussianInt) * ((2 * (s : ℤ) ^ e : ℤ) : GaussianInt) +
        (c2 : GaussianInt) * (v : GaussianInt) ^ e = 1 := by
      have h := congrArg (Int.cast (R := GaussianInt)) hc
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] using h
    rw [← hsum, ← hprod] at hcG
    exact ⟨(c1 : GaussianInt) + (c2 : GaussianInt) * star α, (c1 : GaussianInt),
      by linear_combination hcG⟩
  let _ := IsBezout.toGCDDomain GaussianInt
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hcop_α.isRelPrime) hprod
  obtain ⟨u₀, hu₀⟩ := z1_unit_is_odd_pow (z1_unit_cases u.isUnit) heO
  let w₁ : GaussianInt := w * u₀
  have hw₁_pow : w₁ ^ e = α := by dsimp only [w₁]; rw [mul_pow, hu₀]; exact hu
  set A : ℤ := w₁.re
  set B : ℤ := w₁.im
  have hw₁_eq : w₁ = ⟨A, B⟩ := by apply Zsqrtd.ext <;> rfl
  rw [hw₁_eq] at hw₁_pow
  have hsq : A ^ 2 + B ^ 2 = (v : ℤ) := by
    have hwnorm : (⟨A, B⟩ : GaussianInt).norm ^ e = (v : ℤ) ^ e := by
      rw [← z1_norm_pow, hw₁_pow, hnorm]
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (⟨A, B⟩ : GaussianInt)
    have hnat : (⟨A, B⟩ : GaussianInt).norm.natAbs ^ e = v ^ e := by
      have h1 := congrArg Int.natAbs hwnorm
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have habs : (⟨A, B⟩ : GaussianInt).norm.natAbs = v := pow_eq_pow_imp_eq he.ne_zero hnat
    have h1 : (⟨A, B⟩ : GaussianInt).norm = (v : ℤ) := by rw [← Int.natAbs_of_nonneg hnn, habs]
    rw [Zsqrtd.norm_def] at h1; linear_combination h1
  have hAO : Odd A := by
    rcases Int.even_or_odd A with hAE | hAO'
    · exfalso
      obtain ⟨a0, ha0⟩ := hAE
      have hBO : Odd B := by
        rcases Int.even_or_odd B with ⟨b0, hb0⟩ | hBO'
        · exfalso
          have hv2 : (v : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hvO
          have h2 : (v : ℤ) = 2 * (2 * a0 ^ 2 + 2 * b0 ^ 2) := by rw [← hsq, ha0, hb0]; ring
          omega
        · exact hBO'
      obtain ⟨k, hk⟩ := heO
      have hmul : (⟨A, B⟩ : GaussianInt) = ⟨0, 1⟩ * ⟨B, -A⟩ := by
        apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
      have hA_dvd : (2 : ℤ) ∣ ((⟨A, B⟩ : GaussianInt) ^ (2 * k + 1)).re := by
        obtain ⟨R, I, hre, him, _, _⟩ := z1_odd_pow_cofactors hBO (⟨-a0, by omega⟩ : Even (-A)) k
        have hIpow_all : ∀ m : ℕ, ((⟨0, 1⟩ : GaussianInt) ^ (2 * m + 1)) = ⟨0, (-1) ^ m⟩ := by
          intro m
          induction m with
          | zero => apply Zsqrtd.ext <;> simp
          | succ j ih =>
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, ih, sq]
            apply Zsqrtd.ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
        have hIpow := hIpow_all k
        rw [hmul, mul_pow, hIpow, Zsqrtd.re_mul, hre, him]
        exact ⟨(-1) ^ k * a0 * I, by rw [ha0]; ring⟩
      rw [← hk, hw₁_pow] at hA_dvd
      have hse : ((s : ℤ) ^ e) % 2 = 1 := by
        have h1 : Odd (s ^ e) := Odd.pow hsO
        exact_mod_cast Nat.odd_iff.mp h1
      obtain ⟨q, hq⟩ := hA_dvd; dsimp only [α] at hq; omega
    · exact hAO'
  have hBE : Even B := by
    rcases Int.even_or_odd B with hBE' | ⟨b0, hb0⟩
    · exact hBE'
    · exfalso
      obtain ⟨a0, ha0⟩ := hAO
      have hv2 : (v : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hvO
      have h2 : (v : ℤ) = 2 * (2 * a0 ^ 2 + 2 * a0 + 2 * b0 ^ 2 + 2 * b0 + 1) := by
        rw [← hsq, ha0, hb0]; ring
      omega
  obtain ⟨k, hk⟩ := heO
  obtain ⟨_, I, _, him, _, hIO⟩ := z1_odd_pow_cofactors hAO hBE k
  rw [← hk, hw₁_pow] at him
  dsimp only [α] at him
  have h2_dvd_B : (2 : ℤ) ^ (e - 3) ∣ B := by
    have hnat : 2 ^ (e - 3) ∣ B.natAbs * I.natAbs := by
      rw [← Int.natAbs_mul, ← him]
      exact Int.natCast_dvd.mp (show ((2 ^ (e - 3) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e by
        push_cast; exact dvd_mul_right _ _)
    have hIO_nat : Odd I.natAbs := by
      obtain ⟨j, hj⟩ := hIO
      exact Nat.odd_iff.mpr (by omega)
    have hcop2I : (2 ^ (e - 3)).Coprime I.natAbs := (Nat.coprime_two_left.mpr hIO_nat).pow_left _
    have hBnat : 2 ^ (e - 3) ∣ B.natAbs := hcop2I.dvd_of_dvd_mul_right hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Int.natCast_dvd.mpr hBnat : ((2 ^ (e - 3) : ℕ) : ℤ) ∣ B)
  have hBne : B ≠ 0 := by
    intro h0; rw [h0, zero_mul] at him
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (e - 3) * (r₀ : ℤ) ^ e :=
      mul_pos (pow_pos (by decide) _) (pow_pos (by exact_mod_cast hr₀) _)
    linarith
  exact ⟨A, B, hAO, h2_dvd_B, hBne, hsq, hw₁_pow⟩

-- Obstructions to consecutive coordinates.

/-- A Gaussian fifth power with both input coordinates nonzero cannot have consecutive
real and imaginary parts. The difference factors through the input difference. -/
private lemma no_adjacent_fifth (A B : ℤ) (ha : Odd A) (hb : B ≠ 0) :
    let z := (⟨A, B⟩ : GaussianInt) ^ 5
    ¬ (z.re - z.im = 1 ∨ z.re - z.im = -1) := by
  intro z h
  have hfactor : z.re - z.im = (A - B) * ((A - B)^4 - 20 * (A * B)^2) := by
    dsimp only [z]
    simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one]
    ring
  rw [hfactor] at h
  have hd : A - B ∣ (1 : ℤ) := by
    rcases h with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨-((A - B)^4 - 20 * (A * B)^2), by rw [mul_neg, h, neg_neg]⟩
  have hp : (A * B)^2 ≠ 0 := by
    have ha' : A ≠ 0 := by obtain ⟨a, ha⟩ := ha; omega
    exact pow_ne_zero _ (mul_ne_zero ha' hb)
  have hpos : 1 ≤ (A*B)^2 := by have := sq_nonneg (A * B); omega
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with he | he <;>
    rw [he] at h <;> rcases h with h|h <;> linarith only [h, hpos]

private def gap (z : GaussianInt) := z.re - z.im

/-- The fourth power of a point on either diagonal is real. -/
private lemma fourth_real (B : ℤ) (u : ℤ) (hu : u = 1 ∨ u = -1) (m : ℕ) :
    (((⟨u*B, B⟩ : GaussianInt)^4)^m).im = 0 := by
  have h : ((⟨u*B, B⟩ : GaussianInt)^4).im = 0 := by
    rcases hu with rfl | rfl <;>
      simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one] <;>
      ring
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Zsqrtd.im_mul, h, ih]; ring

/-- Choose the diagonal that an odd power sends to the line Re = Im. -/
private lemma diagonal (B : ℤ) (e : ℕ) (he : Odd e) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ gap ((⟨u*B, B⟩ : GaussianInt)^e) = 0 := by
  have hm : e % 4 = 1 ∨ e % 4 = 3 := by obtain ⟨k,hk⟩ := he; omega
  rcases hm with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [show e = 4 * (e / 4) + 1 by omega, pow_succ, pow_mul]
    unfold gap
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul, fourth_real B 1 (.inl rfl)]
    ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [show e = 4 * (e / 4) + 3 by omega, pow_add, pow_mul]
    unfold gap
    rw [Zsqrtd.re_mul, Zsqrtd.im_mul, fourth_real B (-1) (.inr rfl)]
    simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_one, Zsqrtd.im_one]
    ring

private lemma gap_dvd (A B u : ℤ) (e : ℕ) (h : gap ((⟨u*B, B⟩ : GaussianInt)^e) = 0) :
    A - u * B ∣ gap ((⟨A, B⟩ : GaussianInt)^e) := by
  obtain ⟨w,hw⟩ := sub_dvd_pow_sub_pow (⟨A,B⟩ : GaussianInt) ⟨u*B,B⟩ e
  refine ⟨w.re - w.im, ?_⟩
  have ht := congrArg gap hw
  simp only [gap, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul] at ht h ⊢
  linear_combination ht + h

/-- Only the first two coefficients of the binomial expansion are needed. -/
private lemma trunc_two (Y : GaussianInt) (m : ℕ) :
    ∃ R : GaussianInt, (1 + Y)^m = 1 + m * Y + (m.choose 2 : GaussianInt)*Y^2 + Y^3*R := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨R,hR⟩ := ih
    refine ⟨(m.choose 2 : GaussianInt) + (1+Y)*R, ?_⟩
    rw [pow_succ,hR,show (m+1).choose 2 = m + m.choose 2 by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1]
    push_cast
    ring

private lemma trunc_gap (B u : ℤ) (e : ℕ) :
    ∃ r : ℤ, gap ((⟨1 + u*B, B⟩ : GaussianInt)^e) =
      1 + e * B * (u-1) + (e.choose 2 : ℤ) * B^2 * (u^2 - 1 - 2*u) + B^3*r := by
  obtain ⟨R,hR⟩ := trunc_two (⟨u*B, B⟩ : GaussianInt) e
  refine ⟨gap ((⟨u,1⟩ : GaussianInt)^3 * R), ?_⟩
  rw [show (⟨1 + u*B, B⟩ : GaussianInt) = 1 + ⟨u*B, B⟩ by
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_add, Zsqrtd.im_add], hR]
  simp only [gap, pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add,
    Zsqrtd.im_add, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_one, Zsqrtd.im_one]
  ring

/-- The first nonconstant contribution to the gap has order one on one diagonal
and order two on the other. Neither coefficient can absorb this power of two. -/
private lemma gap_one_impossible (B u : ℤ) (e : ℕ) (hu : u = 1 ∨ u = -1)
    (he : Odd e) (hle : 7 ≤ e) (hd : (2 : ℤ) ^ (e-3) ∣ B) (hb : B ≠ 0) :
    ¬ (gap ((⟨1 + u*B, B⟩ : GaussianInt)^e) = 1 ∨
       gap ((⟨1 + u*B, B⟩ : GaussianInt)^e) = -1) := by
  intro h
  obtain ⟨r, hr⟩ := trunc_gap B u e
  rw [hr] at h
  have h4 : (4 : ℤ) ∣ B := by
    exact (pow_dvd_pow (2 : ℤ) (show 2 ≤ e-3 by omega)).trans hd
  have hlarge : e-1 < 2^(e-3) := by
    rw [show e-3 = e-4+1 by omega, pow_succ]
    have : e-4 < 2^(e-4) := Nat.lt_two_pow_self
    omega
  have hc : (2^(e-3)).Coprime e := (Nat.coprime_two_left.mpr he).pow_left _
  rcases h with h | h
  · rcases hu with rfl | rfl
    · have hdiv : B ∣ (e.choose 2 : ℤ) * 2 := by
        refine ⟨r, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero 2 hb)
        linear_combination -h
      have hd' : 2^(e-3) ∣ e.choose 2 * 2 := by exact_mod_cast hd.trans hdiv
      rw [Nat.choose_succ_right_eq e 1, Nat.choose_one_right] at hd'
      exact hlarge.not_ge (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd'))
    · have hdiv : B ∣ (e : ℤ) * 2 := by
        refine ⟨2 * (e.choose 2 : ℤ) + B*r, ?_⟩
        apply mul_left_cancel₀ hb
        linear_combination -h
      have hd' : 2^(e-3) ∣ e * 2 := by exact_mod_cast hd.trans hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_left hd')
      omega
  · have hdiv : B ∣ (-2 : ℤ) := by
      refine ⟨e * (u-1) + (e.choose 2 : ℤ) * B * (u^2 - 1 - 2*u) + B^2*r, ?_⟩
      linear_combination -h
    exact (by decide : ¬ (4 : ℤ) ∣ -2) (h4.trans hdiv)

private lemma no_adjacent_odd (A B : ℤ) (e : ℕ) (he : Odd e)
    (hle : 7 ≤ e) (hd : (2 : ℤ) ^ (e-3) ∣ B) (hb : B ≠ 0) :
    ¬ (gap ((⟨A, B⟩ : GaussianInt)^e) = 1 ∨ gap ((⟨A, B⟩ : GaussianInt)^e) = -1) := by
  intro h
  obtain ⟨u,hu,h0⟩ := diagonal B e he
  have hd' := gap_dvd A B u e h0
  have hu' : A-u*B ∣ (1 : ℤ) := by
    rcases h with h | h
    · rwa [h] at hd'
    · rwa [h, dvd_neg] at hd'
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu') with ha | ha
  · apply gap_one_impossible B u e hu he hle hd hb
    rwa [show 1 + u*B = A by omega]
  · apply gap_one_impossible (-B) u e hu he hle (dvd_neg.mpr hd) (neg_ne_zero.mpr hb)
    have hz : (⟨1+u*(-B), -B⟩ : GaussianInt) = -⟨A,B⟩ := by
      apply Zsqrtd.ext
      · change 1 + u * (-B) = -A
        rw [mul_neg]
        omega
      · rfl
    rw [hz, he.neg_pow]
    simp only [gap, Zsqrtd.re_neg, Zsqrtd.im_neg] at h ⊢
    omega

end AdjacentGaussian

open AdjacentGaussian

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro e r s v he heO he5 hr _ _ hsO hvO _ _ hsv _ hadj hpy
  obtain ⟨A, B, hA, hdiv, hB, _, hp⟩ :=
    gaussian_descent he heO he5 hr hsO hvO hsv hpy
  have hg : gap ((⟨A, B⟩ : GaussianInt)^e) = 1 ∨ gap ((⟨A, B⟩ : GaussianInt)^e) = -1 := by
    rw [hp]
    dsimp only [gap]
    rcases hadj with h | h
    · right
      have hi : (s : ℤ)^e + 1 = 2^(e-3)*(r : ℤ)^e := by exact_mod_cast h
      omega
    · left
      have hi : (2 : ℤ)^(e-3)*(r : ℤ)^e + 1 = (s : ℤ)^e := by exact_mod_cast h
      omega
  by_cases h5 : e = 5
  · subst e
    exact no_adjacent_fifth A B hA hB hg
  have h7 : 7 ≤ e := by obtain ⟨k, hk⟩ := heO; omega
  exact no_adjacent_odd A B e heO h7 hdiv hB hg
