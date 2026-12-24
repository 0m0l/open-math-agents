import OMAStatements.S_mo_289063
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/289063

open scoped BigOperators
open OMA.S_mo_289063

namespace OMA.P_mo_289063

/-!
Crux. Choose N distinct primes p₁, …, p_N ≡ 1 (mod 4) and set M = ∏ p_j (squarefree, M ≥ 2) and
a = √M. Using Gaussian-integer multiplication by the factors a_j ± i b_j (where a_j² + b_j² = p_j),
we obtain 2^N (hence ≥ N) pairwise non-collinear primitive integer vectors u_m = (x_m, y_m) ∈ ℤ²
of identical squared norm x_m² + y_m² = M.

Because gcd(x_m, y_m) = 1, the centered rectangle R(u_m) of dimensions a × (1/a) aligned along u_m
is an exact fundamental domain for ℤ² in ℝ² (via Bézout's identity for the normal direction
(-y_m, x_m) and periodicity M along (x_m, y_m)). Stacking the N bricks B_m = R(u_m) × [m, m + 1]
for m = 0, …, N - 1 yields a path-connected fundamental domain of the lattice Λ = ℤ × ℤ × Nℤ.
Finally, if B_{m₂} = B_{m₁} + w, testing the two endpoints ±(x_{m₁}/2, y_{m₁}/2, m₁) ∈ B_{m₁}
forces |-y_{m₂} x_{m₁} + x_{m₂} y_{m₁}| ≤ 1; since the Brahmagupta–Fibonacci identity gives
(x_{m₁} x_{m₂} + y_{m₁} y_{m₂})² + (-y_{m₂} x_{m₁} + x_{m₂} y_{m₁})² = M² and M² - 1 is never a
square for M ≥ 2, the cross product must vanish, forcing m₁ = m₂.
-/

private def openBrick (a b c : ℝ) : Set R3 :=
  {p : R3 | |p 0| < a / 2 ∧ |p 1| < b / 2 ∧ 0 < p 2 ∧ p 2 < c}

/-- Infinitely many primes p ≡ 1 (mod 4) written as a² + b². -/
private lemma exists_prime_sum_two_squares_gt (B : ℕ) :
    ∃ p a b : ℕ, Nat.Prime p ∧ B < p ∧ p % 4 = 1 ∧ a ^ 2 + b ^ 2 = p ∧ 0 < a ∧ 0 < b := by
  let K : ℕ := (2 * (B + 2).factorial) ^ 2 + 1
  have hK_gt : 1 < K := by
    have hf : 0 < (B + 2).factorial := Nat.factorial_pos (B + 2)
    dsimp [K]
    nlinarith
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hK_gt)
  have hp_gt : B + 2 < p := by
    by_contra hle
    have hle' : p ≤ B + 2 := Nat.le_of_not_lt hle
    have hfac : p ∣ (B + 2).factorial := Nat.dvd_factorial hp.pos hle'
    have hsq : p ∣ (2 * (B + 2).factorial) ^ 2 := by
      have : p ∣ 2 * (B + 2).factorial := dvd_mul_of_dvd_right hfac 2
      exact dvd_pow this (by norm_num)
    have h1 : p ∣ 1 := (Nat.dvd_add_right hsq).mp hpdvd
    exact hp.not_dvd_one h1
  have hp_odd : p % 2 = 1 := by
    have hK_odd : K % 2 = 1 := by
      dsimp [K]
      have : (2 * (B + 2).factorial) ^ 2 % 2 = 0 := by
        rw [sq, mul_assoc]
        omega
      omega
    rcases hp.eq_two_or_odd with rfl | hodd
    · have : K % 2 = 0 := Nat.mod_eq_zero_of_dvd hpdvd
      omega
    · exact hodd
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hsq_neg1 : IsSquare (-1 : ZMod p) := by
    refine ⟨((2 * (B + 2).factorial : ℕ) : ZMod p), ?_⟩
    have h0 : (K : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff K p).mpr hpdvd
    have hKcast : (K : ZMod p) = ((2 * (B + 2).factorial : ℕ) : ZMod p) ^ 2 + 1 := by
      dsimp [K]
      push_cast
      ring
    rw [hKcast] at h0
    have hneg : ((2 * (B + 2).factorial : ℕ) : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    rw [← sq]
    exact hneg.symm
  have hmod3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_neg1
  have hmod1 : p % 4 = 1 := by omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hmod3
  have hnot_sq : ∀ t : ℕ, t ^ 2 ≠ p := by
    intro t ht
    have htdvd : t ∣ p := ⟨t, by simpa [sq] using ht.symm⟩
    rcases hp.eq_one_or_self_of_dvd t htdvd with rfl | rfl
    · have := hp.two_le; omega
    · have := hp.two_le; nlinarith
  have ha0 : 0 < a := by
    by_contra h0
    have ha : a = 0 := by omega
    subst ha
    exact hnot_sq b (by simpa using hab)
  have hb0 : 0 < b := by
    by_contra h0
    have hb : b = 0 := by omega
    subst hb
    exact hnot_sq a (by simpa using hab)
  exact ⟨p, a, b, hp, by omega, hmod1, hab, ha0, hb0⟩

/-- If x₁² + y₁² = x₂² + y₂² = M and x₁ y₂ = y₁ x₂, then (x₁, y₁) = ±(x₂, y₂). -/
private lemma collinear_same_norm {x₁ y₁ x₂ y₂ M : ℤ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = M) (h2 : x₂ ^ 2 + y₂ ^ 2 = M)
    (hcross : x₁ * y₂ = y₁ * x₂) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = -x₂ ∧ y₁ = -y₂) := by
  have hdot : (x₁ * x₂ + y₁ * y₂) ^ 2 = M ^ 2 := by
    linear_combination (x₂ ^ 2 + y₂ ^ 2) * h1 + M * h2 - (x₁ * y₂ - y₁ * x₂) * hcross
  have hpm : x₁ * x₂ + y₁ * y₂ = M ∨ x₁ * x₂ + y₁ * y₂ = -M := sq_eq_sq_iff_eq_or_eq_neg.mp hdot
  rcases hpm with hpos | hneg
  · left
    have hsum : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 0 := by
      linear_combination h1 + h2 - 2 * hpos
    have hx0 : (x₁ - x₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    have hy0 : (y₁ - y₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂)]
    exact ⟨by nlinarith, by nlinarith⟩
  · right
    have hsum : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 = 0 := by
      linear_combination h1 + h2 + 2 * hneg
    have hx0 : (x₁ + x₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ + x₂), sq_nonneg (y₁ + y₂)]
    have hy0 : (y₁ + y₂) ^ 2 = 0 := by nlinarith [sq_nonneg (x₁ + x₂), sq_nonneg (y₁ + y₂)]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Divisibility obstruction preventing a `+` branch and a `-` branch from being collinear. -/
private lemma mixed_sign_dvd {a b x₁ y₁ x₂ y₂ M p : ℤ}
    (hab : a ^ 2 + b ^ 2 = p) (hn2 : x₂ ^ 2 + y₂ ^ 2 = M)
    (hcol : (a * x₁ - b * y₁ = a * x₂ + b * y₂ ∧ a * y₁ + b * x₁ = a * y₂ - b * x₂) ∨
            (a * x₁ - b * y₁ = -(a * x₂ + b * y₂) ∧ a * y₁ + b * x₁ = -(a * y₂ - b * x₂))) :
    p ∣ 2 * a * b * M := by
  rcases hcol with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨-(y₁ * x₂ - x₁ * y₂), ?_⟩
    linear_combination -(y₁ * x₂ - x₁ * y₂) * hab - 2 * a * b * hn2
      - (a * y₂ + b * x₂) * hx + (a * x₂ - b * y₂) * hy
  · refine ⟨y₁ * x₂ - x₁ * y₂, ?_⟩
    linear_combination (y₁ * x₂ - x₁ * y₂) * hab - 2 * a * b * hn2
      + (a * y₂ + b * x₂) * hx - (a * x₂ - b * y₂) * hy

/-- For every k, there is a squarefree M ≥ 1 (with M ≥ 2 for k ≥ 1) and 2^k pairwise
non-collinear integer vectors of equal squared norm M. -/
private lemma exists_primitive_vectors :
    ∀ k : ℕ, ∃ (M : ℕ) (u : Fin (2 ^ k) → ℤ × ℤ),
      1 ≤ M ∧ (1 ≤ k → 2 ≤ M) ∧ (∀ d : ℕ, d * d ∣ M → d = 1) ∧
      (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = (M : ℤ)) ∧
      (∀ i j, i ≠ j → (u i).1 * (u j).2 ≠ (u i).2 * (u j).1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, fun _ => (1, 0), le_rfl, by omega, ?_, ?_, ?_⟩
    · intro d hd
      have hpos : 0 < d := by
        rcases eq_or_ne d 0 with rfl | hne
        · simp at hd
        · exact Nat.pos_of_ne_zero hne
      have hle : d * d ≤ 1 := Nat.le_of_dvd (by norm_num) hd
      nlinarith
    · intro i; norm_num
    · intro i j hij
      exact absurd (Fin.ext (by have hi := i.isLt; have hj := j.isLt; simp at hi hj; omega)) hij
  | succ k ih =>
    obtain ⟨M, u, hM1, _, hMsf, hnorm, hnc⟩ := ih
    obtain ⟨p, a, b, hp, hp_gt, hmod1, hab, ha0, hb0⟩ := exists_prime_sum_two_squares_gt M
    let M' : ℕ := M * p
    let u' : Fin (2 ^ (k + 1)) → ℤ × ℤ := fun idx =>
      let j : Fin (2 ^ k) := ⟨idx.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩
      let x := (u j).1
      let y := (u j).2
      if idx.val < 2 ^ k then
        ((a : ℤ) * x - (b : ℤ) * y, (a : ℤ) * y + (b : ℤ) * x)
      else
        ((a : ℤ) * x + (b : ℤ) * y, (a : ℤ) * y - (b : ℤ) * x)
    have hhabZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    have hnorm' : ∀ idx, (u' idx).1 ^ 2 + (u' idx).2 ^ 2 = (M' : ℤ) := by
      intro idx
      dsimp only [u']
      set j : Fin (2 ^ k) := ⟨idx.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩
      have hj := hnorm j
      have hM'cast : (M' : ℤ) = (M : ℤ) * (p : ℤ) := by push_cast [M']; rfl
      rw [hM'cast]
      split_ifs
      · linear_combination (p : ℤ) * hj + ((u j).1 ^ 2 + (u j).2 ^ 2) * hhabZ
      · linear_combination (p : ℤ) * hj + ((u j).1 ^ 2 + (u j).2 ^ 2) * hhabZ
    have hnot_dvd_2abM : ¬ p ∣ 2 * a * b * M := by
      intro hnat
      have ha_lt : a < p := by nlinarith
      have hb_lt : b < p := by nlinarith
      have h2_lt : 2 < p := by omega
      rcases hp.dvd_mul.mp hnat with h123 | hpM
      · rcases hp.dvd_mul.mp h123 with h12 | hpb
        · rcases hp.dvd_mul.mp h12 with hp2 | hpa
          · exact absurd (Nat.le_of_dvd (by norm_num) hp2) (by omega)
          · exact absurd (Nat.le_of_dvd ha0 hpa) (by omega)
        · exact absurd (Nat.le_of_dvd hb0 hpb) (by omega)
      · exact absurd (Nat.le_of_dvd hM1 hpM) (by omega)
    refine ⟨M', u', Nat.mul_pos hM1 hp.pos, ?_, ?_, hnorm', ?_⟩
    · intro _
      change 2 ≤ M * p
      have := hp.two_le
      nlinarith
    · intro d hd
      have hndvdM : ¬ p ∣ M := fun h => by
        have := Nat.le_of_dvd hM1 h
        omega
      have hndvdd : ¬ p ∣ d := by
        intro hpd
        obtain ⟨c, rfl⟩ := hpd
        obtain ⟨q, hq⟩ := hd
        have hpM : p ∣ M := ⟨c * c * q, by
          have : M * p = p * (c * c * q) * p := by
            calc M * p = p * c * (p * c) * q := hq
              _ = p * (c * c * q) * p := by ring
          exact Nat.eq_of_mul_eq_mul_right hp.pos this⟩
        exact hndvdM hpM
      have hcop : Nat.Coprime (d * d) p := (hp.coprime_iff_not_dvd.mpr hndvdd).symm.mul_left
        (hp.coprime_iff_not_dvd.mpr hndvdd).symm
      have hdM : d * d ∣ M := hcop.dvd_of_dvd_mul_right hd
      exact hMsf d hdM
    · intro i₁ i₂ hne hcross
      set j₁ : Fin (2 ^ k) := ⟨i₁.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩
      set j₂ : Fin (2 ^ k) := ⟨i₂.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩
      have hn1 := hnorm' i₁
      have hn2 := hnorm' i₂
      dsimp only [u'] at hcross hn1 hn2
      by_cases h1 : i₁.val < 2 ^ k <;> by_cases h2 : i₂.val < 2 ^ k
      · simp only [h1, h2, ↓reduceIte] at hcross
        have hjne : j₁ ≠ j₂ := by
          intro heq
          apply hne
          apply Fin.ext
          have hv : i₁.val % 2 ^ k = i₂.val % 2 ^ k := congrArg Fin.val heq
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
          exact hv
        have hzero : (p : ℤ) * ((u j₁).1 * (u j₂).2 - (u j₁).2 * (u j₂).1) = 0 := by
          linear_combination hcross - ((u j₁).1 * (u j₂).2 - (u j₁).2 * (u j₂).1) * hhabZ
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (u j₁).1 * (u j₂).2 = (u j₁).2 * (u j₂).1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp0)
        exact hnc j₁ j₂ hjne this
      · simp only [h1, h2, ↓reduceIte] at hcross hn1 hn2
        have hcol := collinear_same_norm hn1 hn2 hcross
        have hdvd := mixed_sign_dvd hhabZ (hnorm j₂) hcol
        exact hnot_dvd_2abM (by exact_mod_cast hdvd)
      · simp only [h1, h2, ↓reduceIte] at hcross hn1 hn2
        have hcol := collinear_same_norm hn2 hn1 (by linear_combination -hcross)
        have hdvd := mixed_sign_dvd hhabZ (hnorm j₁) hcol
        exact hnot_dvd_2abM (by exact_mod_cast hdvd)
      · simp only [h1, h2, ↓reduceIte] at hcross
        have hjne : j₁ ≠ j₂ := by
          intro heq
          apply hne
          apply Fin.ext
          have hv : i₁.val % 2 ^ k = i₂.val % 2 ^ k := congrArg Fin.val heq
          have hi1 : i₁.val < 2 ^ k + 2 ^ k := by
            have h := i₁.isLt; have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
            omega
          have hi2 : i₂.val < 2 ^ k + 2 ^ k := by
            have h := i₂.isLt; have hp2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
            omega
          have hmod1' : i₁.val % 2 ^ k = i₁.val - 2 ^ k := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h1), Nat.mod_eq_of_lt (by omega)]
          have hmod2' : i₂.val % 2 ^ k = i₂.val - 2 ^ k := by
            rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2), Nat.mod_eq_of_lt (by omega)]
          omega
        have hzero : (p : ℤ) * ((u j₁).1 * (u j₂).2 - (u j₁).2 * (u j₂).1) = 0 := by
          linear_combination hcross - ((u j₁).1 * (u j₂).2 - (u j₁).2 * (u j₂).1) * hhabZ
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (u j₁).1 * (u j₂).2 = (u j₁).2 * (u j₂).1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp0)
        exact hnc j₁ j₂ hjne this

/-- Rigid motion rotating the xy-plane by (x/a, y/a) and shifting z by z0. -/
private noncomputable def rotShift (x y a z0 : ℝ) (hxy : x ^ 2 + y ^ 2 = a ^ 2) (ha : 0 < a) :
    R3 ≃ᵢ R3 where
  toFun p := WithLp.toLp 2 ![(x * p 0 - y * p 1) / a, (y * p 0 + x * p 1) / a, p 2 + z0]
  invFun q := WithLp.toLp 2 ![(x * q 0 + y * q 1) / a, (-y * q 0 + x * q 1) / a, q 2 - z0]
  left_inv p := by
    ext i
    fin_cases i
    · change (x * ((x * p 0 - y * p 1) / a) + y * ((y * p 0 + x * p 1) / a)) / a = p 0
      field_simp [ha.ne']
      linear_combination p 0 * hxy
    · change (-y * ((x * p 0 - y * p 1) / a) + x * ((y * p 0 + x * p 1) / a)) / a = p 1
      field_simp [ha.ne']
      linear_combination p 1 * hxy
    · change (p 2 + z0) - z0 = p 2
      ring
  right_inv q := by
    ext i
    fin_cases i
    · change (x * ((x * q 0 + y * q 1) / a) - y * ((-y * q 0 + x * q 1) / a)) / a = q 0
      field_simp [ha.ne']
      linear_combination q 0 * hxy
    · change (y * ((x * q 0 + y * q 1) / a) + x * ((-y * q 0 + x * q 1) / a)) / a = q 1
      field_simp [ha.ne']
      linear_combination q 1 * hxy
    · change (q 2 - z0) + z0 = q 2
      ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![(x * p 0 - y * p 1) / a, (y * p 0 + x * p 1) / a, p 2 + z0] : R3) -
        WithLp.toLp 2 ![(x * q 0 - y * q 1) / a, (y * q 0 + x * q 1) / a, q 2 + z0]‖ ^ 2 =
        ‖p - q‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      change ((x * p 0 - y * p 1) / a - (x * q 0 - y * q 1) / a) ^ 2 +
          ((y * p 0 + x * p 1) / a - (y * q 0 + x * q 1) / a) ^ 2 +
          ((p 2 + z0) - (q 2 + z0)) ^ 2 =
          (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2
      field_simp [ha.ne']
      linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hxy
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Membership characterization for the rotated brick. -/
private lemma mem_rotShift_brick {x y a z0 : ℝ} (hxy : x ^ 2 + y ^ 2 = a ^ 2) (ha : 0 < a) (q : R3) :
    q ∈ rotShift x y a z0 hxy ha '' brick a (1 / a) 1 ↔
      |x * q 0 + y * q 1| ≤ a ^ 2 / 2 ∧
      |-y * q 0 + x * q 1| ≤ 1 / 2 ∧
      z0 ≤ q 2 ∧ q 2 ≤ z0 + 1 := by
  have heq : q ∈ rotShift x y a z0 hxy ha '' brick a (1 / a) 1 ↔
      (rotShift x y a z0 hxy ha).symm q ∈ brick a (1 / a) 1 := by
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa using hp
    · intro h; exact ⟨(rotShift x y a z0 hxy ha).symm q, h, by simp⟩
  rw [heq]
  change |((x * q 0 + y * q 1) / a)| ≤ a / 2 ∧
      |((-y * q 0 + x * q 1) / a)| ≤ (1 / a) / 2 ∧
      0 ≤ q 2 - z0 ∧ q 2 - z0 ≤ 1 ↔ _
  rw [abs_div, abs_div, abs_of_pos ha, div_le_iff₀ ha, div_le_iff₀ ha]
  have h1 : a / 2 * a = a ^ 2 / 2 := by ring
  have h2 : (1 / a) / 2 * a = 1 / 2 := by field_simp [ha.ne']
  rw [h1, h2]
  constructor <;> rintro ⟨hA, hB, hC, hD⟩ <;> exact ⟨hA, hB, by linarith, by linarith⟩

/-- Interior of the closed brick equals the open brick. -/
private lemma interior_brick {a b c : ℝ} :
    interior (brick a b c) = openBrick a b c := by
  have hopen : IsOpen (openBrick a b c) := by
    have h0 : Continuous fun p : R3 => |p 0| := continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
    have h1 : Continuous fun p : R3 => |p 1| := continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
    have h2 : Continuous fun p : R3 => p 2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have heq : openBrick a b c =
        {p : R3 | |p 0| < a / 2} ∩ ({p : R3 | |p 1| < b / 2} ∩ ({p : R3 | 0 < p 2} ∩ {p : R3 | p 2 < c})) := by
      ext p; rfl
    rw [heq]
    exact (isOpen_lt h0 continuous_const).inter ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))
  have hsub : openBrick a b c ⊆ brick a b c := by
    intro p ⟨h0, h1, h2, h3⟩
    exact ⟨h0.le, h1.le, h2.le, h3.le⟩
  apply Set.Subset.antisymm _ (interior_maximal hsub hopen)
  intro p hp
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨ε, hε, hball⟩ := hp
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hstep : ∀ (i : Fin 3) (s : ℝ), |s| = δ → p + WithLp.toLp 2 (Pi.single i s) ∈ brick a b c := by
    intro i s hs
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hs2 : s ^ 2 = δ ^ 2 := by rw [← sq_abs s, hs]
    have hnsq : ‖(WithLp.toLp 2 (Pi.single i s) : R3)‖ ^ 2 = δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      fin_cases i <;> simp [hs2]
    have hn : ‖(WithLp.toLp 2 (Pi.single i s) : R3)‖ = δ :=
      (sq_eq_sq₀ (norm_nonneg _) hδ.le).mp hnsq
    rw [hn]; dsimp [δ]; linarith
  have h0p := (hstep 0 δ (abs_of_pos hδ)).1
  have h0m := (hstep 0 (-δ) (by rw [abs_neg, abs_of_pos hδ])).1
  have h1p := (hstep 1 δ (abs_of_pos hδ)).2.1
  have h1m := (hstep 1 (-δ) (by rw [abs_neg, abs_of_pos hδ])).2.1
  have h2p := (hstep 2 δ (abs_of_pos hδ)).2.2.2
  have h2m := (hstep 2 (-δ) (by rw [abs_neg, abs_of_pos hδ])).2.2.1
  simp only [PiLp.add_apply, Pi.single_eq_same] at h0p h0m h1p h1m h2p h2m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; rw [abs_le] at h0p h0m; constructor <;> linarith
  · rw [abs_lt]; rw [abs_le] at h1p h1m; constructor <;> linarith
  · linarith
  · linarith

/-- Membership characterization for the interior of a rotated brick. -/
private lemma mem_interior_rotShift_brick {x y a z0 : ℝ} (hxy : x ^ 2 + y ^ 2 = a ^ 2) (ha : 0 < a) (q : R3) :
    q ∈ interior (rotShift x y a z0 hxy ha '' brick a (1 / a) 1) ↔
      |x * q 0 + y * q 1| < a ^ 2 / 2 ∧
      |-y * q 0 + x * q 1| < 1 / 2 ∧
      z0 < q 2 ∧ q 2 < z0 + 1 := by
  let e := rotShift x y a z0 hxy ha
  have hhomeo : e.toHomeomorph '' interior (brick a (1 / a) 1) =
      interior (e.toHomeomorph '' brick a (1 / a) 1) :=
    e.toHomeomorph.image_interior (brick a (1 / a) 1)
  have hmem : q ∈ interior (e '' brick a (1 / a) 1) ↔ e.symm q ∈ openBrick a (1 / a) 1 := by
    change q ∈ interior (e.toHomeomorph '' brick a (1 / a) 1) ↔ _
    rw [← hhomeo, interior_brick]
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa [e] using hp
    · intro h; exact ⟨e.symm q, h, by simp [e]⟩
  rw [hmem]
  change |((x * q 0 + y * q 1) / a)| < a / 2 ∧
      |((-y * q 0 + x * q 1) / a)| < (1 / a) / 2 ∧
      0 < q 2 - z0 ∧ q 2 - z0 < 1 ↔ _
  rw [abs_div, abs_div, abs_of_pos ha, div_lt_iff₀ ha, div_lt_iff₀ ha]
  have h1 : a / 2 * a = a ^ 2 / 2 := by ring
  have h2 : (1 / a) / 2 * a = 1 / 2 := by field_simp [ha.ne']
  rw [h1, h2]
  constructor <;> rintro ⟨hA, hB, hC, hD⟩ <;> exact ⟨hA, hB, by linarith, by linarith⟩

/-- Compactness of brick a b c. -/
private lemma brick_isCompact {a b c : ℝ} : IsCompact (brick a b c) := by
  let S : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i =>
    match i with
    | ⟨0, _⟩ => Set.Icc (-(a / 2)) (a / 2)
    | ⟨1, _⟩ => Set.Icc (-(b / 2)) (b / 2)
    | ⟨2, _⟩ => Set.Icc 0 c)
  have hS : IsCompact S := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have heq : brick a b c = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph ⁻¹' S := by
    ext p
    simp only [brick, Set.mem_preimage, S, Set.mem_univ_pi,
      ContinuousLinearEquiv.coe_toHomeomorph]
    change (|p 0| ≤ a / 2 ∧ |p 1| ≤ b / 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ c) ↔ _
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i
      · exact abs_le.mp h0
      · exact abs_le.mp h1
      · exact ⟨h2, h3⟩
    · intro h
      refine ⟨abs_le.mpr (h 0), abs_le.mpr (h 1), (h 2).1, (h 2).2⟩
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.isCompact_preimage.mpr hS

/-- Convexity of brick a b c. -/
private lemma brick_convex {a b c : ℝ} : Convex ℝ (brick a b c) := by
  intro p hp q hq u v hu hv huv
  rcases hp with ⟨hp0, hp1, hp2l, hp2u⟩
  rcases hq with ⟨hq0, hq1, hq2l, hq2u⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |u * p 0 + v * q 0| ≤ a / 2
    calc |u * p 0 + v * q 0| ≤ |u * p 0| + |v * q 0| := abs_add_le _ _
      _ = u * |p 0| + v * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * (a / 2) + v * (a / 2) := by nlinarith
      _ = a / 2 := by linear_combination (a / 2) * huv
  · change |u * p 1 + v * q 1| ≤ b / 2
    calc |u * p 1 + v * q 1| ≤ |u * p 1| + |v * q 1| := abs_add_le _ _
      _ = u * |p 1| + v * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * (b / 2) + v * (b / 2) := by nlinarith
      _ = b / 2 := by linear_combination (b / 2) * huv
  · change 0 ≤ u * p 2 + v * q 2; nlinarith
  · change u * p 2 + v * q 2 ≤ c
    calc u * p 2 + v * q 2 ≤ u * c + v * c := by nlinarith
      _ = c := by linear_combination c * huv

/-- Basis for the full-rank translation lattice ℤ × ℤ × Nℤ. -/
private noncomputable def latBasis (N : ℕ) : Fin 3 → R3 := fun i =>
  match i with
  | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 0, (N : ℝ)]

private lemma latSum_eq (N : ℕ) (z : Fin 3 → ℤ) :
    (∑ i : Fin 3, (z i : ℝ) • latBasis N i) =
      WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ) * (N : ℝ)] := by
  ext i
  fin_cases i <;> simp [latBasis, Fin.sum_univ_three]

private lemma latBasis_linearIndependent {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℝ (latBasis N) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun p : R3 => p 0) hg
  have h1 := congrArg (fun p : R3 => p 1) hg
  have h2 := congrArg (fun p : R3 => p 2) hg
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, latBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0
    have : g 2 * (N : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hNpos

/-- Covering lemma for one horizontal layer aligned with a primitive lattice vector (x, y). -/
private lemma cover_layer {x y : ℤ} {M : ℕ} (hM : 0 < M)
    (hnorm : x ^ 2 + y ^ 2 = (M : ℤ)) (hgcd : Int.gcd x y = 1) (X Y : ℝ) :
    ∃ (zi zj : ℤ),
      |(x : ℝ) * (X - (zi : ℝ)) + (y : ℝ) * (Y - (zj : ℝ))| ≤ (M : ℝ) / 2 ∧
      |-(y : ℝ) * (X - (zi : ℝ)) + (x : ℝ) * (Y - (zj : ℝ))| ≤ 1 / 2 := by
  have hbez : x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
    have h := Int.gcd_eq_gcd_ab x y
    rw [hgcd] at h
    norm_cast at h
    linarith
  let r : ℤ := -Int.gcdB x y
  let s : ℤ := Int.gcdA x y
  have hrs : -y * r + x * s = 1 := by dsimp [r, s]; linarith
  let L1 : ℝ := -(y : ℝ) * X + (x : ℝ) * Y
  let q1 : ℤ := round L1
  have hq1 : |L1 - (q1 : ℝ)| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using abs_sub_round L1
  let X1 : ℝ := X - ((q1 * r : ℤ) : ℝ)
  let Y1 : ℝ := Y - ((q1 * s : ℤ) : ℝ)
  let L2 : ℝ := (x : ℝ) * X1 + (y : ℝ) * Y1
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let q2 : ℤ := round (L2 / (M : ℝ))
  have hq2 : |L2 / (M : ℝ) - (q2 : ℝ)| ≤ 1 / 2 := by
    simpa [abs_sub_comm] using abs_sub_round (L2 / (M : ℝ))
  refine ⟨q1 * r + q2 * x, q1 * s + q2 * y, ?_, ?_⟩
  · have hL2eq : (x : ℝ) * (X - ((q1 * r + q2 * x : ℤ) : ℝ)) +
        (y : ℝ) * (Y - ((q1 * s + q2 * y : ℤ) : ℝ)) = L2 - (q2 : ℝ) * (M : ℝ) := by
      have hnm : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 = (M : ℝ) := by exact_mod_cast hnorm
      dsimp [L2, X1, Y1]
      push_cast
      linear_combination -(q2 : ℝ) * hnm
    rw [hL2eq]
    have hmul : |L2 / (M : ℝ) - (q2 : ℝ)| * |(M : ℝ)| ≤ 1 / 2 * (M : ℝ) := by
      rw [abs_of_pos hMposR]
      exact mul_le_mul_of_nonneg_right hq2 hMposR.le
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hMposR.ne'] at hmul
    linarith
  · have hL1eq : -(y : ℝ) * (X - ((q1 * r + q2 * x : ℤ) : ℝ)) +
        (x : ℝ) * (Y - ((q1 * s + q2 * y : ℤ) : ℝ)) = L1 - (q1 : ℝ) := by
      have hrsR : -(y : ℝ) * (r : ℝ) + (x : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hrs
      dsimp [L1]
      push_cast
      linear_combination -(q1 : ℝ) * hrsR
    rw [hL1eq]
    exact hq1

/-- Interior disjointness within one horizontal layer. -/
private lemma disjoint_layer {x y : ℤ} {M : ℕ} (hM : 0 < M)
    (hnorm : x ^ 2 + y ^ 2 = (M : ℤ)) (hgcd : Int.gcd x y = 1)
    {X Y : ℝ} {i₁ j₁ i₂ j₂ : ℤ}
    (hA1 : |(x : ℝ) * (X - (i₁ : ℝ)) + (y : ℝ) * (Y - (j₁ : ℝ))| < (M : ℝ) / 2)
    (hB1 : |-(y : ℝ) * (X - (i₁ : ℝ)) + (x : ℝ) * (Y - (j₁ : ℝ))| < 1 / 2)
    (hA2 : |(x : ℝ) * (X - (i₂ : ℝ)) + (y : ℝ) * (Y - (j₂ : ℝ))| < (M : ℝ) / 2)
    (hB2 : |-(y : ℝ) * (X - (i₂ : ℝ)) + (x : ℝ) * (Y - (j₂ : ℝ))| < 1 / 2) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  set di : ℤ := i₂ - i₁
  set dj : ℤ := j₂ - j₁
  have hL1_lt : |-(y : ℝ) * (di : ℝ) + (x : ℝ) * (dj : ℝ)| < 1 := by
    have heq : -(y : ℝ) * (di : ℝ) + (x : ℝ) * (dj : ℝ) =
        (-(y : ℝ) * (X - (i₁ : ℝ)) + (x : ℝ) * (Y - (j₁ : ℝ))) -
        (-(y : ℝ) * (X - (i₂ : ℝ)) + (x : ℝ) * (Y - (j₂ : ℝ))) := by
      dsimp [di, dj]; push_cast; ring
    rw [heq]
    calc |(-(y : ℝ) * (X - (i₁ : ℝ)) + (x : ℝ) * (Y - (j₁ : ℝ))) -
          (-(y : ℝ) * (X - (i₂ : ℝ)) + (x : ℝ) * (Y - (j₂ : ℝ)))|
        ≤ |-(y : ℝ) * (X - (i₁ : ℝ)) + (x : ℝ) * (Y - (j₁ : ℝ))| +
          |-(y : ℝ) * (X - (i₂ : ℝ)) + (x : ℝ) * (Y - (j₂ : ℝ))| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hB1 hB2
      _ = 1 := by norm_num
  have hL1_zero : -y * di + x * dj = 0 := by
    have hlt : |((-y * di + x * dj : ℤ) : ℝ)| < ((1 : ℤ) : ℝ) := by push_cast; exact hL1_lt
    have hZ : |-y * di + x * dj| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hZ
    omega
  have hL2_lt : |(x : ℝ) * (di : ℝ) + (y : ℝ) * (dj : ℝ)| < (M : ℝ) := by
    have heq : (x : ℝ) * (di : ℝ) + (y : ℝ) * (dj : ℝ) =
        ((x : ℝ) * (X - (i₁ : ℝ)) + (y : ℝ) * (Y - (j₁ : ℝ))) -
        ((x : ℝ) * (X - (i₂ : ℝ)) + (y : ℝ) * (Y - (j₂ : ℝ))) := by
      dsimp [di, dj]; push_cast; ring
    rw [heq]
    calc |((x : ℝ) * (X - (i₁ : ℝ)) + (y : ℝ) * (Y - (j₁ : ℝ))) -
          ((x : ℝ) * (X - (i₂ : ℝ)) + (y : ℝ) * (Y - (j₂ : ℝ)))|
        ≤ |(x : ℝ) * (X - (i₁ : ℝ)) + (y : ℝ) * (Y - (j₁ : ℝ))| +
          |(x : ℝ) * (X - (i₂ : ℝ)) + (y : ℝ) * (Y - (j₂ : ℝ))| := abs_sub _ _
      _ < (M : ℝ) / 2 + (M : ℝ) / 2 := add_lt_add hA1 hA2
      _ = (M : ℝ) := by ring
  have hL2_Z : |x * di + y * dj| < (M : ℤ) := by
    have hlt : |((x * di + y * dj : ℤ) : ℝ)| < ((M : ℤ) : ℝ) := by push_cast; exact hL2_lt
    exact_mod_cast hlt
  have hMdvd : (M : ℤ) ∣ x * di + y * dj := by
    have hbez : x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
      have h := Int.gcd_eq_gcd_ab x y
      rw [hgcd] at h
      norm_cast at h
      linarith
    refine ⟨di * Int.gcdA x y + dj * Int.gcdB x y, ?_⟩
    linear_combination (di * Int.gcdA x y + dj * Int.gcdB x y) * hnorm
      - (x * di + y * dj) * hbez - (x * Int.gcdB x y - y * Int.gcdA x y) * hL1_zero
  obtain ⟨k, hk⟩ := hMdvd
  have hMposZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hk0 : k = 0 := by
    rw [hk, abs_mul, abs_of_pos hMposZ] at hL2_Z
    have hlt : |k| < 1 := by nlinarith
    rw [abs_lt] at hlt
    omega
  have hL2_zero : x * di + y * dj = 0 := by rw [hk, hk0, mul_zero]
  have hsq_id : (x * di + y * dj) ^ 2 + (-y * di + x * dj) ^ 2 = (M : ℤ) * (di ^ 2 + dj ^ 2) := by
    linear_combination (di ^ 2 + dj ^ 2) * hnorm
  rw [hL2_zero, hL1_zero] at hsq_id
  have hsum0 : di ^ 2 + dj ^ 2 = 0 := by nlinarith
  have hdi0 : di = 0 := by nlinarith [sq_nonneg di, sq_nonneg dj]
  have hdj0 : dj = 0 := by nlinarith [sq_nonneg di, sq_nonneg dj]
  exact ⟨by dsimp [di] at hdi0; omega, by dsimp [dj] at hdj0; omega⟩

theorem proof_main (N : ℕ) (hN : 1 ≤ N) :
    ∃ (a b c : ℝ) (T : Set R3) (v : Fin 3 → R3) (Φ : Fin N → (R3 ≃ᵢ R3)),
      0 < a ∧ 0 < b ∧ 0 < c ∧
      T = brick a b c ∧
      IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
      LinearIndependent ℝ v ∧
      (∀ x : R3, ∃ (m : Fin N) (z : Fin 3 → ℤ),
        x ∈ (fun p => p + ∑ i : Fin 3, (z i : ℝ) • v i) '' (Φ m '' T)) ∧
      (∀ (m₁ m₂ : Fin N) (z₁ z₂ : Fin 3 → ℤ),
        (interior ((fun p => p + ∑ i : Fin 3, (z₁ i : ℝ) • v i) '' (Φ m₁ '' T)) ∩
         interior ((fun p => p + ∑ i : Fin 3, (z₂ i : ℝ) • v i) '' (Φ m₂ '' T))).Nonempty →
        m₁ = m₂ ∧ z₁ = z₂) ∧
      IsPathConnected (⋃ m : Fin N, Φ m '' T) ∧
      (∀ m₁ m₂ : Fin N, SamePosition (Φ m₁ '' T) (Φ m₂ '' T) → m₁ = m₂) := by
  obtain ⟨M, uAll, hM1, hM2, hMsf, hnormAll, hncAll⟩ := exists_primitive_vectors N
  have hMge2 : 2 ≤ M := hM2 hN
  have hMpos : 0 < M := by omega
  let u : Fin N → ℤ × ℤ := fun m => uAll ⟨m.val, lt_trans m.isLt Nat.lt_two_pow_self⟩
  have hnorm : ∀ m : Fin N, (u m).1 ^ 2 + (u m).2 ^ 2 = (M : ℤ) := fun m => hnormAll _
  have hnc : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → (u m₁).1 * (u m₂).2 ≠ (u m₁).2 * (u m₂).1 := by
    intro m₁ m₂ hne
    exact hncAll _ _ (fun h => hne (Fin.ext (congrArg (fun k : Fin (2 ^ N) => k.val) h)))
  have hgcd : ∀ m : Fin N, Int.gcd (u m).1 (u m).2 = 1 := by
    intro m
    set g := Int.gcd (u m).1 (u m).2
    obtain ⟨c1, hc1⟩ := Int.gcd_dvd_left (u m).1 (u m).2
    obtain ⟨c2, hc2⟩ := Int.gcd_dvd_right (u m).1 (u m).2
    have hsq : (g : ℤ) * (g : ℤ) ∣ (M : ℤ) := by
      refine ⟨c1 ^ 2 + c2 ^ 2, ?_⟩
      have h1 : (u m).1 = (g : ℤ) * c1 := hc1
      have h2 : (u m).2 = (g : ℤ) * c2 := hc2
      linear_combination -hnorm m + ((u m).1 + (g : ℤ) * c1) * h1 + ((u m).2 + (g : ℤ) * c2) * h2
    exact hMsf g (by exact_mod_cast hsq)
  let a : ℝ := Real.sqrt (M : ℝ)
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have ha : 0 < a := Real.sqrt_pos.mpr hMposR
  have ha2 : a ^ 2 = (M : ℝ) := Real.sq_sqrt hMposR.le
  have hxyR : ∀ m : Fin N, ((u m).1 : ℝ) ^ 2 + ((u m).2 : ℝ) ^ 2 = a ^ 2 := by
    intro m
    rw [ha2]
    exact_mod_cast hnorm m
  let Φ : Fin N → (R3 ≃ᵢ R3) := fun m => rotShift (u m).1 (u m).2 a (m.val : ℝ) (hxyR m) ha
  refine ⟨a, 1 / a, 1, brick a (1 / a) 1, latBasis N, Φ,
    ha, one_div_pos.mpr ha, zero_lt_one, rfl,
    brick_isCompact, brick_convex, ?_, latBasis_linearIndependent hN, ?_, ?_, ?_, ?_⟩
  · -- Nonempty interior
    rw [interior_brick]
    refine ⟨WithLp.toLp 2 ![0, 0, 1 / 2], ?_⟩
    simp only [openBrick, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, abs_zero]
    exact ⟨half_pos ha, half_pos (one_div_pos.mpr ha), by norm_num, by norm_num⟩
  · -- Covering ℝ³
    intro x
    let zf : ℤ := ⌊x 2⌋
    have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (show 0 < N by omega)
    let ell : ℤ := zf / (N : ℤ)
    let rem : ℤ := zf % (N : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg zf hNposZ.ne'
    have hrem_lt : rem < (N : ℤ) := Int.emod_lt_of_pos zf hNposZ
    let m : Fin N := ⟨rem.toNat, by omega⟩
    have hm_cast : (m.val : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
    have hzf_eq : zf = rem + ell * (N : ℤ) := by
      have := Int.emod_add_mul_ediv zf (N : ℤ)
      linarith
    obtain ⟨zi, zj, hA, hB⟩ := cover_layer hMpos (hnorm m) (hgcd m) (x 0) (x 1)
    let z : Fin 3 → ℤ := ![zi, zj, ell]
    refine ⟨m, z, x - ∑ i : Fin 3, (z i : ℝ) • latBasis N i, ?_, sub_add_cancel x _⟩
    rw [mem_rotShift_brick (hxyR m) ha, latSum_eq N z, ha2]
    have hsub0 : (x - WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ) * (N : ℝ)]) 0 = x 0 - (zi : ℝ) := rfl
    have hsub1 : (x - WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ) * (N : ℝ)]) 1 = x 1 - (zj : ℝ) := rfl
    have hsub2 : (x - WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ) * (N : ℝ)]) 2 = x 2 - (ell : ℝ) * (N : ℝ) := rfl
    rw [hsub0, hsub1, hsub2]
    have hf1 : (zf : ℝ) ≤ x 2 := Int.floor_le (x 2)
    have hf2 : x 2 < (zf : ℝ) + 1 := Int.lt_floor_add_one (x 2)
    have hzfR : (zf : ℝ) = (m.val : ℝ) + (ell : ℝ) * (N : ℝ) := by
      have : (zf : ℤ) = (m.val : ℤ) + ell * (N : ℤ) := by rw [hm_cast]; exact hzf_eq
      exact_mod_cast this
    exact ⟨hA, hB, by linarith, by linarith⟩
  · -- Pairwise disjoint interiors
    intro m₁ m₂ z₁ z₂ ⟨q, hq₁, hq₂⟩
    have htr : ∀ (m : Fin N) (z : Fin 3 → ℤ),
        q ∈ interior ((fun p => p + ∑ i : Fin 3, (z i : ℝ) • latBasis N i) '' (Φ m '' brick a (1 / a) 1)) ↔
        q - ∑ i : Fin 3, (z i : ℝ) • latBasis N i ∈ interior (Φ m '' brick a (1 / a) 1) := by
      intro m z
      let tr := Homeomorph.addRight (∑ i : Fin 3, (z i : ℝ) • latBasis N i)
      have him := tr.image_interior (Φ m '' brick a (1 / a) 1)
      change q ∈ interior (tr '' (Φ m '' brick a (1 / a) 1)) ↔ _
      rw [← him, Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa [tr] using hp
      · intro h; exact ⟨q - ∑ i : Fin 3, (z i : ℝ) • latBasis N i, h, sub_add_cancel q _⟩
    rw [htr, mem_interior_rotShift_brick (hxyR m₁) ha, latSum_eq N z₁, ha2] at hq₁
    rw [htr, mem_interior_rotShift_brick (hxyR m₂) ha, latSum_eq N z₂, ha2] at hq₂
    rcases hq₁ with ⟨hA1, hB1, hC1, hD1⟩
    rcases hq₂ with ⟨hA2, hB2, hC2, hD2⟩
    change (m₁.val : ℝ) < q 2 - (z₁ 2 : ℝ) * (N : ℝ) at hC1
    change q 2 - (z₁ 2 : ℝ) * (N : ℝ) < (m₁.val : ℝ) + 1 at hD1
    change (m₂.val : ℝ) < q 2 - (z₂ 2 : ℝ) * (N : ℝ) at hC2
    change q 2 - (z₂ 2 : ℝ) * (N : ℝ) < (m₂.val : ℝ) + 1 at hD2
    have hz_eq_Z : (m₁.val : ℤ) + z₁ 2 * (N : ℤ) = (m₂.val : ℤ) + z₂ 2 * (N : ℤ) := by
      have hlt1 : ((m₁.val : ℤ) + z₁ 2 * (N : ℤ) : ℝ) < ((m₂.val : ℤ) + z₂ 2 * (N : ℤ) : ℝ) + 1 := by
        push_cast; linarith
      have hlt2 : ((m₂.val : ℤ) + z₂ 2 * (N : ℤ) : ℝ) < ((m₁.val : ℤ) + z₁ 2 * (N : ℤ) : ℝ) + 1 := by
        push_cast; linarith
      have h1Z : (m₁.val : ℤ) + z₁ 2 * (N : ℤ) < (m₂.val : ℤ) + z₂ 2 * (N : ℤ) + 1 := by exact_mod_cast hlt1
      have h2Z : (m₂.val : ℤ) + z₂ 2 * (N : ℤ) < (m₁.val : ℤ) + z₁ 2 * (N : ℤ) + 1 := by exact_mod_cast hlt2
      omega
    have hm_eq : m₁ = m₂ := by
      apply Fin.ext
      have hmod := congrArg (fun t : ℤ => t % (N : ℤ)) hz_eq_Z
      simp only [Int.add_mul_emod_self_right] at hmod
      have hm1 := m₁.isLt; have hm2 := m₂.isLt
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
      omega
    subst hm_eq
    have hz2_eq : z₁ 2 = z₂ 2 := by
      have hNne : (N : ℤ) ≠ 0 := by omega
      have : z₁ 2 * (N : ℤ) = z₂ 2 * (N : ℤ) := by omega
      exact mul_right_cancel₀ hNne this
    obtain ⟨hz0, hz1⟩ := disjoint_layer hMpos (hnorm m₁) (hgcd m₁) hA1 hB1 hA2 hB2
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2_eq
  · -- Path-connectedness of the fundamental domain ⋃ m, Φ m '' T
    have htile_pc : ∀ m : Fin N, IsPathConnected (Φ m '' brick a (1 / a) 1) := by
      intro m
      have hne : (brick a (1 / a) 1).Nonempty := ⟨0, by
        simp only [brick, Set.mem_ofPred_eq, PiLp.zero_apply, abs_zero]
        exact ⟨(half_pos ha).le, (half_pos (one_div_pos.mpr ha)).le, le_rfl, zero_le_one⟩⟩
      exact (brick_convex.isPathConnected hne).image' (Φ m).continuous.continuousOn
    have hbase : ∀ (m : Fin N) (t : ℝ), (m.val : ℝ) ≤ t → t ≤ (m.val : ℝ) + 1 →
        (WithLp.toLp 2 ![0, 0, t] : R3) ∈ Φ m '' brick a (1 / a) 1 := by
      intro m t ht1 ht2
      rw [mem_rotShift_brick (hxyR m) ha]
      simp [ht1, ht2]
      exact (half_pos (sq_pos_of_pos ha)).le
    have hchain : ∀ k : ℕ, (hk : k < N) →
        IsPathConnected (⋃ m : {m : Fin N // m.val ≤ k}, Φ m.1 '' brick a (1 / a) 1) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have heq : (⋃ m : {m : Fin N // m.val ≤ 0}, Φ m.1 '' brick a (1 / a) 1) =
            Φ ⟨0, hk⟩ '' brick a (1 / a) 1 := by
          ext p; simp only [Set.mem_iUnion, Subtype.exists]
          constructor
          · rintro ⟨m, hm, hp⟩
            have : m = ⟨0, hk⟩ := Fin.ext (by change m.val = 0; omega)
            rwa [← this]
          · intro hp; exact ⟨⟨0, hk⟩, le_rfl, hp⟩
        rw [heq]
        exact htile_pc ⟨0, hk⟩
      | succ k ih =>
        intro hk
        have hk' : k < N := Nat.lt_of_succ_lt hk
        have heq : (⋃ m : {m : Fin N // m.val ≤ k + 1}, Φ m.1 '' brick a (1 / a) 1) =
            (⋃ m : {m : Fin N // m.val ≤ k}, Φ m.1 '' brick a (1 / a) 1) ∪
            (Φ ⟨k + 1, hk⟩ '' brick a (1 / a) 1) := by
          ext p; simp only [Set.mem_iUnion, Set.mem_union, Subtype.exists]
          constructor
          · rintro ⟨m, hm, hp⟩
            by_cases hmk : m.val ≤ k
            · left; exact ⟨m, hmk, hp⟩
            · right
              have : m = ⟨k + 1, hk⟩ := Fin.ext (by change m.val = k + 1; omega)
              rwa [← this]
          · rintro (⟨m, hm, hp⟩ | hp)
            · exact ⟨m, Nat.le_succ_of_le hm, hp⟩
            · exact ⟨⟨k + 1, hk⟩, le_rfl, hp⟩
        rw [heq]
        refine (ih hk').union (htile_pc ⟨k + 1, hk⟩) ⟨WithLp.toLp 2 ![0, 0, ((k + 1 : ℕ) : ℝ)], ?_, ?_⟩
        · rw [Set.mem_iUnion]
          refine ⟨⟨⟨k, hk'⟩, le_rfl⟩, ?_⟩
          exact hbase ⟨k, hk'⟩ ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith)
        · exact hbase ⟨k + 1, hk⟩ ((k + 1 : ℕ) : ℝ) le_rfl (by linarith)
    have hfull : (⋃ m : Fin N, Φ m '' brick a (1 / a) 1) =
        ⋃ m : {m : Fin N // m.val ≤ N - 1}, Φ m.1 '' brick a (1 / a) 1 := by
      ext p; simp only [Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨m, hp⟩; exact ⟨m, by omega, hp⟩
      · rintro ⟨m, _, hp⟩; exact ⟨m, hp⟩
    rw [hfull]
    exact hchain (N - 1) (by omega)
  · -- Pairwise distinct positions
    intro m₁ m₂ ⟨w, hw⟩
    by_contra hne
    set x₁ : ℤ := (u m₁).1; set y₁ : ℤ := (u m₁).2
    set x₂ : ℤ := (u m₂).1; set y₂ : ℤ := (u m₂).2
    let pPlus : R3 := WithLp.toLp 2 ![(x₁ : ℝ) / 2, (y₁ : ℝ) / 2, (m₁.val : ℝ)]
    let pMinus : R3 := WithLp.toLp 2 ![-(x₁ : ℝ) / 2, -(y₁ : ℝ) / 2, (m₁.val : ℝ)]
    have hpPlus : pPlus ∈ Φ m₁ '' brick a (1 / a) 1 := by
      rw [mem_rotShift_brick (hxyR m₁) ha, ha2]
      have hnm : (x₁ : ℝ) ^ 2 + (y₁ : ℝ) ^ 2 = (M : ℝ) := by exact_mod_cast hnorm m₁
      refine ⟨?_, ?_, le_rfl, ?_⟩
      · change |(x₁ : ℝ) * ((x₁ : ℝ) / 2) + (y₁ : ℝ) * ((y₁ : ℝ) / 2)| ≤ (M : ℝ) / 2
        have : (x₁ : ℝ) * ((x₁ : ℝ) / 2) + (y₁ : ℝ) * ((y₁ : ℝ) / 2) = (M : ℝ) / 2 := by linarith
        rw [this, abs_of_pos (half_pos hMposR)]
      · change |-(y₁ : ℝ) * ((x₁ : ℝ) / 2) + (x₁ : ℝ) * ((y₁ : ℝ) / 2)| ≤ 1 / 2
        have : -(y₁ : ℝ) * ((x₁ : ℝ) / 2) + (x₁ : ℝ) * ((y₁ : ℝ) / 2) = 0 := by ring
        rw [this, abs_zero]; norm_num
      · change (m₁.val : ℝ) ≤ (m₁.val : ℝ) + 1; linarith
    have hpMinus : pMinus ∈ Φ m₁ '' brick a (1 / a) 1 := by
      rw [mem_rotShift_brick (hxyR m₁) ha, ha2]
      have hnm : (x₁ : ℝ) ^ 2 + (y₁ : ℝ) ^ 2 = (M : ℝ) := by exact_mod_cast hnorm m₁
      refine ⟨?_, ?_, le_rfl, ?_⟩
      · change |(x₁ : ℝ) * (-(x₁ : ℝ) / 2) + (y₁ : ℝ) * (-(y₁ : ℝ) / 2)| ≤ (M : ℝ) / 2
        have : (x₁ : ℝ) * (-(x₁ : ℝ) / 2) + (y₁ : ℝ) * (-(y₁ : ℝ) / 2) = -((M : ℝ) / 2) := by linarith
        rw [this, abs_neg, abs_of_pos (half_pos hMposR)]
      · change |-(y₁ : ℝ) * (-(x₁ : ℝ) / 2) + (x₁ : ℝ) * (-(y₁ : ℝ) / 2)| ≤ 1 / 2
        have : -(y₁ : ℝ) * (-(x₁ : ℝ) / 2) + (x₁ : ℝ) * (-(y₁ : ℝ) / 2) = 0 := by ring
        rw [this, abs_zero]; norm_num
      · change (m₁.val : ℝ) ≤ (m₁.val : ℝ) + 1; linarith
    have hqPlus : pPlus + w ∈ Φ m₂ '' brick a (1 / a) 1 := by
      rw [hw]; exact ⟨pPlus, hpPlus, rfl⟩
    have hqMinus : pMinus + w ∈ Φ m₂ '' brick a (1 / a) 1 := by
      rw [hw]; exact ⟨pMinus, hpMinus, rfl⟩
    rw [mem_rotShift_brick (hxyR m₂) ha] at hqPlus hqMinus
    have hB_le : |-(y₂ : ℝ) * (x₁ : ℝ) + (x₂ : ℝ) * (y₁ : ℝ)| ≤ 1 := by
      have heq : -(y₂ : ℝ) * (x₁ : ℝ) + (x₂ : ℝ) * (y₁ : ℝ) =
          (-(y₂ : ℝ) * (pPlus + w) 0 + (x₂ : ℝ) * (pPlus + w) 1) -
          (-(y₂ : ℝ) * (pMinus + w) 0 + (x₂ : ℝ) * (pMinus + w) 1) := by
        change -(y₂ : ℝ) * (x₁ : ℝ) + (x₂ : ℝ) * (y₁ : ℝ) =
          (-(y₂ : ℝ) * ((x₁ : ℝ) / 2 + w 0) + (x₂ : ℝ) * ((y₁ : ℝ) / 2 + w 1)) -
          (-(y₂ : ℝ) * (-(x₁ : ℝ) / 2 + w 0) + (x₂ : ℝ) * (-(y₁ : ℝ) / 2 + w 1))
        ring
      rw [heq]
      calc |(-(y₂ : ℝ) * (pPlus + w) 0 + (x₂ : ℝ) * (pPlus + w) 1) -
            (-(y₂ : ℝ) * (pMinus + w) 0 + (x₂ : ℝ) * (pMinus + w) 1)|
          ≤ |-(y₂ : ℝ) * (pPlus + w) 0 + (x₂ : ℝ) * (pPlus + w) 1| +
            |-(y₂ : ℝ) * (pMinus + w) 0 + (x₂ : ℝ) * (pMinus + w) 1| := abs_sub _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hqPlus.2.1 hqMinus.2.1
        _ = 1 := by norm_num
    have hB_Z : |-y₂ * x₁ + x₂ * y₁| ≤ 1 := by
      have : |((-y₂ * x₁ + x₂ * y₁ : ℤ) : ℝ)| ≤ ((1 : ℤ) : ℝ) := by push_cast; exact hB_le
      exact_mod_cast this
    have hcross_ne : -y₂ * x₁ + x₂ * y₁ ≠ 0 := by
      intro h0
      exact hnc m₁ m₂ hne (by linarith)
    have hB_sq : (-y₂ * x₁ + x₂ * y₁) ^ 2 = 1 := by
      rw [abs_le] at hB_Z
      have h1 : -y₂ * x₁ + x₂ * y₁ = 1 ∨ -y₂ * x₁ + x₂ * y₁ = -1 := by omega
      rcases h1 with h | h <;> rw [h] <;> norm_num
    have hA_sq : (x₁ * x₂ + y₁ * y₂) ^ 2 + 1 = (M : ℤ) ^ 2 := by
      have hid : (x₁ * x₂ + y₁ * y₂) ^ 2 + (-y₂ * x₁ + x₂ * y₁) ^ 2 =
          (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by ring
      rw [hnorm m₁, hnorm m₂, hB_sq] at hid
      linarith
    set A : ℤ := |x₁ * x₂ + y₁ * y₂|
    have hA2 : A ^ 2 + 1 = (M : ℤ) ^ 2 := by simpa [A, sq_abs] using hA_sq
    have hAnn : 0 ≤ A := abs_nonneg _
    have hMZ : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hMge2
    have hlt : A < (M : ℤ) := by nlinarith
    have hle : A ≤ (M : ℤ) - 1 := by omega
    nlinarith

end OMA.P_mo_289063

theorem OMA.solution : type_of% @OMA.S_mo_289063.main :=
  OMA.P_mo_289063.proof_main
