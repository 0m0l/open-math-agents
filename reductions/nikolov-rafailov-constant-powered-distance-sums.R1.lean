import OMAStatements.S_nikolov_rafailov_constant_powered_distance_sums

-- Reduction nikolov-rafailov-constant-powered-distance-sums.R1 of the Nikolov-Rafailov conjecture.
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: the statement's source, arXiv 2612.15239 (which proves the cases 3 ≤ n ≤ 606 and leaves
-- n ≥ 607 open); the conjecture is Conjecture 1 of arXiv 1211.2975. The case n = 3 is known there;
-- it is proved independently here, with no gaps, and the paper is not used.
-- The target: if n ≥ 3 distinct points W in ℂ have f(z) = Σ_{w ∈ W} |z - w| ^ (2n - 2) constant
-- on the circle |z - c| = ρ with ρ > 0, then W is a regular n-gon centred at c.
--
-- What is proved here: the case n = 3 (exponent 4). Write u_j = w_j - c, z = c + ρ ζ, |ζ| = 1,
-- a_j = ρ ^ 2 + |u_j| ^ 2. Then |z - w_j| ^ 2 = a_j - 2 ρ Re (ζ conj u_j), and
-- f = C0 - 4 ρ Re (ζ conj X) + 2 ρ ^ 2 Re (ζ ^ 2 conj Y) with X = Σ a_j u_j and Y = Σ u_j ^ 2.
-- (1) Comparing f at the five points ζ = 1, -1, i, -i and 3/5 + 4i/5 gives X = 0 and Y = 0.
-- (2) With ω = exp (2πi/3), write u_j = t + α ω ^ j + β ω ^ (2j) (discrete Fourier on Z/3).
--     Then Y = 3 t ^ 2 + 6 α β and X = 3 ρ ^ 2 t + 3 |t| ^ 2 t + 6 t (|α| ^ 2 + |β| ^ 2)
--     + 6 conj t α β + 3 (α ^ 2 conj β + conj α β ^ 2). From Y = 0 and X = 0:
--     |t| ^ 2 = 2 |α| |β| and |t| (ρ ^ 2 + 2 M) ≤ |α| |β| (|α| + |β|), M = |α| ^ 2 + |β| ^ 2.
--     If t ≠ 0, squaring gives 2 (ρ ^ 2 + 2 M) ^ 2 ≤ |α| |β| (|α| + |β|) ^ 2 ≤ M ^ 2, impossible.
-- (3) So t = 0, hence α β = 0, so (u_0, u_1, u_2) is a (1, ω, ω ^ 2) or a (1, ω ^ 2, ω), with
--     a ≠ 0 as the points are distinct: W = regularPolygon 3 c a.
-- (4) The case split on n.
-- What is left: H1 (the conjecture for 4 ≤ n ≤ 606, proved in arXiv 2612.15239 but not
-- formalized) and H2 (the conjecture for n ≥ 607, open).

namespace OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1
open OMA.S_nikolov_rafailov_constant_powered_distance_sums
open ComplexConjugate

/-- The conjecture for 4 ≤ n ≤ 606 (all W, c and ρ as in the target). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 606 → ∀ W : Finset ℂ, W.card = n →
    ∀ c : ℂ, ∀ ρ : ℝ, 0 < ρ →
    (∃ C : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C) →
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon n c a

/-- The conjecture for n ≥ 607 (all W, c and ρ as in the target). -/
def H2 : Prop :=
  ∀ n : ℕ, 607 ≤ n → ∀ W : Finset ℂ, W.card = n →
    ∀ c : ℂ, ∀ ρ : ℝ, 0 < ρ →
    (∃ C : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = C) →
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon n c a

/-- The real inequality step: |t| ^ 2 = 2ab and |t| (ρ ^ 2 + 2 (a ^ 2 + b ^ 2)) ≤ ab (a + b) force t = 0. -/
theorem real_step (a b T ρ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) (hρ : 0 < ρ)
    (h1 : T ^ 2 = 2 * a * b) (h2 : T * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2)) ≤ a ^ 2 * b + a * b ^ 2) :
    T = 0 := by
  by_contra hT0
  have hTp : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  have hab : 0 < a * b := by nlinarith
  have hK : 0 ≤ T * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2)) := by positivity
  have h3 : (T * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2))) ^ 2 ≤ (a ^ 2 * b + a * b ^ 2) ^ 2 :=
    pow_le_pow_left₀ hK h2 2
  have h4 : (a * b) * (2 * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2)) ^ 2) ≤
      (a * b) * ((a * b) * (a + b) ^ 2) := by
    have e1 : (T * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2))) ^ 2 =
        T ^ 2 * (ρ ^ 2 + 2 * (a ^ 2 + b ^ 2)) ^ 2 := by ring
    rw [e1, h1] at h3
    linarith
  have h5 := le_of_mul_le_mul_left h4 hab
  have h6 : (a * b) * (a + b) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (add_nonneg (mul_nonneg ha hb)
      (add_nonneg (sq_nonneg a) (sq_nonneg b)))]
  nlinarith [sq_nonneg (a ^ 2 + b ^ 2), pow_pos hρ 2, pow_pos hρ 4]

/-- Fourier on Z/3: from Σ u ^ 2 = 0 and Σ (ρ ^ 2 + |u| ^ 2) u = 0 the u_j form a (1, ω, ω ^ 2) or a (1, ω ^ 2, ω). -/
theorem core (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (hc : conj ω = ω ^ 2) (ρ : ℝ) (hρ : 0 < ρ)
    (u0 u1 u2 : ℂ) (hY : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 0)
    (hX : ((ρ : ℂ) ^ 2 + u0 * conj u0) * u0 + ((ρ : ℂ) ^ 2 + u1 * conj u1) * u1 +
      ((ρ : ℂ) ^ 2 + u2 * conj u2) * u2 = 0) :
    ∃ a : ℂ, (u0 = a ∧ u1 = a * ω ∧ u2 = a * ω ^ 2) ∨ (u0 = a ∧ u1 = a * ω ^ 2 ∧ u2 = a * ω) := by
  obtain ⟨t, α, β, rfl, rfl, rfl⟩ : ∃ t α β : ℂ, u0 = t + α + β ∧
      u1 = t + α * ω + β * ω ^ 2 ∧ u2 = t + α * ω ^ 2 + β * ω :=
    ⟨(u0 + u1 + u2) / 3, (u0 + ω ^ 2 * u1 + ω * u2) / 3, (u0 + ω * u1 + ω ^ 2 * u2) / 3,
      by linear_combination (-(1/3 : ℂ) * u2 - (1/3) * u1) * hω,
      by linear_combination (-((1/3)*u2 + (-2/3)*u1 + (1/3)*u0 + (-1/3)*ω*u2 + (2/3)*ω*u1 +
        (1/3)*ω^2*u2)) * hω,
      by linear_combination (-((-2/3)*u2 + (1/3)*u1 + (1/3)*u0 + (2/3)*ω*u2 + (-1/3)*ω*u1 +
        (1/3)*ω^2*u1)) * hω⟩
  have hY' : 3 * t ^ 2 + 6 * α * β = 0 := by
    linear_combination hY - (β^2 + (-4*α*β) + (α^2) + (2*t*β) + (2*t*α) + (-1*ω*β^2) +
      (4*ω*α*β) + (-1*ω*α^2) + (ω^2*β^2) + (ω^2*α^2)) * hω
  have c0 : conj (t + α + β) = conj t + conj α + conj β := by simp
  have c1 : conj (t + α * ω + β * ω ^ 2) = conj t + conj α * ω ^ 2 + conj β * ω ^ 4 := by
    simp only [map_add, map_mul, map_pow, hc]; ring
  have c2 : conj (t + α * ω ^ 2 + β * ω) = conj t + conj α * ω ^ 4 + conj β * ω ^ 2 := by
    simp only [map_add, map_mul, map_pow, hc]; ring
  rw [c0, c1, c2] at hX
  set T := conj t
  set A := conj α
  set B := conj β
  set R : ℂ := (ρ : ℂ) ^ 2 with hR
  have hX' : 3*R*t + 3*t^2*T + 6*t*(α*A + β*B) + 6*T*α*β + 3*(α^2*B + A*β^2) = 0 := by
    linear_combination hX - ((β*R) + (β^2*B) + (-2*A*β^2) + (α*R) + (2*α*β*B) + (2*α*A*β) +
      (-2*α^2*B) + (α^2*A) + (T*β^2) + (-4*T*α*β) + (T*α^2) + (-4*t*β*B) + (2*t*A*β) +
      (2*t*α*B) + (-4*t*α*A) + (2*t*T*β) + (2*t*T*α) + (t^2*B) + (t^2*A) + (-1*ω*β^2*B) +
      (2*ω*A*β^2) + (-2*ω*α*β*B) + (-2*ω*α*A*β) + (2*ω*α^2*B) + (-1*ω*α^2*A) +
      (-1*ω*T*β^2) + (4*ω*T*α*β) + (-1*ω*T*α^2) + (4*ω*t*β*B) + (-2*ω*t*A*β) +
      (-2*ω*t*α*B) + (4*ω*t*α*A) + (-1*ω*t^2*B) + (-1*ω*t^2*A) + (ω^2*T*β^2) +
      (ω^2*T*α^2) + (ω^2*t^2*B) + (ω^2*t^2*A) + (ω^3*β^2*B) + (-2*ω^3*A*β^2) +
      (2*ω^3*α*β*B) + (2*ω^3*α*A*β) + (-2*ω^3*α^2*B) + (ω^3*α^2*A) + (-2*ω^3*t*β*B) +
      (2*ω^3*t*A*β) + (2*ω^3*t*α*B) + (-2*ω^3*t*α*A) + (2*ω^4*A*β^2) + (-2*ω^4*α*β*B) +
      (-2*ω^4*α*A*β) + (2*ω^4*α^2*B) + (2*ω^4*t*β*B) + (2*ω^4*t*α*A) + (-1*ω^5*β^2*B) +
      (2*ω^5*α*β*B) + (2*ω^5*α*A*β) + (-1*ω^5*α^2*A) + (ω^6*β^2*B) + (ω^6*α^2*A)) * hω
  have hE : t * (R + 2 * (α * A + β * B)) = -(α ^ 2 * B + A * β ^ 2) := by
    linear_combination hX' / 3 - T * hY' / 3
  have hαA : α * A = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hβB : β * B = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hK : R + 2 * (α * A + β * B) = ((ρ ^ 2 + 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) : ℝ) : ℂ) := by
    rw [hαA, hβB, hR]; push_cast; ring
  have hn1 : ‖t‖ ^ 2 = 2 * ‖α‖ * ‖β‖ := by
    have : t ^ 2 = -2 * α * β := by linear_combination hY' / 3
    have := congrArg norm this
    simp only [norm_pow, norm_mul, norm_neg] at this
    rw [this]; norm_num
  have hn2 : ‖t‖ * (ρ ^ 2 + 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2)) ≤ ‖α‖ ^ 2 * ‖β‖ + ‖α‖ * ‖β‖ ^ 2 := by
    have h := congrArg norm hE
    rw [hK, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    rw [h]
    calc ‖α ^ 2 * B + A * β ^ 2‖ ≤ ‖α ^ 2 * B‖ + ‖A * β ^ 2‖ := norm_add_le _ _
      _ = ‖α‖ ^ 2 * ‖β‖ + ‖α‖ * ‖β‖ ^ 2 := by
        simp only [norm_mul, norm_pow, B, A, Complex.norm_conj]
  have ht : t = 0 := by
    have := real_step ‖α‖ ‖β‖ ‖t‖ ρ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hρ hn1 hn2
    exact norm_eq_zero.mp this
  subst ht
  have hαβ : α * β = 0 := by linear_combination hY' / 6
  rcases mul_eq_zero.mp hαβ with h | h
  · subst h
    exact ⟨β, Or.inr ⟨by ring, by ring, by ring⟩⟩
  · subst h
    exact ⟨α, Or.inl ⟨by ring, by ring, by ring⟩⟩
/-- Constancy at five points of the unit circle gives Y = Σ u ^ 2 = 0 and X = Σ (ρ ^ 2 + |u| ^ 2) u = 0. -/
theorem evals (u0 u1 u2 : ℂ) (ρ C : ℝ) (hρ : 0 < ρ)
    (h : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 →
      ((ρ * p - u0.re) ^ 2 + (ρ * q - u0.im) ^ 2) ^ 2 +
      ((ρ * p - u1.re) ^ 2 + (ρ * q - u1.im) ^ 2) ^ 2 +
      ((ρ * p - u2.re) ^ 2 + (ρ * q - u2.im) ^ 2) ^ 2 = C) :
    u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 0 ∧
    ((ρ : ℂ) ^ 2 + u0 * conj u0) * u0 + ((ρ : ℂ) ^ 2 + u1 * conj u1) * u1 +
      ((ρ : ℂ) ^ 2 + u2 * conj u2) * u2 = 0 := by
  have h1 := h 1 0 (by norm_num)
  have h2 := h (-1) 0 (by norm_num)
  have h3 := h 0 1 (by norm_num)
  have h4 := h 0 (-1) (by norm_num)
  have h5 := h (3 / 5) (4 / 5) (by norm_num)
  set x0 := u0.re
  set y0 := u0.im
  set x1 := u1.re
  set y1 := u1.im
  set x2 := u2.re
  set y2 := u2.im
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hax : (ρ ^ 2 + x0 ^ 2 + y0 ^ 2) * x0 + (ρ ^ 2 + x1 ^ 2 + y1 ^ 2) * x1 +
      (ρ ^ 2 + x2 ^ 2 + y2 ^ 2) * x2 = 0 := by
    have e : (8 * ρ) * ((ρ ^ 2 + x0 ^ 2 + y0 ^ 2) * x0 + (ρ ^ 2 + x1 ^ 2 + y1 ^ 2) * x1 +
      (ρ ^ 2 + x2 ^ 2 + y2 ^ 2) * x2) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (by positivity)
    · exact e
  have hay : (ρ ^ 2 + x0 ^ 2 + y0 ^ 2) * y0 + (ρ ^ 2 + x1 ^ 2 + y1 ^ 2) * y1 +
      (ρ ^ 2 + x2 ^ 2 + y2 ^ 2) * y2 = 0 := by
    have e : (8 * ρ) * ((ρ ^ 2 + x0 ^ 2 + y0 ^ 2) * y0 + (ρ ^ 2 + x1 ^ 2 + y1 ^ 2) * y1 +
      (ρ ^ 2 + x2 ^ 2 + y2 ^ 2) * y2) = 0 := by linear_combination h4 - h3
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (by positivity)
    · exact e
  have hq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) = 0 := by
    have e : (4 * ρ ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)) = 0 := by
      linear_combination h1 - h3 + 4 * ρ * hax - 4 * ρ * hay
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (by positivity)
    · exact e
  have hp : x0 * y0 + x1 * y1 + x2 * y2 = 0 := by
    have e : (96 / 25 * ρ ^ 2) * (x0 * y0 + x1 * y1 + x2 * y2) = 0 := by
      linear_combination h5 - h1 + 4 * ρ * ((3 / 5 - 1) * hax + (4 / 5) * hay) +
        (64 / 25) * ρ ^ 2 * hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e (by positivity)
    · exact e
  constructor
  · apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.zero_re]
      linear_combination hq
    · simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.zero_im]
      linear_combination 2 * hp
  · apply Complex.ext
    · simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.add_im]
      linear_combination hax
    · simp only [pow_two, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, Complex.add_re]
      linear_combination hay


/-- Facts on ω = exp (2πi/3). -/
theorem om_cube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_two_pi_mul_I

theorem om_ne_one : Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : (1 - 3 * (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by linear_combination 3 * hn
  rcases mul_eq_zero.mp e with e | e
  · have e3 : ((3 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination -e
    have e4 : 3 * n = 1 := Int.cast_injective e3
    omega
  · exact hpi e

theorem om_sum : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
    Complex.exp (2 * Real.pi * Complex.I / 3) + 1 = 0 := by
  have e : (Complex.exp (2 * Real.pi * Complex.I / 3) - 1) *
      (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 +
        Complex.exp (2 * Real.pi * Complex.I / 3) + 1) = 0 := by
    linear_combination om_cube
  rcases mul_eq_zero.mp e with e | e
  · exact absurd (sub_eq_zero.mp e) om_ne_one
  · exact e

theorem om_conj : conj (Complex.exp (2 * Real.pi * Complex.I / 3)) =
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
  rw [← Complex.exp_conj]
  have e : conj (2 * Real.pi * Complex.I / 3 : ℂ) = -(2 * Real.pi * Complex.I / 3) := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [e]
  calc Complex.exp (-(2 * Real.pi * Complex.I / 3))
      = Complex.exp (-(2 * Real.pi * Complex.I / 3)) *
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 := by rw [om_cube, mul_one]
    _ = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- The regular triangle as a three-element set. -/
theorem poly3 (c a : ℂ) : regularPolygon 3 c a = {c + a,
    c + a * Complex.exp (2 * Real.pi * Complex.I / 3),
    c + a * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2} := by
  have e0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = 1 := by
    simp
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
    congr 1
    push_cast
    ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold regularPolygon
  rw [show Finset.range 3 = {0, 1, 2} by rfl]
  simp only [Finset.image_insert, Finset.image_singleton, e0, e1, e2, mul_one]

/-- The case n = 3 of the target. -/
theorem case3 (W : Finset ℂ) (hW : W.card = 3) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hC : ∃ C : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * 3 - 2) = C) :
    ∃ a : ℂ, a ≠ 0 ∧ W = regularPolygon 3 c a := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨w0, w1, w2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hW
  have hn4 : ∀ v : ℂ, ‖v‖ ^ 4 = (v.re ^ 2 + v.im ^ 2) ^ 2 := by
    intro v
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hev := evals (w0 - c) (w1 - c) (w2 - c) ρ C hρ (by
    intro p q hpq
    have hz : ‖(c + ⟨ρ * p, ρ * q⟩) - c‖ = ρ := by
      rw [add_sub_cancel_left]
      have e : ‖(⟨ρ * p, ρ * q⟩ : ℂ)‖ ^ 2 = ρ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        linear_combination ρ ^ 2 * hpq
      exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).mp e
    have h := hC _ hz
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at h
    norm_num only at h
    rw [hn4, hn4, hn4] at h
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im] at h ⊢
    linear_combination h)
  obtain ⟨hY, hX⟩ := hev
  obtain ⟨a, ha⟩ := core _ om_sum om_conj ρ hρ _ _ _ hY hX
  rcases ha with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · refine ⟨a, ?_, ?_⟩
    · rintro rfl
      apply h01
      linear_combination e0 - e1
    · rw [poly3, show w0 = c + a by linear_combination e0,
        show w1 = c + a * Complex.exp (2 * Real.pi * Complex.I / 3) by linear_combination e1,
        show w2 = c + a * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 by
          linear_combination e2]
  · refine ⟨a, ?_, ?_⟩
    · rintro rfl
      apply h01
      linear_combination e0 - e1
    · rw [poly3, show w0 = c + a by linear_combination e0,
        show w1 = c + a * Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 by linear_combination e1,
        show w2 = c + a * Complex.exp (2 * Real.pi * Complex.I / 3) by
          linear_combination e2, Finset.pair_comm]

/-- The reduction: H1 and H2 give the target; n = 3 is proved above. -/
theorem main : H1 → H2 → type_of% @OMA.S_nikolov_rafailov_constant_powered_distance_sums.main := by
  intro h1 h2 n hn W hW c ρ hρ hC
  rcases (show n = 3 ∨ (4 ≤ n ∧ n ≤ 606) ∨ 607 ≤ n by omega) with h | h | h
  · subst h
    exact case3 W hW c ρ hρ hC
  · exact h1 n h.1 h.2 W hW c ρ hρ hC
  · exact h2 n h W hW c ρ hρ hC

end OMA.R_nikolov_rafailov_constant_powered_distance_sums_R1
