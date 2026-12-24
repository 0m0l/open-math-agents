import OMAStatements.S_minc_marcus_block_permanent_inequality

-- Reduction minc-marcus-block-permanent-inequality.R1 of Marcus's block-permanent inequality
-- (Minc list, conjecture 9).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: problem page https://lefttosolve.com/p/minc-marcus-block-permanent-inequality and
-- the statement's source, Y. Lavi's page on conjecture 9 of Minc's list; H. Minc, Permanents
-- (Addison-Wesley, 1978). The case m = 2 is reported there as a consequence of
-- E. H. Lieb, Proofs of some conjectures on permanents, J. Math. Mech. 16 (1966), 127-134, and
-- the cases m ≤ 4 are reported as proved by D. Tubbenhauer (arXiv 2611.22058); neither is used
-- here, and the preprint was not checked.
-- The target: for m, k ≥ 1 and a hermitian positive semidefinite A of size m k, split into m by m
-- blocks of size k, let G be the m by m matrix of the permanents of the blocks. Then
-- Re per A ≥ Re per G, and for k ≥ 2 with positive definite diagonal blocks, equality holds
-- exactly when every off-diagonal block is zero.
--
-- What is proved here, with no gaps, both parts of the target:
-- (a) m = 1, any k: G is the 1 by 1 matrix (per A), so the two sides are equal; the equality
--     clause holds because there are no off-diagonal blocks.
-- (b) k = 1, any m: G is A after renaming the indices, so the two sides are equal (the equality
--     clause needs k ≥ 2).
-- (c) m = k = 2. Write B, C and D for the blocks (0,0), (0,1) and (1,1); the block (1,0) is
--     the conjugate transpose of C. Expanding the 4 by 4 permanent (24 terms) gives
--     per A - per G = tr (K Ñ), with K = Cᵀ M conj C, where M is B with both indices
--     swapped and Ñ is D with both indices swapped. K and Ñ are 2 by 2 positive
--     semidefinite: the diagonal of K consists of quadratic forms of M, and
--     det K = det B · |det C| ^ 2. For 2 by 2 positive semidefinite P and Q,
--     Re tr (P Q) ≥ 0, since |Re (p01 q10)| ≤ √(p00 p11 q00 q11) and
--     2 √(p00 q00 p11 q11) ≤ p00 q00 + p11 q11. If B and D are positive definite and
--     equality holds, the same bounds force the diagonal of K to vanish, and since M is
--     positive definite both columns of C are zero; conversely C = 0 gives equality.
-- (d) the case split on m and k.
-- What is left: H1 (m = 2, every k ≥ 3) and H2 (every m ≥ 3, k ≥ 2), each with both parts.

namespace OMA.R_minc_marcus_block_permanent_inequality_R1
open OMA.S_minc_marcus_block_permanent_inequality
open scoped ComplexOrder

/-- Two blocks of any size k ≥ 3: the inequality, and the equality case when both diagonal
blocks are positive definite. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ, IsHermitianPSD A →
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin 2, IsHermitianPD (block A i i)) →
      ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
        ∀ i j : Fin 2, i ≠ j → block A i j = 0))

/-- At least three blocks, of any size k ≥ 2: the inequality, and the equality case when every
diagonal block is positive definite. -/
def H2 : Prop :=
  ∀ m k : ℕ, 3 ≤ m → 2 ≤ k → ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ, IsHermitianPSD A →
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin m, IsHermitianPD (block A i i)) →
      ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
        ∀ i j : Fin m, i ≠ j → block A i j = 0))

/-- Trace of a product of two 2 by 2 positive semidefinite matrices, in real coordinates. -/
theorem tr_real (p0 p1 q0 q1 a b c d : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0)
    (hq1 : 0 ≤ q1) (hp : a ^ 2 + b ^ 2 ≤ p0 * p1) (hq : c ^ 2 + d ^ 2 ≤ q0 * q1) :
    0 ≤ p0 * q0 + p1 * q1 + 2 * (a * c + b * d) := by
  have hs : 0 ≤ p0 * q0 + p1 * q1 := by positivity
  have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have h2 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤ (p0 * p1) * (q0 * q1) :=
    mul_le_mul hp hq (by positivity) (by positivity)
  have h3 : 4 * ((p0 * p1) * (q0 * q1)) ≤ (p0 * q0 + p1 * q1) ^ 2 := by
    nlinarith [sq_nonneg (p0 * q0 - p1 * q1)]
  have h4 : (2 * (a * c + b * d)) ^ 2 ≤ (p0 * q0 + p1 * q1) ^ 2 := by nlinarith
  have h5 := abs_le_of_sq_le_sq' h4 hs
  linarith [h5.1]

/-- Equality case of `tr_real` when the second matrix is positive definite. -/
theorem tr_real_zero (p0 p1 q0 q1 a b c d : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 < q0)
    (hq1 : 0 < q1) (hp : a ^ 2 + b ^ 2 ≤ p0 * p1) (hq : c ^ 2 + d ^ 2 < q0 * q1)
    (h : p0 * q0 + p1 * q1 + 2 * (a * c + b * d) = 0) : p0 = 0 ∧ p1 = 0 := by
  have h1 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have h2 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) ≤ (p0 * p1) * (c ^ 2 + d ^ 2) :=
    mul_le_mul_of_nonneg_right hp (by positivity)
  have h3 : 4 * ((p0 * p1) * (q0 * q1)) ≤ (p0 * q0 + p1 * q1) ^ 2 := by
    nlinarith [sq_nonneg (p0 * q0 - p1 * q1)]
  have hx : p0 * q0 + p1 * q1 = -2 * (a * c + b * d) := by linarith
  have h4 : (p0 * p1) * (q0 * q1 - (c ^ 2 + d ^ 2)) ≤ 0 := by
    have : (p0 * q0 + p1 * q1) ^ 2 = 4 * (a * c + b * d) ^ 2 := by rw [hx]; ring
    nlinarith
  have hpp : p0 * p1 = 0 := by
    have hpos : 0 < q0 * q1 - (c ^ 2 + d ^ 2) := by linarith
    have hnn : 0 ≤ p0 * p1 := mul_nonneg hp0 hp1
    by_contra hne
    have : 0 < p0 * p1 := lt_of_le_of_ne hnn (Ne.symm hne)
    have := mul_pos this hpos
    linarith
  have hs : (p0 * q0 + p1 * q1) ^ 2 ≤ 0 := by
    have : (p0 * q0 + p1 * q1) ^ 2 = 4 * (a * c + b * d) ^ 2 := by rw [hx]; ring
    rw [hpp] at h2
    nlinarith
  have hs0 : p0 * q0 + p1 * q1 = 0 := by nlinarith [sq_nonneg (p0 * q0 + p1 * q1)]
  have ha : p0 * q0 = 0 := by nlinarith [mul_nonneg hp0 hq0.le, mul_nonneg hp1 hq1.le]
  have hb : p1 * q1 = 0 := by nlinarith [mul_nonneg hp0 hq0.le, mul_nonneg hp1 hq1.le]
  exact ⟨(mul_eq_zero.mp ha).resolve_right hq0.ne', (mul_eq_zero.mp hb).resolve_right hq1.ne'⟩

/-- The quadratic form of a 2 by 2 positive semidefinite matrix, in real coordinates. -/
theorem quad_real (m0 m1 p q u0 v0 u1 v1 : ℝ) (h0 : 0 ≤ m0) (h1 : 0 ≤ m1)
    (h : p ^ 2 + q ^ 2 ≤ m0 * m1) :
    0 ≤ m0 * (u0 ^ 2 + v0 ^ 2) + m1 * (u1 ^ 2 + v1 ^ 2) +
      2 * (p * (u0 * u1 + v0 * v1) - q * (v0 * u1 - u0 * v1)) := by
  have key : m0 * (m0 * (u0 ^ 2 + v0 ^ 2) + m1 * (u1 ^ 2 + v1 ^ 2) +
      2 * (p * (u0 * u1 + v0 * v1) - q * (v0 * u1 - u0 * v1))) =
      (m0 * u0 + p * u1 + q * v1) ^ 2 + (m0 * v0 + p * v1 - q * u1) ^ 2 +
        (m0 * m1 - (p ^ 2 + q ^ 2)) * (u1 ^ 2 + v1 ^ 2) := by ring
  rcases h0.lt_or_eq with hm | hm
  · have : 0 ≤ m0 * (m0 * (u0 ^ 2 + v0 ^ 2) + m1 * (u1 ^ 2 + v1 ^ 2) +
        2 * (p * (u0 * u1 + v0 * v1) - q * (v0 * u1 - u0 * v1))) := by
      rw [key]
      have : 0 ≤ m0 * m1 - (p ^ 2 + q ^ 2) := by linarith
      positivity
    exact (mul_nonneg_iff_of_pos_left hm).mp this
  · subst hm
    have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    subst hp hq
    nlinarith [sq_nonneg u1, sq_nonneg v1]

/-- Equality case of `quad_real` for a positive definite matrix. -/
theorem quad_real_zero (m0 m1 p q u0 v0 u1 v1 : ℝ) (h0 : 0 < m0)
    (h : p ^ 2 + q ^ 2 < m0 * m1)
    (hz : m0 * (u0 ^ 2 + v0 ^ 2) + m1 * (u1 ^ 2 + v1 ^ 2) +
      2 * (p * (u0 * u1 + v0 * v1) - q * (v0 * u1 - u0 * v1)) = 0) :
    u0 = 0 ∧ v0 = 0 ∧ u1 = 0 ∧ v1 = 0 := by
  have key : (m0 * u0 + p * u1 + q * v1) ^ 2 + (m0 * v0 + p * v1 - q * u1) ^ 2 +
        (m0 * m1 - (p ^ 2 + q ^ 2)) * (u1 ^ 2 + v1 ^ 2) = 0 := by
    have : m0 * (m0 * (u0 ^ 2 + v0 ^ 2) + m1 * (u1 ^ 2 + v1 ^ 2) +
      2 * (p * (u0 * u1 + v0 * v1) - q * (v0 * u1 - u0 * v1))) = 0 := by rw [hz]; ring
    linear_combination this
  have hd : 0 < m0 * m1 - (p ^ 2 + q ^ 2) := by linarith
  have e1 : (m0 * u0 + p * u1 + q * v1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (m0 * u0 + p * u1 + q * v1), sq_nonneg (m0 * v0 + p * v1 - q * u1),
      mul_nonneg hd.le (add_nonneg (sq_nonneg u1) (sq_nonneg v1))]
  have e2 : (m0 * v0 + p * v1 - q * u1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (m0 * u0 + p * u1 + q * v1), sq_nonneg (m0 * v0 + p * v1 - q * u1),
      mul_nonneg hd.le (add_nonneg (sq_nonneg u1) (sq_nonneg v1))]
  have e3 : (m0 * m1 - (p ^ 2 + q ^ 2)) * (u1 ^ 2 + v1 ^ 2) = 0 := by
    nlinarith [sq_nonneg (m0 * u0 + p * u1 + q * v1), sq_nonneg (m0 * v0 + p * v1 - q * u1),
      mul_nonneg hd.le (add_nonneg (sq_nonneg u1) (sq_nonneg v1))]
  have e4 : u1 ^ 2 + v1 ^ 2 = 0 := (mul_eq_zero.mp e3).resolve_left hd.ne'
  have hu1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg v1]
  have hv1 : v1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg v1]
  subst hu1 hv1
  have hu0 : m0 * u0 = 0 := by simpa using e1
  have hv0 : m0 * v0 = 0 := by simpa using e2
  exact ⟨(mul_eq_zero.mp hu0).resolve_left h0.ne', (mul_eq_zero.mp hv0).resolve_left h0.ne',
    rfl, rfl⟩

/-- The trace of a product of two 2 by 2 positive semidefinite matrices has nonnegative real
part. -/
theorem tr_cx (p00 p01 p10 p11 q00 q01 q10 q11 : ℂ) (hp10 : p10 = star p01)
    (hp00 : p00.im = 0) (hp11 : p11.im = 0) (hp0 : 0 ≤ p00.re) (hp1 : 0 ≤ p11.re)
    (hp : Complex.normSq p01 ≤ p00.re * p11.re) (hq10 : q10 = star q01)
    (hq00 : q00.im = 0) (hq11 : q11.im = 0) (hq0 : 0 ≤ q00.re) (hq1 : 0 ≤ q11.re)
    (hq : Complex.normSq q01 ≤ q00.re * q11.re) :
    0 ≤ (p00 * q00 + p01 * q10 + p10 * q01 + p11 * q11).re := by
  have h := tr_real p00.re p11.re q00.re q11.re p01.re p01.im q01.re q01.im hp0 hp1 hq0 hq1
    (by rw [Complex.normSq_apply] at hp; nlinarith) (by rw [Complex.normSq_apply] at hq; nlinarith)
  subst hp10 hq10
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hp00, hp11, hq00, hq11]
  linarith

/-- Equality case of `tr_cx` when the second matrix is positive definite. -/
theorem tr_cx_zero (p00 p01 p10 p11 q00 q01 q10 q11 : ℂ) (hp10 : p10 = star p01)
    (hp00 : p00.im = 0) (hp11 : p11.im = 0) (hp0 : 0 ≤ p00.re) (hp1 : 0 ≤ p11.re)
    (hp : Complex.normSq p01 ≤ p00.re * p11.re) (hq10 : q10 = star q01)
    (hq00 : q00.im = 0) (hq11 : q11.im = 0) (hq0 : 0 < q00.re) (hq1 : 0 < q11.re)
    (hq : Complex.normSq q01 < q00.re * q11.re)
    (h : (p00 * q00 + p01 * q10 + p10 * q01 + p11 * q11).re = 0) :
    p00.re = 0 ∧ p11.re = 0 := by
  subst hp10 hq10
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hp00, hp11, hq00, hq11] at h
  exact tr_real_zero p00.re p11.re q00.re q11.re p01.re p01.im q01.re q01.im hp0 hp1 hq0 hq1
    (by rw [Complex.normSq_apply] at hp; nlinarith) (by rw [Complex.normSq_apply] at hq; nlinarith)
    (by linarith)

/-- The quadratic form of a 2 by 2 positive semidefinite matrix is a nonnegative real. -/
theorem quad_cx (m00 m01 m11 z0 z1 : ℂ) (h00 : m00.im = 0) (h11 : m11.im = 0)
    (h0 : 0 ≤ m00.re) (h1 : 0 ≤ m11.re) (h : Complex.normSq m01 ≤ m00.re * m11.re) :
    (z0 * m00 * star z0 + z0 * m01 * star z1 + z1 * star m01 * star z0 +
      z1 * m11 * star z1).im = 0 ∧
    0 ≤ (z0 * m00 * star z0 + z0 * m01 * star z1 + z1 * star m01 * star z0 +
      z1 * m11 * star z1).re := by
  have hq := quad_real m00.re m11.re m01.re m01.im z0.re z0.im z1.re z1.im h0 h1
    (by rw [Complex.normSq_apply] at h; nlinarith)
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, h00, h11]
  constructor
  · ring
  · nlinarith [hq]

/-- Equality case of `quad_cx` for a positive definite matrix. -/
theorem quad_cx_zero (m00 m01 m11 z0 z1 : ℂ) (h00 : m00.im = 0) (h11 : m11.im = 0)
    (h0 : 0 < m00.re) (h : Complex.normSq m01 < m00.re * m11.re)
    (hz : (z0 * m00 * star z0 + z0 * m01 * star z1 + z1 * star m01 * star z0 +
      z1 * m11 * star z1).re = 0) : z0 = 0 ∧ z1 = 0 := by
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, h00, h11] at hz
  obtain ⟨a, b, c, d⟩ := quad_real_zero m00.re m11.re m01.re m01.im z0.re z0.im z1.re z1.im h0
    (by rw [Complex.normSq_apply] at h; nlinarith) (by linarith)
  exact ⟨Complex.ext a b, Complex.ext c d⟩

/-- The matrix K = Cᵀ M conj C built from a 2 by 2 positive semidefinite B (M is B with both
indices swapped) and the columns x, y of C is positive semidefinite. -/
theorem K_cx (b00 b01 b10 b11 x0 x1 y0 y1 : ℂ) (hb10 : b10 = star b01) (h00 : b00.im = 0)
    (h11 : b11.im = 0) (h0 : 0 ≤ b00.re) (h1 : 0 ≤ b11.re)
    (h : Complex.normSq b01 ≤ b00.re * b11.re) :
    y0 * b11 * star x0 + y0 * b10 * star x1 + y1 * b01 * star x0 + y1 * b00 * star x1 =
      star (x0 * b11 * star y0 + x0 * b10 * star y1 + x1 * b01 * star y0 + x1 * b00 * star y1) ∧
    (x0 * b11 * star x0 + x0 * b10 * star x1 + x1 * b01 * star x0 + x1 * b00 * star x1).im = 0 ∧
    (y0 * b11 * star y0 + y0 * b10 * star y1 + y1 * b01 * star y0 + y1 * b00 * star y1).im = 0 ∧
    0 ≤ (x0 * b11 * star x0 + x0 * b10 * star x1 + x1 * b01 * star x0 + x1 * b00 * star x1).re ∧
    0 ≤ (y0 * b11 * star y0 + y0 * b10 * star y1 + y1 * b01 * star y0 + y1 * b00 * star y1).re ∧
    Complex.normSq (x0 * b11 * star y0 + x0 * b10 * star y1 + x1 * b01 * star y0 +
        x1 * b00 * star y1) ≤
      (x0 * b11 * star x0 + x0 * b10 * star x1 + x1 * b01 * star x0 + x1 * b00 * star x1).re *
      (y0 * b11 * star y0 + y0 * b10 * star y1 + y1 * b01 * star y0 + y1 * b00 * star y1).re := by
  have hn : Complex.normSq (star b01) ≤ b11.re * b00.re := by
    rw [Complex.star_def, Complex.normSq_conj]; linarith
  have qx := quad_cx b11 (star b01) b00 x0 x1 h11 h00 h1 h0 hn
  have qy := quad_cx b11 (star b01) b00 y0 y1 h11 h00 h1 h0 hn
  rw [star_star] at qx qy
  subst hb10
  set K00 := x0 * b11 * star x0 + x0 * star b01 * star x1 + x1 * b01 * star x0 +
    x1 * b00 * star x1 with hK00
  set K11 := y0 * b11 * star y0 + y0 * star b01 * star y1 + y1 * b01 * star y0 +
    y1 * b00 * star y1 with hK11
  set K01 := x0 * b11 * star y0 + x0 * star b01 * star y1 + x1 * b01 * star y0 +
    x1 * b00 * star y1 with hK01
  have hK10 : y0 * b11 * star x0 + y0 * star b01 * star x1 + y1 * b01 * star x0 +
      y1 * b00 * star x1 = star K01 := by
    simp only [hK01, star_add, star_mul', Complex.star_def,
      Complex.conj_conj]
    have e0 : (starRingEnd ℂ) b11 = b11 := Complex.conj_eq_iff_im.mpr h11
    have e1 : (starRingEnd ℂ) b00 = b00 := Complex.conj_eq_iff_im.mpr h00
    rw [e0, e1]
    ring
  refine ⟨hK10, qx.1, qy.1, qx.2, qy.2, ?_⟩
  have hid : K00 * K11 - K01 * star K01 =
      (b00 * b11 - b01 * star b01) * ((x0 * y1 - x1 * y0) * star (x0 * y1 - x1 * y0)) := by
    rw [← hK10]
    simp only [hK00, hK11, hK01, star_sub, star_mul']
    ring
  have hre := congrArg Complex.re hid
  simp only [Complex.star_def, Complex.mul_conj] at hre
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, qx.1, qy.1,
    h00, h11, Complex.sub_im, Complex.mul_im] at hre
  have hw := Complex.normSq_nonneg (x0 * y1 - x1 * y0)
  have hb : 0 ≤ b00.re * b11.re - Complex.normSq b01 := by linarith
  nlinarith [mul_nonneg hb hw]


/-- The permanent does not change when rows and columns are renamed by the same bijection. -/
theorem per_reindex {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) : (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ (fun σ => ?_)
  simp only [Matrix.submatrix_apply, Equiv.permCongr_apply]
  exact Fintype.prod_equiv e _ _ (fun i => by simp)

/-- The permanent of a 2 by 2 matrix. -/
theorem per2 (X : Matrix (Fin 2) (Fin 2) ℂ) : X.permanent = X 0 0 * X 1 1 + X 0 1 * X 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply]
  simp
  ring

/-- The permanent of a 4 by 4 matrix, as 24 products. -/
theorem per4 (M : Matrix (Fin 4) (Fin 4) ℂ) : M.permanent =
    M 0 0 * M 1 1 * M 2 2 * M 3 3 +
    M 0 0 * M 1 1 * M 3 2 * M 2 3 +
    M 0 0 * M 2 1 * M 1 2 * M 3 3 +
    M 0 0 * M 2 1 * M 3 2 * M 1 3 +
    M 0 0 * M 3 1 * M 1 2 * M 2 3 +
    M 0 0 * M 3 1 * M 2 2 * M 1 3 +
    M 1 0 * M 0 1 * M 2 2 * M 3 3 +
    M 1 0 * M 0 1 * M 3 2 * M 2 3 +
    M 1 0 * M 2 1 * M 0 2 * M 3 3 +
    M 1 0 * M 2 1 * M 3 2 * M 0 3 +
    M 1 0 * M 3 1 * M 0 2 * M 2 3 +
    M 1 0 * M 3 1 * M 2 2 * M 0 3 +
    M 2 0 * M 0 1 * M 1 2 * M 3 3 +
    M 2 0 * M 0 1 * M 3 2 * M 1 3 +
    M 2 0 * M 1 1 * M 0 2 * M 3 3 +
    M 2 0 * M 1 1 * M 3 2 * M 0 3 +
    M 2 0 * M 3 1 * M 0 2 * M 1 3 +
    M 2 0 * M 3 1 * M 1 2 * M 0 3 +
    M 3 0 * M 0 1 * M 1 2 * M 2 3 +
    M 3 0 * M 0 1 * M 2 2 * M 1 3 +
    M 3 0 * M 1 1 * M 0 2 * M 2 3 +
    M 3 0 * M 1 1 * M 2 2 * M 0 3 +
    M 3 0 * M 2 1 * M 0 2 * M 1 3 +
    M 3 0 * M 2 1 * M 1 2 * M 0 3 := by
  simp only [Matrix.permanent, Finset.univ_perm_fin_succ, Finset.sum_map,
    ← Finset.univ_product_univ, Finset.sum_product, Equiv.toEmbedding_apply, Fin.sum_univ_succ,
    Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Equiv.swap_apply_def, Fin.ext_iff]
  ring

/-- The permanent of a matrix indexed by two blocks of size two. -/
theorem per22 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : A.permanent =
    A (0, 0) (0, 0) * A (0, 1) (0, 1) * A (1, 0) (1, 0) * A (1, 1) (1, 1) +
    A (0, 0) (0, 0) * A (0, 1) (0, 1) * A (1, 1) (1, 0) * A (1, 0) (1, 1) +
    A (0, 0) (0, 0) * A (1, 0) (0, 1) * A (0, 1) (1, 0) * A (1, 1) (1, 1) +
    A (0, 0) (0, 0) * A (1, 0) (0, 1) * A (1, 1) (1, 0) * A (0, 1) (1, 1) +
    A (0, 0) (0, 0) * A (1, 1) (0, 1) * A (0, 1) (1, 0) * A (1, 0) (1, 1) +
    A (0, 0) (0, 0) * A (1, 1) (0, 1) * A (1, 0) (1, 0) * A (0, 1) (1, 1) +
    A (0, 1) (0, 0) * A (0, 0) (0, 1) * A (1, 0) (1, 0) * A (1, 1) (1, 1) +
    A (0, 1) (0, 0) * A (0, 0) (0, 1) * A (1, 1) (1, 0) * A (1, 0) (1, 1) +
    A (0, 1) (0, 0) * A (1, 0) (0, 1) * A (0, 0) (1, 0) * A (1, 1) (1, 1) +
    A (0, 1) (0, 0) * A (1, 0) (0, 1) * A (1, 1) (1, 0) * A (0, 0) (1, 1) +
    A (0, 1) (0, 0) * A (1, 1) (0, 1) * A (0, 0) (1, 0) * A (1, 0) (1, 1) +
    A (0, 1) (0, 0) * A (1, 1) (0, 1) * A (1, 0) (1, 0) * A (0, 0) (1, 1) +
    A (1, 0) (0, 0) * A (0, 0) (0, 1) * A (0, 1) (1, 0) * A (1, 1) (1, 1) +
    A (1, 0) (0, 0) * A (0, 0) (0, 1) * A (1, 1) (1, 0) * A (0, 1) (1, 1) +
    A (1, 0) (0, 0) * A (0, 1) (0, 1) * A (0, 0) (1, 0) * A (1, 1) (1, 1) +
    A (1, 0) (0, 0) * A (0, 1) (0, 1) * A (1, 1) (1, 0) * A (0, 0) (1, 1) +
    A (1, 0) (0, 0) * A (1, 1) (0, 1) * A (0, 0) (1, 0) * A (0, 1) (1, 1) +
    A (1, 0) (0, 0) * A (1, 1) (0, 1) * A (0, 1) (1, 0) * A (0, 0) (1, 1) +
    A (1, 1) (0, 0) * A (0, 0) (0, 1) * A (0, 1) (1, 0) * A (1, 0) (1, 1) +
    A (1, 1) (0, 0) * A (0, 0) (0, 1) * A (1, 0) (1, 0) * A (0, 1) (1, 1) +
    A (1, 1) (0, 0) * A (0, 1) (0, 1) * A (0, 0) (1, 0) * A (1, 0) (1, 1) +
    A (1, 1) (0, 0) * A (0, 1) (0, 1) * A (1, 0) (1, 0) * A (0, 0) (1, 1) +
    A (1, 1) (0, 0) * A (1, 0) (0, 1) * A (0, 0) (1, 0) * A (0, 1) (1, 1) +
    A (1, 1) (0, 0) * A (1, 0) (0, 1) * A (0, 1) (1, 0) * A (0, 0) (1, 1) := by
  rw [← per_reindex (Equiv.mk ![(0, 0), (0, 1), (1, 0), (1, 1)]
    (fun p : Fin 2 × Fin 2 => ![![(0 : Fin 4), 1], ![2, 3]] p.1 p.2) (by decide) (by decide)) A,
    per4]
  rfl

/-- Read off a 2 by 2 positive semidefinite matrix: hermitian, real nonnegative diagonal and
nonnegative determinant. -/
theorem data_psd (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.PosSemidef) :
    M 1 0 = star (M 0 1) ∧ (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ 0 ≤ (M 0 0).re ∧
      0 ≤ (M 1 1).re ∧ Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  have h10 : M 1 0 = star (M 0 1) := (h.isHermitian.apply 1 0).symm
  have d0 := Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))
  have d1 := Complex.nonneg_iff.mp (h.diag_nonneg (i := 1))
  have hd := Complex.nonneg_iff.mp h.det_nonneg
  rw [Matrix.det_fin_two, h10] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← d0.2, ← d1.2] at hd
  refine ⟨h10, d0.2.symm, d1.2.symm, d0.1, d1.1, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith [hd.1]

/-- Read off a 2 by 2 positive definite matrix. -/
theorem data_pd (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.PosDef) :
    M 1 0 = star (M 0 1) ∧ (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ 0 < (M 0 0).re ∧
      0 < (M 1 1).re ∧ Complex.normSq (M 0 1) < (M 0 0).re * (M 1 1).re := by
  have h10 : M 1 0 = star (M 0 1) := (h.isHermitian.apply 1 0).symm
  have d0 := Complex.pos_iff.mp (h.diag_pos (i := 0))
  have d1 := Complex.pos_iff.mp (h.diag_pos (i := 1))
  have hd := Complex.pos_iff.mp h.det_pos
  rw [Matrix.det_fin_two, h10] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← d0.2, ← d1.2] at hd
  refine ⟨h10, d0.2.symm, d1.2.symm, d0.1, d1.1, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith [hd.1]

/-- The statement's positive semidefiniteness is Mathlib's. -/
theorem psd_of {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : IsHermitianPSD A) :
    A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA.1 (fun x => Complex.nonneg_iff.mpr
    ⟨hA.2 x, by simpa using (hA.1.im_star_dotProduct_mulVec_self x).symm⟩)

/-- The statement's positive definiteness is Mathlib's. -/
theorem pd_of {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : IsHermitianPD A) :
    A.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hA.1 (fun x hx => Complex.pos_iff.mpr
    ⟨hA.2 x hx, by simpa using (hA.1.im_star_dotProduct_mulVec_self x).symm⟩)


/-- For two blocks of size two, per A - per G is the trace of K Ñ, where K = Cᵀ M conj C with M
the first diagonal block with both indices swapped and Ñ the second diagonal block with both
indices swapped. -/
theorem gap22 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hH : A.IsHermitian) :
    A.permanent - (blockPermanentMatrix A).permanent =
      (A (0, 0) (1, 0) * A (0, 1) (0, 1) * star (A (0, 0) (1, 0)) +
        A (0, 0) (1, 0) * A (0, 1) (0, 0) * star (A (0, 1) (1, 0)) +
        A (0, 1) (1, 0) * A (0, 0) (0, 1) * star (A (0, 0) (1, 0)) +
        A (0, 1) (1, 0) * A (0, 0) (0, 0) * star (A (0, 1) (1, 0))) * A (1, 1) (1, 1) +
      (A (0, 0) (1, 0) * A (0, 1) (0, 1) * star (A (0, 0) (1, 1)) +
        A (0, 0) (1, 0) * A (0, 1) (0, 0) * star (A (0, 1) (1, 1)) +
        A (0, 1) (1, 0) * A (0, 0) (0, 1) * star (A (0, 0) (1, 1)) +
        A (0, 1) (1, 0) * A (0, 0) (0, 0) * star (A (0, 1) (1, 1))) * A (1, 0) (1, 1) +
      (A (0, 0) (1, 1) * A (0, 1) (0, 1) * star (A (0, 0) (1, 0)) +
        A (0, 0) (1, 1) * A (0, 1) (0, 0) * star (A (0, 1) (1, 0)) +
        A (0, 1) (1, 1) * A (0, 0) (0, 1) * star (A (0, 0) (1, 0)) +
        A (0, 1) (1, 1) * A (0, 0) (0, 0) * star (A (0, 1) (1, 0))) * A (1, 1) (1, 0) +
      (A (0, 0) (1, 1) * A (0, 1) (0, 1) * star (A (0, 0) (1, 1)) +
        A (0, 0) (1, 1) * A (0, 1) (0, 0) * star (A (0, 1) (1, 1)) +
        A (0, 1) (1, 1) * A (0, 0) (0, 1) * star (A (0, 0) (1, 1)) +
        A (0, 1) (1, 1) * A (0, 0) (0, 0) * star (A (0, 1) (1, 1))) * A (1, 0) (1, 0) := by
  rw [per22, per2]
  simp only [blockPermanentMatrix, per2, block]
  rw [← hH.apply (1, 0) (0, 0), ← hH.apply (1, 0) (0, 1), ← hH.apply (1, 1) (0, 0),
    ← hH.apply (1, 1) (0, 1)]
  ring


/-- The inequality for two blocks of size two. -/
theorem ineq22 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : IsHermitianPSD A) :
    0 ≤ (A.permanent - (blockPermanentMatrix A).permanent).re := by
  have hP := psd_of A hA
  obtain ⟨hb10, hb00, hb11, hb0, hb1, hb⟩ :=
    data_psd (block A 0 0) (hP.submatrix (fun r : Fin 2 => ((0 : Fin 2), r)))
  obtain ⟨hd10, hd00, hd11, hd0, hd1, hd⟩ :=
    data_psd (block A 1 1) (hP.submatrix (fun r : Fin 2 => ((1 : Fin 2), r)))
  simp only [block] at hb10 hb00 hb11 hb0 hb1 hb hd10 hd00 hd11 hd0 hd1 hd
  obtain ⟨hK10, hK00, hK11, hK0, hK1, hK⟩ := K_cx (A (0, 0) (0, 0)) (A (0, 0) (0, 1))
    (A (0, 1) (0, 0)) (A (0, 1) (0, 1)) (A (0, 0) (1, 0)) (A (0, 1) (1, 0)) (A (0, 0) (1, 1))
    (A (0, 1) (1, 1)) hb10 hb00 hb11 hb0 hb1 hb
  rw [gap22 A hA.1]
  refine tr_cx _ _ _ _ _ _ _ _ hK10 hK00 hK11 hK0 hK1 hK ?_ hd11 hd00 hd1 hd0 ?_
  · rw [hd10, star_star]
  · rw [hd10, Complex.star_def, Complex.normSq_conj]
    linarith

/-- The equality case for two blocks of size two with positive definite diagonal blocks. -/
theorem eq22 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : IsHermitianPSD A)
    (hD : ∀ i : Fin 2, IsHermitianPD (block A i i)) :
    (A.permanent.re = (blockPermanentMatrix A).permanent.re ↔
      ∀ i j : Fin 2, i ≠ j → block A i j = 0) := by
  have hP := psd_of A hA
  obtain ⟨hb10, hb00, hb11, hb0, hb1, hb⟩ := data_pd (block A 0 0) (pd_of _ (hD 0))
  obtain ⟨hd10, hd00, hd11, hd0, hd1, hd⟩ := data_pd (block A 1 1) (pd_of _ (hD 1))
  simp only [block] at hb10 hb00 hb11 hb0 hb1 hb hd10 hd00 hd11 hd0 hd1 hd
  obtain ⟨hK10, hK00, hK11, hK0, hK1, hK⟩ := K_cx (A (0, 0) (0, 0)) (A (0, 0) (0, 1))
    (A (0, 1) (0, 0)) (A (0, 1) (0, 1)) (A (0, 0) (1, 0)) (A (0, 1) (1, 0)) (A (0, 0) (1, 1))
    (A (0, 1) (1, 1)) hb10 hb00 hb11 hb0.le hb1.le hb.le
  have hgap := gap22 A hA.1
  have herm : ∀ r s : Fin 2, A (1, r) (0, s) = star (A (0, s) (1, r)) :=
    fun r s => (hA.1.apply (1, r) (0, s)).symm
  constructor
  · intro heq
    have hre : (A.permanent - (blockPermanentMatrix A).permanent).re = 0 := by
      rw [Complex.sub_re, heq, sub_self]
    rw [hgap] at hre
    obtain ⟨z0, z1⟩ := tr_cx_zero _ _ _ _ _ _ _ _ hK10 hK00 hK11 hK0 hK1 hK
      (by rw [hd10, star_star]) hd11 hd00 hd1 hd0
      (by rw [hd10, Complex.star_def, Complex.normSq_conj]; linarith) hre
    have hn : Complex.normSq (star (A (0, 0) (0, 1))) <
        (A (0, 1) (0, 1)).re * (A (0, 0) (0, 0)).re := by
      rw [Complex.star_def, Complex.normSq_conj]; linarith
    have cx := quad_cx_zero (A (0, 1) (0, 1)) (star (A (0, 0) (0, 1))) (A (0, 0) (0, 0))
      (A (0, 0) (1, 0)) (A (0, 1) (1, 0)) hb11 hb00 hb1 hn
      (by rw [star_star, ← hb10]; exact z0)
    have cy := quad_cx_zero (A (0, 1) (0, 1)) (star (A (0, 0) (0, 1))) (A (0, 0) (0, 0))
      (A (0, 0) (1, 1)) (A (0, 1) (1, 1)) hb11 hb00 hb1 hn
      (by rw [star_star, ← hb10]; exact z1)
    have hC : ∀ r s : Fin 2, A (0, r) (1, s) = 0 := by
      intro r s
      fin_cases r <;> fin_cases s
      · exact cx.1
      · exact cy.1
      · exact cx.2
      · exact cy.2
    intro i j hij
    funext r s
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show A (0, r) (1, s) = 0
      exact hC r s
    · show A (1, r) (0, s) = 0
      rw [herm, hC, star_zero]
    · exact absurd rfl hij
  · intro hz
    have hC : ∀ r s : Fin 2, A (0, r) (1, s) = 0 := fun r s =>
      congrFun (congrFun (hz 0 1 (by decide)) r) s
    have h0 : A.permanent - (blockPermanentMatrix A).permanent = 0 := by
      rw [hgap]
      simp [hC]
    rw [sub_eq_zero.mp h0]


/-- With one block, G is the 1 by 1 matrix (per A). -/
theorem case_m1 {k : ℕ} (A : Matrix (Fin 1 × Fin k) (Fin 1 × Fin k) ℂ) :
    (blockPermanentMatrix A).permanent = A.permanent := by
  rw [Matrix.permanent_eq_elem_of_subsingleton _ 0,
    ← per_reindex (Equiv.uniqueProd (Fin k) (Fin 1)).symm A]
  rfl

/-- With blocks of size one, G is A itself after renaming the indices. -/
theorem case_k1 {m : ℕ} (A : Matrix (Fin m × Fin 1) (Fin m × Fin 1) ℂ) :
    (blockPermanentMatrix A).permanent = A.permanent := by
  have h : blockPermanentMatrix A = A.submatrix (Equiv.prodUnique (Fin m) (Fin 1)).symm
      (Equiv.prodUnique (Fin m) (Fin 1)).symm := by
    funext i j
    rw [blockPermanentMatrix, Matrix.permanent_eq_elem_of_subsingleton _ 0]
    rfl
  rw [h, per_reindex]

theorem main : H1 → H2 → type_of% @OMA.S_minc_marcus_block_permanent_inequality.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro m k hm hk A hA
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · rw [case_m1]
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · rw [case_k1]
    rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    · rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
      · have h := ineq22 A hA
        rw [Complex.sub_re] at h
        linarith
      · exact (h1 k hk3 A hA).1
    · exact (h2 m k hm3 hk2 A hA).1
  · intro m k hm hk A hA hD
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · rw [case_m1]
      exact ⟨fun _ i j hij => absurd (Subsingleton.elim i j) hij, fun _ => rfl⟩
    rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
    · rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
      · exact eq22 A hA hD
      · exact (h1 k hk3 A hA).2 hD
    · exact (h2 m k hm3 hk A hA).2 hD

end OMA.R_minc_marcus_block_permanent_inequality_R1
