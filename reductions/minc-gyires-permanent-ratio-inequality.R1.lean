import OMAStatements.S_minc_gyires_permanent_ratio_inequality

-- Reduction minc-gyires-permanent-ratio-inequality.R1 of Gyires's permanent ratio inequality
-- (Minc's list, conjecture 20).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: B. Gyires, On permanent inequalities, Colloq. Math. Soc. Janos Bolyai 18 (1978),
-- 471-484; H. Minc, Permanents (1978), conjecture 20; listed at
-- https://yair-lavi.com/mincs-list/conjecture-20/
-- D. K. Chang, Linear and Multilinear Algebra 26 (1990), 207-213, proved the inequality for
-- n = 3 (without the equality clause). The argument below for n = 3 is self-contained.
-- The target: for n ≥ 1 and every real doubly stochastic n × n matrix A,
-- 4 per(A)^2 ≥ (n!/n^n) (per(A Aᵀ) + per(Aᵀ A) + 2 per(A^2)), with equality iff A = J.
--
-- What is proved here, with no gaps:
-- (a) n = 1: A = (1), both sides equal 4 and A = J.
-- (b) n = 2: A = [[a, 1 - a], [1 - a, a]] and the gap is 2 (2a - 1)^2; equality iff a = 1/2.
-- (c) n = 3, inequality and equality clause: write A = J + E with
--     E i j = u (j - i) + v (i + j) (indices mod 3, u and v summing to 0). For zero line sum M,
--     per (J + M) = 2/9 + |M|^2/6 + per M, and A Aᵀ, Aᵀ A, A^2 are J plus such matrices. With
--     al = (3/2)|u|^2, be = (3/2)|v|^2, X = (27/2) u0 u1 u2, Y = (27/2) v0 v1 v2, x = (3/2) u0,
--     the gap equals (16/81) G for an explicit polynomial G (ident_three, checked by ring).
--     Let a = -min u, b = -min v; nonnegativity of A gives a + b ≤ 1/3. Then
--     (3a/2)^2 ≤ al ≤ (3a)^2, X ≥ (9/2) a al - (27/2) a^3 (product of u k + a), X ≥ -al/2
--     (the cubic bound of the Lih-Wang n = 3 argument), Y^2 ≤ be^3 (discriminant), x^2 ≤ al,
--     and the same for v. G is increasing in X and Y on the relevant range, which reduces
--     G ≥ (al + be)/4 to a polynomial inequality in four variables on a polytope; that one is
--     proved by an explicit Handelman certificate (poly_ineq, found by linear programming and
--     checked by linear_combination). So the gap is at least (4/81)(al + be) = (2/81)|A - J|^2,
--     and it vanishes only at A = J. (Numerically the best constant is 1/18 instead of 2/81,
--     attained at A = (I + C)/2, C a 3-cycle.)
-- (d) the case split on n.
-- What is left: H1 (n = 4) and H2 (all n ≥ 5). The Minc list page reports a computer-assisted
-- Lean proof of n = 4 by C. Ozols (2026, github.com/cozuya/gyires-permanent-4x4), not used or
-- checked here; n ≥ 5 is listed as open.

namespace OMA.R_minc_gyires_permanent_ratio_inequality_R1

/-- The case n = 4 of the conjecture. -/
def H1 : Prop := ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial 4 : ℝ) / ((4 : ℕ) : ℝ) ^ 4) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial 4 : ℝ) / ((4 : ℕ) : ℝ) ^ 4) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => ((4 : ℕ) : ℝ)⁻¹)

/-- The open cases n ≥ 5 of the conjecture. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
  (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial n : ℝ) / (n : ℝ) ^ n) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => (n : ℝ)⁻¹)

/-- The polynomial inequality behind n = 3, in the gauges a, b and the moduli ρ, r of the
circulant and anticirculant parts. The proof is an explicit Handelman certificate (133
products of the seven linear constraints with nonnegative rational weights). -/
theorem poly_ineq (a ρ b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h3 : 0 ≤ 1 / 3 - a - b)
    (hrl : 0 ≤ ρ - 3 / 2 * a) (hrh : 0 ≤ 3 * a - ρ) (hsl : 0 ≤ r - 3 / 2 * b)
    (hsh : 0 ≤ 3 * b - r) :
    1 / 4 * (ρ ^ 2 + r ^ 2) ≤
      (3 * ρ ^ 2 + 4 * (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3) + 3 / 4 * (ρ ^ 2) ^ 2
        + 6 * ρ ^ 2 * (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3)
        + 2 * (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3) ^ 2)
      + (3 * r ^ 2 + 4 * (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3) + 3 / 4 * (r ^ 2) ^ 2
        + 6 * r ^ 2 * (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3)
        + 4 * (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3) ^ 2 - 2 * (r ^ 2) ^ 3)
      + (3 / 2 * ρ ^ 2 * r ^ 2 + 6 * ρ ^ 2 * (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3)
        + 6 * r ^ 2 * (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3) - 6 * (ρ ^ 2) ^ 2 * r ^ 2
        - 6 * ρ ^ 2 * r ^ 2 - 6 * ρ ^ 2 * (r ^ 2) ^ 2 - 8 * ρ ^ 3 * r ^ 3) := by
  linear_combination
    (3/16 : ℝ) * (mul_nonneg hrh hrh) +
        (1107/64 : ℝ) * (mul_nonneg (mul_nonneg ha ha) h3) +
        (1287/16 : ℝ) * (mul_nonneg (mul_nonneg ha ha) hrl) +
        (423/16 : ℝ) * (mul_nonneg (mul_nonneg ha h3) hrl) +
        (411/16 : ℝ) * (mul_nonneg (mul_nonneg ha hrl) hrl) +
        (297/16 : ℝ) * (mul_nonneg (mul_nonneg hb hb) h3) +
        (315/4 : ℝ) * (mul_nonneg (mul_nonneg hb hb) hsl) +
        (99/4 : ℝ) * (mul_nonneg (mul_nonneg hb h3) hsl) +
        (69/16 : ℝ) * (mul_nonneg (mul_nonneg hb hrh) hrh) +
        (105/4 : ℝ) * (mul_nonneg (mul_nonneg hb hsl) hsl) +
        (123/16 : ℝ) * (mul_nonneg (mul_nonneg h3 hrl) hrl) +
        (33/4 : ℝ) * (mul_nonneg (mul_nonneg h3 hsl) hsl) +
        (2187/64 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) +
        (729/64 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) h3) +
        (81/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hrl) +
        (729/32 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) h3) +
        (405/32 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hrl) +
        (81/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hrl) +
        (9/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hsh) hsh) +
        (891/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) h3) +
        (297/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hsl) +
        (945/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) h3) hrl) +
        (297/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) h3) hsl) +
        (81/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hrl) +
        (9/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrh) hsh) +
        (99/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hsl) hsl) +
        (99/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha h3) hsl) hsl) +
        (9/2 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hrl) hrl) +
        (21/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hsl) hsh) +
        (33/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg ha hrh) hsl) hsl) +
        (243/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) h3) +
        (81/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hsl) hsl) +
        (81/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hb h3) hrl) hrl) +
        (81/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hb hrl) hrh) hsl) +
        (9/2 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hb hsl) hsl) hsl) +
        (3/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hrl hrl) hrl) hrl) +
        (9/2 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hrl hrl) hsl) hsh) +
        (3/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg hsl hsl) hsl) hsl) +
        (729/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hb) +
        (729/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) h3) +
        (243/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hrl) +
        (2835/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hrl) +
        (567/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hsl) +
        (567/2 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hrl) hrl) +
        (81/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hsl) hsh) +
        (10125/32 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) h3) hrl) +
        (162 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) h3) hsl) +
        (297/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hsl) hsl) +
        (675/16 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hsh) hsh) +
        (162 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hrl) hrl) +
        (81 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hsl) hsl) +
        (1701/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) h3) +
        (243/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hsl) +
        (729/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) h3) hrh) +
        (243/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hrl) hrl) +
        (243 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) h3) hrl) hsh) +
        (81 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hrl) hsl) +
        (81 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hsl) hsl) +
        (27 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hrl) hrl) hrl) +
        (27 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hrl) hsl) hsl) +
        (729/64 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) hb) +
        (3645/64 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) h3) +
        (243/8 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) h3) hsl) +
        (81/4 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hrl) hrh) +
        (567/2 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hsl) hsl) +
        (81 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hrl) hrl) hsl) +
        (162 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hsl) hsl) hsl) +
        (27 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hrl) hrl) hsl) hsl) +
        (27 : ℝ) * (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hsl) hsl) hsl) hsl) +
        (729/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) ha) ha) +
        (19197/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hb) hrl) +
        (2187/16 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hb) hsh) +
        (729/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) h3) hrl) +
        (1215/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hrl) hrl) +
        (243/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) ha) hsl) hsh) +
        (2187/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hb) h3) +
        (15795/16 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hb) hsl) +
        (13365/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) h3) hrl) +
        (729/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hrl) hsh) +
        (162 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb) hsl) hsh) +
        (243 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hrl) hrl) hrl) +
        (81 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hrl) hsl) hsh) +
        (27 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hsl) hsl) hsh) +
        (40095/64 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) hb) h3) +
        (17253/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) hb) hrh) +
        (74115/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) h3) hrl) +
        (22599/16 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) h3) hsl) +
        (2673/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) hrl) hrh) +
        (1701/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) hrl) hsh) +
        (2673/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb) hsl) hsh) +
        (729/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hrl) hrl) hsh) +
        (324 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hrl) hsl) hsh) +
        (405/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hsl) hsl) hsh) +
        (81/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hrl) hrl) hrl) +
        (81 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hrl) hsl) hsh) +
        (54 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hrl) hsl) hsl) hsh) +
        (27/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha ha) hsl) hsl) hsl) hsh) +
        (51759/64 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hb) hb) +
        (51759/64 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hb) h3) +
        (3645/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hb) hrh) +
        (3645/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hb) hsl) +
        (2187/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) h3) hrl) +
        (1296 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hrl) hrh) +
        (1701/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hrl) hsh) +
        (486 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hb) hrh) hsl) +
        (405 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hrl) hrl) hrh) +
        (567 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hrl) hrl) hsh) +
        (891/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hb) hrl) hsl) hsh) +
        (162 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hrl) hrl) hsh) +
        (216 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hrl) hsl) hsh) +
        (135 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hrl) hsl) hsl) hsh) +
        (36 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hrl) hrl) hsl) hsh) +
        (36 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hrl) hsl) hsl) hsh) +
        (18 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hrl) hsl) hsl) hsl) hsh) +
        (729/32 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) hb) hb) +
        (3645/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) h3) hsl) +
        (486 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) hrl) hrh) +
        (3645/8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hb) hsl) hsl) +
        (216 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hrl) hrl) hrh) +
        (1215/4 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hrl) hrl) hsh) +
        (324 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hb) hsl) hsl) hsl) +
        (54 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hrl) hrl) hrl) hrh) +
        (126 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hrl) hrl) hrl) hsh) +
        (297/2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hrl) hrl) hsl) hsh) +
        (18 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hb) hsl) hsl) hsl) hsh) +
        (27 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hrl) hrl) hrl) hrl) hsh) +
        (48 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hrl) hrl) hrl) hsl) hsh) +
        (45 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hrl) hrl) hsl) hsl) hsh) +
        (21 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb hsl) hsl) hsl) hsl) hsh) +
        (6 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrl hrl) hrl) hrl) hsl) hsh) +
        (8 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrl hrl) hrl) hsl) hsl) hsh) +
        (6 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrl hrl) hsl) hsl) hsl) hsh) +
        (2 : ℝ) *
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hsl hsl) hsl) hsl) hsl) hsh)


/-- The cubic h(x, y, z) = (x² + y² + z²) / 2 + 9xyz is nonnegative when x + y + z = 0 and
x, y, z ≥ -1/3. -/
theorem cubic_nonneg (x y z : ℝ) (hs : x + y + z = 0) (hx : -1 / 3 ≤ x) (hy : -1 / 3 ≤ y)
    (hz : -1 / 3 ≤ z) : 0 ≤ (x ^ 2 + y ^ 2 + z ^ 2) / 2 + 9 * (x * y * z) := by
  have key : ∀ p q r : ℝ, p + q + r = 0 → -1 / 3 ≤ p → p ≤ 0 →
      0 ≤ (p ^ 2 + q ^ 2 + r ^ 2) / 2 + 9 * (p * q * r) := by
    intro p q r hs hp hp0
    have hr : r = -p - q := by linarith
    subst hr
    have e : (p ^ 2 + q ^ 2 + (-p - q) ^ 2) / 2 + 9 * (p * q * (-p - q)) =
        3 / 4 * p ^ 2 * (1 + 3 * p) + ((q - (-p - q)) / 2) ^ 2 * (1 - 9 * p) := by ring
    rw [e]
    have h1 : 0 ≤ 3 / 4 * p ^ 2 * (1 + 3 * p) := by
      apply mul_nonneg
      · positivity
      · linarith
    have h2 : 0 ≤ ((q - (-p - q)) / 2) ^ 2 * (1 - 9 * p) := by
      apply mul_nonneg
      · positivity
      · linarith
    linarith
  rcases le_or_gt x 0 with h | h
  · exact key x y z hs hx h
  · rcases le_or_gt y 0 with h' | h'
    · have := key y z x (by linarith) hy h'
      linarith [show y * z * x = x * y * z by ring]
    · have := key z x y (by linarith) hz (by linarith)
      linarith [show z * x * y = x * y * z by ring]

/-- The core bound, in the variables al = |z|², be = |w|², X = Re z³, Y = Re w³, x = Re z. -/
theorem core (al be X Y x a b ρ r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h3 : 0 ≤ 1 / 3 - a - b)
    (hrl : 0 ≤ ρ - 3 / 2 * a) (hrh : 0 ≤ 3 * a - ρ) (hsl : 0 ≤ r - 3 / 2 * b)
    (hsh : 0 ≤ 3 * b - r) (hρ : ρ ^ 2 = al) (hr : r ^ 2 = be)
    (hXm : 9 / 2 * a * al - 27 / 2 * a ^ 3 ≤ X) (hYm : 9 / 2 * b * be - 27 / 2 * b ^ 3 ≤ Y)
    (hXl : -al / 2 ≤ X) (hYl : -be / 2 ≤ Y) (hx : x ^ 2 ≤ al) (hxY : x ^ 3 * Y ≤ ρ ^ 3 * r ^ 3) :
    1 / 4 * (al + be) ≤
      (3 * al + 4 * X + 3 / 4 * al ^ 2 + 6 * al * X + 2 * X ^ 2)
      + (3 * be + 4 * Y + 3 / 4 * be ^ 2 + 6 * be * Y + 4 * Y ^ 2 - 2 * be ^ 3)
      + (3 / 2 * al * be - 6 * be * x ^ 2 + 6 * al * Y + 6 * be * X
        + 24 * be * x ^ 2 * (al - x ^ 2) - 6 * al ^ 2 * be - 6 * be ^ 2 * x ^ 2
        - 8 * x ^ 3 * Y) := by
  subst hρ hr
  have key := poly_ineq a ρ b r ha hb h3 hrl hrh hsl hsh
  have hb3 : b ≤ 1 / 3 := by linarith
  have ha3 : a ≤ 1 / 3 := by linarith
  have hXm' : -1 / 2 ≤ 9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3 := by
    have : a ^ 3 ≤ (1 / 3) ^ 3 := pow_le_pow_left₀ ha ha3 3
    have : 0 ≤ a * ρ ^ 2 := by positivity
    linarith
  have hYm' : -1 / 2 ≤ 9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3 := by
    have : b ^ 3 ≤ (1 / 3) ^ 3 := pow_le_pow_left₀ hb hb3 3
    have : 0 ≤ b * r ^ 2 := by positivity
    linarith
  have t1 : 0 ≤ (X - (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3)) *
      (4 + 6 * ρ ^ 2 + 6 * r ^ 2 + 2 * (X + (9 / 2 * a * ρ ^ 2 - 27 / 2 * a ^ 3))) := by
    apply mul_nonneg
    · linarith
    · nlinarith [sq_nonneg ρ, sq_nonneg r]
  have t2 : 0 ≤ (Y - (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3)) *
      (4 + 6 * ρ ^ 2 + 6 * r ^ 2 + 4 * (Y + (9 / 2 * b * r ^ 2 - 27 / 2 * b ^ 3))) := by
    apply mul_nonneg
    · linarith
    · nlinarith [sq_nonneg ρ, sq_nonneg r]
  have hd : 0 ≤ ρ ^ 2 - x ^ 2 := by linarith
  have t3 : 0 ≤ r ^ 2 * (ρ ^ 2 - x ^ 2) := by positivity
  have t4 : 0 ≤ (r ^ 2) ^ 2 * (ρ ^ 2 - x ^ 2) := by positivity
  have t5 : 0 ≤ r ^ 2 * x ^ 2 * (ρ ^ 2 - x ^ 2) := by positivity
  have t6 : 0 ≤ ρ ^ 3 * r ^ 3 - x ^ 3 * Y := by linarith
  linear_combination key + t1 + t2 + 6 * t3 + 6 * t4 + 24 * t5 + 8 * t6

/-- Facts about one zero-sum triple (u0, u1, -u0 - u1) whose least entry is -a. -/
theorem side_facts (u0 u1 a al X x : ℝ) (hua0 : -u0 ≤ a) (hua1 : -u1 ≤ a) (hua2 : u0 + u1 ≤ a)
    (ha_att : a = -u0 ∨ a = -u1 ∨ a = u0 + u1) (ha3 : a ≤ 1 / 3)
    (hal : al = 3 / 2 * (u0 ^ 2 + u1 ^ 2 + (-u0 - u1) ^ 2))
    (hX : X = 27 / 2 * (u0 * u1 * (-u0 - u1))) (hx : x = 3 / 2 * u0) :
    (3 / 2 * a) ^ 2 ≤ al ∧ al ≤ (3 * a) ^ 2 ∧ 9 / 2 * a * al - 27 / 2 * a ^ 3 ≤ X ∧
      -al / 2 ≤ X ∧ x ^ 2 ≤ al := by
  have hp0 : 9 / 4 * u0 ^ 2 ≤ al := by
    rw [hal]; linear_combination (3 : ℝ) * sq_nonneg (u1 + u0 / 2)
  have hp1 : 9 / 4 * u1 ^ 2 ≤ al := by
    rw [hal]; linear_combination (3 : ℝ) * sq_nonneg (u0 + u1 / 2)
  have hp2 : 9 / 4 * (u0 + u1) ^ 2 ≤ al := by
    rw [hal]; linear_combination (3 / 4 : ℝ) * sq_nonneg (u0 - u1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases ha_att with h | h | h <;> rw [h]
    · linear_combination hp0
    · linear_combination hp1
    · linear_combination hp2
  · have e1 : 0 ≤ (u0 + a) * (2 * a - u0) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (u1 + a) * (2 * a - u1) := mul_nonneg (by linarith) (by linarith)
    have e3 : 0 ≤ (-u0 - u1 + a) * (2 * a - (-u0 - u1)) := mul_nonneg (by linarith) (by linarith)
    rw [hal]; linear_combination (3 / 2 : ℝ) * e1 + (3 / 2 : ℝ) * e2 + (3 / 2 : ℝ) * e3
  · have e : 0 ≤ (u0 + a) * (u1 + a) * (-u0 - u1 + a) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    rw [hX, hal]; linear_combination (27 / 2 : ℝ) * e
  · have e := cubic_nonneg u0 u1 (-u0 - u1) (by ring) (by linarith) (by linarith) (by linarith)
    rw [hX, hal]; linear_combination (3 / 2 : ℝ) * e
  · rw [hx]; linear_combination hp0

/-- |Re w³|² ≤ |w|⁶, from the discriminant of a zero-sum triple. -/
theorem disc_bound (v0 v1 be Y : ℝ) (hbe : be = 3 / 2 * (v0 ^ 2 + v1 ^ 2 + (-v0 - v1) ^ 2))
    (hY : Y = 27 / 2 * (v0 * v1 * (-v0 - v1))) : Y ^ 2 ≤ be ^ 3 := by
  rw [hY, hbe]
  linear_combination (27 / 4 : ℝ) * sq_nonneg ((v0 - v1) * (v1 - (-v0 - v1)) * ((-v0 - v1) - v0))

/-- x³ Y ≤ ρ³ r³ when x² ≤ ρ² and Y² ≤ r⁶. -/
theorem xy_bound (al be x Y ρ r : ℝ) (hρ0 : 0 ≤ ρ) (hr0 : 0 ≤ r) (hρ : ρ ^ 2 = al)
    (hr : r ^ 2 = be) (hx2 : x ^ 2 ≤ al) (hY2 : Y ^ 2 ≤ be ^ 3) : x ^ 3 * Y ≤ ρ ^ 3 * r ^ 3 := by
  have hx6 : (x ^ 2) ^ 3 ≤ al ^ 3 := pow_le_pow_left₀ (sq_nonneg x) hx2 3
  apply le_of_sq_le_sq _ (by positivity)
  have e1 : (x ^ 3 * Y) ^ 2 = (x ^ 2) ^ 3 * Y ^ 2 := by ring
  have e2 : (ρ ^ 3 * r ^ 3) ^ 2 = (ρ ^ 2) ^ 3 * (r ^ 2) ^ 3 := by ring
  rw [e1, e2, hρ, hr]
  exact mul_le_mul hx6 hY2 (sq_nonneg _) (by rw [← hρ]; positivity)

/-- A square root of al between 3a/2 and 3a. -/
theorem root_facts (a al : ℝ) (ha : 0 ≤ a) (hlo : (3 / 2 * a) ^ 2 ≤ al) (hhi : al ≤ (3 * a) ^ 2) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 = al ∧ 3 / 2 * a ≤ ρ ∧ ρ ≤ 3 * a := by
  have hal0 : 0 ≤ al := le_trans (sq_nonneg _) hlo
  refine ⟨Real.sqrt al, Real.sqrt_nonneg _, Real.sq_sqrt hal0, ?_, ?_⟩
  · exact (Real.le_sqrt (by positivity) hal0).2 hlo
  · exact Real.sqrt_le_iff.2 ⟨by positivity, hhi⟩

/-- The bound for the circulant and anticirculant parts u, v of A - J. -/
theorem u_bound (u0 u1 v0 v1 al be X Y x : ℝ)
    (h00 : 0 ≤ 1 / 3 + u0 + v0) (h01 : 0 ≤ 1 / 3 + u0 + v1) (h02 : 0 ≤ 1 / 3 + u0 + (-v0 - v1))
    (h10 : 0 ≤ 1 / 3 + u1 + v0) (h11 : 0 ≤ 1 / 3 + u1 + v1) (h12 : 0 ≤ 1 / 3 + u1 + (-v0 - v1))
    (h20 : 0 ≤ 1 / 3 + (-u0 - u1) + v0) (h21 : 0 ≤ 1 / 3 + (-u0 - u1) + v1)
    (h22 : 0 ≤ 1 / 3 + (-u0 - u1) + (-v0 - v1))
    (hal : al = 3 / 2 * (u0 ^ 2 + u1 ^ 2 + (-u0 - u1) ^ 2))
    (hbe : be = 3 / 2 * (v0 ^ 2 + v1 ^ 2 + (-v0 - v1) ^ 2))
    (hX : X = 27 / 2 * (u0 * u1 * (-u0 - u1))) (hY : Y = 27 / 2 * (v0 * v1 * (-v0 - v1)))
    (hx : x = 3 / 2 * u0) :
    1 / 4 * (al + be) ≤
      (3 * al + 4 * X + 3 / 4 * al ^ 2 + 6 * al * X + 2 * X ^ 2)
      + (3 * be + 4 * Y + 3 / 4 * be ^ 2 + 6 * be * Y + 4 * Y ^ 2 - 2 * be ^ 3)
      + (3 / 2 * al * be - 6 * be * x ^ 2 + 6 * al * Y + 6 * be * X
        + 24 * be * x ^ 2 * (al - x ^ 2) - 6 * al ^ 2 * be - 6 * be ^ 2 * x ^ 2
        - 8 * x ^ 3 * Y) := by
  -- a = -min u and b = -min v
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = max (-u0) (max (-u1) (u0 + u1)) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = max (-v0) (max (-v1) (v0 + v1)) := ⟨_, rfl⟩
  have hua0 : -u0 ≤ a := ha_def ▸ le_max_left _ _
  have hua1 : -u1 ≤ a := ha_def ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hua2 : u0 + u1 ≤ a := ha_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hvb0 : -v0 ≤ b := hb_def ▸ le_max_left _ _
  have hvb1 : -v1 ≤ b := hb_def ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hvb2 : v0 + v1 ≤ b := hb_def ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hb0 : b ≤ 1 / 3 + u0 := hb_def ▸ max_le (by linarith) (max_le (by linarith) (by linarith))
  have hb1 : b ≤ 1 / 3 + u1 := hb_def ▸ max_le (by linarith) (max_le (by linarith) (by linarith))
  have hb2 : b ≤ 1 / 3 + (-u0 - u1) :=
    hb_def ▸ max_le (by linarith) (max_le (by linarith) (by linarith))
  have hab : a ≤ 1 / 3 - b := ha_def ▸ max_le (by linarith) (max_le (by linarith) (by linarith))
  have ha_att : a = -u0 ∨ a = -u1 ∨ a = u0 + u1 := by
    rcases max_choice (-u0) (max (-u1) (u0 + u1)) with h | h
    · left; rw [ha_def, h]
    · rcases max_choice (-u1) (u0 + u1) with h' | h'
      · right; left; rw [ha_def, h, h']
      · right; right; rw [ha_def, h, h']
  have hb_att : b = -v0 ∨ b = -v1 ∨ b = v0 + v1 := by
    rcases max_choice (-v0) (max (-v1) (v0 + v1)) with h | h
    · left; rw [hb_def, h]
    · rcases max_choice (-v1) (v0 + v1) with h' | h'
      · right; left; rw [hb_def, h, h']
      · right; right; rw [hb_def, h, h']
  obtain ⟨hal_lo, hal_hi, hXm, hXl, hx2⟩ :=
    side_facts u0 u1 a al X x hua0 hua1 hua2 ha_att (by linarith) hal hX hx
  obtain ⟨hbe_lo, hbe_hi, hYm, hYl, -⟩ :=
    side_facts v0 v1 b be Y (3 / 2 * v0) hvb0 hvb1 hvb2 hb_att (by linarith) hbe hY rfl
  obtain ⟨ρ, hρ0, hρ, hrl, hrh⟩ := root_facts a al ha hal_lo hal_hi
  obtain ⟨r, hr0, hr, hsl, hsh⟩ := root_facts b be hb hbe_lo hbe_hi
  have hxY := xy_bound al be x Y ρ r hρ0 hr0 hρ hr hx2 (disc_bound v0 v1 be Y hbe hY)
  exact core al be X Y x a b ρ r ha hb (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hρ hr hXm hYm hXl hYl hx2 hxY

/-- The permanent of a 2 × 2 matrix. -/
theorem per_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply]
  simp
  ring

/-- The permanent of a 3 × 3 matrix. -/
theorem per_three (M : Matrix (Fin 3) (Fin 3) ℝ) : M.permanent =
    M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2
    + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  simp [Equiv.swap_apply_def]
  ring

/-- The gap for n = 3 as a polynomial in the circulant and anticirculant parts of M - J. -/
theorem ident_three (M : Matrix (Fin 3) (Fin 3) ℝ) (u0 u1 v0 v1 al be X Y x : ℝ)
    (hc : M 0 2 = 1 - M 0 0 - M 0 1) (hf : M 1 2 = 1 - M 1 0 - M 1 1)
    (hg : M 2 0 = 1 - M 0 0 - M 1 0) (hh : M 2 1 = 1 - M 0 1 - M 1 1)
    (hi : M 2 2 = M 0 0 + M 0 1 + M 1 0 + M 1 1 - 1)
    (hu0 : u0 = (2 * M 0 0 + M 0 1 + M 1 0 + 2 * M 1 1 - 2) / 3)
    (hu1 : u1 = (1 - M 0 0 + M 0 1 - 2 * M 1 0 - M 1 1) / 3)
    (hv0 : v0 = (1 + M 0 0 - M 0 1 - M 1 0 - 2 * M 1 1) / 3)
    (hv1 : v1 = (M 0 0 + 2 * M 0 1 + 2 * M 1 0 + M 1 1 - 2) / 3)
    (hal : al = 3 / 2 * (u0 ^ 2 + u1 ^ 2 + (-u0 - u1) ^ 2))
    (hbe : be = 3 / 2 * (v0 ^ 2 + v1 ^ 2 + (-v0 - v1) ^ 2))
    (hX : X = 27 / 2 * (u0 * u1 * (-u0 - u1))) (hY : Y = 27 / 2 * (v0 * v1 * (-v0 - v1)))
    (hx : x = 3 / 2 * u0) :
    4 * (Matrix.permanent M) ^ 2 - 2 / 9 * (Matrix.permanent (M * M.transpose)
      + Matrix.permanent (M.transpose * M) + 2 * Matrix.permanent (M * M)) =
    16 / 81 * ((3 * al + 4 * X + 3 / 4 * al ^ 2 + 6 * al * X + 2 * X ^ 2)
      + (3 * be + 4 * Y + 3 / 4 * be ^ 2 + 6 * be * Y + 4 * Y ^ 2 - 2 * be ^ 3)
      + (3 / 2 * al * be - 6 * be * x ^ 2 + 6 * al * Y + 6 * be * X
        + 24 * be * x ^ 2 * (al - x ^ 2) - 6 * al ^ 2 * be - 6 * be ^ 2 * x ^ 2
        - 8 * x ^ 3 * Y)) := by
  simp only [per_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  rw [hc, hf, hg, hh, hi]
  subst hal hbe hX hY hx hu0 hu1 hv0 hv1
  ring

/-- A zero-sum triple with zero norm is zero. -/
theorem zero_pair (u0 u1 : ℝ) (h : 3 / 2 * (u0 ^ 2 + u1 ^ 2 + (-u0 - u1) ^ 2) = 0) :
    u0 = 0 ∧ u1 = 0 := by
  have h0 : u0 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg (-u0 - u1)]
  have h1 : u1 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg (-u0 - u1)]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h0, pow_eq_zero_iff two_ne_zero |>.1 h1⟩

/-- Every entry of a doubly stochastic 3 × 3 matrix is 1/3 + u (j - i) + v (i + j). -/
theorem entries_uv (A : Matrix (Fin 3) (Fin 3) ℝ) (u0 u1 v0 v1 : ℝ)
    (hc : A 0 2 = 1 - A 0 0 - A 0 1) (hf : A 1 2 = 1 - A 1 0 - A 1 1)
    (hg : A 2 0 = 1 - A 0 0 - A 1 0) (hh : A 2 1 = 1 - A 0 1 - A 1 1)
    (hi : A 2 2 = A 0 0 + A 0 1 + A 1 0 + A 1 1 - 1)
    (hu0 : u0 = (2 * A 0 0 + A 0 1 + A 1 0 + 2 * A 1 1 - 2) / 3)
    (hu1 : u1 = (1 - A 0 0 + A 0 1 - 2 * A 1 0 - A 1 1) / 3)
    (hv0 : v0 = (1 + A 0 0 - A 0 1 - A 1 0 - 2 * A 1 1) / 3)
    (hv1 : v1 = (A 0 0 + 2 * A 0 1 + 2 * A 1 0 + A 1 1 - 2) / 3) :
    A 0 0 = 1 / 3 + u0 + v0 ∧ A 2 2 = 1 / 3 + u0 + v1 ∧ A 1 1 = 1 / 3 + u0 + (-v0 - v1) ∧
    A 1 2 = 1 / 3 + u1 + v0 ∧ A 0 1 = 1 / 3 + u1 + v1 ∧ A 2 0 = 1 / 3 + u1 + (-v0 - v1) ∧
    A 2 1 = 1 / 3 + (-u0 - u1) + v0 ∧ A 1 0 = 1 / 3 + (-u0 - u1) + v1 ∧
    A 0 2 = 1 / 3 + (-u0 - u1) + (-v0 - v1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu0, hv0]; ring
  · rw [hi, hu0, hv1]; ring
  · rw [hu0, hv0, hv1]; ring
  · rw [hf, hu1, hv0]; ring
  · rw [hu1, hv1]; ring
  · rw [hg, hu1, hv0, hv1]; ring
  · rw [hh, hu0, hu1, hv0]; ring
  · rw [hu0, hu1, hv1]; ring
  · rw [hc, hu0, hu1, hv0, hv1]; ring

/-- If u = v = 0 then A = J. -/
theorem eq_J_of_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (v0 v1 : ℝ)
    (e00 : A 0 0 = 1 / 3 + 0 + v0) (e22 : A 2 2 = 1 / 3 + 0 + v1)
    (e11 : A 1 1 = 1 / 3 + 0 + (-v0 - v1)) (e12 : A 1 2 = 1 / 3 + 0 + v0)
    (e01 : A 0 1 = 1 / 3 + 0 + v1) (e20 : A 2 0 = 1 / 3 + 0 + (-v0 - v1))
    (e21 : A 2 1 = 1 / 3 + (-0 - 0) + v0) (e10 : A 1 0 = 1 / 3 + (-0 - 0) + v1)
    (e02 : A 0 2 = 1 / 3 + (-0 - 0) + (-v0 - v1)) (hv0 : v0 = 0) (hv1 : v1 = 0) :
    A = fun _ _ => ((3 : ℕ) : ℝ)⁻¹ := by
  subst hv0 hv1
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Equality at A = J for n = 3. -/
theorem gap_J (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A = fun _ _ => ((3 : ℕ) : ℝ)⁻¹) :
    4 * (Matrix.permanent A) ^ 2 =
      2 / 9 * (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
        2 * Matrix.permanent (A * A)) := by
  rw [per_three A, per_three (A * A.transpose), per_three (A.transpose * A), per_three (A * A)]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  simp only [hA]
  norm_num

/-- The case n = 3. -/
theorem case_three (A : Matrix (Fin 3) (Fin 3) ℝ) (hnn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1) (hcol : ∀ j, ∑ i, A i j = 1) :
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => ((3 : ℕ) : ℝ)⁻¹) := by
  have r0 := hrow 0
  have r1 := hrow 1
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [Fin.sum_univ_three] at r0 r1 c0 c1 c2
  have hc : A 0 2 = 1 - A 0 0 - A 0 1 := by linarith
  have hf : A 1 2 = 1 - A 1 0 - A 1 1 := by linarith
  have hg : A 2 0 = 1 - A 0 0 - A 1 0 := by linarith
  have hh : A 2 1 = 1 - A 0 1 - A 1 1 := by linarith
  have hi : A 2 2 = A 0 0 + A 0 1 + A 1 0 + A 1 1 - 1 := by linarith
  obtain ⟨u0, hu0⟩ : ∃ u0 : ℝ, u0 = (2 * A 0 0 + A 0 1 + A 1 0 + 2 * A 1 1 - 2) / 3 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1 : ℝ, u1 = (1 - A 0 0 + A 0 1 - 2 * A 1 0 - A 1 1) / 3 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = (1 + A 0 0 - A 0 1 - A 1 0 - 2 * A 1 1) / 3 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1 : ℝ, v1 = (A 0 0 + 2 * A 0 1 + 2 * A 1 0 + A 1 1 - 2) / 3 := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al : ℝ, al = 3 / 2 * (u0 ^ 2 + u1 ^ 2 + (-u0 - u1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : ℝ, be = 3 / 2 * (v0 ^ 2 + v1 ^ 2 + (-v0 - v1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 27 / 2 * (u0 * u1 * (-u0 - u1)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 27 / 2 * (v0 * v1 * (-v0 - v1)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 3 / 2 * u0 := ⟨_, rfl⟩
  have hid := ident_three A u0 u1 v0 v1 al be X Y x hc hf hg hh hi hu0 hu1 hv0 hv1 hal hbe
    hX hY hx
  obtain ⟨e00, e22, e11, e12, e01, e20, e21, e10, e02⟩ :=
    entries_uv A u0 u1 v0 v1 hc hf hg hh hi hu0 hu1 hv0 hv1
  have hb := u_bound u0 u1 v0 v1 al be X Y x (e00 ▸ hnn 0 0) (e22 ▸ hnn 2 2) (e11 ▸ hnn 1 1)
    (e12 ▸ hnn 1 2) (e01 ▸ hnn 0 1) (e20 ▸ hnn 2 0) (e21 ▸ hnn 2 1) (e10 ▸ hnn 1 0)
    (e02 ▸ hnn 0 2) hal hbe hX hY hx
  have hal0 : 0 ≤ al := by rw [hal]; positivity
  have hbe0 : 0 ≤ be := by rw [hbe]; positivity
  have hfact : (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3 = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hfact]
  have hJ : A = (fun _ _ => ((3 : ℕ) : ℝ)⁻¹) → 4 * (Matrix.permanent A) ^ 2 =
      2 / 9 * (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
        2 * Matrix.permanent (A * A)) := gap_J A
  generalize (3 * al + 4 * X + 3 / 4 * al ^ 2 + 6 * al * X + 2 * X ^ 2)
      + (3 * be + 4 * Y + 3 / 4 * be ^ 2 + 6 * be * Y + 4 * Y ^ 2 - 2 * be ^ 3)
      + (3 / 2 * al * be - 6 * be * x ^ 2 + 6 * al * Y + 6 * be * X
        + 24 * be * x ^ 2 * (al - x ^ 2) - 6 * al ^ 2 * be - 6 * be ^ 2 * x ^ 2
        - 8 * x ^ 3 * Y) = G at hid hb
  generalize Matrix.permanent A = p0 at hid hJ ⊢
  generalize Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A)
    + 2 * Matrix.permanent (A * A) = q0 at hid hJ ⊢
  refine ⟨by nlinarith, ⟨fun heq => ?_, fun hA => ?_⟩⟩
  · -- equality forces al = be = 0, so u = v = 0 and A = J
    have hal' : al = 0 := by linarith
    have hbe' : be = 0 := by linarith
    obtain ⟨hu0', hu1'⟩ := zero_pair u0 u1 (hal ▸ hal')
    obtain ⟨hv0', hv1'⟩ := zero_pair v0 v1 (hbe ▸ hbe')
    subst hu0' hu1'
    exact eq_J_of_zero A v0 v1 e00 e22 e11 e12 e01 e20 e21 e10 e02 hv0' hv1'
  · exact hJ hA

/-- The case n = 1: A = (1) and both sides equal 4. -/
theorem case_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hrow : ∀ i, ∑ j, A i j = 1) :
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial 1 : ℝ) / ((1 : ℕ) : ℝ) ^ 1) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial 1 : ℝ) / ((1 : ℕ) : ℝ) ^ 1) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => ((1 : ℕ) : ℝ)⁻¹) := by
  have h0 : A 0 0 = 1 := by simpa using hrow 0
  have hp : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, M.permanent = M 0 0 := fun M => Matrix.permanent_unique M
  rw [hp A, hp (A * A.transpose), hp (A.transpose * A), hp (A * A)]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, h0]
  norm_num
  funext i j
  fin_cases i
  fin_cases j
  simp [h0]

/-- The case n = 2: the gap is 2 (2a - 1)², where a = A 0 0. -/
theorem case_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) :
    4 * (Matrix.permanent A) ^ 2 ≥
      ((Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ∧
    (4 * (Matrix.permanent A) ^ 2 =
      ((Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) *
        (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
          2 * Matrix.permanent (A * A)) ↔
      A = fun _ _ => ((2 : ℕ) : ℝ)⁻¹) := by
  have r0 := hrow 0
  have r1 := hrow 1
  have c0 := hcol 0
  simp only [Fin.sum_univ_two] at r0 r1 c0
  have hb : A 0 1 = 1 - A 0 0 := by linarith
  have hc : A 1 0 = 1 - A 0 0 := by linarith
  have hd : A 1 1 = A 0 0 := by linarith
  have hfact : (Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 2 := by
    norm_num [Nat.factorial]
  have hid : 4 * (Matrix.permanent A) ^ 2 - 1 / 2 * (Matrix.permanent (A * A.transpose)
      + Matrix.permanent (A.transpose * A) + 2 * Matrix.permanent (A * A)) =
      2 * (2 * A 0 0 - 1) ^ 2 := by
    rw [per_two A, per_two (A * A.transpose), per_two (A.transpose * A), per_two (A * A)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    rw [hb, hc, hd]
    ring
  rw [hfact]
  refine ⟨by nlinarith [sq_nonneg (2 * A 0 0 - 1)], ⟨fun heq => ?_, fun hA => ?_⟩⟩
  · have hsq : (2 * A 0 0 - 1) ^ 2 = 0 := by linarith
    have ha : A 0 0 = 1 / 2 := by
      have := pow_eq_zero_iff two_ne_zero |>.1 hsq
      linarith
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · have ha : A 0 0 = 1 / 2 := by rw [hA]; norm_num
    rw [ha] at hid
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_minc_gyires_permanent_ratio_inequality.main := by
  intro h1 h2 n hn A hnn hrow hcol
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h5
  · exact case_one A hrow
  · exact case_two A hrow hcol
  · exact case_three A hnn hrow hcol
  · exact h1 A hnn hrow hcol
  · exact h2 n h5 A hnn hrow hcol

end OMA.R_minc_gyires_permanent_ratio_inequality_R1
