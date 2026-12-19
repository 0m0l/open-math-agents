import Mathlib

/-!
# Coefficients and cluster variables of type A₂ with principal coefficients

Source: https://arxiv.org/abs/1911.07193, Example ex:prinA2 and its Table prinA2 (Changjian Fu and
Yasuaki Gyoda, "Compatibility degree of cluster complexes"), in the preliminaries on cluster
algebras.

Setting of the paper: rank n = 2, the tree t_0 -2- t_1 -1- t_2 -2- t_3 -1- t_4 -2- t_5 (edge labels
are mutation directions), initial exchange matrix B = [[0, 1], [-1, 0]] at t_0, principal
coefficients at t_0 (semifield P = Trop(y_1, y_2), y_{t_0} = (y_1, y_2)), and seed mutation
μ_k given by the paper's equations: b'_ij = -b_ij if i = k or j = k, else
b_ij + [b_ik]_+ b_kj + b_ik [-b_kj]_+; y'_k = y_k⁻¹, y'_j = y_j y_k^{[b_kj]_+} (y_k ⊕ 1)^{-b_kj};
x'_k = (y_k Π_i x_i^{[b_ik]_+} + Π_i x_i^{[-b_ik]_+}) / ((y_k ⊕ 1) x_k), x'_j = x_j.
Table prinA2 lists the seeds: y_{t_1} = (y_1, 1/y_2), x_{t_1} = (x_1, (x_1y_2 + 1)/x_2);
y_{t_2} = (1/y_1, 1/y_2), x_{t_2} = ((x_1y_1y_2 + y_1 + x_2)/(x_1x_2), (x_1y_2 + 1)/x_2);
y_{t_3} = (1/(y_1y_2), y_2), x_{t_3} = ((x_1y_1y_2 + y_1 + x_2)/(x_1x_2), (y_1 + x_2)/x_1);
y_{t_4} = (y_1y_2, 1/y_1), x_{t_4} = (x_2, (y_1 + x_2)/x_1); y_{t_5} = (y_2, y_1), x_{t_5} = (x_2, x_1).

Conventions. Indices are 0-indexed (direction 2 is 1 : Fin 2). An element y_1^a y_2^b of
Trop(y_1, y_2) is its exponent vector ![a, b], so the product is the sum of vectors and
y ⊕ 1 = y_1^{min(a,0)} y_2^{min(b,0)} is the componentwise min with 0. In the exchange relation a
coefficient is evaluated as the monomial y_1^a y_2^b. Cluster variables are elements of a field
K, and the claim is made for all values x_1, x_2, y_1, y_2 in any field at which no denominator
of the table vanishes; taking K = ℚ(x_1, x_2, y_1, y_2) with indeterminates gives the identities
of rational functions of the paper.

Credit: @yhay81

Not stated: the F-polynomials and the F-, D-, C- and G-matrices of the second table, and the
paper's results on compatibility degrees.
-/

namespace OMA.S_arxiv_1911_07193

/-- y ⊕ 1 in Trop(y_1, y_2), on exponent vectors. -/
def oplus1 (v : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => min (v i) 0

/-- Matrix mutation in direction k. -/
def mutB (k : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = k ∨ j = k then -B i j else B i j + max (B i k) 0 * B k j + B i k * max (-B k j) 0

/-- Coefficient mutation in direction k (coefficients as exponent vectors). -/
def mutY (k : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → Fin 2 → ℤ) :
    Fin 2 → Fin 2 → ℤ :=
  fun j => if j = k then -y k else y j + max (B k j) 0 • y k + (-B k j) • oplus1 (y k)

/-- The monomial y_1^a y_2^b of the exponent vector ![a, b]. -/
def mon {K : Type} [Field K] (y1 y2 : K) (v : Fin 2 → ℤ) : K := y1 ^ v 0 * y2 ^ v 1

/-- Cluster mutation in direction k. -/
def mutX {K : Type} [Field K] (y1 y2 : K) (k : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (y : Fin 2 → Fin 2 → ℤ) (x : Fin 2 → K) : Fin 2 → K :=
  fun j => if j = k then
      (mon y1 y2 (y k) * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) /
        (mon y1 y2 (oplus1 (y k)) * x k)
    else x j

/-- A labeled seed (cluster, coefficients, exchange matrix). -/
abbrev Seed (K : Type) := (Fin 2 → K) × (Fin 2 → Fin 2 → ℤ) × Matrix (Fin 2) (Fin 2) ℤ

/-- Seed mutation μ_k. -/
def mutate {K : Type} [Field K] (y1 y2 : K) (k : Fin 2) (s : Seed K) : Seed K :=
  (mutX y1 y2 k s.2.2 s.2.1 s.1, mutY k s.2.2 s.2.1, mutB k s.2.2)

/-- The seed at t_m: principal coefficients at t_0, then directions 2, 1, 2, 1, ... -/
def seed {K : Type} [Field K] (x1 x2 y1 y2 : K) : ℕ → Seed K
  | 0 => (![x1, x2], ![![1, 0], ![0, 1]], !![0, 1; -1, 0])
  | m + 1 => mutate y1 y2 (if m % 2 = 0 then 1 else 0) (seed x1 x2 y1 y2 m)

theorem main : ∀ (K : Type) [Field K] (x1 x2 y1 y2 : K),
    x1 ≠ 0 → x2 ≠ 0 → y1 ≠ 0 → y2 ≠ 0 → x1 * y2 + 1 ≠ 0 → y1 + x2 ≠ 0 →
    x1 * y1 * y2 + y1 + x2 ≠ 0 →
    ((seed x1 x2 y1 y2 1).2.1 = ![![1, 0], ![0, -1]] ∧
      (seed x1 x2 y1 y2 1).1 = ![x1, (x1 * y2 + 1) / x2]) ∧
    ((seed x1 x2 y1 y2 2).2.1 = ![![-1, 0], ![0, -1]] ∧
      (seed x1 x2 y1 y2 2).1 =
        ![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (x1 * y2 + 1) / x2]) ∧
    ((seed x1 x2 y1 y2 3).2.1 = ![![-1, -1], ![0, 1]] ∧
      (seed x1 x2 y1 y2 3).1 =
        ![(x1 * y1 * y2 + y1 + x2) / (x1 * x2), (y1 + x2) / x1]) ∧
    ((seed x1 x2 y1 y2 4).2.1 = ![![1, 1], ![-1, 0]] ∧
      (seed x1 x2 y1 y2 4).1 = ![x2, (y1 + x2) / x1]) ∧
    ((seed x1 x2 y1 y2 5).2.1 = ![![0, 1], ![1, 0]] ∧
      (seed x1 x2 y1 y2 5).1 = ![x2, x1]) := by
  sorry

end OMA.S_arxiv_1911_07193
