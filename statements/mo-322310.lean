import Mathlib

/-!
# Berger holonomy dichotomy, parallel spinors, and Spin(9) in SO(16)

Source: https://mathoverflow.net/questions/322310
- Question body: Berger's list splits into rank-one symmetric-space holonomies (`SO(n)`, `U(m)`,
  `Sp(k)·Sp(1)`, missing `Spin(9)`) and holonomies admitting parallel spinors (`SU(m)`, `Sp(k)`,
  `Spin(7)`, `G_2`), which are Ricci-flat by Hitchin and Friedrich.
- Comments [1] and [1]: Alekseevsky showed any Riemannian 16-manifold with holonomy
  `Spin(9) ⊂ SO(16)` is locally isometric (up to scaling) to the Cayley plane `OP^2 = F_4/Spin(9)`
  or its non-compact dual `F_4^{-20}/Spin(9)`, which are not Ricci-flat and admit no parallel
  spinors.

Formalized as exact algebraic theorems in Lean/Mathlib:
1. Hitchin's algebraic Clifford-Ricci identity: for every `n : ℕ` and every algebraic curvature
   tensor `R : Fin n → Fin n → Fin n → Fin n → ℝ` (skew in `(k, l)` and first Bianchi identity),
   `∑_{j,k,l} R_{ijkl} e_j e_k e_l = 2 ∑_k Ric_{ik} e_k` inside `CliffordAlgebra (negQuad n)`;
   consequently, any nonzero spinor `ψ` in any `Cl(negQuad n)`-module annihilated by all curvature
   endomorphisms `∑_{k,l} R_{ijkl} e_k e_l` forces `Ric_{ik} = 0` for all `i, k`.
2. Explicit real matrix Lie algebras `so(n)`, `u(m)`, `su(m)` (with exact dimensions `n(n-1)/2`,
   `m^2`, `m^2-1`) and the rank-one symmetric-space dimension formulas for `S^n`, `CP^m`, `HP^k`,
   and `OP^2 = F_4/Spin(9)` (`52 - 36 = 16`, with `36 = dim so(9) < 120 = dim so(16)`).
3. Explicit `9`-generator Clifford algebra `Cl(9, 0)` representation on `ℝ^{16} = ℝ^8 × ℝ^8` built
   from octonion left multiplication: symmetric involutions `γ_a^2 = I` anticommuting pairwise,
   whose `C(9, 2) = 36` products `γ_a γ_b` (`a < b`) lie in `so(16)` and are linearly independent
   (embedding `spin(9)` into `so(16)` with exact dimension `36`).

Not formalized: Riemannian manifolds, holonomy transport, Levi-Civita connections, Berger's
classification theorem, or Alekseevsky's local-symmetry theorem for `Spin(9)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_322310

/-- Negative-definite standard quadratic form `-∑ x_i^2` on `ℝ^n`. -/
noncomputable def negQuad (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i)

/-- Algebraic curvature symmetries needed for the Clifford-Ricci identity. -/
def IsCurvTensor (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k l, R i j k l = -R i j l k) ∧
  (∀ i j k l, R i j k l + R i k l j + R i l j k = 0)

/-- Ricci contraction `Ric_{ik} = ∑_j R_{ijkj}`. -/
def ricciOf (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ) (i k : Fin n) : ℝ :=
  ∑ j : Fin n, R i j k j

/-- Curvature element `R(e_i, e_j) = ∑_{k,l} R_{ijkl} ι(e_k) ι(e_l)` in `Cl(negQuad n)`. -/
noncomputable def curvCliff (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (i j : Fin n) : CliffordAlgebra (negQuad n) :=
  ∑ k : Fin n, ∑ l : Fin n,
    R i j k l • (CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
      CliffordAlgebra.ι (negQuad n) (Pi.single l 1))

/-- Real orthogonal Lie algebra `so(n) = {A | A^T = -A}`. -/
def soR (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.transpose = -A}
  zero_mem' := by simp
  add_mem' ha hb := by change _ = _; rw [Matrix.transpose_add, ha, hb, neg_add]
  smul_mem' c A ha := by change _ = _; rw [Matrix.transpose_smul, ha, smul_neg]

/-- Real unitary Lie algebra `u(m) = {A ∈ M_m(ℂ) | Aᴴ = -A}`. -/
def uLie (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ) where
  carrier := {A | A.conjTranspose = -A}
  zero_mem' := by simp
  add_mem' ha hb := by change _ = _; rw [Matrix.conjTranspose_add, ha, hb, neg_add]
  smul_mem' c A ha := by
    change (c • A).conjTranspose = -(c • A)
    have hsmul : (c • A).conjTranspose = c • A.conjTranspose := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hsmul, ha, smul_neg]

/-- Real special unitary Lie algebra `su(m) = {A ∈ u(m) | tr A = 0}`. -/
def suLie (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℂ) where
  carrier := {A | A.conjTranspose = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' ha hb := ⟨by rw [Matrix.conjTranspose_add, ha.1, hb.1, neg_add],
    by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c A ha := by
    have hsmul : (c • A).conjTranspose = c • A.conjTranspose := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    refine ⟨by rw [hsmul, ha.1, smul_neg], ?_⟩
    change (c • A).trace = 0
    have ht : (c • A).trace = (c : ℂ) * A.trace := by
      simp [Matrix.trace, Matrix.diag, Complex.real_smul, Finset.mul_sum]
    rw [ht, ha.2, mul_zero]

/-- Quaternion multiplication on `ℝ^4`. -/
def quatMul (a b : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

/-- Quaternion conjugation on `ℝ^4`. -/
def quatConj (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 0, -a 1, -a 2, -a 3]

/-- Cayley-Dickson octonion multiplication on `ℝ^8` (`(p,q)(r,s) = (pr - s̄q, sp + qr̄)`). -/
def octMul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let p : Fin 4 → ℝ := ![x 0, x 1, x 2, x 3]
  let q : Fin 4 → ℝ := ![x 4, x 5, x 6, x 7]
  let r : Fin 4 → ℝ := ![y 0, y 1, y 2, y 3]
  let s : Fin 4 → ℝ := ![y 4, y 5, y 6, y 7]
  let u := fun i => quatMul p r i - quatMul (quatConj s) q i
  let v := fun i => quatMul s p i + quatMul q (quatConj r) i
  ![u 0, u 1, u 2, u 3, v 0, v 1, v 2, v 3]

/-- Left multiplication matrix `L_{e_a} ∈ M_8(ℝ)` by the `a`-th octonion basis vector. -/
def octLeftMat (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => octMul (Pi.single a 1) (Pi.single j 1) i

/-- The `9` symmetric orthogonal Clifford generators `γ_0, ..., γ_8 ∈ M_{16}(ℝ)` generating
`Cl(9, 0)` on `ℝ^{16} = ℝ^8 × ℝ^8` (with `spin(9) = span{γ_a γ_b | a < b} ⊂ so(16)`). -/
def cliff9Gen (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  if ha : a.1 < 8 then
    Matrix.of fun i j =>
      if hi : i.1 < 8 then
        if hj : j.1 < 8 then 0 else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi⟩ ⟨j.1 - 8, by omega⟩
      else
        if hj : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj⟩ ⟨i.1 - 8, by omega⟩ else 0
  else
    Matrix.of fun i j =>
      if i = j then (if i.1 < 8 then 1 else -1) else 0

theorem main : (∀ (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ), IsCurvTensor n R → ∀ i : Fin n, ∑ j : Fin n, CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * curvCliff n R i j = (2 : ℝ) • ∑ k : Fin n, ricciOf n R i k • CliffordAlgebra.ι (negQuad n) (Pi.single k 1)) ∧ (∀ (n : ℕ) (S : Type u) [AddCommGroup S] [Module ℝ S] [Module (CliffordAlgebra (negQuad n)) S] [IsScalarTower ℝ (CliffordAlgebra (negQuad n)) S] (R : Fin n → Fin n → Fin n → Fin n → ℝ) (ψ : S), IsCurvTensor n R → ψ ≠ 0 → (∀ i j : Fin n, curvCliff n R i j • ψ = 0) → ∀ i k : Fin n, ricciOf n R i k = 0) ∧ (∀ n : ℕ, Module.finrank ℝ (soR n) = n * (n - 1) / 2) ∧ (∀ m : ℕ, Module.finrank ℝ (uLie m) = m * m) ∧ (∀ m : ℕ, 1 ≤ m → Module.finrank ℝ (suLie m) = m * m - 1) ∧ (∀ n m k : ℕ, Module.finrank ℝ (soR (n + 1)) - Module.finrank ℝ (soR n) = n ∧ Module.finrank ℝ (suLie (m + 1)) - Module.finrank ℝ (uLie m) = 2 * m ∧ (k + 1) * (2 * (k + 1) + 1) - (k * (2 * k + 1) + 3) = 4 * k ∧ 52 - Module.finrank ℝ (soR 9) = 16 ∧ Module.finrank ℝ (soR 9) < Module.finrank ℝ (soR 16)) ∧ ((∀ a : Fin 9, (cliff9Gen a).transpose = cliff9Gen a ∧ cliff9Gen a * cliff9Gen a = 1) ∧ (∀ a b : Fin 9, a ≠ b → cliff9Gen a * cliff9Gen b + cliff9Gen b * cliff9Gen a = 0) ∧ (∀ a b : Fin 9, a < b → cliff9Gen a * cliff9Gen b ∈ soR 16) ∧ LinearIndependent ℝ (fun p : {p : Fin 9 × Fin 9 // p.1 < p.2} => cliff9Gen p.1.1 * cliff9Gen p.1.2) ∧ Fintype.card {p : Fin 9 × Fin 9 // p.1 < p.2} = Module.finrank ℝ (soR 9)) := by sorry

end OMA.S_mo_322310
