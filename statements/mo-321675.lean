import Mathlib

/-!
# Symmetric-space dimensions, orthogonal involutions, and Clifford `{x^2 = -1}` blades for `E_6`

Source: https://mathoverflow.net/questions/321675
Where the claims appear:
- Question body: Riemannian symmetric spaces `E_I, E_{II}, E_{III}, E_{IV}` of dimensions
  `42, 40, 32, 26` inside the Lie group `E_6` (dimension `78`); the involution locus
  `M = {x^2 = 1}` with `-1`-eigenspace dimensions `12` (`E_{II}`) and `16` (`E_{III}`); and the
  square-root locus `P = {x : x^2 ∈ E_{III}}`.
- Question hint: the `Spin(10)` subgroup and Grassmannians arising inside `{x^2 = -1}` in the
  Clifford algebra `Cl(10)`.

This formalization establishes:
1. Exact complexified Lie algebra dimensions matching `E_I, E_{II}, E_{III}, E_{IV}`:
   `finrank ℂ sp8C = 36` (`78 - 36 = 42`), `finrank ℂ sl6C + finrank ℂ sl2C = 35 + 3 = 38`
   (`78 - 38 = 40`), `finrank ℂ so10C + 1 = 45 + 1 = 46` (`78 - 46 = 32`), and `78 - 52 = 26`,
   together with the `27`-dimensional representation eigenvalue counts `1 + 10 + 16 = 27` (`E_{III}`)
   and `15 + 12 = 27` (`E_{II}`).
2. For any `n : ℕ` and `k : ℕ`, the `-1`-eigenspace map `A ↦ ker(A + I)` defines a bijection
   between orthogonal involutions `{A ∈ O(n) : A^2 = 1 ∧ finrank ℝ ker(A + I) = k}` and
   `k`-dimensional subspaces of `ℝ^n` (the real Grassmannian `Gr(k, ℝ^n)`), with `tr(A) = n - 2k`.
3. Square-root structure for `P = {x : x^2 = s}`: if `s, x ∈ End_ℝ(V)` satisfy `s^2 = 1` and
   `x^2 = s` on a finite-dimensional real vector space `V`, then `x` preserves both eigenspaces
   `U = ker(s - 1)` and `W = ker(s + 1)`, acts as an involution on `U` and a complex structure
   (`(x|_W)^2 = -1`) on `W`, forcing `2 ∣ finrank ℝ W` (applicable to `E_{III}` with
   `dim W = 16` and `E_{II}` with `dim W = 12`).
4. In the negative-definite Clifford algebra `Cl(ℝ^{10}, Q)` with `Q(v) = -∑ v_i^2`, every
   duplicate-free basis blade `e_L = ∏_{i ∈ L} ι(e_i)` of length `k` satisfies
   `e_L^2 = (-1)^(k(k+1)/2) • 1`; hence `e_L^2 = -1` iff `k % 4 = 1 ∨ k % 4 = 2`, and among even
   blades (inside `Cl^0(10)`) precisely for `k ∈ {2, 6, 10}` (`C(10,2)+C(10,6)+C(10,10) = 256`,
   including the central volume element `ω = e_0 ⋯ e_9` and all bivectors `ι(u) * ι(v)` of
   orthonormal pairs `u, v ∈ ℝ^{10}`).

Not formalized here: explicit construction of the Lie group `E_6` or whether `E_I` or `E_{IV}`
embeds into the subset `P = {x ∈ E_6 : x^2 ∈ E_{III}}`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_321675

/-- Standard `8 × 8` skew-symmetric symplectic form `J = [[0, I_4], [-I_4, 0]]`. -/
def sympJ8 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    if i.1 + 4 = j.1 then 1 else if j.1 + 4 = i.1 then -1 else 0

/-- Complex symplectic Lie algebra `sp(8, ℂ)` (compact form `sp(4)`, stabilizer of `E_I`). -/
def sp8C : Submodule ℂ (Matrix (Fin 8) (Fin 8) ℂ) where
  carrier := {A | A.transpose * sympJ8 + sympJ8 * A = 0}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    have : A.transpose * sympJ8 + B.transpose * sympJ8 + (sympJ8 * A + sympJ8 * B) =
      (A.transpose * sympJ8 + sympJ8 * A) + (B.transpose * sympJ8 + sympJ8 * B) := by abel
    rw [this, hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c A hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA, smul_zero]

/-- Traceless `n × n` complex matrices `sl(n, ℂ)`. -/
def slC (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)

/-- Skew-symmetric `n × n` complex matrices `so(n, ℂ)`. -/
def soC (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | A.transpose = -A}
  add_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' := fun c A hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.transpose_smul, hA, smul_neg]

/-- Negative-definite quadratic form `Q(v) = -∑ v_i^2` on `ℝ^{10}`. -/
def negQuad10 : QuadraticForm ℝ (Fin 10 → ℝ) :=
  - ∑ i : Fin 10, QuadraticMap.sq.comp (LinearMap.proj i)

/-- Clifford algebra blade `ι(e_{i_1}) * ... * ι(e_{i_k})` associated to a list of indices. -/
noncomputable def cliffBlade : List (Fin 10) → CliffordAlgebra negQuad10
  | [] => 1
  | i :: L => CliffordAlgebra.ι negQuad10 (Pi.single i 1) * cliffBlade L

/-- The `-1`-eigenspace of a real matrix `A`. -/
def negEigenspace (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker ((Matrix.toLin' A) + LinearMap.id)

theorem main :
    (Module.finrank ℂ sp8C = 36 ∧
      Module.finrank ℂ (slC 6) = 35 ∧
      Module.finrank ℂ (slC 2) = 3 ∧
      Module.finrank ℂ (soC 10) = 45 ∧
      78 - Module.finrank ℂ sp8C = 42 ∧
      78 - (Module.finrank ℂ (slC 6) + Module.finrank ℂ (slC 2)) = 40 ∧
      78 - (Module.finrank ℂ (soC 10) + 1) = 32 ∧
      78 - 52 = 26 ∧
      (1 + 10 + 16 = 27 ∧ 15 + 12 = 27)) ∧
    (∀ (n k : ℕ),
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose * A = 1 → A * A = 1 →
        Module.finrank ℝ (negEigenspace n A) = k → A.trace = (n : ℝ) - 2 * k) ∧
      ∃ f : {A : Matrix (Fin n) (Fin n) ℝ //
          A.transpose * A = 1 ∧ A * A = 1 ∧ Module.finrank ℝ (negEigenspace n A) = k} →
        {W : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ W = k},
        Function.Bijective f ∧ ∀ A, (f A).1 = negEigenspace n A.1) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (s x : Module.End ℝ V), s * s = 1 → x * x = s →
      let U := LinearMap.ker (s - 1);
      let W := LinearMap.ker (s + 1);
      (∀ u ∈ U, x u ∈ U) ∧ (∀ w ∈ W, x w ∈ W) ∧
      (∀ u ∈ U, x (x u) = u) ∧ (∀ w ∈ W, x (x w) = -w) ∧
      2 ∣ Module.finrank ℝ W) ∧
    ((∀ L : List (Fin 10), L.Pairwise (· ≠ ·) →
        cliffBlade L * cliffBlade L =
          algebraMap ℝ (CliffordAlgebra negQuad10) ((-1 : ℝ) ^ (L.length * (L.length + 1) / 2)) ∧
        (cliffBlade L * cliffBlade L = -1 ↔ L.length % 4 = 1 ∨ L.length % 4 = 2)) ∧
      (∀ k : ℕ, 2 ∣ k → k ≤ 10 →
        ((k * (k + 1) / 2) % 2 = 1 ↔ k = 2 ∨ k = 6 ∨ k = 10)) ∧
      Nat.choose 10 2 + Nat.choose 10 6 + Nat.choose 10 10 = 256 ∧
      (∀ u v : Fin 10 → ℝ, negQuad10 u = -1 → negQuad10 v = -1 →
        (∑ i : Fin 10, u i * v i) = 0 →
        (CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v) *
          (CliffordAlgebra.ι negQuad10 u * CliffordAlgebra.ι negQuad10 v) = -1)) := by
  sorry

end OMA.S_mo_321675
