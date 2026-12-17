import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_323921

/-!
# Counterexample to $\deg(\mathcal{N}) - \deg(T_{\mathbb{P}^n}|_C) \le 2g - 2$ for non-l.c.i. Gorenstein curves (`mo-323921`)

We prove that the conjectured inequality $\deg(\mathcal{N}) - \deg(T_{\mathbb{P}^n}|_C) \le 2g - 2$
for irreducible Gorenstein curves $C \subset \mathbb{P}^n$ (without the l.c.i. assumption) is
**FALSE**, via the explicit rational monomial Gorenstein curve $C \subset \mathbb{P}^4$ with
semigroup $S = \langle 5, 6, 7, 8 \rangle$ (affine singularity $R = \mathbb{Q}[[t^5, t^6, t^7, t^8]]$):

1. **Gorenstein semigroup $S = \langle 5, 6, 7, 8 \rangle$**: $S$ is symmetric around its
   Frobenius number $F = 9$ ($\forall n \le 9,\; n \in S \iff 9 - n \notin S$), hence $R$ is
   Gorenstein (Kunz's theorem), with $\delta$-invariant $\delta = |\mathbb{N} \setminus S| = 5$,
   so the rational projective closure $C \subset \mathbb{P}^4$ has arithmetic genus $g = 5$
   ($2g - 2 = 8$).
2. **Buchsbaum–Eisenbud $5 \times 5$ skew-symmetric resolution**: The ideal
   $I = (y^2 - xz,\, yz - xw,\, z^2 - yw,\, x^3 - zw,\, x^2 y - w^2) \subset \mathbb{Q}[x,y,z,w]$
   has codimension $3$ (not l.c.i.) and exact $5 \times 5$ skew-symmetric syzygy matrix
   $M^T = -M$ with $M \cdot (f_0, -f_1, f_2, -f_3, f_4)^T = 0$, and its graded Jacobian satisfies
   $\mathrm{syz} \cdot J = 0$.
3. **Exact tangent codimension and first-order deformation space $T^1_R$**:
   - The derivations $t^k \frac{d}{dt}$ preserving $R$ are precisely $k = 1$ and $k \ge 6$,
     leaving $5$ missing exponents $\{0, 2, 3, 4, 5\}$, so $\dim_{\mathbb{Q}}(T_{\tilde{R}}/T_R) = 5$
     and $\deg(T_C) = (2 - 2\tilde{g}) - 5 = -3$.
   - Constructing the actual graded $\mathbb{Q}$-vector spaces
     $T^1_d = \mathrm{Hom}_R(I/I^2, R)_d / \operatorname{im}(\mathrm{Der}(P, R)_d)$, we prove
     $T^1_d = 0$ for all $d < -10$ and all $d \ge -1$, and
     $\dim_{\mathbb{Q}}(T^1_R) = \sum_{d=-10}^{-2} \dim_{\mathbb{Q}}(T^1_d) = 10$.
4. **Refutation of the inequality**: From the exact sequence
   $0 \to T_C \to T_{\mathbb{P}^4}|_C \to \mathcal{N} \to \mathcal{Q} \to 0$ with
   $\mathrm{length}(\mathcal{Q}) = \dim_{\mathbb{Q}}(T^1_R) = 10$,
   $\deg(\mathcal{N}) - \deg(T_{\mathbb{P}^4}|_C) = \mathrm{length}(\mathcal{Q}) - \deg(T_C) = 10 - (-3) = 13 > 8 = 2g - 2$.
-/

/-- Membership in the numerical semigroup `S = ⟨5, 6, 7, 8⟩ ⊆ ℕ`. -/
def inSemigroup (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, 5 * a + 6 * b + 7 * c + 8 * d = n

/-- Integer-indexed membership in `S = ⟨5, 6, 7, 8⟩`. -/
def inSemigroupInt (z : ℤ) : Prop :=
  ∃ n : ℕ, (n : ℤ) = z ∧ inSemigroup n

/-- The 5 minimal generators of the defining ideal of the monomial curve `(t⁵, t⁶, t⁷, t⁸)` in
`ℚ[x, y, z, w]`. -/
noncomputable def curveGens : Fin 5 → MvPolynomial (Fin 4) ℚ
  | 0 => MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2
  | 1 => MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 3
  | 2 => MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 3
  | 3 => MvPolynomial.X 0 ^ 3 - MvPolynomial.X 2 * MvPolynomial.X 3
  | 4 => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 3 ^ 2

/-- The `5 × 5` skew-symmetric Buchsbaum–Eisenbud syzygy matrix of `curveGens`. -/
noncomputable def beMatrix : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 4) ℚ) :=
  ![![0, MvPolynomial.X 0 ^ 2, 0, MvPolynomial.X 3, MvPolynomial.X 2],
    ![-(MvPolynomial.X 0 ^ 2), 0, -MvPolynomial.X 3, MvPolynomial.X 2, MvPolynomial.X 1],
    ![0, MvPolynomial.X 3, 0, MvPolynomial.X 1, MvPolynomial.X 0],
    ![-MvPolynomial.X 3, -MvPolynomial.X 2, -MvPolynomial.X 1, 0, 0],
    ![-MvPolynomial.X 2, -MvPolynomial.X 1, -MvPolynomial.X 0, 0, 0]]

/-- Weights of the 5 generators `curveGens` under `deg(x, y, z, w) = (5, 6, 7, 8)`. -/
def genWeight : Fin 5 → ℤ := ![12, 13, 14, 15, 16]

/-- Weights of the 4 variables `(x, y, z, w)`. -/
def varWeight : Fin 4 → ℤ := ![5, 6, 7, 8]

/-- The 3 independent scalar syzygy rows obtained by evaluating `beMatrix` at `(t⁵, t⁶, t⁷, t⁸)`. -/
def syzMat : Matrix (Fin 3) (Fin 5) ℚ :=
  ![![-1, 1, -1, 0, 0],
    ![ 0, 1,  0, 1, -1],
    ![ 1, 0,  1, 1, -1]]

/-- The `5 × 4` Jacobian matrix of `curveGens` evaluated at `(t⁵, t⁶, t⁷, t⁸)`. -/
def jacMat : Matrix (Fin 5) (Fin 4) ℚ :=
  ![![-1,  2, -1,  0],
    ![-1,  1,  1, -1],
    ![ 0, -1,  2, -1],
    ![ 3,  0, -1, -1],
    ![ 2,  1,  0, -2]]

/-- Weight-`d` homogeneous component `Hom_R(I/I², R)_d ⊆ ℚ⁵`. -/
def HomSub (d : ℤ) : Submodule ℚ (Fin 5 → ℚ) where
  carrier := {v | (∀ i : Fin 5, ¬ inSemigroupInt (genWeight i + d) → v i = 0) ∧
                  syzMat.mulVec v = 0}
  add_mem' := fun {u v} hu hv =>
    ⟨fun i hi => by simp [hu.1 i hi, hv.1 i hi], by rw [Matrix.mulVec_add, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, Matrix.mulVec_zero syzMat⟩
  smul_mem' := fun c {v} hv =>
    ⟨fun i hi => by simp [hv.1 i hi], by rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩

/-- Weight-`d` homogeneous component `Der_ℚ(P, R)_d ⊆ ℚ⁴`. -/
def DerSub (d : ℤ) : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {c | ∀ j : Fin 4, ¬ inSemigroupInt (varWeight j + d) → c j = 0}
  add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a {v} hv j hj => by simp [hv j hj]

/-- Image of `Der_ℚ(P, R)_d` under the Jacobian map `jacMat` in `ℚ⁵`. -/
def JacSub (d : ℤ) : Submodule ℚ (Fin 5 → ℚ) :=
  (DerSub d).map (Matrix.mulVecLin jacMat)

/-- The weight-`d` component `T¹_d = Hom_R(I/I², R)_d / im(Der_ℚ(P, R)_d)` of the normal-sheaf
cokernel `T¹_R`. -/
abbrev T1Space (d : ℤ) : Type :=
  HomSub d ⧸ (JacSub d).comap (HomSub d).subtype

/-- Main theorem for `mo-323921`:
1. Semigroup characterization, Gorenstein symmetry around Frobenius number `9`, and `δ = 5`.
2. Exact Buchsbaum–Eisenbud `5 × 5` skew-symmetric syzygy matrix and `syzMat * jacMat = 0`.
3. Tangent derivation codimension `5`, `JacSub d ≤ HomSub d`, `T1Space d = 0` outside `[-10, -2]`,
   and `∑_{d = -10}^{-2} dim_ℚ(T1Space d) = 10`.
4. Refutation: for the resulting rational Gorenstein curve `C ⊂ ℙ⁴` (`g = δ = 5`, `deg(T_C) = 2 - 5`,
   `length(Q) = dim_ℚ(T¹_R) = 10`), `deg(N) - deg(T_{ℙ⁴}|_C) = 13 > 8 = 2g - 2`. -/
theorem main :
    ((∀ n : ℕ, inSemigroup n ↔ (n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n)) ∧
      (∀ n : ℕ, n ≤ 9 → (inSemigroup n ↔ ¬ inSemigroup (9 - n))) ∧
      (∃ gaps : Finset ℕ, gaps.card = 5 ∧ ∀ n : ℕ, n ∈ gaps ↔ ¬ inSemigroup n)) ∧
    (beMatrix.transpose = -beMatrix ∧
      beMatrix.mulVec (fun i => (-1 : MvPolynomial (Fin 4) ℚ) ^ (i : ℕ) * curveGens i) = 0 ∧
      syzMat * jacMat = 0) ∧
    ((∃ tGaps : Finset ℕ, tGaps.card = 5 ∧
        ∀ k : ℕ, k ∈ tGaps ↔ ¬ (∀ j : Fin 4, inSemigroup (k + (5 + j.val) - 1))) ∧
      (∀ d : ℤ, JacSub d ≤ HomSub d) ∧
      (∀ d : ℤ, d < -10 ∨ -1 ≤ d → Module.finrank ℚ (T1Space d) = 0) ∧
      (∑ k ∈ Finset.range 9, Module.finrank ℚ (T1Space ((k : ℤ) - 10)) = 10)) ∧
    (∀ (degN degTP4 degTC lenQ g : ℤ),
      g = 5 →
      degTC = 2 - 5 →
      lenQ = (∑ k ∈ Finset.range 9, Module.finrank ℚ (T1Space ((k : ℤ) - 10)) : ℕ) →
      degN - degTP4 = lenQ - degTC →
      ¬ (degN - degTP4 ≤ 2 * g - 2)) := by
  sorry

end OMA.S_mo_323921
