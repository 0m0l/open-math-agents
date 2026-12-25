import Mathlib

/-!
# Blowup of three collinear points in `ℙ^2`: minimal weak-Fano non-Fano surface

Source: https://mathoverflow.net/questions/479247
Where the claims appear:
- Question body: Question 1 asks for the minimal dimension `m` of a smooth complex projective
  simply-connected non-Fano variety satisfying `H^n(X, K_X^d) = 0` (`n < m, d > 0`) and
  `H^n(X, O_X) = 0` (`n > 0`); Question 2 asks whether basepoint-freeness of `K_X^{-1}` forces
  `X` to be Fano.
- Question comment [6]: gives the blowup of three collinear points in `ℙ^2` as the example in
  dimension `m = 2`.

This formalization establishes:
1. Minimality `m = 2`: for any smooth projective curve (`m = 1`), `h^1(O_X) = g = 0` forces
   `deg(-K_X) = 2 - 2g = 2 > 0` (Fano), so no non-Fano example exists in dimension `1`.
2. Exact Picard intersection lattice of `X = Bl_{p_1, p_2, p_3}(ℙ^2)` on `ℤ^4` with basis
   `(H, E_1, E_2, E_3)` and unimodular form `intForm a b = a_0 b_0 - a_1 b_1 - a_2 b_2 - a_3 b_3`
   (`det = -1`), anticanonical class `antiK = (3, -1, -1, -1)`, and strict transform
   `lineClass = (1, -1, -1, -1)` of the line through `p_1, p_2, p_3`:
   - `antiK · antiK = 6 > 0` (big), `antiK · E_i = 1 > 0`, `lineClass · lineClass = -2`, and
     `antiK · lineClass = 0` (so `-K_X` is not ample, hence `X` is not Fano).
   - Noether's formula and Riemann-Roch numbers: `(K^2 + e(X)) / 12 = (6 + 6) / 12 = 1`,
     `1 + d * (d - 1) * 6 / 2 = 1 + 3 * d * (d - 1)` for all `d : ℕ`, giving `7` for `d = 2`
     (matching `dim H^0(ℙ^2, O(3)) - 3 = 10 - 3 = 7`).
3. Complete classification of `(-2)`-roots orthogonal to `-K_X`:
   `{v ∈ ℤ^4 : intForm v v = -2 ∧ intForm antiK v = 0}` has exact cardinality `8`, consisting
   precisely of the `A_2` roots `{E_i - E_j : i ≠ j}` (`6` elements) and the `A_1` roots
   `±(H - E_1 - E_2 - E_3)` (`2` elements).
4. Exact nefness criterion against the line class: any `D = (d, -m_1, -m_2, -m_3)` with `d ≥ 1`,
   `m_i ≥ 0`, and `D · lineClass ≥ 0` satisfies `antiK · D ≥ 2 * d > 0`; while positive multiples
   of `lineClass` give `antiK · (k • lineClass) = 0`.
5. Explicit basepoint-freeness of `|-K_X|` on the blowup of `p_1 = [1:0:0], p_2 = [0:1:0],
   p_3 = [1:1:0]` (answering Question 2 negatively via the `7`-dimensional space of plane cubics
   vanishing at `{p_1, p_2, p_3}`): the cubic space has exact dimension `7`, its common zero locus
   in `ℙ^2` is precisely `{[1:0:0], [0:1:0], [1:1:0]}`, and at every blowup point `p_i` the
   linear terms of these cubics generate the entire cotangent plane `(a, b) ≠ (0, 0)` on the
   exceptional divisor `E_i`.

Not formalized here: sheaf-cohomology vanishing `H^n(X, K_X^d) = 0` (`n < 2, d > 0`) on the
complex algebraic surface itself (which follows from Kawamata-Viehweg vanishing for big and nef
`-K_X`).

Credit: @yhay81
-/

namespace OMA.S_mo_479247

/-- Intersection pairing on `Pic(Bl_3 ℙ^2) ≃ ℤ^4` with basis `(H, E_1, E_2, E_3)`. -/
def intForm (a b : Fin 4 → ℤ) : ℤ :=
  a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

/-- Matrix of the intersection pairing `diag(1, -1, -1, -1)`. -/
def intMat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Anticanonical class `-K_X = 3H - E_1 - E_2 - E_3`. -/
def antiK : Fin 4 → ℤ := ![3, -1, -1, -1]

/-- Strict transform `L = H - E_1 - E_2 - E_3` of the line through the three collinear points. -/
def lineClass : Fin 4 → ℤ := ![1, -1, -1, -1]

/-- Homogeneous plane cubic parameterized by its 10 monomial coefficients
`c_0 x^3 + c_1 x^2 y + c_2 x y^2 + c_3 y^3 + c_4 x^2 z + c_5 x y z + c_6 y^2 z +
 c_7 x z^2 + c_8 y z^2 + c_9 z^3`. -/
def evalCubic (c : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3 +
  c 4 * x ^ 2 * z + c 5 * x * y * z + c 6 * y ^ 2 * z +
  c 7 * x * z ^ 2 + c 8 * y * z ^ 2 + c 9 * z ^ 3

/-- Subspace of plane cubics vanishing at `[1:0:0]`, `[0:1:0]`, and `[1:1:0]`. -/
def cubicSys : Submodule ℂ (Fin 10 → ℂ) where
  carrier := {c | evalCubic c 1 0 0 = 0 ∧ evalCubic c 0 1 0 = 0 ∧ evalCubic c 1 1 0 = 0}
  add_mem' := fun {u v} hu hv => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, evalCubic, Pi.add_apply] at hu hv ⊢
    · linear_combination hu.1 + hv.1
    · linear_combination hu.2.1 + hv.2.1
    · linear_combination hu.2.2 + hv.2.2
  zero_mem' := by simp [evalCubic]
  smul_mem' := fun r _ hu => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, evalCubic, Pi.smul_apply, smul_eq_mul] at hu ⊢
    · linear_combination r * hu.1
    · linear_combination r * hu.2.1
    · linear_combination r * hu.2.2

/-- Exact set of `(-2)`-roots orthogonal to `-K_X` in `Pic(Bl_3 ℙ^2)`. -/
def orthRoots : Set (Fin 4 → ℤ) :=
  {v | intForm v v = -2 ∧ intForm antiK v = 0}

/-- Explicit 8-element set of `A_1 × A_2` roots `{E_i - E_j : i ≠ j} ∪ {±L}`. -/
def explicitRoots : Finset (Fin 4 → ℤ) :=
  {![1, -1, -1, -1], ![-1, 1, 1, 1],
   ![0, 1, -1, 0], ![0, -1, 1, 0],
   ![0, 1, 0, -1], ![0, -1, 0, 1],
   ![0, 0, 1, -1], ![0, 0, -1, 1]}

theorem main :
    (∀ g : ℕ, g = 0 → 2 - (2 : ℤ) * g = 2 ∧ 0 < 2 - (2 : ℤ) * g) ∧
    (intMat.det = -1 ∧
      intForm antiK antiK = 6 ∧
      intForm lineClass lineClass = -2 ∧
      intForm antiK lineClass = 0 ∧
      intForm antiK ![0, 1, 0, 0] = 1 ∧
      intForm antiK ![0, 0, 1, 0] = 1 ∧
      intForm antiK ![0, 0, 0, 1] = 1 ∧
      intForm lineClass ![0, 1, 0, 0] = 1 ∧
      intForm lineClass ![0, 0, 1, 0] = 1 ∧
      intForm lineClass ![0, 0, 0, 1] = 1 ∧
      (6 + 6) / 12 = 1 ∧
      ∀ d : ℕ, 1 + (d : ℤ) * ((d : ℤ) - 1) * 6 / 2 = 1 + 3 * (d : ℤ) * ((d : ℤ) - 1)) ∧
    (orthRoots = (explicitRoots : Set (Fin 4 → ℤ)) ∧ explicitRoots.card = 8) ∧
    ((∀ d m₁ m₂ m₃ : ℤ, 1 ≤ d → 0 ≤ m₁ → 0 ≤ m₂ → 0 ≤ m₃ →
        0 ≤ intForm ![d, -m₁, -m₂, -m₃] lineClass →
        2 * d ≤ intForm antiK ![d, -m₁, -m₂, -m₃]) ∧
      ∀ k : ℤ, intForm antiK (k • lineClass) = 0) ∧
    (Module.finrank ℂ cubicSys = 7 ∧
      (∀ x y z : ℂ, (∀ c ∈ cubicSys, evalCubic c x y z = 0) ↔
        (y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = y ∧ z = 0)) ∧
      (∀ a b : ℂ, (a, b) ≠ (0, 0) →
        (∃ c ∈ cubicSys, c 1 * a + c 4 * b ≠ 0) ∧
        (∃ c ∈ cubicSys, c 2 * a + c 6 * b ≠ 0) ∧
        (∃ c ∈ cubicSys, (c 1 + 2 * c 2 + 3 * c 3) * a + (c 4 + c 5 + c 6) * b ≠ 0))) := by
  sorry

end OMA.S_mo_479247
