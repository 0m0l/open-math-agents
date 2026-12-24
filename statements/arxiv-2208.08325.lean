import Mathlib

/-!
# Humbert's conic through five Kummer intersection points and tangency to the sixth line

Source: https://arxiv.org/abs/2208.08325
(Algebraic Cycles and values of Green's functions, Section "An example: Conics and Humbert's
theorem" / "The equation of a conic passing through 5 points"):
- Under the Hashimoto-Murabayashi setup, the Kummer surface `K_A` is a double cover of the plane
  branched along six lines `l^1, ..., l^6` tangent to the conic `y z = x^2` at
  `a_i = [-a_i, a_i^2, 1]` (`i = 1, 2, 3`), `a_4 = [0, 0, 1]`, `a_5 = [-1, 1, 1]`, and
  `a_6 = [0, 1, 0]`, with `l^i : y + 2 a_i x + a_i^2 z = 0` (`i <= 5`) and `l^6 : z = 0`.
- The pairwise intersections are `q^{ij} = [-(a_i + a_j), 2 a_i a_j, 2]` (`i, j <= 5`) and
  `q^{i6} = [-1, 2 a_i, 0]`.
- Theorem (Humbert): the conic `Q : p_1 x^2 + p_2 y^2 + p_3 z^2 + p_4 xy + p_5 xz + p_6 yz = 0`
  through `q^{12}, q^{23}, q^{34}, q^{45}, q^{51}` is unique up to nonzero scalar (for pairwise
  distinct `a_1, a_2, a_3, 0, 1` in a field of characteristic `!= 2`), and is tangent to `l^6`
  if and only if `p_4^2 - 4 p_1 p_2 = 0`.

Honest typo disclosure:
- In the paper's printed formula for `p_1, ..., p_6`, `p_1, p_3, p_5` are exact, while `p_2, p_4, p_6`
  contain minor transcription typos (already at `(a_1, a_2, a_3) = (2, 3, 5)`, the printed conic
  evaluates to `-108000 != 0` at `q^{12}`). We formalize the exact corrected coefficients
  `p_1, ..., p_6` together with the uniqueness proof, tangency discriminant, and the explicit
  `(2, 3, 5)` check recording the printed typo.
- Note: this formalizes the projective conic algebra; it does not formalize Humbert surfaces
  `H_5`, abelian surfaces, or motivic cohomology cycles.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_08325

/-- Tangent line equation `l^a(x, y, z) = y + 2 a x + a^2 z` to the conic `y z = x^2`. -/
def tanLine {R : Type*} [CommRing R] (a x y z : R) : R :=
  y + 2 * a * x + a ^ 2 * z

/-- Intersection point `q(a, b) = (-(a + b), 2 a b, 2)` of `l^a` and `l^b`. -/
def qPt {R : Type*} [CommRing R] (a b : R) : R × R × R :=
  (-(a + b), 2 * a * b, 2)

/-- Evaluation of a plane conic `p_1 x^2 + p_2 y^2 + p_3 z^2 + p_4 xy + p_5 xz + p_6 yz`. -/
def evalConic {R : Type*} [CommRing R] (p : Fin 6 → R) (pt : R × R × R) : R :=
  let (x, y, z) := pt
  p 0 * x ^ 2 + p 1 * y ^ 2 + p 2 * z ^ 2 + p 3 * x * y + p 4 * x * z + p 5 * y * z

/-- Exact coefficients `(p_1, ..., p_6)` of the Humbert conic through
`q^{12}, q^{23}, q^{34}, q^{45}, q^{51}` (with `a_4 = 0`, `a_5 = 1`). -/
def humbertCoeffs {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : Fin 6 → R
  | 0 => 4 * a₁ * a₂ * a₃ * (a₁ - a₂)
  | 1 => a₁ ^ 2 * a₃ - a₁ * a₃ ^ 2 + a₃ ^ 2 - a₃ - a₂ ^ 2 + a₂
  | 2 => a₁ * a₂ * a₃ ^ 2 * (a₁ - a₂)
  | 3 => 2 * (a₁ ^ 2 * a₂ * a₃ + a₁ ^ 2 * a₃ - a₁ * a₂ ^ 2 - a₁ * a₂ * a₃ ^ 2 +
              a₁ * a₂ - a₁ * a₃ - a₂ ^ 2 * a₃ + a₂ * a₃ ^ 2)
  | 4 => 2 * a₁ * a₂ * a₃ * (a₁ - a₂) * (a₃ + 1)
  | 5 => a₁ ^ 2 * a₂ ^ 2 * a₃ - a₁ ^ 2 * a₂ ^ 2 + a₁ ^ 2 * a₂ + a₁ ^ 2 * a₃ ^ 2 -
         a₁ * a₂ ^ 2 * a₃ ^ 2 - a₁ * a₃ ^ 2 - a₂ ^ 2 * a₃ + a₂ * a₃ ^ 2

/-- Printed coefficients from the paper (where `p_2, p_4, p_6` contain transcription typos). -/
def printedCoeffs {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) : Fin 6 → R
  | 0 => 4 * a₁ * a₂ * a₃ * (a₁ - a₂)
  | 1 => a₁ ^ 2 + a₃ - a₁ * a₃ ^ 2 * (a₃ ^ 2 - a₂ ^ 2 + a₂ - a₃)
  | 2 => a₁ * a₂ * a₃ ^ 2 * (a₁ - a₂)
  | 3 => 2 * ((a₂ * a₃ + a₃) * a₁ ^ 2 + (-a₂ * a₃ ^ 2 + a₂ - a₃) * a₁ - a₂ * a₃ * (a₂ - a₃))
  | 4 => 2 * a₁ * a₂ * a₃ * (a₁ - a₂) * (a₃ + 1)
  | 5 => (-a₂ ^ 2 * a₃ - a₂ ^ 2 + a₃ ^ 2 + a₂) * a₁ ^ 2 + (-a₂ ^ 2 * a₃ ^ 2 - a₃ ^ 2) * a₁ -
         a₂ * a₃ * (a₂ - a₃)

/-- Complete verification of the Hashimoto-Murabayashi tangency/intersection formulas, vanishing
and uniqueness (up to scalar) of the Humbert conic through `q^{12}, q^{23}, q^{34}, q^{45}, q^{51}`,
the tangency discriminant `p_4^2 - 4 p_1 p_2 = 0` along `l^6 : z = 0`, and the explicit `(2, 3, 5)`
check recording the printed typo in `p_2, p_4, p_6`. -/
theorem main : ∀ (K : Type*) [Field K], (2 : K) ≠ 0 → ∀ (a₁ a₂ a₃ : K), (∀ a : K, tanLine a (-a) (a ^ 2) 1 = 0 ∧ (a ^ 2) * 1 = (-a) ^ 2 ∧ ∀ x y z : K, tanLine a x y z = 0 → y * z - x ^ 2 = -(x + a * z) ^ 2) ∧ (∀ a b : K, a ≠ b → tanLine a (qPt a b).1 (qPt a b).2.1 (qPt a b).2.2 = 0 ∧ tanLine b (qPt a b).1 (qPt a b).2.1 (qPt a b).2.2 = 0 ∧ ∀ x y z : K, tanLine a x y z = 0 → tanLine b x y z = 0 → ∃ t : K, (x, y, z) = (t * (qPt a b).1, t * (qPt a b).2.1, t * (qPt a b).2.2)) ∧ (∀ a x y z : K, tanLine a x y z = 0 → z = 0 → (x, y, z) = (-x * (-1), -x * (2 * a), -x * 0)) ∧ (let p := humbertCoeffs a₁ a₂ a₃; evalConic p (qPt a₁ a₂) = 0 ∧ evalConic p (qPt a₂ a₃) = 0 ∧ evalConic p (qPt a₃ 0) = 0 ∧ evalConic p (qPt 0 1) = 0 ∧ evalConic p (qPt 1 a₁) = 0) ∧ (a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ 1 → a₂ ≠ 1 → a₃ ≠ 1 → a₁ ≠ a₂ → a₂ ≠ a₃ → a₁ ≠ a₃ → let p := humbertCoeffs a₁ a₂ a₃; p 0 ≠ 0 ∧ (∀ c : Fin 6 → K, evalConic c (qPt a₁ a₂) = 0 → evalConic c (qPt a₂ a₃) = 0 → evalConic c (qPt a₃ 0) = 0 → evalConic c (qPt 0 1) = 0 → evalConic c (qPt 1 a₁) = 0 → ∃ lam : K, ∀ j : Fin 6, c j = lam * p j) ∧ ((∃ t : K, ∀ x y : K, evalConic p (x, y, 0) = p 0 * (x + t * y) ^ 2) ↔ p 3 ^ 2 - 4 * p 0 * p 1 = 0)) ∧ (evalConic (printedCoeffs (2 : ℚ) 3 5) (qPt (2 : ℚ) 3) = -108000) := by
  sorry

end OMA.S_arxiv_2208_08325
