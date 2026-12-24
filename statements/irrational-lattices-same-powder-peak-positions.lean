import Mathlib

/-!
# Which irrational crystal lattices share all powder peak positions with another lattice?

Sources: R. Oishi-Tomiyasu; J. Ju (2020)
Problem page: https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions
Credit: @nlhoahiep

For a positive definite ternary quadratic form `f` with real coefficients let `q(f) = {f(v) : v ∈ ℤ³ ∖ {0}}` (values
without multiplicities). Write `f ∼ g` if `g(x) = f(Ux)` for some `U ∈ GL₃(ℤ)`. Conjecture (Kaplansky): if `f, g` are
positive definite with `q(f) = q(g)`, `f ≁ g`, and `f` is not a real multiple of a form with rational coefficients,
then for some real `c, d`, up to `∼` and swapping `f` with `g`, either `f = c(x² - xy + y²) + d z²` and
`g = c(x² + 3y²) + d z²`, or `f = c(x² - xy + y²) + d(x + y + 3z)²` and `g = c(x² + 3y²) + d(x + 3z)²`.

Formalisation: a form is given by its symmetric matrix `A`, `f(x) = ∑ A_ij x_i x_j`; its coefficients are rational
exactly when the entries of `A` are. `U ∈ GL₃(ℤ)` is an integer matrix with determinant `±1`. Up to `∼` and swapping
means: `f ∼ F` and `g ∼ G`, or `f ∼ G` and `g ∼ F`, where `(F, G)` is one of the two pairs of the conjecture.
-/

namespace OMA.S_irrational_lattices_same_powder_peak_positions

/-- The quadratic form `f(x) = ∑ A_ij x_i x_j`. -/
def form (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- `A` is a positive definite form. -/
def IsPosDefForm (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < form A x

/-- `q(f)`, the values at nonzero integer vectors. -/
def values (A : Matrix (Fin 3) (Fin 3) ℝ) : Set ℝ :=
  {r | ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ form A (fun k => (v k : ℝ)) = r}

/-- `f ∼ F`: `F(x) = f(Ux)` for some `U ∈ GL₃(ℤ)`. -/
def EquivTo (f F : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ ∀ x, F x = f ((U.map (Int.cast : ℤ → ℝ)).mulVec x)

/-- `A` is a real multiple of a matrix with rational entries. -/
def IsRationalMultiple (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (c : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℚ), A = c • Q.map (Rat.cast : ℚ → ℝ)

/-- The hexagonal pair: `c(x² - xy + y²) + d z²` and `c(x² + 3y²) + d z²`. -/
def hexF (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) + d * x 2 ^ 2

/-- See `hexF`. -/
def hexG (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 + 3 * x 1 ^ 2) + d * x 2 ^ 2

/-- The rhombohedral pair: `c(x² - xy + y²) + d(x + y + 3z)²` and `c(x² + 3y²) + d(x + 3z)²`. -/
def rhoF (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) + d * (x 0 + x 1 + 3 * x 2) ^ 2

/-- See `rhoF`. -/
def rhoG (c d : ℝ) (x : Fin 3 → ℝ) : ℝ := c * (x 0 ^ 2 + 3 * x 1 ^ 2) + d * (x 0 + 3 * x 2) ^ 2

/-- Kaplansky's conjecture for irrational forms. -/
theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, IsPosDefForm A → IsPosDefForm B →
    values A = values B → ¬ EquivTo (form A) (form B) → ¬ IsRationalMultiple A →
    ∃ c d : ℝ, ∃ F G : (Fin 3 → ℝ) → ℝ,
      ((F = hexF c d ∧ G = hexG c d) ∨ (F = rhoF c d ∧ G = rhoG c d)) ∧
      ((EquivTo (form A) F ∧ EquivTo (form B) G) ∨ (EquivTo (form A) G ∧ EquivTo (form B) F)) := by
  sorry

end OMA.S_irrational_lattices_same_powder_peak_positions
