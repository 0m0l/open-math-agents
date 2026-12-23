import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Problem mo-158286: Littlewood-Richardson rule for Schubert polynomials

References:
- MathOverflow 158286: Littlewood-Richardson rule for Schubert polynomials.
- A. Lascoux and M.-P. Schützenberger, "Polynômes de Schubert", C. R. Acad. Sci. Paris
  Sér. I Math. 294 (1982), 447-450.
- D. Monk, "The geometry of flag manifolds", Proc. London Math. Soc. (3) 9 (1959), 253-286.

We formalize from first principles the algebraic theory of Newton divided difference
operators `∂_i` and Schubert polynomials `𝔖_w` in `MvPolynomial (Fin n) ℤ`:
1. General Divided Difference & Nil-Hecke Algebra Theory (for all `n : ℕ`):
   - Explicit monomial definition of `dividedDiff i hi : MvPolynomial (Fin n) ℤ → MvPolynomial (Fin n) ℤ`.
   - Fundamental identity `(X i - X (i + 1)) * ∂_i(f) = f - s_i(f)`.
   - Kernel characterization `∂_i(f) = 0 ↔ s_i(f) = f`.
   - Nilpotence `∂_i(∂_i(f)) = 0`.
   - Twisted Leibniz rule `∂_i(f * g) = ∂_i(f) * g + s_i(f) * ∂_i(g)` and symmetric
     pull-out `s_i(f) = f → ∂_i(f * g) = f * ∂_i(g)`.
   - Distant commutation `∂_i(∂_j(f)) = ∂_j(∂_i(f))` for `i + 1 < j`.
   - Braid relation `∂_i(∂_{i+1}(∂_i(f))) = ∂_{i+1}(∂_i(∂_{i+1}(f)))`.
2. First-Principles Schubert Polynomials in `S_4` & Exact Littlewood–Richardson Expansions:
   - Constructing `𝔖_w` directly by iterating `dividedDiff` from the staircase monomial
     `δ_4 = X_0^3 X_1^2 X_2`.
   - Exact Monk's rule and non-Grassmannian Schubert Littlewood–Richardson identities:
     * `𝔖_2134 * 𝔖_1324 = 𝔖_2314 + 𝔖_3124`
     * `𝔖_1324 * 𝔖_1324 = 𝔖_1423 + 𝔖_2314`
     * `𝔖_1324 * 𝔖_2143 = 𝔖_2341 + 𝔖_2413 + 𝔖_3142 + 𝔖_4123`
     * `𝔖_2143 * 𝔖_2314 = 𝔖_3241 + 𝔖_3412 + 𝔖_4213`
3. Uniqueness of Schubert Structure Constants (`ℤ`-Linear Independence):
   - The six `S_3` Schubert polynomials `{𝔖_123, 𝔖_213, 𝔖_132, 𝔖_231, 𝔖_312, 𝔖_321}` are
     `ℤ`-linearly independent in `MvPolynomial (Fin 3) ℤ`.
-/

namespace OMA.S_mo_158286

/-- Adjacent transposition `s_i = (i, i + 1)` on `Fin n`. -/
def swapAdj {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap i ⟨i.val + 1, hi⟩

/-- Action of the adjacent transposition `s_i` on `MvPolynomial (Fin n) ℤ`. -/
noncomputable def actAdj {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.rename (swapAdj i hi) f

/-- Newton divided difference `∂_i` evaluated on a single monomial exponent `d : Fin n →₀ ℕ`. -/
noncomputable def dividedDiffMonomial {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (d : Fin n →₀ ℕ) : MvPolynomial (Fin n) ℤ :=
  let j : Fin n := ⟨i.val + 1, hi⟩
  let a := d i
  let b := d j
  if b < a then
    ∑ r ∈ Finset.range (a - b),
      MvPolynomial.monomial ((d.update i (a - 1 - r)).update j (b + r)) (1 : ℤ)
  else if a < b then
    - ∑ r ∈ Finset.range (b - a),
      MvPolynomial.monomial ((d.update i (a + r)).update j (b - 1 - r)) (1 : ℤ)
  else
    0

/-- Newton divided difference operator `∂_i` on `MvPolynomial (Fin n) ℤ`. -/
noncomputable def dividedDiff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * dividedDiffMonomial i hi d

/-- Staircase monomial `δ_4 = X_0^3 X_1^2 X_2` for `S_4`. -/
noncomputable def staircase4 : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2

/-- Shorthand for `∂_0, ∂_1, ∂_2` on `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def d4_0 (f : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  dividedDiff (0 : Fin 4) (by decide) f

noncomputable def d4_1 (f : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  dividedDiff (1 : Fin 4) (by decide) f

noncomputable def d4_2 (f : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  dividedDiff (2 : Fin 4) (by decide) f

/-- Schubert polynomials in `S_4` constructed directly from `δ_4` via `∂_0, ∂_1, ∂_2`. -/
noncomputable def S4_3241 : MvPolynomial (Fin 4) ℤ := d4_1 (d4_0 staircase4)
noncomputable def S4_3412 : MvPolynomial (Fin 4) ℤ := d4_2 (d4_0 staircase4)
noncomputable def S4_4213 : MvPolynomial (Fin 4) ℤ := d4_2 (d4_1 staircase4)
noncomputable def S4_3214 : MvPolynomial (Fin 4) ℤ := d4_2 S4_3241
noncomputable def S4_2341 : MvPolynomial (Fin 4) ℤ := d4_0 S4_3241
noncomputable def S4_2413 : MvPolynomial (Fin 4) ℤ := d4_2 (d4_0 (d4_1 staircase4))
noncomputable def S4_3142 : MvPolynomial (Fin 4) ℤ := d4_1 S4_3412
noncomputable def S4_4123 : MvPolynomial (Fin 4) ℤ := d4_1 S4_4213
noncomputable def S4_2314 : MvPolynomial (Fin 4) ℤ := d4_0 S4_3214
noncomputable def S4_3124 : MvPolynomial (Fin 4) ℤ := d4_1 S4_3214
noncomputable def S4_1423 : MvPolynomial (Fin 4) ℤ := d4_0 S4_4123
noncomputable def S4_2143 : MvPolynomial (Fin 4) ℤ := d4_1 S4_2413
noncomputable def S4_1324 : MvPolynomial (Fin 4) ℤ := d4_0 S4_3124
noncomputable def S4_2134 : MvPolynomial (Fin 4) ℤ := d4_1 S4_2314

/-- Staircase monomial `δ_3 = X_0^2 X_1` and the six `S_3` Schubert polynomials in
`MvPolynomial (Fin 3) ℤ` constructed via `∂_0, ∂_1`. -/
noncomputable def staircase3 : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1

noncomputable def d3_0 (f : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  dividedDiff (0 : Fin 3) (by decide) f

noncomputable def d3_1 (f : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  dividedDiff (1 : Fin 3) (by decide) f

noncomputable def S3_321 : MvPolynomial (Fin 3) ℤ := staircase3
noncomputable def S3_231 : MvPolynomial (Fin 3) ℤ := d3_0 S3_321
noncomputable def S3_312 : MvPolynomial (Fin 3) ℤ := d3_1 S3_321
noncomputable def S3_213 : MvPolynomial (Fin 3) ℤ := d3_1 S3_231
noncomputable def S3_132 : MvPolynomial (Fin 3) ℤ := d3_0 S3_312
noncomputable def S3_123 : MvPolynomial (Fin 3) ℤ := d3_0 S3_213

/-- Main theorem for `mo-158286`:
1. General Nil-Hecke / divided difference theory for all `n : ℕ` (fundamental identity,
   kernel = `s_i`-invariants, nilpotence, twisted Leibniz rule, symmetric pull-out,
   distant commutation, and braid relation).
2. Exact Schubert Littlewood–Richardson expansions in `S_4` (Monk's rule, non-Grassmannian
   stability `𝔖_1324^2 = 𝔖_1423 + 𝔖_2314`, 4-term `𝔖_1324 * 𝔖_2143`, and 3-term `𝔖_2143 * 𝔖_2314`).
3. `ℤ`-linear independence of the six `S_3` Schubert polynomials `{𝔖_w : w ∈ S_3}`. -/
theorem main :
    -- (1) General Nil-Hecke / divided difference algebra relations
    ((∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        (MvPolynomial.X i - MvPolynomial.X ⟨i.val + 1, hi⟩) * dividedDiff i hi f =
          f - actAdj i hi f) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi f = 0 ↔ actAdj i hi f = f) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi (dividedDiff i hi f) = 0) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi (f * g) =
          dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g) ∧
     (∀ (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ),
        actAdj i hi f = f → dividedDiff i hi (f * g) = f * dividedDiff i hi g) ∧
     (∀ (n : ℕ) (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
        i.val + 1 < j.val →
        ∀ f : MvPolynomial (Fin n) ℤ,
          dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f)) ∧
     (∀ (n : ℕ) (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n)
        (f : MvPolynomial (Fin n) ℤ),
        dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)) =
          dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1
            (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)))) ∧
    -- (2) Exact Schubert Littlewood-Richardson expansions in S_4
    (S4_2134 * S4_1324 = S4_2314 + S4_3124 ∧
     S4_1324 * S4_1324 = S4_1423 + S4_2314 ∧
     S4_1324 * S4_2143 = S4_2341 + S4_2413 + S4_3142 + S4_4123 ∧
     S4_2143 * S4_2314 = S4_3241 + S4_3412 + S4_4213) ∧
    -- (3) ℤ-linear independence of the six S_3 Schubert polynomials
    (∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℤ,
      MvPolynomial.C c₁ * S3_123 + MvPolynomial.C c₂ * S3_213 +
      MvPolynomial.C c₃ * S3_132 + MvPolynomial.C c₄ * S3_231 +
      MvPolynomial.C c₅ * S3_312 + MvPolynomial.C c₆ * S3_321 = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0) := by
  sorry

end OMA.S_mo_158286
