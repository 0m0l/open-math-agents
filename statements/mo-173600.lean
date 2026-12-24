import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OMA.S_mo_173600

open Polynomial Finset

/-!
# Finitely Generated Quasi-Free Resolutions of Non-Positive CDGAs (MO 173600)

Formalization of the algebraic characterization and obstructions for a non-positive
commutative dg-algebra `A` over a field `k` to admit a finitely generated quasi-free
resolution `(ΛV, d) ≃ A`:
1. Complete intersection witness `R₁ = k[x]/(x²)`: explicit 2-generator quasi-free
   model `Λ(x, y)` (`|x| = 0, |y| = -1`, `y² = 0`, `d(y) = x²`) satisfying the
   graded Leibniz rule, exactness `H⁻¹ = 0`, and `H⁰ ≅ k[x]/(x²)`.
2. Non-complete-intersection obstruction `R₂ = k[x, y]/(x², xy, y²)`:
   - For `s < 3` degree-`-1` generators, `im(d)` cannot span the 3-dimensional
     quadratic space `m²/m³`.
   - For every `s ≥ 3` degree-`-1` generators with quadratic differentials, the
     weight-3 linear syzygy map `(Fin s → k × k) → (Fin 4 → k)` has a nonzero
     kernel, so `H⁻¹ ≠ 0` without degree-`-2` generators.
3. Exponential Betti growth obstruction: `β_n(R₂) = 2^n` exceeds every polynomial
   bound `C * (n + 1)^d` (obstructing any finite-dimensional minimal model).
4. Koszul regular-pair sufficiency: for any regular pair `(f, g)` in a commutative
   ring `R`, the 2-generator Koszul complex `0 → R → R² → R → 0` is exact at `R²`
   and `R` (degrees `-2` and `-1`).
-/

-- 1. 2-generator quasi-free CDGA Λ(x, y) with |x| = 0, |y| = -1, y² = 0, d(y) = X²
noncomputable def qf1Mul (k : Type) [Field k] (a b : Polynomial k × Polynomial k) :
    Polynomial k × Polynomial k :=
  (a.1 * b.1, a.1 * b.2 + b.1 * a.2)

noncomputable def qf1Diff (k : Type) [Field k] (a : Polynomial k × Polynomial k) :
    Polynomial k × Polynomial k :=
  (Polynomial.X ^ 2 * a.2, 0)

-- 2. Weight-3 linear syzygy map for s quadratic generators f_i = a_i x² + b_i xy + c_i y²
-- Input α_i = (u_i, v_i) represents ∑ (u_i x + v_i y) e_i.
-- Output (c_{x³}, c_{x²y}, c_{xy²}, c_{y³}) in Fin 4 → k.
def syzygyMap {k : Type} [Field k] {s : ℕ}
    (a b c : Fin s → k) (α : Fin s → k × k) : Fin 4 → k
  | ⟨0, _⟩ => ∑ i : Fin s, (α i).1 * a i
  | ⟨1, _⟩ => ∑ i : Fin s, ((α i).1 * b i + (α i).2 * a i)
  | ⟨2, _⟩ => ∑ i : Fin s, ((α i).1 * c i + (α i).2 * b i)
  | ⟨3, _⟩ => ∑ i : Fin s, (α i).2 * c i

-- 3. Regular-pair Koszul complex 0 → R → R² → R → 0
def IsRegularPair {R : Type} [CommRing R] (f g : R) : Prop :=
  (∀ x : R, f * x = 0 → x = 0) ∧
  (∀ x y : R, f * x = g * y → ∃ z : R, x = g * z ∧ y = f * z)

def koszulD2 {R : Type} [CommRing R] (f g : R) (z : R) : R × R :=
  (-g * z, f * z)

def koszulD1 {R : Type} [CommRing R] (f g : R) (p : R × R) : R :=
  f * p.1 + g * p.2

theorem main :
    -- Part 1: Λ(x, y) with d(y) = X² satisfies Leibniz rule, exactness at deg -1,
    -- and characterizes im(d_{-1}) = (X²)
    (∀ (k : Type) [Field k] (a b : Polynomial k × Polynomial k),
      qf1Diff k (qf1Mul k a b) =
        ( (qf1Diff k a).1 * b.1 + a.1 * (qf1Diff k b).1, 0 )) ∧
    (∀ (k : Type) [Field k] (q : Polynomial k),
      (qf1Diff k (0, q)).1 = 0 → q = 0) ∧
    (∀ (k : Type) [Field k] (p : Polynomial k),
      (∃ q : Polynomial k, (qf1Diff k (0, q)).1 = p) ↔
        p.eval 0 = 0 ∧ p.coeff 1 = 0) ∧
    -- Part 2: Non-complete-intersection R₂ = k[x, y]/(x², xy, y²):
    -- (a) s < 3 generators cannot span k³ = m²/m³
    (∀ (k : Type) [Field k] {s : ℕ} (hs : s < 3) (a b c : Fin s → k),
      ∃ t0 t1 t2 : k, ∀ lam : Fin s → k,
        ¬ ((∑ i : Fin s, lam i * a i) = t0 ∧
           (∑ i : Fin s, lam i * b i) = t1 ∧
           (∑ i : Fin s, lam i * c i) = t2)) ∧
    -- (b) for every s ≥ 3, weight-3 linear syzygy map has nonzero kernel
    (∀ (k : Type) [Field k] {s : ℕ} (hs : 3 ≤ s) (a b c : Fin s → k),
      ∃ α : Fin s → k × k, α ≠ 0 ∧ syzygyMap a b c α = 0) ∧
    -- Part 3: Exponential Betti growth β_n(R₂) = 2^n exceeds every polynomial bound
    (∀ C d : ℕ, ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n) ∧
    -- Part 4: Regular-pair Koszul complex is exact at degree -2 and degree -1
    (∀ (R : Type) [CommRing R] (f g : R),
      IsRegularPair f g →
      (∀ z : R, koszulD2 f g z = 0 → z = 0) ∧
      (∀ p : R × R, koszulD1 f g p = 0 ↔ ∃ z : R, koszulD2 f g z = p)) := by
  sorry

end OMA.S_mo_173600
