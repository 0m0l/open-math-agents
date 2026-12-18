import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Prod

/-!
# Cohomology Characters of Line Bundles on Flag Varieties in Positive Characteristic (MO-432662)

Given a reductive group `G` over an algebraically closed field `k`, a Borel subgroup `B`,
a maximal torus `T ⊆ B`, and a character `μ` of `T`, Jantzen remarks that for a fixed `μ`,
more than one cohomology group `H^i(G/B, L(μ))` can be nonzero and its `T`-character depends
on the field `k` (a phenomenon discovered by Mumford).

This statement formalizes both the general structural answer and explicit first-principles
witnesses on the flag variety `SL_3/B ⊂ ℙ² × (ℙ²)ˇ`:

1. **Pure characteristic dependence (flat base change)**: For any bounded integral free
   cochain complex `C•` (modeling a `T`-weight space of the Čech/Koszul complex over `ℤ`),
   `dim_k H^i(C• ⊗_ℤ k)` depends only on `ringChar k`, never on the choice of field `k` of
   that characteristic.
2. **Euler characteristic invariance**: `∑ (-1)^i dim_k H^i(C• ⊗_ℤ k)` is independent of `k`
   and its characteristic (reflecting the Weyl character formula).
3. **Upper semicontinuity and generic characteristic-0 stability**: For every field `k`,
   `dim_ℚ H^i(C• ⊗_ℤ ℚ) ≤ dim_k H^i(C• ⊗_ℤ k)`, with equality for all characteristics
   `ringChar k = 0` or `ringChar k > N` for a finite threshold `N`.
4. **Explicit `SL_3/B` flag-variety cohomology**: On the incidence hypersurface
   `X = {x₀y₀ + x₁y₁ + x₂y₂ = 0} ⊂ ℙ² × (ℙ²)ˇ`, the Koszul exact sequence for
   `O_X(a, -m)` (`a ≥ 1`, `m ≥ 3`) computes `H¹(X, O_X(a, -m))_w` and `H²(X, O_X(a, -m))_w`
   as the kernel and cokernel of multiplication by `x₀y₀ + x₁y₁ + x₂y₂` on the monomial
   weight spaces of `H⁰(ℙ², O(a-1)) ⊗ H²(ℙ², O(-m-1)) → H⁰(ℙ², O(a)) ⊗ H²(ℙ², O(-m))`.
   Their dimensions depend only on `ringChar k`, while:
   - for `(a, -m) = (2, -4)` at weight `(2, 2, 2)`, both `H¹` and `H²` have dimension `1`
     if `ringChar k = 2` and dimension `0` if `ringChar k ≠ 2` (Mumford's phenomenon);
   - for `(a, -m) = (3, -5)` at weight `(2, 3, 3)`, both `H¹` and `H²` have dimension `1`
     if `ringChar k = 3` and dimension `0` if `ringChar k ≠ 3`.
-/

namespace OMA.S_mo_432662

/-- A bounded cochain complex of finite-rank free `ℤ`-modules, modeling a `T`-weight space
of an integral Čech or Koszul complex of a line bundle on `G_ℤ / B_ℤ`. -/
structure IntegralCochainComplex where
  /-- Rank of the free `ℤ`-module in degree `i`. -/
  rank : ℕ → ℕ
  /-- Upper degree bound beyond which all cochain groups vanish. -/
  bound : ℕ
  /-- Vanishing above `bound`. -/
  rank_eq_zero : ∀ i, bound < i → rank i = 0
  /-- Integral differential matrix `d^i : ℤ^(rank i) → ℤ^(rank (i + 1))`. -/
  diff : ∀ i, Matrix (Fin (rank (i + 1))) (Fin (rank i)) ℤ
  /-- Cochain complex condition `d^(i + 1) ∘ d^i = 0`. -/
  diff_comp : ∀ i, diff (i + 1) * diff i = 0

/-- The base-changed `k`-linear differential `d^i ⊗_ℤ k : k^(rank i) → k^(rank (i + 1))`. -/
noncomputable def diffMap (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ) :
    (Fin (C.rank i) → k) →ₗ[k] (Fin (C.rank (i + 1)) → k) :=
  Matrix.toLin' ((C.diff i).map (Int.castRingHom k))

/-- Degree-`i` cocycles `Z^i(C• ⊗_ℤ k) = ker(d^i_k)`. -/
noncomputable def cocycles (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ) :
    Submodule k (Fin (C.rank i) → k) :=
  LinearMap.ker (diffMap k C i)

/-- Degree-`i` coboundaries `B^i(C• ⊗_ℤ k) = im(d^(i-1)_k)` (and `0` for `i = 0`). -/
noncomputable def coboundaries (k : Type) [Field k] (C : IntegralCochainComplex) :
    (i : ℕ) → Submodule k (Fin (C.rank i) → k)
  | 0 => ⊥
  | i + 1 => LinearMap.range (diffMap k C i)

/-- Degree-`i` cohomology `H^i(C• ⊗_ℤ k) = Z^i / (B^i ∩ Z^i)`. -/
abbrev Cohomology (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ) : Type :=
  cocycles k C i ⧸ (coboundaries k C i).comap (cocycles k C i).subtype

/-- Monomial basis of `H⁰(ℙ², O(d))`: exponent triples `(i₀, i₁, i₂)` with `i₀ + i₁ + i₂ = d`. -/
def posMonoms (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (d + 1)) ×ˢ ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1)))).filter
    (fun t => t.1 + t.2.1 + t.2.2 = d)

/-- Čech Laurent monomial basis of `H²(ℙ², O(-m))`: exponent triples `(j₀, j₁, j₂)` of
`y₀^(-j₀) y₁^(-j₁) y₂^(-j₂)` with `j_r ≥ 1` and `j₀ + j₁ + j₂ = m`. -/
def negMonoms (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).filter
    (fun t => 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m)

/-- The `T`-weight of `x₀^(i₀) x₁^(i₁) x₂^(i₂) ⊗ y₀^(-j₀) y₁^(-j₁) y₂^(-j₂)` on
`ℙ² × (ℙ²)ˇ`, where `y_r` transforms contragrediently to `x_r`. -/
def addWeight (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

/-- Weight-`w` monomial basis of `H⁰(ℙ², O(d)) ⊗ H²(ℙ², O(-m))`. -/
def weightBasis (d m : ℕ) (w : ℕ × ℕ × ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (posMonoms d ×ˢ negMonoms m).filter (fun p => addWeight p.1 p.2 = w)

/-- Matrix entry of multiplication by the `SL_3`-invariant incidence section
`s = x₀y₀ + x₁y₁ + x₂y₂` from basis monomial `s` to basis monomial `t`. -/
def incidenceEntry (s t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℤ :=
  (if 2 ≤ s.2.1 ∧ t = ((s.1.1 + 1, s.1.2.1, s.1.2.2), (s.2.1 - 1, s.2.2.1, s.2.2.2))
    then 1 else 0) +
  (if 2 ≤ s.2.2.1 ∧ t = ((s.1.1, s.1.2.1 + 1, s.1.2.2), (s.2.1, s.2.2.1 - 1, s.2.2.2))
    then 1 else 0) +
  (if 2 ≤ s.2.2.2 ∧ t = ((s.1.1, s.1.2.1, s.1.2.2 + 1), (s.2.1, s.2.2.1, s.2.2.2 - 1))
    then 1 else 0)

/-- The weight-`w` multiplication-by-`s` map on `ℙ² × (ℙ²)ˇ` over a field `k`:
`(H⁰(O(a-1)) ⊗ H²(O(-m-1)))_w → (H⁰(O(a)) ⊗ H²(O(-m)))_w`. -/
noncomputable def flagIncidenceMap (k : Type) [Field k] (a m : ℕ) (w : ℕ × ℕ × ℕ) :
    (weightBasis (a - 1) (m + 1) w → k) →ₗ[k] (weightBasis a m w → k) :=
  Matrix.toLin' (fun (t : weightBasis a m w) (s : weightBasis (a - 1) (m + 1) w) =>
    (incidenceEntry s.1 t.1 : k))

/-- Weight-`w` space of `H¹(SL_3/B_k, O(a, -m))` from the Koszul long exact sequence. -/
abbrev FlagH1 (k : Type) [Field k] (a m : ℕ) (w : ℕ × ℕ × ℕ) : Type :=
  LinearMap.ker (flagIncidenceMap k a m w)

/-- Weight-`w` space of `H²(SL_3/B_k, O(a, -m))` from the Koszul long exact sequence. -/
abbrev FlagH2 (k : Type) [Field k] (a m : ℕ) (w : ℕ × ℕ × ℕ) : Type :=
  (weightBasis a m w → k) ⧸ LinearMap.range (flagIncidenceMap k a m w)

/-- Main theorem resolving MO-432662:
1. For any bounded integral cochain complex `C•`, `dim_k H^i(C• ⊗_ℤ k)` depends only on
   `ringChar k`, not on the choice of field of that characteristic.
2. Its Euler characteristic `∑ (-1)^i dim_k H^i(C• ⊗_ℤ k)` is independent of `k`.
3. Cohomology dimensions are upper semicontinuous (`dim_ℚ H^i ≤ dim_k H^i`) and agree with
   characteristic `0` for all sufficiently large primes.
4. On `SL_3/B`, all weight-space dimensions of `H¹(O(a, -m))` and `H²(O(a, -m))` depend
   only on `ringChar k`.
5. For `O(2, -4)` on `SL_3/B` at weight `(2, 2, 2)`, both `H¹` and `H²` jump from `0` to `1`
   precisely in characteristic `2` (Mumford's phenomenon).
6. For `O(3, -5)` on `SL_3/B` at weight `(2, 3, 3)`, both `H¹` and `H²` jump from `0` to `1`
   precisely in characteristic `3`. -/
theorem main :
    (∀ (C : IntegralCochainComplex) (k₁ k₂ : Type) [Field k₁] [Field k₂],
      ringChar k₁ = ringChar k₂ →
      ∀ i, Module.finrank k₁ (Cohomology k₁ C i) = Module.finrank k₂ (Cohomology k₂ C i)) ∧
    (∀ (C : IntegralCochainComplex) (k : Type) [Field k],
      ∑ i ∈ Finset.range (C.bound + 1),
        (-1 : ℤ) ^ i * (Module.finrank k (Cohomology k C i) : ℤ) =
      ∑ i ∈ Finset.range (C.bound + 1),
        (-1 : ℤ) ^ i * (C.rank i : ℤ)) ∧
    (∀ (C : IntegralCochainComplex),
      (∀ (k : Type) [Field k] (i : ℕ),
        Module.finrank ℚ (Cohomology ℚ C i) ≤ Module.finrank k (Cohomology k C i)) ∧
      ∃ N : ℕ, ∀ (k : Type) [Field k], ringChar k = 0 ∨ N < ringChar k →
        ∀ i, Module.finrank k (Cohomology k C i) = Module.finrank ℚ (Cohomology ℚ C i)) ∧
    (∀ (a m : ℕ) (w : ℕ × ℕ × ℕ) (k₁ k₂ : Type) [Field k₁] [Field k₂],
      ringChar k₁ = ringChar k₂ →
      Module.finrank k₁ (FlagH1 k₁ a m w) = Module.finrank k₂ (FlagH1 k₂ a m w) ∧
      Module.finrank k₁ (FlagH2 k₁ a m w) = Module.finrank k₂ (FlagH2 k₂ a m w)) ∧
    (∀ (k : Type) [Field k],
      (ringChar k = 2 →
        Module.finrank k (FlagH1 k 2 4 (2, 2, 2)) = 1 ∧
        Module.finrank k (FlagH2 k 2 4 (2, 2, 2)) = 1) ∧
      (ringChar k ≠ 2 →
        Module.finrank k (FlagH1 k 2 4 (2, 2, 2)) = 0 ∧
        Module.finrank k (FlagH2 k 2 4 (2, 2, 2)) = 0)) ∧
    (∀ (k : Type) [Field k],
      (ringChar k = 3 →
        Module.finrank k (FlagH1 k 3 5 (2, 3, 3)) = 1 ∧
        Module.finrank k (FlagH2 k 3 5 (2, 3, 3)) = 1) ∧
      (ringChar k ≠ 3 →
        Module.finrank k (FlagH1 k 3 5 (2, 3, 3)) = 0 ∧
        Module.finrank k (FlagH2 k 3 5 (2, 3, 3)) = 0)) := by
  sorry

end OMA.S_mo_432662
