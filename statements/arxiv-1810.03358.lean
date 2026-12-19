import Mathlib

/-!
# Coercivity, collision-barrier confinement, and smooth descent convergence for OPLS protein energy

Source: https://arxiv.org/abs/1810.03358
Credit: @dr-jun

What is stated: Yakovlev, Anikin, Bolshakova, Gasnikov, Gornov, and Ermak (arXiv:1810.03358)
study local energy minimization of the OPLS all-atom macromolecular force field for large
protein structures (`N ~ 10^4` atoms) from biologically good collision-free starting points,
  `E_OPLS(x) = E_stretch(x) + E_bend(x) + E_torsion(x) + E_cul(x) + E_vdw(x)`,
where
  `E_stretch(x) = ∑_{b} K_b (‖x_{i_b} - x_{j_b}‖ - r_{0,b})²`,
  `E_cul(x) = C_cul ∑_{i < j} q_i q_j / r_{ij}`,
  `E_vdw(x) = 4 ∑_{i < j} √(ε_i ε_j) ((√(σ_i σ_j) / r_{ij})¹² - (√(σ_i σ_j) / r_{ij})⁶)`.

We formalize three analytical foundations establishing well-posedness and guaranteed descent
convergence of local OPLS energy optimization for proteins of arbitrary atom count `N`:
1. Pairwise nonbonded OPLS lower bound and strict collision barrier: for every Lennard–Jones
   well depth `ε > 0`, van der Waals diameter `σ > 0`, and Coulomb coefficient `α ∈ ℝ`, the
   pair potential `U(r) = 4 ε ((σ/r)¹² - (σ/r)⁶) + α / r` is uniformly bounded below on `(0, ∞)`
   and diverges as `r → 0⁺`, so every sublevel set `{r > 0 | U(r) ≤ E_cap}` stays uniformly
   bounded away from zero (`δ ≤ r`).
2. Macromolecular sublevel collision-free confinement for arbitrary `N`-atom proteins: for any
   `N`-atom OPLS protein model with positive Lennard–Jones parameters `ε_i, σ_i > 0`, arbitrary
   partial charges `q_i`, harmonic bond springs `K_b ≥ 0`, nonnegative angle energy `E_bend ≥ 0`,
   and bounded torsion energy `E_torsion`, the total OPLS energy is uniformly bounded below over
   all collision-free conformations `x : Fin N → ℝ³`, and every sublevel set `{E_OPLS(x) ≤ E_cap}`
   admits a uniform strict interatomic clearance `δ > 0` (`∀ i ≠ j, δ ≤ ‖x_i - x_j‖`).
3. Guaranteed `O(1/k)` stationary-point convergence of gradient descent on smooth energy landscapes:
   for any `L`-smooth function `E` (`L > 0`) on a finite-dimensional Euclidean space `ℝ^m` bounded
   below by `E_inf`, fixed-step gradient descent `x_{t+1} = x_t - L⁻¹ • ∇E(x_t)` achieves monotone
   energy decrease and `∃ t < k, ‖∇E(x_t)‖² ≤ 2 L (E(x₀) - E_inf) / k` for every `k ≥ 1`.
-/

namespace OMA.S_arxiv_1810_03358

open scoped BigOperators

noncomputable section

/-- Three-dimensional atomic coordinate space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Conformation of an `N`-atom protein structure in `(ℝ³)^N`. -/
abbrev Conformation (N : ℕ) := Fin N → R3

/-- Pairwise nonbonded OPLS interaction energy (Lennard–Jones 12–6 plus Coulomb) at distance `r`. -/
def nonbondedPairEnergy (ε σ α r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) + α / r

/-- A covalent bond term `K (r - r₀)²` between atoms `i` and `j`. -/
structure BondTerm (N : ℕ) where
  i : Fin N
  j : Fin N
  K : ℝ
  r₀ : ℝ

/-- Bond-stretching energy `E_stretch(x) = ∑_b K_b (‖x_{i_b} - x_{j_b}‖ - r_{0,b})²`. -/
def stretchEnergy {N : ℕ} (bonds : List (BondTerm N)) (x : Conformation N) : ℝ :=
  (bonds.map fun b => b.K * (‖x b.i - x b.j‖ - b.r₀) ^ 2).sum

/-- Total nonbonded OPLS energy `E_vdw(x) + E_cul(x)` summed over all unordered pairs `i < j`. -/
def nonbondedEnergy {N : ℕ} (ε σ q : Fin N → ℝ) (C_cul : ℝ) (x : Conformation N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    nonbondedPairEnergy
      (Real.sqrt (ε i * ε j))
      (Real.sqrt (σ i * σ j))
      (C_cul * q i * q j)
      ‖x i - x j‖

/-- Total OPLS macromolecular energy combining stretch, nonbonded (LJ + Coulomb), and auxiliary
angle-bending plus torsion terms. -/
def oplsEnergy {N : ℕ} (bonds : List (BondTerm N)) (ε σ q : Fin N → ℝ) (C_cul : ℝ)
    (auxEnergy : Conformation N → ℝ) (x : Conformation N) : ℝ :=
  stretchEnergy bonds x + nonbondedEnergy ε σ q C_cul x + auxEnergy x

/-- A protein conformation is collision-free if all distinct atoms have positive separation. -/
def IsCollisionFree {N : ℕ} (x : Conformation N) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < ‖x i - x j‖

/-- Standard Euclidean gradient `∇E(x) ∈ ℝ^m` represented via the Riesz dual of `fderiv`. -/
def gradRn {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ E x)

/-- Fixed-step gradient descent iteration `x_{t+1} = x_t - L⁻¹ • ∇E(x_t)`. -/
def gdStep {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, x₀ => x₀
  | t + 1, x₀ =>
      let xt := gdStep E L t x₀
      xt - L⁻¹ • gradRn E xt

theorem main :
    (∀ (ε σ α : ℝ), 0 < ε → 0 < σ →
      (∃ M : ℝ, ∀ r : ℝ, 0 < r → M ≤ nonbondedPairEnergy ε σ α r) ∧
      (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ r : ℝ, 0 < r → nonbondedPairEnergy ε σ α r ≤ E_cap → δ ≤ r)) ∧
    (∀ (N : ℕ) (bonds : List (BondTerm N)) (ε σ q : Fin N → ℝ) (C_cul : ℝ)
      (auxEnergy : Conformation N → ℝ) (M_aux : ℝ),
      (∀ b ∈ bonds, 0 ≤ b.K) →
      (∀ i, 0 < ε i) →
      (∀ i, 0 < σ i) →
      (∀ x, M_aux ≤ auxEnergy x) →
      (∃ E_min : ℝ, ∀ x : Conformation N, IsCollisionFree x →
        E_min ≤ oplsEnergy bonds ε σ q C_cul auxEnergy x) ∧
      (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ x : Conformation N, IsCollisionFree x →
          oplsEnergy bonds ε σ q C_cul auxEnergy x ≤ E_cap →
          ∀ i j : Fin N, i ≠ j → δ ≤ ‖x i - x j‖)) ∧
    (∀ (m : ℕ) (E : EuclideanSpace ℝ (Fin m) → ℝ) (L E_inf : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin m)),
      0 < L →
      Differentiable ℝ E →
      (∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖) →
      (∀ x, E_inf ≤ E x) →
      (∀ t : ℕ,
        E (gdStep E L (t + 1) x₀) ≤ E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ t < k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤ 2 * L * (E x₀ - E_inf) / (k : ℝ))) := by
  sorry

end

end OMA.S_arxiv_1810_03358
