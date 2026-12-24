import Mathlib

/-!
# A strong form of implicit function theorem (degenerate derivative)

Source: https://mathoverflow.net/questions/169260 (Dmitry Kerner, June 2014),
presenting the main results of G. Belitskii and D. Kerner,
"A strong version of implicit function theorem", arXiv:1311.0088
(Eur. J. Math. 2 (2016), 418–443).

Consider a system of equations `F(x, y) = 0` whose partial derivative `F'_y(0, 0)` is
degenerate. Writing the equation in the form `L(y) H(y) = L(v)` over filtered (not
necessarily abelian) groups `V, W` with a homomorphism `L : V →* W` and a descending
normal filtration `F = {V_j}_{j ≥ 0}` satisfying `[V_0, V_j] ≤ V_{j+1}` (where `V_0`
corresponds to `V_1` in the 1-indexed notation of arXiv:1311.0088), the post announces
a necessary and sufficient condition for the existence of a "good" (order-by-order, and
in the complete case exact) solution, holding in particular for modules over an arbitrary
commutative associative ring (not necessarily over a field).

The post highlights the concrete benchmark equation
`H(x, y) + y₁ x₁^m + y₂ x₂^m + p(x) = 0`,
where `H(x, y)` is at least quadratic in `y = (y₁, y₂)` and `p(x)` has Taylor order at
least `2m + 1`: Tougeron's condition `p(x) ∈ I_max(F'_y(x, 0))^2 = (x₁^m, x₂^m)^2` fails
in general (for `m ≥ 3`), yet the strong implicit function theorem guarantees a formal
solution over `R[[x₁, x₂]]` for any commutative ring `R` (in particular `ℤ[[x₁, x₂]]`).

## Main results formalized in `theorem main`

1. **Belitskii–Kerner Strong Implicit Function Theorem** (arXiv:1311.0088, Theorem 3.1):
   For arbitrary groups `V, W`, homomorphism `L : V →* W`, normal filtration `F` on `V`,
   and map `H : V → W`:
   - If `F` is separated and `H` is higher-order (`IsHigherOrder L F H`), there exists a
     quasi-good order-by-order solution `y : ℕ → V → V`.
   - If `L` admits a filtration-preserving homomorphism section (`HasFilteredSection L F`)
     and `IsHigherOrder L F H`, there exists a good order-by-order solution.
   - Conversely, if `H 1 = 1`, `H` is filtration-compatible (`IsCompatible L F H`), and a
     good order-by-order solution exists, then `IsHigherOrder L F H`.
   - If `V` is complete with respect to `F` (`IsFilteredComplete F`), the image filtration
     `L(F)` is separated (`IsImageSeparated L F`), and `IsHigherOrder L F H`, then there
     exists a quasi-good exact solution `y : V → V` of `L(y v) * H(y v) = L v` on `F.val 0`
     (and a good exact solution whenever `HasFilteredSection L F`).
2. **Solvability over `R[[x₁, x₂]]` (including `ℤ[[x₁, x₂]]`)**:
   For every commutative ring `R`, `m : ℕ`, `H ∈ R[[x₁, x₂, y₁, y₂]]` at least quadratic in
   `(y₁, y₂)`, and `p ∈ R[[x₁, x₂]]` of order at least `2m + 1`, there exist
   `y₁, y₂ ∈ R[[x₁, x₂]]` of order at least `m + 1` solving
   `H(x₁, x₂, y₁, y₂) + y₁ x₁^m + y₂ x₂^m + p(x₁, x₂) = 0`.
3. **Strictness beyond Tougeron's condition**:
   For every nontrivial commutative ring `R` and every `m ≥ 3`, there exists
   `p ∈ R[[x₁, x₂]]` of order at least `2m + 1` not lying in `(x₁^m, x₂^m)^2`.
-/

namespace OMA.S_mo_169260

open Filter

/-- A descending filtration `F 0 ≥ F 1 ≥ F 2 ≥ ...` of a group `V` by normal subgroups
satisfying the commutator condition `[F 0, F j] ≤ F (j + 1)` (corresponding to
`V_1 ≥ V_2 ≥ ...` with `[V_1, V_j] ≤ V_{j+1}` in arXiv:1311.0088, Section 2.1). -/
structure NormalFiltration (V : Type) [Group V] where
  /-- The `j`-th subgroup of the descending filtration (`val 0` is `V_1`). -/
  val : ℕ → Subgroup V
  /-- The filtration is descending. -/
  antitone : ∀ j, val (j + 1) ≤ val j
  /-- Every subgroup in the filtration is normal in `V`. -/
  normal : ∀ j, (val j).Normal
  /-- Commutator condition `[F 0, F j] ≤ F (j + 1)`. -/
  comm_le : ∀ j, ∀ a ∈ val 0, ∀ b ∈ val j, a * b * a⁻¹ * b⁻¹ ∈ val (j + 1)

/-- The higher-order condition on `H : V → W` with respect to `L : V →* W` and `F`:
`H 1 = 1` and `(H y)⁻¹ * H (y * d) ∈ L(F (j + 1))` for all `y ∈ F 0`, `j : ℕ`, `d ∈ F j`. -/
def IsHigherOrder {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) : Prop :=
  H 1 = 1 ∧
  ∀ y ∈ F.val 0, ∀ j : ℕ, ∀ d ∈ F.val j,
    (H y)⁻¹ * H (y * d) ∈ Subgroup.map L (F.val (j + 1))

/-- Filtration compatibility of `H : V → W` (hypothesis of Theorem 3.1(2) in arXiv:1311.0088):
there exists `N : ℕ → ℕ` with `N j → ∞` such that `(H y)⁻¹ * H (y * d) ∈ L(F (N j))`
for all `y ∈ F 0`, `j : ℕ`, `d ∈ F j`. -/
def IsCompatible {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) : Prop :=
  ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
    ∀ y ∈ F.val 0, ∀ j : ℕ, ∀ d ∈ F.val j,
      (H y)⁻¹ * H (y * d) ∈ Subgroup.map L (F.val (N j))

/-- Existence of a filtration-preserving homomorphism right inverse `T : L(V) →* V` to `L`:
`L (T w) = w` for all `w ∈ L(V)` and `T(L(F j)) ≤ F j` for all `j`. -/
def HasFilteredSection {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) : Prop :=
  ∃ T : L.range →* V,
    (∀ w : L.range, L (T w) = w.1) ∧
    ∀ j (w : L.range), w.1 ∈ Subgroup.map L (F.val j) → T w ∈ F.val j

/-- Separatedness (faithfulness) of the filtration `F`: `⋂ j, F j = {1}`. -/
def IsSeparated {V : Type} [Group V] (F : NormalFiltration V) : Prop :=
  ∀ x : V, (∀ j, x ∈ F.val j) → x = 1

/-- Separatedness of the image filtration `L(F)` in `W`: `⋂ j, L(F j) = {1}`. -/
def IsImageSeparated {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) : Prop :=
  ∀ w : W, (∀ j, w ∈ Subgroup.map L (F.val j)) → w = 1

/-- Completeness of `V` with respect to the filtration `F`: `F` is separated and every
Cauchy sequence `s : ℕ → V` (`s (n + 1) * (s n)⁻¹ ∈ F n`) converges in the Krull topology. -/
def IsFilteredComplete {V : Type} [Group V] (F : NormalFiltration V) : Prop :=
  IsSeparated F ∧
  ∀ s : ℕ → V, (∀ n, s (n + 1) * (s n)⁻¹ ∈ F.val n) →
    ∃ x : V, ∀ k, ∃ N, ∀ n ≥ N, x * (s n)⁻¹ ∈ F.val k

/-- A quasi-good order-by-order solution `y : ℕ → V → V` of `L(y) H(y) = L(v)` on `F 0`. -/
def IsQuasiGoodOBOSolution {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) (y : ℕ → V → V) : Prop :=
  (∀ n, ∀ v ∈ F.val 0, y n v ∈ F.val 0) ∧
  (∀ n, y n 1 = 1) ∧
  (∀ n, ∀ v ∈ F.val 0, y (n + 1) v * (y n v)⁻¹ ∈ F.val n) ∧
  (∀ n, ∀ v ∈ F.val 0, L (y n v) * H (y n v) * (L v)⁻¹ ∈ Subgroup.map L (F.val n)) ∧
  (∀ n j, ∀ v ∈ F.val j, y n v * v⁻¹ ∈ F.val (j + 1))

/-- A good order-by-order solution `y : ℕ → V → V` of `L(y) H(y) = L(v)` on `F 0`. -/
def IsGoodOBOSolution {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) (y : ℕ → V → V) : Prop :=
  (∀ n, ∀ v ∈ F.val 0, y n v ∈ F.val 0) ∧
  (∀ n, y n 1 = 1) ∧
  (∀ n, ∀ v ∈ F.val 0, y (n + 1) v * (y n v)⁻¹ ∈ F.val n) ∧
  (∀ n, ∀ v ∈ F.val 0, L (y n v) * H (y n v) * (L v)⁻¹ ∈ Subgroup.map L (F.val n)) ∧
  (∀ n j, ∀ v ∈ F.val 0, ∀ d ∈ F.val j, y n (v * d) * d⁻¹ * (y n v)⁻¹ ∈ F.val (j + 1))

/-- A quasi-good exact solution `y : V → V` of `L(y v) H(y v) = L(v)` on `F 0`. -/
def IsQuasiGoodSolution {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) (y : V → V) : Prop :=
  (∀ v ∈ F.val 0, y v ∈ F.val 0) ∧
  y 1 = 1 ∧
  (∀ v ∈ F.val 0, L (y v) * H (y v) = L v) ∧
  (∀ j, ∀ v ∈ F.val j, y v * v⁻¹ ∈ F.val (j + 1))

/-- A good exact solution `y : V → V` of `L(y v) H(y v) = L(v)` on `F 0`. -/
def IsGoodSolution {V W : Type} [Group V] [Group W]
    (L : V →* W) (F : NormalFiltration V) (H : V → W) (y : V → V) : Prop :=
  (∀ v ∈ F.val 0, y v ∈ F.val 0) ∧
  y 1 = 1 ∧
  (∀ v ∈ F.val 0, L (y v) * H (y v) = L v) ∧
  (∀ j, ∀ v ∈ F.val 0, ∀ d ∈ F.val j, y (v * d) * d⁻¹ * (y v)⁻¹ ∈ F.val (j + 1))

/-- A formal power series `H ∈ R[[x₁, x₂, y₁, y₂]]` is at least quadratic in `(y₁, y₂)`
if every monomial with `y`-degree strictly less than `2` has zero coefficient. -/
def IsAtLeastQuadraticInY {R : Type} [CommRing R]
    (H : MvPowerSeries (Fin 2 ⊕ Fin 2) R) : Prop :=
  ∀ e : (Fin 2 ⊕ Fin 2) →₀ ℕ, e (Sum.inr 0) + e (Sum.inr 1) < 2 → H.coeff e = 0

theorem main :
    (∀ (V W : Type) [Group V] [Group W] (L : V →* W) (F : NormalFiltration V) (H : V → W),
      (IsSeparated F → IsHigherOrder L F H → ∃ y, IsQuasiGoodOBOSolution L F H y) ∧
      (HasFilteredSection L F → IsHigherOrder L F H → ∃ y, IsGoodOBOSolution L F H y) ∧
      (H 1 = 1 → IsCompatible L F H → (∃ y, IsGoodOBOSolution L F H y) →
        IsHigherOrder L F H) ∧
      (IsFilteredComplete F → IsImageSeparated L F → IsHigherOrder L F H →
        (∃ y, IsQuasiGoodSolution L F H y) ∧
        (HasFilteredSection L F → ∃ y, IsGoodSolution L F H y))) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ)
      (H : MvPowerSeries (Fin 2 ⊕ Fin 2) R) (p : MvPowerSeries (Fin 2) R),
      IsAtLeastQuadraticInY H →
      ((2 * m + 1 : ℕ) : ℕ∞) ≤ p.order →
      ∃ y : Fin 2 → MvPowerSeries (Fin 2) R,
        (∀ i : Fin 2, ((m + 1 : ℕ) : ℕ∞) ≤ (y i).order) ∧
        MvPowerSeries.subst (Sum.elim MvPowerSeries.X y) H +
          y 0 * (MvPowerSeries.X (0 : Fin 2)) ^ m +
          y 1 * (MvPowerSeries.X (1 : Fin 2)) ^ m + p = 0) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (m : ℕ),
      3 ≤ m →
      ∃ p : MvPowerSeries (Fin 2) R,
        ((2 * m + 1 : ℕ) : ℕ∞) ≤ p.order ∧
        p ∉ (Ideal.span {(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) ^ m,
          (MvPowerSeries.X (1 : Fin 2)) ^ m}) ^ 2) := by
  sorry

end OMA.S_mo_169260
