import Mathlib.Algebra.Order.Field.Rat

/-!
# Artin Approximation for Analytic Functions over Valued Fields

Formalizes the analytic implicit function and Artin approximation theorem over an
arbitrary valued (normed) field `(K, val)` (covering both archimedean and
non-archimedean norms, in particular any valued field of characteristic zero):

1. Closure of convergent (analytic) formal power series under addition and Cauchy product.
2. Formal existence and uniqueness of the solution `y ∈ x K[[x]]` to `F(x, y) = 0`
   whenever `F(0, 0) = 0` and `∂_y F(0, 0) ≠ 0`.
3. Artin analytic approximation: when `F(x, y)` is bivariate analytic, the solution `y`
   is itself analytic (via the Cauchy majorant method) and agrees modulo `x^c` with
   every formal approximate solution `y_0 ∈ x K[[x]]` solving `F(x, y_0) ≡ 0 (mod x^c)`.
4. Ultrametric sharpening: over any non-archimedean valued field, if `|F_{i,j}| ≤ R^{i+j}`
   (`R ≥ 1`) and `|F_{0,1}| = 1`, then the solution satisfies `|y_n| ≤ R^{3n - 2}` for all `n ≥ 1`.
-/

namespace OMA.S_mo_41918

/-- A rational-valued multiplicative norm on a field `K` (subadditive; covers both
archimedean and non-archimedean valuations). -/
structure ValuedFieldNorm (K : Type) [Field K] where
  val : K → ℚ
  val_nonneg : ∀ a : K, 0 ≤ val a
  val_zero : val 0 = 0
  val_one : val 1 = 1
  val_mul : ∀ a b : K, val (a * b) = val a * val b
  val_add_le : ∀ a b : K, val (a + b) ≤ val a + val b

/-- Univariate formal power series `∑_{n ≥ 0} f(n) x^n` over `K`. -/
abbrev FPS (K : Type) := ℕ → K

/-- Bivariate formal power series `∑_{i, j ≥ 0} F(i, j) x^i y^j` over `K`. -/
abbrev FPS2 (K : Type) := ℕ → ℕ → K

/-- Finite sum `∑_{k = 0}^{n - 1} h(k)` in an additive monoid. -/
def finSum {α : Type} [Zero α] [Add α] (h : ℕ → α) : ℕ → α
  | 0 => 0
  | n + 1 => finSum h n + h n

/-- Addition of univariate formal power series. -/
def fpsAdd {K : Type} [Add K] (f g : FPS K) : FPS K :=
  fun n => f n + g n

/-- Multiplicative identity `1` in `K[[x]]`. -/
def fpsOne {K : Type} [Zero K] [One K] : FPS K :=
  fun n => if n = 0 then 1 else 0

/-- Cauchy product of univariate formal power series. -/
def fpsMul {K : Type} [Zero K] [Add K] [Mul K] (f g : FPS K) : FPS K :=
  fun n => finSum (fun i => f i * g (n - i)) (n + 1)

/-- Natural-number powers `f^j` in `K[[x]]`. -/
def fpsPow {K : Type} [Zero K] [One K] [Add K] [Mul K] (f : FPS K) : ℕ → FPS K
  | 0 => fpsOne
  | j + 1 => fpsMul (fpsPow f j) f

/-- Composition `F(x, y(x))` for a bivariate series `F` and a series `y` with `y(0) = 0`. -/
def evalFPS2 {K : Type} [Zero K] [One K] [Add K] [Mul K] (F : FPS2 K) (y : FPS K) : FPS K :=
  fun n => finSum (fun i => finSum (fun j => F i j * fpsPow y j (n - i)) (n - i + 1)) (n + 1)

/-- Congruence `f ≡ g (mod x^c)` of formal power series. -/
def fpsCong {K : Type} (c : ℕ) (f g : FPS K) : Prop :=
  ∀ n : ℕ, n < c → f n = g n

/-- Cauchy-Hadamard analyticity (geometric coefficient growth) of a univariate series. -/
def IsAnalytic {K : Type} [Field K] (N : ValuedFieldNorm K) (f : FPS K) : Prop :=
  ∃ C R : ℚ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ n : ℕ, N.val (f n) ≤ C * R ^ n

/-- Bivariate analyticity (geometric coefficient growth in total degree `i + j`). -/
def IsAnalytic2 {K : Type} [Field K] (N : ValuedFieldNorm K) (F : FPS2 K) : Prop :=
  ∃ M R : ℚ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ i j : ℕ, N.val (F i j) ≤ M * R ^ (i + j)

/-- **Main Theorem (Artin analytic approximation over arbitrary valued fields)**:
Over any field `K` equipped with a multiplicative norm `N`:
1. Analytic univariate series are closed under addition and Cauchy product.
2. Any formal equation `F(x, y) = 0` with `F(0, 0) = 0` and `F(0, 1) ≠ 0` has a
   unique formal power series solution `y ∈ x K[[x]]`.
3. If `F` is bivariate analytic with `F(0, 0) = 0` and `F(0, 1) ≠ 0`, then there is
   an analytic solution `y ∈ x K{x}` which agrees modulo `x^c` with every formal
   approximate solution `y0 ∈ x K[[x]]` solving `F(x, y0) ≡ 0 (mod x^c)`.
4. If `N` is ultrametric, `1 ≤ R`, `|F_{i,j}| ≤ R^{i+j}`, `F(0, 0) = 0`, and
   `|F(0, 1)| = 1`, then any formal solution `y ∈ x K[[x]]` satisfies
   `|y(n)| ≤ R^{3n - 2}` for every `n ≥ 1`. -/
theorem main :
    (∀ (K : Type) [Field K] (N : ValuedFieldNorm K) (f g : FPS K),
      IsAnalytic N f → IsAnalytic N g →
      IsAnalytic N (fpsAdd f g) ∧ IsAnalytic N (fpsMul f g)) ∧
    (∀ (K : Type) [Field K] (F : FPS2 K),
      F 0 0 = 0 → F 0 1 ≠ 0 →
      ∃ y : FPS K,
        y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
        ∀ z : FPS K, z 0 = 0 → (∀ n : ℕ, evalFPS2 F z n = 0) → z = y) ∧
    (∀ (K : Type) [Field K] (N : ValuedFieldNorm K) (F : FPS2 K),
      IsAnalytic2 N F → F 0 0 = 0 → F 0 1 ≠ 0 →
      ∃ y : FPS K,
        IsAnalytic N y ∧ y 0 = 0 ∧ (∀ n : ℕ, evalFPS2 F y n = 0) ∧
        ∀ (c : ℕ) (y0 : FPS K),
          y0 0 = 0 → (∀ n : ℕ, n < c → evalFPS2 F y0 n = 0) → fpsCong c y y0) ∧
    (∀ (K : Type) [Field K] (N : ValuedFieldNorm K) (F : FPS2 K) (R : ℚ),
      (∀ a b : K, N.val (a + b) ≤ max (N.val a) (N.val b)) →
      1 ≤ R →
      (∀ i j : ℕ, N.val (F i j) ≤ R ^ (i + j)) →
      F 0 0 = 0 → N.val (F 0 1) = 1 →
      ∀ y : FPS K, y 0 = 0 → (∀ n : ℕ, evalFPS2 F y n = 0) →
      ∀ n : ℕ, 1 ≤ n → N.val (y n) ≤ R ^ (3 * n - 2)) := by
  sorry

end OMA.S_mo_41918
