import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Limit of the Casselman-Shalika Formula and Demazure-Lusztig Degeneration (`q → ∞`)

Formalizes the algebraic, analytic, and representation-theoretic structure of the
`q → ∞` (`t = q⁻¹ → 0`) limit of the Casselman-Shalika spherical Whittaker formula
for `GL_n(F)` (MathOverflow 380244).

For any rank parameter `n : ℕ`, weight `lam : Fin n → ℕ`, Satake parameters
`z : Fin n → ℚ`, and deformation parameter `t : ℚ` (representing `q⁻¹`), we define
from first principles:
- the Weyl denominator `weylDenom`, the Weyl alternant `weylAlternant`, and the Schur
  function `schurVal` via the Weyl character ratio;
- the Casselman-Shalika deformed denominator `csDeformedDenom` and spherical Whittaker
  function `whittakerCS`;
- the Macdonald / Hall-Littlewood intertwining sum `macdonaldSum`;
- the Demazure-Lusztig Iwahori-Hecke operators `demazureLusztig` (`T_i^{(t)}`) and the
  classical 0-Hecke Demazure operators `demazureOp` (`π_i`) acting on functions of
  distinct Satake parameters.

The main theorem establishes:
1. **Weyl / Intertwining Identity**: On nonzero distinct `z`, `schurVal` equals the
   `t = 0` intertwining sum `macdonaldSum 0 lam z`, and is `S_n`-symmetric.
2. **Unified `t = q⁻¹ → 0` Limit**: Both the Casselman-Shalika Whittaker function
   `whittakerCS` and the Macdonald spherical sum `macdonaldSum` specialize at `t = 0`
   to `schurVal`, `macdonaldSum` is `S_n`-symmetric for all `t`, and `whittakerCS`
   converges quantitatively to `schurVal` as `q → ∞` (`|whittakerCS (1/q) lam z - schurVal lam z| < ε`).
3. **Representation-Theoretic Mechanism (Iwahori-Hecke to 0-Hecke Degeneration)**:
   The Demazure-Lusztig operators `T_i^{(t)}` satisfy the quadratic Hecke relation
   `(T_i^{(t)} - 1)(T_i^{(t)} + t) = 0`, far commutativity, and the braid relation
   `T_i^{(t)} T_{i+1}^{(t)} T_i^{(t)} = T_{i+1}^{(t)} T_i^{(t)} T_{i+1}^{(t)}`, fix all
   `S_n`-symmetric functions, and degenerate at `t = 0` to the idempotent 0-Hecke
   Demazure operators `π_i` (which satisfy `π_i² = π_i`, the braid relation, and fix
   symmetric functions).
-/

namespace OMA.S_mo_380244

/-- Positive root pairs `(i, j)` with `i < j` in type `A_{n-1}`. -/
def posRoots (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- Weyl denominator (Vandermonde product) `∏_{i < j} (z_i - z_j)`. -/
def weylDenom {n : ℕ} (z : Fin n → ℚ) : ℚ :=
  ∏ p ∈ posRoots n, (z p.1 - z p.2)

/-- Staircase weight `ρ = (n - 1, n - 2, ..., 0)`. -/
def rhoWeight (n : ℕ) (i : Fin n) : ℕ :=
  n - 1 - i.1

/-- Sign of a permutation as a rational number (`±1`). -/
def permSignQ {n : ℕ} (w : Equiv.Perm (Fin n)) : ℚ :=
  ((Equiv.Perm.sign w : ℤ) : ℚ)

/-- Weyl alternant `∑_{w ∈ S_n} sgn(w) ∏_i z_{w(i)}^{lam_i + ρ_i}`. -/
def weylAlternant {n : ℕ} (lam : Fin n → ℕ) (z : Fin n → ℚ) : ℚ :=
  ∑ w : Equiv.Perm (Fin n), permSignQ w * ∏ i : Fin n, z (w i) ^ (lam i + rhoWeight n i)

/-- Schur polynomial value `s_lam(z) = a_{lam + ρ}(z) / Δ(z)` via the Weyl character ratio. -/
def schurVal {n : ℕ} (lam : Fin n → ℕ) (z : Fin n → ℚ) : ℚ :=
  weylAlternant lam z / weylDenom z

/-- Casselman-Shalika deformed Weyl denominator `∏_{i < j} (1 - t · z_i / z_j)`. -/
def csDeformedDenom {n : ℕ} (t : ℚ) (z : Fin n → ℚ) : ℚ :=
  ∏ p ∈ posRoots n, (1 - t * (z p.1 / z p.2))

/-- Casselman-Shalika spherical Whittaker function `W_t(lam; z) = D_t(z) · s_lam(z)`
with `t = q⁻¹`. -/
def whittakerCS {n : ℕ} (t : ℚ) (lam : Fin n → ℕ) (z : Fin n → ℚ) : ℚ :=
  csDeformedDenom t z * schurVal lam z

/-- Macdonald / Hall-Littlewood intertwining sum
`∑_{w ∈ S_n} (∏_i z_{w(i)}^{lam_i}) ∏_{i < j} (1 - t · z_{w(j)} / z_{w(i)}) / (1 - z_{w(j)} / z_{w(i)})`. -/
def macdonaldSum {n : ℕ} (t : ℚ) (lam : Fin n → ℕ) (z : Fin n → ℚ) : ℚ :=
  ∑ w : Equiv.Perm (Fin n),
    (∏ i : Fin n, z (w i) ^ lam i) *
      ∏ p ∈ posRoots n,
        (1 - t * (z (w p.2) / z (w p.1))) / (1 - z (w p.2) / z (w p.1))

/-- Adjacent transposition `s_i = (i, i + 1)` in `S_n` for `i + 1 < n`. -/
def adjSwap {n : ℕ} (i : ℕ) (hi : i + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩

/-- Demazure-Lusztig Iwahori-Hecke operator `T_i^{(t)}` acting on functions `f : (Fin n → ℚ) → ℚ`:
`(T_i^{(t)} f)(z) = ((z_i - t z_{i+1}) f(z ∘ s_i) - (1 - t) z_{i+1} f(z)) / (z_i - z_{i+1})`. -/
def demazureLusztig {n : ℕ} (t : ℚ) (i : ℕ) (hi : i + 1 < n)
    (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) : ℚ :=
  let zi := z ⟨i, Nat.lt_of_succ_lt hi⟩
  let zj := z ⟨i + 1, hi⟩
  ((zi - t * zj) * f (z ∘ adjSwap i hi) - (1 - t) * zj * f z) / (zi - zj)

/-- Classical 0-Hecke Demazure operator `π_i`:
`(π_i f)(z) = (z_i f(z) - z_{i+1} f(z ∘ s_i)) / (z_i - z_{i+1})`. -/
def demazureOp {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) : ℚ :=
  let zi := z ⟨i, Nat.lt_of_succ_lt hi⟩
  let zj := z ⟨i + 1, hi⟩
  (zi * f z - zj * f (z ∘ adjSwap i hi)) / (zi - zj)

/-- Main theorem: Casselman-Shalika `q → ∞` limit, Macdonald intertwining unification,
and Iwahori-Hecke Demazure-Lusztig degeneration to 0-Hecke Demazure operators. -/
theorem main :
    -- Part 1: Casselman-Shalika, Macdonald intertwining sum, and quantitative q → ∞ limit
    (∀ (n : ℕ) (lam : Fin n → ℕ) (z : Fin n → ℚ),
      Function.Injective z → (∀ i, z i ≠ 0) →
      -- (1a) Exact specialization at t = 0 (q → ∞)
      whittakerCS 0 lam z = schurVal lam z ∧
      macdonaldSum 0 lam z = schurVal lam z ∧
      -- (1b) S_n-symmetry of Schur polynomial and Macdonald intertwining sum
      (∀ σ : Equiv.Perm (Fin n),
        schurVal lam (z ∘ σ) = schurVal lam z ∧
        ∀ t : ℚ, macdonaldSum t lam (z ∘ σ) = macdonaldSum t lam z) ∧
      -- (1c) Quantitative q → ∞ convergence of the Casselman-Shalika Whittaker function
      (∀ ε : ℚ, 0 < ε → ∃ Q₀ : ℕ, 0 < Q₀ ∧
        ∀ q : ℕ, Q₀ ≤ q → |whittakerCS (1 / (q : ℚ)) lam z - schurVal lam z| < ε)) ∧
    -- Part 2: Iwahori-Hecke Demazure-Lusztig representation and t = 0 degeneration to 0-Hecke
    (∀ (n : ℕ) (t : ℚ) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ),
      Function.Injective z →
      -- (2a) Quadratic Hecke relation (T_i^{(t)} - 1)(T_i^{(t)} + t) = 0
      (∀ (i : ℕ) (hi : i + 1 < n),
        demazureLusztig t i hi (demazureLusztig t i hi f) z =
          (1 - t) * demazureLusztig t i hi f z + t * f z) ∧
      -- (2b) Far commutativity for |i - j| ≥ 2
      (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i + 1 < j →
        demazureLusztig t i hi (demazureLusztig t j hj f) z =
          demazureLusztig t j hj (demazureLusztig t i hi f) z) ∧
      -- (2c) Braid relation T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}
      (∀ (i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n),
        demazureLusztig t i h1 (demazureLusztig t (i + 1) h2 (demazureLusztig t i h1 f)) z =
          demazureLusztig t (i + 1) h2 (demazureLusztig t i h1 (demazureLusztig t (i + 1) h2 f)) z) ∧
      -- (2d) Degeneration at t = 0 to the 0-Hecke Demazure operator π_i
      (∀ (i : ℕ) (hi : i + 1 < n),
        demazureLusztig 0 i hi f z = demazureOp i hi (fun w => f (w ∘ adjSwap i hi)) z ∧
        demazureOp i hi (demazureOp i hi f) z = demazureOp i hi f z) ∧
      (∀ (i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n),
        demazureOp i h1 (demazureOp (i + 1) h2 (demazureOp i h1 f)) z =
          demazureOp (i + 1) h2 (demazureOp i h1 (demazureOp (i + 1) h2 f)) z) ∧
      -- (2e) Both T_i^{(t)} and π_i fix all S_n-symmetric functions
      ((∀ σ : Equiv.Perm (Fin n), ∀ w, f (w ∘ σ) = f w) →
        ∀ (i : ℕ) (hi : i + 1 < n),
          demazureLusztig t i hi f z = f z ∧ demazureOp i hi f z = f z)) := by
  sorry

end OMA.S_mo_380244
