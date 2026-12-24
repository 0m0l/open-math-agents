import Mathlib

/-!
# System of quadratic inequations

Source: https://mathoverflow.net/questions/477815

Given variables `x₁, ..., xₙ > 0` and fixed parameters `a₁, ..., aₙ > 0`, define quantities
`s₁, ..., sₙ` where each `sᵢ` has one of three forms (with `j, k ≠ i`, possibly `j = k`):
- `sᵢ = aᵢ (xᵢ - xⱼ xₖ)`
- `sᵢ = aᵢ (xᵢ - xⱼ)`
- `sᵢ = aᵢ (xᵢ² - xⱼ)`

For each `i`, we require the linear inequality
`(∑_{xᵢ appears negatively in sₘ} cᵢₘ sₘ) > cᵢᵢ sᵢ`,
where `sₘ` (resp. `sᵢ`) is multiplied by `2` if `xᵢ²` appears in it and `1` if `xᵢ` appears once,
together with `sᵢ > 0` for all `i`.

Assume the directed dependency graph with edges `i → j` (and `i → k` for the first type) is
strongly connected, and the linear inequalities on `s₁, ..., sₙ > 0` have a solution in isolation.
Does there always exist a choice of `x₁, ..., xₙ > 0` satisfying all inequalities?
-/

namespace OMA.S_mo_477815

/-- The equation type defining `sᵢ` for an index `i : Fin n`, where `j, k ≠ i` and `j = k`
is allowed in the product case. -/
inductive EqType (n : ℕ) (i : Fin n) where
  /-- `sᵢ = aᵢ (xᵢ - xⱼ xₖ)` with `j ≠ i` and `k ≠ i`. -/
  | prod (j k : Fin n) (hj : j ≠ i) (hk : k ≠ i)
  /-- `sᵢ = aᵢ (xᵢ - xⱼ)` with `j ≠ i`. -/
  | lin (j : Fin n) (hj : j ≠ i)
  /-- `sᵢ = aᵢ (xᵢ² - xⱼ)` with `j ≠ i`. -/
  | sq (j : Fin n) (hj : j ≠ i)

/-- The quantity `sᵢ` evaluated at parameters `a` and variables `x`. -/
def evalS {n : ℕ} (a : Fin n → ℝ) (eqs : ∀ i, EqType n i) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  match eqs i with
  | .prod j k _ _ => a i * (x i - x j * x k)
  | .lin j _      => a i * (x i - x j)
  | .sq j _       => a i * ((x i) ^ 2 - x j)

/-- Coefficient of `sₘ` on the left-hand side of the inequality for `i`:
`2` if `xᵢ²` appears negatively in `sₘ` (i.e. `.prod i i`), `1` if `xᵢ` appears negatively
with exponent `1`, and `0` otherwise. -/
def negCoeff {n : ℕ} {m : Fin n} (eq : EqType n m) (i : Fin n) : ℝ :=
  match eq with
  | .prod j k _ _ => (if j = i then 1 else 0) + (if k = i then 1 else 0)
  | .lin j _      => if j = i then 1 else 0
  | .sq j _       => if j = i then 1 else 0

/-- Coefficient of `sᵢ` on the right-hand side of the inequality for `i`:
`2` if `xᵢ²` appears in `sᵢ` (i.e. `.sq`), and `1` otherwise. -/
def posCoeff {n : ℕ} {i : Fin n} (eq : EqType n i) : ℝ :=
  match eq with
  | .prod _ _ _ _ => 1
  | .lin _ _      => 1
  | .sq _ _       => 2

/-- The system of linear inequalities on `s₁, ..., sₙ`, including `sᵢ > 0` for all `i`. -/
def SatisfiesIneqs {n : ℕ} (eqs : ∀ i, EqType n i) (s : Fin n → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧
  ∀ i, (∑ m : Fin n, negCoeff (eqs m) i * s m) > posCoeff (eqs i) * s i

/-- Directed edge `i → v` in the dependency graph of the system. -/
def DepEdge {n : ℕ} (eqs : ∀ i, EqType n i) (i v : Fin n) : Prop :=
  match eqs i with
  | .prod j k _ _ => v = j ∨ v = k
  | .lin j _      => v = j
  | .sq j _       => v = j

/-- The dependency graph is strongly connected. -/
def IsStronglyConnected {n : ℕ} (eqs : ∀ i, EqType n i) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (DepEdge eqs) u v

theorem main :
    ∀ (n : ℕ) (a : Fin n → ℝ) (eqs : ∀ i, EqType n i),
      (∀ i, 0 < a i) →
      IsStronglyConnected eqs →
      (∃ s : Fin n → ℝ, SatisfiesIneqs eqs s) →
      ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ SatisfiesIneqs eqs (evalS a eqs x) := by
  sorry

end OMA.S_mo_477815
