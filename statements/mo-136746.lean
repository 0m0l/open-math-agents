import Mathlib

/-!
# Is a generic link diagram semi-adequate?

Source: https://mathoverflow.net/questions/136746

A link diagram shadow with `n` crossings is a connected 4-valent planar combinatorial map
(represented by its `4n` darts `Fin n × Fin 4`, cyclic vertex rotation `dartNext`, and
fixed-point-free edge involution `alpha` satisfying Euler's genus-0 formula `F = n + 2`).
Choosing over/under signs by flipping a fair coin at each crossing corresponds to a uniform
random assignment `σ : Fin n → Bool`.

Resolving every crossing according to its A-resolution (determined by `σ`) or its B-resolution
(determined by `fun v => !σ v`) produces a collection of state circles (equivalence classes of
darts under `resolveDart` and `alpha`). Crossing `v` forms a single-edge loop in the state graph
iff its two smoothed arcs (containing `(v, 0)` and `(v, 2)`) lie on the same state circle.
A link diagram `(G, σ)` is semi-adequate iff its all-A state or its all-B state has no
single-edge loops.

The statement `main` asserts that some positive fraction `c > 0` of coin-flip crossing
assignments remains semi-adequate along arbitrarily large 4-valent planar link shadows (strictly
weaker than a generic diagram being semi-adequate with probability tending to `1`, so refuting
`main` establishes that the probability vanishes uniformly over all 4-valent planar shadows as
`n → ∞`).
-/

namespace OMA.S_mo_136746

/-- Cyclic counterclockwise rotation of the 4 darts around each crossing. -/
def dartNext (n : ℕ) : Equiv.Perm (Fin n × Fin 4) where
  toFun d := (d.1, d.2 + 1)
  invFun d := (d.1, d.2 - 1)
  left_inv d := Prod.ext rfl (add_sub_cancel_right d.2 1)
  right_inv d := Prod.ext rfl (sub_add_cancel d.2 1)

/-- One-step face-boundary relation `d ↦ ρ⁻¹(α(d))`. -/
def faceRel {n : ℕ} (alpha : Equiv.Perm (Fin n × Fin 4)) (x y : Fin n × Fin 4) : Prop :=
  (dartNext n)⁻¹ (alpha x) = y

/-- Equivalence relation grouping darts into faces of the combinatorial map. -/
def faceSetoid {n : ℕ} (alpha : Equiv.Perm (Fin n × Fin 4)) : Setoid (Fin n × Fin 4) :=
  ⟨Relation.EqvGen (faceRel alpha), Relation.EqvGen.is_equivalence _⟩

/-- Number of faces of the 4-valent combinatorial map determined by `alpha`. -/
noncomputable def faceCount {n : ℕ} (alpha : Equiv.Perm (Fin n × Fin 4)) : ℕ :=
  Nat.card (Quotient (faceSetoid alpha))

/-- Adjacency relation on darts generating connected components of the map. -/
def connRel {n : ℕ} (alpha : Equiv.Perm (Fin n × Fin 4)) (x y : Fin n × Fin 4) : Prop :=
  dartNext n x = y ∨ alpha x = y

/-- Connectedness of the 4-valent combinatorial map determined by `alpha`. -/
def IsConnectedMap {n : ℕ} (alpha : Equiv.Perm (Fin n × Fin 4)) : Prop :=
  ∀ x y : Fin n × Fin 4, Relation.EqvGen (connRel alpha) x y

/-- A connected 4-valent planar link shadow with `n` crossings (genus-0 combinatorial map,
satisfying Euler's formula `V - E + F = n - 2n + F = 2`, i.e., `F = n + 2`). -/
structure PlanarLinkShadow (n : ℕ) where
  /-- Fixed-point-free involution pairing half-edges into the `2n` edges of the shadow. -/
  alpha : Equiv.Perm (Fin n × Fin 4)
  /-- `alpha` is an involution. -/
  alpha_involutive : Function.Involutive alpha
  /-- `alpha` has no fixed points. -/
  alpha_no_fixed : ∀ d : Fin n × Fin 4, alpha d ≠ d
  /-- The 4-valent graph is connected. -/
  connected : IsConnectedMap alpha
  /-- Euler's genus-0 condition `V - E + F = 2` (`F = n + 2`). -/
  planar : faceCount alpha = n + 2

/-- Internal pairing of the 4 darts at each crossing in the all-A state of crossing
assignment `σ : Fin n → Bool` (pairing `(0,1),(2,3)` when `σ v = false`, and `(1,2),(3,0)`
when `σ v = true`). -/
def resolveDart {n : ℕ} (σ : Fin n → Bool) (d : Fin n × Fin 4) : Fin n × Fin 4 :=
  if σ d.1 then
    match d.2 with
    | 0 => (d.1, 3)
    | 1 => (d.1, 2)
    | 2 => (d.1, 1)
    | 3 => (d.1, 0)
  else
    match d.2 with
    | 0 => (d.1, 1)
    | 1 => (d.1, 0)
    | 2 => (d.1, 3)
    | 3 => (d.1, 2)

/-- One-step relation generating the state circles of crossing assignment `σ`. -/
def stateRel {n : ℕ} (G : PlanarLinkShadow n) (σ : Fin n → Bool)
    (x y : Fin n × Fin 4) : Prop :=
  resolveDart σ x = y ∨ G.alpha x = y

/-- Two darts lie on the same state circle in the all-A state of `σ`. -/
def SameStateCircle {n : ℕ} (G : PlanarLinkShadow n) (σ : Fin n → Bool)
    (x y : Fin n × Fin 4) : Prop :=
  Relation.EqvGen (stateRel G σ) x y

/-- The state graph of state `σ` has no single-edge loops: at every crossing `v`, its two
smoothed arcs (containing `(v, 0)` and `(v, 2)`) belong to distinct state circles. -/
def IsAdequateState {n : ℕ} (G : PlanarLinkShadow n) (σ : Fin n → Bool) : Prop :=
  ∀ v : Fin n, ¬ SameStateCircle G σ (v, 0) (v, 2)

/-- A link diagram `(G, σ)` is semi-adequate iff its all-A state or its all-B state has no
single-edge loops. -/
def IsSemiAdequate {n : ℕ} (G : PlanarLinkShadow n) (σ : Fin n → Bool) : Prop :=
  IsAdequateState G σ ∨ IsAdequateState G (fun v => !σ v)

/-- Fraction of the `2^n` over/under crossing assignments on `G` yielding a semi-adequate
link diagram. -/
noncomputable def semiAdequateFrac {n : ℕ} (G : PlanarLinkShadow n) : ℝ :=
  (Nat.card {σ : Fin n → Bool // IsSemiAdequate G σ} : ℝ) / ((2 : ℝ) ^ n)

/-- Question of MO 136746 (weakened to positive limsup along some sequence of planar shadows,
so refuting `main` proves uniform convergence to `0` over all 4-valent planar shadows): does a
positive fraction of coin-flip crossing assignments stay semi-adequate as `n → ∞`? -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        ∃ G : PlanarLinkShadow n, c ≤ semiAdequateFrac G := by
  sorry

end OMA.S_mo_136746
