import Mathlib

/-!
# Weighted branched cyclic covering projection of Brieskorn manifolds Sigma(a_0, ..., a_n) -> S^(2n-1)

Source: https://mathoverflow.net/questions/226490
The answer on the question states (citing Ozturk-Niederkruger, Thm. 6): for the Brieskorn link
`Sigma(a_0, a_1, ..., a_n) = {sum z_i^(a_i) = 0} cap S^(2n+1) subset C^(n+1)`, the coordinate
projection `pi_0(z_0, z_1, ..., z_n) = (z_1, ..., z_n)` induces an `a_0`-fold cyclic branched
covering onto `S^(2n-1)` branched along the lower Brieskorn link `Sigma(a_1, ..., a_n)` — in
particular, `Sigma(2, q, r)` is the double branched cover of `S^3` over the `(q, r)` torus knot
`Sigma(q, r)`.

Conventions mapped to Mathlib:
- `brieskornZero a z` means `sum i, z i ^ a i = 0` for `a : Fin m -> Nat`, `z : Fin m -> C`.
- `onUnitSphere z` means `sum i, norm (z i) ^ 2 = 1`.
- `inLink a z` means `brieskornZero a z /\ onUnitSphere z`.
- `tail z := fun i : Fin n => z i.succ` is the coordinate projection `pi_0`.
- `isWeightedProj a z w` means `exists t > 0, forall i, z i.succ = (t^(1/a_{i+1}) : C) * w i`,
  the unique Brieskorn-weighted radial projection `pi_0(z) -> S^(2n-1)`. (Note: ordinary radial
  normalization `pi_0 / ||pi_0||` need not have unique radius `r` for mixed exponents such as
  `(60, 2, 20)`; the Brieskorn-weighted scaling `t^(1/a_i)` makes the sphere equation strictly
  monotone for all positive integer tuples `a`.)
- `deckAct zeta z` multiplies `z 0` by `zeta` and fixes `z i.succ`.
- `contactForm z v = sum i, (v i * star (z i)).im` is the standard contact 1-form on `S^(2n+1)`.
- `main` proves (for all `n >= 1` and all positive exponents `a : Fin (n + 1) -> Nat`):
  1. every `z in Sigma(a_0, ..., a_n)` has `tail z != 0` and admits a unique weighted projection
     `w in S^(2n-1)`;
  2. `deckAct` (for `zeta^(a_0) = 1`, `||zeta|| = 1`) preserves `Sigma(a)` and the weighted
     projection `w`;
  3. every `w in S^(2n-1)` has a nonempty fiber under `isWeightedProj`, consisting of a unique
     point (with `z 0 = 0`) when `w in Sigma(a_1, ..., a_n)` (branch locus) and a single free
     `mu_{a_0}`-orbit (with `z 0 != 0`) when `w notin Sigma(a_1, ..., a_n)`;
  4. the standard contact form is strictly positive on the weighted `S^1` Reeb vector field
     `v_j = i * a_j^(-1) * z_j` everywhere on `S^(2n+1)` and is invariant under `deckAct zeta`
     for every `||zeta|| = 1`;
  5. for `n = 2`, `a = ![2, q, r]`, `Sigma(2, q, r)` is the exact double branched cover of `S^3`
     branched along the `(q, r)` torus knot `Sigma(q, r)`, with antipodal fibers `{z0, -z0}`
     outside `Sigma(q, r)`.

Note: we do not formalize contact isotopy, Stein fillings, open book decompositions, or Legendrian
surgery diagrams.

Credit: @yhay81
-/

namespace OMA.S_mo_226490

/-- Zero-set condition `∑ z_i^{a_i} = 0` defining the Brieskorn cone. -/
def brieskornZero {m : ℕ} (a : Fin m → ℕ) (z : Fin m → ℂ) : Prop :=
  ∑ i : Fin m, z i ^ a i = 0

/-- Unit sphere condition `∑ ‖z_i‖² = 1` defining `S^{2m-1} ⊂ ℂ^m`. -/
def onUnitSphere {m : ℕ} (z : Fin m → ℂ) : Prop :=
  ∑ i : Fin m, ‖z i‖ ^ 2 = 1

/-- Membership in the Brieskorn link `Σ(a) = {∑ z_i^{a_i} = 0} ∩ S^{2m-1}`. -/
def inLink {m : ℕ} (a : Fin m → ℕ) (z : Fin m → ℂ) : Prop :=
  brieskornZero a z ∧ onUnitSphere z

/-- Coordinate projection `π₀(z₀, z₁, ..., zₙ) = (z₁, ..., zₙ)`. -/
def tail {n : ℕ} (z : Fin (n + 1) → ℂ) : Fin n → ℂ :=
  fun i => z i.succ

/-- Tail tuple of positive exponents `(a₁, ..., aₙ)`. -/
def tailExp {n : ℕ} (a : Fin (n + 1) → ℕ) : Fin n → ℕ :=
  fun i => a i.succ

/-- Brieskorn-weighted radial projection relation `z_{i+1} = t^{1/a_{i+1}} w_i` for some `t > 0`. -/
def isWeightedProj {n : ℕ} (a : Fin (n + 1) → ℕ) (z : Fin (n + 1) → ℂ) (w : Fin n → ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, z i.succ = ((t ^ ((a i.succ : ℝ)⁻¹) : ℝ) : ℂ) * w i

/-- Cyclic deck transformation `(z₀, z₁, ..., zₙ) ↦ (ζ z₀, z₁, ..., zₙ)`. -/
def deckAct {n : ℕ} (ζ : ℂ) (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons (ζ * z 0) (tail z)

/-- Standard contact 1-form `α_z(v) = ∑ (x_i v_{y,i} - y_i v_{x,i})` on `ℂ^m`. -/
def contactForm {m : ℕ} (z v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, (v i * star (z i)).im

/-- Exact Brieskorn-weighted branched cyclic covering `Σ(a₀, ..., aₙ) → S^{2n-1}` with branch
locus `Σ(a₁, ..., aₙ)` and cyclic `μ_{a₀}`-orbit fibers, contact-form positivity and deck
invariance, and the `Σ(2, q, r) → S³` double branched cover over the `(q, r)` torus knot. -/
theorem main : (∀ (n : ℕ) (a : Fin (n + 1) → ℕ), 1 ≤ n → (∀ i, 0 < a i) → (∀ z : Fin (n + 1) → ℂ, inLink a z → tail z ≠ 0 ∧ ∃! w : Fin n → ℂ, onUnitSphere w ∧ isWeightedProj a z w) ∧ (∀ ζ : ℂ, ∀ z : Fin (n + 1) → ℂ, ∀ w : Fin n → ℂ, ζ ^ a 0 = 1 → ‖ζ‖ = 1 → (inLink a z → inLink a (deckAct ζ z)) ∧ (isWeightedProj a z w → isWeightedProj a (deckAct ζ z) w)) ∧ (∀ w : Fin n → ℂ, onUnitSphere w → (∃ z : Fin (n + 1) → ℂ, inLink a z ∧ isWeightedProj a z w) ∧ (brieskornZero (tailExp a) w → ∀ z1 z2 : Fin (n + 1) → ℂ, inLink a z1 → isWeightedProj a z1 w → inLink a z2 → isWeightedProj a z2 w → z1 = z2) ∧ (¬brieskornZero (tailExp a) w → ∃ z0 : Fin (n + 1) → ℂ, inLink a z0 ∧ isWeightedProj a z0 w ∧ z0 0 ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ, inLink a z → isWeightedProj a z w → ∃ ζ : ℂ, ζ ^ a 0 = 1 ∧ z = deckAct ζ z0)) ∧ (∀ z : Fin (n + 1) → ℂ, onUnitSphere z → 0 < contactForm z (fun i => Complex.I * ((a i : ℝ)⁻¹ : ℂ) * z i)) ∧ (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ z v : Fin (n + 1) → ℂ, contactForm (deckAct ζ z) (deckAct ζ v) = contactForm z v)) ∧ (∀ (q r : ℕ), 0 < q → 0 < r → ∀ w : Fin 2 → ℂ, onUnitSphere w → (brieskornZero ![q, r] w → ∀ z1 z2 : Fin 3 → ℂ, inLink ![2, q, r] z1 → isWeightedProj ![2, q, r] z1 w → inLink ![2, q, r] z2 → isWeightedProj ![2, q, r] z2 w → z1 = z2) ∧ (¬brieskornZero ![q, r] w → ∃ z0 : Fin 3 → ℂ, inLink ![2, q, r] z0 ∧ isWeightedProj ![2, q, r] z0 w ∧ deckAct (-1) z0 ≠ z0 ∧ ∀ z : Fin 3 → ℂ, inLink ![2, q, r] z → isWeightedProj ![2, q, r] z w → z = z0 ∨ z = deckAct (-1) z0)) := by
  sorry

end OMA.S_mo_226490
