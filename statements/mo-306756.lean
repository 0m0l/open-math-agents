import Mathlib.Tactic.Ring

/-!
# Space Curves with Singularities of Multiplicity n (mo-306756)

For a plane curve, an ordinary singularity of multiplicity `m` reduces the geometric
genus by `m * (m - 1) / 2`. For space curves in `C^3` (or `P^3`), multiplicity alone
no longer determines the delta-invariant, and the maximal genus of a non-degenerate
degree-`d` space curve is governed by Castelnuovo's bound rather than `(d-1)(d-2)/2`:

1. **Hilbert-function delta-invariant of ordinary `m`-fold points**:
   For `m` smooth branches with distinct tangent directions in `C^r`, the local ring
   `O_{C,0} subset prod_{i=1}^m k[[t_i]]` has `delta = sum_{d=0}^{m-1} (m - h(d))`,
   where `h(d)` is the Hilbert function of the `m` tangent directions in `P^{r-1}`.
   - Any `m`-branch singularity (`h(0) = 1`) satisfies `delta >= m - 1`.
   - In the plane (`h(d) = min(m, d + 1)`), `2 * delta = m * (m - 1)`.
   - In `C^3` (`h(d) <= min(m, (d+1)(d+2)/2)`), general-position `m` lines minimize
     `delta`, satisfy `6 * delta_gen(m) = 6 * k * m - k * (k + 1) * (k + 2)` when
     `m = k * (k + 1) / 2 + r` (`r <= k + 1`), and obey `delta_gen(m) < m*(m-1)/2`
     for all `m >= 3`.
2. **Explicit separation at `m = 3` in `C^3`**:
   Linear evaluation on the 3 coordinate axes `(1,0,0), (0,1,0), (0,0,1)` is surjective
   (giving `h(1) = 3`, `delta = 2`), whereas on 3 coplanar lines `(1,0,0), (0,1,0), (1,1,0)`
   linear evaluation misses `(0,0,1)` (`h(1) = 2`) while quadratic evaluation is surjective
   (`h(2) = 3`, giving `delta = 3`).
3. **Unbounded delta for fixed multiplicity 3**:
   The non-planar unibranch monomial space curve `(t^3, t^(3k+1), t^(3k+2))` has
   value semigroup `S_{3,k} = <3, 3k+1, 3k+2>`, characterized by
   `n in S_{3,k} <-> n % 3 = 0 or 3*k <= n`, with exactly `2*k` gaps (`delta = 2*k`).
4. **Castelnuovo's bound in `P^3` vs. plane curves**:
   On a smooth quadric `Q = P^1 x P^1 subset P^3`, curves of bidegree `(a, b)` with
   `a + b = d` have arithmetic genus `(a - 1) * (b - 1)`, maximized at
   `castelnuovoP3 d = (d / 2 - 1) * ((d + 1) / 2 - 1)`, which satisfies
   `4 * castelnuovoP3 d = (d - 2)^2` (even `d`) or `(d - 1)*(d - 3)` (odd `d`),
   and is strictly less than the plane genus `(d - 1) * (d - 2) / 2` for all `d >= 4`.
-/

namespace OMA.S_mo_306756

/-- Delta-invariant `sum_{d=0}^{m-1} (m - h(d))` of an ordinary `m`-fold curve
singularity determined by the Hilbert function `h` of its `m` tangent directions. -/
def deltaFromHilbert (m : Nat) (h : Nat → Nat) : Nat :=
  (List.range m).foldl (fun acc d => acc + (m - h d)) 0

/-- Dimension `d + 1` of homogeneous degree-`d` polynomials in 2 variables. -/
def planeDim (d : Nat) : Nat :=
  d + 1

/-- Dimension `(d + 1) * (d + 2) / 2` of homogeneous degree-`d` polynomials in 3 variables. -/
def spaceDim (d : Nat) : Nat :=
  (d + 1) * (d + 2) / 2

/-- Hilbert function `min(m, d + 1)` of `m` distinct lines through the origin in `C^2`. -/
def planeHilbert (m d : Nat) : Nat :=
  Nat.min m (planeDim d)

/-- Hilbert function `min(m, (d + 1)(d + 2)/2)` of `m` general lines through the origin in `C^3`. -/
def spaceGenHilbert (m d : Nat) : Nat :=
  Nat.min m (spaceDim d)

/-- Linear evaluation `L(v_i) = L_0 * v_{i,0} + L_1 * v_{i,1} + L_2 * v_{i,2}` of a
linear form `L` in 3 variables on 3 direction vectors `vs`. -/
def evalLinear3 (vs : Fin 3 → Fin 3 → Int) (L : Fin 3 → Int) : Fin 3 → Int :=
  fun i => L 0 * vs i 0 + L 1 * vs i 1 + L 2 * vs i 2

/-- Quadratic evaluation `Q(v_i) = q_0 * x^2 + q_1 * x*y + q_2 * y^2` on 3 direction
vectors `vs` in the `xy`-plane. -/
def evalQuadXY3 (vs : Fin 3 → Fin 3 → Int) (q0 q1 q2 : Int) : Fin 3 → Int :=
  fun i => q0 * vs i 0 * vs i 0 + q1 * vs i 0 * vs i 1 + q2 * vs i 1 * vs i 1

/-- Three non-coplanar coordinate axes in `C^3`: `(1,0,0)`, `(0,1,0)`, `(0,0,1)`. -/
def axes3 : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

/-- Three coplanar lines in the plane `z = 0`: `(1,0,0)`, `(0,1,0)`, `(1,1,0)`. -/
def coplanar3 : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

/-- Membership in the numerical value semigroup `<3, 3k + 1, 3k + 2>` of the
non-planar unibranch space monomial curve `(t^3, t^(3k+1), t^(3k+2))`. -/
def inSemigroup3 (k n : Nat) : Prop :=
  ∃ a b c : Nat, n = 3 * a + (3 * k + 1) * b + (3 * k + 2) * c

/-- Number of semigroup gaps in `{0, 1, ..., 3k - 1}` for `<3, 3k + 1, 3k + 2>`. -/
def gapCount3 (k : Nat) : Nat :=
  ((List.range (3 * k)).filter (fun n => n % 3 != 0)).length

/-- Maximal arithmetic genus `(d - 1) * (d - 2) / 2` of a plane curve of degree `d`. -/
def planeMaxGenus (d : Nat) : Nat :=
  (d - 1) * (d - 2) / 2

/-- Castelnuovo's maximal genus bound `pi(d, 3)` for non-degenerate curves of degree `d`
in `P^3`, achieved by bidegree `(floor(d/2), ceil(d/2))` curves on a smooth quadric. -/
def castelnuovoP3 (d : Nat) : Nat :=
  (d / 2 - 1) * ((d + 1) / 2 - 1)

/-- Main theorem for MO 306756 (Space curves with singularities of multiplicity `n`). -/
theorem main :
    (∀ (m : Nat) (h : Nat → Nat), 1 ≤ m → h 0 = 1 →
      m - 1 ≤ deltaFromHilbert m h) ∧
    (∀ m : Nat, 2 * deltaFromHilbert m (planeHilbert m) = m * (m - 1)) ∧
    (∀ (m : Nat) (h : Nat → Nat),
      (∀ d, h d ≤ spaceDim d) →
      deltaFromHilbert m (spaceGenHilbert m) ≤ deltaFromHilbert m h) ∧
    (∀ k r : Nat, r ≤ k + 1 →
      let m := k * (k + 1) / 2 + r
      6 * deltaFromHilbert m (spaceGenHilbert m) = 6 * k * m - k * (k + 1) * (k + 2)) ∧
    (∀ m : Nat, 3 ≤ m →
      deltaFromHilbert m (spaceGenHilbert m) < deltaFromHilbert m (planeHilbert m)) ∧
    ((∀ u : Fin 3 → Int, ∃ L : Fin 3 → Int, evalLinear3 axes3 L = u) ∧
      (¬ ∃ L : Fin 3 → Int, evalLinear3 coplanar3 L = fun i => if i.val = 2 then 1 else 0) ∧
      (∀ u : Fin 3 → Int, ∃ q0 q1 q2 : Int, evalQuadXY3 coplanar3 q0 q1 q2 = u)) ∧
    ((∀ k n : Nat, inSemigroup3 k n ↔ n % 3 = 0 ∨ 3 * k ≤ n) ∧
      (∀ k : Nat, gapCount3 k = 2 * k)) ∧
    ((∀ d : Nat, 2 ≤ d →
        4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2) ^ 2 else (d - 1) * (d - 3)) ∧
      (∀ d a b : Nat, a + b = d → 1 ≤ a → 1 ≤ b →
        (a - 1) * (b - 1) ≤ castelnuovoP3 d) ∧
      (∀ d : Nat, 4 ≤ d → castelnuovoP3 d < planeMaxGenus d)) := by
  sorry

end OMA.S_mo_306756
