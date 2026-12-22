import Mathlib.Logic.Basic

/-!
# Problem mo-310574: Counting Exceptional Divisors

Formalizes the algebraic-geometric characterization of exceptional divisors and
their intersection form for blow-ups `π : X → 𝔸²` of ideal sheaves `J ⊂ k[x, y]`:

1. **Rees Valuations & Newton Polygon Counting**: For a monomial ideal in `𝔸²`
   with strictly convex lower-hull Newton polygon having `m ≥ 1` compact edges,
   each compact edge yields a primitive inward normal `(p_i, q_i)` defining a
   Rees valuation `v_i(x^a y^b) = p_i a + q_i b` that attains its unique minimum
   along that edge and strictly exceeds it at every other hull vertex. Hence
   the `m` Rees valuations are pairwise distinct and biject with the `m` compact
   edges of the Newton polygon.
2. **Smooth Toric Blow-Up Fan & Exact Intersection Form**: For any smooth toric
   resolution `π : X → 𝔸²` given by unimodular primitive rays
   `u_0 = (1, 0), u_1, ..., u_r, u_{r+1} = (0, 1)`, each interior ray `u_k`
   determines an exceptional prime divisor `E_k` whose self-intersection
   `E_k² = -b_k` is uniquely determined by `u_{k-1} + u_{k+1} = b_k u_k` with
   `b_k = det(u_{k-1}, u_{k+1}) ≥ 1`; moreover, blowing up the intersection
   point of `E_k` and `E_{k+1}` (inserting `u_k + u_{k+1}`) preserves
   smoothness, introduces a `(-1)`-curve, and decreases both adjacent
   self-intersections by `1`.
3. **Mumford's Negative-Definiteness Theorem**: For any smooth toric blow-up
   `π : X → 𝔸²` with `r ≥ 1` exceptional divisors, the symmetric tridiagonal
   intersection form `Q(c) = -∑ b_k c_k² + 2 ∑ c_k c_{k+1}` is strictly
   negative definite on all nonzero integer divisors `c`.
4. **Explicit Ideal Examples in `𝔸²`**: Concrete computations of Rees
   valuations, exceptional divisor counts, and self-intersection numbers for
   `J₁ = (x, y)`, `J₂ = (x², y³)`, and `J₃ = (x³, xy, y²)`.
-/

namespace OMA.S_mo_310574

/-- Two-dimensional integer determinant `det((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂`. -/
def det2 (u v : Int × Int) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Strictly convex lower-hull Newton polygon of an ideal in `𝔸²` with
    `numEdges ≥ 1` compact edges connecting vertices `(vx 0, vy 0), ..., (vx m, vy m)`. -/
structure NewtonHull where
  numEdges : Nat
  numEdges_pos : numEdges ≥ 1
  vx : Nat → Nat
  vy : Nat → Nat
  vx_strict : ∀ i, i < numEdges → vx i < vx (i + 1)
  vy_strict : ∀ i, i < numEdges → vy (i + 1) < vy i
  convex : ∀ i, i + 1 < numEdges →
    (vx (i + 1) - vx i) * (vy (i + 1) - vy (i + 2)) <
    (vx (i + 2) - vx (i + 1)) * (vy i - vy (i + 1))

/-- Primitive inward normal `(p_i, q_i)` of the `i`-th compact edge of a Newton polygon,
    corresponding to its Rees valuation `v_i(x^a y^b) = p_i a + q_i b`. -/
def edgeNormal (H : NewtonHull) (i : Nat) : Nat × Nat :=
  let dx := H.vx (i + 1) - H.vx i
  let dy := H.vy i - H.vy (i + 1)
  let g := Nat.gcd dy dx
  (dy / g, dx / g)

/-- Evaluation of a monomial Rees valuation `v = (p, q)` on `(a, b)`. -/
def reesVal (v : Nat × Nat) (a b : Nat) : Nat :=
  v.1 * a + v.2 * b

/-- Smooth toric fan refining the first quadrant `ℕ²` with `numExc ≥ 1` interior
    rays `u_1, ..., u_r` corresponding to exceptional prime divisors `E_1, ..., E_r`. -/
structure SmoothFan where
  numExc : Nat
  numExc_pos : numExc ≥ 1
  ray : Nat → Int × Int
  ray_zero : ray 0 = (1, 0)
  ray_last : ray (numExc + 1) = (0, 1)
  ray_pos : ∀ k, 1 ≤ k → k ≤ numExc → (ray k).1 > 0 ∧ (ray k).2 > 0
  unimodular : ∀ k, k ≤ numExc → det2 (ray k) (ray (k + 1)) = 1

/-- Negated self-intersection number `b_k = -E_k² = det(u_{k-1}, u_{k+1})`
    of the `k`-th exceptional divisor `E_k` (`1 ≤ k ≤ numExc`). -/
def selfIntNeg (F : SmoothFan) (k : Nat) : Int :=
  det2 (F.ray (k - 1)) (F.ray (k + 1))

/-- Sum `∑_{k=1}^{n} f(k)` of an integer-valued function. -/
def sumFrom1 : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFrom1 n f + f (n + 1)

/-- Quadratic intersection form `Q(c) = (∑ c_k E_k)² = -∑ b_k c_k² + 2 ∑ c_k c_{k+1}`
    on the exceptional divisor lattice `ℤ^r`. -/
def intForm (F : SmoothFan) (c : Nat → Int) : Int :=
  -(sumFrom1 F.numExc (fun k => selfIntNeg F k * (c k * c k))) +
    2 * sumFrom1 (F.numExc - 1) (fun k => c k * c (k + 1))

/-- Concrete smooth fan for blowing up the maximal ideal `J₁ = (x, y)` (`r = 1`). -/
def fanMaximal : SmoothFan where
  numExc := 1
  numExc_pos := by omega
  ray := fun k => match k with | 0 => (1, 0) | 1 => (1, 1) | _ => (0, 1)
  ray_zero := rfl
  ray_last := rfl
  ray_pos := by
    intro k hk1 hk2
    have : k = 1 := by omega
    subst this; decide
  unimodular := by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide

/-- Concrete minimal smooth resolution fan for `J₂ = (x², y³)` (`r = 3`, Rees ray `(3, 2)`). -/
def fanX2Y3 : SmoothFan where
  numExc := 3
  numExc_pos := by omega
  ray := fun k => match k with | 0 => (1, 0) | 1 => (2, 1) | 2 => (3, 2) | 3 => (1, 1) | _ => (0, 1)
  ray_zero := rfl
  ray_last := rfl
  ray_pos := by
    intro k hk1 hk2
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  unimodular := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Concrete Newton polygon of the 2-edge ideal `J₃ = (x³, xy, y²)`. -/
def hullJ3 : NewtonHull where
  numEdges := 2
  numEdges_pos := by omega
  vx := fun i => match i with | 0 => 0 | 1 => 1 | _ => 3
  vy := fun i => match i with | 0 => 2 | 1 => 1 | _ => 0
  vx_strict := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  vy_strict := by
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  convex := by
    intro i hi
    have : i = 0 := by omega
    subst this; decide

/-- Concrete smooth blow-up fan for `J₃ = (x³, xy, y²)` (`r = 2`). -/
def fanJ3 : SmoothFan where
  numExc := 2
  numExc_pos := by omega
  ray := fun k => match k with | 0 => (1, 0) | 1 => (1, 1) | 2 => (1, 2) | _ => (0, 1)
  ray_zero := rfl
  ray_last := rfl
  ray_pos := by
    intro k hk1 hk2
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> decide
  unimodular := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- Main theorem for `mo-310574`: Rees valuation counting from Newton polygons,
    exact toric self-intersection and blow-up recursion, Mumford's negative
    definiteness, and explicit ideal examples in `𝔸²`. -/
theorem main :
    -- (1) Rees valuations & Newton polygon counting of exceptional divisors
    (∀ (H : NewtonHull) (i : Nat), i < H.numEdges →
      Nat.gcd (edgeNormal H i).1 (edgeNormal H i).2 = 1 ∧
      reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
        reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) ∧
      (∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i + 1 →
        reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
          reesVal (edgeNormal H i) (H.vx j) (H.vy j))) ∧
    (∀ (H : NewtonHull) (i j : Nat), i < j → j < H.numEdges →
      edgeNormal H i ≠ edgeNormal H j) ∧
    -- (2) Exact self-intersection numbers & Castelnuovo blow-up recursion
    (∀ (F : SmoothFan) (k : Nat), 1 ≤ k → k ≤ F.numExc →
      let b := selfIntNeg F k
      b ≥ 1 ∧
      (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b * (F.ray k).1 ∧
      (F.ray (k - 1)).2 + (F.ray (k + 1)).2 = b * (F.ray k).2 ∧
      (∀ b' : Int,
        (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b' * (F.ray k).1 → b' = b)) ∧
    (∀ (u v w z : Int × Int),
      det2 u v = 1 → det2 v w = 1 → det2 w z = 1 →
      let mid : Int × Int := (v.1 + w.1, v.2 + w.2)
      det2 v mid = 1 ∧ det2 mid w = 1 ∧
      det2 u mid = det2 u w + 1 ∧
      det2 mid z = det2 v z + 1) ∧
    -- (3) Mumford's negative-definiteness theorem for any smooth toric blow-up
    (∀ (F : SmoothFan) (c : Nat → Int),
      (∃ k, 1 ≤ k ∧ k ≤ F.numExc ∧ c k ≠ 0) → intForm F c < 0) ∧
    -- (4) Explicit worked ideals in 𝔸²: J₁ = (x, y), J₂ = (x², y³), J₃ = (x³, xy, y²)
    (selfIntNeg fanMaximal 1 = 1 ∧
     selfIntNeg fanX2Y3 1 = 2 ∧ selfIntNeg fanX2Y3 2 = 1 ∧ selfIntNeg fanX2Y3 3 = 3 ∧
     edgeNormal hullJ3 0 = (1, 1) ∧ edgeNormal hullJ3 1 = (1, 2) ∧
     selfIntNeg fanJ3 1 = 2 ∧ selfIntNeg fanJ3 2 = 1) := by
  sorry

end OMA.S_mo_310574
