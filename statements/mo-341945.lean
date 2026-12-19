import Mathlib.Init

namespace OMA.S_mo_341945

/--
Coordinate of an oriented rational ray on a single half-turn sheet of `S¹ = (ℝ² \ {0}) / ℝ_{>0}`.
- `horiz` represents the boundary ray `(-1)^k (1, 0)`.
- `slope a b` (with denominator `b + 1 > 0`) represents the ray `(-1)^k (-a, -(b + 1))`
  with clockwise cotangent coordinate `u = a / (b + 1) ∈ ℚ`.
-/
inductive RayCoord : Type
  | horiz : RayCoord
  | slope : Int → Nat → RayCoord

/-- A point in the universal cover `S̃¹_ℚ` of the rational ray circle, indexed by half-turn sheet `k : Int`. -/
structure LiftedRay : Type where
  sheet : Int
  coord : RayCoord

/-- Projective ray equivalence on `LiftedRay` (same sheet and equal rational slope). -/
def rayEq (x y : LiftedRay) : Prop :=
  x.sheet = y.sheet ∧
  match x.coord, y.coord with
  | .horiz, .horiz => True
  | .slope a₁ b₁, .slope a₂ b₂ => a₁ * (b₂ + 1 : Int) = a₂ * (b₁ + 1 : Int)
  | _, _ => False

/-- Strict clockwise (right-veering) linear order on `LiftedRay`. -/
def rayLt (x y : LiftedRay) : Prop :=
  x.sheet < y.sheet ∨
  (x.sheet = y.sheet ∧
    match x.coord, y.coord with
    | .horiz, .slope _ _ => True
    | .slope a₁ b₁, .slope a₂ b₂ => a₁ * (b₂ + 1 : Int) < a₂ * (b₁ + 1 : Int)
    | _, _ => False)

/-- Non-strict clockwise (right-veering) order on `LiftedRay`. -/
def rayLe (x y : LiftedRay) : Prop :=
  rayLt x y ∨ rayEq x y

/-- Half-turn deck transformation (`+π`, corresponding to `-I ∈ SL₂(ℤ)`). -/
def shift1 (d : Int) (x : LiftedRay) : LiftedRay :=
  ⟨x.sheet + d, x.coord⟩

/-- Full boundary Dehn twist (`+2π`, corresponding to `t_∂ = (t_C t_γ)^6 ∈ MCG(Σ_{1,1}, ∂)`). -/
def shiftFull (x : LiftedRay) : LiftedRay :=
  shift1 2 x

/-- The `q`-th power of the right-handed Dehn twist `t_γ` around `γ = (1, 0)` on `Σ_{1,1}`. -/
def twistGammaPow (q : Int) (x : LiftedRay) : LiftedRay :=
  match x.coord with
  | .horiz => x
  | .slope a b => ⟨x.sheet, .slope (a + q * (b + 1 : Int)) b⟩

/-- The right-handed Dehn twist `t_C` around the dual stabilizing curve `C = (0, 1)` on `Σ_{1,1}`. -/
def twistC (x : LiftedRay) : LiftedRay :=
  match x.coord with
  | .horiz => ⟨x.sheet, .slope (-1) 0⟩
  | .slope a b =>
      let den : Int := (b + 1 : Int)
      if a < den then
        ⟨x.sheet, .slope a ((den - a).toNat - 1)⟩
      else if a = den then
        ⟨x.sheet + 1, .horiz⟩
      else
        ⟨x.sheet + 1, .slope (-a) ((a - den).toNat - 1)⟩

/-- Positive stabilization `h_q = t_C ∘ t_γ^q` of the annulus monodromy `t_γ^q` on `Σ_{1,1}`. -/
def stab (q : Int) (x : LiftedRay) : LiftedRay :=
  twistC (twistGammaPow q x)

/-- `m`-fold iterate of a map on `LiftedRay`. -/
def iterRay (f : LiftedRay → LiftedRay) : Nat → LiftedRay → LiftedRay
  | 0, x => x
  | m + 1, x => f (iterRay f m x)

/-- Right-veering in the sense of Honda-Kazez-Matić: every boundary ray moves clockwise or stays fixed. -/
def IsRightVeering (f : LiftedRay → LiftedRay) : Prop :=
  ∀ x : LiftedRay, rayLe x (f x)

/-- Strictly right-veering: every boundary ray moves strictly clockwise. -/
def IsStrictlyRightVeering (f : LiftedRay → LiftedRay) : Prop :=
  ∀ x : LiftedRay, rayLt x (f x)

/--
Exact fractional Dehn twist coefficient (Poincaré translation number) `c(f) = p / d` (`d > 0`):
since one full boundary twist shifts `sheet` by `2`, for every `x : LiftedRay` and every `m ≥ 1`,
`|d * (sheet(f^m(x)) - sheet(x)) - 2 * m * p| ≤ 2 * d`, i.e.
`|(sheet(f^m(x)) - sheet(x)) / (2 * m) - p / d| ≤ 1 / m`.
-/
def HasFDTC (f : LiftedRay → LiftedRay) (p : Int) (d : Nat) : Prop :=
  0 < d ∧
  ∀ (x : LiftedRay) (m : Nat), 1 ≤ m →
    -(2 * (d : Int)) ≤ (d : Int) * ((iterRay f m x).sheet - x.sheet) - 2 * (m : Int) * p ∧
    (d : Int) * ((iterRay f m x).sheet - x.sheet) - 2 * (m : Int) * p ≤ 2 * (d : Int)

/--
Main theorem for MO-341945 (Compatibility of Honda-Kazez-Matić Lemma 6.7 and Kazez-Roberts
Theorem 2.16 for positive stabilizations `h_q = t_C t_γ^q` on the punctured torus `Σ_{1,1}`):
1. `t_γ` and `t_C` satisfy the braid relation `t_γ t_C t_γ = t_C t_γ t_C` and the full boundary
   Dehn twist identity `(t_C t_γ)^6 = t_∂` on `S̃¹_ℚ`, and every `h_q = t_C t_γ^q` is a
   deck-equivariant strictly order-preserving lifted circle map.
2. The fractional Dehn twist coefficient `HasFDTC` is unique as a rational number (`p₁ / d₁ = p₂ / d₂`).
3. Exact FDTC classification for all `q : Int` (confirming Kazez-Roberts Theorem 2.16: `c(h_q) ∈ [0, 1/2]`):
   - `q ≤ 0 → c(h_q) = 0`,
   - `q = 1 → c(h_1) = 1/6`, `q = 2 → c(h_2) = 1/4`, `q = 3 → c(h_3) = 1/3`,
   - `q ≥ 4 → c(h_q) = 1/2`.
4. Exact right-veering classification (confirming Honda-Kazez-Matić Lemma 6.7):
   - `IsRightVeering (stab q) ↔ 0 ≤ q`,
   - `IsStrictlyRightVeering (stab q) ↔ 0 < q`.
5. Resolution of the `q = -5` apparent contradiction: `h_{-5} = t_C t_γ^{-5}` has exact FDTC `0 ∈ [0, 1/2]`
   yet is NOT right-veering, showing that `c(h) ∈ [0, 1/2]` does not imply right-veering when `c(h) = 0`.
-/
theorem main :
    -- (1) Braid relation, boundary Dehn twist, deck equivariance, and strict monotonicity
    ((∀ x : LiftedRay,
        rayEq (twistGammaPow 1 (twistC (twistGammaPow 1 x)))
              (twistC (twistGammaPow 1 (twistC x)))) ∧
     (∀ x : LiftedRay, rayEq (iterRay (stab 1) 6 x) (shiftFull x)) ∧
     (∀ (q d : Int) (x : LiftedRay), stab q (shift1 d x) = shift1 d (stab q x)) ∧
     (∀ (q : Int) (x y : LiftedRay), rayLt x y → rayLt (stab q x) (stab q y))) ∧
    -- (2) Uniqueness of the rational FDTC
    (∀ (f : LiftedRay → LiftedRay) (p₁ p₂ : Int) (d₁ d₂ : Nat),
        HasFDTC f p₁ d₁ → HasFDTC f p₂ d₂ → p₁ * (d₂ : Int) = p₂ * (d₁ : Int)) ∧
    -- (3) Exact FDTC formula and universal Kazez-Roberts bound `0 ≤ c(h_q) ≤ 1/2`
    ((∀ q : Int, q ≤ 0 → HasFDTC (stab q) 0 1) ∧
     HasFDTC (stab 1) 1 6 ∧
     HasFDTC (stab 2) 1 4 ∧
     HasFDTC (stab 3) 1 3 ∧
     (∀ q : Int, 4 ≤ q → HasFDTC (stab q) 1 2) ∧
     (∀ q : Int, ∃ p : Int, ∃ d : Nat, HasFDTC (stab q) p d ∧ 0 ≤ p ∧ 2 * p ≤ (d : Int))) ∧
    -- (4) Exact right-veering and strict right-veering classification
    ((∀ q : Int, IsRightVeering (stab q) ↔ 0 ≤ q) ∧
     (∀ q : Int, IsStrictlyRightVeering (stab q) ↔ 0 < q)) ∧
    -- (5) Concrete resolution of the `q = -5` example
    (HasFDTC (stab (-5)) 0 1 ∧ ¬ IsRightVeering (stab (-5))) := by
  sorry

end OMA.S_mo_341945
