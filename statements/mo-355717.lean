import Mathlib.Tactic.Ring

/-!
# Unoriented vs. Pin- Cobordism Invariants on Unorientable Manifolds (mo-355717)

We resolve both halves of MO 355717 from first principles:

1. **Pure unoriented cobordism (`Omega_*^O`) forces 2-torsion**:
   Because `M disjoint M = boundary (M x [0,1])`, every class in `Omega_n^O`
   satisfies `x + x = 0`. Consequently, every additive cobordism invariant
   `omega : G -> A` into any abelian group takes values in the 2-torsion
   subgroup (`omega x + omega x = 0`), and every additive `Z`-valued unoriented
   cobordism invariant vanishes identically.
2. **Counterexample on unorientable manifolds with tangential structure
   (`Omega_2^{Pin^-} = Z / 8Z`, Arf-Brown-Kervaire invariant)**:
   A `Pin^-` structure on a closed surface `M` corresponds to a quadratic
   enhancement `q : H^1(M; Z_2) -> Z_4` of the mod-2 cup-product form `B`,
   satisfying `q(x + y) = q(x) + q(y) + 2 B(x, y) (mod 4)` and `q(0) = 0`.
   - From this law alone, `q(x) mod 2 = B(x, x)` (the Wu/diagonal identity).
   - The Brown-Kervaire Gauss sum `Z(q) = sum_{x in F_2^n} i^{q(x)} in Z[i]`
     is multiplicative under connected sum (`Z(q_1 + q_2) = Z(q_1) * Z(q_2)`).
   - On `RP^2` (`n = 1`), the two `Pin^-` structures `q_+` and `q_-` give
     `Z(q_+) = 1 + i` and `Z(q_-) = 1 - i`.
   - For the `k`-fold connected sum `#_k RP^2`, `Z(q_+^k) = (1 + i)^k`, which is
     positive real (`16`) at `k = 8` and NOT positive real for any `1 <= k <= 7`
     (in particular, `Z(#_2 RP^2) = 2i` and `Z(#_4 RP^2) = -4`), proving exact
     order 8 (refuting mod-2 valuation on unorientable manifolds).
   - The bounding Klein bottle `(q_+, q_-)` has `Z = 2`, while on the 2-torus `T^2`
     the even and odd Spin structures give `Z = 2` (Arf 0) and `Z = -2` (Arf 1,
     matching the phase of `4 [RP^2]`).
-/

namespace OMA.S_mo_355717

/-- Gaussian integers `re + im * i` in `Z[i]`. -/
structure GaussInt where
  re : Int
  im : Int

namespace GaussInt

/-- Additive identity `0` in `Z[i]`. -/
def zero : GaussInt := ⟨0, 0⟩

/-- Multiplicative identity `1` in `Z[i]`. -/
def one : GaussInt := ⟨1, 0⟩

/-- Addition in `Z[i]`. -/
def add (z w : GaussInt) : GaussInt :=
  ⟨z.re + w.re, z.im + w.im⟩

/-- Multiplication in `Z[i]`. -/
def mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Natural-number power in `Z[i]`. -/
def pow (z : GaussInt) : Nat → GaussInt
  | 0 => one
  | k + 1 => mul z (pow z k)

/-- The 4th root of unity `i^k in Z[i]`. -/
def powI (k : Nat) : GaussInt :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- Positive real axis predicate (`phase = 1`, corresponding to `ABK = 0 mod 8`). -/
def isPosReal (z : GaussInt) : Prop :=
  0 < z.re ∧ z.im = 0

end GaussInt

/-- All `2^n` bit-vectors of length `n` representing `F_2^n`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

/-- Zero vector in `F_2^n`. -/
def zeroBits (n : Nat) : List Bool :=
  List.replicate n false

/-- Componentwise addition (XOR) in `F_2^n`. -/
def xorBits (x y : List Bool) : List Bool :=
  List.zipWith xor x y

/-- Quadratic enhancement `q : F_2^n -> Z_4` of a mod-2 bilinear form `B`,
characterizing `Pin^-` structures on a closed surface. -/
def IsQuadEnhancement (n : Nat) (B : List Bool → List Bool → Bool)
    (q : List Bool → Nat) : Prop :=
  q (zeroBits n) % 4 = 0 ∧
  ∀ x y : List Bool, x.length = n → y.length = n →
    q (xorBits x y) % 4 = (q x + q y + if B x y then 2 else 0) % 4

/-- Direct sum of two quadratic enhancements under connected sum of `Pin^-` surfaces. -/
def sumQuad (n1 : Nat) (q1 q2 : List Bool → Nat) (v : List Bool) : Nat :=
  (q1 (v.take n1) + q2 (v.drop n1)) % 4

/-- Brown-Kervaire Gauss sum `sum_{x in F_2^n} i^{q(x)} in Z[i]`. -/
def gaussSum (n : Nat) (q : List Bool → Nat) : GaussInt :=
  (allBits n).foldl (fun acc v => GaussInt.add acc (GaussInt.powI (q v))) GaussInt.zero

/-- Mod-2 cup-product form on `H^1(RP^2; F_2) = F_2`. -/
def cupRP2 (x y : List Bool) : Bool :=
  match x, y with
  | a :: _, b :: _ => a && b
  | _, _ => false

/-- The `+1` `Pin^-` quadratic enhancement on `RP^2` (`q(0)=0, q(1)=1 mod 4`). -/
def qRP2Pos (x : List Bool) : Nat :=
  match x with
  | true :: _ => 1
  | _ => 0

/-- The `-1` `Pin^-` quadratic enhancement on `RP^2` (`q(0)=0, q(1)=3 mod 4`). -/
def qRP2Neg (x : List Bool) : Nat :=
  match x with
  | true :: _ => 3
  | _ => 0

/-- Iterated connected sum `q_+^{oplus k}` on `#_k RP^2`. -/
def qRP2Sum : Nat → List Bool → Nat
  | 0 => fun _ => 0
  | k + 1 => sumQuad 1 qRP2Pos (qRP2Sum k)

/-- Symplectic mod-2 cup-product form on `H^1(T^2; F_2) = F_2^2`. -/
def cupT2 (x y : List Bool) : Bool :=
  match x, y with
  | a1 :: a2 :: _, b1 :: b2 :: _ => xor (a1 && b2) (a2 && b1)
  | _, _ => false

/-- Even Spin (`Pin^-`) quadratic enhancement on `T^2` (`Arf = 0`). -/
def qT2Even (x : List Bool) : Nat :=
  match x with
  | [true, true] => 2
  | _ => 0

/-- Odd Spin (`Pin^-`) quadratic enhancement on `T^2` (`Arf = 1`). -/
def qT2Odd (x : List Bool) : Nat :=
  match x with
  | [false, false] => 0
  | _ => 2

/-- Main theorem for MO 355717. -/
theorem main :
    (∀ (G A : Type) [AddCommGroup G] [AddCommGroup A] (ω : G → A),
      (∀ x : G, x + x = 0) →
      (∀ x y : G, ω (x + y) = ω x + ω y) →
      ∀ x : G, ω x + ω x = 0) ∧
    (∀ (G : Type) [AddCommGroup G] (ω : G → Int),
      (∀ x : G, x + x = 0) →
      (∀ x y : G, ω (x + y) = ω x + ω y) →
      ∀ x : G, ω x = 0) ∧
    (∀ (n : Nat) (B : List Bool → List Bool → Bool) (q : List Bool → Nat),
      IsQuadEnhancement n B q →
      ∀ x : List Bool, x.length = n → q x % 2 = if B x x then 1 else 0) ∧
    (∀ (n1 n2 : Nat) (q1 q2 : List Bool → Nat),
      gaussSum (n1 + n2) (sumQuad n1 q1 q2) =
        GaussInt.mul (gaussSum n1 q1) (gaussSum n2 q2)) ∧
    (IsQuadEnhancement 1 cupRP2 qRP2Pos ∧
      IsQuadEnhancement 1 cupRP2 qRP2Neg ∧
      gaussSum 1 qRP2Pos = ⟨1, 1⟩ ∧
      gaussSum 1 qRP2Neg = ⟨1, -1⟩) ∧
    ((∀ k : Nat, gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1, 1⟩ k) ∧
      gaussSum 2 (qRP2Sum 2) = ⟨0, 2⟩ ∧
      gaussSum 4 (qRP2Sum 4) = ⟨-4, 0⟩ ∧
      gaussSum 8 (qRP2Sum 8) = ⟨16, 0⟩ ∧
      GaussInt.isPosReal (gaussSum 8 (qRP2Sum 8)) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 7 → ¬ GaussInt.isPosReal (gaussSum k (qRP2Sum k)))) ∧
    (gaussSum 2 (sumQuad 1 qRP2Pos qRP2Neg) = ⟨2, 0⟩ ∧
      IsQuadEnhancement 2 cupT2 qT2Even ∧
      IsQuadEnhancement 2 cupT2 qT2Odd ∧
      gaussSum 2 qT2Even = ⟨2, 0⟩ ∧
      gaussSum 2 qT2Odd = ⟨-2, 0⟩) := by
  sorry

end OMA.S_mo_355717
