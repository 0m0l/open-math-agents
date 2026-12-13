import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_86545

/-!
# Explicit Formulas for Lusztig's Canonical Basis of `U_q(n_+)` in the Gelfand-Tsetlin Basis of a Verma Module for `sl_3`

We formalize the explicit action of Lusztig's canonical basis of `U_q(n_+)` for `sl_3`
in the rescaled Jimbo / Gelfand-Tsetlin (GT) basis of any generic Verma module `M(lambda)`
over a field `K` with quantum parameter `q ∈ K^\times`:
1. Bar-invariance (`q ↦ q⁻¹, w ↦ w⁻¹`) of quantum numbers `qBr`, `qInt`, `qFact`, `qBinom`,
   and the fundamental `q`-identity `qInt q j * qBr q (q^j * w) + qInt q k * qBr q (q^(-k) * w) =
   qInt q (j + k) * qBr q (q^(j - k) * w)`.
2. Exact verification of both `U_q(sl_3)` quantum Serre relations
   `E_1^2 E_2 - [2]_q E_1 E_2 E_1 + E_2 E_1^2 = 0` and
   `E_2^2 E_1 - [2]_q E_2 E_1 E_2 + E_1 E_2^2 = 0`
   on the full generic GT Verma module `GTVec K` (for arbitrary weight factors `F_1, F_2`).
3. Exact closed-form single-product formula for the divided power `E_2^{(b)}` acting on
   any GT basis vector `gtBasis (x, y, z)`, with exact support characterization.
4. Exact closed-form formulas for both families of Lusztig's canonical basis of `U_q(n_+)`:
   - `B_1(a, b, c) = E_1^{(a)} E_2^{(b)} E_1^{(c)}` (closed single-product matrix entry),
   - `B_2(a, b, c) = E_2^{(a)} E_1^{(b)} E_2^{(c)}` (explicit finite sum of products).
5. Exact Lusztig canonical basis overlap / braid identity `E_1 E_2^{(2)} E_1 = E_2 E_1^{(2)} E_2`
   on the entire GT Verma module.
-/

variable {K : Type*} [Field K]

/-- Spectral quantum bracket `[w]_q = (w - w⁻¹) / (q - q⁻¹)`. -/
def qBr (q w : K) : K :=
  (w - w⁻¹) / (q - q⁻¹)

/-- Quantum integer `[n]_q = (q^n - q^(-n)) / (q - q⁻¹)` for `n : Int`. -/
def qInt (q : K) (n : Int) : K :=
  qBr q (q ^ n)

/-- Quantum factorial `[n]_q!`. -/
def qFact (q : K) : Nat → K
  | 0 => 1
  | n + 1 => qFact q n * qInt q (Int.ofNat (n + 1))

/-- Quantum binomial coefficient `[n]_q! / ([k]_q! [n - k]_q!)`. -/
def qBinom (q : K) (n k : Nat) : K :=
  qFact q n / (qFact q k * qFact q (n - k))

/-- Product of `f 0 * f 1 * ... * f (n - 1)` in `K`. -/
def prodNat (f : Nat → K) : Nat → K
  | 0 => 1
  | n + 1 => prodNat f n * f n

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `K`. -/
def sumNat (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => sumNat f n + f n

/-- Gelfand-Tsetlin pattern coordinates `(x, y, z) = (l_{21}, l_{22}, l_{11})` for `sl_3`. -/
abbrev GTPat := Int × Int × Int

/-- Vector in the generic Gelfand-Tsetlin Verma module `M(lambda)`. -/
abbrev GTVec (K : Type*) := GTPat → K

/-- Standard Gelfand-Tsetlin basis vector `|p⟩`. -/
def gtBasis (p : GTPat) : GTVec K :=
  fun p' => if p' = p then 1 else 0

/-- First branching coefficient `a_1(x, y, z)` of `E_2` in the rescaled GT basis. -/
def gtA1 (q X0 Y0 Z0 : K) (F1 : Int → K) (x y z : Int) : K :=
  qBr q (q ^ (x - z + 1) * (X0 / Z0)) * F1 x / qBr q (q ^ (x - y) * (X0 / Y0))

/-- Second branching coefficient `a_2(x, y, z)` of `E_2` in the rescaled GT basis. -/
def gtA2 (q X0 Y0 Z0 : K) (F2 : Int → K) (x y z : Int) : K :=
  qBr q (q ^ (y - z + 1) * (Y0 / Z0)) * F2 y / qBr q (q ^ (y - x) * (Y0 / X0))

/-- Action of the Chevalley generator `E_1` on `GTVec K` (`|x, y, z⟩ ↦ |x, y, z + 1⟩`). -/
def E1Op (v : GTVec K) : GTVec K :=
  fun p => v (p.1, p.2.1, p.2.2 - 1)

/-- Action of the Chevalley generator `E_2` on `GTVec K`. -/
def E2Op (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (v : GTVec K) : GTVec K :=
  fun p =>
    gtA1 q X0 Y0 Z0 F1 (p.1 - 1) p.2.1 p.2.2 * v (p.1 - 1, p.2.1, p.2.2) +
    gtA2 q X0 Y0 Z0 F2 p.1 (p.2.1 - 1) p.2.2 * v (p.1, p.2.1 - 1, p.2.2)

/-- `n`-th iterate of an operator on `GTVec K`. -/
def opPow (T : GTVec K → GTVec K) : Nat → GTVec K → GTVec K
  | 0, v => v
  | n + 1, v => T (opPow T n v)

/-- Divided power `E_1^{(a)} = E_1^a / [a]_q!` on `GTVec K`. -/
def E1Div (q : K) (a : Nat) (v : GTVec K) : GTVec K :=
  fun p => (qFact q a)⁻¹ * opPow E1Op a v p

/-- Divided power `E_2^{(b)} = E_2^b / [b]_q!` on `GTVec K`. -/
def E2Div (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (b : Nat) (v : GTVec K) : GTVec K :=
  fun p => (qFact q b)⁻¹ * opPow (E2Op q X0 Y0 Z0 F1 F2) b v p

/-- First family of Lusztig's canonical basis of `U_q(n_+)`: `B_1(a, b, c) = E_1^{(a)} E_2^{(b)} E_1^{(c)}`. -/
def lusztigB1 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (a b c : Nat) (v : GTVec K) : GTVec K :=
  E1Div q a (E2Div q X0 Y0 Z0 F1 F2 b (E1Div q c v))

/-- Second family of Lusztig's canonical basis of `U_q(n_+)`: `B_2(a, b, c) = E_2^{(a)} E_1^{(b)} E_2^{(c)}`. -/
def lusztigB2 (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (a b c : Nat) (v : GTVec K) : GTVec K :=
  E2Div q X0 Y0 Z0 F1 F2 a (E1Div q b (E2Div q X0 Y0 Z0 F1 F2 c v))

/-- Explicit closed-form matrix entry of `E_2^{(j + k)}` from `|x, y, z⟩` to `|x + j, y + k, z⟩`. -/
def gtE2DivCoeff (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (x y z : Int) (j k : Nat) : K :=
  ((-1 : K) ^ k / (qFact q j * qFact q k)) *
    (qBr q (q ^ (x - y + Int.ofNat j - Int.ofNat k) * (X0 / Y0)) /
      prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k + Int.ofNat t) * (X0 / Y0))) (j + k + 1)) *
    prodNat (fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)) j *
    prodNat (fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)) k

/-- Main theorem: bar-invariance and `q`-identities, exact `U_q(sl_3)` quantum Serre relations
    in the generic GT Verma module, exact closed-form matrix entries for `E_2^{(b)}` and both
    Lusztig canonical basis families `B_1(a, b, c)` and `B_2(a, b, c)`, and Lusztig's canonical
    basis overlap identity `E_1 E_2^{(2)} E_1 = E_2 E_1^{(2)} E_2`. -/
theorem main :
    ∀ (K : Type*) [Field K] (q X0 Y0 Z0 : K) (F1 F2 : Int → K),
      q ≠ 0 → q - q⁻¹ ≠ 0 → X0 ≠ 0 → Y0 ≠ 0 → Z0 ≠ 0 →
      (∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0) →
      (∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0) →
      ((∀ w : K, qBr q⁻¹ w⁻¹ = qBr q w) ∧
       (∀ n : Int, qInt q⁻¹ n = qInt q n) ∧
       (∀ n : Nat, qFact q⁻¹ n = qFact q n) ∧
       (∀ n k : Nat, qBinom q⁻¹ n k = qBinom q n k) ∧
       (∀ (w : K) (j k : Int), w ≠ 0 →
         qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
           qInt q (j + k) * qBr q (q ^ (j - k) * w))) ∧
      (∀ (v : GTVec K) (p : GTPat),
        E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p -
          qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p +
          E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p = 0 ∧
        E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p -
          qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p +
          E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) p = 0) ∧
      (∀ (x y z : Int) (b j k : Nat), j + k = b →
        E2Div q X0 Y0 Z0 F1 F2 b (gtBasis (x, y, z)) (x + Int.ofNat j, y + Int.ofNat k, z) =
          gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k) ∧
      ((∀ (x y z : Int) (a b c j k : Nat), j + k = b →
          lusztigB1 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
            (x + Int.ofNat j, y + Int.ofNat k, z + Int.ofNat (a + c)) =
          (qFact q a * qFact q c)⁻¹ *
            gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y (z + Int.ofNat c) j k) ∧
       (∀ (x y z : Int) (a b c J K' : Nat), J + K' = a + c →
          lusztigB2 q X0 Y0 Z0 F1 F2 a b c (gtBasis (x, y, z))
            (x + Int.ofNat J, y + Int.ofNat K', z + Int.ofNat b) =
          (qFact q b)⁻¹ *
            sumNat (fun j1 =>
              if j1 ≤ J ∧ c - j1 ≤ K' then
                gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
                gtE2DivCoeff q X0 Y0 Z0 F1 F2
                  (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) (z + Int.ofNat b)
                  (J - j1) (K' - (c - j1))
              else 0) (c + 1))) ∧
      (∀ (v : GTVec K) (p : GTPat),
        lusztigB1 q X0 Y0 Z0 F1 F2 1 2 1 v p = lusztigB2 q X0 Y0 Z0 F1 F2 1 2 1 v p) := by
  sorry

end OMA.S_mo_86545
