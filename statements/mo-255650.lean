import Mathlib.Init

namespace OMA.S_mo_255650

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Count of flat interior vertices (corner-degree equal to 4) in a square disc. -/
def countEq4 : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 4 then 1 else 0) + countEq4 xs

/-- Count of strictly negatively curved interior vertices (corner-degree at least 5). -/
def countGe5 : List Nat → Nat
  | [] => 0
  | x :: xs => (if 5 ≤ x then 1 else 0) + countGe5 xs

/-- Total interior negative curvature excess (scaled by 2/pi) of a CAT(0) square disc:
    each interior vertex of corner-degree d >= 4 contributes d - 4. -/
def negCurvExcess (dInt : List Nat) : Nat :=
  listSum (dInt.map (fun d => d - 4))

/-- Main theorem for mo-255650 (Discs of minimal area in 2-dimensional CAT(0) spaces):
    Combinatorial Gauss-Bonnet curvature bounds, quadratic flat-vertex density, and
    defect-free flat subdisc existence for CAT(0) square discs.
    Part 1: Exact interior-vertex count and combinatorial Gauss-Bonnet identity.
    Part 2: Linear bound on total negative curvature and non-flat interior vertices,
            exact flat-vertex lower bound, and quadratic flat-vertex density when A > (p/q) n^2.
    Part 3: Defect-free flat subdisc pigeonhole principle for partitions of a CAT(0) disc.
    Part 4: Quadratic area lower bound s > (p / (2 q k)) n^2 for a guaranteed completely
            flat subdisc under a k-block partition with fewer than k defects. -/
theorem main :
    (∀ (dInt dBd : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      4 * dInt.length + 2 * dBd.length = 4 * A + 4 ∧
      negCurvExcess dInt + listSum dBd + 4 = 2 * dBd.length) ∧
    (∀ (dInt dBd : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      (∀ d ∈ dBd, 1 ≤ d) →
      negCurvExcess dInt + 4 ≤ dBd.length ∧
      countGe5 dInt + 4 ≤ dBd.length ∧
      4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length ∧
      (∀ p q : Nat,
        3 * q ≤ p * dBd.length →
        p * dBd.length * dBd.length < q * A →
        p * dBd.length * dBd.length < 2 * q * countEq4 dInt)) ∧
    ((∀ blocks : List Nat, listSum blocks < blocks.length → ∃ b ∈ blocks, b = 0) ∧
     (∀ (dInt dBd blocks : List Nat) (A eInt : Nat),
      (dInt.length + dBd.length) + A = (eInt + dBd.length) + 1 →
      4 * A = 2 * eInt + dBd.length →
      listSum dInt + listSum dBd = 4 * A →
      (∀ d ∈ dInt, 4 ≤ d) →
      (∀ d ∈ dBd, 1 ≤ d) →
      listSum blocks ≤ countGe5 dInt →
      dBd.length ≤ blocks.length + 3 →
      ∃ b ∈ blocks, b = 0)) ∧
    (∀ (blocks : List Nat) (A n p q k s r : Nat),
      blocks.length = k →
      listSum blocks < k →
      A ≤ k * s + r →
      r ≤ k →
      p * n * n < q * A →
      2 * q * k ≤ p * n * n →
      (∃ b ∈ blocks, b = 0) ∧ p * n * n < 2 * q * k * s) := by
  sorry

end OMA.S_mo_255650
