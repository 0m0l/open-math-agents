import Mathlib.Tactic.Ring

/-!
# Computing Quantum Dimensions via the Quantum Weyl Dimension Formula (mo-49051)

For a simple Lie algebra with root system `Phi`, positive roots `Phi^+`, Weyl vector
`rho = (1/2) * sum_{alpha in Phi^+} alpha`, and symmetric invariant inner product `(., .)`,
the quantum dimension of the irreducible representation `V(lambda)` is given by the
quantum Weyl dimension formula:
  `dim_q V(lambda) = prod_{alpha in Phi^+} [(lambda + rho, alpha)]_v / [(rho, alpha)]_v`,
where `[n]_v = sum_{j=0}^{n-1} v^{n - 1 - 2j} = (v^n - v^{-n}) / (v - v^{-1})` and
`q = v^2` (matching Kuperberg's spider convention where `dim_q V(omega_1)` for `G_2` is
`q^5 + q^4 + q + 1 + q^{-1} + q^{-4} + q^{-5}`).

We formalize from first principles over any commutative ring `R` with a unit `v`
(`v * v_inv = 1`):
- Part 1: Fundamental quantum integer identities (telescoping identity, classical
  specialization `[n]_1 = n`, bar symmetry `[n]_{v^{-1}} = [n]_v`, and the general
  `sl_2` quantum Clebsch-Gordan dimension formula `[m]_v [n]_v = sum_{j=0}^{n-1} [m+n-1-2j]_v`
  for all `n <= m`).
- Part 2: General Type `A_2` (`sl_3`) quantum Weyl dimension formula for ALL dominant
  weights `(a, b) in Nat^2`, showing exact divisibility by `[2]_v` in `R` and recovery
  of the classical dimension `(a+1)(b+1)(a+b+2)/2` at `v = 1`.
- Part 3: Type `B_2` (Kuperberg's `B_2` spider) exact quantum dimensions for the
  4-dimensional spinor `V(omega_1)`, 5-dimensional vector `V(omega_2)`, and
  10-dimensional adjoint `V(2 omega_1)` representations.
- Part 4: Type `G_2` (Kuperberg's `G_2` spider) exact quantum dimensions for the
  7-dimensional fundamental representation `V(omega_1)` (`q^5 + q^4 + q + 1 + q^{-1} + q^{-4} + q^{-5}`)
  and the 14-dimensional adjoint representation `V(omega_2)`.
-/

namespace OMA.S_mo_49051

/-- Finite sum `sum_{j=0}^{n-1} f j` in a commutative ring. -/
def finSum {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Integer power of an invertible element `(v, v_inv)` in a commutative ring. -/
def zpow {R : Type} [CommRing R] (v v_inv : R) : Int → R
  | Int.ofNat n => v ^ n
  | Int.negSucc n => v_inv ^ (n + 1)

/-- Quantum integer `[n]_v = sum_{j=0}^{n-1} v^{n - 1 - 2j}`. -/
def qInt {R : Type} [CommRing R] (v v_inv : R) (n : Nat) : R :=
  finSum n (fun j => zpow v v_inv ((n : Int) - 1 - 2 * (j : Int)))

/-- Half-quantum integer `qHalf m = sum_{j=0}^{m-1} v^{2m - 2 - 4j}` satisfying
    `[2]_v * qHalf m = [2m]_v`. -/
def qHalf {R : Type} [CommRing R] (v v_inv : R) (m : Nat) : R :=
  finSum m (fun j => zpow v v_inv (2 * (m : Int) - 2 - 4 * (j : Int)))

/-- A rank-2 root system given by its symmetric Gram matrix on simple roots `(alpha_1, alpha_2)`
    and its list of positive roots in the simple-root basis. -/
structure Rank2RootSystem where
  g11 : Int
  g12 : Int
  g22 : Int
  posRoots : List (Int × Int)

/-- Bilinear pairing `(u, w)` on the root lattice `Int x Int`. -/
def rootPair (rs : Rank2RootSystem) (u w : Int × Int) : Int :=
  u.1 * w.1 * rs.g11 + (u.1 * w.2 + u.2 * w.1) * rs.g12 + u.2 * w.2 * rs.g22

/-- Twice the Weyl vector `2 * rho = sum_{alpha in Phi^+} alpha`. -/
def twoRho (rs : Rank2RootSystem) : Int × Int :=
  rs.posRoots.foldl (fun acc r => (acc.1 + r.1, acc.2 + r.2)) (0, 0)

/-- Pairing `(rho, alpha)` as a natural number. -/
def rhoPair (rs : Rank2RootSystem) (r : Int × Int) : Nat :=
  (rootPair rs (twoRho rs) r / 2).toNat

/-- Pairing `(a * omega_1 + b * omega_2 + rho, alpha)` as a natural number,
    using `(omega_i, alpha_j) = delta_{ij} * (alpha_j, alpha_j) / 2`. -/
def domPair (rs : Rank2RootSystem) (a b : Nat) (r : Int × Int) : Nat :=
  ((a : Int) * (rs.g11 / 2) * r.1 + (b : Int) * (rs.g22 / 2) * r.2 +
    rootPair rs (twoRho rs) r / 2).toNat

/-- Product of a list of ring elements. -/
def listProd {R : Type} [CommRing R] : List R → R
  | [] => 1
  | x :: xs => x * listProd xs

/-- Quantum Weyl numerator `prod_{alpha in Phi^+} [(a*omega_1 + b*omega_2 + rho, alpha)]_v`. -/
def weylNum (rs : Rank2RootSystem) {R : Type} [CommRing R] (v v_inv : R) (a b : Nat) : R :=
  listProd (rs.posRoots.map (fun r => qInt v v_inv (domPair rs a b r)))

/-- Quantum Weyl denominator `prod_{alpha in Phi^+} [(rho, alpha)]_v`. -/
def weylDen (rs : Rank2RootSystem) {R : Type} [CommRing R] (v v_inv : R) : R :=
  listProd (rs.posRoots.map (fun r => qInt v v_inv (rhoPair rs r)))

/-- Root system `A_2` (`sl_3`). -/
def rootA2 : Rank2RootSystem where
  g11 := 2
  g12 := -1
  g22 := 2
  posRoots := [(1, 0), (0, 1), (1, 1)]

/-- Root system `B_2` (`so_5 ~= sp_4`, short root `alpha_1`, long root `alpha_2`). -/
def rootB2 : Rank2RootSystem where
  g11 := 2
  g12 := -2
  g22 := 4
  posRoots := [(1, 0), (0, 1), (1, 1), (2, 1)]

/-- Root system `G_2` (short root `alpha_1`, long root `alpha_2`). -/
def rootG2 : Rank2RootSystem where
  g11 := 2
  g12 := -3
  g22 := 6
  posRoots := [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]

/-- Explicit Laurent polynomial for `dim_q V(a*omega_1 + b*omega_2)` in Type `A_2`. -/
def qDimA2 {R : Type} [CommRing R] (v v_inv : R) (a b : Nat) : R :=
  if (a + 1) % 2 = 0 then
    qHalf v v_inv ((a + 1) / 2) * qInt v v_inv (b + 1) * qInt v v_inv (a + b + 2)
  else if (b + 1) % 2 = 0 then
    qInt v v_inv (a + 1) * qHalf v v_inv ((b + 1) / 2) * qInt v v_inv (a + b + 2)
  else
    qInt v v_inv (a + 1) * qInt v v_inv (b + 1) * qHalf v v_inv ((a + b + 2) / 2)

/-- Explicit quantum dimension of `B_2` 4-dim spinor `V(omega_1)`:
    `q^2 + q + q^{-1} + q^{-2}` (`q = v^2`). -/
def qDimB2Spinor {R : Type} [CommRing R] (v v_inv : R) : R :=
  zpow v v_inv 4 + zpow v v_inv 2 + zpow v v_inv (-2) + zpow v v_inv (-4)

/-- Explicit quantum dimension of `B_2` 5-dim vector `V(omega_2)`:
    `q^3 + q + 1 + q^{-1} + q^{-3}` (`q = v^2`). -/
def qDimB2Vector {R : Type} [CommRing R] (v v_inv : R) : R :=
  zpow v v_inv 6 + zpow v v_inv 2 + 1 + zpow v v_inv (-2) + zpow v v_inv (-6)

/-- Explicit quantum dimension of `B_2` 10-dim adjoint `V(2 omega_1)`:
    `q^4 + q^3 + q^2 + q + 2 + q^{-1} + q^{-2} + q^{-3} + q^{-4}` (`q = v^2`). -/
def qDimB2Adjoint {R : Type} [CommRing R] (v v_inv : R) : R :=
  zpow v v_inv 8 + zpow v v_inv 6 + zpow v v_inv 4 + zpow v v_inv 2 + 2 +
    zpow v v_inv (-2) + zpow v v_inv (-4) + zpow v v_inv (-6) + zpow v v_inv (-8)

/-- Explicit quantum dimension of `G_2` 7-dim fundamental `V(omega_1)` (mo-49051):
    `q^5 + q^4 + q + 1 + q^{-1} + q^{-4} + q^{-5}` (`q = v^2`). -/
def qDimG2Fund {R : Type} [CommRing R] (v v_inv : R) : R :=
  zpow v v_inv 10 + zpow v v_inv 8 + zpow v v_inv 2 + 1 +
    zpow v v_inv (-2) + zpow v v_inv (-8) + zpow v v_inv (-10)

/-- Explicit quantum dimension of `G_2` 14-dim adjoint `V(omega_2)`:
    `q^9 + q^6 + q^5 + q^4 + q^3 + q + 2 + q^{-1} + q^{-3} + q^{-4} + q^{-5} + q^{-6} + q^{-9}`. -/
def qDimG2Adjoint {R : Type} [CommRing R] (v v_inv : R) : R :=
  zpow v v_inv 18 + zpow v v_inv 12 + zpow v v_inv 10 + zpow v v_inv 8 +
    zpow v v_inv 6 + zpow v v_inv 2 + 2 + zpow v v_inv (-2) + zpow v v_inv (-6) +
    zpow v v_inv (-8) + zpow v v_inv (-10) + zpow v v_inv (-12) + zpow v v_inv (-18)

theorem main :
    -- Part 1: Universal quantum integer and sl_2 Clebsch-Gordan identities
    (∀ (R : Type) [CommRing R] (v v_inv : R), v * v_inv = 1 →
      (∀ n : Nat, (v - v_inv) * qInt v v_inv n =
        zpow v v_inv (n : Int) - zpow v v_inv (-(n : Int))) ∧
      (∀ n : Nat, qInt (1 : R) 1 n = (n : R)) ∧
      (∀ n : Nat, qInt v_inv v n = qInt v v_inv n) ∧
      (∀ m n : Nat, n ≤ m →
        qInt v v_inv m * qInt v v_inv n =
          finSum n (fun j => qInt v v_inv (m + n - 1 - 2 * j)))) ∧
    -- Part 2: General Type A_2 (sl_3) quantum Weyl dimension formula for all (a, b)
    (∀ (R : Type) [CommRing R] (v v_inv : R), v * v_inv = 1 →
      ∀ a b : Nat,
        weylDen rootA2 v v_inv * qDimA2 v v_inv a b = weylNum rootA2 v v_inv a b ∧
        2 * qDimA2 (1 : R) 1 a b = (((a + 1) * (b + 1) * (a + b + 2) : Nat) : R)) ∧
    -- Part 3: Type B_2 (Kuperberg B_2 spider) spinor, vector, and adjoint quantum dimensions
    (∀ (R : Type) [CommRing R] (v v_inv : R), v * v_inv = 1 →
      weylDen rootB2 v v_inv * qDimB2Spinor v v_inv = weylNum rootB2 v v_inv 1 0 ∧
      qDimB2Spinor (1 : R) 1 = 4 ∧
      weylDen rootB2 v v_inv * qDimB2Vector v v_inv = weylNum rootB2 v v_inv 0 1 ∧
      qDimB2Vector (1 : R) 1 = 5 ∧
      weylDen rootB2 v v_inv * qDimB2Adjoint v v_inv = weylNum rootB2 v v_inv 2 0 ∧
      qDimB2Adjoint (1 : R) 1 = 10) ∧
    -- Part 4: Type G_2 (Kuperberg G_2 spider & mo-49051) fundamental and adjoint quantum dimensions
    (∀ (R : Type) [CommRing R] (v v_inv : R), v * v_inv = 1 →
      weylDen rootG2 v v_inv * qDimG2Fund v v_inv = weylNum rootG2 v v_inv 1 0 ∧
      qDimG2Fund (1 : R) 1 = 7 ∧
      weylDen rootG2 v v_inv * qDimG2Adjoint v v_inv = weylNum rootG2 v v_inv 0 1 ∧
      qDimG2Adjoint (1 : R) 1 = 14) := by
  sorry

end OMA.S_mo_49051
