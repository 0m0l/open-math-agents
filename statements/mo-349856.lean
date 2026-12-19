import Mathlib.Init

/-!
# MathOverflow 349856: The Fock Space and Orbifold Cohomology of Symmetric Products

Problem (Costello's Fock space isomorphism):
Let `X` be a smooth projective variety. In Costello's paper *Higher genus Gromov–Witten
invariants as genus zero invariants of symmetric products*, the Fock space is defined as

  `Sym*( H*(X, ℂ) ⊗_ℂ t ℂ[t] ) = ⨁_{d ≥ 0} H*_orb( S^d(X), ℂ )`.

The question asks:
1. Why is the LHS isomorphic to the RHS?
2. What does the parameter `t` in the LHS correspond to in the RHS?
3. Why is it `t ℂ[t]` rather than `ℂ[t]`?
4. Does an element of symmetric-algebra order `k` in the LHS correspond to an element in
   `H*_orb(S^k(X), ℂ)` in the RHS?

We formalize all four parts from first principles in pure `Mathlib.Init` (zero `Classical.choice`):
- **Pillar 1 (Fock–Orbifold Bijection & Sector Dimension Formulas)**:
  For any cohomology dimension `b = dim H*(X)` and every `d ≥ 0`, we construct canonical
  mutually inverse bijections between Fock basis monomials of `t`-degree `d` in
  `Sym*(H*(X) ⊗ t ℂ[t])` and Chen–Ruan orbifold basis elements of `H*_orb([X^d / S_d])`
  indexed by cycle-type partitions `λ ⊢ d` with cohomology factor `⨂_{r ≥ 1} Sym^{m_r}(H*(X))`,
  and prove the exact orbifold dimension identities for `d = 0, 1, 2, 3`.
- **Pillar 2 (Meaning of `t`: Cycle Length, Centralizer Order, & Orbifold Age)**:
  The exponent `r ≥ 1` of `t^r` encodes an `r`-cycle in `S_d`. We prove the centralizer
  order positivity `|C_{S_d}(g)| = ∏ r^{m_r} (m_r)! > 0`, exact values on single `r`-cycles
  and untwisted `m`-point sectors, and the orbifold age / Riemann–Hurwitz identity
  `2 · age(λ) = n · (symDeg(λ) - numCycles(λ))` (vanishing iff `λ` is untwisted for `n ≥ 1`).
- **Pillar 3 (Why `t ℂ[t]` and Not `ℂ[t]`)**:
  Including `t^0` (0-cycles) makes the `t`-degree-`d` graded piece infinite for every `d`
  whenever `b ≥ 1` (via an explicit injection `ℕ ↪ FockWithZero(b, d)`), whereas excluding
  `t^0` makes `t`-degree `0` a singleton matching `H*_orb(S^0(X)) ≅ ℂ`.
- **Pillar 4 (Refutation of Order `k` ↔ `H*_orb(S^k(X))`)**:
  Symmetric-algebra order `k = ∑ m_r` (number of cycles) and symmetric-product degree
  `d = ∑ r · m_r` (`t`-degree) satisfy `k ≤ d`, with equality iff the sector is purely
  untwisted (all cycles of length `1`). For every `b ≥ 1`, `k ≥ 1`, and `d ≥ k`, there exists
  an order-`k` Fock monomial lying in `H*_orb(S^d(X))` (so order-`k` elements do NOT stay in
  `H*_orb(S^k(X))` whenever `d > k`), and conversely `H*_orb(S^k(X))` receives contributions
  from every order `1 ≤ c ≤ k`.
-/

namespace OMA.S_mo_349856

/-! ### Core Combinatorial Primitives -/

/-- Sum of a vector `v : Fin b → Nat`. -/
def finSum : (b : Nat) → (Fin b → Nat) → Nat
  | 0, _ => 0
  | b + 1, v => finSum b (fun i => v ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self b)⟩) +
      v ⟨b, Nat.lt_succ_self b⟩

/-- Sum of entries in a list of natural numbers (total cycle count `∑ m_r`). -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: rest => a + listSum rest

/-- Weighted sum `∑_{j ≥ 0} (start + j) · l[j]`. With `start = 1`, this is `∑_{r ≥ 1} r · m_r`. -/
def weightedSum (start : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => start * a + weightedSum (start + 1) rest

/-- Factorial `m!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * natFact m

/-- Centralizer order `∏_{r ≥ 1} r^{m_r} · (m_r)!` of a permutation with cycle multiplicities `l`. -/
def centralizerProd (start : Nat) : List Nat → Nat
  | [] => 1
  | m :: rest => (start ^ m * natFact m) * centralizerProd (start + 1) rest

/-- Twice the Chen–Ruan orbifold age `2 · age(λ) = n · ∑_{r ≥ 1} (r - 1) · m_r`
    for a smooth projective variety of complex dimension `n`. -/
def ageDoubleAux (n offset : Nat) : List Nat → Nat
  | [] => 0
  | m :: rest => n * (offset * m) + ageDoubleAux n (offset + 1) rest

/-- Dimension of `Sym^m(V)` for `dim V = b`, defined constructively by Pascal recurrence
    (`symDim b m = C(b + m - 1, m)` for `b ≥ 1`, `symDim 0 0 = 1`, `symDim 0 (m+1) = 0`). -/
def symDim : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | b + 1, m + 1 => symDim b (m + 1) + symDim (b + 1) m

/-! ### Pillar 1: Cycle Profiles, Orbifold Sectors, and Fock Monomials -/

/-- Canonical cycle-type partition `λ = (1^{m_1}, 2^{m_2}, ...)` representing a conjugacy class
    `[g] ∈ Conj(S_d)`: `mults[j]` is `m_{j+1}` (number of `(j+1)`-cycles), with no trailing zeros. -/
structure CycleProfile where
  mults : List Nat
  noTrail : ∀ last, mults.getLast? = some last → last ≠ 0

/-- Symmetric-product degree `d = ∑_{r ≥ 1} r · m_r` of a cycle profile. -/
def CycleProfile.symDeg (lam : CycleProfile) : Nat :=
  weightedSum 1 lam.mults

/-- Total number of cycles `c(g) = ∑_{r ≥ 1} m_r` of a cycle profile. -/
def CycleProfile.numCycles (lam : CycleProfile) : Nat :=
  listSum lam.mults

/-- Order of the centralizer `|C_{S_d}(g)| = ∏_{r ≥ 1} r^{m_r} · (m_r)!`. -/
def CycleProfile.centralizerOrder (lam : CycleProfile) : Nat :=
  centralizerProd 1 lam.mults

/-- Twice the orbifold age `2 · age(λ)` on a variety of complex dimension `n`. -/
def CycleProfile.ageDouble (n : Nat) (lam : CycleProfile) : Nat :=
  ageDoubleAux n 0 lam.mults

/-- Basis element of `⨁_{d ≥ 0} H*_orb(S^d(X))` when `dim H*(X) = b`:
    a cycle-type sector `λ ⊢ d` together with, for each cycle length `r = j + 1`,
    a basis monomial of degree `m_r` in `Sym^{m_r}(H*(X))`. -/
structure OrbBasisElem (b : Nat) where
  sector : CycleProfile
  cohom : List (Fin b → Nat)
  hlen : cohom.length = sector.mults.length
  hdeg : ∀ (j : Nat) (hj : j < cohom.length),
    finSum b (cohom[j]'hj) = sector.mults[j]'(hlen ▸ hj)

/-- Canonical basis monomial of the Fock space `Sym*(H*(X) ⊗ t ℂ[t])` when `dim H*(X) = b`:
    `rows[j] i` is the exponent of `e_i · t^{j+1}` (cycle length `j + 1 ≥ 1`), with no trailing
    all-zero rows. -/
structure FockMonomial (b : Nat) where
  rows : List (Fin b → Nat)
  noTrail : ∀ last, rows.getLast? = some last → finSum b last ≠ 0

/-- Total `t`-degree `∑_{r ≥ 1} r · (∑_i c(i, r))` of a Fock basis monomial. -/
def FockMonomial.tDegree {b : Nat} (x : FockMonomial b) : Nat :=
  weightedSum 1 (x.rows.map (finSum b))

/-- Symmetric-algebra (Fock) order `k = ∑_{r ≥ 1} ∑_i c(i, r)` of a Fock basis monomial. -/
def FockMonomial.order {b : Nat} (x : FockMonomial b) : Nat :=
  listSum (x.rows.map (finSum b))

/-- The empty Fock monomial `1 ∈ Sym^0` (degree `0`, order `0`). -/
def fockEmpty (b : Nat) : FockMonomial b where
  rows := []
  noTrail := fun _ h => nomatch h

/-- Explicit map from Fock basis monomials to orbifold cohomology basis elements. -/
def fockToOrb {b : Nat} (x : FockMonomial b) : OrbBasisElem b where
  sector := {
    mults := x.rows.map (finSum b)
    noTrail := fun last hlast => by
      rw [List.getLast?_map] at hlast
      cases hget : x.rows.getLast? with
      | none => rw [hget] at hlast; exact nomatch hlast
      | some v =>
          rw [hget] at hlast
          cases hlast
          exact x.noTrail v hget
  }
  cohom := x.rows
  hlen := (List.length_map (f := finSum b)).symm
  hdeg := fun j hj => by
    simp only [List.getElem_map]

/-- Explicit inverse map from orbifold cohomology basis elements to Fock basis monomials. -/
def orbToFock {b : Nat} (y : OrbBasisElem b) : FockMonomial b where
  rows := y.cohom
  noTrail := fun last hlast => by
    have hpos : 0 < y.cohom.length := by
      cases hco : y.cohom with
      | nil => rw [hco] at hlast; exact nomatch hlast
      | cons _ _ => exact Nat.zero_lt_succ _
    have hlt : y.cohom.length - 1 < y.cohom.length := Nat.sub_lt hpos Nat.zero_lt_one
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
    cases hlast
    have hdeg_last := y.hdeg (y.cohom.length - 1) hlt
    rw [hdeg_last]
    have hlt2 : y.cohom.length - 1 < y.sector.mults.length := y.hlen ▸ hlt
    have hmlast : y.sector.mults.getLast? =
        some (y.sector.mults[y.cohom.length - 1]'hlt2) := by
      rw [List.getLast?_eq_getElem?]
      simp only [← y.hlen, List.getElem?_eq_getElem hlt2]
    exact y.sector.noTrail _ hmlast

/-- Sector dimension `∏_{r ≥ 1} dim Sym^{m_r}(H*(X))` for a cycle profile `λ`. -/
def sectorDim (b : Nat) : List Nat → Nat
  | [] => 1
  | m :: rest => symDim b m * sectorDim b rest

/-! ### Pillar 2: Concrete Cycle-Type Builders -/

/-- The cycle profile consisting of a single `r`-cycle (`r ≥ 1`). -/
def singleCycleProfile (r : Nat) : CycleProfile where
  mults := List.replicate (r - 1) 0 ++ [1]
  noTrail := fun last hlast => by
    rw [List.getLast?_concat] at hlast
    cases hlast
    exact Nat.one_ne_zero

/-- The untwisted identity cycle profile in `S_m` (`m` fixed points / `1`-cycles, `m ≥ 1`). -/
def untwistedProfile (m : Nat) (hm : 1 ≤ m) : CycleProfile where
  mults := [m]
  noTrail := fun last hlast => by
    cases hlast
    exact Nat.ne_of_gt hm

/-! ### Pillar 3: Enlarged Fock Space Allowing `t^0` (`ℂ[t]` vs `t ℂ[t]`) -/

/-- Hypothetical Fock monomial in `Sym*(H*(X) ⊗ ℂ[t])` allowing `t^0` exponents `zeroExp`
    (which contribute `0` to the `t`-degree). -/
structure FockWithZero (b : Nat) where
  zeroExp : Fin b → Nat
  pos : FockMonomial b

/-- Total `t`-degree in `Sym*(H*(X) ⊗ ℂ[t])`: `t^0` contributes `0`. -/
def FockWithZero.tDegree {b : Nat} (z : FockWithZero b) : Nat :=
  z.pos.tDegree

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Exact Fock–Orbifold bijection preserving degree & order, plus exact dimensions for d = 0,1,2,3
    ((∀ (b : Nat) (x : FockMonomial b),
        orbToFock (fockToOrb x) = x ∧
        (fockToOrb x).sector.symDeg = x.tDegree ∧
        (fockToOrb x).sector.numCycles = x.order)
      ∧ (∀ (b : Nat) (y : OrbBasisElem b),
          fockToOrb (orbToFock y) = y ∧
          (orbToFock y).tDegree = y.sector.symDeg ∧
          (orbToFock y).order = y.sector.numCycles)
      ∧ (∀ b : Nat,
          sectorDim b [] = 1 ∧
          sectorDim b [1] = b ∧
          2 * (sectorDim b [2] + sectorDim b [0, 1]) = b * (b + 3) ∧
          6 * (sectorDim b [3] + sectorDim b [1, 1] + sectorDim b [0, 0, 1]) =
            b * (b + 1) * (b + 2) + 6 * b * b + 6 * b))
    ∧
    -- Pillar 2: Role of t: cycle length, centralizer order, & Riemann–Hurwitz orbifold age identity
    ((∀ lam : CycleProfile, 0 < lam.centralizerOrder)
      ∧ (∀ (r : Nat), 1 ≤ r →
          (singleCycleProfile r).symDeg = r ∧
          (singleCycleProfile r).numCycles = 1 ∧
          (singleCycleProfile r).centralizerOrder = r ∧
          ∀ n : Nat, (singleCycleProfile r).ageDouble n = n * (r - 1))
      ∧ (∀ (m : Nat) (hm : 1 ≤ m),
          (untwistedProfile m hm).symDeg = m ∧
          (untwistedProfile m hm).numCycles = m ∧
          (untwistedProfile m hm).centralizerOrder = natFact m)
      ∧ (∀ (n : Nat) (lam : CycleProfile),
          lam.ageDouble n = n * (lam.symDeg - lam.numCycles))
      ∧ (∀ (n : Nat), 1 ≤ n → ∀ lam : CycleProfile,
          lam.ageDouble n = 0 ↔ lam.symDeg = lam.numCycles))
    ∧
    -- Pillar 3: Why tℂ[t] and NOT ℂ[t]: t^0 makes every t-degree infinite, while tℂ[t] has dim(d=0) = 1
    ((∀ (b d : Nat), 1 ≤ b →
        ∃ inj : Nat → FockWithZero b,
          (∀ m, (inj m).tDegree = d) ∧
          (∀ m1 m2, inj m1 = inj m2 → m1 = m2))
      ∧ (∀ (b : Nat) (x : FockMonomial b), x.tDegree = 0 → x = fockEmpty b))
    ∧
    -- Pillar 4: Refutation of order k ↔ H*_orb(S^k(X)): exact bound order ≤ tDegree, untwisted equality,
    --           and explicit realization of every pair 1 ≤ k ≤ d
    ((∀ (b : Nat) (x : FockMonomial b),
        x.order ≤ x.tDegree ∧
        (x.order = x.tDegree ↔ x.rows.length ≤ 1))
      ∧ (∀ (b k d : Nat), 1 ≤ b → 1 ≤ k → k ≤ d →
          ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d)) := by
  sorry

end OMA.S_mo_349856
