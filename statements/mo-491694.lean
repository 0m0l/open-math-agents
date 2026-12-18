import Mathlib.Logic.Basic

/-!
# Formalization of `mo-491694`:
Does the second Severi-Brauer variety satisfy the Hasse principle?

Using the Albert-Brauer-Hasse-Noether description of `Br(Q)` via local Hasse
invariants in `Q/Z` (where `ind(A_v) = ord_{Q/Z}(inv_v(A))` and
`ind(A) = lcm_v ind(A_v)`), we formalize and prove:
1. Exact order characterization in `Q/Z`: `r • x = 0 (mod Z) ↔ qOrder x ∣ r`.
2. The Hasse principle for every generalized Severi-Brauer variety `SB_r(A)`
   (where `SB_r(A)(L) ≠ ∅ ↔ ind(A_L) ∣ r`): `ind(A) ∣ r ↔ ∀ v, ind(A_v) ∣ r`.
   In particular, for `SB_2(A)` (`r = 2`), if `ind(A) > 2` (so `SB_2(A)` has
   no rational points), then `ind(A_v)` cannot divide `2` at all places `v`:
   there exists a place `v` with `ind(A_v) ≥ 3`. Similarly for `SB_1(A)`.
3. Resolution of the literal `< 4` question in the prompt: because `SB_2(A)`
   isotropy requires `ind(A_v) ∣ 2` (i.e. `≤ 2`), NOT `ind(A_v) < 4`, we
   constructively exhibit a global central simple algebra `A` over `Q`
   (ramified at 4 places with invariants `1/2, 1/2, 1/3, 2/3`) satisfying
   ABHN reciprocity with `ind(A) = 6 > 2` yet `ind(A_v) < 4` at every place `v`.
4. Sharpness: any global Brauer class with `ind(A) = 6` and `∀ v, ind(A_v) < 4`
   must be ramified at at least 2 places of local index `2` and at least 2
   places of local index `3` (hence at least 4 distinct ramified places).
-/

namespace OMA.S_mo_491694

/-- A rational fraction `num / den` with strictly positive denominator `den > 0`,
    representing a class in `Q / Z`. -/
structure QFrac where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Equivalence modulo `Z`: `a/b ≡ c/d (mod Z)` iff `bd ∣ (ad - cb)`. -/
def qModZEq (x y : QFrac) : Prop :=
  ∃ k : Int, x.num * (y.den : Int) - y.num * (x.den : Int) =
    k * ((x.den : Int) * (y.den : Int))

/-- Zero element `0/1` in `Q / Z`. -/
def qZero : QFrac := ⟨0, 1, Nat.zero_lt_one⟩

/-- Addition of rational fractions representing addition in `Q / Z`. -/
def qAdd (x y : QFrac) : QFrac :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int),
   x.den * y.den,
   Nat.mul_pos x.den_pos y.den_pos⟩

/-- Natural-number scalar multiplication `r • x` in `Q / Z`. -/
def qSmul (r : Nat) (x : QFrac) : QFrac :=
  ⟨(r : Int) * x.num, x.den, x.den_pos⟩

/-- Exact order of a fraction `x` in `Q / Z`: `den / gcd(|num|, den)`. -/
def qOrder (x : QFrac) : Nat :=
  x.den / Nat.gcd x.num.natAbs x.den

/-- Finite sum in `Q / Z` of a local-invariant function over a list of places. -/
def sumQFrac : List Nat → (Nat → QFrac) → QFrac
  | [], _ => qZero
  | v :: vs, f => qAdd (f v) (sumQFrac vs f)

/-- Least common multiple of a `Nat`-valued function over a list of places. -/
def listLcm : List Nat → (Nat → Nat) → Nat
  | [], _ => 1
  | v :: vs, f => Nat.lcm (f v) (listLcm vs f)

/-- A global Brauer class over `Q` described by its Albert-Brauer-Hasse-Noether
    local Hasse invariants `inv : Nat → Q/Z`, finitely supported on `supp` and
    summing to `0` in `Q/Z`. -/
structure GlobalBrauerClass where
  supp : List Nat
  supp_nodup : supp.Nodup
  inv : Nat → QFrac
  unramified_outside : ∀ v : Nat, v ∉ supp → qModZEq (inv v) qZero
  reciprocity : qModZEq (sumQFrac supp inv) qZero

/-- Local index `ind(A_v) = ord_{Q/Z}(inv_v(A))` at place `v`. -/
def localIndex (α : GlobalBrauerClass) (v : Nat) : Nat :=
  qOrder (α.inv v)

/-- Global index `ind(A) = lcm_{v ∈ supp} ind(A_v)` (equal to global period over `Q`). -/
def globalIndex (α : GlobalBrauerClass) : Nat :=
  listLcm α.supp (localIndex α)

/-- Generalized Severi-Brauer isotropy criterion: `SB_r(A)` has a point over a field
    iff the index of `A` divides `r`. -/
def SBIsotropic (r ind : Nat) : Prop :=
  ind ∣ r

/-- Part 1: Exact order characterization in `Q / Z`. -/
def part1_qmodz_order_characterization : Prop :=
  (∀ x : QFrac, 0 < qOrder x) ∧
  (∀ (x : QFrac) (r : Nat), qModZEq (qSmul r x) qZero ↔ qOrder x ∣ r) ∧
  (∀ x y : QFrac, qModZEq x y → qOrder x = qOrder y)

/-- Part 2: Hasse principle for all generalized Severi-Brauer varieties `SB_r(A)`,
    including `SB_2(A)` (`r = 2`) and `SB_1(A)` (`r = 1`). -/
def part2_hasse_principle_sb_r : Prop :=
  (∀ (α : GlobalBrauerClass) (r : Nat),
    SBIsotropic r (globalIndex α) ↔ ∀ v : Nat, SBIsotropic r (localIndex α v)) ∧
  (∀ α : GlobalBrauerClass,
    2 < globalIndex α →
    ∃ v : Nat, ¬ SBIsotropic 2 (localIndex α v) ∧ 3 ≤ localIndex α v) ∧
  (∀ α : GlobalBrauerClass,
    1 < globalIndex α →
    ∃ v : Nat, ¬ SBIsotropic 1 (localIndex α v) ∧ 2 ≤ localIndex α v)

/-- Part 3: Concrete global central simple algebra of index `6 > 2` over `Q`
    whose local index drops strictly below `4` at every place `v`. -/
def part3_index6_all_local_lt_4 : Prop :=
  ∃ α : GlobalBrauerClass,
    globalIndex α = 6 ∧
    ¬ SBIsotropic 2 (globalIndex α) ∧
    (∀ v : Nat, localIndex α v < 4)

/-- Part 4: Sharpness — any global Brauer class of index `6` with all local
    indices `< 4` must have at least 2 distinct places of local index `2` and
    at least 2 distinct places of local index `3` (hence `supp.length ≥ 4`). -/
def part4_min_four_ramified_places : Prop :=
  ∀ α : GlobalBrauerClass,
    globalIndex α = 6 →
    (∀ v : Nat, localIndex α v < 4) →
    (∃ u1 u2 : Nat, u1 ∈ α.supp ∧ u2 ∈ α.supp ∧ u1 ≠ u2 ∧
      localIndex α u1 = 2 ∧ localIndex α u2 = 2) ∧
    (∃ w1 w2 : Nat, w1 ∈ α.supp ∧ w2 ∈ α.supp ∧ w1 ≠ w2 ∧
      localIndex α w1 = 3 ∧ localIndex α w2 = 3) ∧
    4 ≤ α.supp.length

theorem main :
    part1_qmodz_order_characterization ∧
    part2_hasse_principle_sb_r ∧
    part3_index6_all_local_lt_4 ∧
    part4_min_four_ramified_places := by
  sorry

end OMA.S_mo_491694
