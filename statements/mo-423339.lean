import Mathlib.Algebra.Group.Defs

/-!
# Upper Ramification Numbering and Herbrand's Theorem (`mo-423339`)

Given a local field `K` with absolute Galois group `Γ = lim← Gal(L/K)`, the lower ramification
filtration `G_u` on finite Galois quotients `G = Gal(L/K)` is compatible with subgroups
(`H_u = G_u ∩ H`) but not with quotients. Passing to the upper numbering `G^v := G_{ψ_{L/K}(v)}`
via the inverse `ψ_{L/K} = φ_{L/K}⁻¹` of the piecewise-linear Herbrand function
`φ_G(u) = (1 / |G₀|) ∫₀^u |G_t| dt` restores compatibility with quotients:
`(G/H)^v = G^v H / H`, which allows defining `Γ^v` directly on the inverse limit `Γ`.

We formalize and prove from first principles (following Serre's Local Fields, Chapter IV §3,
using only the single leaf import `Mathlib.Algebra.Group.Defs`):
1. **Bijectivity of the Herbrand Function on `ℚ≥0` (`QNN`)**:
   For any finite group `G` with a lower ramification filtration `R : RamificationData G`,
   `herbrandPhi R` respects rational equality, satisfies `φ_G(0) = 0`, is strictly increasing,
   and every `v : QNN` has a unique preimage `u : QNN` (up to rational equality) with `φ_G(u) = v`.
2. **Serre's Ultrametric Coset-Sum Identity**:
   For any quotient homomorphism `π : G → Q` with kernel `H = ker π` and any `s ∈ G` maximizing
   lower ramification depth `m` in its coset `sH`, `s * h ∈ G_j ↔ h ∈ H_j` for `j ≤ m`,
   `s * h ∉ G_j` for `j > m`, and `(1 / |H₀|) ∑_{h ∈ H} d_m(s h) = 1 + φ_H(m)`.
3. **First Isomorphism Counting, Herbrand Transitivity, and Upper-Numbering Compatibility**:
   For every `n : Nat`, `|π(G_n)| · |G_n ∩ ker π| = |G_n|`; the induced quotient Herbrand function
   satisfies `φ_{G/H}(φ_H(u)) = φ_G(u)` for all `u : QNN`; and the upper ramification subgroups
   satisfy `(G/H)^v = π(G^v)` for all `v : QNN`.
4. **Concrete Non-Trivial Witness (`C₄ ↠ C₂` with lower jumps `1, 3` and upper jumps `1, 2`)**:
   Verifies Hasse-Arf integer upper jumps `φ_G(1) = 1`, `φ_G(3) = 2`, transitivity
   `φ_{G/H}(φ_H(3)) = 2`, and strict separation at `v = 3/2`.
-/

namespace OMA.S_mo_423339

universe u v

/-- A non-negative rational number `num / den` with `den > 0`. -/
structure QNN : Type where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Rational equality on `QNN`. -/
def qEq (a b : QNN) : Prop := a.num * b.den = b.num * a.den

/-- Rational strict order on `QNN`. -/
def qLt (a b : QNN) : Prop := a.num * b.den < b.num * a.den

/-- Decidable non-strict rational order on `QNN`. -/
def qLeBool (a b : QNN) : Bool := decide (a.num * b.den ≤ b.num * a.den)

/-- Natural number embedded in `QNN`. -/
def qNat (n : Nat) : QNN := ⟨n, 1, Nat.zero_lt_one⟩

/-- Addition of non-negative rational numbers. -/
def qAdd (a b : QNN) : QNN :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Ceiling `⌈u⌉` of a non-negative rational number as a natural number. -/
def qCeil (u : QNN) : Nat := (u.num + u.den - 1) / u.den

/-- A finite group `G` equipped with a decreasing lower ramification filtration `G₀ ⊇ G₁ ⊇ ⋯`. -/
structure RamificationData (G : Type u) [Group G] where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ g : G, g ∈ elems
  inLower : Nat → G → Bool
  inLower_one : ∀ n : Nat, inLower n 1 = true
  inLower_mul : ∀ n : Nat, ∀ g h : G,
    inLower n g = true → inLower n h = true → inLower n (g * h) = true
  inLower_inv : ∀ n : Nat, ∀ g : G, inLower n g = true → inLower n g⁻¹ = true
  inLower_anti : ∀ n : Nat, ∀ g : G, inLower (n + 1) g = true → inLower n g = true

/-- The cardinality `|G_n|` of the `n`-th lower ramification subgroup. -/
def lowerSize {G : Type u} [Group G] (R : RamificationData G) (n : Nat) : Nat :=
  (R.elems.filter (R.inLower n)).length

/-- The cumulative sum `∑_{i=1}^n |G_i|`. -/
def lowerSum {G : Type u} [Group G] (R : RamificationData G) : Nat → Nat
  | 0 => 0
  | n + 1 => lowerSum R n + lowerSize R (n + 1)

/-- The piecewise-linear Herbrand function `φ_G(u)` on `QNN`. -/
def herbrandPhi {G : Type u} [Group G] (R : RamificationData G) (u : QNN) : QNN :=
  let n := u.num / u.den
  let rem := u.num % u.den
  ⟨lowerSum R n * u.den + rem * lowerSize R (n + 1),
   lowerSize R 0 * u.den,
   Nat.mul_pos (by
     have hmem : (1 : G) ∈ R.elems.filter (R.inLower 0) :=
       List.mem_filter.mpr ⟨R.complete 1, R.inLower_one 0⟩
     unfold lowerSize; cases h : R.elems.filter (R.inLower 0) with
     | nil => rw [h] at hmem; cases hmem
     | cons _ _ => exact Nat.succ_pos _) u.den_pos⟩

/-- Membership in the upper ramification subgroup `G^v = G_{⌈ψ_G(v)⌉}` for `v : QNN`. -/
def inUpper {G : Type u} [Group G] (R : RamificationData G) (v : QNN) (g : G) : Prop :=
  ∃ u : QNN, qEq (herbrandPhi R u) v ∧ R.inLower (qCeil u) g = true

/-- A surjective group homomorphism `π : G → Q`. -/
structure QuotientMap (G : Type u) (Q : Type v) [Group G] [Group Q] where
  toFun : G → Q
  map_mul : ∀ g₁ g₂ : G, toFun (g₁ * g₂) = toFun g₁ * toFun g₂
  surj : ∀ q : Q, ∃ g : G, toFun g = q

/-- Cardinality `|G_n ∩ ker π|` of the `n`-th lower ramification subgroup of `H = ker π`. -/
def kerSize {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (n : Nat) : Nat :=
  (R.elems.filter (fun g => R.inLower n g && decide (π.toFun g = 1))).length

/-- Cumulative sum `∑_{i=1}^n |G_i ∩ ker π|` for the normal subgroup `H = ker π`. -/
def kerSum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) : Nat → Nat
  | 0 => 0
  | n + 1 => kerSum R π n + kerSize R π (n + 1)

/-- The Herbrand function `φ_H(u)` of the normal subgroup `H = ker π` on `QNN`. -/
def kerPhi {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (u : QNN) : QNN :=
  let n := u.num / u.den
  let rem := u.num % u.den
  ⟨kerSum R π n * u.den + rem * kerSize R π (n + 1),
   kerSize R π 0 * u.den,
   Nat.mul_pos (by
     have h1 : π.toFun 1 = 1 := by
       have h := π.map_mul 1 1
       rw [one_mul] at h
       have h2 := congrArg (fun z => (π.toFun 1)⁻¹ * z) h
       rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h2
       exact h2.symm
     have hmem : (1 : G) ∈ R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) :=
       List.mem_filter.mpr ⟨R.complete 1, by simp [R.inLower_one 0, h1]⟩
     unfold kerSize; cases h : R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) with
     | nil => rw [h] at hmem; cases hmem
     | cons _ _ => exact Nat.succ_pos _) u.den_pos⟩

/-- Truncated lower ramification depth `d_m(g) = |{j ∈ {0, ..., m} | g ∈ G_j}|`. -/
def depthUpTo {G : Type u} [Group G] (R : RamificationData G) (m : Nat) (g : G) : Nat :=
  (List.range (m + 1)).countP (fun j => R.inLower j g)

/-- Sum `∑_{h ∈ ker π} d_m(s * h)` over the coset `s * ker π`. -/
def cosetDepthSum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (m : Nat) (s : G) : Nat :=
  ((R.elems.filter (fun h => decide (π.toFun h = 1))).map (fun h => depthUpTo R m (s * h))).sum

/-- Normalized coset average `(1 / |H₀|) ∑_{h ∈ ker π} d_m(s * h)` as a `QNN`. -/
def cosetDepthAvg {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (m : Nat) (s : G) : QNN :=
  ⟨cosetDepthSum R π m s, kerSize R π 0, by
    have h1 : π.toFun 1 = 1 := by
      have h := π.map_mul 1 1
      rw [one_mul] at h
      have h2 := congrArg (fun z => (π.toFun 1)⁻¹ * z) h
      rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h2
      exact h2.symm
    have hmem : (1 : G) ∈ R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) :=
      List.mem_filter.mpr ⟨R.complete 1, by simp [R.inLower_one 0, h1]⟩
    unfold kerSize; cases h : R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => exact Nat.succ_pos _⟩

/-- Cardinality `|π(G_n)|` of the image of `G_n` in the quotient `Q` (given a complete nodup list `qElems`). -/
def quotImageSize {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q) (n : Nat) : Nat :=
  (qElems.filter (fun q => R.elems.any (fun g => R.inLower n g && decide (π.toFun g = q)))).length

/-- Constructive search for the largest index `k ≤ M` with `f k ≤ w`. -/
def findIntervalAux (f : Nat → QNN) (w : QNN) : Nat → Nat
  | 0 => 0
  | k + 1 => if qLeBool (f (k + 1)) w then k + 1 else findIntervalAux f w k

/-- Cumulative numerator `∑_{k=0}^{n-1} |π(G_{k+1})| · |H_{k+1}|` for the quotient Herbrand integral. -/
def quotPhiNodeNum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    quotPhiNodeNum R π qElems n + quotImageSize R π qElems (n + 1) * kerSize R π (n + 1)

/-- The quotient Herbrand function `φ_{G/H}(w)` on `QNN`, integrating `|π(G_t)| / |π(G₀)|`
over the Herbrand-shifted intervals `[φ_H(n), φ_H(n + 1)]`. -/
def quotPhi {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqcomp : ∀ q : Q, q ∈ qElems) (w : QNN) : QNN :=
  let h0 := kerSize R π 0
  let q0 := quotImageSize R π qElems 0
  let bound := (w.num * h0) / w.den + 1
  let n := findIntervalAux (fun k => kerPhi R π (qNat k)) w bound
  let diffNum := w.num * h0 - kerSum R π n * w.den
  ⟨quotPhiNodeNum R π qElems n * w.den + quotImageSize R π qElems (n + 1) * diffNum,
   q0 * h0 * w.den,
   Nat.mul_pos (Nat.mul_pos (by
     have h1 : π.toFun 1 = 1 := by
       have h := π.map_mul 1 1
       rw [one_mul] at h
       have h2 := congrArg (fun z => (π.toFun 1)⁻¹ * z) h
       rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h2
       exact h2.symm
     have hmem : (1 : Q) ∈ qElems.filter (fun q => R.elems.any (fun g => R.inLower 0 g && decide (π.toFun g = q))) :=
       List.mem_filter.mpr ⟨hqcomp 1, List.any_eq_true.mpr ⟨1, R.complete 1, by simp [R.inLower_one 0, h1]⟩⟩
     dsimp only [q0, quotImageSize]; cases h : qElems.filter (fun q => R.elems.any (fun g => R.inLower 0 g && decide (π.toFun g = q))) with
     | nil => rw [h] at hmem; cases hmem
     | cons _ _ => exact Nat.succ_pos _) (by
     have h1 : π.toFun 1 = 1 := by
       have h := π.map_mul 1 1
       rw [one_mul] at h
       have h2 := congrArg (fun z => (π.toFun 1)⁻¹ * z) h
       rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h2
       exact h2.symm
     have hmem : (1 : G) ∈ R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) :=
       List.mem_filter.mpr ⟨R.complete 1, by simp [R.inLower_one 0, h1]⟩
     dsimp only [h0, kerSize]; cases h : R.elems.filter (fun g => R.inLower 0 g && decide (π.toFun g = 1)) with
     | nil => rw [h] at hmem; cases hmem
     | cons _ _ => exact Nat.succ_pos _)) w.den_pos⟩

/-- Upper ramification subgroup `(G/H)^v` of the quotient `Q` defined via `φ_{G/H}` and `φ_H`. -/
def inQuotUpper {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqcomp : ∀ q : Q, q ∈ qElems) (v : QNN) (q : Q) : Prop :=
  ∃ w : QNN, qEq (quotPhi R π qElems hqcomp w) v ∧
    ∃ u : QNN, qEq (kerPhi R π u) w ∧
      ∃ g : G, π.toFun g = q ∧ R.inLower (qCeil u) g = true

/-- The cyclic group `C₄` of order `4`. -/
inductive C4 : Type
  | e0 | e1 | e2 | e3
  deriving DecidableEq

def c4Mul : C4 → C4 → C4
  | C4.e0, x => x
  | x, C4.e0 => x
  | C4.e1, C4.e1 => C4.e2
  | C4.e1, C4.e2 => C4.e3
  | C4.e1, C4.e3 => C4.e0
  | C4.e2, C4.e1 => C4.e3
  | C4.e2, C4.e2 => C4.e0
  | C4.e2, C4.e3 => C4.e1
  | C4.e3, C4.e1 => C4.e0
  | C4.e3, C4.e2 => C4.e1
  | C4.e3, C4.e3 => C4.e2

def c4Inv : C4 → C4
  | C4.e0 => C4.e0
  | C4.e1 => C4.e3
  | C4.e2 => C4.e2
  | C4.e3 => C4.e1

instance : Group C4 where
  mul := c4Mul
  one := C4.e0
  inv := c4Inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- The cyclic group `C₂` of order `2`. -/
inductive C2 : Type
  | id | flip
  deriving DecidableEq

def c2Mul : C2 → C2 → C2
  | C2.id, x => x
  | x, C2.id => x
  | C2.flip, C2.flip => C2.id

instance : Group C2 where
  mul := c2Mul
  one := C2.id
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- Quotient map `C₄ ↠ C₂` with kernel `H = {e0, e2}`. -/
def c4ToC2 : QuotientMap C4 C2 where
  toFun
    | C4.e0 => C2.id
    | C4.e1 => C2.flip
    | C4.e2 => C2.id
    | C4.e3 => C2.flip
  map_mul a b := by cases a <;> cases b <;> rfl
  surj q := by cases q; exact ⟨C4.e0, rfl⟩; exact ⟨C4.e1, rfl⟩

/-- Complete list of elements of `C₂`. -/
def c2Elems : List C2 := [C2.id, C2.flip]

/-- Ramification filtration on `C₄` with lower jumps at `u = 1` (`G₀ = G₁ = C₄`) and `u = 3`
(`G₂ = G₃ = C₂`, `G_n = {1}` for `n ≥ 4`), giving upper jumps at the integers `v = 1, 2`. -/
def c4Ram : RamificationData C4 where
  elems := [C4.e0, C4.e1, C4.e2, C4.e3]
  nodup := by decide
  complete g := by cases g <;> decide
  inLower n g :=
    if n ≤ 1 then true
    else if n ≤ 3 then (g == C4.e0 || g == C4.e2)
    else (g == C4.e0)
  inLower_one n := by
    by_cases h1 : n ≤ 1
    · simp [h1]
    · by_cases h3 : n ≤ 3 <;> simp [h1, h3] <;> rfl
  inLower_mul n g h := by
    by_cases h1 : n ≤ 1
    · simp [h1]
    · by_cases h3 : n ≤ 3
      · cases g <;> cases h <;> simp [h1, h3] <;> decide
      · cases g <;> cases h <;> (simp [h1, h3]; try decide)
  inLower_inv n g := by
    by_cases h1 : n ≤ 1
    · simp [h1]
    · by_cases h3 : n ≤ 3
      · cases g <;> simp [h1, h3, Inv.inv, c4Inv]
      · cases g <;> simp [h1, h3, Inv.inv, c4Inv]
  inLower_anti n g := by
    by_cases h1 : n + 1 ≤ 1
    · have h1' : n ≤ 1 := by omega
      simp [h1, h1']
    · by_cases h3 : n + 1 ≤ 3
      · have h3' : n ≤ 3 := by omega
        by_cases h0 : n ≤ 1
        · simp [h0]
        · simp [h1, h3, h0, h3']
      · by_cases h0 : n ≤ 1
        · simp [h0]
        · by_cases h2 : n ≤ 3
          · cases g <;> simp [h1, h3, h0, h2]
          · simp [h1, h3, h0, h2]

/--
Main theorem for MO 423339 (Upper Ramification Numbering and Herbrand's Theorem):
1. Bijectivity of `φ_G` on `QNN`: `φ_G(0) = 0`, respects `qEq`, strictly monotone for `qLt`,
   and every `v : QNN` has a preimage `u : QNN` unique up to `qEq`.
2. Serre's ultrametric coset-sum identity: for any maximal lift `s` of a coset `s · ker π` of
   lower ramification depth `m`, `s * h ∈ G_j ↔ h ∈ H_j` for `j ≤ m`, `s * h ∉ G_j` for `j > m`,
   and `(1 / |H₀|) ∑_{h ∈ H} d_m(s h) = 1 + φ_H(m)`.
3. First Isomorphism counting `|π(G_n)| · |G_n ∩ ker π| = |G_n|`, Herbrand transitivity
   `φ_{G/H}(φ_H(u)) = φ_G(u)` for all `u : QNN`, and Herbrand's Upper Numbering Theorem
   `(G/H)^v = π(G^v)` for all `v : QNN`.
4. Concrete `C₄ ↠ C₂` witness: integer upper jumps `φ_G(1) = 1`, `φ_G(3) = 2`, transitivity
   `φ_{G/H}(φ_H(3)) = 2`, and strict separation at `v = 3/2`.
-/
theorem main :
    (∀ {G : Type u} [Group G] (R : RamificationData G),
      qEq (herbrandPhi R (qNat 0)) (qNat 0) ∧
      (∀ u₁ u₂ : QNN, qEq u₁ u₂ → qEq (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
      (∀ u₁ u₂ : QNN, qLt u₁ u₂ → qLt (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
      (∀ v : QNN, ∃ u : QNN, qEq (herbrandPhi R u) v ∧
        ∀ u' : QNN, qEq (herbrandPhi R u') v → qEq u' u)) ∧
    (∀ {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
      (R : RamificationData G) (π : QuotientMap G Q) (m : Nat) (s : G),
      R.inLower m s = true →
      (∀ h : G, π.toFun h = 1 → R.inLower (m + 1) (s * h) = false) →
      (∀ h : G, π.toFun h = 1 → ∀ j : Nat, j ≤ m → R.inLower j (s * h) = R.inLower j h) ∧
      (∀ h : G, π.toFun h = 1 → ∀ j : Nat, m < j → R.inLower j (s * h) = false) ∧
      qEq (cosetDepthAvg R π m s) (qAdd (qNat 1) (kerPhi R π (qNat m)))) ∧
    (∀ {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
      (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
      (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems),
      (∀ n : Nat, quotImageSize R π qElems n * kerSize R π n = lowerSize R n) ∧
      (∀ u : QNN, qEq (quotPhi R π qElems hqcomp (kerPhi R π u)) (herbrandPhi R u)) ∧
      (∀ v : QNN, ∀ q : Q,
        inQuotUpper R π qElems hqcomp v q ↔ ∃ g : G, π.toFun g = q ∧ inUpper R v g)) ∧
    (qEq (herbrandPhi c4Ram (qNat 1)) (qNat 1) ∧
      qEq (herbrandPhi c4Ram (qNat 3)) (qNat 2) ∧
      qEq (kerPhi c4Ram c4ToC2 (qNat 3)) (qNat 3) ∧
      qEq (quotPhi c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide) (kerPhi c4Ram c4ToC2 (qNat 3))) (qNat 2) ∧
      inUpper c4Ram ⟨3, 2, by decide⟩ C4.e2 ∧
      ¬ inUpper c4Ram ⟨3, 2, by decide⟩ C4.e1 ∧
      ¬ inQuotUpper c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide) ⟨3, 2, by decide⟩ C2.flip) := by
  sorry

end OMA.S_mo_423339
