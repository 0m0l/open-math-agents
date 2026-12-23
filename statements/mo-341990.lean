import Mathlib.Algebra.Group.Defs

namespace OMA.S_mo_341990

/-- Integer polynomials `ℤ[q]` represented by their coefficient sequences `Nat → Int`. -/
abbrev IntPoly := Nat → Int

def polyZero : IntPoly := fun _ => 0

def polyOne : IntPoly := fun i => if i == 0 then 1 else 0

def polyQ : IntPoly := fun i => if i == 1 then 1 else 0

def polyAdd (P Q : IntPoly) : IntPoly := fun i => P i + Q i

def polySub (P Q : IntPoly) : IntPoly := fun i => P i - Q i

/-- Finite sum `f 0 + ... + f (n - 1)` of integer polynomials. -/
def polyFinSum : Nat → (Nat → IntPoly) → IntPoly
  | 0, _ => polyZero
  | n + 1, f => polyAdd (polyFinSum n f) (f n)

/-- Cauchy multiplication of polynomials in `ℤ[q]`. -/
def polyMul (P Q : IntPoly) : IntPoly :=
  fun n =>
    let rec go : Nat → Int
      | 0 => P 0 * Q n
      | k + 1 => go k + P (k + 1) * Q (n - (k + 1))
    go n

/-- Degree-`d` reciprocal `q^d · P(q⁻¹)` of a polynomial `P` of degree at most `d`. -/
def polyRev (d : Nat) (P : IntPoly) : IntPoly :=
  fun i => if i ≤ d then P (d - i) else 0

/-- `P` has degree at most `k` (all coefficients above `k` vanish). -/
def polyDegLe (P : IntPoly) (k : Nat) : Prop :=
  ∀ i, k < i → P i = 0

/-- Coefficientwise non-negativity of a polynomial. -/
def polyNonneg (P : IntPoly) : Prop :=
  ∀ i, 0 ≤ P i

/-- Coefficientwise order `P ≤ Q` on `ℤ[q]`. -/
def polyCoeffLe (P Q : IntPoly) : Prop :=
  ∀ i, P i ≤ Q i

/-- Elements of the dihedral Coxeter group `I_2(m)` (`m ≥ 3`):
`(0, false)` is the identity `e`; `(k, false)` and `(k, true)` for `1 ≤ k < m`
are the two alternating words of length `k` ending in `s` and `t` respectively;
`(m, false)` is the longest element `w_0`. -/
structure DihedralElem (m : Nat) where
  len : Nat
  side : Bool
  len_le : len ≤ m
  side_zero : len = 0 → side = false
  side_top : len = m → side = false

/-- Bruhat order on `I_2(m)`: `x ≤ w` iff `x = w` or `ℓ(x) < ℓ(w)`. -/
def dihedralBruhatLe {m : Nat} (x w : DihedralElem m) : Prop :=
  x = w ∨ x.len < w.len

/-- Right multiplication by simple generator `g` (`false` = `s`, `true` = `t`) in `I_2(m)`. -/
def dihedralMulGen (m : Nat) (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool) : DihedralElem m :=
  have hle := x.len_le
  if h0 : x.len = 0 then
    ⟨1, g, by omega, fun h => by omega, fun h => by omega⟩
  else if hm' : x.len = m then
    ⟨m - 1, !g, by omega, fun h => by omega, fun h => by omega⟩
  else if x.side == g then
    if h1 : x.len = 1 then
      ⟨0, false, by omega, fun _ => rfl, fun h => by omega⟩
    else
      ⟨x.len - 1, !g, by omega, fun h => by omega, fun h => by omega⟩
  else
    if htop : x.len + 1 = m then
      ⟨m, false, by omega, fun h => by omega, fun _ => rfl⟩
    else
      ⟨x.len + 1, g, by omega, fun h => by omega, fun h => by omega⟩

/-- Sum of `F z` over all `z` in the Bruhat interval `(x, w]` of `I_2(m)`. -/
def dihedralIntervalSum (m : Nat) (x w : DihedralElem m)
    (F : DihedralElem m → IntPoly) : IntPoly :=
  if hlt : x.len < w.len then
    polyAdd
      (polyFinSum (w.len - x.len - 1) (fun j =>
        let k := x.len + 1 + j
        if hk : k < m then
          polyAdd
            (F ⟨k, false, by omega, fun h => by omega, fun h => by omega⟩)
            (F ⟨k, true, by omega, fun h => by omega, fun h => by omega⟩)
        else polyZero))
      (F w)
  else polyZero

/-- Permutations of `{0, 1, 2, 3}` (the Coxeter group `S_4` of type `A_3`),
indexed by `Fin 24` via a canonical enumeration of all 24 permutations. -/
def s4Tuple (u : Fin 24) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match u.val with
  | 0  => (0, 1, 2, 3)
  | 1  => (0, 1, 3, 2)
  | 2  => (0, 2, 1, 3)
  | 3  => (0, 2, 3, 1)
  | 4  => (0, 3, 1, 2)
  | 5  => (0, 3, 2, 1)
  | 6  => (1, 0, 2, 3)
  | 7  => (1, 0, 3, 2)
  | 8  => (1, 2, 0, 3)
  | 9  => (1, 2, 3, 0)
  | 10 => (1, 3, 0, 2)
  | 11 => (1, 3, 2, 0)
  | 12 => (2, 0, 1, 3)
  | 13 => (2, 0, 3, 1)
  | 14 => (2, 1, 0, 3)
  | 15 => (2, 1, 3, 0)
  | 16 => (2, 3, 0, 1)
  | 17 => (2, 3, 1, 0)
  | 18 => (3, 0, 1, 2)
  | 19 => (3, 0, 2, 1)
  | 20 => (3, 1, 0, 2)
  | 21 => (3, 1, 2, 0)
  | 22 => (3, 2, 0, 1)
  | _  => (3, 2, 1, 0)

def s4Entry (u : Fin 24) (i : Fin 4) : Nat :=
  let t := s4Tuple u
  match i.val with
  | 0 => t.1.val
  | 1 => t.2.1.val
  | 2 => t.2.2.1.val
  | _ => t.2.2.2.val

/-- Coxeter length (inversion number) on `S_4`. -/
def s4Len (u : Fin 24) : Nat :=
  let a := s4Entry u 0
  let b := s4Entry u 1
  let c := s4Entry u 2
  let d := s4Entry u 3
  (if a > b then 1 else 0) + (if a > c then 1 else 0) + (if a > d then 1 else 0) +
  (if b > c then 1 else 0) + (if b > d then 1 else 0) + (if c > d then 1 else 0)

/-- Gale-Ehresmann Bruhat order on `S_4`: `x ≤ w` iff for every `i, j ∈ {0,1,2,3}`,
`#{a ≤ i | x(a) ≥ j} ≤ #{a ≤ i | w(a) ≥ j}`. -/
def s4BruhatCount (u : Fin 24) (i j : Nat) : Nat :=
  (if 0 ≤ i ∧ s4Entry u 0 ≥ j then 1 else 0) +
  (if 1 ≤ i ∧ s4Entry u 1 ≥ j then 1 else 0) +
  (if 2 ≤ i ∧ s4Entry u 2 ≥ j then 1 else 0) +
  (if 3 ≤ i ∧ s4Entry u 3 ≥ j then 1 else 0)

def s4BruhatLe (x w : Fin 24) : Bool :=
  (s4BruhatCount x 0 0 ≤ s4BruhatCount w 0 0) &&
  (s4BruhatCount x 0 1 ≤ s4BruhatCount w 0 1) &&
  (s4BruhatCount x 0 2 ≤ s4BruhatCount w 0 2) &&
  (s4BruhatCount x 0 3 ≤ s4BruhatCount w 0 3) &&
  (s4BruhatCount x 1 0 ≤ s4BruhatCount w 1 0) &&
  (s4BruhatCount x 1 1 ≤ s4BruhatCount w 1 1) &&
  (s4BruhatCount x 1 2 ≤ s4BruhatCount w 1 2) &&
  (s4BruhatCount x 1 3 ≤ s4BruhatCount w 1 3) &&
  (s4BruhatCount x 2 0 ≤ s4BruhatCount w 2 0) &&
  (s4BruhatCount x 2 1 ≤ s4BruhatCount w 2 1) &&
  (s4BruhatCount x 2 2 ≤ s4BruhatCount w 2 2) &&
  (s4BruhatCount x 2 3 ≤ s4BruhatCount w 2 3)

/-- Whether `v = u · s_k` (swapping adjacent positions `k` and `k + 1`) in `S_4`. -/
def s4IsRightMul (u v : Fin 24) (k : Fin 3) : Prop :=
  match k.val with
  | 0 => s4Entry v 0 = s4Entry u 1 ∧ s4Entry v 1 = s4Entry u 0 ∧
         s4Entry v 2 = s4Entry u 2 ∧ s4Entry v 3 = s4Entry u 3
  | 1 => s4Entry v 0 = s4Entry u 0 ∧ s4Entry v 1 = s4Entry u 2 ∧
         s4Entry v 2 = s4Entry u 1 ∧ s4Entry v 3 = s4Entry u 3
  | _ => s4Entry v 0 = s4Entry u 0 ∧ s4Entry v 1 = s4Entry u 1 ∧
         s4Entry v 2 = s4Entry u 3 ∧ s4Entry v 3 = s4Entry u 2

/-- Sum of `F z` over all `z` in the Bruhat interval `(x, w]` of `S_4`. -/
def s4IntervalSum (x w : Fin 24) (F : Fin 24 → IntPoly) : IntPoly :=
  polyFinSum 24 (fun n =>
    if h : n < 24 then
      let z : Fin 24 := ⟨n, h⟩
      if z ≠ x ∧ s4BruhatLe x z = true ∧ s4BruhatLe z w = true then F z else polyZero
    else polyZero)

/-- Complete formalization of Kazhdan-Lusztig polynomial uniqueness,
non-crystallographic dihedral monotonicity, and exact crystallographic `S_4`
positivity and strict monotonicity:

1. (Uniqueness & universal length-`≤ 2` monotonicity) For any `d ≥ 1` and
   `P, Q ∈ ℤ[q]` of degree at most `(d - 1) / 2`, equality of reciprocal
   differences `q^d P(q⁻¹) - P(q) = q^d Q(q⁻¹) - Q(q)` forces `P = Q`; in
   particular, for any Bruhat-like poset `(W, ℓ, ≤)` and any KL family `P_{x,w}`
   with `P_{x,w}(0) = 1` and `deg P_{x,w} ≤ (ℓ(w) - ℓ(x) - 1) / 2` for `x < w`,
   `P_{x,w} = 1` whenever `ℓ(w) - ℓ(x) ≤ 2`, so monotonicity holds on all
   intervals of length at most `2` in every Coxeter group.
2. (All dihedral Coxeter groups `I_2(m)`, `m ≥ 3` — including all
   non-crystallographic `I_2(5), I_2(7), ...`) There exist `R`-polynomials and
   `P`-polynomials on `I_2(m)` satisfying the exact Kazhdan-Lusztig `R`-recurrence
   and defining `P`-palindrome equation, with `P_{x,w} = 1` for all `x ≤ w`,
   hence positivity and full coefficientwise monotonicity `x ≤ y ≤ w → P_{y,w} ≤ P_{x,w}`.
3. (Exact crystallographic type `A_3 = S_4` with non-constant KL polynomials)
   There exist `R`-polynomials and `P`-polynomials on `S_4` satisfying the exact
   Kazhdan-Lusztig `R`-recurrence (for every right descent `s_k` of `w`), the
   exact defining `P`-palindrome equation, degree bound, positivity, and full
   coefficientwise monotonicity `x ≤ y ≤ w → P_{y,w} ≤ P_{x,w}`, with
   `P_{1324, 3412}(q) = 1 + q` and `P_{2143, 4231}(q) = 1 + q` strictly
   exceeding `P_{3412, 3412}(q) = 1`. -/
theorem main :
    (∀ (d : Nat) (P Q : IntPoly), 1 ≤ d →
      polyDegLe P ((d - 1) / 2) →
      polyDegLe Q ((d - 1) / 2) →
      polySub (polyRev d P) P = polySub (polyRev d Q) Q →
      P = Q) ∧
    (∀ (W : Type) (len : W → Nat) (ble : W → W → Prop) (P : W → W → IntPoly),
      (∀ x w, ble x w → x ≠ w → len x < len w) →
      (∀ x w, ble x w → P x w 0 = 1) →
      (∀ x w, ble x w → x = w → polyDegLe (P x w) 0) →
      (∀ x w, ble x w → x ≠ w → polyDegLe (P x w) ((len w - len x - 1) / 2)) →
      ∀ x y w, ble x y → ble y w → ble x w → len w - len x ≤ 2 →
        P x w = polyOne ∧ P y w = polyOne ∧ polyCoeffLe (P y w) (P x w)) ∧
    (∀ (m : Nat) (hm : 3 ≤ m),
      ∃ (R P : DihedralElem m → DihedralElem m → IntPoly),
        (∀ x w, ¬ dihedralBruhatLe x w → R x w = polyZero) ∧
        (∀ w, R w w = polyOne) ∧
        (∀ x w g, dihedralBruhatLe x w → x ≠ w →
          (dihedralMulGen m hm w g).len < w.len →
          if (dihedralMulGen m hm x g).len < x.len then
            R x w = R (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)
          else
            R x w = polyAdd
              (polyMul polyQ (R (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)))
              (polyMul (polySub polyQ polyOne) (R x (dihedralMulGen m hm w g)))) ∧
        (∀ w, P w w = polyOne) ∧
        (∀ x w, dihedralBruhatLe x w → x ≠ w →
          polyDegLe (P x w) ((w.len - x.len - 1) / 2) ∧
          polySub (polyRev (w.len - x.len) (P x w)) (P x w) =
            dihedralIntervalSum m x w (fun z => polyMul (R x z) (P z w))) ∧
        (∀ x w, dihedralBruhatLe x w → P x w = polyOne ∧ polyNonneg (P x w)) ∧
        (∀ x y w, dihedralBruhatLe x y → dihedralBruhatLe y w →
          polyCoeffLe (P y w) (P x w))) ∧
    (∃ (R P : Fin 24 → Fin 24 → IntPoly),
      (∀ x w, s4BruhatLe x w = false → R x w = polyZero) ∧
      (∀ w, R w w = polyOne) ∧
      (∀ x w k xs ws, s4BruhatLe x w = true → x ≠ w →
        s4IsRightMul x xs k → s4IsRightMul w ws k → s4Len ws < s4Len w →
        if s4Len xs < s4Len x then
          R x w = R xs ws
        else
          R x w = polyAdd
            (polyMul polyQ (R xs ws))
            (polyMul (polySub polyQ polyOne) (R x ws))) ∧
      (∀ w, P w w = polyOne) ∧
      (∀ x w, s4BruhatLe x w = true → x ≠ w →
        polyDegLe (P x w) ((s4Len w - s4Len x - 1) / 2) ∧
        polySub (polyRev (s4Len w - s4Len x) (P x w)) (P x w) =
          s4IntervalSum x w (fun z => polyMul (R x z) (P z w))) ∧
      (∀ x w, s4BruhatLe x w = true → polyNonneg (P x w)) ∧
      (∀ x y w, s4BruhatLe x y = true → s4BruhatLe y w = true →
        polyCoeffLe (P y w) (P x w)) ∧
      P ⟨2, by omega⟩ ⟨16, by omega⟩ = polyAdd polyOne polyQ ∧
      P ⟨7, by omega⟩ ⟨21, by omega⟩ = polyAdd polyOne polyQ ∧
      P ⟨16, by omega⟩ ⟨16, by omega⟩ = polyOne) := by
  sorry

end OMA.S_mo_341990
