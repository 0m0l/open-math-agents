import Mathlib

/-!
# MathOverflow 482721: charge in non-symmetric Hall–Littlewood expansions

Source: https://mathoverflow.net/questions/482721
The proposed charge is obtained from the ordinary tableau charge by a
shape- and weight-preserving bijection of semistandard tableaux. It must
give the stated expansion of every key polynomial in the specified
non-symmetric Hall–Littlewood polynomials for its right-key ideal.

Rows, columns, and letters start at zero. Fillings assign a letter to each
cell of a partition diagram. Right keys use the scanning construction with
bottom entries of the successive columns. Charge uses the usual charge
subwords of the row word, after sorting content by the crystal reflections
when necessary. A bijection on semistandard fillings extends by the identity
on the other fillings, so it is expressed as a permutation of all fillings
preserving the semistandard predicate and each semistandard weight.

Monomials are represented by their exponent lists and an exponent of t.
The Hecke formula is expanded on each monomial by a finite geometric sum.
Adjacent exchanges of strictly increasing parts sort a composition using a
shortest word; applying the Hecke operators in reverse gives its polynomial.
The subwords of this word give the Bruhat ideal of compositions, counted
once each, whose polynomials at t = 0 sum to the key.
The proposed expansion is equality at every monomial coefficient.
The asker posted an answer with a contradictory pair of key expansions.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_482721

def nextSwap (e : List ℕ) : Option ℕ :=
  (List.range (e.length - 1)).find? fun i => e[i]?.getD 0 < e[i + 1]?.getD 0

def swapParts (e : List ℕ) (i : ℕ) : List ℕ :=
  (e.set i (e[i + 1]?.getD 0)).set (i + 1) (e[i]?.getD 0)

def sortWithWord : ℕ → List ℕ → List ℕ × List ℕ
  | 0, e => (e, [])
  | n + 1, e => match nextSwap e with
    | none => (e, [])
    | some i =>
      let z := sortWithWord n (swapParts e i)
      (z.1, z.2 ++ [i])

def sortedWord (e : List ℕ) : List ℕ × List ℕ :=
  sortWithWord (e.length ^ 2) e

structure Term where
  exponents : List ℕ
  degree : ℕ
  coefficient : ℤ

def heckeMonomial (i : ℕ) (u : Term) : List Term :=
  let a := u.exponents[i]?.getD 0
  let b := u.exponents[i + 1]?.getD 0
  let hi := max a b
  let lo := min a b
  let c := if a < b then u.coefficient else -u.coefficient
  ⟨u.exponents, u.degree + 1, u.coefficient⟩ ::
    (List.range (hi - lo)).flatMap fun j =>
      let e := hi - j - 1
      let f := lo + j
      [⟨(u.exponents.set i (e + 1)).set (i + 1) f, u.degree + 1, c⟩,
       ⟨(u.exponents.set i e).set (i + 1) (f + 1), u.degree, -c⟩]

def hallTerms (e : List ℕ) : List Term :=
  let (lo, word) := sortedWord e
  word.foldl (fun p i => p.flatMap (heckeMonomial i)) [⟨lo, 0, 1⟩]

def hallCoeff (e x : List ℕ) (k : ℕ) : ℤ :=
  ((hallTerms e).map fun u =>
    if u.exponents = x ∧ u.degree = k then u.coefficient else 0).sum

def shiftedCoeff (e x : List ℕ) (k c : ℕ) : ℤ :=
  if c ≤ k then hallCoeff e x (k - c) else 0

def keyCoeff (e x : List ℕ) : ℤ :=
  let (lo, word) := sortedWord e
  let parts := word.foldl (fun prev i => (prev ++ prev.map (fun e => swapParts e i)).eraseDups) [lo]
  (parts.map fun p => hallCoeff p x 0).sum

def cells (shape : List ℕ) : List (ℕ × ℕ) :=
  shape.zipIdx.flatMap fun (k, i) => (List.range k).map (fun j => (i, j))

abbrev Filling (m : ℕ) (shape : List ℕ) := Fin (cells shape).length → Fin m

def cell (shape : List ℕ) (i : Fin (cells shape).length) : ℕ × ℕ :=
  (cells shape).get i

def semistandard {m : ℕ} {shape : List ℕ} (T : Filling m shape) : Bool :=
  (List.finRange (cells shape).length).all fun i =>
    (List.finRange (cells shape).length).all fun j =>
      let a := cell shape i
      let b := cell shape j
      ((a.1 != b.1) || decide (b.2 ≤ a.2) || decide (T i ≤ T j)) &&
      ((a.2 != b.2) || decide (b.1 ≤ a.1) || decide (T i < T j))

def rowWord {m : ℕ} {shape : List ℕ} (T : Filling m shape) : List ℕ :=
  (List.range shape.length).reverse.flatMap fun r =>
    ((List.finRange (cells shape).length).filter fun i => (cell shape i).1 == r).map
      fun i => (T i).val

def wordWeight (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun i => w.count i

def weight {m : ℕ} {shape : List ℕ} (T : Filling m shape) : List ℕ :=
  wordWeight m (rowWord T)

def unmatched (i : ℕ) (w : List ℕ) : List ℕ × List ℕ :=
  w.zipIdx.foldl (fun (low, high) (x, j) =>
    if x = i then
      if high.isEmpty then (j :: low, high) else (low, high.tail)
    else if x = i + 1 then (low, j :: high) else (low, high)) ([], [])

def reflectWord (w : List ℕ) (i : ℕ) : List ℕ :=
  let (low, high) := unmatched i w
  let raise := low.take (low.length - high.length)
  let lower := high.reverse.take (high.length - low.length)
  w.zipIdx.map fun (x, j) =>
    if raise.contains j then i + 1 else if lower.contains j then i else x

def chargePass : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | 0, _, _, _, w => (0, w)
  | fuel + 1, i, pos, c, w =>
    let next := w.filter fun z => z.1 == i
    match ((next.filter fun z => z.2 < pos).getLast?).or next.getLast? with
    | none => (0, w)
    | some j =>
      let c' := if j.2 < pos then c else c + 1
      let z := chargePass fuel (i + 1) j.2 c' (w.filter fun a => a.2 != j.2)
      (c' + z.1, z.2)

def chargePasses (m L : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | 0, _ => 0
  | k + 1, w =>
    let z := chargePass m 0 L 0 w
    z.1 + chargePasses m L k z.2

def charge {m : ℕ} {shape : List ℕ} (T : Filling m shape) : ℕ :=
  let w := rowWord T
  let switches := (sortedWord (wordWeight m w)).2.reverse
  let u := switches.foldl reflectWord w
  chargePasses m u.length u.length u.zipIdx

def scanTail : ℕ → List (List ℕ) → ℕ × List (List ℕ)
  | a, [] => (a, [])
  | a, [] :: cols =>
    let z := scanTail a cols
    (z.1, [] :: z.2)
  | a, (b :: col) :: cols =>
    if a ≤ b then
      let z := scanTail b cols
      (z.1, col :: z.2)
    else
      let z := scanTail a cols
      (z.1, (b :: col) :: z.2)

def scanColumn : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | a :: col, cols =>
    let z := scanTail a cols
    z.1 :: scanColumn col z.2

def scanKey : List (List ℕ) → List (List ℕ)
  | [] => []
  | col :: cols => scanColumn col cols :: scanKey cols

def rightKey {m : ℕ} {shape : List ℕ} (T : Filling m shape) : List (List ℕ) :=
  scanKey ((List.range (shape.headD 0)).map fun c =>
    ((List.finRange (cells shape).length).reverse.filter fun i => (cell shape i).2 == c).map
      fun i => (T i).val)

def keyColumns (e : List ℕ) (width : ℕ) : List (List ℕ) :=
  (List.range width).map fun c =>
    ((e.zipIdx.reverse.filter fun a => c < a.1).map Prod.snd)

def belowKey (a b : List (List ℕ)) : Bool :=
  a.length == b.length &&
    (a.zipWith (fun v w => v.length == w.length &&
      (v.zipWith (fun i j => decide (i ≤ j)) w).all id) b).all id

def selected (m : ℕ) (shape e : List ℕ) : Finset (Filling m shape) :=
  Finset.univ.filter fun T => semistandard T && belowKey (rightKey T) (keyColumns e (shape.headD 0))

theorem main :
    ∀ (m : ℕ) (shape : List ℕ), shape.length = m → shape.Pairwise (· ≥ ·) →
      ∃ Γ : Equiv.Perm (Filling m shape),
        (∀ T, semistandard (Γ T) = semistandard T) ∧
        (∀ T, semistandard T = true → weight (Γ T) = weight T) ∧
        ∀ (e x : List ℕ) (k : ℕ), (sortedWord e).1 = shape →
          (∑ T ∈ selected m shape e, shiftedCoeff (weight T) x k (charge (Γ T))) =
            (if k = 0 then keyCoeff e x else 0) := by
  sorry

end OMA.S_mo_482721
