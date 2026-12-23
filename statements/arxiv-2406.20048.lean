import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2406_20048

/-- The two summands index slack edges x₁ through xₙ₋₁ and nonslack
edges y₀ through yₙ₋₁. The parallel edges at the ends are distinct. -/
private abbrev Edge (n : ℕ) := Fin (n - 1) ⊕ Fin n

private def tail {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 1
  | .inr i => max 1 i.val

private def head {n : ℕ} : Edge n → ℕ
  | .inl i => i.val + 2
  | .inr i => min n (i.val + 2)

private abbrev Flow (n : ℕ) (supply : ℕ → ℤ) :=
  {f : Edge n → ℕ // ∀ v : Fin n,
    (∑ e : Edge n, if head e = v.val + 1 then (f e : ℤ) else 0) + supply (v.val + 1) =
      ∑ e : Edge n, if tail e = v.val + 1 then (f e : ℤ) else 0}

private def shiftedSupply (n v : ℕ) : ℤ :=
  if v = n then -(↑(n - 2) : ℤ) else if v = 1 then 0 else 1

private def unitSupply (n t v : ℕ) : ℤ :=
  if v = 1 then t else if v = n then -(t : ℤ) else 0

private abbrev ShiftedFlow (n : ℕ) := Flow n (shiftedSupply n)

private def xAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : 0 < j ∧ j < n then f.val (.inl ⟨j - 1, by omega⟩) else 0

private def yAt {n : ℕ} (f : ShiftedFlow n) (j : ℕ) : ℤ :=
  if h : j < n then f.val (.inr ⟨j, h⟩) else 0

/-- Definition 6, skipping the entries marked empty. There are fewer
than n indices to inspect, so fuel n suffices. -/
private def noZeroOffsets {n : ℕ} (f : ShiftedFlow n) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | fuel + 1, j, z =>
    if n ≤ j then true
    else if z = 0 then false
    else if z < 0 then noZeroOffsets f fuel (j + 1) (z + yAt f (j + 1))
    else noZeroOffsets f fuel (j + 2) (z - xAt f (j + 2))

private def moveChange {n : ℕ} (i : ℕ) : Edge n → ℤ
  | .inl j => if j.val + 1 = i then -1 else if j.val + 1 = i + 2 then 1 else 0
  | .inr j => if j.val = i then 1 else if j.val = i + 1 then -1 else 0

/-- By Theorems 4 and 7, the positive moves with no zero offsets are
exactly the outward edges for the modified lexicographic orientation. -/
private def PointsTo {n : ℕ} (f g : ShiftedFlow n) : Prop :=
  ∃ i : ℕ, 2 ≤ i ∧ i < n ∧ noZeroOffsets f n (i + 1) (yAt f (i + 1)) = true ∧
    ∀ e, (g.val e : ℤ) = (f.val e : ℤ) + moveChange i e

private noncomputable def stepCount {n : ℕ} (f : ShiftedFlow n) (outward : Bool) : ℕ :=
  Nat.card {g : ShiftedFlow n // if outward then PointsTo f g else PointsTo g f}

private noncomputable def ehrhart (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => Nat.card (Flow n (unitSupply n t))

private noncomputable def enumerator (n : ℕ) (outward : Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun k => Nat.card {f : ShiftedFlow n // stepCount f outward = k}

/-- Brunner and Hanusa's Conjecture 31 for the n-dimensional unit-flow
polytope. Both directed degree statistics give its Ehrhart numerator. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      let numerator := (1 - PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * ehrhart n
      enumerator n true = numerator ∧ enumerator n false = numerator := by
  sorry

end OMA.S_arxiv_2406_20048
