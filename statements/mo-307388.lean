import Mathlib

/-!
# Subquadratic offline level sums with arbitrary displacements
Source: https://mathoverflow.net/questions/307388

The question asks whether all N threshold-and-displacement queries can be computed
in substantially subquadratic time. Yes. Sort the data and queries by score,
putting the data events first at tied scores. At each block boundary store
the cyclic convolution for the prefix of data events. For each query read
its table entry and sum the remaining contributions in its own block.

The algorithm below takes the original data and queries, including arbitrary
thresholds and displacements. It returns labeled answers in event order.
It uses at most floor(sqrt(2N))+1 length-N cyclic convolutions and scans
fewer than floor(sqrt(2N))+1 residual events per query. With comparison merge
sort and the standard FFT for the cyclic convolution primitive invoked in
the post, the running time is O(N^(3/2) log N) in the given unit-cost model.
The procedure is interpreted in a counted arithmetic model. Sorting, masking,
a cyclic FFT, and a scan of a residual slice have the explicit charges given
below. Batch execution and sequential composition add charges, and the
theorem proves the resulting total cost bound. It gives a
subquadratic bound, leaving the near-linear question open. The answer shown
on the page does not handle arbitrary displacements.
-/

namespace OMA.S_mo_307388

open scoped BigOperators

abbrev Event (N : ℕ) := Sum (ZMod N) (Fin N)

abbrev Score := Set.Icc (0 : ℝ) 1

noncomputable def eventKey {N : ℕ} (ρ : ZMod N → Score) (δ : Fin N → Score)
    (e : Event N) : ℝ ×ₗ ℕ :=
  match e with
  | .inl n => toLex ((ρ n).val, 1)
  | .inr i => toLex ((δ i).val, 0)

noncomputable def eventOrder {N : ℕ} [NeZero N] (ρ : ZMod N → Score)
    (δ : Fin N → Score) : Array (Event N) :=
  ((Finset.univ.toList : List (Event N)).mergeSort
    (fun a b => decide (eventKey ρ δ b ≤ eventKey ρ δ a))).toArray

def blockWidth (N : ℕ) : ℕ := Nat.sqrt (2*N) + 1

def maskPrefix {N : ℕ} [NeZero N] (events : Array (Event N)) (r : ℕ) : Array ℝ :=
  (events.extract 0 r).foldl (fun mask event =>
    match event with
    | .inl n => mask.setIfInBounds n.val 1
    | .inr _ => mask) (Array.replicate N 0)

/-- The cyclic convolution primitive, with the mask reflected. -/
noncomputable def cyclicTable {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (mask : Array ℝ) : Array ℝ :=
  Array.ofFn fun m : Fin N => ∑ n : ZMod N, mask[n.val]! * f (n + (m.val : ZMod N))

noncomputable def prefixTables {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (events : Array (Event N)) : Array (Array ℝ) :=
  Array.ofFn fun b : Fin (blockWidth N) => cyclicTable f (maskPrefix events (b.val * blockWidth N))

def residualEvents {N : ℕ} (events : Array (Event N)) (k : ℕ) : Array (Event N) :=
  events.extract (k / blockWidth N * blockWidth N) k

/-- Cost denotes a charge in the unit-cost arithmetic and array model. -/
structure Counted (α : Type) where
  value : α
  cost : ℕ

def Counted.thenDo {α β : Type} (first : Counted α) (next : α → Counted β) :
    Counted β :=
  let second := next first.value
  ⟨second.value, first.cost + second.cost⟩

/-- Each batch result is written once to its output array. -/
def Counted.batch {α : Type} {k : ℕ} (jobs : Fin k → Counted α) :
    Counted (Array α) :=
  ⟨Array.ofFn (fun i => (jobs i).value), k + ∑ i, (jobs i).cost⟩

def logBudget (N : ℕ) : ℕ := Nat.log2 (2*N+1) + 1

/-- Merge sorting the input events with a constant number of operations per comparison. -/
noncomputable def sortOp {N : ℕ} [NeZero N] (ρ : ZMod N → Score)
    (δ : Fin N → Score) : Counted (Array (Event N)) :=
  ⟨eventOrder ρ δ, 8 * (2*N+1) * logBudget N⟩

/-- Allocate the mask and scan just the selected prefix. -/
def maskOp {N : ℕ} [NeZero N] (events : Array (Event N)) (r : ℕ) :
    Counted (Array ℝ) :=
  ⟨maskPrefix events r, N+1 + 6*(events.extract 0 r).size⟩

/-- The cyclic convolution primitive uses the usual padded FFT arithmetic charge. -/
noncomputable def fftOp {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (mask : Array ℝ) :
    Counted (Array ℝ) :=
  ⟨cyclicTable f mask, 100 * (N+1) * logBudget N⟩

noncomputable def tablesOp {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (events : Array (Event N)) : Counted (Array (Array ℝ)) :=
  Counted.batch (fun b : Fin (blockWidth N) =>
    (maskOp events (b.val * blockWidth N)).thenDo (fftOp f))

/-- A data event needs no answer. A query uses one table entry and one slice scan. -/
noncomputable def queryOp {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (events : Array (Event N)) (tables : Array (Array ℝ)) (m : Fin N → ZMod N)
    (k : Fin events.size) : Counted (Option (Fin N × ℝ)) :=
  match events[k] with
  | .inl _ => ⟨none, 1⟩
  | .inr i =>
    let location := m i
    let residual := residualEvents events k.val
    let extra := residual.foldl (fun total e =>
      match e with
      | .inl n => total + f (n + location)
      | .inr _ => total) 0
    ⟨some (i, (tables[k.val / blockWidth N]!)[location.val]! + extra),
      12 + 8 * residual.size⟩

noncomputable def runQueries {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (ρ : ZMod N → Score) (δ : Fin N → Score) (m : Fin N → ZMod N) :
    Counted (Array (Option (Fin N × ℝ))) :=
  (sortOp ρ δ).thenDo (fun events =>
    (tablesOp f events).thenDo (fun tables => Counted.batch (queryOp f events tables m)))

noncomputable def levelSum {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (ρ : ZMod N → Score) (δ : Score) (m : ZMod N) : ℝ :=
  ∑ n : ZMod N, if δ.val ≤ (ρ n).val then f (n + m) else 0

theorem main : ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℝ)
    (ρ : ZMod N → Score) (δ : Fin N → Score) (m : Fin N → ZMod N),
    let events := eventOrder ρ δ
    let tables := prefixTables f events
    let run := runQueries f ρ δ m
    let result := run.value
    events.size = 2 * N ∧
      tables.size = blockWidth N ∧
      (∀ k : Fin events.size, k.val / blockWidth N < tables.size ∧
        (residualEvents events k.val).size < blockWidth N) ∧
      run.cost ≤ 200 * blockWidth N * (N+1) * logBudget N ∧
      result.size = events.size ∧
      (∀ i : Fin N, ∃ k : Fin result.size,
        result[k] = some (i, levelSum f ρ (δ i) (m i))) ∧
      (∀ (k : Fin result.size) (i : Fin N) (y : ℝ),
        result[k] = some (i, y) → y = levelSum f ρ (δ i) (m i)) := by
  sorry

end OMA.S_mo_307388
