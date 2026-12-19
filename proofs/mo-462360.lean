import OMAStatements.S_mo_462360
import Mathlib

/-!
Disproof of the set-partition real-rootedness target MO462360.

The counterexample n=18420, j=9 and its certificate are due to Chengyi Fang
(F1Justin/MathLab, release row18420-kernel-v1.0.0). The complete MIT copyright
notice is retained below. This submission ports and compresses that known
formal proof for the site's Lean4.33.1 pin and exact accepted statement.
It does not claim a new mathematical discovery.

Source: https://github.com/F1Justin/MathLab/releases/tag/row18420-kernel-v1.0.0
Credit for this site adaptation: @galgantar.
-/


/- Source module: MathLab.PartitionCounterexample.Arithmetic -/

/-! Exact coefficients for the threshold-nine large-block partition polynomial.
Rows are stored in ascending order. The nine entries in the rolling window are
the previous nine rows, from oldest to newest. -/
namespace PartitionCounterexample

/- The multiplicative recurrence for the binomial coefficient. Only k  ≤  8 is used. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def binomial (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => binomial m k * (m - k) / (k + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev Row := Array Nat

/- If a new element joins an already large block, the coefficient with k
marks acquires k copies. Otherwise its block contains h old elements,
with h  ≤  8. At h = 8 the block acquires a new mark. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def nextRow (m : Nat) (rows : Array Row) : Row := Id.run do
  let a := rows[8]!
  let b := rows[7]!
  let c := rows[6]!
  let d := rows[5]!
  let e := rows[4]!
  let f := rows[3]!
  let g := rows[2]!
  let h := rows[1]!
  let i := rows[0]!
  let b2 := binomial m 2
  let b3 := binomial m 3
  let b4 := binomial m 4
  let b5 := binomial m 5
  let b6 := binomial m 6
  let b7 := binomial m 7
  let b8 := binomial m 8
  let size := (m + 1) / 9 + 1
  let mut out := Array.emptyWithCapacity size
  for k in [:size] do
    let newMark := if k == 0 then 0 else b8 * i.getD (k - 1) 0
    out := out.push ((k + 1) * a.getD k 0 + m * b.getD k 0 + b2 * c.getD k 0 +
      b3 * d.getD k 0 + b4 * e.getD k 0 + b5 * f.getD k 0 +
      b6 * g.getD k 0 + b7 * h.getD k 0 + newMark)
  return out

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def initialRows : Array Row := (Array.replicate 8 #[]).push #[1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def window : Nat → Array Row
  | 0 => initialRows
  | m + 1 =>
    let w := window m
    (w.extract 1 9).push (nextRow m w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def coefficients (n : Nat) : List Nat := ((window n)[8]!).toList

/- Numerators of the value and its first two derivatives at -1/2, over
one common positive denominator. In a Horner step f = c + X g. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Jet where
  den : Nat
  value : Int
  first : Int
  second : Int
deriving Repr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def jet : List Nat → Jet
  | [] => ⟨1, 0, 0, 0⟩
  | c :: cs =>
    let t := jet cs
    ⟨2 * t.den, 2 * (t.den : Int) * (c : Int) - t.value,
      2 * t.value - t.first, 4 * t.first - t.second⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowFails (n : Nat) : Bool :=
  let t := jet (coefficients n)
  decide (5 * t.first ^ 2  <  t.value * t.second)

end PartitionCounterexample


/- Source module: MathLab.PartitionCounterexample.Recurrence -/

namespace PartitionCounterexample

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem binomial_eq_choose (m k : ℕ) : binomial m k = m.choose k := by
  induction k with
  | zero => simp [binomial]
  | succ k ih =>
    rw [binomial, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/- Coefficient of degree k obtained by distinguishing the block of the new
element. For h from 1 to 7 the block gains no mark. For h = 8 it gains one. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def coefficientStep (m : ℕ) (r : Array Row) (k : ℕ) : ℕ :=
  (k+1) * r[8]!.getD k 0 + m * r[7]!.getD k 0 +
  m.choose 2 * r[6]!.getD k 0 + m.choose 3 * r[5]!.getD k 0 +
  m.choose 4 * r[4]!.getD k 0 + m.choose 5 * r[3]!.getD k 0 +
  m.choose 6 * r[2]!.getD k 0 + m.choose 7 * r[1]!.getD k 0 +
  (if k = 0 then 0 else m.choose 8 * r[0]!.getD (k-1) 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nextRow_eq (m : ℕ) (r : Array Row) :
    nextRow m r = ((List.range ((m+1)/9+1)).map (coefficientStep m r)).toArray := by
  simp [nextRow, coefficientStep, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, binomial_eq_choose, Std.Legacy.Range.size,
    List.range_eq_range']

/- The ordinary nine-row history of an arbitrary sequence. Negative indices
are empty, and slot eight is the current row. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def history (C : ℕ → Row) (m : ℕ) : Array Row :=
  Array.ofFn (n := 9) fun i => if 8  ≤  m+i.val then C (m+i.val-8) else #[]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem history_zero (C : ℕ → Row) (h : C 0 = #[1]) :
    history C 0 = initialRows := by
  apply Array.ext
  · simp [history, initialRows]
  · intro i h₁ h₂
    have hi : i  <  9 := by simpa [history] using h₁
    interval_cases i <;> simp [history, initialRows, Array.getElem_push, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem history_succ (C : ℕ → Row) (m : ℕ) :
    history C (m+1) = ((history C m).extract 1 9).push (C (m+1)) := by
  apply Array.ext
  · simp [history]
  · intro i h₁ h₂
    have hi : i  <  9 := by simpa [history] using h₁
    by_cases h : i  <  8
    · simp [history, Array.getElem_push, h, Nat.add_comm, Nat.add_left_comm]
    · have : i = 8 := by omega
      subst i
      simp [history, Array.getElem_push]

/- The executable rows agree with *every* coefficient sequence satisfying
the initial row and the labelled-partition recurrence using Nat.choose. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficients_of_recurrence (C : ℕ → Row) (h0 : C 0 = #[1])
    (hs : ∀ m, C (m+1) = ((List.range ((m+1)/9+1)).map (coefficientStep m (history C m))).toArray)
    (n : ℕ) : coefficients n = (C n).toList := by
  have hw : ∀ m, window m = history C m := by
    intro m
    induction m with
    | zero => exact (history_zero C h0).symm
    | succ m ih => rw [window, ih, history_succ, hs m, nextRow_eq]
  simp [coefficients, hw, history]

end PartitionCounterexample


/- Source module: PartitionBridge -/

/-! Labelled set partitions as genuine families of disjoint nonempty blocks.
The distinguished block containing a new label can be removed or reinserted.
Large-block counts are preserved with the exact indicated change. -/
namespace MathLab.PhaseNine.Partitions

variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev Family (α : Type*) := Finset (Finset α)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def IsPartition (P : Family α) (s : Finset α) : Prop :=
  (∀ b ∈ P, b.Nonempty ∧ b ⊆ s) ∧
  (∀ x ∈ s, ∃! b, b ∈ P ∧ x ∈ b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marks (j : ℕ) (P : Family α) : ℕ := (P.filter fun b => j  ≤  b.card).card

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem erase_block {P : Family α} {s b : Finset α} (h : IsPartition P s) (hb : b ∈ P) :
    IsPartition (P.erase b) (s \ b) := by
  constructor
  · intro c hc
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hc
    refine ⟨(h.1 c hmem).1, ?_⟩
    intro x hx
    have xs := (h.1 c hmem).2 hx
    exact Finset.mem_sdiff.mpr ⟨xs, fun xb =>
      hne ((h.2 x xs).unique ⟨hmem, hx⟩ ⟨hb, xb⟩)⟩
  · intro x hx
    obtain ⟨xs, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨c, ⟨hc, xc⟩, hu⟩ := h.2 x xs
    refine ⟨c, ⟨Finset.mem_erase.mpr ⟨?_, hc⟩, xc⟩, ?_⟩
    · intro e
      exact hn (e ▸ xc)
    · intro d hd
      exact hu d ⟨(Finset.mem_erase.mp hd.1).2, hd.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem add_block {P : Family α} {s b : Finset α} (h : IsPartition P s)
    (hb : b.Nonempty) (hd : Disjoint s b) : IsPartition (insert b P) (s ∪ b) := by
  constructor
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hm
    · exact ⟨hb, fun _ hx => Finset.mem_union_right _ hx⟩
    · exact ⟨(h.1 c hm).1, fun _ hx => Finset.mem_union_left _ ((h.1 c hm).2 hx)⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with xs | xb
    · obtain ⟨c, ⟨hc, xc⟩, hu⟩ := h.2 x xs
      refine ⟨c, ⟨Finset.mem_insert_of_mem hc, xc⟩, ?_⟩
      intro d hd'
      rcases Finset.mem_insert.mp hd'.1 with rfl | hm
      · exact (Finset.disjoint_left.mp hd xs hd'.2).elim
      · exact hu d ⟨hm, hd'.2⟩
    · refine ⟨b, ⟨Finset.mem_insert_self .., xb⟩, ?_⟩
      intro d hd'
      rcases Finset.mem_insert.mp hd'.1 with e | hm
      · exact e
      · exact (Finset.disjoint_left.mp hd ((h.1 d hm).2 hd'.2) xb).elim

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sdiff_add {s b : Finset α} {a : α} (hn : a ∉ s) :
    insert a s \ insert a b = s \ b := by
  ext x
  by_cases xa : x = a <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sdiff_union_companions {s b : Finset α} {a : α} (hb : b ⊆ s) :
    (s \ b) ∪ insert a b = insert a s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
  by_cases h : x ∈ b
  · have xs := hb h
    simp [h, xs]
  · simp [h, or_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem outside_block {P : Family α} {s b : Finset α} {a : α}
    (ha : a ∉ s) (h : IsPartition P (s \ b)) : insert a b ∉ P := by
  intro hmem
  exact ha (Finset.mem_sdiff.mp ((h.1 _ hmem).2 (Finset.mem_insert_self ..))).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem add_companions {P : Family α} {s b : Finset α} {a : α}
    (ha : a ∉ s) (hb : b ⊆ s) (h : IsPartition P (s \ b)) :
    IsPartition (insert (insert a b) P) (insert a s) := by
  rw [← sdiff_union_companions hb]
  apply add_block h (Finset.insert_nonempty ..)
  apply Finset.disjoint_left.mpr
  intro x hx hi
  obtain ⟨xs, xb⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · exact ha xs
  · exact xb hi'

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem marks_insert (j : ℕ) {P : Family α} {b : Finset α} (h : b ∉ P) :
    marks j (insert b P) = marks j P + (if j  ≤  b.card then 1 else 0) := by
  rw [marks, Finset.filter_insert]
  by_cases hj : j  ≤  b.card <;> simp [hj, marks, h]

/- The fiber over a prescribed companion set, with the actual number of
marked blocks tracked on both sides. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blockFiberEquiv {s b : Finset α} {a : α} (ha : a ∉ s) (hb : b ⊆ s) (j k : ℕ) :
    {P : Family α // IsPartition P (s \ b) ∧ marks j P = k} ≃
    {Q : Family α // IsPartition Q (insert a s) ∧ insert a b ∈ Q ∧
      marks j Q = k + (if j  ≤  b.card+1 then 1 else 0)} := by
  have ab : a ∉ b := fun h => ha (hb h)
  refine {
    toFun := fun p => ⟨insert (insert a b) p.1, add_companions ha hb p.2.1,
      Finset.mem_insert_self .., ?_⟩
    invFun := fun q => ⟨q.1.erase (insert a b), ?_, ?_⟩
    left_inv := fun p => Subtype.ext (Finset.erase_insert (outside_block ha p.2.1))
    right_inv := fun q => Subtype.ext (Finset.insert_erase q.2.2.1) }
  · rw [marks_insert j (outside_block ha p.2.1), p.2.2,
        Finset.card_insert_of_notMem ab]
  · simpa only [sdiff_add ha] using erase_block q.2.1 q.2.2.1
  · have e := marks_insert j (Finset.notMem_erase (insert a b) q.1)
    rw [Finset.insert_erase q.2.2.1, Finset.card_insert_of_notMem ab, q.2.2.2] at e
    exact (Nat.add_right_cancel e).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockFiber_card {s b : Finset α} {a : α} (ha : a ∉ s) (hb : b ⊆ s) (j k : ℕ) :
    Nat.card {P : Family α // IsPartition P (s \ b) ∧ marks j P = k} =
    Nat.card {Q : Family α // IsPartition Q (insert a s) ∧ insert a b ∈ Q ∧
      marks j Q = k + (if j  ≤  b.card+1 then 1 else 0)} :=
  Nat.card_congr (blockFiberEquiv ha hb j k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev Counted (s : Finset α) (j k : ℕ) :=
  {P : Family α // IsPartition P s ∧ marks j P = k}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable instance instCountedFintype (s : Finset α) (j k : ℕ) :
    Fintype (Counted s j k) := by
  classical
  let t := s.powerset.powerset.filter fun P => IsPartition P s ∧ marks j P = k
  apply Fintype.ofFinset t
  intro x
  change x ∈ t ↔ IsPartition x s ∧ marks j x = k
  simp only [t, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hx b hb
  exact Finset.mem_powerset.mpr ((hx.1.1 b hb).2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem addToRemainder {t b : Finset α} (h : Disjoint t b)
    (x : Finset α) (hx : x = t ∪ b) : x \ b = t := by
  subst x
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hu
    exact hu.1.resolve_right hu.2
  · intro hu
    exact ⟨Or.inl hu, fun he => Finset.disjoint_left.mp h hu he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def attachMarked {t b : Finset α} (hb : b.Nonempty) (hd : Disjoint t b)
    (j k : ℕ) (hj : j  ≤  b.card) :
    {P : Family α // IsPartition P t ∧ marks j P + 1 = k} ≃
    {Q : Family α // IsPartition Q (t ∪ b) ∧ b ∈ Q ∧ marks j Q = k} := by
  have fresh : ∀ P : Family α, IsPartition P t → b ∉ P := by
    intro P hp hmem
    obtain ⟨u, hu⟩ := hb
    exact Finset.disjoint_left.mp hd ((hp.1 b hmem).2 hu) hu
  refine {
    toFun := fun p => ⟨insert b p.1, add_block p.2.1 hb hd, Finset.mem_insert_self .., ?_⟩
    invFun := fun q => ⟨q.1.erase b, ?_, ?_⟩
    left_inv := fun p => Subtype.ext (Finset.erase_insert (fresh _ p.2.1))
    right_inv := fun q => Subtype.ext (Finset.insert_erase q.2.2.1) }
  · simpa only [marks_insert j (fresh _ p.2.1), if_pos hj] using p.2.2
  · simpa only [addToRemainder hd _ rfl] using erase_block q.2.1 q.2.2.1
  · have h := marks_insert j (Finset.notMem_erase b q.1)
    rw [Finset.insert_erase q.2.2.1, if_pos hj, q.2.2.2] at h
    exact h.symm

/- Insert the new label into an old marked block. Specifying the old block
identifies the same marked-block count before and after insertion. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def growLargeFiber {s b : Finset α} {a : α} (ha : a ∉ s) (hb : b ⊆ s)
    (j k : ℕ) (hj : 0  <  j) (hl : j  ≤  b.card) :
    {P : Family α // IsPartition P s ∧ b ∈ P ∧ marks j P = k} ≃
    {Q : Family α // IsPartition Q (insert a s) ∧ insert a b ∈ Q ∧ marks j Q = k} := by
  have ab : a ∉ b := fun h => ha (hb h)
  have bn : b.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hj hl)
  have hd : Disjoint (s \ b) b := Finset.disjoint_left.mpr
    (fun _ h => (Finset.mem_sdiff.mp h).2)
  have hd' : Disjoint (s \ b) (insert a b) := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    obtain ⟨xs, xb⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact ha xs
    · exact xb hi'
  have union_old : (s \ b) ∪ b = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : x ∈ b
    · simp [h, hb h]
    · simp [h]
  have hl' : j  ≤  (insert a b).card := by
    rw [Finset.card_insert_of_notMem ab]
    omega
  simpa only [union_old, sdiff_union_companions hb] using
    (attachMarked bn hd j k hl).symm.trans
      (attachMarked (Finset.insert_nonempty ..) hd' j k hl')

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def largeBlocks (j : ℕ) (P : Family α) := P.filter fun b => j  ≤  b.card

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def interchange (s : Finset α) (j k : ℕ) :
    ((p : Counted s j k) × ↥(largeBlocks j p.1)) ≃
    ((b : ↥(s.powerset.filter fun b => j  ≤  b.card)) ×
      {P : Family α // IsPartition P s ∧ b.1 ∈ P ∧ marks j P = k}) where
  toFun
    | ⟨p, b⟩ => by
      have hb := (Finset.mem_filter.mp b.2).1
      have hl := (Finset.mem_filter.mp b.2).2
      exact ⟨⟨b.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((p.2.1.1 _ hb).2), hl⟩⟩, ⟨p.1, p.2.1, hb, p.2.2⟩⟩
  invFun
    | ⟨b, p⟩ => ⟨⟨p.1, p.2.1, p.2.2.2⟩,
        ⟨b.1, Finset.mem_filter.mpr ⟨p.2.2.1, (Finset.mem_filter.mp b.2).2⟩⟩⟩
  left_inv := by rintro ⟨⟨p, hp⟩, ⟨b, hb⟩⟩; rfl
  right_inv := by rintro ⟨⟨b, hb⟩, ⟨p, hp⟩⟩; rfl

/- The complete contribution from joining an already large block has k
choices for each old partition with k large blocks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem large_branch_card {s : Finset α} {a : α} (ha : a ∉ s) (j k : ℕ) (hj : 0  <  j) :
    Nat.card ((b : ↥(s.powerset.filter fun b => j  ≤  b.card)) ×
      {Q : Family α // IsPartition Q (insert a s) ∧ insert a b.1 ∈ Q ∧ marks j Q = k}) =
    Nat.card (Counted s j k) * k := by
  classical
  let e := (interchange s j k).trans (Equiv.sigmaCongrRight fun b =>
    growLargeFiber ha (Finset.mem_powerset.mp (Finset.mem_filter.mp b.2).1)
      j k hj (Finset.mem_filter.mp b.2).2)
  rw [← Nat.card_congr e, Nat.card_sigma]
  calc
    (∑ p : Counted s j k, Nat.card ↥(largeBlocks j p.1)) = ∑ _ : Counted s j k, k := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact p.2.2
    _ = _ := by simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev Fiber (s : Finset α) (a : α) (b : Finset α) (j k : ℕ) :=
  {Q : Family α // IsPartition Q (insert a s) ∧ insert a b ∈ Q ∧ marks j Q = k}

private noncomputable instance instFiniteFiber (s : Finset α) (a : α) (b : Finset α)
    (j k : ℕ) : Finite (Fiber s a b j k) := by
  let f : Fiber s a b j k → Counted (insert a s) j k :=
    fun q => ⟨q.1, q.2.1, q.2.2.2⟩
  exact Finite.of_injective f (fun _ _ he =>
    Subtype.ext (congrArg (fun p : Counted (insert a s) j k => p.1) he))

/- Each partition has a unique companion set, since the new label lies
in exactly one of its blocks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def forgetCompanions {s : Finset α} {a : α} (ha : a ∉ s) (j k : ℕ) :
    ((b : ↥s.powerset) × Fiber s a b.1 j k) ≃ Counted (insert a s) j k := by
  let f : ((b : ↥s.powerset) × Fiber s a b.1 j k) → Counted (insert a s) j k :=
    fun ⟨_, q⟩ => ⟨q.1, q.2.1, q.2.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,p⟩ ⟨c,q⟩ h
    have ep : p.1 = q.1 := congrArg Subtype.val h
    have hbp : insert a b.1 ∈ q.1 := ep ▸ p.2.2.1
    have eb := (q.2.1.2 a (Finset.mem_insert_self ..)).unique
      ⟨hbp, Finset.mem_insert_self ..⟩ ⟨q.2.2.1, Finset.mem_insert_self ..⟩
    have e := congrArg (fun x : Finset α => x.erase a) eb
    have ab : a ∉ b.1 := fun h' => ha ((Finset.mem_powerset.mp b.2) h')
    have ac : a ∉ c.1 := fun h' => ha ((Finset.mem_powerset.mp c.2) h')
    simp only [Finset.erase_insert ab, Finset.erase_insert ac] at e
    have bc : b = c := Subtype.ext e
    subst c
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext ep))
  · intro q
    obtain ⟨B, ⟨hB, aB⟩, _⟩ := q.2.1.2 a (Finset.mem_insert_self ..)
    have subset : B.erase a ⊆ s := by
      intro x hx
      obtain ⟨xn, xm⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp ((q.2.1.1 _ hB).2 xm)).resolve_left xn
    refine ⟨⟨⟨B.erase a, Finset.mem_powerset.mpr subset⟩,
             ⟨q.1, q.2.1, ?_, q.2.2⟩⟩, rfl⟩
    simpa only [Finset.insert_erase aB] using hB

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fiber_count {s b : Finset α} {a : α} (ha : a ∉ s) (hb : b ⊆ s)
    (j k : ℕ) :
    Nat.card (Fiber s a b j k) =
      if j  ≤  b.card+1 then
        if k = 0 then 0 else Nat.card (Counted (s \ b) j (k-1))
      else Nat.card (Counted (s \ b) j k) := by
  split
  · rename_i hj
    cases k with
    | zero =>
      simp only [ite_true]
      have ab : a ∉ b := fun h => ha (hb h)
      have empty : IsEmpty (Fiber s a b j 0) := ⟨fun q => by
        have e := marks_insert j (Finset.notMem_erase (insert a b) q.1)
        rw [Finset.insert_erase q.2.2.1, Finset.card_insert_of_notMem ab,
            if_pos hj, q.2.2.2] at e
        omega⟩
      exact Nat.card_of_isEmpty
    | succ k =>
      simpa only [hj, ite_true, Nat.succ_eq_add_one, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, ite_false] using (blockFiber_card ha hb j k).symm
  · rename_i hj
    simpa only [hj, ite_false, Nat.add_zero] using (blockFiber_card ha hb j k).symm

/- Full labelled-set recurrence, with companion sets explicit. Its large
branch is k times the old row. The only mark gained in the finite remaining
sum occurs at exactly j-1 companions. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem labelled_set_recurrence {s : Finset α} {a : α} (ha : a ∉ s) (j k : ℕ)
    (hj : 0  <  j) :
    Nat.card (Counted (insert a s) j k) = Nat.card (Counted s j k) * k +
      ∑ b ∈ s.powerset.filter (fun b => b.card  <  j),
        (if j  ≤  b.card+1 then
           if k = 0 then 0 else Nat.card (Counted (s \ b) j (k-1))
         else Nat.card (Counted (s \ b) j k)) := by
  classical
  have total := Nat.card_congr (forgetCompanions ha j k)
  rw [Nat.card_sigma, Finset.sum_coe_sort _ (fun b => Nat.card (Fiber s a b j k))] at total
  have large := large_branch_card ha j k hj
  change Nat.card ((b : ↥(s.powerset.filter fun b => j  ≤  b.card)) × Fiber s a b.1 j k) = _ at large
  rw [Nat.card_sigma, Finset.sum_coe_sort _ (fun b => Nat.card (Fiber s a b j k))] at large
  let f := fun b : Finset α => Nat.card (Fiber s a b j k)
  have two := Finset.sum_filter_add_sum_filter_not s.powerset (fun b => j  ≤  b.card) f
  rw [← total, ← two, large]
  congr 1
  simp only [not_le]
  apply Finset.sum_congr rfl
  intro b hb
  exact fiber_count ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1) j k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private structure BijectionOn (s t : Finset ℕ) where
  f : ℕ → ℕ
  g : ℕ → ℕ
  fg : ∀ x ∈ s, f x ∈ t
  gf : ∀ y ∈ t, g y ∈ s
  left : ∀ x ∈ s, g (f x) = x
  right : ∀ y ∈ t, f (g y) = y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def BijectionOn.inv {s t : Finset ℕ} (d : BijectionOn s t) :
    BijectionOn t s := ⟨d.g, d.f, d.gf, d.fg, d.right, d.left⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem BijectionOn.blockInv {s t b : Finset ℕ} (d : BijectionOn s t) (hb : b ⊆ s) :
    (b.image d.f).image d.g = b := by
  rw [Finset.image_image]
  calc
    _ = b.image id := Finset.image_congr (fun x hx => d.left x (hb hx))
    _ = _ := Finset.image_id ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem BijectionOn.blockCard {s t b : Finset ℕ} (d : BijectionOn s t) (hb : b ⊆ s) :
    (b.image d.f).card = b.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  simpa only [d.left x (hb hx), d.left y (hb hy)] using congrArg d.g he

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem BijectionOn.familyInv {s t : Finset ℕ} {P : Family ℕ} (d : BijectionOn s t)
    (hp : IsPartition P s) : (P.image (Finset.image d.f)).image (Finset.image d.g) = P := by
  rw [Finset.image_image]
  calc
    _ = P.image id := Finset.image_congr (fun b hb => d.blockInv ((hp.1 b hb).2))
    _ = _ := Finset.image_id ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem BijectionOn.partition {s t : Finset ℕ} {P : Family ℕ} (d : BijectionOn s t)
    (hp : IsPartition P s) : IsPartition (P.image (Finset.image d.f)) t := by
  constructor
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨(hp.1 c hc).1.image _, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact d.fg x ((hp.1 c hc).2 hx)
  · intro y hy
    obtain ⟨c, ⟨hc, xc⟩, hu⟩ := hp.2 (d.g y) (d.gf y hy)
    refine ⟨c.image d.f, ⟨Finset.mem_image_of_mem _ hc, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨d.g y, xc, d.right y hy⟩
    · intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb.1
      obtain ⟨x, hxe, fxy⟩ := Finset.mem_image.mp hb.2
      have xe : d.g y = x := fxy ▸ d.left x ((hp.1 e he).2 hxe)
      exact congrArg (Finset.image d.f) (hu e ⟨he, xe.symm ▸ hxe⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem BijectionOn.markCount {s t : Finset ℕ} {P : Family ℕ} (d : BijectionOn s t)
    (hp : IsPartition P s) (j : ℕ) : marks j (P.image (Finset.image d.f)) = marks j P := by
  unfold marks
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro b hb
    rw [d.blockCard ((hp.1 b hb).2)]
  · intro b hb c hc he
    have h₁ := d.blockInv ((hp.1 b (Finset.mem_filter.mp hb).1).2)
    have h₂ := d.blockInv ((hp.1 c (Finset.mem_filter.mp hc).1).2)
    simpa only [h₁, h₂] using congrArg (Finset.image d.g) he

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem count_relabel {s t : Finset ℕ} (h : s.card = t.card) (j k : ℕ) :
    Nat.card (Counted s j k) = Nat.card (Counted t j k) := by
  classical
  let e := Finset.equivOfCardEq h
  let f := fun x => if hx : x ∈ s then (e ⟨x,hx⟩).1 else 0
  let g := fun y => if hy : y ∈ t then (e.symm ⟨y,hy⟩).1 else 0
  let d : BijectionOn s t := {
    f := f, g := g
    fg := fun x hx => by simpa only [f, dif_pos hx] using (e ⟨x,hx⟩).2
    gf := fun y hy => by simpa only [g, dif_pos hy] using (e.symm ⟨y,hy⟩).2
    left := fun x hx => by simp [f, g, hx, (e ⟨x,hx⟩).2]
    right := fun y hy => by simp [f, g, hy, (e.symm ⟨y,hy⟩).2] }
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨p.1.image (Finset.image d.f), d.partition p.2.1, (d.markCount p.2.1 j).trans p.2.2⟩
    invFun := fun q => ⟨q.1.image (Finset.image d.g), d.inv.partition q.2.1, (d.inv.markCount q.2.1 j).trans q.2.2⟩
    left_inv := fun p => Subtype.ext (d.familyInv p.2.1)
    right_inv := fun q => Subtype.ext (d.inv.familyInv q.2.1) }

/- The coefficient in the labelled-partition definition. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def coefficient (m j k : ℕ) := Nat.card (Counted (Finset.range m) j k)

/- Number of companion sets of fixed size, independently of mark counts. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_sizes (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ) :
    (∑ b ∈ s.powerset.filter (fun b => b.card  <  j), f b.card) =
    ∑ h ∈ Finset.range j, s.card.choose h * f h := by
  classical
  let S := s.powerset.filter fun b => b.card  <  j
  have ht : ∀ b ∈ S, b.card ∈ Finset.range j := fun _ h =>
    Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  rw [← Finset.sum_fiberwise_of_maps_to ht (fun b => f b.card)]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := Finset.mem_range.mp hh
  have fibers : S.filter (fun b => b.card = h) = Finset.powersetCard h s := by
    ext b
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    aesop
  calc
    _ = ∑ b ∈ S.filter (fun b => b.card = h), f h := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]
    _ = _ := by simp [fibers, Finset.card_powersetCard]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem binomial_recurrence (m j k : ℕ) (hj : 0  <  j) :
    coefficient (m+1) j k = coefficient m j k * k +
      ∑ h ∈ Finset.range j, m.choose h *
        (if j  ≤  h+1 then if k = 0 then 0 else coefficient (m-h) j (k-1)
         else coefficient (m-h) j k) := by
  classical
  let s := Finset.range m
  let f := fun h => if j  ≤  h+1 then if k = 0 then 0 else coefficient (m-h) j (k-1)
                    else coefficient (m-h) j k
  have hm : m ∉ s := by simp [s]
  have hrec := labelled_set_recurrence hm j k hj
  change Nat.card (Counted (Finset.range (m+1)) j k) = _
  rw [Finset.range_add_one]
  change Nat.card (Counted (insert m s) j k) = Nat.card (Counted s j k) * k +
    ∑ h ∈ Finset.range j, m.choose h * f h
  rw [hrec]
  congr 1
  calc
    _ = ∑ b ∈ s.powerset.filter (fun b => b.card  <  j), f b.card := by
      apply Finset.sum_congr rfl
      intro b hb
      have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
      have er : (s \ b).card = (Finset.range (m-b.card)).card := by
        simp [Finset.card_sdiff_of_subset sub, s]
      simp only [f, coefficient, count_relabel er]
    _ = _ := by simpa only [s, Finset.card_range] using sum_sizes s j f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem marks_bound {s : Finset α} {P : Family α} (h : IsPartition P s) (j : ℕ) :
    marks j P * j  ≤  s.card := by
  classical
  let S := P.filter fun b => j  ≤  b.card
  have disj : (↑S : Set (Finset α)).PairwiseDisjoint id := by
    intro b hb c hc ne
    apply Finset.disjoint_left.mpr
    intro x xb xc
    have bm := (Finset.mem_filter.mp hb).1
    have cm := (Finset.mem_filter.mp hc).1
    exact ne ((h.2 x ((h.1 b bm).2 xb)).unique ⟨bm, xb⟩ ⟨cm, xc⟩)
  have sub : S.biUnion id ⊆ s := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    exact (h.1 b (Finset.mem_filter.mp hb).1).2 hxb
  calc
    _ = ∑ _ ∈ S, j := by simp [S, marks]
    _  ≤  ∑ b ∈ S, b.card := Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp hb).2)
    _ = (S.biUnion id).card := (Finset.card_biUnion disj).symm
    _  ≤  _ := Finset.card_le_card sub

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficient_vanish (m j k : ℕ) (h : m  <  k*j) : coefficient m j k = 0 := by
  have empty : IsEmpty (Counted (Finset.range m) j k) := ⟨fun p => by
    have key := marks_bound p.2.1 j
    rw [p.2.2, Finset.card_range] at key
    omega⟩
  exact Nat.card_of_isEmpty

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def emptyPartition (j : ℕ) : Counted (Finset.range 0) j 0 := by
  refine ⟨∅, ?_, ?_⟩
  · simp [IsPartition]
  · simp [marks]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficient_initial (j : ℕ) : coefficient 0 j 0 = 1 := by
  have unique (p : Counted (Finset.range 0) j 0) : p.1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨x, hx⟩ := (p.2.1.1 b hb).1
    have hm := (p.2.1.1 b hb).2 hx
    simp at hm
  let e : Counted (Finset.range 0) j 0 ≃ Unit := {
    toFun := fun _ => .unit
    invFun := fun _ => emptyPartition j
    left_inv := fun p => Subtype.ext ((unique _).trans (unique p).symm)
    right_inv := by intro x; cases x; rfl }
  change Nat.card (Counted (Finset.range 0) j 0) = 1
  rw [Nat.card_congr e]
  simp

open PartitionCounterexample

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def semanticRow (m : ℕ) : Row :=
  ((List.range (m/9+1)).map (coefficient m 9)).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem semantic_get (m k : ℕ) : (semanticRow m).getD k 0 = coefficient m 9 k := by
  by_cases hk : k  <  m/9+1
  · simp [semanticRow, Array.getD, hk]
  · have hh : m  <  k*9 := by omega
    simp [semanticRow, Array.getD, hk, coefficient_vanish m 9 k hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem history_read (m h k : ℕ) (hh : h  ≤  8) :
    ((history semanticRow m)[8-h]!).getD k 0 =
      if h  ≤  m then coefficient (m-h) 9 k else 0 := by
  have hi : 8-h  <  9 := by omega
  have he : 8  ≤  m+(8-h) ↔ h  ≤  m := by omega
  have hv : m+(8-h)-8 = m-h := by omega
  by_cases hc : h  ≤  m
  · simpa [history, hi, he, hc, hv] using semantic_get (m-h) k
  · simp [history, hi, he, hc, Array.getD]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem history_choose (m h k : ℕ) (hh : h  ≤  8) :
    m.choose h * ((history semanticRow m)[8-h]!).getD k 0 =
      m.choose h * coefficient (m-h) 9 k := by
  rw [history_read m h k hh]
  by_cases hl : h  ≤  m
  · simp [hl]
  · simp [hl, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hl)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem coefficient_step_entry (m k : ℕ) :
    coefficient (m+1) 9 k = coefficientStep m (history semanticRow m) k := by
  have h0 : ((history semanticRow m)[8]!).getD k 0 = coefficient m 9 k := by
    simpa only [Nat.sub_zero, Nat.zero_le, ite_true] using history_read m 0 k (by decide)
  have h1 := history_choose m 1 k (by decide)
  have h2 := history_choose m 2 k (by decide)
  have h3 := history_choose m 3 k (by decide)
  have h4 := history_choose m 4 k (by decide)
  have h5 := history_choose m 5 k (by decide)
  have h6 := history_choose m 6 k (by decide)
  have h7 := history_choose m 7 k (by decide)
  have h8 := history_choose m 8 (k-1) (by decide)
  simp only [Nat.reduceSub, Nat.choose_one_right] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold coefficientStep
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have hr := binomial_recurrence m 9 k (by decide)
  by_cases hk : k = 0
  · subst k
    simpa [Finset.sum_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr
  · simpa [Finset.sum_range_succ, hk, Nat.add_mul, Nat.mul_comm, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hr

/- The original nine-row integer program counts labelled set partitions
of {0,...,n-1} with exactly k blocks of size at least nine, at every row. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem executable_labelled_counts (n : ℕ) :
    coefficients n = (List.range (n/9+1)).map (coefficient n 9) := by
  have h0 : semanticRow 0 = #[1] := by simp [semanticRow, coefficient_initial]
  have hs (m : ℕ) : semanticRow (m+1) =
      ((List.range ((m+1)/9+1)).map (coefficientStep m (history semanticRow m))).toArray := by
    unfold semanticRow
    apply congrArg List.toArray
    apply List.map_congr_left
    intro k _
    exact coefficient_step_entry m k
  simpa [semanticRow] using coefficients_of_recurrence semanticRow h0 hs n


end MathLab.PhaseNine.Partitions


/- Source module: ScalarBridge -/

namespace MathLab.PhaseNine.Partitions
open Finset

/- Distinguish the block containing the last label, now including every block
size explicitly. Summing the mark count turns this formula into a scalar row. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem full_first_block (m j k : ℕ) :
    coefficient (m+1) j k = ∑ h ∈ range (m+1), m.choose h *
       (if j  ≤  h+1 then if k=0 then 0 else coefficient (m-h) j (k-1)
        else coefficient (m-h) j k) := by
  classical
  let s := Finset.range m
  have hm : m ∉ s := by simp [s]
  let f := fun h => if j  ≤  h+1 then if k=0 then 0 else coefficient (m-h) j (k-1)
                    else coefficient (m-h) j k
  have total := Nat.card_congr (forgetCompanions hm j k)
  rw [Nat.card_sigma, Finset.sum_coe_sort _ (fun b => Nat.card (Fiber s m b j k))] at total
  change Nat.card (Counted (Finset.range (m+1)) j k) = _
  conv_lhs => rw [Finset.range_add_one]
  change Nat.card (Counted (insert m s) j k) = ∑ h ∈ range (m+1), m.choose h * f h
  have all_sizes : (s.powerset.filter fun b => b.card  <  m+1) = s.powerset := by
    ext b
    simp only [mem_filter, mem_powerset]
    constructor
    · exact And.left
    · intro sub
      have c := card_le_card sub
      have c' : s.card = m := by simp [s]
      exact ⟨sub, by omega⟩
  rw [← total]
  calc
    _ = ∑ b ∈ s.powerset, f b.card := by
      apply sum_congr rfl
      intro b hb
      have sub := mem_powerset.mp hb
      have er : (s \ b).card = (range (m-b.card)).card := by
        simp [card_sdiff_of_subset sub,s]
      rw [fiber_count hm sub]
      simp only [f,coefficient,count_relabel er]
    _ = _ := by
      have h := sum_sizes s (m+1) f
      rw [all_sizes] at h
      simpa [s] using h

end MathLab.PhaseNine.Partitions


/- Source module: ScalarResidual -/

/-! Finite scalar residual bounds for a triangular recurrence.
The index h represents an EGF block of size h+1. -/
namespace MathLab.PhaseNine.Scalar
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem abs_sum_le' {n : ℕ} (a : ℕ → ℝ) :
    |∑ h ∈ range n, a h|  ≤  ∑ h ∈ range n, |a h| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih (le_refl _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residual_sound (N : ℕ) (v w b envelope : ℕ → ℝ) (res : ℝ)
    (initial : |v 0-w 0|  ≤  envelope 0)
    (row : ∀ m  <  N, (m+1:ℝ)*v (m+1) = ∑ h ∈ range (m+1), b h*v (m-h))
    (defect : ∀ m  <  N, |(m+1:ℝ)*w (m+1) - ∑ h ∈ range (m+1), b h*w (m-h)|  ≤  res)
    (gain : ∀ m  <  N, (∑ h ∈ range (m+1), |b h| * envelope (m-h)) + res  ≤ 
      (m+1:ℝ)*envelope (m+1)) :
    ∀ i  ≤  N, |v i-w i|  ≤  envelope i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact initial
    | succ m =>
      have hm : m  <  N := by omega
      have hpos : 0  <  (m+1:ℝ) := by positivity
      let f := fun h => b h*(v (m-h)-w (m-h))
      have hsum : (∑ h ∈ range (m+1), f h) =
          (∑ h ∈ range (m+1), b h*v (m-h)) -(∑ h ∈ range (m+1), b h*w (m-h)) := by
        simp [f,mul_sub,Finset.sum_sub_distrib]
      have htri := abs_sub (∑ h ∈ range (m+1), f h)
          ((m+1:ℝ)*w (m+1) - ∑ h ∈ range (m+1), b h*w (m-h))
      have id : (∑ h ∈ range (m+1), f h) -
          ((m+1:ℝ)*w (m+1) - ∑ h ∈ range (m+1), b h*w (m-h)) =
          (m+1:ℝ)*(v (m+1)-w (m+1)) := by
        rw [hsum, ← row m hm]
        ring
      rw [id,abs_mul,abs_of_pos hpos] at htri
      have hle : |∑ h ∈ range (m+1), f h|  ≤ 
          ∑ h ∈ range (m+1), |b h| * envelope (m-h) := by
        refine (abs_sum_le' f).trans (Finset.sum_le_sum ?_)
        intro h _
        rw [show f h = b h*(v (m-h)-w (m-h)) from rfl,abs_mul]
        exact mul_le_mul_of_nonneg_left (ih (m-h) (by omega) (by omega)) (abs_nonneg _)
      exact le_of_mul_le_mul_left (htri.trans ((add_le_add hle (defect m hm)).trans (gain m hm))) hpos

end MathLab.PhaseNine.Scalar


/- Source module: MarkedScalar -/

namespace MathLab.PhaseNine.Partitions
open Finset

/- Evaluate the marked set-partition row with a common upper limit on the marks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def markedValue (L n j : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (L+1), (coefficient n j k : ℝ) * t^k

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem markedShift (L n j : ℕ) (hn : n < L) (hj : 0 < j) (t : ℝ) :
    (∑ k ∈ range (L+1),
      ((if k=0 then 0 else coefficient n j (k-1) : ℕ) : ℝ)*t^k) =
      t * markedValue L n j t := by
  have ht : coefficient n j L = 0 :=
    coefficient_vanish n j L (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right L hj))
  unfold markedValue
  rw [Finset.sum_range_succ' (f := fun k =>
       ((if k=0 then 0 else coefficient n j (k-1) : ℕ) : ℝ)*t^k)]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, ite_true, Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ, ht]
  simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

/- At every real mark the polynomial of actual labelled set partitions
satisfies the first-block recurrence with a single scalar multiplier. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem marked_first_block (L m j : ℕ) (hm : m < L) (hj : 0 < j) (t : ℝ) :
    markedValue L (m+1) j t =
      ∑ h ∈ range (m+1), (m.choose h : ℝ) *
        ((if j  ≤  h+1 then t else 1) * markedValue L (m-h) j t) := by
  unfold markedValue
  simp_rw [full_first_block m j, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  split_ifs with hlarge
  · exact markedShift L (m-h) j (by omega) hj t
  · simp

/- Divide by label factorials and scale the variable. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def scaledValue (L n j : ℕ) (t a : ℝ) : ℝ :=
  a^n / n.factorial * markedValue L n j t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem choose_factor (m h : ℕ) (hh : h ≤ m) (a : ℝ) :
    (a^(m+1) / m.factorial) * m.choose h =
      (a^(h+1) / h.factorial) * (a^(m-h) / (m-h).factorial) := by
  have hf := Nat.choose_mul_factorial_mul_factorial hh
  have hfr : (m.choose h : ℝ) * h.factorial * (m-h).factorial = m.factorial := by
    exact_mod_cast hf
  have hp : a^(h+1) * a^(m-h) = a^(m+1) := by
    rw [← pow_add, show h+1+(m-h)=m+1 by omega]
  have h0 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (h.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m-h).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    _ = a^(m+1) * ((m.choose h : ℝ)*h.factorial*(m-h).factorial) := by ring
    _ = (m.factorial : ℝ) * (a^(h+1)*a^(m-h)) := by rw [hfr, hp, mul_comm]
    _ = _ := by ring

/- These are the exact coefficients to which the scalar residual theorem applies. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scaled_marked_recurrence (L m j : ℕ) (hm : m < L) (hj : 0 < j) (t a : ℝ) :
    (m+1:ℝ)*scaledValue L (m+1) j t a =
      ∑ h ∈ range (m+1), (a^(h+1)/h.factorial * (if j ≤ h+1 then t else 1)) *
        scaledValue L (m-h) j t a := by
  unfold scaledValue
  rw [marked_first_block L m j hm hj, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
  have hn : (m+1 : ℝ) ≠ 0 := by positivity
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, show (m+1:ℝ)*(a^(m+1)/((m+1)*m.factorial)) =
          a^(m+1)/m.factorial by field_simp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hle : h ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  rw [← mul_assoc, choose_factor m h hle]
  ring

end MathLab.PhaseNine.Partitions


/- Source module: MarkedJets -/

namespace MathLab.PhaseNine.Partitions
open Finset


/- Mark one of the large blocks and then remove the whole block.
The other k marks stay on the remaining n-h labels. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pointed_coefficient (n j k : ℕ) (hj : 0 < j) :
    coefficient n j (k+1) * (k+1) =
      ∑ h ∈ range (n+1), n.choose h *
        (if j ≤ h then coefficient (n-h) j k else 0) := by
  classical
  by_cases hn : n < j
  · have hw : n  <  (k+1)*j :=
      lt_of_lt_of_le hn (Nat.le_mul_of_pos_left j (Nat.succ_pos k))
    rw [coefficient_vanish n j (k+1) hw, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro h hh
    have ht := Finset.mem_range.mp hh
    simp only [if_neg (show ¬j ≤ h by omega), mul_zero]
  · let a := fun h => n.choose h * (if j ≤ h+1 then coefficient (n-h) j k
                                      else coefficient (n-h) j (k+1))
    have hfull : coefficient (n+1) j (k+1) = ∑ h ∈ range (n+1), a h := by
      simpa only [a, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using
        full_first_block n j (k+1)
    have hshort : coefficient (n+1) j (k+1) =
        coefficient n j (k+1)*(k+1) + ∑ h ∈ range j, a h := by
      simpa only [a, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using
        binomial_recurrence n j (k+1) hj
    have small : ((range (n+1)).filter fun h => h < j) = range j := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have split := Finset.sum_filter_add_sum_filter_not (range (n+1)) (fun h => h < j) a
    rw [small, ← hfull, hshort, Nat.add_comm (coefficient n j (k+1)*(k+1))] at split
    have he := Nat.add_left_cancel split
    rw [← he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : j ≤ h
    · simp only [if_pos hh, not_lt.mpr hh, not_false_eq_true, ite_true, a,
                 if_pos (show j ≤ h+1 by omega)]
    · simp [a,hh,Nat.lt_of_not_ge hh]


/- Coefficients after d formal differentiations in the mark. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def jetCoefficient (n j : ℕ) : ℕ → ℕ → ℕ
  | 0, k => coefficient n j k
  | d+1, k => jetCoefficient n j d (k+1)*(k+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pointed_jet (n j d k : ℕ) (hj : 0 < j) :
    jetCoefficient n j (d+1) k = ∑ h ∈ range (n+1),
      n.choose h * (if j ≤ h then jetCoefficient (n-h) j d k else 0) := by
  induction d generalizing k with
  | zero => exact pointed_coefficient n j k hj
  | succ d ih =>
    rw [jetCoefficient, ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hl : j ≤ h
    · simp only [if_pos hl,jetCoefficient, mul_assoc]
    · simp [hl]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def jetValue (L n j d : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (L+1), (jetCoefficient n j d k : ℝ)*t^k

/- Each mark derivative introduces a convolution by the large-block series.
This identity has no mark cutoff error, for all derivative orders d. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pointed_value (L n j d : ℕ) (hj : 0 < j) (t : ℝ) :
    jetValue L n j (d+1) t = ∑ h ∈ range (n+1), (n.choose h : ℝ) *
      (if j ≤ h then jetValue L (n-h) j d t else 0) := by
  unfold jetValue
  simp_rw [pointed_jet n j d _ hj, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  by_cases hi : j ≤ h <;> simp [hi]

end MathLab.PhaseNine.Partitions


/- Source module: MathLab.PartitionCounterexample.RealZeroTests -/
/-! Two necessary tests for real-rootedness. The vertical comparison allows
an exact certificate using only two evaluations of the original polynomial. -/
namespace RealZeroTests
open Polynomial
noncomputable section

/- The square modulus can only increase on moving vertically away from the real axis. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem vertical (f : ℝ[X]) (hf : f.Splits) (x y : ℝ) :
    (f.eval x)^2  ≤  Complex.normSq ((f.map Complex.ofRealHom).eval ⟨x,y⟩) := by
  refine Submonoid.closure_induction (motive := fun p _ =>
    (p.eval x)^2  ≤  Complex.normSq ((p.map Complex.ofRealHom).eval ⟨x,y⟩)) ?_ ?_ ?_ hf
  · rintro _ (⟨c,rfl⟩ | ⟨c,rfl⟩)
    · simp [Complex.normSq_apply, pow_two]
    · simp [Complex.normSq_apply, pow_two, add_mul, mul_add]
      nlinarith [sq_nonneg y]
  · simp
  · intro p q _ _ hp hq
    simp only [eval_mul, Polynomial.map_mul, map_mul, mul_pow]
    exact mul_le_mul hp hq (sq_nonneg _) (Complex.normSq_nonneg _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def laguerre (f : ℝ[X]) (x : ℝ) : ℝ :=
  (f.derivative.eval x)^2 - f.eval x * f.derivative.derivative.eval x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem laguerre_mul (f g : ℝ[X]) (x : ℝ) :
    laguerre (f*g) x = (f.eval x)^2 * laguerre g x + (g.eval x)^2 * laguerre f x := by
  simp only [laguerre, derivative_mul, derivative_add, eval_add, eval_mul]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem laguerre_nonneg (f : ℝ[X]) (hf : f.Splits) (x : ℝ) : 0  ≤  laguerre f x := by
  refine Submonoid.closure_induction (motive := fun p _ => 0  ≤  laguerre p x) ?_ ?_ ?_ hf
  · rintro _ (⟨c,rfl⟩ | ⟨c,rfl⟩) <;> simp [laguerre]
  · simp [laguerre]
  · intro f g _ _ h₁ h₂
    rw [laguerre_mul]
    exact add_nonneg (mul_nonneg (sq_nonneg _) h₂) (mul_nonneg (sq_nonneg _) h₁)

/- The strict integer comparison used by the two large-block rows. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem not_splits_of_row_test (f : ℝ[X]) (x : ℝ)
    (bad : 5 * (f.derivative.eval x)^2  <  f.eval x * f.derivative.derivative.eval x) :
    ¬ f.Splits := by
  intro hf
  have h := laguerre_nonneg f hf x
  unfold laguerre at h
  nlinarith [sq_nonneg (f.derivative.eval x)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem not_splits_of_vertical_drop (f : ℝ[X]) (x y : ℝ)
    (bad : Complex.normSq ((f.map Complex.ofRealHom).eval ⟨x,y⟩)  <  (f.eval x)^2) :
    ¬ f.Splits := fun hf => not_lt_of_ge (vertical f hf x y) bad

end
end RealZeroTests


/- Source module: MathLab.PartitionCounterexample.Horner -/

namespace PartitionCounterexample
open Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def polynomial : List Nat → ℝ[X]
  | [] => 0
  | c :: cs => C (c : ℝ) + X * polynomial cs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem jet_spec (cs : List Nat) :
    ((jet cs).value : ℝ) = ((jet cs).den : ℝ) * (polynomial cs).eval (-1 / 2) ∧
    ((jet cs).first : ℝ) = ((jet cs).den : ℝ) * (polynomial cs).derivative.eval (-1 / 2) ∧
    ((jet cs).second : ℝ) = ((jet cs).den : ℝ) *
      (polynomial cs).derivative.derivative.eval (-1 / 2) := by
  induction cs with
  | nil => simp [jet, polynomial]
  | cons c cs ih =>
    obtain ⟨hv, hd, hdd⟩ := ih
    simp only [jet, polynomial, derivative_add, derivative_C, derivative_mul,
      derivative_X, zero_add, one_mul, eval_add, eval_C, eval_mul, eval_X]
    push_cast
    rw [hv, hd, hdd]
    constructor
    · ring
    constructor <;> ring

/- A true integer comparison for a row is a certificate of a non-real root. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem not_splits_of_fails (n : Nat) (failure : rowFails n = true) :
    ¬ (polynomial (coefficients n)).Splits := by
  let t := jet (coefficients n)
  have hInt : 5 * t.first ^ 2  <  t.value * t.second := of_decide_eq_true failure
  have hReal : (5 : ℝ) * (t.first : ℝ) ^ 2  <  (t.value : ℝ) * (t.second : ℝ) := by
    exact_mod_cast hInt
  obtain ⟨hv, hd, hdd⟩ := jet_spec (coefficients n)
  dsimp [t] at hReal
  rw [hv, hd, hdd] at hReal
  apply RealZeroTests.not_splits_of_row_test _ (-1 / 2)
  by_contra! h
  have hprod := mul_nonneg (sq_nonneg ((jet (coefficients n)).den : ℝ)) (sub_nonneg.mpr h)
  nlinarith only [hprod, hReal]

end PartitionCounterexample


/- Source module: OriginalJet -/

namespace MathLab.PhaseNine.Partitions
open PartitionCounterexample Polynomial

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hornerCoefficient (cs : List ℕ) (k : ℕ) :
    (polynomial cs).coeff k = ((cs[k]?).getD 0 : ℕ) := by
  induction cs generalizing k with
  | nil => simp [polynomial]
  | cons c cs ih =>
    cases k <;> simp [polynomial, coeff_X_mul, coeff_X_mul_zero, ih]

/- Coefficients of every mark derivative of the original executable polynomial. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem original_jet_coefficient (n d k : ℕ) :
    ((Polynomial.derivative^[d]) (polynomial (coefficients n))).coeff k =
      (jetCoefficient n 9 d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    simp only [Function.iterate_zero_apply, jetCoefficient,hornerCoefficient,
      executable_labelled_counts, List.getElem?_map, List.getElem?_range]
    by_cases hk : k < n/9+1
    · simp [hk]
    · have bound : n < k*9 := by omega
      simp [hk,coefficient_vanish n 9 k bound]
  | succ d ih =>
    rw [Function.iterate_succ_apply',coeff_derivative, ih]
    simp [jetCoefficient,Nat.cast_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem outsideJet (n d k : ℕ) (hk : n/9 < k) : jetCoefficient n 9 d k=0 := by
  induction d generalizing k with
  | zero => exact coefficient_vanish n 9 k (by omega)
  | succ d ih =>
    rw [jetCoefficient, ih (k+1) (by omega),zero_mul]

/- The scalar convolution addresses the true d-th derivative, including
the value, slope and curvature used in the Laguerre certificate at n=18420. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem original_jet_value (n L d : ℕ) (hL : n/9 ≤ L) (t : ℝ) :
    ((Polynomial.derivative^[d]) (polynomial (coefficients n))).eval t =
      jetValue L n 9 d t := by
  have he : ((Polynomial.derivative^[d]) (polynomial (coefficients n))).natDegree  ≤  L := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [original_jet_coefficient, outsideJet n d k (by omega), Nat.cast_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le he) t]
  simp only [jetValue,original_jet_coefficient]

end MathLab.PhaseNine.Partitions


/- Source module: ScalarAssembly -/

namespace MathLab.PhaseTen.Scalar
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def conv (a x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range (n+1), a h * x (n-h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sumAbs (m : ℕ) (f : ℕ → ℝ) :
    |∑ h ∈ range m, f h|  ≤  ∑ h ∈ range m, |f h| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih le_rfl)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sumCap (m : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hc : ∀ h  <  m, |f h|  ≤  C) : |∑ h ∈ range m, f h|  ≤  m*C := by
  refine (sumAbs m f).trans ?_
  calc
    ∑ h ∈ range m, |f h|  ≤  ∑ _h ∈ range m, C :=
      sum_le_sum fun h hh => hc h (mem_range.mp hh)
    _ = _ := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem conv_norm {N : ℕ} {a x : ℕ → ℝ} {M P : ℝ}
    (ha : ∀ i  ≤  N, |a i|  ≤  M) (hx : ∀ i  ≤  N, |x i|  ≤  P) :
    |conv a x N|  ≤  (N+1:ℝ)*(M*P) := by
  unfold conv
  have bound := sumCap (N+1) (fun h => a h*x (N-h)) (M*P) (by
    intro h hh
    rw [abs_mul]
    exact mul_le_mul (ha h (by omega)) (hx (N-h) (by omega))
      (abs_nonneg _) ((abs_nonneg _).trans (ha h (by omega))))
  simpa only [Nat.cast_add, Nat.cast_one] using bound

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem conv_perturb {N : ℕ} {a k x p : ℕ → ℝ} {M R P : ℝ}
    (ha : ∀ i  ≤  N, |a i|  ≤  M) (hk : ∀ i  ≤  N, |a i-k i|  ≤  1)
    (hx : ∀ i  ≤  N, |x i-p i|  ≤  R) (hp : ∀ i  ≤  N, |p i|  ≤  P) :
    |conv a x N-conv k p N|  ≤  (N+1:ℝ)*(M*R+P) := by
  unfold conv
  rw [← sum_sub_distrib]
  have bound := sumCap (N+1) (fun h => a h*x (N-h)-k h*p (N-h)) (M*R+P) (by
    intro h hh
    have h₀ : h  ≤  N := by omega
    have h₁ : N-h  ≤  N := by omega
    rw [show a h*x (N-h)-k h*p (N-h) =
      a h*(x (N-h)-p (N-h)) + (a h-k h)*p (N-h) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _  ≤  M*R+1*P := add_le_add
        (mul_le_mul (ha h h₀) (hx _ h₁) (abs_nonneg _) ((abs_nonneg _).trans (ha h h₀)))
        (mul_le_mul (hk h h₀) (hp _ h₁) (abs_nonneg _) zero_le_one)
      _ = _ := by ring)
  simpa only [Nat.cast_add, Nat.cast_one] using bound

/- One bound for the actual second derivative and its finite integer convolution. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem conv_twice {N : ℕ} {a k x p : ℕ → ℝ} {M R P : ℝ}
    (ha : ∀ i  ≤  N, |a i|  ≤  M) (hk' : ∀ i  ≤  N, |k i|  ≤  M)
    (hk : ∀ i  ≤  N, |a i-k i|  ≤  1)
    (hx : ∀ i  ≤  N, |x i-p i|  ≤  R) (hp : ∀ i  ≤  N, |p i|  ≤  P) :
    |conv a (conv a x) N - conv k (conv k p) N|  ≤ 
      (N+1:ℝ)^2*(M^2*R+2*M*P) := by
  have hM := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hP := (abs_nonneg _).trans (hp 0 (Nat.zero_le _))
  have hR := (abs_nonneg _).trans (hx 0 (Nat.zero_le _))
  have small (i : ℕ) (hi : i ≤ N) : (i+1:ℝ)  ≤  (N+1:ℝ) := by exact_mod_cast Nat.succ_le_succ hi
  have h₁ (i : ℕ) (hi : i ≤ N) : |conv a x i-conv k p i|  ≤  (N+1:ℝ)*(M*R+P) :=
    (conv_perturb (fun h hh => ha h (hh.trans hi)) (fun h hh => hk h (hh.trans hi))
      (fun h hh => hx h (hh.trans hi)) (fun h hh => hp h (hh.trans hi))).trans
      (mul_le_mul_of_nonneg_right (small i hi) (by positivity))
  have h₂ (i : ℕ) (hi : i ≤ N) : |conv k p i|  ≤  (N+1:ℝ)*(M*P) :=
    (conv_norm (fun h hh => hk' h (hh.trans hi)) (fun h hh => hp h (hh.trans hi))).trans
      (mul_le_mul_of_nonneg_right (small i hi) (by positivity))
  exact (conv_perturb ha hk h₁ h₂).trans_eq (by ring)

/- Accept coefficientwise integer enclosures by induction. The kernel
b in this statement already includes the input denominator T. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residual_enclosure (N : ℕ) (b k x p r : ℕ → ℝ) (T D R P : ℝ)
    (ht : 0  <  T) (start : |x 0-p 0|  ≤  r 0)
    (row : ∀ m  <  N, T*(m+1:ℝ)*x (m+1) = ∑ h ∈ range (m+1), b h*x (m-h))
    (kernelError : ∀ h  <  N, |b h-k h|  ≤  1)
    (pCap : ∀ i  ≤  N, |p i|  ≤  P) (rCap : ∀ i  ≤  N, r i  ≤  R)
    (budget : (N:ℝ)*(R+P)  ≤  D)
    (defect : ∀ m  <  N, |T*(m+1:ℝ)*p (m+1) - ∑ h ∈ range (m+1), k h*p (m-h)|  ≤  D)
    (slack : ∀ m  <  N, (∑ h ∈ range (m+1), |k h| * r (m-h)) + 2*D  ≤  T*(m+1:ℝ)*r (m+1)) :
    ∀ i  ≤  N, |x i-p i|  ≤  r i := by
  have hP : 0  ≤  P := (abs_nonneg _).trans (pCap 0 (Nat.zero_le _))
  have hR : 0  ≤  R := (abs_nonneg _).trans (start.trans (rCap 0 (Nat.zero_le _)))
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact start
    | succ m =>
      have hm : m < N := by omega
      have hsum : |∑ h ∈ range (m+1), (b h*x (m-h) - k h*p (m-h))|  ≤ 
          (∑ h ∈ range (m+1), |k h| * r (m-h)) + D := by
        refine (sumAbs _ _).trans ?_
        calc
          _  ≤  ∑ h ∈ range (m+1), (|k h| * r (m-h) + (R+P)) := by
            apply sum_le_sum
            intro h hh
            have idx : m-h  ≤  N := by omega
            have prior := ih (m-h) (by omega) idx
            have hX : |x (m-h)|  ≤  R+P := by
              calc
                _ = |(x (m-h)-p (m-h))+p (m-h)| := by ring_nf
                _  ≤  _ := (abs_add_le _ _).trans (add_le_add (prior.trans (rCap _ idx)) (pCap _ idx))
            rw [show b h*x (m-h) - k h*p (m-h) =
                k h*(x (m-h)-p (m-h))+(b h-k h)*x (m-h) by ring]
            apply (abs_add_le _ _).trans
            rw [abs_mul,abs_mul]
            apply add_le_add (mul_le_mul_of_nonneg_left prior (abs_nonneg _))
            calc
              _  ≤  1*(R+P) := mul_le_mul (kernelError h (by have := mem_range.mp hh; omega)) hX (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          _  ≤  _ := by
            rw [sum_add_distrib]
            simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
              (show (m+1:ℝ)  ≤  N by exact_mod_cast hi) (add_nonneg hR hP)).trans budget)
      rw [sum_sub_distrib, ← row m hm] at hsum
      have tri := abs_sub (T*(m+1:ℝ)*x (m+1) - ∑ h ∈ range (m+1), k h*p (m-h))
          (T*(m+1:ℝ)*p (m+1) - ∑ h ∈ range (m+1), k h*p (m-h))
      rw [show (T*(m+1:ℝ)*x (m+1) - ∑ h ∈ range (m+1), k h*p (m-h)) -
          (T*(m+1:ℝ)*p (m+1) - ∑ h ∈ range (m+1), k h*p (m-h)) =
          (T*(m+1:ℝ))*(x (m+1)-p (m+1)) by ring, abs_mul,
          abs_of_pos (show 0  <  T*(m+1:ℝ) by positivity)] at tri
      exact le_of_mul_le_mul_left
        ((tri.trans (add_le_add hsum (defect m hm))).trans (by linarith only [slack m hm]))
        (by positivity : 0  <  T*(m+1:ℝ))

end MathLab.PhaseTen.Scalar


/- Source module: OriginalDisproof -/

namespace MathLab.PhaseTen.Scalar
open Finset Polynomial MathLab.PhaseNine.Partitions PartitionCounterexample

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def jet (L n d : ℕ) (t a : ℝ) :=
  a^n / n.factorial * jetValue L n 9 d t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def markSeries (a : ℝ) (s : ℕ) : ℝ :=
  if 9  ≤  s then a^s / s.factorial else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem splitWeight (n h : ℕ) (hh : h  ≤  n) (a : ℝ) :
    (a^n / n.factorial) * n.choose h =
      (a^h / h.factorial) * (a^(n-h) / (n-h).factorial) := by
  have hfac : (n.choose h : ℝ)*h.factorial*(n-h).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh
  have hpow : a^h * a^(n-h) = a^n := by rw [← pow_add, Nat.add_sub_of_le hh]
  have h0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (h.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n-h).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    _ = a^n * ((n.choose h : ℝ)*h.factorial*(n-h).factorial) := by ring
    _ = (n.factorial : ℝ) * (a^h*a^(n-h)) := by rw [hfac,hpow,mul_comm]
    _ = _ := by ring

/- These are derivatives of the labelled partition polynomial at its actual mark. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jet_step (L n d : ℕ) (t a : ℝ) :
    jet L n (d+1) t a = conv (markSeries a) (fun i => jet L i d t a) n := by
  unfold conv jet
  rw [pointed_value L n 9 d (by decide), mul_sum]
  apply sum_congr rfl
  intro h hh
  by_cases large : 9  ≤  h
  · simp only [if_pos large, markSeries, ← mul_assoc]
    rw [splitWeight n h (Nat.lt_succ_iff.mp (mem_range.mp hh))]
  · simp [markSeries,large]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_jet (N n d : ℕ) (hn : n/9  ≤  N) (t a : ℝ) :
    jet N n d t a = a^n / n.factorial *
       (((Polynomial.derivative^[d]) (polynomial (coefficients n))).eval t) := by
  unfold jet
  rw [original_jet_value n N d hn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem scaleConv (a x : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    conv (fun i => s*a i) (fun i => t*x i) n = (s*t)*conv a x n := by
  unfold conv
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/- Passing a single common positive scale through the two marking
convolutions gives precisely the three derivatives in the Laguerre test. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_three (N n : ℕ) (hn : n/9  ≤  N) (t a Q T : ℝ) :
    let f := fun i => jet N i 0 t a
    let l := markSeries a
    let u := fun i => T*l i
    let x := fun i => Q*f i
    let P := polynomial (coefficients n)
    let S := Q*T^2*(a^n/n.factorial)
    (T^2*x n = S*P.eval t) ∧ (T*conv u x n = S*P.derivative.eval t) ∧
      (conv u (conv u x) n = S*P.derivative.derivative.eval t) := by
  dsimp only
  have first (i : ℕ) : conv (markSeries a) (fun j => jet N j 0 t a) i = jet N i 1 t a :=
    (jet_step N i 0 t a).symm
  have second : conv (markSeries a) (fun j => jet N j 1 t a) n = jet N n 2 t a :=
    (jet_step N n 1 t a).symm
  constructor
  · rw [actual_jet N n 0 hn]
    simp only [Function.iterate_zero_apply]
    ring
  constructor
  · rw [scaleConv,first,actual_jet N n 1 hn]
    simp only [Function.iterate_one]
    ring
  · have inside (i : ℕ) : conv (fun j => T*markSeries a j) (fun j => Q*jet N j 0 t a) i =
        (T*Q)*jet N i 1 t a := by rw [scaleConv,first]
    rw [show conv (fun j => T*markSeries a j) (fun j => Q*jet N j 0 t a) =
        (fun i => (T*Q)*jet N i 1 t a) from funext inside, scaleConv,second,
        actual_jet N n 2 hn]
    change _ * (_ * ((polynomial (coefficients n)).derivative.derivative.eval t)) = _
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scaled_witness {P : ℝ[X]} {t S v d h : ℝ}
    (hv : v = S*P.eval t) (hd : d = S*P.derivative.eval t)
    (hh : h = S*P.derivative.derivative.eval t) (bad : d^2  <  v*h) : ¬P.Splits := by
  intro hs
  have necessary := RealZeroTests.laguerre_nonneg P hs t
  unfold RealZeroTests.laguerre at necessary
  rw [hv,hd,hh,mul_pow] at bad
  have hscale := mul_le_mul_of_nonneg_left (sub_nonneg.mp necessary) (sq_nonneg S)
  nlinarith only [bad,hscale]

end MathLab.PhaseTen.Scalar


/- Source module: MultiplierChecks -/
/-! Rounding checks on the actual integer multipliers. The denominator is
positive, so absolute integer residual at most its size means at most one
unit of error in the corresponding exact real coefficient. -/
namespace MathLab.PhaseTen.Input

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def T : Nat := 1 <<< 7700

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def entry (s : Nat) (k u : Int) : Bool :=
  let d : Int := Int.ofNat (factorial s)
  let num : Int := Int.ofNat (T*9^s)
  let w : Int := if s < 9 then 125000 else -60293
  let loss := 125000*d*k-(s:Int)*w*num
  let uloss := d*u-(if 9 ≤ s then num else 0)
  loss.natAbs  ≤  125000*factorial s && uloss.natAbs  ≤  factorial s &&
    0  ≤  u && u.natAbs  <  1 <<< 7711 && k.natAbs  <  1 <<< 7720

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def good (start : Nat) (ks us : List Int) : Bool :=
  ks.length == 64 && us.length == 64 &&
    (((ks.zip us).zipIdx start).all fun ((k,u),s) => entry s k u)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tail_start : T*9^1451  ≤  factorial 1450 := by decide +kernel

end MathLab.PhaseTen.Input


/- Source module: MultiplierMeaning -/

namespace MathLab.PhaseTen.Input


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem factorial_true (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, Nat.factorial_succ, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def knum (s : ℕ) : ℤ :=
  Int.ofNat s * (if s  <  9 then 125000 else -60293) * Int.ofNat (T*9^s)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unum (s : ℕ) : ℤ := if 9  ≤  s then Int.ofNat (T*9^s) else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def exactK (s : ℕ) : ℝ := (knum s : ℝ)/(125000*factorial s : ℕ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def exactU (s : ℕ) : ℝ := (unum s : ℝ)/(factorial s : ℕ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rounded {num k : ℤ} {d : ℕ} (hd : 0  <  d)
    (bound : ((d : ℤ)*k-num).natAbs  ≤  d) :
    |(num : ℝ)/(d : ℝ)-(k : ℝ)|  ≤  1 := by
  have castBound (x : ℤ) (h : x.natAbs  ≤  d) : |(x : ℝ)|  ≤  (d : ℝ) := by
    have hx : -((d:ℤ))  ≤  x ∧ x  ≤  (d:ℤ) := by cases x <;> simp_all <;> omega
    exact abs_le.mpr ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
  have pos : (0:ℝ)  <  d := by exact_mod_cast hd
  have h := castBound _ bound
  push_cast at h
  have id : (num:ℝ)/d-k = -(((d:ℝ)*k-num)/d) := by field_simp; ring
  rw [id,abs_neg,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem entry_sound (s : ℕ) (k u : ℤ) (ok : entry s k u = true) :
    |exactK s - k|  ≤  1 ∧ |exactU s - u|  ≤  1 := by
  have dpos : 0  <  factorial s := by rw [factorial_true]; exact Nat.factorial_pos _
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at ok
  constructor
  · apply rounded (Nat.mul_pos (by decide) dpos)
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    unfold knum
    first | exact ok.1 | exact ok.1.1.1.1
  · apply rounded dpos
    unfold unum
    first | exact ok.2.1 | exact ok.1.1.1.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tail_factorial (m : ℕ) (hm : 1450  ≤  m) : T*9^(m+1)  ≤  factorial m := by
  induction m, hm using Nat.le_induction with
  | base => exact tail_start
  | succ m hm ih =>
    rw [pow_succ, ← Nat.mul_assoc, factorial]
    exact (Nat.mul_le_mul_right 9 ih).trans (by
      rw [Nat.mul_comm (factorial m)]
      exact Nat.mul_le_mul_right (factorial m) (by omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tail_sound (s : ℕ) (hs : 1451  ≤  s) : |exactK s|  ≤  1 ∧ |exactU s|  ≤  1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  have h := tail_factorial m (by omega)
  have h1 : (m+1)*(T*9^(m+1))  ≤  factorial (m+1) := Nat.mul_le_mul_left (m+1) h
  have h2 : T*9^(m+1)  ≤  factorial (m+1) := (Nat.le_mul_of_pos_left _ (by omega)).trans h1
  have dpos : 0  <  factorial (m+1) := by rw [factorial_true]; exact Nat.factorial_pos _
  have hk : (knum (m+1)).natAbs  ≤  125000*factorial (m+1) := by
    have q := Nat.mul_le_mul (by decide : 60293  ≤  125000) h1
    rw [knum,if_neg (show ¬m+1 < 9 by omega),Int.natAbs_mul,Int.natAbs_mul]
    change ((m+1)*60293)*(T*9^(m+1))  ≤  _
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using q
  have hu : (unum (m+1)).natAbs  ≤  factorial (m+1) := by
    rw [unum,if_pos (show 9 ≤ m+1 by omega)]
    exact h2
  have k := rounded (num:=knum (m+1)) (k:=0) (Nat.mul_pos (by decide : 0 < 125000) dpos)
      (by simpa using hk)
  have u := rounded (num:=unum (m+1)) (k:=0) dpos (by simpa using hu)
  exact ⟨by simpa [exactK] using k, by simpa [exactU] using u⟩

end MathLab.PhaseTen.Input


/- Source module: ConvolutionPackets -/
/-! Signed polynomial evaluation in base 2^15104. Each input block contains
64 consecutive coefficients. The central 64 lanes of a pair of adjacent
block diagonals give the actual convolution, including both overlaps. -/
namespace MathLab.PhaseTen.Packets


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def width : Nat := 15104
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def length : Nat := 64
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radix : Int := Int.ofNat (1 <<< width)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pitch : Int := Int.ofNat (1 <<< (width*length))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def scale : Int := Int.ofNat (1 <<< 7700)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def defectLimit : Int := Int.ofNat (1 <<< 7735)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def encode (xs : List Int) : Int := xs.foldr (fun z acc => z + radix*acc) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexed (start : Nat) (xs : List Int) : Int :=
  encode ((xs.zipIdx start).map fun (z,i) => (i : Int)*z)

/- One high bit in each of n consecutive lanes. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bits (n : Nat) : Nat :=
  (((1 <<< (width*n))-1) / ((1 <<< width)-1)) <<< (width-1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ones (n : Nat) : Int := Int.ofNat (((1 <<< (width*n))-1) / ((1 <<< width)-1))

/- On a polynomial with coefficients of absolute value below half the
radix, adding half the radix to every lane turns nonnegativity into a bit. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def middleNonneg (value : Int) (start count : Nat) : Bool :=
  let padded := (value + Int.ofNat (bits (3*length))).toNat
  let mask := bits count <<< (width*(length+start))
  (padded &&& mask) == mask

/- An input block padded with zeroes. The sum of its coefficients evaluated
at the radix is a signed integer even when individual entries change sign. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Packet where
  center : List Int
  radius : List Int

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def within (p : Packet) : Bool :=
  p.center.length == length && p.radius.length == length &&
  p.center.all (fun x => x.natAbs  <  1 <<< 7050) &&
  p.radius.all (fun x => 0  ≤  x && x.natAbs  <  1 <<< 6900)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkBlock (b : Nat) (p : Packet) (centerDiagonal prevCenterDiagonal
    radiusDiagonal prevRadiusDiagonal : Int) : Bool :=
  let count := min length (18421-b*length)
  let first := if b=0 then 1 else 0
  let c := pitch*(scale*indexed (b*length) p.center-centerDiagonal)-prevCenterDiagonal
  let e := pitch*(scale*indexed (b*length) p.radius-radiusDiagonal)-prevRadiusDiagonal
  let cap := pitch*(defectLimit-1)*ones length
  within p && middleNonneg (cap+c) first (count-first) &&
    middleNonneg (cap-c) first (count-first) &&
    middleNonneg (e-pitch*(2*defectLimit)*ones length) first (count-first)

end MathLab.PhaseTen.Packets


/- Source module: ActualScalarRecurrence -/

namespace MathLab.PhaseTen.Actual
open Finset MathLab.PhaseNine.Partitions Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def rowMark : ℝ := (-60293:ℝ)/125000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Qnat : ℕ := 1 <<< 3750
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def trueX (n : ℕ) : ℝ :=
  (Qnat:ℝ)*scaledValue 18420 n 9 rowMark 9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trueX_jet (n : ℕ) :
    trueX n = (Qnat:ℝ)*Scalar.jet 18420 n 0 rowMark 9 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem weight_ratio (s : ℕ) :
    ((if s < 9 then (125000:ℤ) else -60293 : ℤ):ℝ)/125000 =
      (if 9 ≤ s then rowMark else 1) := by
  by_cases h : s < 9
  · rw [if_pos h, if_neg (by omega)]
    norm_num
  · rw [if_neg h, if_pos (by omega)]
    norm_num [rowMark]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nat_int_real (n : ℕ) : ((Int.ofNat n : ℤ):ℝ)=(n:ℝ) := by simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem kernel_fraction (N h : ℕ) (w : ℤ) :
    ((Int.ofNat (h+1)*w*Int.ofNat (N*9^(h+1)) : ℤ):ℝ) /
      ((125000*(h+1).factorial : ℕ):ℝ) =
    (N:ℝ)*((9:ℝ)^(h+1)/h.factorial*((w:ℝ)/125000)) := by
  simp only [Int.cast_mul, nat_int_real]
  rw [Nat.factorial_succ]
  push_cast
  have h₁ : (h.factorial:ℝ)≠0 := by positivity
  have h₂ : (h:ℝ)+1≠0 := by positivity
  field_simp
  <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scale_real : (scale:ℝ) = (Input.T:ℝ) := nat_int_real Input.T

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_formula (h : ℕ) :
    Input.exactK (h+1) = (scale:ℝ)*
      ((9:ℝ)^(h+1)/h.factorial*(if 9 ≤ h+1 then rowMark else 1)) := by
  rw [Input.exactK, Input.knum, Input.factorial_true, kernel_fraction,
    weight_ratio, scale_real]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem scale_row (m : ℕ) (g x : ℕ → ℝ) (s q : ℝ)
    (row : (m+1:ℝ)*x (m+1) = ∑ h ∈ range (m+1), g h*x (m-h)) :
    s*(m+1:ℝ)*(q*x (m+1)) =
      ∑ h ∈ range (m+1), (s*g h)*(q*x (m-h)) := by
  calc
    _ = (s*q)*((m+1:ℝ)*x (m+1)) := by ring
    _ = ∑ h ∈ range (m+1), (s*q)*(g h*x (m-h)) := by rw [row, mul_sum]
    _ = _ := sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem scale_marked (L m j : ℕ) (hm : m < L) (hj : 0 < j) (t a s q : ℝ) :
    s*(m+1:ℝ)*(q*scaledValue L (m+1) j t a) =
      ∑ h ∈ range (m+1),
        (s*(a^(h+1)/h.factorial*(if j ≤ h+1 then t else 1))) *
          (q*scaledValue L (m-h) j t a) :=
  scale_row m (fun h => a^(h+1)/h.factorial*(if j ≤ h+1 then t else 1))
    (fun n => scaledValue L n j t a) s q (scaled_marked_recurrence L m j hm hj t a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trueX_step (m : ℕ) (hm : m < 18420) :
    (scale:ℝ)*(m+1:ℝ)*trueX (m+1) =
      ∑ h ∈ range (m+1), Input.exactK (h+1)*trueX (m-h) := by
  unfold trueX
  simp_rw [kernel_formula]
  exact scale_marked 18420 m 9 hm (by decide) rowMark 9 (scale:ℝ) (Qnat:ℝ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem scaled_zero (L : ℕ) (t a : ℝ) :
    scaledValue L 0 9 t a=1 := by
  have vanish (k : ℕ) : coefficient 0 9 (k+1)=0 := coefficient_vanish _ _ _ (by omega)
  rw [scaledValue, markedValue, sum_range_succ']
  simp [vanish, coefficient_initial]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trueX_zero : trueX 0=(Qnat:ℝ) := by
  rw [trueX, scaled_zero, mul_one]


end MathLab.PhaseTen.Actual


/- Source module: PacketFamily -/

namespace MathLab.PhaseTen.Packets

/- The left-associated evaluation order matches the emitted row certificates.
The leading summand is kept directly, including when it is the only one. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def sumTerms (f : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => f 0
  | n+2 => sumTerms f (n+1) + f (n+1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def familyDiagonal (b : Nat) (k v : Nat → Int) : Int :=
  sumTerms (fun i => k i * v (b-i)) (min (b+1) 23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def previousDiagonal (b : Nat) (k v : Nat → Int) : Int :=
  match b with
  | 0 => 0
  | b+1 => familyDiagonal b k v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def acceptedAt (b : Nat) (ps : Nat → Packet) (ks : Nat → List Int) : Bool :=
  let k := fun i => encode (ks i)
  let a := fun i => encode ((ks i).map fun x => Int.ofNat x.natAbs)
  let p := fun i => encode (ps i).center
  let r := fun i => encode (ps i).radius
  checkBlock b (ps b) (familyDiagonal b k p) (previousDiagonal b k p)
    (familyDiagonal b a r) (previousDiagonal b a r)

end MathLab.PhaseTen.Packets


/- Source module: BlockConvolution -/

/-! A block diagonal is the sum of the products of all input block pairs on
that diagonal. Its coefficients above the first block width belong to the
next output block. All tapes below use zero-based indices. -/

namespace MathLab.PhaseTen.BlockConvolution

open Finset

variable {R : Type*} [Semiring R]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def convolution (a x : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n+1), a i * x (n-i)

/- Coefficient i of the product of two blocks, each of width L. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pairCoeff (L : ℕ) (a x : ℕ → R) (h k i : ℕ) : R :=
  ∑ r ∈ range L, if r  ≤  i ∧ i-r  <  L then a (h*L+r) * x (k*L+(i-r)) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def diagonal (L : ℕ) (a x : ℕ → R) (b i : ℕ) : R :=
  ∑ h ∈ range (b+1), pairCoeff L a x h (b-h) i

/- A genuinely empty previous diagonal at block zero. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def previous (L : ℕ) (a x : ℕ → R) (b i : ℕ) : R :=
  ∑ h ∈ range b, pairCoeff L a x h (b-1-h) i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
@[simp] theorem previous_zero (L : ℕ) (a x : ℕ → R) (i : ℕ) :
    previous L a x 0 i = 0 := by simp [previous]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
@[simp] theorem previous_succ (L : ℕ) (a x : ℕ → R) (b i : ℕ) :
    previous L a x (b+1) i = diagonal L a x b i := by
  simp [previous, diagonal]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem by_blocks (L b : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (b*L), f i) =
      ∑ h ∈ range b, ∑ r ∈ range L, f (h*L+r) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem one_full_block (L b h j : ℕ) (a x : ℕ → R)
    (hb : h  <  b) (hj : j  <  L) :
    (∑ r ∈ range L, a (h*L+r) * x (b*L+j-(h*L+r))) =
      pairCoeff L a x h (b-h) j + pairCoeff L a x h (b-1-h) (L+j) := by
  unfold pairCoeff
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  have low : (b-h)*L+h*L=b*L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
  have hi : (b-1-h)*L+h*L+L=b*L := by
    calc
      _ = (b-1-h+h+1)*L := by simp only [Nat.add_mul, Nat.one_mul]
      _ = b*L := by rw [show b-1-h+h+1=b by omega]
  by_cases hle : r  ≤  j
  · have pos : r  ≤  j ∧ j-r < L := by omega
    have neg : ¬(r  ≤  L+j ∧ L+j-r < L) := by omega
    rw [if_pos pos, if_neg neg, add_zero,
      show b*L+j-(h*L+r)=(b-h)*L+(j-r) by omega]
  · have neg : ¬(r  ≤  j ∧ j-r < L) := by omega
    have pos : r  ≤  L+j ∧ L+j-r < L := by omega
    rw [if_neg neg, if_pos pos, zero_add,
      show b*L+j-(h*L+r)=(b-1-h)*L+(L+j-r) by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem end_block (L b j : ℕ) (a x : ℕ → R) (hj : j  <  L) :
    pairCoeff L a x b 0 j =
      ∑ r ∈ range (j+1), a (b*L+r) * x (j-r) := by
  classical
  unfold pairCoeff
  let f : ℕ → R := fun r =>
    if r  ≤  j ∧ j-r < L then a (b*L+r)*x (0*L+(j-r)) else 0
  change (∑ r ∈ range L, f r) = _
  calc
    _ = ∑ r ∈ range (j+1), f r := by
      symm
      apply sum_subset (range_mono (by omega))
      intro r _ hr
      have h : ¬r ≤ j := by have := mt mem_range.mpr hr; omega
      simp [f, h]
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      have hr' := mem_range.mp hr
      simp [f, show r  ≤  j by omega, show j-r  <  L by omega]

/- Every ordinary coefficient is the low lane on its own diagonal plus
the high lane on the preceding diagonal. The width is arbitrary. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem convolution_eq_diagonals (L b j : ℕ) (a x : ℕ → R) (hj : j  <  L) :
    convolution a x (b*L+j) =
      diagonal L a x b j + previous L a x b (L+j) := by
  have last :
      (∑ r ∈ range (j+1), a (b*L+r)*x (b*L+j-(b*L+r))) =
        pairCoeff L a x b 0 j := by
    rw [end_block L b j a x hj]
    apply sum_congr rfl
    intro r _
    rw [show b*L+j-(b*L+r)=j-r by omega]
  unfold convolution
  rw [show b*L+j+1=b*L+(j+1) by omega, sum_range_add,
    by_blocks L b (fun i => a i * x (b*L+j-i)), last]
  have split :
      (∑ h ∈ range b, ∑ r ∈ range L, a (h*L+r)*x (b*L+j-(h*L+r))) =
        ∑ h ∈ range b,
          (pairCoeff L a x h (b-h) j + pairCoeff L a x h (b-1-h) (L+j)) :=
    sum_congr rfl (fun h hh => one_full_block L b h j a x (mem_range.mp hh) hj)
  rw [split, sum_add_distrib]
  unfold diagonal previous
  rw [sum_range_succ]
  simp only [Nat.sub_self]
  ac_rfl

/- The clipped count used by the last output block includes exactly the
lanes whose physical coefficient indices precede the exclusive cutoff. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lane_before_cut (L b j stop : ℕ) :
    j  <  min L (stop-b*L) ↔ j < L ∧ b*L+j < stop := by
  rw [lt_min_iff]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def cut (stop : ℕ) (a : ℕ → R) (i : ℕ) : R := if i < stop then a i else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem before_cut (stop n : ℕ) (a x : ℕ → R) (hn : n < stop) :
    convolution (cut stop a) (cut stop x) n = convolution a x n := by
  unfold convolution
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp [cut, show i  <  stop by omega, show n-i  <  stop by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem last_block (L b j stop : ℕ) (a x : ℕ → R)
    (hj : j  <  min L (stop-b*L)) :
    convolution a x (b*L+j) =
      diagonal L (cut stop a) (cut stop x) b j +
      previous L (cut stop a) (cut stop x) b (L+j) := by
  obtain ⟨hw, hn⟩ := (lane_before_cut L b j stop).mp hj
  exact (before_cut stop (b*L+j) a x hn).symm.trans
    (convolution_eq_diagonals L b j (cut stop a) (cut stop x) hw)

/- Python omits multiplier blocks beyond the packet count. If the
multiplier tape is zero there, this truncation is an equality. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem diagonal_truncate (L b i blocks : ℕ) (a x : ℕ → R)
    (ha : ∀ k, blocks*L ≤ k → a k=0) :
    diagonal L a x b i =
      ∑ h ∈ range (min (b+1) blocks), pairCoeff L a x h (b-h) i := by
  classical
  unfold diagonal
  symm
  apply sum_subset (range_mono (Nat.min_le_left _ _))
  intro h hh hnot
  have hb := mem_range.mp hh
  have outside : blocks  ≤  h := by
    apply Nat.le_of_not_gt
    intro lt
    exact hnot (mem_range.mpr (lt_min hb lt))
  have prod := Nat.mul_le_mul_right L outside
  unfold pairCoeff
  apply sum_eq_zero
  intro r _
  simp [ha (h*L+r) (by omega)]

/- The actual input block polynomial with lane r as the coefficient of X^r. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def blockPoly (L : ℕ) (a : ℕ → R) (h : ℕ) : Polynomial R :=
  ∑ r ∈ range L, Polynomial.monomial r (a (h*L+r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockPoly_coeff (L : ℕ) (a : ℕ → R) (h i : ℕ) :
    (blockPoly L a h).coeff i = if i < L then a (h*L+i) else 0 := by
  classical
  simp [blockPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polynomial_convolution (p q : Polynomial R) (n : ℕ) :
    (p*q).coeff n = convolution (fun i => p.coeff i) (fun i => q.coeff i) n := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem swap_limits (u v : ℕ) (f : ℕ → R) :
    (∑ r ∈ range u, if r < v then f r else 0) =
      ∑ r ∈ range v, if r < u then f r else 0 := by
  classical
  have hs : (range u).filter (fun r => r < v) = (range v).filter (fun r => r < u) := by
    ext r
    simp [and_comm]
  simpa only [sum_filter] using congrArg (fun s : Finset ℕ => ∑ r ∈ s, f r) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pairPoly_coeff (L : ℕ) (a x : ℕ → R) (h k i : ℕ) :
    (blockPoly L a h * blockPoly L x k).coeff i = pairCoeff L a x h k i := by
  rw [polynomial_convolution]
  unfold convolution
  simp only [blockPoly_coeff]
  let f : ℕ → R := fun r =>
    a (h*L+r) * (if i-r < L then x (k*L+(i-r)) else 0)
  calc
    _ = ∑ r ∈ range (i+1), if r < L then f r else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases hr : r < L <;> simp [hr, f]
    _ = ∑ r ∈ range L, if r < i+1 then f r else 0 := swap_limits _ _ f
    _ = _ := by
      unfold pairCoeff
      apply sum_congr rfl
      intro r _
      by_cases h1 : r ≤ i <;> by_cases h2 : i-r < L <;>
        simp [f, Nat.lt_succ_iff, h1, h2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def diagonalPoly (L : ℕ) (a x : ℕ → R) (b : ℕ) : Polynomial R :=
  ∑ h ∈ range (b+1), blockPoly L a h * blockPoly L x (b-h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def previousPoly (L : ℕ) (a x : ℕ → R) (b : ℕ) : Polynomial R :=
  ∑ h ∈ range b, blockPoly L a h * blockPoly L x (b-1-h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem diagonalPoly_coeff (L : ℕ) (a x : ℕ → R) (b i : ℕ) :
    (diagonalPoly L a x b).coeff i = diagonal L a x b i := by
  simp only [diagonalPoly, Polynomial.finsetSum_coeff, pairPoly_coeff, diagonal]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem previousPoly_coeff (L : ℕ) (a x : ℕ → R) (b i : ℕ) :
    (previousPoly L a x b).coeff i = previous L a x b i := by
  simp only [previousPoly, Polynomial.finsetSum_coeff, pairPoly_coeff, previous]

/- Ordinary polynomial multiplication, partitioned into exactly the two
block-product diagonals that enter the packed checker. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polynomial_block_convolution (p q : Polynomial R) (L b j : ℕ) (hj : j < L) :
    (p*q).coeff (b*L+j) =
      (diagonalPoly L (fun i => p.coeff i) (fun i => q.coeff i) b).coeff j +
      (previousPoly L (fun i => p.coeff i) (fun i => q.coeff i) b).coeff (L+j) := by
  rw [polynomial_convolution, diagonalPoly_coeff, previousPoly_coeff]
  exact convolution_eq_diagonals L b j _ _ hj


end MathLab.PhaseTen.BlockConvolution


/- Source module: BlockPacketEvaluation -/

/-! A low-first packet is an ordinary integer polynomial evaluated at the
shared radix. Signed inputs and zero-padded final packets use the same law. -/
namespace MathLab.PhaseTen.BlockConvolution

open Finset
open MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def listPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | v :: vs => Polynomial.C v + Polynomial.X * listPoly vs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_listPoly (y : ℤ) (vs : List ℤ) :
    (listPoly vs).eval y = vs.foldr (fun v acc => v+y*acc) 0 := by
  induction vs with
  | nil => simp [listPoly]
  | cons v vs ih => simp [listPoly, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem listPoly_coeff (vs : List ℤ) (i : ℕ) :
    (listPoly vs).coeff i = (vs[i]?).getD 0 := by
  induction vs generalizing i with
  | nil => simp [listPoly]
  | cons v vs ih =>
    cases i with
    | zero => simp [listPoly]
    | succ i =>
      rw [listPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ]
      simp [ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encode_eq_eval (vs : List ℤ) :
    encode vs = (listPoly vs).eval radix := (eval_listPoly radix vs).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockPoly_of_entries (L h : ℕ) (a : ℕ → ℤ) (vs : List ℤ)
    (entries : ∀ i, (vs[i]?).getD 0 = if i < L then a (h*L+i) else 0) :
    listPoly vs = blockPoly L a h := by
  apply Polynomial.ext
  intro i
  rw [listPoly_coeff, blockPoly_coeff, entries]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encode_block (L h : ℕ) (a : ℕ → ℤ) (vs : List ℤ)
    (entries : ∀ i, (vs[i]?).getD 0 = if i < L then a (h*L+i) else 0) :
    encode vs = (blockPoly L a h).eval radix := by
  rw [encode_eq_eval, blockPoly_of_entries L h a vs entries]

/- The integer diagonal formed by the emitter, including its multiplier
packet-count cutoff. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packetDiagonal (b blocks : ℕ) (k p : ℕ → List ℤ) : ℤ :=
  ∑ h ∈ range (min (b+1) blocks), encode (k h) * encode (p (b-h))

/- Evaluation respects the actual truncated list of packet products. The
hypotheses identify each stored packet with consecutive coefficient lanes
and assert that omitted multiplier packets represent the zero polynomial. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packetDiagonal_eq_eval (L b blocks : ℕ) (a x : ℕ → ℤ) (k p : ℕ → List ℤ)
    (ak : ∀ h i, ((k h)[i]?).getD 0 = if i < L then a (h*L+i) else 0)
    (xp : ∀ h i, ((p h)[i]?).getD 0 = if i < L then x (h*L+i) else 0)
    (ha : ∀ i, blocks*L ≤ i → a i=0) :
    packetDiagonal b blocks k p = (diagonalPoly L a x b).eval radix := by
  classical
  let ev := Polynomial.evalRingHom radix
  change _ = ev (∑ h ∈ range (b+1), blockPoly L a h * blockPoly L x (b-h))
  rw [map_sum]
  let f : ℕ → ℤ := fun h => ev (blockPoly L a h * blockPoly L x (b-h))
  calc
    _ = ∑ h ∈ range (min (b+1) blocks), f h := by
      unfold packetDiagonal
      apply sum_congr rfl
      intro h _
      change _ = ev (_ * _)
      rw [map_mul, encode_block L h a (k h) (ak h),
        encode_block L (b-h) x (p (b-h)) (xp (b-h))] <;> rfl
    _ = ∑ h ∈ range (b+1), f h := by
      apply sum_subset (range_mono (Nat.min_le_left _ _))
      intro h hh hn
      have hh' := mem_range.mp hh
      have outside : blocks  ≤  h := by
        apply Nat.le_of_not_gt
        intro lt
        exact hn (mem_range.mpr (lt_min hh' lt))
      have hp := Nat.mul_le_mul_right L outside
      have hz : blockPoly L a h = 0 := by
        apply Polynomial.ext
        intro i
        simp [blockPoly_coeff, ha (h*L+i) (by omega)]
      simp [f, hz]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def previousPacketDiagonal (b blocks : ℕ) (k p : ℕ → List ℤ) : ℤ :=
  match b with
  | 0 => 0
  | b+1 => packetDiagonal b blocks k p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem previousPacketDiagonal_eq_eval (L b blocks : ℕ)
    (a x : ℕ → ℤ) (k p : ℕ → List ℤ)
    (ak : ∀ h i, ((k h)[i]?).getD 0 = if i < L then a (h*L+i) else 0)
    (xp : ∀ h i, ((p h)[i]?).getD 0 = if i < L then x (h*L+i) else 0)
    (ha : ∀ i, blocks*L ≤ i → a i=0) :
    previousPacketDiagonal b blocks k p = (previousPoly L a x b).eval radix := by
  cases b with
  | zero => simp [previousPacketDiagonal, previousPoly]
  | succ b =>
    simpa [previousPacketDiagonal, previousPoly, diagonalPoly] using
      packetDiagonal_eq_eval L b blocks a x k p ak xp ha

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def joinedPoly (L b : ℕ) (a x : ℕ → ℤ) : Polynomial ℤ :=
  Polynomial.X^L * diagonalPoly L a x b + previousPoly L a x b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joinedPoly_coeff (L b j : ℕ) (a x : ℕ → ℤ) (hj : j < L) :
    (joinedPoly L b a x).coeff (L+j) = convolution a x (b*L+j) := by
  rw [joinedPoly, Polynomial.coeff_add,
    show L+j=j+L by omega, Polynomial.coeff_X_pow_mul,
    diagonalPoly_coeff, previousPoly_coeff, show j+L=L+j by omega]
  exact (convolution_eq_diagonals L b j a x hj).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joinedPoly_eval (L b blocks : ℕ) (a x : ℕ → ℤ) (k p : ℕ → List ℤ)
    (ak : ∀ h i, ((k h)[i]?).getD 0 = if i < L then a (h*L+i) else 0)
    (xp : ∀ h i, ((p h)[i]?).getD 0 = if i < L then x (h*L+i) else 0)
    (ha : ∀ i, blocks*L ≤ i → a i=0) :
    (joinedPoly L b a x).eval radix =
      radix^L * packetDiagonal b blocks k p + previousPacketDiagonal b blocks k p := by
  rw [packetDiagonal_eq_eval L b blocks a x k p ak xp ha,
    previousPacketDiagonal_eq_eval L b blocks a x k p ak xp ha]
  simp [joinedPoly]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shifted_one_pow (w L : ℕ) :
    ((1 <<< (w*L) : ℕ) : ℤ) = ((1 <<< w : ℕ) : ℤ)^L := by
  simp [Nat.shiftLeft_eq, pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packet_pitch : pitch = radix^length := shifted_one_pow width length

/- Read a coefficient directly from the packet containing it, with short
packets zero-padded. This avoids a separate witness per coefficient. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def tape (L : ℕ) (packets : ℕ → List ℤ) (n : ℕ) : ℤ :=
  ((packets (n/L))[n%L]?).getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tape_entries (L : ℕ) (packets : ℕ → List ℤ)
    (sizes : ∀ h, (packets h).length ≤ L) (h i : ℕ) :
    ((packets h)[i]?).getD 0 = if i < L then tape L packets (h*L+i) else 0 := by
  by_cases hi : i < L
  · have hd : (h*L+i)/L=h := Nat.div_eq_of_lt_le (by omega)
      (by rw [Nat.succ_mul]; omega)
    simp [tape, hi, hd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  · have hn : (packets h).length ≤ i := (sizes h).trans (by omega)
    simp [hi, List.getElem?_eq_none hn]

/- A single integer whose evaluation and actual mathematical convolution
coefficient are both determined solely by the stored packet families. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem stored_pair_semantics (L b j blocks : ℕ) (k p : ℕ → List ℤ)
    (ks : ∀ h, (k h).length ≤ L) (ps : ∀ h, (p h).length ≤ L)
    (empty : ∀ h, blocks ≤ h → k h=[]) (hj : j < L) :
    ∃ P : Polynomial ℤ,
      P.eval radix = radix^L * packetDiagonal b blocks k p +
        previousPacketDiagonal b blocks k p ∧
      P.coeff (L+j) = convolution (tape L k) (tape L p) (b*L+j) := by
  have hL : 0 < L := by omega
  have ha (n : ℕ) (hn : blocks*L ≤ n) : tape L k n=0 := by
    have hb : blocks ≤ n/L := (Nat.le_div_iff_mul_le hL).mpr hn
    simp [tape, empty _ hb]
  exact ⟨joinedPoly L b (tape L k) (tape L p),
    joinedPoly_eval L b blocks _ _ k p (tape_entries L k ks) (tape_entries L p ps) ha,
    joinedPoly_coeff L b j _ _ hj⟩


end MathLab.PhaseTen.BlockConvolution


/- Source module: TapeFacts -/

namespace MathLab.PhaseTen
open Packets BlockConvolution Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sumTerms_eq_range (f : ℕ → ℤ) (m : ℕ) :
    sumTerms f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [sumTerms]
  | succ m ih =>
    cases m with
    | zero => simp [sumTerms]
    | succ m => rw [sum_range_succ, ← ih]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem family_eq_packet (b : ℕ) (k p : ℕ → List ℤ) :
    familyDiagonal b (fun i => encode (k i)) (fun i => encode (p i)) =
      packetDiagonal b 23 k p := by
  unfold familyDiagonal packetDiagonal
  apply sumTerms_eq_range

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem previous_eq_packet (b : ℕ) (k p : ℕ → List ℤ) :
    previousDiagonal b (fun i => encode (k i)) (fun i => encode (p i)) =
      previousPacketDiagonal b 23 k p := by
  cases b with
  | zero => rfl
  | succ b => exact family_eq_packet b k p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem accepted_within (b : ℕ) (ps : ℕ → Packet) (ks : ℕ → List ℤ)
    (ok : acceptedAt b ps ks = true) : within (ps b) = true := by
  simp only [acceptedAt, checkBlock, Bool.and_eq_true] at ok
  exact ok.1.1.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem within_entries (p : Packet) (ok : within p = true) :
    p.center.length = length ∧ p.radius.length = length ∧
    (∀ z ∈ p.center, z.natAbs  <  1 <<< 7050) ∧
    (∀ z ∈ p.radius, 0  ≤  z ∧ z.natAbs  <  1 <<< 6900) := by
  simp only [within, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem good_lengths (s : ℕ) (ks us : List ℤ)
    (ok : Input.good s ks us = true) : ks.length=64 ∧ us.length=64 := by
  simp only [Input.good, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem good_entry (start : ℕ) (ks us : List ℤ)
    (ok : Input.good start ks us = true) (i : ℕ) (hi : i  <  64) :
    Input.entry (start+i) (ks[i]?.getD 0) (us[i]?.getD 0) = true := by
  obtain ⟨hk,hu⟩ := good_lengths start ks us ok
  have hk' : i  <  ks.length := hk ▸ hi
  have hu' : i  <  us.length := hu ▸ hi
  let zs := (ks.zip us).zipIdx start
  have hz : i  <  zs.length := by simpa [zs, hk, hu] using hi
  have hzmem := List.getElem_mem (l := zs) (n := i) hz
  simp only [Input.good, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.2 _ hzmem
  simpa [zs, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hu',
    Nat.add_comm] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem tape_cap (v : ℕ → List ℤ) (L C : ℕ)
    (bounds : ∀ h, ∀ z ∈ v h, z.natAbs  ≤  C) (n : ℕ) :
    (tape L v n).natAbs  ≤  C := by
  unfold tape
  cases eq : (v (n/L))[n%L]? with
  | none => simp
  | some z => exact bounds _ z (List.mem_of_getElem? eq)

end MathLab.PhaseTen


/- Source module: GlobalCertifiedTapes -/

namespace MathLab.PhaseTen.GlobalCertified
open Packets BlockConvolution

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class Data where
  rows : ℕ → Packet
  kernels : ℕ → List ℤ
  marks : ℕ → List ℤ

variable [Data]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def actualTape : ℕ → Packet := Data.rows
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelTape (b : ℕ) : List ℤ := if b  <  23 then Data.kernels b else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markTape (b : ℕ) : List ℤ := if b  <  23 then Data.marks b else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allBlocks : Bool := (List.range 288).all fun b => acceptedAt b actualTape kernelTape
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allInputs : Bool := (List.range 23).all fun b => Input.good (b*64) (kernelTape b) (markTape b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centers (h : ℕ) : List ℤ := if h < 288 then (actualTape h).center else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radii (h : ℕ) : List ℤ := if h < 288 then (actualTape h).radius else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def p := tape length centers
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def r := tape length radii
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k := tape length kernelTape
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def u := tape length markTape

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class Valid : Prop where
  withinRows : ∀ b, b < 288 → within (actualTape b)=true
  inputs : ∀ b, b < 23 → Input.good (b*64) (kernelTape b) (markTape b)=true
  residuals : ∀ i : ℕ, 0 < i → i ≤ 18420 →
    (scale*(i:ℤ)*p i-convolution k p i).natAbs < defectLimit.toNat ∧
      2*defectLimit ≤ scale*(i:ℤ)*r i-convolution (fun j => Int.ofNat (k j).natAbs) r i

variable [Valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allInputPackets (b : ℕ) (hb : b < 23) : Input.good (b*64) (kernelTape b) (markTape b)=true := Valid.inputs b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lists_ok (b : ℕ) (hb : b < 288) : within (actualTape b) = true :=
  Valid.withinRows b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_sizes (h : ℕ) : (centers h).length ≤ length ∧ (radii h).length ≤ length := by
  by_cases hh : h < 288
  · obtain ⟨hc,hr,_,_⟩ := within_entries _ (lists_ok h hh)
    simp only [centers,radii,if_pos hh,hc,hr,le_refl,and_self]
  · simp [centers,radii,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_entries (h : ℕ) : ∀ z ∈ centers h, z.natAbs  ≤  2^7050 := by
  by_cases hh : h < 288
  · rw [centers,if_pos hh]
    intro z hz
    have t := (within_entries _ (lists_ok h hh)).2.2.1 z hz
    exact t.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])
  · simp [centers,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_entries (h : ℕ) : ∀ z ∈ radii h, 0 ≤ z ∧ z.natAbs ≤ 2^6900 := by
  by_cases hh : h < 288
  · rw [radii,if_pos hh]
    intro z hz
    obtain ⟨hn,ht⟩ := (within_entries _ (lists_ok h hh)).2.2.2 z hz
    exact ⟨hn,ht.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])⟩
  · simp [radii,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem caps (i : ℕ) : (p i).natAbs ≤ 2^7050 ∧ (r i).natAbs ≤ 2^6900 :=
  ⟨tape_cap centers length _ center_entries i,
   tape_cap radii length _ (fun h z hz => (radius_entries h z hz).2) i⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem absent_kernel (b : ℕ) (hb : 23 ≤ b) : kernelTape b = [] ∧ markTape b=[] := by
  simp [kernelTape, markTape, show ¬b < 23 by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem input_sizes (h : ℕ) : (kernelTape h).length ≤ length ∧ (markTape h).length ≤ length := by
  by_cases hh : h < 23
  · obtain ⟨hk,hu⟩ := good_lengths _ _ _ (allInputPackets h hh)
    rw [hk,hu]
    decide
  · obtain ⟨hk,hu⟩ := absent_kernel h (by omega)
    simp [hk,hu]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem input_at (s : ℕ) (hb : s/64 < 23) : Input.entry s (k s) (u s) = true := by
  have hi := Nat.mod_lt s (by decide : 0 < 64)
  have t := good_entry _ _ _ (allInputPackets (s/64) hb) (s%64) hi
  rw [show s/64*64+s%64=s by omega] at t
  exact t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem outside_input (s : ℕ) (hs : 23 ≤ s/64) : k s=0 ∧ u s=0 := by
  obtain ⟨hk,hu⟩ := absent_kernel _ hs
  change ((kernelTape (s/64))[s%64]?).getD 0=0 ∧ ((markTape (s/64))[s%64]?).getD 0=0
  simp [hk,hu]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rounded (s : ℕ) :
    |Input.exactK s-(k s:ℝ)|  ≤  1 ∧ |Input.exactU s-(u s:ℝ)|  ≤  1 := by
  by_cases hs : s/64 < 23
  · exact Input.entry_sound _ _ _ (input_at _ hs)
  · obtain ⟨hk,hu⟩ := outside_input s (by omega)
    simpa [hk,hu] using Input.tail_sound s (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_cap (s : ℕ) : (k s).natAbs  ≤  2^7720 := by
  by_cases hs : s/64 < 23
  · have h := input_at s hs
    simp only [Input.entry, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])
  · rw [(outside_input s (by omega)).1]
    exact Nat.zero_le _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_row_residual (i : ℕ) (hi : 0 < i) (hn : i ≤ 18420) :
    (scale*(i:ℤ)*p i-convolution k p i).natAbs < defectLimit.toNat ∧
      2*defectLimit ≤ scale*(i:ℤ)*r i-convolution (fun j => Int.ofNat (k j).natAbs) r i :=
  Valid.residuals i hi hn

end MathLab.PhaseTen.GlobalCertified


/- Source module: GlobalCertifiedEnclosure -/

namespace MathLab.PhaseTen.GlobalCertified
open Finset Packets BlockConvolution Actual

variable [Data] [Valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem absolute_cast (z : ℤ) : |(z:ℝ)|=(z.natAbs:ℝ) := by
  cases z <;> simp [Int.negSucc_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem real_abs_bound (z : ℤ) (C : ℕ) (h : z.natAbs ≤ C) :
    |(z:ℝ)| ≤ (C:ℝ) := by
  rw [absolute_cast]
  exact_mod_cast h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem real_limit (z d : ℤ) (hd : 0 ≤ d) (h : z.natAbs < d.toNat) :
    |(z:ℝ)| ≤ (d:ℝ) :=
  (real_abs_bound z d.toNat h.le).trans_eq
    ((nat_int_real d.toNat).symm.trans (congrArg (fun v : ℤ => (v:ℝ)) (Int.toNat_of_nonneg hd)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shifted_convolution (m : ℕ) (a v : ℕ → ℤ) (base : a 0=0) :
    ((MathLab.PhaseTen.BlockConvolution.convolution a v (m+1) : ℤ):ℝ) =
      ∑ h ∈ range (m+1), (a (h+1):ℝ)*(v (m-h):ℝ) := by
  unfold MathLab.PhaseTen.BlockConvolution.convolution
  rw [sum_range_succ']
  simp only [base, zero_mul, add_zero, Nat.add_sub_add_right, Int.cast_sum, Int.cast_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem succ_cast (m : ℕ) : (((m+1:ℕ):ℤ):ℝ)=(m:ℝ)+1 :=
  (nat_int_real (m+1)).trans (by rw [Nat.cast_add, Nat.cast_one])

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cast_step (m : ℕ) (a p r : ℕ → ℤ) (s d : ℤ) (dpos : 0 ≤ d)
    (a0 : a 0=0)
    (bounds : (s*((m+1:ℕ):ℤ)*p (m+1)-MathLab.PhaseTen.BlockConvolution.convolution a p (m+1)).natAbs < d.toNat ∧
      2*d ≤ s*((m+1:ℕ):ℤ)*r (m+1)-
        MathLab.PhaseTen.BlockConvolution.convolution (fun i => Int.ofNat (a i).natAbs) r (m+1)) :
    |(s:ℝ)*(m+1:ℝ)*(p (m+1):ℝ)-
      ∑ h ∈ range (m+1), (a (h+1):ℝ)*(p (m-h):ℝ)| ≤ (d:ℝ) ∧
    (∑ h ∈ range (m+1), |(a (h+1):ℝ)| * (r (m-h):ℝ))+2*(d:ℝ)  ≤ 
      (s:ℝ)*(m+1:ℝ)*(r (m+1):ℝ) := by
  constructor
  · have h := real_limit _ d dpos bounds.1
    simpa only [Int.cast_sub, Int.cast_mul, succ_cast, Int.cast_add, Int.cast_natCast,
      Nat.cast_add, Int.cast_one, Nat.cast_one, shifted_convolution m a p a0] using h
  · let aAbs := fun i => Int.ofNat (a i).natAbs
    have aZero : aAbs 0=0 := by simp [aAbs,a0]
    have castAbs (i : ℕ) : (aAbs i:ℝ) = |(a i:ℝ)| :=
      (nat_int_real _).trans (absolute_cast _).symm
    have hz : ((2*d:ℤ):ℝ)  ≤  ((s*((m+1:ℕ):ℤ)*r (m+1)-MathLab.PhaseTen.BlockConvolution.convolution aAbs r (m+1) : ℤ):ℝ) := by
      exact_mod_cast bounds.2
    simp only [Int.cast_sub, Int.cast_mul, succ_cast, Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_add, Int.cast_one, Nat.cast_one,
      shifted_convolution m aAbs r aZero, castAbs] at hz
    linarith only [hz]




set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_nonneg (i : ℕ) : 0 ≤ r i := by
  unfold r tape
  cases e : (radii (i/length))[i%length]? with
  | none => exact le_refl 0
  | some z => exact (radius_entries _ z (List.mem_of_getElem? e)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem budget_nat : 18420*((2:ℕ)^6900+2^7050) ≤ (1 <<< 7735) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem budget_real :
    (18420:ℝ)*(((2^6900:ℕ):ℝ)+((2^7050:ℕ):ℝ)) ≤ (defectLimit:ℝ) := by
  have n : ((18420*((2:ℕ)^6900+2^7050):ℕ):ℝ)  ≤  ((1 <<< 7735 : ℕ):ℝ) :=
    Nat.cast_le.mpr budget_nat
  have rhs : (defectLimit:ℝ)=((1 <<< 7735 : ℕ):ℝ) := nat_int_real _
  rw [rhs]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem scale_positive : 0 < (scale:ℝ) := by
  have natpos : 0 < Input.T := by
    rw [Input.T, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos _
  rw [scale_real]
  exact_mod_cast natpos

/- The actual center/radius entries enclose the labelled partition row,
scaled by Q times the exact factorial-normalized exponential variable. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem true_row_enclosed (first_kernel : k 0=0) (first_center : p 0 = Int.ofNat Qnat) (i : ℕ) (hi : i ≤ 18420) : |trueX i-(p i:ℝ)| ≤ (r i:ℝ) := by
  have base : |trueX 0-(p 0:ℝ)| ≤ (r 0:ℝ) := by
    rw [trueX_zero, first_center, nat_int_real, sub_self, abs_zero]
    exact_mod_cast radius_nonneg 0
  have rows (m : ℕ) (hm : m < 18420) := cast_step m k p r scale defectLimit
    (Int.ofNat_nonneg _) first_kernel (actual_row_residual (m+1) (Nat.succ_pos m) hm)
  exact Scalar.residual_enclosure 18420 (fun h => Input.exactK (h+1))
    (fun h => (k (h+1):ℝ)) trueX (fun j => (p j:ℝ)) (fun j => (r j:ℝ))
    (scale:ℝ) (defectLimit:ℝ) ((2^6900:ℕ):ℝ) ((2^7050:ℕ):ℝ)
    scale_positive base trueX_step (fun h _ => (rounded (h+1)).1)
    (fun j _ => real_abs_bound _ _ (caps j).1)
    (fun j _ => (le_abs_self _).trans (real_abs_bound _ _ (caps j).2))
    budget_real (fun m hm => (rows m hm).1) (fun m hm => (rows m hm).2) i hi

end MathLab.PhaseTen.GlobalCertified


/- Source module: EndpointPackets -/

namespace MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveRadixWidth : Nat := 15872
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def encodePositive (xs : List Int) : Int :=
  xs.foldr (fun z acc => z + Int.ofNat (1 <<< positiveRadixWidth)*acc) 0

/- Coefficients of the square of the nonnegative truncated marking kernel. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def squareBlock (target : List Int) (current previous : Int) : Bool :=
  let W := positiveRadixWidth*length
  let pitch := Int.ofNat (1 <<< W)
  let middle := ((previous+pitch*current).toNat >>> W) % (1 <<< W)
  target.length == length && target.all (fun x => 0  ≤  x && x.natAbs  <  1 <<< 15510) &&
    (Int.ofNat middle == encodePositive target)

/- Window of the center tape in descending order, for indices n-h,...,n-h-63.
The division remainder of n=18420 by 64 is 52. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def backwards (current previous : Packet) : List Int :=
  (current.center.take 53).reverse ++ (previous.center.drop 53).reverse

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dot (xs ys : List Int) : Int := (xs.zipWith (· * ·) ys).sum

/- In the common units Q*T², compute worst absolute derivative and the
two negative upper endpoints. The strict integer test implies a negative
Laguerre expression for all points of the three closed intervals. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def terminal (p d h : Int) : Bool :=
  let T := scale
  let M := T * Int.ofNat (1 <<< 12)
  let R : Int := Int.ofNat (1 <<< 6900)
  let P : Int := Int.ofNat (1 <<< 7050)
  let v := p*T*T + T*T*R
  let ed := T*18421*(M*R+P)
  let eh := (18421: Int)^2*(M^2*R + 2*M*P)
  let der := Int.ofNat ((T*d).natAbs) + ed
  let curv := h + eh
  v  <  0 && curv  <  0 && 1000000 * der^2  <  38162 * v * curv

end MathLab.PhaseTen.Packets


/- Source module: PositiveFamily -/

namespace MathLab.PhaseTen.Packets

/- Outside the 23 stored multiplier words both factors of a diagonal
are evaluated with the declared zero extension. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def longWord (v : Nat → Int) (i : Nat) : Int := if i  <  23 then v i else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def squareDiagonal (b : Nat) (v : Nat → Int) : Int :=
  sumTerms (fun i => longWord v i * longWord v (b-i)) (min (b+1) 23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def previousSquare (b : Nat) (v : Nat → Int) : Int :=
  match b with
  | 0 => 0
  | b+1 => squareDiagonal b v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checkedSquare (b : Nat) (ss us : Nat → List Int) : Bool :=
  squareBlock (ss b) (squareDiagonal b (fun i => encodePositive (us i)))
    (previousSquare b (fun i => encodePositive (us i)))

end MathLab.PhaseTen.Packets


/- Source module: PacketCoefficientList -/

/-! Recover the finite signed coefficient list used by the digit checker
from its ordinary polynomial. All statements are independent of the row. -/
namespace MathLab.PhaseTen.BlockConvolution

open Finset MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def coefficients (P : Polynomial ℤ) (N : ℕ) : List ℤ :=
  List.ofFn fun i : Fin N => P.coeff i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
@[simp] theorem coefficients_length (P : Polynomial ℤ) (N : ℕ) :
    (coefficients P N).length = N := by simp [coefficients]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficients_entry (P : Polynomial ℤ) (N i : ℕ) :
    ((coefficients P N)[i]?).getD 0 = if i < N then P.coeff i else 0 := by
  by_cases hi : i < N
  · have hn : i < (coefficients P N).length := by simpa using hi
    rw [List.getElem?_eq_getElem hn, if_pos hi] <;> simp [coefficients]
  · have hn : (coefficients P N).length ≤ i := by rw [coefficients_length]; omega
    rw [List.getElem?_eq_none hn, if_neg hi] <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem listPoly_coefficients_iff (P : Polynomial ℤ) (N : ℕ) :
    listPoly (coefficients P N) = P ↔ ∀ i, N ≤ i → P.coeff i=0 := by
  constructor
  · intro eq i hi
    have h := congrArg (fun Q : Polynomial ℤ => Q.coeff i) eq
    simp only [listPoly_coeff, coefficients_entry, if_neg (Nat.not_lt.mpr hi)] at h
    exact h.symm
  · intro support
    apply Polynomial.ext
    intro i
    rw [listPoly_coeff, coefficients_entry]
    by_cases hi : i < N
    · rw [if_pos hi]
    · rw [if_neg hi, support i (by omega)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coefficients_listPoly (vs : List ℤ) :
    coefficients (listPoly vs) vs.length = vs := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [coefficients, listPoly_coeff, List.getElem?_eq_getElem hi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shifted_unit (w : ℕ) : ((1 <<< w : ℕ) : ℤ) = (2:ℤ)^w := by
  simp [Nat.shiftLeft_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem radix_eq_two_pow : radix = (2:ℤ)^width := shifted_unit width

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem signed_fold_eq_encode (vs : List ℤ) :
    vs.foldr (fun z acc => (2:ℤ)^width*acc+z) 0 = encode vs := by
  induction vs with
  | nil => rfl
  | cons z vs ih =>
    change (2:ℤ)^width * vs.foldr (fun v acc => (2:ℤ)^width*acc+v) 0 + z =
      z + radix * encode vs
    rw [ih, ← radix_eq_two_pow, add_comm]

/- The right side is definitionally the signed base-word interpretation
in Digits.signed. Thus this lemma supplies the repr argument of middle_sound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_eq_signed_coefficients (P : Polynomial ℤ) (N : ℕ)
    (support : ∀ i, N ≤ i → P.coeff i=0) :
    P.eval radix = (coefficients P N).foldr (fun z acc => (2:ℤ)^width*acc+z) 0 := by
  rw [signed_fold_eq_encode, encode_eq_eval, (listPoly_coefficients_iff P N).mpr support]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pair_zero (L : ℕ) (a x : ℕ → ℤ) (h k i : ℕ) (hi : 2*L ≤ i) :
    pairCoeff L a x h k i = 0 := by
  unfold pairCoeff
  apply sum_eq_zero
  intro r hr
  have hr' := mem_range.mp hr
  have outside : ¬(r ≤ i ∧ i-r < L) := by omega
  simp [outside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem diagonal_support (L b i : ℕ) (a x : ℕ → ℤ) (hi : 2*L ≤ i) :
    (diagonalPoly L a x b).coeff i=0 ∧ (previousPoly L a x b).coeff i=0 := by
  rw [diagonalPoly_coeff, previousPoly_coeff]
  constructor
  · unfold diagonal
    exact sum_eq_zero (fun h _ => pair_zero L a x h (b-h) i hi)
  · unfold previous
    exact sum_eq_zero (fun h _ => pair_zero L a x h (b-1-h) i hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joined_support (L b i : ℕ) (a x : ℕ → ℤ) (hi : 3*L ≤ i) :
    (joinedPoly L b a x).coeff i=0 := by
  have hl : L ≤ i := by omega
  rw [joinedPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_pos hl,
    (diagonal_support L b (i-L) a x (by omega)).1,
    (diagonal_support L b i a x (by omega)).2, add_zero]

/- The physical convolution is literally the indicated entry of the
length-3L list after the same signed integer is expressed in packet radix. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joined_list_semantics (L b j : ℕ) (a x : ℕ → ℤ) (hj : j < L) :
    let P := joinedPoly L b a x
    (coefficients P (3*L)).length = 3*L ∧
    P.eval radix = (coefficients P (3*L)).foldr (fun z acc => (2:ℤ)^width*acc+z) 0 ∧
    ((coefficients P (3*L))[L+j]?).getD 0 = convolution a x (b*L+j) := by
  dsimp only
  refine ⟨coefficients_length _ _, eval_eq_signed_coefficients _ _
    (fun i hi => joined_support L b i a x hi), ?_⟩
  rw [coefficients_entry, if_pos (show L+j < 3*L by omega), joinedPoly_coeff L b j a x hj]


end MathLab.PhaseTen.BlockConvolution


/- Source module: PackedDigits -/

/-! Base-\(2^W\) arithmetic for packing row coefficients into one integer.
The three mechanisms are the index multiplier, digit projection, and
rounding several independent nonnegative lanes in a single right shift. -/
namespace MathLab.PhaseNine.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack {α : Type*} (w : ℕ) (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun i z => 2^w*z+f i) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pack_add {α : Type*} (w : ℕ) (xs : List α) (f g : α → ℕ) :
    pack w xs f + pack w xs g = pack w xs (fun i => f i+g i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pack,List.foldr_cons] at *; rw [← ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pack_scale {α : Type*} (w a : ℕ) (xs : List α) (f : α → ℕ) :
    a*pack w xs f = pack w xs (fun i => a*f i) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp only [pack,List.foldr_cons] at *; rw [← ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem andJoined (w lo a ro b : ℕ) (hl : lo  <  2^w) (hr : ro  <  2^w) :
    (2^w*a+lo) &&& (2^w*b+ro) = 2^w*(a &&& b)+(lo &&& ro) := by
  apply Nat.eq_of_testBit_eq
  intro t
  have hlr : lo &&& ro  <  2^w := lt_of_le_of_lt (Nat.and_le_left ..) hl
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add a hl, Nat.testBit_two_pow_mul_add b hr,
      Nat.testBit_two_pow_mul_add (a &&& b) hlr]
  by_cases ht : t  <  w <;> simp [ht,Nat.testBit_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem select_lanes {α : Type*} (w : ℕ) (xs : List α) (f : α → ℕ) (keep : α → Bool)
    (bound : ∀ i ∈ xs, f i  <  2^w) :
    pack w xs f &&& pack w xs (fun i => if keep i then 2^w-1 else 0) =
    pack w xs (fun i => if keep i then f i else 0) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have h := bound x (List.mem_cons_self ..)
    have hm : (if keep x then 2^w-1 else 0)  <  2^w := by
      have hpos := Nat.two_pow_pos w
      split <;> omega
    simp only [pack, List.foldr_cons] at *
    rw [andJoined w _ _ _ _ h hm, ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))]
    cases ek : keep x <;> simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem bitSum (k l : ℕ) :
    (∑ b ∈ Finset.range l, if k.testBit b then 2^b else 0) = k%2^l := by
  induction l with
  | zero => simp only [Finset.sum_range_zero, Nat.pow_zero, Nat.mod_one]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have ht := Nat.mod_lt (k/2^l) (by decide : 0 < 2)
    by_cases h : k/2^l%2=1
    · simp [h]
    · have hz : k/2^l%2=0 := by omega
      simp [hz]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack_zero {α : Type*} (w : ℕ) (xs : List α) : pack w xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 2^w*pack w xs (fun _ => 0) + 0 = 0
    rw [ih, Nat.mul_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack_congr {α : Type*} (w : ℕ) (xs : List α) {f g : α → ℕ}
    (h : ∀ i ∈ xs, f i = g i) : pack w xs f = pack w xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 2^w*pack w xs f + f x = 2^w*pack w xs g + g x
    rw [h x (List.mem_cons_self ..), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sum_packed {α : Type*} (w : ℕ) (xs : List α) (l : ℕ)
    (f : ℕ → α → ℕ) :
    (∑ b ∈ Finset.range l, pack w xs (f b)) = pack w xs (fun i => ∑ b ∈ Finset.range l, f b i) := by
  induction l with
  | zero => simp [pack_zero]
  | succ l ih => simp only [Finset.sum_range_succ, ih, pack_add]

/- A binary decomposition of the block-count index multiplies all
coefficients at once. This is an equality of the whole packed integer. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem index_multiplier (w l : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ∈ xs, f i  <  2^w) (hi : ∀ i ∈ xs, i < 2^l) :
    (∑ b ∈ Finset.range l, 2^b *
      (pack w xs f &&& pack w xs (fun i => if i.testBit b then 2^w-1 else 0))) =
    pack w xs (fun i => i*f i) := by
  simp only [select_lanes w xs f _ hf, pack_scale, sum_packed]
  apply pack_congr
  intro i him
  calc
    _ = ∑ b ∈ Finset.range l, (if i.testBit b then 2^b else 0)*f i := by
      apply Finset.sum_congr rfl
      intro b _
      cases i.testBit b <;> simp
    _ = _ := by rw [← Finset.sum_mul, bitSum, Nat.mod_eq_of_lt (hi i him)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def digit (w i x : ℕ) := (x >>> (w*i)) % 2^w

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem digit_bit (w i x j : ℕ) :
    (digit w i x).testBit j = (decide (j < w) && x.testBit (w*i+j)) := by
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem digit_and (w i x m : ℕ) :
    digit w i (x &&& m) = digit w i x &&& digit w i m := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit, Nat.testBit_and]
  by_cases h : j < w <;> simp [h]

/- The low payload bits of a lane after a global shift come exclusively
from that same lane whenever its payload and the shift fit in the width. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem outward_shift (w i x m shift payload : ℕ) (fits : payload+shift ≤ w)
    (mask : digit w i m = 2^payload-1) :
    digit w i ((x >>> shift) &&& m) = ((digit w i x) >>> shift)%2^payload := by
  rw [digit_and, mask, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, digit_bit]
  by_cases h : j  <  payload
  · have h1 : j < w := by omega
    have h2 : shift+j < w := by omega
    simp [h,h1,h2,Nat.add_comm,Nat.add_assoc]
  · simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem digit_head (w a x : ℕ) (hx : x  <  2^w) :
    digit w 0 (2^w*a+x) = x := by
  simp [digit, Nat.add_mod, Nat.mod_eq_of_lt hx]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem digit_tail (w i a x : ℕ) (hx : x  <  2^w) :
    digit w (i+1) (2^w*a+x) = digit w i a := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [digit_bit, digit_bit, Nat.testBit_two_pow_mul_add a hx]
  have h : ¬ w*(i+1)+t < w := by rw [Nat.mul_succ]; omega
  have e : w*(i+1)+t-w=w*i+t := by rw [Nat.mul_succ]; omega
  simp [h,e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem digit_pack {α : Type*} (w : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs, f x  <  2^w) (i : Fin xs.length) :
    digit w i (pack w xs f) = f (xs.get i) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero => exact digit_head w _ _ (hf a (List.mem_cons_self ..))
    | succ i =>
      have hi' : i  <  xs.length := Nat.lt_of_succ_lt_succ hi
      change digit w (i+1) (2^w*pack w xs f+f a) = f (xs.get ⟨i,hi'⟩)
      rw [digit_tail w i _ _ (hf a (List.mem_cons_self ..))]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) ⟨i,hi'⟩

/- This one packet sum and mask returns every exact outward-rounded digit.
For floor use `bias=0`. For ceiling use `bias=2^shift-1`. The two hypotheses
are the carry guard before shifting and the absence of payload overflow. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rounded_packet {α : Type*} (xs : List α) (w payload shift bias : ℕ)
    (f : α → ℕ) (fits : payload+shift ≤ w)
    (carry : ∀ x ∈ xs, f x+bias  <  2^w)
    (capacity : ∀ x ∈ xs, (f x+bias) >>> shift  <  2^payload) (i : Fin xs.length) :
    digit w i (((pack w xs f + bias*pack w xs (fun _ => 1)) >>> shift) &&&
        pack w xs (fun _ => 2^payload-1)) = (f (xs.get i)+bias) >>> shift := by
  have hpow : 2^payload  ≤  2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hmask : ∀ _x ∈ xs, 2^payload-1  <  2^w := by
    intro x _
    have hpos := Nat.two_pow_pos payload
    omega
  rw [pack_scale,pack_add]
  simp only [Nat.mul_one]
  rw [outward_shift _ _ _ _ _ _ fits (digit_pack w xs _ hmask i), digit_pack w xs _ carry i,
      Nat.mod_eq_of_lt (capacity _ (List.get_mem xs i))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem high_strip (w q v : ℕ) (fit : q ≤ w) (bound : v < 2^w)
    (zero : v &&& (2^w-2^q) = 0) : v < 2^q := by
  have hp : 2^q*2^(w-q)=2^w := by rw [← pow_add, Nat.add_sub_of_le fit]
  have hm : 2^w-2^q=2^q*(2^(w-q)-1)+0 := by simp [Nat.mul_sub, hp]
  have hq := Nat.two_pow_pos q
  have hs : v/2^q  <  2^(w-q) := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rwa [Nat.mul_comm, hp]
  have hmod := Nat.mod_lt v hq
  have he := Nat.div_add_mod v (2^q)
  rw [← he, hm, andJoined q _ _ _ _ hmod hq, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hs, Nat.and_zero, Nat.add_zero] at zero
  have hv : v/2^q=0 := (Nat.mul_eq_zero.mp zero).resolve_left (by omega)
  simp only [hv, Nat.mul_zero, Nat.zero_add] at he
  exact he ▸ hmod

/- A single zero guard packet certifies every payload bound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem guarded_round {α : Type*} (xs : List α) (w payload shift bias : ℕ)
    (f : α → ℕ) (fits : payload+shift ≤ w)
    (carry : ∀ x ∈ xs, f x+bias  <  2^w)
    (zero : pack w xs (fun x => f x+bias) &&&
      pack w xs (fun _ => 2^w-2^(payload+shift)) = 0) (i : Fin xs.length) :
    digit w i (((pack w xs f+bias*pack w xs (fun _ => 1)) >>> shift) &&&
      pack w xs (fun _ => 2^payload-1)) = (f (xs.get i)+bias) >>> shift := by
  apply rounded_packet xs w payload shift bias f fits carry _ i
  intro x hx
  obtain ⟨j,hj⟩ := List.get_of_mem hx
  have hpow := Nat.two_pow_pos (payload+shift)
  have maskBound : ∀ _x ∈ xs, 2^w-2^(payload+shift) < 2^w := by
    intro _ _
    have := Nat.two_pow_pos w
    omega
  have z := congrArg (digit w j) zero
  rw [digit_and, digit_pack w xs _ carry j, digit_pack w xs _ maskBound j, hj] at z
  have hl := high_strip w (payload+shift) (f x+bias) fits (carry x hx) (by simpa [digit] using z)
  rw [Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).mpr
  rwa [← pow_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack_append {α : Type*} (w : ℕ) (xs ys : List α) (f : α → ℕ) :
    pack w (xs++ys) f = pack w xs f + 2^(w*xs.length)*pack w ys f := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    change 2^w*pack w (xs++ys) f+f x =
      2^w*pack w xs f+f x+2^(w*(xs.length+1))*pack w ys f
    rw [ih,Nat.mul_succ,pow_add]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pack_range_succ (w n : ℕ) (f : ℕ → ℕ) :
    pack w (List.range (n+1)) f = pack w (List.range n) f + 2^(w*n)*f n := by
  rw [List.range_succ, pack_append]
  simp [pack]

/- A one-lane left shift inserts the zero coefficient for an impossible
new marked block. A zero final input lane prevents any top-end loss. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mark_shift (w n : ℕ) (f : ℕ → ℕ) (pad : f n=0) :
    2^w*pack w (List.range (n+1)) f =
    pack w (List.range (n+1)) (fun k => if k=0 then 0 else f (k-1)) := by
  have aux : ∀ m, 2^w*pack w (List.range m) f =
      pack w (List.range (m+1)) (fun k => if k=0 then 0 else f (k-1)) := by
    intro m
    induction m with
    | zero => simp [pack]
    | succ m ih =>
      rw [pack_range_succ w (m+1), ← ih, pack_range_succ w m f, Nat.mul_succ, pow_add]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      ring
  rw [pack_range_succ w n f, pad, Nat.mul_zero, Nat.add_zero]
  exact aux n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexedWord (w levels : ℕ) (xs : List ℕ) (f : ℕ → ℕ) :=
  pack w xs f + ∑ b ∈ Finset.range levels, 2^b *
    (pack w xs f &&& pack w xs (fun i => if i.testBit b then 2^w-1 else 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def numerator (weight : ℕ → ℕ) (old : ℕ → ℕ → ℕ) (k : ℕ) :=
  weight 0*((k+1)*old 0 k) + (∑ j ∈ Finset.range 7, weight (j+1)*old (j+1) k) +
    weight 8*(if k=0 then 0 else old 8 (k-1))

/- All nine rows enter their correctly indexed lanes, including the new
marked block from the ninth predecessor. `weight h` already includes its
binomial factor and the exact alignment of the dyadic scales. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nine_numerator (w levels n : ℕ) (weight : ℕ → ℕ) (old : ℕ → ℕ → ℕ)
    (input : ∀ i ∈ List.range (n+1), old 0 i  <  2^w) (length : n < 2^levels)
    (pad : old 8 n = 0) :
    let xs := List.range (n+1)
    weight 0*indexedWord w levels xs (old 0) +
      (∑ j ∈ Finset.range 7, weight (j+1)*pack w xs (old (j+1))) +
      weight 8*(2^w*pack w xs (old 8)) = pack w xs (numerator weight old) := by
  dsimp only
  have indices : ∀ i ∈ List.range (n+1), i < 2^levels := by
    intro i hi
    exact lt_of_le_of_lt (Nat.lt_succ_iff.mp (List.mem_range.mp hi)) length
  rw [indexedWord, index_multiplier w levels _ _ input indices, pack_add,
      mark_shift w n _ pad]
  simp only [pack_scale, sum_packed, pack_add]
  apply pack_congr
  intro k _
  unfold numerator
  ring

end MathLab.PhaseNine.Packed


/- Source module: PositiveDigits -/

namespace MathLab.PhaseTen.Square
open MathLab.PhaseNine.Packed MathLab.PhaseTen.BlockConvolution MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem digit_in_slice (w L j x : ℕ) (hj : j < L) :
    digit w j ((x >>> (w*L)) % 2^(w*L)) = digit w (L+j) x := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ht : t < w
  · have h : w*j+t < w*L := calc
      _  <  w*j+w := Nat.add_lt_add_left ht _
      _ = w*(j+1) := (Nat.mul_succ _ _).symm
      _  ≤  _ := Nat.mul_le_mul_left w hj
    simp [ht,h,Nat.mul_add,Nat.add_assoc]
  · simp [ht]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem eval_positive (w : ℕ) (xs : List ℤ) (hp : ∀ z ∈ xs, 0 ≤ z) :
    (listPoly xs).eval ((2:ℤ)^w) = (pack w xs Int.toNat : ℕ) := by
  induction xs with
  | nil => simp [listPoly,pack]
  | cons z xs ih =>
    have h := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    have hz := Int.toNat_of_nonneg (hp z (List.mem_cons_self ..))
    simp only [listPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, pack, List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat] at *
    rw [h,hz,add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem list_digit (w : ℕ) (xs : List ℤ) (j : ℕ) (hj : j < xs.length)
    (guard : ∀ z ∈ xs, 0 ≤ z ∧ z.toNat < 2^w) :
    digit w j ((listPoly xs).eval ((2:ℤ)^w)).toNat = (xs[j]?.getD 0).toNat := by
  rw [eval_positive w xs (fun z hz => (guard z hz).1),Int.toNat_natCast,
    digit_pack w xs Int.toNat (fun z hz => (guard z hz).2) ⟨j,hj⟩,
    List.getElem?_eq_getElem hj]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polynomial_digit (w N j : ℕ) (P : Polynomial ℤ) (hj : j < N)
    (supp : ∀ i, N ≤ i → P.coeff i=0)
    (guard : ∀ i < N, 0 ≤ P.coeff i ∧ (P.coeff i).toNat < 2^w) :
    digit w j (P.eval ((2:ℤ)^w)).toNat = (P.coeff j).toNat := by
  let xs := coefficients P N
  have size : xs.length=N := coefficients_length _ _
  have poly : listPoly xs=P := (listPoly_coefficients_iff P N).mpr supp
  have valid (z : ℤ) (hz : z∈xs) : 0 ≤ z ∧ z.toNat < 2^w := by
    obtain ⟨i,hi⟩ := List.get_of_mem hz
    have bound : i.val < N := size ▸ i.isLt
    have entry := coefficients_entry P N i.val
    change xs[i.val]?.getD 0 = _ at entry
    rw [if_pos bound, List.getElem?_eq_getElem i.isLt] at entry
    rw [← hi]
    change 0 ≤ xs[i.val] ∧ (xs[i.val]).toNat  <  2^w
    change xs[i.val] = P.coeff i.val at entry
    rw [entry]
    exact guard _ bound
  have h := list_digit w xs j (size ▸ hj) valid
  rw [poly] at h
  simpa only [xs,coefficients_entry,if_pos hj] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shift_as_power (w : ℕ) : ((1 <<< w : ℕ) : ℤ) = (2:ℤ)^w := by
  simp [Nat.shiftLeft_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem nonnegative_size (z : ℤ) (hz : 0 ≤ z) : z.toNat=z.natAbs := by
  cases z <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encode_positive_eval (xs : List ℤ) :
    encodePositive xs = (listPoly xs).eval ((2:ℤ)^positiveRadixWidth) := by
  rw [eval_listPoly, encodePositive, ← shift_as_power]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem positive_target (w L : ℕ) (target : List ℤ) (P : Polynomial ℤ)
    (size : target.length=L) (targetGuard : ∀ z ∈ target, 0 ≤ z ∧ z.toNat < 2^w)
    (supp : ∀ i, 3*L ≤ i → P.coeff i=0)
    (guard : ∀ i < 3*L, 0 ≤ P.coeff i ∧ (P.coeff i).toNat < 2^w)
    (word : ((P.eval ((2:ℤ)^w)).toNat >>> (w*L)) % 2^(w*L) =
      ((listPoly target).eval ((2:ℤ)^w)).toNat)
    (j : ℕ) (hj : j < L) : target[j]?.getD 0 = P.coeff (L+j) := by
  have lt : L+j  <  3*L := by omega
  have ht : j < target.length := size ▸ hj
  have eq := congrArg (digit w j) word
  change digit w j (((P.eval ((2:ℤ)^w)).toNat >>> (w*L)) % 2^(w*L)) =
    digit w j ((listPoly target).eval ((2:ℤ)^w)).toNat at eq
  rw [digit_in_slice w L j _ hj, polynomial_digit w (3*L) (L+j) P lt supp guard,
    list_digit w target j ht targetGuard] at eq
  have pos : 0 ≤ target[j]?.getD 0 := by
    rw [List.getElem?_eq_getElem ht]
    exact (targetGuard _ (List.getElem_mem ht)).1
  exact (Int.toNat_of_nonneg pos).symm.trans ((congrArg Int.ofNat eq.symm).trans
    (Int.toNat_of_nonneg (guard _ lt).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem unsigned_slice (x y : ℤ) (w n : ℕ)
    (ok : Int.ofNat ((x.toNat >>> (w*n)) % (1 <<< (w*n)))=y) :
    (x.toNat >>> (w*n)) % 2^(w*n) = y.toNat := by
  have eq := congrArg Int.toNat ok
  change (x.toNat >>> (w*n)) % (1 <<< (w*n))=y.toNat at eq
  simpa only [Nat.shiftLeft_eq,Nat.one_mul] using eq

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem target_guard (z : ℤ) (w : ℕ) (hz : 0 ≤ z)
    (hb : z.natAbs < 1 <<< w) {v : ℕ} (limit : (1 <<< w : ℕ)  ≤  2^v) :
    0 ≤ z ∧ z.toNat < 2^v := ⟨hz,(nonnegative_size z hz).symm ▸ hb.trans_le limit⟩


/- The accepted central slice contains exactly the specified
nonnegative coefficients of the integer product polynomial. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem squareBlock_coeff (target : List ℤ) (current previous : ℤ) (P : Polynomial ℤ)
    (ok : squareBlock target current previous = true)
    (repr : previous+((1 <<< (positiveRadixWidth*length) : ℕ) : ℤ)*current =
      P.eval ((2:ℤ)^positiveRadixWidth))
    (supp : ∀ i, 3*length ≤ i → P.coeff i=0)
    (guard : ∀ i < 3*length, 0 ≤ P.coeff i ∧ (P.coeff i).toNat < 2^positiveRadixWidth)
    (j : ℕ) (hj : j < length) : target[j]?.getD 0 = P.coeff (length+j) := by
  simp only [squareBlock,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at ok
  have lim : (1 <<< 15510 : ℕ)  ≤  2^positiveRadixWidth := by decide +kernel
  have tg (z : ℤ) (hz : z∈target) : 0 ≤ z ∧ z.toNat < 2^positiveRadixWidth :=
    target_guard z 15510 (ok.1.2 z hz).1 (ok.1.2 z hz).2 lim
  have lhs := unsigned_slice _ _ positiveRadixWidth length ok.2
  change previous + Int.ofNat (1 <<< (positiveRadixWidth*length))*current =
    P.eval ((2:ℤ)^positiveRadixWidth) at repr
  rw [repr, encode_positive_eval] at lhs
  exact positive_target _ _ target P ok.1.1 tg supp guard lhs j hj

end MathLab.PhaseTen.Square


/- Source module: BlockCoefficientBounds -/

/-! Carry bounds for all the lanes of a joined block, including the low
and high lanes that are outside its middle extraction mask. -/
namespace MathLab.PhaseTen.BlockConvolution

open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sum_range_bound (n C : ℕ) (f : ℕ → ℤ)
    (bound : ∀ i, i < n → (f i).natAbs ≤ C) :
    (∑ i ∈ range n, f i).natAbs  ≤  n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      (ih (fun i hi => bound i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (bound n (Nat.lt_succ_self n)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pairCoeff_natAbs_le (L h k i A X : ℕ) (a x : ℕ → ℤ)
    (ha : ∀ n, (a n).natAbs ≤ A) (hx : ∀ n, (x n).natAbs ≤ X) :
    (pairCoeff L a x h k i).natAbs  ≤  L*(A*X) := by
  unfold pairCoeff
  apply sum_range_bound
  intro r _
  by_cases inside : r ≤ i ∧ i-r < L
  · rw [if_pos inside, Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _) (hx _)
  · simp [inside]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem diagonal_natAbs_le (L b i A X : ℕ) (a x : ℕ → ℤ)
    (ha : ∀ n, (a n).natAbs ≤ A) (hx : ∀ n, (x n).natAbs ≤ X) :
    (diagonal L a x b i).natAbs  ≤  (b+1)*(L*(A*X)) ∧
      (previous L a x b i).natAbs  ≤  b*(L*(A*X)) := by
  constructor
  · unfold diagonal
    exact sum_range_bound _ _ _ (fun h _ => pairCoeff_natAbs_le L h (b-h) i A X a x ha hx)
  · unfold previous
    exact sum_range_bound _ _ _ (fun h _ => pairCoeff_natAbs_le L h (b-1-h) i A X a x ha hx)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shifted_natAbs_le (L i C : ℕ) (P : Polynomial ℤ)
    (h : ∀ n, (P.coeff n).natAbs  ≤  C) :
    ((Polynomial.X^L*P).coeff i).natAbs  ≤  C := by
  rw [Polynomial.coeff_X_pow_mul']
  split
  · exact h _
  · simp

/- Uniform for every coefficient of the signed integer polynomial: the
two contributing diagonals contain at most 2(b+1)L products. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem joined_coeff_natAbs_le (L b i A X : ℕ) (a x : ℕ → ℤ)
    (ha : ∀ n, (a n).natAbs ≤ A) (hx : ∀ n, (x n).natAbs ≤ X) :
    ((joinedPoly L b a x).coeff i).natAbs  ≤  2*(b+1)*L*A*X := by
  have cur : ((Polynomial.X^L*diagonalPoly L a x b).coeff i).natAbs  ≤  (b+1)*(L*(A*X)) :=
    shifted_natAbs_le _ _ _ _ (fun n => by
      rw [diagonalPoly_coeff]
      exact (diagonal_natAbs_le L b n A X a x ha hx).1)
  have prev : ((previousPoly L a x b).coeff i).natAbs  ≤  (b+1)*(L*(A*X)) := by
    rw [previousPoly_coeff]
    exact (diagonal_natAbs_le L b i A X a x ha hx).2.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ b))
  rw [joinedPoly, Polynomial.coeff_add]
  calc
    _  ≤  _ := Int.natAbs_add_le _ _
    _  ≤  (b+1)*(L*(A*X))+(b+1)*(L*(A*X)) := Nat.add_le_add cur prev
    _ = 2*((b+1)*(L*(A*X))) := (two_mul _).symm
    _ = _ := by ac_rfl

/- Each of the two cap inequalities and the radius inequality in
checkBlock has one of these two signs. D bounds its scaled local row,
including the cap, before the convolution is added or subtracted. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkBlock_coeff_bounds (L b i A X D : ℕ) (a x : ℕ → ℤ) (P : Polynomial ℤ)
    (ha : ∀ n, (a n).natAbs ≤ A) (hx : ∀ n, (x n).natAbs ≤ X)
    (direct : ∀ n, (P.coeff n).natAbs ≤ D) :
    ((Polynomial.X^L*P + joinedPoly L b a x).coeff i).natAbs  ≤  D+2*(b+1)*L*A*X ∧
    ((Polynomial.X^L*P - joinedPoly L b a x).coeff i).natAbs  ≤  D+2*(b+1)*L*A*X := by
  have h₁ := shifted_natAbs_le L i D P direct
  have h₂ := joined_coeff_natAbs_le L b i A X a x ha hx
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, sub_eq_add_neg]
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ h₂),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ (by simpa using h₂))⟩

/- The strict half-radix bound supplies exactly the two tests on each
coefficient in Digits.middle_sound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem guard_of_natAbs_lt (w : ℕ) (hw : 0 < w) (z : ℤ)
    (small : z.natAbs  <  2^(w-1)) :
    0  ≤  z+((2^(w-1) : ℕ) : ℤ) ∧ (z+((2^(w-1) : ℕ) : ℤ)).toNat  <  2^w := by
  have hp : (2:ℕ)^w = 2^(w-1)+2^(w-1) := by
    calc
      (2:ℕ)^w = 2^((w-1)+1) := by rw [show (w-1)+1=w by omega]
      _ = _ := by rw [pow_succ, Nat.mul_two]
  rw [hp]
  have pos : z  ≤  (z.natAbs : ℤ) := Int.le_natAbs
  have neg : -z  ≤  (z.natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -z))
  have bound : (z.natAbs : ℤ)  <  ((2^(w-1) : ℕ) : ℤ) := by exact_mod_cast small
  omega


/- One common numerical allowance covers both center and radius checks.
The local indexed term can use the largest padded physical index, 18431. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_local_limit :
    (2:ℕ)^7736+2^7700*18431*2^7050  ≤  2^14770 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_carry_limit (b : ℕ) (hb : b < 288) :
    (2:ℕ)^14770+2*(b+1)*64*2^7720*2^7050  <  2^(MathLab.PhaseTen.Packets.width-1) := by
  have h1 := Nat.mul_le_mul_left 2 (show b+1 ≤ 288 by omega)
  have h2 := Nat.mul_le_mul_right 64 h1
  have h3 := Nat.mul_le_mul_right (2^7720) h2
  have h4 := Nat.mul_le_mul_right (2^7050) h3
  exact (Nat.add_le_add_left h4 _).trans_lt (by decide +kernel)


end MathLab.PhaseTen.BlockConvolution


/- Source module: GlobalCertifiedSquare -/

namespace MathLab.PhaseTen.GlobalCertified
open Finset Polynomial MathLab.PhaseTen.Packets MathLab.PhaseTen.BlockConvolution
open MathLab.PhaseTen.Square

variable [Data] [Valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class SquareData where
  rows : ℕ → List ℤ

variable [SquareData]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def squareTape : ℕ → List ℤ := SquareData.rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allSquares : Bool := (List.range 46).all fun b => checkedSquare b squareTape markTape

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class SquareValid : Prop where
  squares : ∀ b, b < 46 → checkedSquare b squareTape markTape = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem squares_of_bool (h : allSquares=true) : SquareValid where
  squares b hb := List.all_eq_true.mp h b (List.mem_range.mpr hb)

variable [SquareValid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allSquarePackets (b : ℕ) (hb : b < 46) : checkedSquare b squareTape markTape=true :=
  SquareValid.squares b hb

omit [SquareData] [SquareValid] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mark_bounds (s : ℕ) : 0 ≤ u s ∧ (u s).natAbs ≤ 2^7711 := by
  by_cases hs : s/64 < 23
  · have h := input_at s hs
    simp only [Input.entry, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2.le.trans_eq (by rw [Nat.shiftLeft_eq,Nat.one_mul])⟩
  · rw [(outside_input s (by omega)).2]
    exact ⟨le_refl _,Nat.zero_le _⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def words (h : ℕ) := encodePositive (markTape h)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def q : ℤ := (2:ℤ)^positiveRadixWidth

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem at_word (h : ℕ) :
    longWord words h=(blockPoly length u h).eval q := by
  have eq := blockPoly_of_entries length h u (markTape h)
    (tape_entries length markTape (fun k => (input_sizes k).2) h)
  rw [← eq]
  by_cases hh : h < 23
  · exact (if_pos hh : longWord words h=words h).trans (encode_positive_eval _)
  · rw [longWord,if_neg hh,(absent_kernel h (by omega)).2]
    simp [listPoly]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem square_eval (b : ℕ) :
    squareDiagonal b words=(diagonalPoly length u u b).eval q := by
  classical
  unfold squareDiagonal
  rw [sumTerms_eq_range]
  let f (h : ℕ) := longWord words h*longWord words (b-h)
  calc
    _ = ∑ h ∈ range (b+1), f h := by
      apply sum_subset (range_mono (Nat.min_le_left _ _))
      intro i hi hm
      have hn : ¬i < 23 := by
        intro h
        exact hm (mem_range.mpr (lt_min (mem_range.mp hi) h))
      simp [f,longWord,hn]
    _ = _ := by
      change _ = Polynomial.evalRingHom q (∑ h ∈ range (b+1), _)
      rw [map_sum]
      apply sum_congr rfl
      intro h _
      change longWord words h * longWord words (b-h) = (_*_ : Polynomial ℤ).eval q
      rw [eval_mul,at_word,at_word]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem prev_eval (b : ℕ) :
    previousSquare b words=(previousPoly length u u b).eval q := by
  cases b with
  | zero => simp [previousSquare, previousPoly]
  | succ b => simpa [previousSquare,previousPoly,diagonalPoly] using square_eval b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem shift_pow (w L : ℕ) :
    ((1 <<< (w*L) : ℕ) : ℤ) = ((2:ℤ)^w)^L := by
  simp [Nat.shiftLeft_eq,pow_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem square_repr (b : ℕ) :
    previousSquare b words+((1 <<< (positiveRadixWidth*length) : ℕ) : ℤ)*
      squareDiagonal b words = (joinedPoly length b u u).eval q := by
  rw [prev_eval,square_eval,shift_pow]
  simp only [joinedPoly,eval_add,eval_mul,eval_pow,eval_X]
  exact add_comm _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pair_pos (L h k i : ℕ) :
    0  ≤  pairCoeff L u u h k i := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (mark_bounds _).1 (mark_bounds _).1
  · exact le_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem joined_pos (L b i : ℕ) :
    0 ≤ (joinedPoly L b u u).coeff i := by
  rw [joinedPoly,coeff_add,coeff_X_pow_mul',previousPoly_coeff]
  apply add_nonneg
  · split
    · rw [diagonalPoly_coeff]
      exact sum_nonneg (fun _ _ => pair_pos ..)
    · exact le_rfl
  · exact sum_nonneg (fun _ _ => pair_pos ..)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem positive_carry (b : ℕ) (hb : b < 46) :
    2*(b+1)*64*(2:ℕ)^7711*2^7711  <  2^positiveRadixWidth := by
  have h := Nat.mul_le_mul_left 2 (show b+1 ≤ 46 by omega)
  have h64 := Nat.mul_le_mul_right 64 h
  exact (Nat.mul_le_mul_right (2^7711) (Nat.mul_le_mul_right (2^7711) h64)).trans_lt
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem toNat_le_size (z : ℤ) : z.toNat ≤ z.natAbs := by cases z <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem joined_carry (L b i A w : ℕ) (x : ℕ → ℤ)
    (bounds : ∀ n, (x n).natAbs ≤ A) (limit : 2*(b+1)*L*A*A < 2^w) :
    ((joinedPoly L b x x).coeff i).toNat < 2^w :=
  (toNat_le_size _).trans_lt ((joined_coeff_natAbs_le L b i A A x x bounds bounds).trans_lt limit)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem square_entry (b j : ℕ) (hb : b < 46) (hj : j < length) :
    (squareTape b)[j]?.getD 0 = convolution u u (b*length+j) := by
  let P := joinedPoly length b u u
  have guard (i : ℕ) (_ : i < 3*length) : 0 ≤ P.coeff i ∧ (P.coeff i).toNat < 2^positiveRadixWidth := by
    exact ⟨joined_pos length b i,joined_carry length b i (2^7711) positiveRadixWidth u
      (fun n => (mark_bounds n).2) (positive_carry b hb)⟩
  have h := squareBlock_coeff (squareTape b) (squareDiagonal b words) (previousSquare b words)
    P (allSquarePackets b hb) (square_repr b)
    (fun i hi => joined_support length b i u u hi) guard j hj
  exact h.trans (joinedPoly_coeff length b j u u hj)

end MathLab.PhaseTen.GlobalCertified


/- Source module: BackwardsDot -/

namespace MathLab.PhaseTen.Square
open MathLab.PhaseTen.Packets MathLab.PhaseTen.BlockConvolution Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem back_entry (p q : Packet) (hp : p.center.length=64) (hq : q.center.length=64)
    (j : ℕ) (hj : j < 64) :
    (backwards p q)[j]? = if j < 53 then p.center[52-j]? else q.center[116-j]? := by
  have hc : (p.center.take 53).length=53 := by simp [hp]
  have hd : (q.center.drop 53).length=11 := by simp [hq]
  unfold backwards
  by_cases h : j < 53
  · rw [if_pos h,List.getElem?_append_left (by simpa [hc] using h),
      List.getElem?_reverse' (j:=52-j) (by rw [hc]; omega),
      List.getElem?_take_of_lt (by omega)]
  · rw [if_neg h,List.getElem?_append_right (by simp [hc]; omega),List.length_reverse,hc,
      List.getElem?_reverse' (j:=63-j) (by rw [hd]; omega), List.getElem?_drop,
      show 53+(63-j)=116-j by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dot_range (xs ys : List ℤ) :
    dot xs ys = ∑ j ∈ range xs.length, xs[j]?.getD 0 * ys[j]?.getD 0 := by
  induction xs generalizing ys with
  | nil => simp [dot]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dot]
    | cons y ys =>
      rw [List.length_cons,sum_range_succ']
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
      change x*y + dot xs ys = _ + x*y
      rw [ih, add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_block_ranges {R : Type*} [AddCommMonoid R] (L b : ℕ) (f : ℕ → R) :
    (∑ h ∈ range b, ∑ j ∈ range L, f (h*L+j)) =
      ∑ i ∈ range (b*L), f i := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, Nat.succ_mul, sum_range_add, ← ih]

/- A row of 64 dot-product terms may be read in physical order, even
when the descending sequence crosses from one stored packet to another. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sum_compact_dots (L blocks n : ℕ) (row reverse : ℕ → List ℤ) (a x : ℕ → ℤ)
    (size : ∀ b < blocks, (row b).length=L)
    (entries : ∀ b < blocks, ∀ j < L, ((row b)[j]?).getD 0 = a (b*L+j))
    (back : ∀ b < blocks, ∀ j < L, ((reverse b)[j]?).getD 0 = x (n-(b*L+j)))
    (cover : blocks*L ≤ n+1) (tail : ∀ i, blocks*L ≤ i → a i=0) :
    (∑ b ∈ range blocks, dot (row b) (reverse b)) = MathLab.PhaseTen.BlockConvolution.convolution a x n := by
  calc
    _ = ∑ b ∈ range blocks, ∑ j ∈ range L, a (b*L+j)*x (n-(b*L+j)) := by
      apply sum_congr rfl
      intro b hb
      have h := mem_range.mp hb
      rw [dot_range,size b h]
      exact sum_congr rfl (fun j hj => by rw [entries b h j (mem_range.mp hj),
        back b h j (mem_range.mp hj)])
    _ = ∑ i ∈ range (blocks*L), a i*x (n-i) :=
      sum_block_ranges L blocks (fun i => a i*x (n-i))
    _ = _ := by
      apply sum_subset (range_mono cover)
      intro i _ hi
      rw [tail i (Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))),zero_mul]

/- The Cauchy product of any three infinite coefficient sequences is
associative at each index. Only coefficients up to that index enter. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem convolution_assoc {S : Type*} [Semiring S] (a b c : ℕ → S) (n : ℕ) :
    MathLab.PhaseTen.BlockConvolution.convolution (MathLab.PhaseTen.BlockConvolution.convolution a b) c n = MathLab.PhaseTen.BlockConvolution.convolution a (MathLab.PhaseTen.BlockConvolution.convolution b c) n := by
  classical
  let trunc (v : ℕ → S) := blockPoly (n+1) v 0
  have coeff (v : ℕ → S) (i : ℕ) (hi : i ≤ n) : (trunc v).coeff i = v i := by
    simp [trunc,blockPoly_coeff,show i < n+1 by omega]
  have congr_at (v w : ℕ → S) (P Q : Polynomial S) (m : ℕ) (hm : m ≤ n)
      (vp : ∀ i ≤ m, P.coeff i=v i) (wq : ∀ i ≤ m, Q.coeff i=w i) :
      (P*Q).coeff m = MathLab.PhaseTen.BlockConvolution.convolution v w m := by
    rw [polynomial_convolution]
    unfold MathLab.PhaseTen.BlockConvolution.convolution
    apply sum_congr rfl
    intro i hi
    change P.coeff i * Q.coeff (m-i) = v i * w (m-i)
    rw [vp i (by have := mem_range.mp hi; omega),wq (m-i) (Nat.sub_le ..)]
  have pair (v w : ℕ → S) (m : ℕ) (hm : m ≤ n) :
      (trunc v*trunc w).coeff m=MathLab.PhaseTen.BlockConvolution.convolution v w m :=
    congr_at v w _ _ m hm (fun i h => coeff v i (h.trans hm)) (fun i h => coeff w i (h.trans hm))
  rw [← congr_at _ _ (trunc a*trunc b) (trunc c) n le_rfl (pair a b) (coeff c),
    mul_assoc, congr_at _ _ (trunc a) (trunc b*trunc c) n le_rfl (coeff a) (pair b c)]

end MathLab.PhaseTen.Square


/- Source module: GlobalCertifiedEndpoints -/

namespace MathLab.PhaseTen.GlobalCertified
open Finset MathLab.PhaseTen.Packets MathLab.PhaseTen.BlockConvolution MathLab.PhaseTen.Square

variable [Data] [Valid] [SquareData] [SquareValid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lastCenters (b : Nat) := backwards (actualTape (287-b)) (actualTape (286-b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finalP : ℤ := ((actualTape 287).center[52]?).getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finalD : ℤ := sumTerms (fun b => dot (markTape b) (lastCenters b)) 23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finalH : ℤ := sumTerms (fun b => dot (squareTape b) (lastCenters b)) 46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finalDEq : finalD = sumTerms (fun b => dot (markTape b) (lastCenters b)) 23 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem finalHEq : finalH = sumTerms (fun b => dot (squareTape b) (lastCenters b)) 46 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem center_val (h j : ℕ) (hh : h < 288) (hj : j < 64) :
    (actualTape h).center[j]?.getD 0 = p (h*64+j) := by
  have t := tape_entries length centers (fun b => (row_sizes b).1) h j
  change j  <  length at hj
  rw [if_pos hj,centers,if_pos hh] at t
  exact t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem center_size (h : ℕ) (hh : h < 288) : (actualTape h).center.length=64 :=
  (within_entries _ (lists_ok h hh)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem back_value (b j : ℕ) (hb : b < 46) (hj : j < 64) :
    (lastCenters b)[j]?.getD 0=p (18420-(b*64+j)) := by
  have hcur : 287-b < 288 := by omega
  have hprev : 286-b < 288 := by omega
  rw [lastCenters,back_entry _ _ (center_size _ hcur) (center_size _ hprev) _ hj]
  by_cases h : j < 53
  · rw [if_pos h,center_val _ _ hcur (by omega)]
    congr 1
    omega
  · rw [if_neg h,center_val _ _ hprev (by omega)]
    congr 1
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem value_exact : finalP=p 18420 := by
  have val := center_val 287 52 (by decide) (by decide)
  exact val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem first_exact : finalD=MathLab.PhaseTen.BlockConvolution.convolution u p 18420 := by
  rw [finalDEq, sumTerms_eq_range]
  apply sum_compact_dots 64 23 18420 markTape lastCenters u p
  · intro b hb
    exact (good_lengths _ _ _ (allInputPackets b hb)).2
  · intro b _ j hj
    have h := tape_entries length markTape (fun b => (input_sizes b).2) b j
    change j  <  length at hj
    rw [if_pos hj] at h
    exact h
  · exact fun b hb j hj => back_value b j (by omega) hj
  · decide
  · exact fun i hi => (outside_input i (by omega)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem square_size' (v : List ℤ) (x y : ℤ) (ok : squareBlock v x y = true) :
    v.length=length := by
  simp only [squareBlock,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem after_square (n : ℕ) (hn : 46*64 ≤ n) : MathLab.PhaseTen.BlockConvolution.convolution u u n=0 := by
  unfold MathLab.PhaseTen.BlockConvolution.convolution
  apply sum_eq_zero
  intro i _
  by_cases h : 23 ≤ i/64
  · rw [(outside_input i h).2,zero_mul]
  · rw [(outside_input (n-i) (by omega)).2,mul_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem second_exact : finalH=MathLab.PhaseTen.BlockConvolution.convolution u (MathLab.PhaseTen.BlockConvolution.convolution u p) 18420 := by
  rw [finalHEq,sumTerms_eq_range,← convolution_assoc]
  apply sum_compact_dots 64 46 18420 squareTape lastCenters (MathLab.PhaseTen.BlockConvolution.convolution u u) p
  · intro b hb
    exact square_size' _ _ _ (allSquarePackets b hb)
  · exact fun b hb j hj => square_entry b j hb hj
  · exact fun b hb j hj => back_value b j hb hj
  · decide
  · exact after_square

end MathLab.PhaseTen.GlobalCertified


/- Source module: TerminalSound -/

namespace MathLab.PhaseTen.Scalar
open MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Bands where
  upperValue : ℤ
  derivativeAbs : ℤ
  upperCurvature : ℤ

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bands (p d h : ℤ) : Bands :=
  let t := scale
  let m := t * Int.ofNat (1 <<< 12)
  let r : ℤ := Int.ofNat (1 <<< 6900)
  let cap : ℤ := Int.ofNat (1 <<< 7050)
  ⟨p*t*t+t*t*r, (Int.ofNat (t*d).natAbs)+t*18421*(m*r+cap),
   h+(18421:ℤ)^2*(m^2*r+2*m*cap)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem interval_laguerre {v d h : ℝ} {V D H : ℤ}
    (vNeg : V  <  0) (hNeg : H  <  0)
    (sep : 1000000*D^2  <  38162*V*H)
    (vLe : v  ≤  (V:ℝ)) (dLe : |d|  ≤  (D:ℝ)) (hLe : h  ≤  (H:ℝ)) :
    d^2  <  v*h := by
  have vneg : (V:ℝ)  <  0 := by exact_mod_cast vNeg
  have hneg : (H:ℝ)  <  0 := by exact_mod_cast hNeg
  have pos : 0  <  (V:ℝ)*H := mul_pos_of_neg_of_neg vneg hneg
  have sep' : (1000000:ℝ)*(D:ℝ)^2  <  38162*(V:ℝ)*H := by exact_mod_cast sep
  have dd := mul_self_le_mul_self (abs_nonneg d) dLe
  have d2 : d^2  ≤  (D:ℝ)^2 := by simpa [← sq, sq_abs] using dd
  have product : (V:ℝ)*H  ≤  v*h :=
    (mul_le_mul_of_nonpos_right vLe hneg.le).trans
      (mul_le_mul_of_nonpos_left hLe (vLe.trans vneg.le))
  calc
    d^2  ≤  (D:ℝ)^2 := d2
    _  <  (V:ℝ)*H := by nlinarith only [sep',pos]
    _  ≤  _ := product

/- The final integer Boolean controls every real triple in the three
enclosures, including their endpoints. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal_sound (p d h : ℤ) (ok : terminal p d h = true)
    {v e z : ℝ} (hv : v  ≤  ((bands p d h).upperValue:ℝ))
    (he : |e|  ≤  ((bands p d h).derivativeAbs:ℝ))
    (hz : z  ≤  ((bands p d h).upperCurvature:ℝ)) : e^2  <  v*z := by
  let b := bands p d h
  change (decide (b.upperValue  <  0) && decide (b.upperCurvature  <  0) &&
    decide (1000000*b.derivativeAbs^2  <  38162*b.upperValue*b.upperCurvature)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  apply interval_laguerre (V:=b.upperValue) (D:=b.derivativeAbs) (H:=b.upperCurvature)
    _ _ _ hv he hz <;> omega

end MathLab.PhaseTen.Scalar


/- Source module: JetBands -/

namespace MathLab.PhaseTen.Scalar
open Finset BlockConvolution

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cast_convolution (a b : ℕ → ℤ) (n : ℕ) :
    ((MathLab.PhaseTen.BlockConvolution.convolution a b n : ℤ):ℝ) = conv (fun i => (a i:ℝ)) (fun i => (b i:ℝ)) n := by
  simp only [MathLab.PhaseTen.BlockConvolution.convolution,conv,Int.cast_sum,Int.cast_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cast_two_convolutions (a b : ℕ → ℤ) (n : ℕ) :
    ((MathLab.PhaseTen.BlockConvolution.convolution a (MathLab.PhaseTen.BlockConvolution.convolution a b) n : ℤ):ℝ) =
      conv (fun i => (a i:ℝ)) (conv (fun i => (a i:ℝ)) (fun i => (b i:ℝ))) n := by
  rw [cast_convolution]
  exact congrArg (fun f => conv (fun i => (a i:ℝ)) f n) (funext (cast_convolution a b))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem abs_cast_int (z : ℤ) : |(z:ℝ)|=(z.natAbs:ℝ) := by
  cases z <;> simp [Int.negSucc_eq]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem up_from_error {a b e : ℝ} (h : |a-b| ≤ e) : a ≤ b+e := by
  linarith only [(le_abs_self _).trans h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem abs_from_error {a b e : ℝ} (h : |a-b| ≤ e) : |a| ≤ |b|+e := by
  calc
    |a| = |(a-b)+b| := by rw [sub_add_cancel]
    _  ≤  _ := (abs_add_le _ _).trans ((add_le_add h le_rfl).trans_eq (add_comm _ _))

/- Cast the three integer centers into enclosures for the value, its first
marking MathLab.PhaseTen.BlockConvolution.convolution and its iterated marking MathLab.PhaseTen.BlockConvolution.convolution. All coefficients
and scales remain variables, so this proof is independent of tape size. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem jet_bounds (N : ℕ) (T M R P : ℤ) (ht : 0 ≤ (T:ℝ))
    (a x : ℕ → ℝ) (k p : ℕ → ℤ) (v d h : ℤ)
    (hv : v=p N) (hd : d=MathLab.PhaseTen.BlockConvolution.convolution k p N) (hh : h=MathLab.PhaseTen.BlockConvolution.convolution k (MathLab.PhaseTen.BlockConvolution.convolution k p) N)
    (ha : ∀ i ≤ N, |a i| ≤ (M:ℝ)) (hk : ∀ i ≤ N, |(k i:ℝ)| ≤ (M:ℝ))
    (round : ∀ i ≤ N, |a i-(k i:ℝ)| ≤ 1)
    (hx : ∀ i ≤ N, |x i-(p i:ℝ)| ≤ (R:ℝ)) (hp : ∀ i ≤ N, |(p i:ℝ)| ≤ (P:ℝ)) :
    (T:ℝ)^2*x N  ≤  ((v*T*T+T*T*R:ℤ):ℝ) ∧
    |(T:ℝ)*conv a x N|  ≤  ((Int.ofNat (T*d).natAbs + T*(N+1:ℕ)*(M*R+P):ℤ):ℝ) ∧
    conv a (conv a x) N  ≤  ((h+((N+1:ℕ):ℤ)^2*(M^2*R+2*M*P):ℤ):ℝ) := by
  have xbound := up_from_error (hx N le_rfl)
  have dbound := conv_perturb ha round hx hp
  have hbound := conv_twice ha hk round hx hp
  rw [← cast_convolution, ← hd] at dbound
  rw [← cast_two_convolutions, ← hh] at hbound
  constructor
  · rw [hv]
    push_cast
    exact (mul_le_mul_of_nonneg_left xbound (sq_nonneg (T:ℝ))).trans_eq (by ring)
  constructor
  · have dn := mul_le_mul_of_nonneg_left (abs_from_error dbound) ht
    rw [abs_mul,abs_of_nonneg ht]
    have ab : ((Int.ofNat (T*d).natAbs:ℤ):ℝ)=|(T:ℝ)| * |(d:ℝ)| := by
      have natcast (z : ℕ) : ((Int.ofNat z:ℤ):ℝ)=(z:ℝ) := by simp
      rw [natcast, ← abs_cast_int, Int.cast_mul, abs_mul]
    rw [Int.cast_add,ab,abs_of_nonneg ht]
    push_cast
    exact dn.trans_eq (by ring)
  · push_cast
    exact up_from_error hbound

end MathLab.PhaseTen.Scalar


/- Source module: GlobalCertifiedCaps -/

namespace MathLab.PhaseTen.GlobalCertified
open Packets Scalar Square Actual

variable [Data] [Valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def capM : ℤ := scale * Int.ofNat (1 <<< 12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def capR : ℤ := Int.ofNat (1 <<< 6900)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def capP : ℤ := Int.ofNat (1 <<< 7050)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem natural_cap (d : ℕ) (z : ℤ) (h : z.natAbs ≤ 2^d) :
    |(z:ℝ)| ≤ ((Int.ofNat (1 <<< d):ℤ):ℝ) := by
  rw [abs_cast_int,nat_int_real,Nat.shiftLeft_eq,Nat.one_mul]
  exact_mod_cast h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cap_center (i : ℕ) : |(p i:ℝ)| ≤ (capP:ℝ) := natural_cap _ _ (caps i).1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cap_radius (i : ℕ) : (r i:ℝ) ≤ (capR:ℝ) :=
  (le_abs_self _).trans (natural_cap _ _ (caps i).2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem reserve : 2^7711+1  ≤  (1 <<< 7700)*(1 <<< 12 : ℕ) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem room (i : ℕ) : |(u i:ℝ)|+1 ≤ (capM:ℝ) := by
  have n := (Nat.add_le_add_right (mark_bounds i).2 1).trans reserve
  have cast : (((u i).natAbs+1:ℕ):ℝ) ≤ (((1 <<< 7700)*(1 <<< 12):ℕ):ℝ) :=
    Nat.cast_le.mpr n
  rw [abs_cast_int,capM,scale,Int.cast_mul,nat_int_real,nat_int_real]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using cast

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cap_u (i : ℕ) : |(u i:ℝ)| ≤ (capM:ℝ) := by linarith only [room i]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cap_exact (i : ℕ) : |Input.exactU i| ≤ (capM:ℝ) := by
  have b := (rounded i).2
  have id : Input.exactU i = (Input.exactU i-(u i:ℝ))+(u i:ℝ) := by ring
  calc
    |Input.exactU i| = |(Input.exactU i-(u i:ℝ))+(u i:ℝ)| := congrArg abs id
    _  ≤  _ := (abs_add_le _ _).trans ((add_le_add b le_rfl).trans (by linarith only [room i]))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact_mark (i : ℕ) : Input.exactU i=(scale:ℝ)*markSeries 9 i := by
  rw [Input.exactU,Input.unum,Input.factorial_true,scale_real,markSeries]
  by_cases hi : (9 : Nat)  ≤  i
  · simp only [if_pos hi,nat_int_real,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · simp [hi]

end MathLab.PhaseTen.GlobalCertified


/- Source module: TargetCoefficient -/

/-!
Bridge from the site's `Finpartition (univ : Finset (Fin n))` definition
to the labelled-family coefficients in Chengyi Fang / F1Justin's MathLab
`row18420-kernel-v1.0.0` certificate (MIT licensed). The generic relabelling
argument below adapts that release's `BijectionOn` lemmas from subsets of ℕ
to two possibly different ambient types. The original source and license
are retained beside this file.
-/

namespace MO462360Bridge
open MathLab.PhaseNine.Partitions Polynomial

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def countedFinpartitionEquiv (s : Finset α) (j k : ℕ) :
    {P : Finpartition s // marks j P.parts = k} ≃ Counted s j k where
  toFun p := ⟨p.1.parts,
    ⟨fun b hb => ⟨p.1.nonempty_of_mem_parts hb, p.1.subset hb⟩,
      fun x hx => p.1.existsUnique_mem hx⟩, p.2⟩
  invFun p := ⟨Finpartition.ofExistsUnique p.1
    (fun b hb => (p.2.1.1 b hb).2) p.2.1.2
    (fun h => (p.2.1.1 ∅ h).1.ne_empty rfl), p.2.2⟩
  left_inv p := Subtype.ext (Finpartition.ext rfl)
  right_inv p := Subtype.ext rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Relabel (s : Finset α) (t : Finset β) where
  f : α → β
  g : β → α
  fg : ∀ x ∈ s, f x ∈ t
  gf : ∀ y ∈ t, g y ∈ s
  left : ∀ x ∈ s, g (f x) = x
  right : ∀ y ∈ t, f (g y) = y

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Relabel.inv {s : Finset α} {t : Finset β} (d : Relabel s t) :
    Relabel t s := ⟨d.g, d.f, d.gf, d.fg, d.right, d.left⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Relabel.blockInv {s b : Finset α} {t : Finset β}
    (d : Relabel s t) (hb : b ⊆ s) : (b.image d.f).image d.g = b := by
  rw [Finset.image_image]
  calc
    _ = b.image id := Finset.image_congr (fun x hx => d.left x (hb hx))
    _ = _ := Finset.image_id ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Relabel.blockCard {s b : Finset α} {t : Finset β}
    (d : Relabel s t) (hb : b ⊆ s) : (b.image d.f).card = b.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  simpa only [d.left x (hb hx), d.left y (hb hy)] using congrArg d.g he

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Relabel.familyInv {s : Finset α} {t : Finset β} {P : Family α}
    (d : Relabel s t) (hp : IsPartition P s) :
    (P.image (Finset.image d.f)).image (Finset.image d.g) = P := by
  rw [Finset.image_image]
  calc
    _ = P.image id := Finset.image_congr (fun b hb => d.blockInv ((hp.1 b hb).2))
    _ = _ := Finset.image_id ..

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Relabel.partition {s : Finset α} {t : Finset β} {P : Family α}
    (d : Relabel s t) (hp : IsPartition P s) :
    IsPartition (P.image (Finset.image d.f)) t := by
  constructor
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨(hp.1 c hc).1.image _, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact d.fg x ((hp.1 c hc).2 hx)
  · intro y hy
    obtain ⟨c, ⟨hc, xc⟩, hu⟩ := hp.2 (d.g y) (d.gf y hy)
    refine ⟨c.image d.f, ⟨Finset.mem_image_of_mem _ hc, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨d.g y, xc, d.right y hy⟩
    · intro b hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb.1
      obtain ⟨x, hxe, fxy⟩ := Finset.mem_image.mp hb.2
      have xe : d.g y = x := fxy ▸ d.left x ((hp.1 e he).2 hxe)
      exact congrArg (Finset.image d.f) (hu e ⟨he, xe.symm ▸ hxe⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Relabel.markCount {s : Finset α} {t : Finset β} {P : Family α}
    (d : Relabel s t) (hp : IsPartition P s) (j : ℕ) :
    marks j (P.image (Finset.image d.f)) = marks j P := by
  unfold marks
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro b hb
    rw [d.blockCard ((hp.1 b hb).2)]
  · intro b hb c hc he
    have h₁ := d.blockInv ((hp.1 b (Finset.mem_filter.mp hb).1).2)
    have h₂ := d.blockInv ((hp.1 c (Finset.mem_filter.mp hc).1).2)
    simpa only [h₁, h₂] using congrArg (Finset.image d.g) he

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def Relabel.countedEquiv {s : Finset α} {t : Finset β}
    (d : Relabel s t) (j k : ℕ) : Counted s j k ≃ Counted t j k where
  toFun p := ⟨p.1.image (Finset.image d.f), d.partition p.2.1,
    (d.markCount p.2.1 j).trans p.2.2⟩
  invFun q := ⟨q.1.image (Finset.image d.g), d.inv.partition q.2.1,
    (d.inv.markCount q.2.1 j).trans q.2.2⟩
  left_inv p := Subtype.ext (d.familyInv p.2.1)
  right_inv q := Subtype.ext (d.inv.familyInv q.2.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def finRangeRelabel (n : ℕ) (hn : 0  <  n) :
    Relabel (Finset.univ : Finset (Fin n)) (Finset.range n) where
  f := Fin.val
  g := fun x => ⟨x % n, Nat.mod_lt _ hn⟩
  fg x _ := Finset.mem_range.mpr x.isLt
  gf _ _ := Finset.mem_univ _
  left x _ := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  right y hy := Nat.mod_eq_of_lt (Finset.mem_range.mp hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem site_coefficient (n j k : ℕ) (hn : 0  <  n) :
    (OMA.S_mo_462360.T n j).coeff k = (coefficient n j k : ℝ) := by
  classical
  have count : Nat.card {P : Finpartition (Finset.univ : Finset (Fin n)) //
      marks j P.parts = k} = coefficient n j k := by
    unfold coefficient
    exact Nat.card_congr ((countedFinpartitionEquiv _ j k).trans
      ((finRangeRelabel n hn).countedEquiv j k))
  calc
    _ = (Nat.card {P : Finpartition (Finset.univ : Finset (Fin n)) //
        marks j P.parts = k} : ℝ) := by
      simp [OMA.S_mo_462360.T, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
        Nat.card_eq_fintype_card, Fintype.card_subtype, marks, eq_comm]
    _ = _ := congrArg (fun x : ℕ => (x : ℝ)) count


end MO462360Bridge


/- Source module: TargetPolynomial -/

namespace MO462360Bridge
open Polynomial MathLab.PhaseNine.Partitions PartitionCounterexample

/- The accepted site's exact polynomial is the executable polynomial used
by the external integer certificate, with no change of variable or scale. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem site_polynomial (n : ℕ) (hn : 0  <  n) :
    OMA.S_mo_462360.T n 9 = polynomial (coefficients n) := by
  ext k
  rw [site_coefficient n 9 k hn]
  simpa only [Function.iterate_zero_apply, jetCoefficient] using
    (original_jet_coefficient n 0 k).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem splits_of_complex_roots_real (p : ℝ[X])
    (h : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z.im = 0) : p.Splits := by
  refine Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) ?_
  intro z hz
  refine ⟨z.re, ?_⟩
  apply Complex.ext <;> simp [h z hz]

/- Integrates any verified non-splitting certificate for the exact row
with the registered universal root-reality statement. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem site_disproof_of_row_certificate
    (hrow : ¬ (polynomial (coefficients 18420)).Splits) :
    ¬ (∀ n j : ℕ, 1  ≤  j →
      ∀ z ∈ ((OMA.S_mo_462360.T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0) := by
  intro hall
  apply hrow
  rw [← site_polynomial 18420 (by decide)]
  exact splits_of_complex_roots_real _ (hall 18420 9 (by decide))


end MO462360Bridge


/- Source module: GlobalCertifiedCounterexample -/

namespace MathLab.PhaseTen.GlobalCertified
open Polynomial PartitionCounterexample MathLab.PhaseTen
open Actual Packets Scalar Square

variable [Data] [Valid] [SquareData] [SquareValid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem actual_bands (initialK : k 0=0) (initialP : p 0=Int.ofNat Qnat)
    (terminalOK : terminal finalP finalD finalH=true) :
    ((scale:ℝ)*conv Input.exactU trueX 18420)^2  < 
    ((scale:ℝ)^2*trueX 18420)*conv Input.exactU (conv Input.exactU trueX) 18420 := by
  have ht : 0 ≤ (scale:ℝ) := by rw [scale_real]; exact Nat.cast_nonneg _
  have b := jet_bounds 18420 scale capM capR capP ht Input.exactU trueX u p
    finalP finalD finalH value_exact first_exact second_exact
    (fun i _ => cap_exact i) (fun i _ => cap_u i) (fun i _ => (rounded i).2)
    (fun i hi => (true_row_enclosed initialK initialP i hi).trans (cap_radius i)) (fun i _ => cap_center i)
  exact terminal_sound finalP finalD finalH terminalOK b.1 b.2.1 b.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cancel_scale {v d h S a b c : ℝ}
    (hv : v=S*a) (hd : d=S*b) (hh : h=S*c) (bad : d^2 < v*h) : b^2 < a*c := by
  by_contra! oppose
  have compare := mul_le_mul_of_nonneg_left oppose (sq_nonneg S)
  rw [hv,hd,hh,mul_pow] at bad
  nlinarith only [bad,compare]

/- The original unordered partition polynomial violates the Laguerre
inequality at the exact rational mark -60293/125000. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18420_laguerre (initialK : k 0=0) (initialP : p 0=Int.ofNat Qnat)
    (terminalOK : terminal finalP finalD finalH=true) :
    let f := polynomial (coefficients 18420)
    f.derivative.eval rowMark ^ 2  <  f.eval rowMark * f.derivative.derivative.eval rowMark := by
  have j := actual_three 18420 18420 (by decide) rowMark 9 (Qnat:ℝ) (scale:ℝ)
  dsimp only at j
  have ueq := funext exact_mark
  have xeq := funext trueX_jet
  have bad := actual_bands initialK initialP terminalOK
  rw [ueq,xeq] at bad
  exact cancel_scale j.1 j.2.1 j.2.2 bad

/- Row 18420 at marking threshold nine does not split over the reals. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row18420_not_splits (initialK : k 0=0) (initialP : p 0=Int.ofNat Qnat)
    (terminalOK : terminal finalP finalD finalH=true) : ¬ (polynomial (coefficients 18420)).Splits := by
  intro splits
  have valid := RealZeroTests.laguerre_nonneg _ splits rowMark
  exact (not_lt_of_ge (sub_nonneg.mp valid)) (row18420_laguerre initialK initialP terminalOK)


/- The entire registered universal statement is false whenever the finite
integer certificate conditions hold. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem site_disproof (initialK : k 0=0) (initialP : p 0=Int.ofNat Qnat)
    (terminalOK : terminal finalP finalD finalH=true) :
    ¬ (∀ n j : ℕ, 1  ≤  j →
      ∀ z ∈ ((OMA.S_mo_462360.T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0) :=
  MO462360Bridge.site_disproof_of_row_certificate
    (row18420_not_splits initialK initialP terminalOK)


end MathLab.PhaseTen.GlobalCertified


/- Source module: CertifiedTapes -/

namespace MathLab.PhaseTen.Certified
open Packets BlockConvolution

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class Data where
  rows : ℕ → Packet
  kernels : ℕ → List ℤ
  marks : ℕ → List ℤ

variable [Data]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def actualTape : ℕ → Packet := Data.rows
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelTape (b : ℕ) : List ℤ := if b  <  23 then Data.kernels b else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markTape (b : ℕ) : List ℤ := if b  <  23 then Data.marks b else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allBlocks : Bool := (List.range 288).all fun b => acceptedAt b actualTape kernelTape
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def allInputs : Bool := (List.range 23).all fun b => Input.good (b*64) (kernelTape b) (markTape b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
class Valid : Prop where
  rows : ∀ b, b < 288 → acceptedAt b actualTape kernelTape = true
  inputs : ∀ b, b < 23 → Input.good (b*64) (kernelTape b) (markTape b) = true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem valid_of_bool (hr : allBlocks = true) (hi : allInputs = true) : Valid where
  rows b hb := List.all_eq_true.mp hr b (List.mem_range.mpr hb)
  inputs b hb := List.all_eq_true.mp hi b (List.mem_range.mpr hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centers (h : ℕ) : List ℤ := if h < 288 then (actualTape h).center else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radii (h : ℕ) : List ℤ := if h < 288 then (actualTape h).radius else []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def p := tape length centers
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def r := tape length radii
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k := tape length kernelTape
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def u := tape length markTape

variable [Valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allRowPackets (b : ℕ) (hb : b < 288) : acceptedAt b actualTape kernelTape=true := Valid.rows b hb
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allInputPackets (b : ℕ) (hb : b < 23) : Input.good (b*64) (kernelTape b) (markTape b)=true := Valid.inputs b hb

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lists_ok (b : ℕ) (hb : b < 288) : within (actualTape b) = true :=
  accepted_within _ _ _ (allRowPackets b hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_sizes (h : ℕ) : (centers h).length ≤ length ∧ (radii h).length ≤ length := by
  by_cases hh : h < 288
  · obtain ⟨hc,hr,_,_⟩ := within_entries _ (lists_ok h hh)
    simp only [centers,radii,if_pos hh,hc,hr,le_refl,and_self]
  · simp [centers,radii,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_entries (h : ℕ) : ∀ z ∈ centers h, z.natAbs  ≤  2^7050 := by
  by_cases hh : h < 288
  · rw [centers,if_pos hh]
    intro z hz
    have t := (within_entries _ (lists_ok h hh)).2.2.1 z hz
    exact t.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])
  · simp [centers,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_entries (h : ℕ) : ∀ z ∈ radii h, 0 ≤ z ∧ z.natAbs ≤ 2^6900 := by
  by_cases hh : h < 288
  · rw [radii,if_pos hh]
    intro z hz
    obtain ⟨hn,ht⟩ := (within_entries _ (lists_ok h hh)).2.2.2 z hz
    exact ⟨hn,ht.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])⟩
  · simp [radii,hh]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem caps (i : ℕ) : (p i).natAbs ≤ 2^7050 ∧ (r i).natAbs ≤ 2^6900 :=
  ⟨tape_cap centers length _ center_entries i,
   tape_cap radii length _ (fun h z hz => (radius_entries h z hz).2) i⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem absent_kernel (b : ℕ) (hb : 23 ≤ b) : kernelTape b = [] ∧ markTape b=[] := by
  simp [kernelTape, markTape, show ¬b < 23 by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem input_sizes (h : ℕ) : (kernelTape h).length ≤ length ∧ (markTape h).length ≤ length := by
  by_cases hh : h < 23
  · obtain ⟨hk,hu⟩ := good_lengths _ _ _ (allInputPackets h hh)
    rw [hk,hu]
    decide
  · obtain ⟨hk,hu⟩ := absent_kernel h (by omega)
    simp [hk,hu]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem input_at (s : ℕ) (hb : s/64 < 23) : Input.entry s (k s) (u s) = true := by
  have hi := Nat.mod_lt s (by decide : 0 < 64)
  have t := good_entry _ _ _ (allInputPackets (s/64) hb) (s%64) hi
  rw [show s/64*64+s%64=s by omega] at t
  exact t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem outside_input (s : ℕ) (hs : 23 ≤ s/64) : k s=0 ∧ u s=0 := by
  obtain ⟨hk,hu⟩ := absent_kernel _ hs
  change ((kernelTape (s/64))[s%64]?).getD 0=0 ∧ ((markTape (s/64))[s%64]?).getD 0=0
  simp [hk,hu]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rounded (s : ℕ) :
    |Input.exactK s-(k s:ℝ)|  ≤  1 ∧ |Input.exactU s-(u s:ℝ)|  ≤  1 := by
  by_cases hs : s/64 < 23
  · exact Input.entry_sound _ _ _ (input_at _ hs)
  · obtain ⟨hk,hu⟩ := outside_input s (by omega)
    simpa [hk,hu] using Input.tail_sound s (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_cap (s : ℕ) : (k s).natAbs  ≤  2^7720 := by
  by_cases hs : s/64 < 23
  · have h := input_at s hs
    simp only [Input.entry, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.le.trans_eq (by rw [Nat.shiftLeft_eq, Nat.one_mul])
  · rw [(outside_input s (by omega)).1]
    exact Nat.zero_le _

end MathLab.PhaseTen.Certified


/- Source module: CertifiedCutoff -/

namespace MathLab.PhaseTen.Certified
open Finset Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem family_congr (b : ℕ) (k l p : ℕ → ℤ)
    (h : ∀ i, i < 23 → k i=l i) : familyDiagonal b k p=familyDiagonal b l p := by
  unfold familyDiagonal
  rw [sumTerms_eq_range, sumTerms_eq_range]
  apply sum_congr rfl
  intro i hi
  rw [h i ((mem_range.mp hi).trans_le (Nat.min_le_right ..))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem previous_congr (b : ℕ) (k l p : ℕ → ℤ)
    (h : ∀ i, i < 23 → k i=l i) : previousDiagonal b k p=previousDiagonal b l p := by
  cases b with
  | zero => rfl
  | succ b => exact family_congr b k l p h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem acceptedAt_cutoff (b : ℕ) (ps : ℕ → Packet) (ks : ℕ → List ℤ) :
    acceptedAt b ps (fun i => if i < 23 then ks i else []) = acceptedAt b ps ks := by
  have hf (f : List ℤ → ℤ) (v : ℕ → ℤ) :
      familyDiagonal b (fun i => f (if i < 23 then ks i else [])) v =
        familyDiagonal b (fun i => f (ks i)) v :=
    family_congr b _ _ _ (fun i hi => by rw [if_pos hi])
  have hp (f : List ℤ → ℤ) (v : ℕ → ℤ) :
      previousDiagonal b (fun i => f (if i < 23 then ks i else [])) v =
        previousDiagonal b (fun i => f (ks i)) v :=
    previous_congr b _ _ _ (fun i hi => by rw [if_pos hi])
  unfold acceptedAt
  dsimp only
  rw [hf encode, hp encode, hf (fun xs => encode (xs.map fun x => Int.ofNat x.natAbs)),
    hp (fun xs => encode (xs.map fun x => Int.ofNat x.natAbs))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem longWord_cutoff (f : List ℤ → ℤ) (us : ℕ → List ℤ) :
    longWord (fun i => f (if i < 23 then us i else [])) = longWord (fun i => f (us i)) := by
  funext i
  by_cases hi : i < 23 <;> simp [longWord,hi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedSquare_cutoff (b : ℕ) (ss us : ℕ → List ℤ) :
    checkedSquare b ss (fun i => if i < 23 then us i else []) = checkedSquare b ss us := by
  simp only [checkedSquare,squareDiagonal,previousSquare]
  cases b <;> simp only [squareDiagonal,longWord_cutoff]

end MathLab.PhaseTen.Certified


/- Source module: CompactData -/

/-
Compact data reconstruction for the row18420 certificate.
Source: https://github.com/F1Justin/MathLab/releases/tag/row18420-kernel-v1.0.0
The original certificate was directed by Chengyi Fang. These definitions are
only computational inputs; the final certificate checks must validate them.

MIT License

Copyright (c) 2026 Chengyi Fang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace MathLab.PhaseTen.Compressed

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowCount : Nat := 18421
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inputCount : Nat := 1472
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def scaleNat : Nat := 1 <<< 7700
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def initialCenter : Int := Int.ofNat (1 <<< 3750)

/- Packed signed residuals: 11 bits before the final two-bit tail. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def residualPrefix : Nat := 0x402803001ffc00800ffdffc00801006003ff8010060040080100200401801002004007ff002004008010020040080300200c00800ffdffbff7ff0020040080300600401800ffdffc008010020040080100600c0080100600400800ffe0040080100200c00801002004007feffdffc0080100200400801002003ff800ffe0040080100200c007ff00200401801001ffc007ff0020040080100200401800ffe003ff801002004008030020040180100200c01801001ffbff7feffdffbff8010020040080100200401801006003ff7feffe00400801002004008010020040080100600400801002004007ff00200401801001ffc00800ffe00c0080300600c007ff005ffbff8010020040080100200c01801001ffbff80100200400801002004007ff00200c01801006003ff800ffdff40080100200c00801002004008010020040080100200400801002003ff7feffe003ff80100200c01801002004007ff001ffc0180100200400800ffe003ff800ffdffc0080100200c00801005ffbff7ff002004008010020040080100200401801002003ff801002003ff80100200400801006004018010020040080100200400801006004007ff001ffc0080300600400801002004007ff00200c0180300600c00800ffdffc007ff00200400801002003ff80100200401801002003ff7feffe00400803002004018010020040080100200400801002004007ff006004008030060040080300200400800ffe004007ff00200400803001ffbff7ff00200c0080300600c00803002003ff800ffdffbff80100200c018010020040080100600400801001ffc0080100600400800ffe003ff801001ffc0080300600400800ffe003ff80100200c00803001ffc007feffe004008010020040080100600402801006004007feffdffc00803002004008010020040080100600c007ff002003ff802ffdffc008010020040080100200400801002004008010020040080100200400801002004008010020040080100600c01801001ffc007feffe004008010060040080100200401800ffe00400801002003ff7ff002004008010020040080300200401801006003ff7feffe003ff8010020040180100200401801001ffc00803006003ff7ff002003ff8010020040180300200400801001ffbff7ff001ffc007ff00200400800ffe0040080300600401803002003ff7feffe003ff80100200401803001ffc00801002003ff80100200400801002003ff80100600401800ffe004007feffe0040080300600400801001ffc00801002004007feffe0040180100200400801006003ff801002004008010020040080100200400801002004007feffe0040080300600c0080300200400800ffe00401801001ffc00801001ffc00801002003ff80300600c00801002003ff7feffdffc00802ffe00400803006003ff8010060040180300600c007feffdffbff7feffe00c018030020040080100200401801002004007ff0020040080300600400800ffdffbff7feffe00c0180300200400800ffdffc00801001ffc00803006004007ff002003ff80100200c00803001ffc007ff002004018010020040080100200401803001ffc00801002004008010020040080100600400801002003ff7fcffdffc008010020040180300200c008010020040080100200400801001ffc00801001ffc0080100200400801002003ff801002004008010020040180100600400801001ffc00800ffdffc008010020040080100600c0080100600c007ff0020040180300200c00801001ffbff80100200401800ffdffbff80100200401805006003ff7ff002003ff7ff00200c01800ffe00400801001ffc00801001ffc0080100600400801006004007feffe003ff80100200c00800ffe0040080100200401801006003ff80100200c0080100600c007feffdffc007ff00200c0180500600c007feffdffbff7ff0060040080100200c01803002004007feffdffbff80100200400803002003fe7ff00200400801006004007ff002004007ff00200401800ffe0040080300200400801001ff3fe7fd001ffc0080300600c008010020040080100200c01800ffdffc0080100200c0080100200400801001ffc0080100200c0080100200400800ffdffc007ff0020040180300a00400800ffa0040080100200400803005ffc00803002004007fcffe0040080100200c0080300200c01803002004007feffdffbff801002004008010020040080100600c01801001ffc007fcffdffbff8010020040080300200c01803002003ff7feffdff3ff8010020040080300200c00800ffe00400801001ffc00801002004007ff00200400803006003ff7feffdffbff80100200c01803001ffc00801002003ff80100200400803001ffc007ff0020040080100200400803002003ff8010020040080100200c01801001ffbfe7feffdffc01803006004008030020040080100200400801002003ff801002004007ff0020040080100200401803002003ff7ff00200c00800ffdffc0080100200400801001ffbff8010020040180300200c0080100200400801002004007ff00200400800ffe00401801001ffc00801006003ff800ffdffc0080100200c0080100600400800ffe004007ff002004007feffe0040080100600c02803001ffbff7feffe0040080100600c00801001ffbff80300200400801006003ff800ffe003ff80100600c01801006003ff7fcffe003ff802ffe00400800ffe004007ff001ffc0080100200401802ffe00400800ffdffc0080100200401803006003ff8030020040080100200c007ff001ffc00801002004008010060040080100200400800ffe003ff800ffe00c0080100200402803006004007ff0020040080300200400800ffe00401803006003ff801001ffbff80100600400801002004007ff002003ff7ff00200401801002004018010060040080100200400801002004008010020040080300200401800ffe003ff7ff002003ff80100600401801001ffc0080100200c0080100200400801001ffc0080100601400801006003ff7ff001ffc0180100200400801006003ff800ffa0040180100200400801002004007ff00200400801001ffbff80300600c01801002004007feffe0040180300600bff800ffdffc0080100200c00801002003ff801001ffc0080100200c01801002003ff7ff0020040180500600400800ffe0040080100200c0180100200400801002004008010020040080100600401801001ffc00800ffe004007feffe0040080100600400803001ffbff80100200c0180100200400800ffe00400801001ffbff8010060040080100200400801002003ff80100200c0080300600c01801002004007ff001ffc0080100200401803002004007ff001ffbff7ff00200c0080300600c0080300200400800ffe004007ff002003ff8010020040080300200c01801001ffc007ff001ffc0080300600c01800ffe00400800ffe003ff7ff002004008030020040180100200c01801005ffbff801006004007feffe0040080300200400801001ffbff801002004007ff00200c01801001ffc00801002003ff7ff0020040080100200400801002004008010020040080100200c0080100200400800ffdffc0080300600400803006003ff7feff9ffbff7ff00200c0080300600c00803006003ff7feffe00401801002003ff801002003ff80100200c00801001ffbff7feffe0040080300200c01802ffe0040080100200400803005ffc007ff00200400801002003ff80300200c01801006003ff7ff002004007ff00200401800ffdffc0080100200400803006003ff801002004007ff001ffc01801001ffc00800ffe00400801006003ff7ff002003ff801001ffc00801001ffc0080100200400803002003ff801002003ff80100600400800ffe003ff80100200c018030020040080100200400801002004007ff001ffbff7ff005ffc0180300200c01800ffa004007ff00200400801002003ff7feffdffc00801002004008010020040080100200c00802ffe004007ff0020040180100600400800ffdffc00800ffe00401801006003ff7ff0020040180300200400801001ffbff7ff0020040080300600c01800ffe003ff7ff00200400803005ffc00803002004007feffe00400801001ffc008030020040080100600bff7ff002004007feffe0040080100600400800ffdffc00801002014007feffdffbff801001ffc0080100200c0180100200400803002003ff801002003ff7ff00600400800ffe004017feffe0040180100200400803002003ff80300200c01803006004007ff001ffbff800ffdffc0080300600c00801006003ff7fcffe0040180300200c007feffdffc0080100200401803005ffc00801002003ff7feffe003ff80100200c00803001ffbff801006004017feffe004007feffe0040180500600400801001ffc00803005ffbff800ffdffbff80100600c01801006003ff7feffe0040080300600400800ffdffc007ff00200400801001ffbff8030060040080100600401800ffe004007ff00200c01803006003ff8010020040080300200400800ffe00400801006003ff80100200c017ff002004007ff0020040080100200401803006003ff7feffe0040180100600c01801001ffbff7feffe0040080300200c00801006004007ff00200401800ffdffc00803006004008010020040080100200400803002003ff7feffe003ff80100200401803001ffc00801001ffc0080300200c007ff002003ff80100200400803006003ff7ff002004007fd0020040180300600400800ff9ffc0080100200c0180100600400802ffdffbff80100200400803006004007feffe0040080100600400801002004007feffe00c00803002004007ff0020040080100200401802ffe0040080300200400801001ff40080100600c01800ffdffbff801001ffc00803005ffc007feffe0040080100200c01801002004007ff002003ff7ff00200400800ffe00401801001ffc0080500200400800ffe003ff80100200400801006004017ff002003ff800ffdffc008030020040180300600c007feffe003ff7ff0020040080100600c02803002003ff7feff9ffc008030060040180100600401800ffe0040080100200400803006003fe801002004008010020040080100200c018010020040080100600400800ffe003ff80100200c00800ffdffbff800ffe0040180300200c0180100200c007ff001ffbff801006004007ff001ffc00801002004008010020040080100200c01803002003ff7ff001ffbff80100600c007feffe004008010020040080100200c0080100200c0180100200401801001ffc00803006003ff7ff00200400801001ffc007ff00200401803006003ff7feffe0040080100200c00800ffe003ff80100600c007ff00200400801001ffc00800ffe00401800ffe00400801001ffc00801002004007feffa003ff8010020040180500600401803001ffbff7ff002003ff801001ffc0080100200401801001ffbff8010020040080300a00c00801001ffbff7ff001ffc007ff00200c0180300600c00800ffdffbff7feffe0040180100600400800ffe003ff7feffe004008030060040180100200c01801001ffc00800ffdffc0080300600c00801001ffbfe7ff00200c0280300200c017feffdffbff801001ffc0080300600400801006004007feffe004007ff0020040080100200400800ffe003ff7feffe0040080300a00c01800ffdffc00801001ffc00801001ffc0080300200c01803002003fe7fcffdffc008030060040080300200400801002003ff7fcff9ffbff80100600c0280100200401803001ffbff803002004007ff002004007ff00600c01803002003ff800ff9ffbff80100600c02803001ffc007feffdffc0080100200c00801005ffbff80100200401803002004007ff002003ff7ff00200c0080300201401800ffe00400801001ffc01801002004007ff00200c00801001ffc00800ffe00400800ffdffc0080300600c01801001ff3ff800ffe003ff80100200c0080100600c017ff001ffc00800ffdffbff80100200c01803006004007feffe003ff801002003ff802ffdffc0080300600401800ffdffbff7ff0020040080100600c01802ffe00400801002003ff7fd0020040180300200400801001ffc00803006003ff7feffa0040080100601401801001ffbff7fcffe0040080300200400803002003ff7ff00200400803006004007feffe00c00801006003ff7feffe00400800ffe00c01802ffdffbff80100200400803005ffc007ff00200c0180100200401801001ffbff801002003ff80100600c007ff001ffc007feffe0040180300600c00800ffdffbff800ffe0040080300200c01803001ffbff800ffdff40080100200c0180300a00c007feffdffbff7ff00200c0180500a004007feffdffbfe7ff00200400803006014018010020040080100200401801001ffbff8010060040080100200c00800ffdffc0080300600c0180100200c00801002004007feffdffc007feffe0040080100600c0080100200400800ffe00401801002003ff7ff006003ff80300200401800ffe0040080300600c00801002003ff7feff9ffc0080300200c02803001ffc00803006003ff7ff002003ff7ff00600c02803002004007ff00200400800ffe0040080100200c0080300200400803002003ff7fd001ffbff7ff00200c02803006003ff80100200400802ffe00c007feffa00401800ffdffc00803005ffbff80100600c007ff002003ff7fcffdffc018030060040080300200400801006004017feffe00400801002003ff803001ffc00800ffe0040180100a00c00800ffdff40080300600400801006003ff7feffe00401800ffdffbff80100200c0080100600400800ffdffc00800ffe0040080300a00c00801001ffbff7ff0020040180100200c01800ffe003ff801001ffc00801001ffc0080100200c0080100600c007ff001ffc007feffdffc0080100201401803001ffbff80100200400801001ffc0080100200c00800ffe00401803001ffc00803005ffbff80300200c0080100200401801006004007feffdffbfe80100200401803006014017feffdffbff801001ffc01801006003ff7ff00200bff80300200c01803002004007feffdffbff7ff0020040080300a00c01801006003ff7fd00200c00803002003ff800ff9ffc0080100600401803006003ff80100200401803002004007feffe00c0080300600400800ffdff400803002003ff7ff002003ff80100a01401800ffdffc007ff00200401803006003fe7feffe00401805006003ff7feffe003ff80100200c0180300200400803001ffbfe7fd001ffc017ff002004018010020040080300200c01803002003ff7ff00200400801002003ff7feffe004008030020040280300200401800ffdff3ff7ff00200c01803002003ff80100600400803001ffc00800ffdffc0080100600bff7feffe00400801005ffc0080100600c0080300600c007ff002003ff7fd00200c01803001ffc00803001ffbff7feffe0040180300600bff801001ffc00801006004008010020040180100200c00801001ffbff80100200400801001ffc0080300a00c017feffdffbfe7feffe0040080300600c017feffe003ff80100600c0080300200400800ffe00401803006003ff7fd00200401801002003ff80100200400800ffe004007ff00200c00801002003ff801002003ff8030020040180300600c017feff9ff3ff801001ffc0180300a00c0180100600bff7feffdffc0080300200401801006003ff7ff00200c007feffe00400801002003ff8010060040080300600401803002003ff7ff002003ff7feffdffc01803006004007feffdffbff80100200c01803006003ff7fd001ffc00800ffe004007feffdffc0080300600c0080100200c01803006004007feffdffbff7feffe0040180100200c0180300600400801001ffc00800ffdffbff80100200400803002003ff7ff00200c0180300a0040180100200400801002003ff80100200400801002004007feffe00401803006004007feffdffc00803006004008010020040080100200400801001ffc00803002003fe8010020040180100200c0080100a00c00801002003ff7feffe0040080100600c01801005ffc007feffe00c00803001ffbff80100600c0080100600c01800ffe00400803002003ff801002004007ff00200401803001ffc0080300a00c00801006003ff7feffe003ff7ff00200c0180300600c01800ffdffc00800ffdffbff803001ffbff7ff0020040080100600bff801001ffbff80100601401800ffe00401803001ffc007ff002003fe80100200400801001ffc0080100200bff802ffe00400803006004017feffe003ff7ff002003ff80100600c00803006004007ff001ffc007ff00200c00800ffdffbff7feffe00401800ffe00400800ffe0040080300a00c007ff0020040180300600401800ffdff3fe7ff0020040080500a00c007feffe004007feffe00c0180300600402805001ffc00801001ffbfe7ff002004008010060140180100200400802ffdffbff801002004007ff002004017ff002003ff803006003ff803001ffc0080300600400801006003fe7fd00200c0080100600c00801002004007feffe004007feff9ffc0180500a00400801001ffc007ff0020040180300600400801002003ff7feffe00401802ffe0040080100200400801002004007ff0060040080500200400800ffdffc007ff0020040180300200401803001ff3fe7ff00200c0180300a00c00800ffdffbff7feffdffbfe7ff0020040080300601401800ffdff3ff7ff00200c02803006004007feff9ffc0080300600401805006003ff7feffdffc007ff001ffc0180300a00c01800ffdffbff7ff00201401805005ffc01800ffdff3ff7fd00200bff803006003ff7ff00200c0280300600400800ffe004007ff0020040080300600400800ffe003ff800ffdffc00801005ffc0080100200400802ffe00c00801002003fe7ff001ffc01800ffe0040180300600c00803001ffc007ff002004007ff00200c01800ff9ff3ff8030060040080500a00bff7feffdffbff801001ffbff7ff00200c0280500a013ff7feff5ffbfe7ff0060040180500a003ff7fcffe00400800ffe0040080100200c00803006003ff801001ffc00801001ffbff7ff0020040180300600c01800ffe004007ff001ffbff80100600c0280700600400800ffdffbff7feffdffbff7ff00200401801001ffc0080100200400801001ffc0080300a004007ff002004017feffdffbfe80100600c0180300600401800ffdffbfe7ff00200c01801005ffbff8010020040180500200400801005ffbff801001ffbff80100200c00800ffe003ff80100600c01801005ffc00801001ffc0080500600c01803002003fe7faffe0040080300600c01800ffe004007ff002004007ff00200c0280100200c0080300200400800ffdffc01803001ffbff801006003ff7feffdffc0080100200c007ff00600c0180100600c007feff9ff3ff7fcffa0040180300601402805006003ff7feffdff400802ffe00c00803001ff3ff801002004018010060040180300a0040080100600c00800ffdffc007feff9ffc00800ffe00401805005ffbff80100600400801006004007ff002004007feffe00401800ffdffc007feffe003ff80300200401800ffe004007ff00200401805005ffc017feff9ffbff7ff002003fe80100200402800ffe004007ff001ffbfe7ff0020040180100200c01801006003ff801002003ff800ffe00c0180100200401801001ffc00802ffdffbff80300600bff801005ffbff7ff001ffc017ff00200c017ff00200bff801002004007feffe004008010020040080300200400801002003ff800ffe00400801001ffc0180300a00bff800ffdffbfe7ff00200c0180100600c01800ff9ffc007ff0020040080500600c00800ff9ffc0080100a01401800ffe00bff800ffe00401800ffdffc0180300a003ff7feffdffbfe80100200c0280300200401801001ffc01801001ffc0080300601401805006003ff7ff006004007ff002003ff7fcff60040180700601401801002003ff801001ff4007ff00200c0080100600c00803001ff400801006003ff801001ffc0080100200401803001ffbfe7ff006014007ff006003ff80100200c02802ffdffbfe7fd00200c00801002003ff7ff001ffc018030060040080300200c007fcffe004017ff00600401800ff9ffbff800ffe0040080100600401803002003ff800ffe00c01801001ffbff801001ff3ff80100a0040080100600bff801002003fe7feffe00c0180300600401805005ffc00800ffdffbfe80100a01402803006003ff7fcff9ff40080100600c01803002003fe7ff006003ff803006004018010020040180300200400803001ffc007ff001ffbff7ff0060040080500a01c017feffa00400800ffe00400803006003ff7fcff9ffc0180500a01401800ffa004017feff9ff4007feffdffbff80300601401805002003ff7fcff9ffc008030060040080100200401801002004007feffdffbff80300600c0180500200c01801002003ff7ff001ffc0080300200c01801001ffc00800ffdff3fe80100200c0180100200c007ff00200c01803005ffbfe7fcffdffc01803006004017feffe003fe80100601401801002004017feffe003ff800ffdffbff8030020040180300200bff7fcff9ffc00803009ffc0180500200400801006003ff7feff9ff3ff800ffe004007ff00200c0180500600401801002003ff800ffe00401805005ffbff7fcffdffc008010020040080300600bff7feffe00401801006003ff7feffe003ff80300601402800ffdff3fe7feffe00400803001ffbff7ff0020040080100200401805006003fe801006003ff80100600c01803001ffbff7feffe004017ff0060040180300600bff7feffdffbff80100200c01804ffdffc007fd00200c007ff0060040080300200402801001ffbfe7feffe004017feffe00400802ffdffbff803006003ff7fd0020040080100600c0080100200400800ff9ff3ff800ffdffc0080300a00c01805006003ff7feffe00401801006004007feffa003fe80100601c0180100600400800ffdffc00800ff9ff400802ffe004017ff00600c0080100601401800ffdff3ff80100601402802ffe003ff7fd001ff400803009ffbff800ffe00c02803006003fe7fd001ffbff7fcffe0040080300a00c007feff9ffc008010020040180300a004007feffe00c01803002003ff7feff9ffc01800ffe0040080300a003fe802ffdffbff801002003ff7ff005ffc0180500a00402801006003fe7faffe00bff7feffe00c01803001ffc00801006004007fd001ffbff800ffe00c007ff00200c0080300e00c017feffdffbff7feffa003ff800ffe004007ff00200402805005ffc0080500200c007ff006003ff7ff001ff40080100600401800ffe003fe800ffa004017ff002003ff80100600bff80300a01402803001ffbff7faff9ff40080300a00400802ffe003fe80300600bff7fd001ff400803006003ff80300601c017feffe003ff7fd001ffbff80100200401805002003ff80100200401800ffe003fe7feffe0040180500a00c03800ffdffbff7feffe0040180500a014007feffdfebfe7fd001ffc0180500a00400802ffe003fe800ffe00401800ffdff40080100200bff800ffa003ff800ffe00401803009ffc00803001ff3fe7fd00200c0280300a00c01800ffdffbff7feffdff40080300200c0280300200401803001ffbfe7ff00600400801001ffbfe7feffe00400803005ffc0180300600bff7ff00601c02800ffdffbfe800ff9ff4008010060140180300600bff7fcffdffc007fd001ff4008030020140180100201401800ff9ff3ff7ff001ffc007ff00200c0180500600c00800ffe0040080300a00c01802ffdffbfe7fcffa003ff7ff00200c00800ffdffc018030020140180100600c007ff00600402803001ffc007feffe0040080300601401800ffdff3ff800ffe0040180300a003ff803001ff3fe80100201402801001ff3fe7fd00200c0180500601402803006003ff7fcffa0040180300200c00801001ffbfe80100200c017ff002004007fcffdffbff7faffe00c0180300a01c01801001ffbfe7feffdffc0080300600401800ffe003ff7fd002013ff7fcffe0040280700e01c01800ff9febfe7f8ff5ffc0080500a01c028030020040080300600401800ffdffc007fd006003ff800ffdffbff800ff9ffc0080100a01402803001ffbff800ffdff400800ffe0040080100a01c01800ff9ffc00800ffdffbfe80300a004017ff00600c017feff9ff3ff805005ffc0180300a013ff80100200bfe7fcffdffbff7ff00200c03802ffe00402800ffe00c01800ffdffbfe7feffe0040080300e00c017fcff9ffc0080500200c01805005ffbfd7f8ffe0040180300200c007ff002004017ff001ff40080500601402803006003fe7faff5febfe800ffe00c0280700e01c01803001ff4007feff9ffc00805012014007feff9febff801002014007ff00200400800ffe00400800ffdffc0080500e00400803001ffbff800ffe00c01803001ffc00800ffe003ff80100200c0080300600403801006003ff801001ffbfd7feffdffc007ff00601402805006004007ff001ffbfe7fd00200c0080100601400800ffe004007fd00200c01801001ffc02802ffe00c017ff001ffbfc7faffe004027ff00200bff80100600c0180700600c017fcffdff3fe7ff001ff40080100600bff7ff001ffbff7fcff5ffc0080300200c01804ffdffc00801005ffc00803005ffc01805006003fe800ffe013ff80300a00c00801002003ff7fcff9ffc01803002004007fcff5ff3ff80100600c0280300200401803001ffc00805005ffbfe7fd0020140080500601400800ff9ffc00800ffdfe3ff80100a01c0180100a00400805001ff400801006003fe7faff9ffc01803001ffc0080100600bff802ffe00c02801006014027feffdffc00803001ff3fd7feffa004017ff00601403807009ffbfe7faffdff400805001ffc0180500e00c01803001ffc007fcffe014007ff005ffc01802ffa0040080500600bff80100600c017ff005ffbff7feffdffc00800ffa00c02803001ffbff7ff005ffc01801001ffc00801001ffbff80300600402802ffa00400800ffe00c007ff005ffbfd7ff0020040080300601c017feffdff3ff7ff006003fe7ff00600c0080500e003ff7ff006003ff80300e014017feff9ff4007feffa0040080500a003fe7faff9ffc0080300a01403805001ffbff7fcff9ffbff80300600c007feffa003ff7faffdffc0180100600c0380700e00c007fcff5ff3ff801001ff4007feffdffc017ff00201402809006003fd801001ffbfe7ff006013ff80300a00bfe7faffe00c03803002003ff802ffe00c0080501201c017ff00200bff7fcff9febfc7ff0060040080300a01c027ff00201402803005ffc00803001ffbfe7feffe00c00802ffdff3ff7fcffdff40080300601403803001ff4007ff00600bfe7fcffa00c0280100600c0080500200401803006004017ff00201401803001ffbfe7feff9ff4007feff9ff400803006013ff800ffe0040280700600c027feff9ffbfd7faffdffc01803009ffc01803006003ff7fcffa003fe7ff006014017feff5fec0080100200c0080500200401805005ffbfe7f8ff6003ff80300e00c03807005ffbfe7fcff9ff3ff80300a003fe7feff9ffbfe80100201402804ffe00c03803009ffbfd7fb001ffbff80100201402807005ffc00804ffdff401800ffdffc007ff00200bff805005ffc01800ff5fec007fd00200c0080300a00c0080300200402800ff9febff800ffa003fe80100201400805006003ff7fd002003ff80100e00c007fcffe00c00803006003fe800ffdff3fe7fd0020140080300a00c0080100600401800ffe0140480500200401800ffdff3fc7fcffa00400807005ffbfe7fd00600c008010060140180100200400800ffdffc017fd00600c008010020040380900a00c007ff001ff3fd7f8ffe00c02803001ffbfe8010020040080700601402803002003ff803001ffbfd7feff9ff40180300200c017feffa00402801002003fe801005febff80300a00c027ff00601402800ffdfebfe80100601c00802ffe00401803006004007feffa00401807006003fe7fcff5febff80300600c01807006003ff80500600401801002004007fcff9ffbfe80100a01401800ff9ffbff8010020140480500600c01803001ff3ff7fcffdff3fd7fcffe00c0280900a01c01800ff9febfe7feff9ffc0380900a004007feff9ffbfd7faffa004008030020140080300e003fe7faff6004017feffa00c02800ff5febff80300601c0280500e00bff7feff600401802ffdff3ff7faffdff3ff80300e003fe80300e0040180500e00bff7fcff2003fd800ffa0040280500a00402803006003ff802ffdff3fc7ff00600c0080500e003fe7fd00600bff7fd00601c0280300200401800ffdffbfe7fd002003fe80300200c0380500a00c007fcff9ff3fe800ffa004017fcff5ff4007ff00a00c0280300e00c03800ffdfebfc7ff0020040180300a014007fcff6003ff803001febff7ff00601c0480500a003ff7fcff9febff80500a01400800ffa00bff7fcff9ff3fd7fd00a01c03804ffe00c007ff0060140080301201402802ffdfec007fcff9ff3ff7fd00200c0280500a00bff80500600c00800ff9ffc0180300a003ff7fcff5fe3fd7ff00601404803001ffc01800ffe003fd800ff9ffc0180300a014017fd00a00c02802ffdfec007fcffa00c0480900600c00801006003fd7fcffdfec007fcffa004027ff005ffc018050020140080500600bfe7feffe014017fcffdff3fe7fd001ffc0080300600c027feffa00401800ff9ffc00804ffe00c02802ffe00bff80300a003fe803005ff3fd7f8ffe00c037ff00a01c00800ffe0140180900e00c007faff1fd3fd7feffe01c0280700a01c00800ffdff3fe7faffe003fe80100601bff802ff5ffc01807001fe3ff7fb001ffc0180700a023ff802ffe00c01800ff6003fe7f6ffa0040380b00a00401802ff9ffc0180100600402800ffdffc017feff1ff3fe802ffe0040080500a004027fd005ffbff802ffdffbff8050060140280500a004007faff9fdbfd7fcff5ffc0080300a024017ff00a024007fcffdff3fe801001febfe801009ffbff7feffdffbff7fcffa00c0280700a01402803006014007fcfedff3fd7ff001ffbff7ff00a01c01801005ff3fe7feff9febfe8030120240680500200bfe7fcffe003fd7fcffe0040380500200c00800ff9ffbff800ff9ff3fb7f8ffa0040280701201c017ff005ff4017fcffe01c05802ff5fd3fc7fcffa0040280901201c04809005ff3fd7feff5fe3fe803001ffc0180900dffc007faffe0040080500e014007feff1fe3fa7fb00601c0280900e013fe7faff6003fd7fd001ff3ff80300601402802ff9ffc027faffdfe3ff80100601404804ff5ffc017feff1ff401809009ffbff80300dffbfe80100e024027ff005ffc017faff5fdbff80700a024007ff00600403805009ff3fc7f6ff1febfe802ffe00c0280500202403807005ffbfe7faff9ffc017ff001febfd7ff002013ff7fcffe00bfe7ff00a01c04801006024027fefedfe3ff803009ff40180900e00bff7fd002003fc7fcffa0140380301200c047feff5febfe803006014017feffdff3fd7f70020140280100e0340480500200c00804ffdff3fd801001ff3fc80100600401803012024017faff5ff3ff7fd002014007fd006004017feffdffc007faff5ffc02808ffdfdbfc7ff001ff400803012014027ff00e02405804ff9fdbfb7f6ff9febff80100e00c0280100202400800ffdfebfc800ff6004027ff00601402800ffdffbfc800fedfe3fe8030160340580700e024007fcff1fdc00804ffdfe40080100a02405805005ff3fe7fcff5ffc00804ff9febff80100e02c017fd00201401800ff1fec02801009ff4007ff009ffc0080901200bff80500600bfe7f4fe1febff7ff0020140680d01a003fd802ffe00403800ffdfe3fa7f9005ffbfe80100a01c037fd00602403802ffdff402802ff9febff7fb002013ff802ffa003fd800ffe003fe7fd00e02c0180100e03404802ff5fe3fd7f6ffe00403802ff9fd3ff7fd00600c00802ff1ffc0080701602c04802ff9fdbfd7f6ff6003ff7faffdff3fe801006024037fcffa00c0480b00e003ff7faffa00bff80500e01c03804ff5ffc017faffdfe3fd7fb00201c00806ff5fe3fc7f8ff60040280300e00c0180500e02c0080100e00bfc7fafe9fd3fc7fd00201c04806ff5ffbfd7fd0020140380501201bfe7f8ff5ffc0380901e02402804ffa01c017fd005ff3fe800ff9fd40180100600c05809005ff3fe7f8ff5fd3fa80100e013fd7fd001fec0180500dffc0280300dffbff7faffa004007fb001ff402808ffe014027ff002024007feff9fcbfe80501602401807001ffbfd7fb00a003fe7ff012013ff7feff5fe3fa7ff00e034057fcffdffbff7ff005fe3fe802fee0040280301602404806ffdfd3ff7f6ff20140680f01201c007feff9fdc00807001ffbfc7f8ffa01bff7fcffe00c01805009ffbfe7f6fe9ff3ff80300e01c0180b00dfebfb7fd00201c05800ff5ffc01801001fd3fd805002003fc80300a014017ff00dffbfd7fb006003ff804ffa01c0380500600c0180700200bfe7f8ff5fd40180b02a02c007feff1ff3fa7fd00e024027f8fe5fd4007fcff6013fe7fd00602408811022014017f8fe5ffbfd7fb001febfd80100e01c02807001ff4027faff600c04800fedfc3fe80501e00405804ff9ff3ff7fcfee0040480d009ffbfc7fd001ff3fb802ff200c06801005febfb7f2ffe0040581301e00bff80b00dffbfa7faffa02c007feffdfec037feffdfdbfa7ff002013fe800ff601c03801019ffbfe808ffdfdbfc80300202c037ff001ff40180d01e01bfe7f2fd9fd4007ff00e013fd7f0ff200c0480900dffc04810ffdfcbfd80701605404806ffe023fe7f8fe5fdc03807001fdbff7fefe9ff402802ffa00c04804ffdfebf97f900a02c0380500e013fd807009fe3fb7ff01200bfc7ecff600c007ff01203c0280500dffbfc805002034037fcfddf9bfa80100a00402800fe9fec0180902201bfb7f700601c047fb006004047fb009ffc00801009febf77f6ffa0140280701a00c01800fedffbff806ffdfdbf77f2fedff4028050160440580b01201bfb7f8ff601bfd7f6ff9ffc027ff0120240980901201bfe7f6ffdfebfb800fe5fc3ff80b01a0440781100e013ff7f6fe9fd3f67f100602c0680cffdfdbff80f022054047fafe5fd3f57f9005febfe7f8ffdfcbfa7f2ffa01c0580501203c0581500600c0080affdfdbf97fefe9fe40080b009fd3fd80101e02409806ffe033fe7feff5ff3fd7f2ffdffbf87f8ff9fdbff80701dfec0180d01600c0180cffe02c037f6fddfdbff806ff60140480500e01c05802fedfebff7faff200c0380502205c037fafe9fabf57faff200402808ffdfe40080cffe0140480101201bfb7f0fe9ffbf97ff01a0540a811005fdc017f500600406801009ff3f77ecfd9fd3ff80501dfebfd80501600c06804ff1fec01809001ffbfd803009fc3f77e8fedffc0080701e01c0780301202401804fe5fc3f97ff00a03bff80100601c0380f021ffbfe7fafd9fcc00800ffa02c0b81f032034027f8ff9fcbf77e8fc5fb40180f0220840c80700201bfd7f7005fcbf97f4fddfdc00815016064017f0ff6023fd7eefc1fcc0280f02e03c09805019fdbf97e4fd9ffbfe80d021ffc027fb015ffbfe806ffdff3fc7eefd1ffc07813015ffc0280301e0240a7fefedf9bf8802fe1ff40680701e04c047f7012004027faff202407806ff1fd3fa7eb001ff40280702a01bf97ff01a00bf77e4ff5ff3fd80101e08c0981502600c00809001ff3fb7eefd1ff3f87eaffe01c0b81b005fb3fa7eafe1febfd803021ffc067fcfd9ffbf88030120240881703600bfc7f6fc9fa3f87f0fde00c0881d01e00c007fd001fe3f67f4fddfcbff8050120340b81501a07c0d806fedfe4007fefd5f6bf47f2fea01404813021fe4047f50120440680efea0241081500204c037f2fd1f73f781104605c067f8ff1fdbf47e900604c047eefcdfb3f97faff5ff403808ff9ff3fb80b02a04c05806fe601bfe81701a03bfd7ef001fa3ff80902200bfc80cfe9fdbf57eb00e06c0480103e07c0b810ff9fa3f07ecfc9fa3f4804fe9ffc057fafe9ff40a81f0020540d82b01dff3fa7e0fc9fbc0280703607c0680902200bfe7eefadfcbf97d8fd5fdbf87f2ffe01c017e4ff20140a822ffa024087f8ff20040b81d05603400808fda02c02804fd1f9bf680700205405825021fe3fa7fcfedfb3ff7fafd9f7c0282705e05bfc7daff1f93f57f2fbdfcc0580500e01bf57ed0020140981901a0740480aff1fdbf17e0fde0040a82302e0541081f015f93f67e101600c077ff046003f87d4ff200bff7eaffa0040e7f900a06bf77eafb5ff3f7804fea04c0e807031fa403813011fbc027fafb9ffc0a806ff9f33f080500dfac0382104200c0e7fcfd1fbc0d829059fe3e7801009fec117f6fbdfec0780302a003ea7d300205c1c8050220bc1380cff1f43e17f300e01bf07eb00e0a402805012023f57cef85f54058310b20ec1382700e033f07b4fbdecbea803061fabf7812ff602bef7e101e0840c7eaf79f7bf880d02e09c1d81cfca02bfe7c8fca0741a861029f5bf8821009eebd27cefe602c127d8fd203c0c80f041fcc0081afbdfb40e83f011fe3fd7f0ff604bf27e904206420830fedf7be978cfa204c1c84b035f73f87dd04e0c409818fadde3c97d4f8dffc0181b06216c328490861043f836fe9f53e883f0b611c1d833015fb3e1796ed9f63d37c2f4a0342a86b0aa09c0d810fa5f43d57cef1e01bf17fb08604be1824fc1f43ce7f70420ec367d4f19fabf6812fa2064107eaf1e004378b719a0b4117b3029fc40d8030b203bc4732eadd7bd7802f720d3f578d01a164358631b649c247d6e9a04bb275b026043a97e4eea01c5f7d6f6e214a5881151f3bdc6fecd1d94228a70d1dfc1f92502a2c3b88bd1be323fc9a31ddee399678e4dff3d070ec71e94568c90520442a98f3ae9cc5987d0c6dbf5acf36667046484502200c0080100200400
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def residualSuffix : Nat := 0x16a594555669545555556a5515555555555655555555594555555545655545555545659555515555556555555415555545955416555555559555155655555455569550156a54555955551555515595555555a451555455555455455555551655419645559156595595555599555555555554599955559551564515965551559445695115695515555151555449555555515554555555555555555959555555555559545151155595151595556555155155555554155545959511569554559511565555554159695155556554455a45049555555554551555565555555555055a91015956515595555555555505165595555594456911065555519955169555556595556955456551455564054555691545565445a5515545556651055995556555555559555555501555145655515555555594551555555645155556594455a5554915519554155555559941529555155555506595552555855555956465550555519545555515555555515155545559055a544555655155591555555550555a055591555505559515555255555565194541a551555515554155554955555561155555944555565541956514155541565441665541555555541559405655595595954556550556a1545555545595545555554555555455155645555155455515559555515555555555065554555555555554555691552595456594555555551455565550555555155655595555155541565445655555425594554515915555446556556456565554555655556551595446515559511515954556655454595655545595555545555555a454551555456595550599651555555a5544551165a54166555564555515155555551625554556505555415565105559055554415a54555555455655516594055555515555555555555555955055a5554595541556955515595555855565116a954555565055655955459564165555a554156a9544555564595945558555555559545599255545959416555055a95555595541955555615455555555599455590595a515559565045aa5415994562554455655145559665555556555555505565555515169a5510555551556a4015a5595405a9514250555454655505515456556465465a5055a55555555515559559155595555545569554156651045a5505965065495951555955655155511a9555595445656555555555594155a555595056a550155555656554155691555555540169545151556554556655555555595155a54566554555944156a5115595555555551554555541966155551555565a50569a5550556a45155195645545555055590555555551555555a51555546a5445565595951156a5516a54465565940556959555159a54155a515595555555555555556551455555515554165555595151a55455555554565545555159655654155a564155556555955555555565954655506691046a564550555a5115a5511559955555451515568015aa50055956555495a5651565551655515a54019554555a55119555655005a955515559155141a9555254545659544159a50505965058551659545565155595155555954565959454595651556954655545515516595551555556945565555555591696951115595996551155691556950559419694016955565550555955455565154599551559459651555655946955155599956505595556a94545515955469420550a6654565155555a9005665155695945415665555950955659595165550566555590155951569501559545694055956954056595551555555a55416a5416a5545845456665454552555555516565555659555554169a501569441669445694141a9500155a1559944515595455595265545515550556955015555954169501555955559551159495551559555555565855555555555555115a44545555506a55165045aa544556a4501595551956451455550556554594695642419455551665405a5501565555545155595945955545156655555555a55519544545594151555550656515455a95416965454555a94055954955a54159655155695506599095555554159554555699555115655558055594461515515559555595515a55159559a554559515554255555564555690555555555505155945955556a5505955615559455650059a1015aa550015a90555459a50155655955514555a56545151959a55115664554a555555965415555955555555555694455551695441a551695559516269445555165585955655556551455a505555594541515655545569590156905569145595055a4651516555595151556959505655595515a5541556650146a50105545a51516955416564445a650159a44545665515a9940506a65445956555041556995415455956519194145556a554115a595555116a540596421469510664559969550555a5550159655195541516950556514156955405a5555554554459a64045a9655594455a565590155659545569555156994551659559155541559406059550655555654441aa150164515554555555565450556550554556106595066590456a55550555565554555545a915155599555545655505559a5015954555a5455515469455661016945069155555995511545a56555455650556905565445651555405a95545455165555a955518555651405a95406455555559005450165515554555955965401556590146a491556a55059169550645955455565195505559556985955116954055155651195555459555199995415505a6a50516694459664114645a9510566a544556515455969465516554056695059495665045a95155545954155a96555155156a95504166645155654559515154551a6550155a54055555954455655a6445555155655944569115a4156

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerError (n : Nat) : Int :=
  if n = 0 ∨ 18420  <  n then 0
  else if n  ≤  10041 then
    Int.ofNat ((residualPrefix >>> ((n - 1) * 11)) &&& 2047) - 1024
  else Int.ofNat ((residualSuffix >>> ((n - 10042) * 2)) &&& 3) - 1

/- Materialized interface for native audits; certificate decoders can use
`centerError` directly to avoid constructing the entire array. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerResiduals : Array Int := Array.ofFn (fun i : Fin 18420 => centerError (i.val + 1))

/- (run length, numerator of radius multiplier with denominator 32). -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusRuns : List (Nat × Nat) := [
(1,1024),(1,512),(1,304),(1,256),(1,232),(1,216),(1,200),(1,184),(2,176),(1,168),(2,160),(2,152),(3,144),(3,136),(5,128),(8,120),(10,112),(16,104),(2,96),(3,95),(3,94),(3,93),(3,92),(4,91),(4,90),(3,89),(5,88),(4,87),(5,86),(5,85),(6,84),(6,83),(7,82),(7,81),(7,80),(9,79),(8,78),(10,77),(11,76),(11,75),(13,74),(14,73),(15,72),(16,71),(18,70),(21,69),(22,68),(24,67),(28,66),(30,65),(34,64),(38,63),(42,62),(48,61),(54,60),(61,59),(70,58),(79,57),(90,56),(104,55),(120,54),(139,53),(161,52),(189,51),(222,50),(262,49),(311,48),(371,47),(446,46),(541,45),(658,44),(809,43),(1003,42),(1253,41),(1582,40),(2017,39),(2603,38),(3401,37),(1325,36)
]

/- Reconstructs every original radius, including the initial value 2^46. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusArray : Array Int := Id.run do
  let mut current : Nat := 1 <<< 46
  let mut values : Array Int := #[Int.ofNat current]
  for (count, multiplier) in radiusRuns do
    for _ in [:count] do
      current := (multiplier * current + 31) / 32
      values := values.push (Int.ofNat current)
  return values

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radius (n : Nat) : Int := radiusArray[n]?.getD 0

/- Formula interfaces avoid materializing the full array during kernel checks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelValue (n : Nat) : Int :=
  let common := scaleNat * 9^n
  if n = 0 then 0
  else if n  <  9 then Int.ofNat (common * n / n.factorial)
  else -(Int.ofNat (common * n * 60293 / (n.factorial * 125000)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markValue (n : Nat) : Int :=
  if 9  ≤  n then Int.ofNat (scaleNat * 9^n / n.factorial) else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelBlock (b : Nat) : List Int :=
  (List.range 64).map fun i => kernelValue (b*64+i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markBlock (b : Nat) : List Int :=
  (List.range 64).map fun i => markValue (b*64+i)

/- Cached powers and factorials generate truncated integer input kernels.
The signed kernel is rounded toward zero; the marking kernel is nonnegative. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inputArray : Array (Int × Int) := Id.run do
  let mut power : Nat := 1
  let mut factorial : Nat := 1
  let mut values : Array (Int × Int) := #[]
  for n in [:inputCount] do
    let common := scaleNat * power
    let k : Int :=
      if n = 0 then 0
      else if n  <  9 then Int.ofNat (common * n / factorial)
      else -(Int.ofNat (common * n * 60293 / (factorial * 125000)))
    let u : Int := if 9  ≤  n then Int.ofNat (common / factorial) else 0
    values := values.push (k, u)
    power := power * 9
    factorial := factorial * (n + 1)
  return values

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelArray : Array Int := inputArray.map Prod.fst
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markArray : Array Int := inputArray.map Prod.snd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernel (n : Nat) : Int := kernelArray[n]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def mark (n : Nat) : Int := markArray[n]?.getD 0

/- List block interfaces used by the original packet checks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelList : List Int := kernelArray.toList
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markList : List Int := markArray.toList
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusList : List Int := radiusArray.toList
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelTape (b : Nat) : List Int := (kernelList.drop (b * 64)).take 64
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def markTape (b : Nat) : List Int := (markList.drop (b * 64)).take 64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusTape (b : Nat) : List Int :=
  ((radiusList ++ List.replicate 11 0).drop (b * 64)).take 64

end MathLab.PhaseTen.Compressed


/- Source module: CompactDecoder -/

/-!
Pure terminating CDQ reconstruction of the compact center certificate.
The data come from Chengyi Fang's MIT-licensed row18420 certificate; the
copyright notice and license are retained in CompactData and EXTERNAL-LICENSE.
This decoder is a computational proposal. The final finite certificate checks
must validate its output before any mathematical conclusion uses that output.
-/

namespace MathLab.PhaseTen.Compressed.Decoder

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def laneBits : Nat := 15104
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def baseNat : Nat := 1 <<< laneBits
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def halfNat : Nat := 1 <<< (laneBits - 1)

/- Low coefficient first; signed polynomial evaluation at the radix. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packLeaf (xs : Array Int) (start len : Nat) : Int := Id.run do
  let mut v : Int := 0
  for i in [:len] do
    v := (v <<< laneBits) + xs[start + len - 1 - i]?.getD 0
  return v

/- Balanced packing avoids repeatedly copying a growing huge integer. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack : Nat → Array Int → Nat → Nat → Int
  | 0, xs, start, len => packLeaf xs start len
  | fuel + 1, xs, start, len =>
    if len  ≤  24 then packLeaf xs start len
    else
      let left := len / 2
      pack fuel xs start left +
        (pack fuel xs (start + left) (len - left) <<< (laneBits * left))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bias (len : Nat) : Int :=
  Int.ofNat ((((1 <<< (laneBits * len)) - 1) / (baseNat - 1)) * halfNat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpackLeaf (v : Nat) (start len : Nat) (out : Array Int) : Array Int := Id.run do
  let mut q := v
  let mut out := out
  for i in [:len] do
    out := out.set! (start + i) (Int.ofNat (q % baseNat) - Int.ofNat halfNat)
    q := q >>> laneBits
  return out

/- Balanced extraction only cuts each packed integer at logarithmic depth. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpack : Nat → Nat → Nat → Nat → Array Int → Array Int
  | 0, v, start, len, out => unpackLeaf v start len out
  | fuel + 1, v, start, len, out =>
    if len  ≤  24 then unpackLeaf v start len out
    else
      let left := len / 2
      let bits := laneBits * left
      let low := v % (1 <<< bits)
      let high := v >>> bits
      let out := unpack fuel low start left out
      unpack fuel high (start + left) (len - left) out

/- Signed packed convolution. Width validity is checked by the consuming
certificate; using `.toNat` here does not assert a positivity theorem. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def convolution (a b : Array Int) : Array Int :=
  if a.isEmpty || b.isEmpty then #[]
  else
    let count := a.size + b.size - 1
    let v := pack 17 a 0 a.size * pack 17 b 0 b.size + bias count
    unpack 17 v.toNat 0 count (Array.replicate count 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure State where
  values : Array Int
  accum : Array Int

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaf (kernel : Array Int) (errors : Nat → Int) (scale : Int) (lo hi : Nat) (s : State) : State :=
  Id.run do
    let mut values := s.values
    let mut accum := s.accum
    for i in [lo:hi] do
      if i ≠ 0 then
        values := values.set! i
          (accum[i]?.getD 0 / (scale * Int.ofNat i) + errors i)
      let value := values[i]?.getD 0
      for j in [i+1:min hi (i + kernel.size)] do
        accum := accum.set! j
          (accum[j]?.getD 0 + kernel[j-i]?.getD 0 * value)
    return ⟨values, accum⟩

/- Fuel bounds recursion; exhaustion uses the exact sequential leaf update. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def solve : Nat → Array Int → (Nat → Int) → Int → Nat → Nat → State → State
  | 0, kernel, errors, scale, lo, hi, s => leaf kernel errors scale lo hi s
  | fuel + 1, kernel, errors, scale, lo, hi, s =>
    if hi - lo  ≤  24 then leaf kernel errors scale lo hi s
    else Id.run do
      let mid := (lo + hi) / 2
      let s := solve fuel kernel errors scale lo mid s
      let start := max lo (mid + 1 - kernel.size)
      let stop := min hi (mid + kernel.size - 1)
      let product := convolution (s.values.extract start mid)
        (kernel.extract 0 (min kernel.size (stop - start)))
      let mut accum := s.accum
      for i in [mid:stop] do
        accum := accum.set! i (accum[i]?.getD 0 + product[i-start]?.getD 0)
      return solve fuel kernel errors scale mid hi ⟨s.values, accum⟩

/- Prefix of the signed input kernel, avoiding unused input generation in
small kernel audits. The arithmetic is identical to CompactData.inputArray. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelPrefix (count : Nat) : Array Int := Id.run do
  let mut power : Nat := 1
  let mut factorial : Nat := 1
  let mut values : Array Int := #[]
  for n in [:count] do
    let common := scaleNat * power
    let k : Int :=
      if n = 0 then 0
      else if n  <  9 then Int.ofNat (common * n / factorial)
      else -(Int.ofNat (common * n * 60293 / (factorial * 125000)))
    values := values.push k
    power := power * 9
    factorial := factorial * (n + 1)
  return values

/- Reconstruct rows 0 through n, using the published small residuals. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def decode (n : Nat) : Array Int :=
  let kernel := kernelPrefix (min 1335 (n + 1))
  let initial : State :=
    ⟨(Array.replicate (n + 1) 0).set! 0 initialCenter, Array.replicate (n + 1) 0⟩
  (solve 17 kernel centerError (Int.ofNat scaleNat) 0 (n + 1) initial).values

/- Independent direct convolution recurrence for small audit cases. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def sequential (n : Nat) : Array Int := Id.run do
  let kernel := kernelPrefix (min 1335 (n + 1))
  let mut values : Array Int := #[initialCenter]
  for i in [1:n+1] do
    let mut total : Int := 0
    for h in [1:min (i+1) kernel.size] do
      total := total + kernel[h]?.getD 0 * values[i-h]?.getD 0
    values := values.push
      (total / (Int.ofNat scaleNat * Int.ofNat i) + centerError i)
  return values

end MathLab.PhaseTen.Compressed.Decoder


/- Source module: CompactCertificate -/

/-!
Executable certificate assembled from the compressed version of Chengyi
Fang's MIT-licensed row18420 data. This module only defines checks; acceptance
is established separately by kernel reduction and generic soundness lemmas.
-/

namespace MathLab.PhaseTen.Compressed.Certificate
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def block (a : Array Int) (b : Nat) : List Int :=
  (List.range 64).map fun j => a[b*64+j]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packet (p r : Array Int) (b : Nat) : Packet :=
  ⟨block p b, block r b⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blocks (a : Array Int) (n : Nat) : Array (List Int) :=
  (List.range n).toArray.map (block a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packets (p r : Array Int) : Array Packet :=
  (List.range 288).toArray.map (packet p r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def listAt (a : Array (List Int)) (b : Nat) : List Int := a[b]?.getD []
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packetAt (a : Array Packet) (b : Nat) : Packet :=
  a[b]?.getD ⟨[], []⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def intAt (a : Array Int) (b : Nat) : Int := a[b]?.getD 0

/- Cached encodings are ordinary values, checked against their source tapes
by the generic equality below. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowChecks (ps : Array Packet) (ks : Array (List Int)) : Bool :=
  let k := ks.map encode
  let a := ks.map fun xs => encode (xs.map fun x => Int.ofNat x.natAbs)
  let p := ps.map fun x => encode x.center
  let r := ps.map fun x => encode x.radius
  (List.range 288).all fun b =>
    checkBlock b (packetAt ps b)
      (familyDiagonal b (intAt k) (intAt p))
      (previousDiagonal b (intAt k) (intAt p))
      (familyDiagonal b (intAt a) (intAt r))
      (previousDiagonal b (intAt a) (intAt r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inputChecks (ks us : Array (List Int)) : Bool :=
  (List.range 23).all fun b => Input.good (b*64) (listAt ks b) (listAt us b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def squareChecks (ss us : Array (List Int)) : Bool :=
  let u := us.map encodePositive
  (List.range 46).all fun b => squareBlock (listAt ss b)
    (squareDiagonal b (intAt u)) (previousSquare b (intAt u))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def endCenters (ps : Array Packet) (b : Nat) : List Int :=
  backwards (packetAt ps (287-b)) (packetAt ps (286-b))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def endpoints (ps : Array Packet) (us ss : Array (List Int)) : Int × Int × Int :=
  ((packetAt ps 287).center[52]?.getD 0,
   sumTerms (fun b => dot (listAt us b) (endCenters ps b)) 23,
   sumTerms (fun b => dot (listAt ss b) (endCenters ps b)) 46)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Data where
  ps : Array Packet
  ks : Array (List Int)
  us : Array (List Int)
  ss : Array (List Int)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checks (d : Data) : Bool :=
  let e := endpoints d.ps d.us d.ss
  rowChecks d.ps d.ks && inputChecks d.ks d.us && squareChecks d.ss d.us &&
    ((listAt d.ks 0)[0]?.getD 0 == 0) &&
    ((packetAt d.ps 0).center[0]?.getD 0 == initialCenter) &&
    terminal e.1 e.2.1 e.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positivePackLeaf (a : Array Int) (start len : Nat) : Int := Id.run do
  let mut v : Int := 0
  for i in [:len] do
    v := (v <<< positiveRadixWidth) + a[start + len - 1 - i]?.getD 0
  return v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positivePack : Nat → Array Int → Nat → Nat → Int
  | 0, a, start, len => positivePackLeaf a start len
  | fuel+1, a, start, len =>
    if len  ≤  24 then positivePackLeaf a start len
    else
      let left := len / 2
      positivePack fuel a start left +
        (positivePack fuel a (start+left) (len-left) <<< (positiveRadixWidth*left))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveUnpackLeaf (v : Nat) (start len : Nat) (out : Array Int) : Array Int := Id.run do
  let mut q := v
  let mut out := out
  for i in [:len] do
    out := out.set! (start+i) (Int.ofNat (q % (1 <<< positiveRadixWidth)))
    q := q >>> positiveRadixWidth
  return out

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveUnpack : Nat → Nat → Nat → Nat → Array Int → Array Int
  | 0, v, start, len, out => positiveUnpackLeaf v start len out
  | fuel+1, v, start, len, out =>
    if len  ≤  24 then positiveUnpackLeaf v start len out
    else
      let left := len / 2
      let bits := positiveRadixWidth*left
      let out := positiveUnpack fuel (v % (1 <<< bits)) start left out
      positiveUnpack fuel (v >>> bits) (start+left) (len-left) out

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveSquare (u : Array Int) : Array Int :=
  let count := u.size*2-1
  let packed := positivePack 17 u 0 u.size
  positiveUnpack 17 (packed*packed).toNat 0 count (Array.replicate count 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def data : Data :=
  let p := Decoder.decode 18420
  let u := markArray
  let ss := positiveSquare u
  ⟨packets p radiusArray, blocks kernelArray 23, blocks u 23, blocks ss 46⟩

end MathLab.PhaseTen.Compressed.Certificate


/- Source module: CompactCertificateSound -/

namespace MathLab.PhaseTen.Compressed.Certificate
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cached_list (a : Array (List Int)) (f : List Int → Int) (h : f [] = 0) :
    intAt (a.map f) = fun b => f (listAt a b) := by
  funext b
  simp only [intAt, listAt, Array.getElem?_map]
  cases a[b]? <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cached_packet (a : Array Packet) (f : Packet → Int)
    (h : f ⟨[], []⟩ = 0) :
    intAt (a.map f) = fun b => f (packetAt a b) := by
  funext b
  simp only [intAt, packetAt, Array.getElem?_map]
  cases a[b]? <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rowChecks_eq (ps : Array Packet) (ks : Array (List Int)) :
    rowChecks ps ks = (List.range 288).all
      (fun b => acceptedAt b (packetAt ps) (listAt ks)) := by
  unfold rowChecks
  dsimp only
  rw [cached_list ks encode (by rfl),
    cached_list ks (fun xs => encode (xs.map fun x => Int.ofNat x.natAbs)) (by rfl),
    cached_packet ps (fun x => encode x.center) (by rfl),
    cached_packet ps (fun x => encode x.radius) (by rfl)]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rows_of_checks (ps : Array Packet) (ks : Array (List Int))
    (h : rowChecks ps ks = true) :
    ∀ b, b  <  288 → acceptedAt b (packetAt ps) (listAt ks) = true := by
  rw [rowChecks_eq, List.all_eq_true] at h
  exact fun b hb => h b (List.mem_range.mpr hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inputs_of_checks (ks us : Array (List Int))
    (h : inputChecks ks us = true) :
    ∀ b, b  <  23 → Input.good (b*64) (listAt ks b) (listAt us b) = true := by
  simp only [inputChecks, List.all_eq_true] at h
  exact fun b hb => h b (List.mem_range.mpr hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem squareChecks_eq (ss us : Array (List Int)) :
    squareChecks ss us = (List.range 46).all
      (fun b => checkedSquare b (listAt ss) (listAt us)) := by
  unfold squareChecks
  dsimp only
  rw [cached_list us encodePositive (by rfl)]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem squares_of_checks (ss us : Array (List Int))
    (h : squareChecks ss us = true) :
    ∀ b, b  <  46 → checkedSquare b (listAt ss) (listAt us) = true := by
  rw [squareChecks_eq, List.all_eq_true] at h
  exact fun b hb => h b (List.mem_range.mpr hb)

end MathLab.PhaseTen.Compressed.Certificate


/- Source module: DigitSound -/

namespace MathLab.PhaseTen.Digits
open MathLab.PhaseNine.Packed MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def signed (w : ℕ) (xs : List ℤ) : ℤ :=
  xs.foldr (fun z acc => (2^w : ℤ)*acc+z) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def constantWord (w n bias : ℕ) : ℕ :=
  pack w (List.replicate n ()) (fun _ => bias)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem constant_pack (w bias : ℕ) {α : Type*} (xs : List α) :
    pack w xs (fun _ => bias) = constantWord w xs.length bias := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 2^w * pack w xs (fun _ => bias) + bias =
      2^w * constantWord w xs.length bias + bias
    rw [ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pad_signed (w bias : ℕ) (xs : List ℤ)
    (guard : ∀ z ∈ xs, 0  ≤  z+(bias : ℤ)) :
    ((pack w xs (fun z => (z+(bias : ℤ)).toNat) : ℕ) : ℤ) =
      signed w xs + (pack w xs (fun _ => bias) : ℕ) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have hz := Int.toNat_of_nonneg (guard z (List.mem_cons_self ..))
    have ht := ih (fun x hx => guard x (List.mem_cons_of_mem _ hx))
    simp only [pack,List.foldr_cons,signed,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at *
    rw [ht,hz]
    ring

/- A mask whose selected digit is at least the bias forces the signed
coefficient at that index to be nonnegative. All digits are carry free. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem selected_nonneg (w bias mask : ℕ) (xs : List ℤ)
    (guard : ∀ z ∈ xs, 0  ≤  z+(bias : ℤ) ∧ (z+(bias : ℤ)).toNat  <  2^w)
    (i : Fin xs.length) (selected : bias  ≤  digit w i mask)
    (test : (signed w xs + (constantWord w xs.length bias : ℕ)).toNat &&& mask = mask) :
    0  ≤  xs.get i := by
  have h := pad_signed w bias xs (fun z hz => (guard z hz).1)
  rw [constant_pack w bias xs] at h
  rw [← h, Int.toNat_natCast] at test
  have eq := congrArg (digit w i) test
  rw [digit_and, digit_pack w xs _ (fun z hz => (guard z hz).2) i] at eq
  have bound : bias  ≤  (xs.get i+(bias:ℤ)).toNat := calc
    bias  ≤  digit w i mask := selected
    _ = (xs.get i+(bias:ℤ)).toNat &&& digit w i mask := eq.symm
    _  ≤  _ := Nat.and_le_left
  have hz := (guard (xs.get i) (List.get_mem xs i)).1
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def half : ℕ := 1 <<< (width-1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maskWord (start count : ℕ) := bits count <<< (width*(length+start))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem padding192 : constantWord width (3*length) half = bits (3*length) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def maskOK (start count : ℕ) :=
  (List.range count).all (fun j => decide (half  ≤  digit width (length+start+j) (maskWord start count)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem actual_masks : maskOK 0 64 = true ∧ maskOK 1 63 = true ∧ maskOK 0 53 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem middle_sound (value : ℤ) (xs : List ℤ) (start count j : ℕ)
    (size : xs.length = 3*length) (repr : value = signed width xs)
    (guard : ∀ z ∈ xs, 0  ≤  z+(half : ℤ) ∧ (z+(half : ℤ)).toNat  <  2^width)
    (kind : (start=0 ∧ count=64) ∨ (start=1 ∧ count=63) ∨ (start=0 ∧ count=53))
    (hj : j  <  count) (hi : length+start+j  <  xs.length)
    (test : middleNonneg value start count = true) :
    0  ≤  xs.get ⟨length+start+j,hi⟩ := by
  have ok : maskOK start count = true := by
    rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact actual_masks.1
    · exact actual_masks.2.1
    · exact actual_masks.2.2
  have sel := (List.all_eq_true.mp ok) j (List.mem_range.mpr hj)
  apply selected_nonneg width half (maskWord start count) xs guard ⟨_,hi⟩ (of_decide_eq_true sel)
  rw [size,padding192,← repr]
  simpa [middleNonneg,maskWord] using test

end MathLab.PhaseTen.Digits


/- Source module: PolynomialMasks -/

namespace MathLab.PhaseTen.BlockConvolution
open Polynomial MathLab.PhaseTen.Packets MathLab.PhaseTen.Digits

/- An accepted central bit is a nonnegative coefficient of an actual
polynomial after checking its support and the common signed digit bound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem middle_polynomial (P : Polynomial ℤ) (start count j : ℕ)
    (support : ∀ i, 3*length  ≤  i → P.coeff i=0)
    (guard : ∀ i  <  3*length, 0  ≤  P.coeff i+(half:ℤ) ∧
      (P.coeff i+(half:ℤ)).toNat  <  2^width)
    (kind : (start=0 ∧ count=64) ∨ (start=1 ∧ count=63) ∨ (start=0 ∧ count=53))
    (hj : j < count) (ht : length+start+j  <  3*length)
    (test : middleNonneg (P.eval radix) start count = true) :
    0  ≤  P.coeff (length+start+j) := by
  let xs := coefficients P (3*length)
  have size : xs.length = 3*length := coefficients_length _ _
  have at_index (i : Fin xs.length) : xs.get i = P.coeff i := by
    have hi : i.val  <  3*length := size ▸ i.isLt
    have h := coefficients_entry P (3*length) i
    rw [if_pos hi] at h
    change xs[i.val]?.getD 0 = _ at h
    rw [List.getElem?_eq_getElem i.isLt] at h
    exact h
  have accept := middle_sound (P.eval radix) xs start count j size
    (eval_eq_signed_coefficients P _ support) (by
      intro z hz
      obtain ⟨i,hi⟩ := List.get_of_mem hz
      rw [← hi,at_index i]
      exact guard i (size ▸ i.isLt)) kind hj (size ▸ ht) test
  simpa only [at_index] using accept

/- For every block used by the actual row the only other prerequisites of
the signed digit lemma are the carry guard and the polynomial identities. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_mask_shape (b : ℕ) (hb : b < 288) :
    let first := if b=0 then 1 else 0
    let last := min length (18421-b*length)
    (first=0 ∧ last-first=64) ∨ (first=1 ∧ last-first=63) ∨
      (first=0 ∧ last-first=53) := by
  dsimp only
  change _ ∨ _ ∨ _
  unfold length
  by_cases h0 : b=0
  · subst b
    decide
  · simp only [if_neg h0]
    by_cases h : b=287
    · subst b
      decide
    · left
      rw [Nat.min_eq_left (by omega : 64  ≤  18421-b*64)]
      decide

/- True integer separation of the three block-polynomial coefficients.
The first two comparisons are signed, and the third includes radius slack. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_middle_bounds (C E L : ℤ)
    (h1 : 0  ≤  (L-1)+C) (h2 : 0  ≤  (L-1)-C) (h3 : 0  ≤  E-2*L) :
    C.natAbs  <  L.toNat ∧ 2*L  ≤  E := by
  have hL : 0 < L := by omega
  cases C <;> simp_all <;> omega

end MathLab.PhaseTen.BlockConvolution


/- Source module: PacketOnes -/

/-! A run of unit digits, first proved at symbolic width and length. -/
namespace MathLab.PhaseTen.BlockConvolution

open MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def onesPoly (L : ℕ) : Polynomial ℤ := listPoly (List.replicate L 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem onesPoly_coeff (L i : ℕ) :
    (onesPoly L).coeff i = if i < L then 1 else 0 := by
  rw [onesPoly, listPoly_coeff]
  by_cases hi : i < L
  · have h : i < (List.replicate L (1:ℤ)).length := by simpa using hi
    rw [if_pos hi, List.getElem?_eq_getElem h]
    simp
  · have h : (List.replicate L (1:ℤ)).length ≤ i := by simpa using (Nat.le_of_not_gt hi)
    rw [if_neg hi, List.getElem?_eq_none h] <;> rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def geom (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+q*geom q n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem geom_mul (q n : ℕ) (hq : 1 ≤ q) :
    (q-1)*geom q n + 1 = q^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    change (q-1)*(1+q*geom q n)+1 = q^(n+1)
    calc
      _ = ((q-1)+1)+q*((q-1)*geom q n) := by ring
      _ = q*((q-1)*geom q n + 1) := by rw [Nat.sub_add_cancel hq]; ring
      _ = q^(n+1) := by rw [ih, pow_succ, Nat.mul_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem geom_div (q n : ℕ) (hq : 1 < q) :
    (q^n-1)/(q-1) = geom q n := by
  have h := geom_mul q n (Nat.le_of_lt hq)
  rw [show q^n-1=(q-1)*geom q n by omega]
  exact Nat.mul_div_cancel_left _ (by omega)


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ones_at_nat (q n : ℕ) :
    (onesPoly n).eval (q:ℤ) = (geom q n : ℕ) := by
  rw [onesPoly, eval_listPoly]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    change 1+(q:ℤ)*(geom q n : ℕ) = ((1+q*geom q n : ℕ) : ℤ)
    simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem ones_word (w n : ℕ) (hw : 0 < w) :
    (((1 <<< (w*n))-1)/((1 <<< w)-1) : ℕ) = geom (1 <<< w) n := by
  have word : (1 <<< (w*n) : ℕ) = (1 <<< w)^n := by
    simp [Nat.shiftLeft_eq, pow_mul]
  have big : 1  <  (1 <<< w : ℕ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
    simp only [Nat.shiftLeft_eq, Nat.one_mul, pow_succ]
    have positive : 0 < (2:ℕ)^k := Nat.two_pow_pos k
    omega
  rw [word, geom_div _ _ big]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ones_at_width (w L : ℕ) (hw : 0 < w) :
    (onesPoly L).eval (Int.ofNat (1 <<< w)) =
      Int.ofNat (((1 <<< (w*L))-1)/((1 <<< w)-1)) :=
  (ones_at_nat (1 <<< w) L).trans (congrArg Int.ofNat (ones_word w L hw).symm)


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem onesPoly_eval (L : ℕ) : (onesPoly L).eval radix = ones L :=
  ones_at_width width L (by decide)


end MathLab.PhaseTen.BlockConvolution


/- Source module: LocalRowPolynomial -/

/-! Local cap and indexed-row polynomials for the three integer expressions
in checkBlock. Every coefficient and both emitted scalar encodings are explicit. -/
namespace MathLab.PhaseTen.BlockConvolution

open MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def indexedPoly (start : ℕ) (xs : List ℤ) : Polynomial ℤ :=
  listPoly ((xs.zipIdx start).map fun (z,i) => (i : ℤ)*z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedPoly_eval (start : ℕ) (xs : List ℤ) :
    (indexedPoly start xs).eval radix = indexed start xs := (encode_eq_eval _).symm


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexedPoly_coeff (start : ℕ) (xs : List ℤ) (i : ℕ) :
    (indexedPoly start xs).coeff i = ((start+i : ℕ) : ℤ)*(xs[i]?).getD 0 := by
  unfold indexedPoly
  rw [listPoly_coeff]
  induction xs generalizing start i with
  | nil => simp
  | cons z xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa [List.zipIdx_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        ih (start+1) i


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def localRow (start L : ℕ) (xs : List ℤ) (cap slope : ℤ) : Polynomial ℤ :=
  Polynomial.C cap * onesPoly L + Polynomial.C slope * indexedPoly start xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem localRow_eval_at (w : ℤ) (start L : ℕ) (xs : List ℤ) (cap slope : ℤ) :
    (localRow start L xs cap slope).eval w =
      cap*(onesPoly L).eval w + slope*(indexedPoly start xs).eval w := by
  simp only [localRow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localRow_eval (start L : ℕ) (xs : List ℤ) (cap slope : ℤ) :
    (localRow start L xs cap slope).eval radix = cap*ones L + slope*indexed start xs :=
  (localRow_eval_at radix start L xs cap slope).trans
    (congrArg₂ (fun k v : ℤ => cap*k+slope*v) (onesPoly_eval L) (indexedPoly_eval start xs))


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localRow_coeff (start L i : ℕ) (xs : List ℤ) (cap slope : ℤ) :
    (localRow start L xs cap slope).coeff i =
      cap*(if i < L then 1 else 0) + slope*((start+i : ℕ) : ℤ)*(xs[i]?).getD 0 := by
  rw [localRow, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    onesPoly_coeff, indexedPoly_coeff, mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localRow_zero (start L i : ℕ) (xs : List ℤ) (cap slope : ℤ)
    (size : xs.length ≤ L) (hi : L ≤ i) :
    (localRow start L xs cap slope).coeff i = 0 := by
  rw [localRow_coeff, if_neg (by omega), List.getElem?_eq_none (size.trans hi)]
  simp


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localRow_bound (start L i N A : ℕ) (xs : List ℤ) (cap slope : ℤ)
    (size : xs.length ≤ L) (indexBound : start+L ≤ N+1)
    (entries : ∀ z ∈ xs, z.natAbs ≤ A) :
    ((localRow start L xs cap slope).coeff i).natAbs  ≤  cap.natAbs+slope.natAbs*N*A := by
  by_cases hi : i < L
  · have hz : ((xs[i]?).getD 0).natAbs ≤ A := by
      cases eq : xs[i]? with
      | none => simp
      | some z => exact entries z (List.mem_of_getElem? eq)
    rw [localRow_coeff, if_pos hi, mul_one]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add_left
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : start+i ≤ N)) hz
  · rw [localRow_zero start L i xs cap slope size (by omega)]
    simp


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_localRow_bound (b i : ℕ) (xs : List ℤ) (cap slope : ℤ)
    (hb : b < 288) (size : xs.length ≤ 64) (entries : ∀ z ∈ xs, z.natAbs ≤ 2^7050)
    (hc : cap.natAbs ≤ 2^7736) (hs : slope.natAbs ≤ 2^7700) :
    ((localRow (b*64) 64 xs cap slope).coeff i).natAbs  ≤  2^14770 := by
  have h := localRow_bound (b*64) 64 i 18431 (2^7050) xs cap slope size (by omega) entries
  have h1 := Nat.mul_le_mul_right 18431 hs
  have h2 := Nat.mul_le_mul_right (2^7050) h1
  exact h.trans ((Nat.add_le_add hc h2).trans actual_local_limit)


end MathLab.PhaseTen.BlockConvolution


/- Source module: GlobalMaskSound -/

namespace MathLab.PhaseTen.GlobalMask
open Polynomial Finset Packets Digits BlockConvolution MathLab.PhaseNine.Packed

/- The mask tests the low `selected` lanes, while padding every coefficient
through the full polynomial support `support`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def globalNonneg (value : ℤ) (support selected : ℕ) : Bool :=
  let padded := (value + Int.ofNat (bits support)).toNat
  (padded &&& bits selected) == bits selected

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem constantWord_cast (w n bias : ℕ) :
    (constantWord w n bias : ℤ) =
      (bias:ℤ) * (onesPoly n).eval (Int.ofNat (1 <<< w)) := by
  induction n with
  | zero => simp [constantWord,pack,onesPoly,eval_listPoly]
  | succ n ih =>
    have step : (onesPoly (n+1)).eval (Int.ofNat (1 <<< w)) =
        1 + Int.ofNat (1 <<< w) * (onesPoly n).eval (Int.ofNat (1 <<< w)) := by
      simp [onesPoly,eval_listPoly,List.replicate_succ]
    rw [step]
    change ((2^w * constantWord w n bias + bias : ℕ):ℤ) = _
    push_cast
    rw [ih]
    simp only [Nat.shiftLeft_eq,Nat.one_mul,Int.ofNat_eq_natCast,Nat.cast_pow,Nat.cast_ofNat]
    ring

/- Closed geometric words equal the ordinary carry-free packed digits,
for arbitrary support length; no finite giant-mask test is needed. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem padding_eq (n : ℕ) : constantWord width n half = bits n := by
  apply Int.ofNat.inj
  change (constantWord width n half : ℤ) = (bits n : ℤ)
  rw [constantWord_cast,ones_at_width width n (by decide)]
  simp only [half,bits,Nat.shiftLeft_eq,Nat.one_mul,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem half_lt : half  <  2^width := by
  change (1 <<< (15104-1) : ℕ)  <  2^15104
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15104-1 < 15104)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bit_lane (n i : ℕ) (hi : i < n) : digit width i (bits n)=half := by
  rw [← padding_eq]
  exact digit_pack width (List.replicate n ()) (fun _ => half)
    (fun _ _ => half_lt) ⟨i,by simpa using hi⟩

/- A single accepted global packed integer establishes the sign of every
selected ordinary polynomial coefficient. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem global_polynomial (P : Polynomial ℤ) (N M i : ℕ)
    (support : ∀ j, N ≤ j → P.coeff j=0)
    (small : ∀ j < N, (P.coeff j).natAbs  <  2^(width-1))
    (hiN : i < N) (hiM : i < M)
    (test : globalNonneg (P.eval radix) N M=true) : 0 ≤ P.coeff i := by
  let xs := coefficients P N
  have size : xs.length=N := coefficients_length _ _
  have at_index (j : Fin xs.length) : xs.get j=P.coeff j := by
    have hj : j.val < N := size ▸ j.isLt
    have h := coefficients_entry P N j
    rw [if_pos hj] at h
    change xs[j.val]?.getD 0 = _ at h
    rw [List.getElem?_eq_getElem j.isLt] at h
    exact h
  have guard : ∀ z ∈ xs, 0 ≤ z+(half:ℤ) ∧ (z+(half:ℤ)).toNat < 2^width := by
    intro z hz
    obtain ⟨j,hj⟩ := List.get_of_mem hz
    rw [←hj,at_index j]
    simpa only [half,Nat.shiftLeft_eq,Nat.one_mul] using
      guard_of_natAbs_lt width (by decide) (P.coeff j) (small j (size ▸ j.isLt))
  have hi : i < xs.length := size.symm ▸ hiN
  have test' : (signed width xs + (constantWord width xs.length half : ℕ)).toNat &&& bits M = bits M := by
    rw [size,padding_eq]
    change (xs.foldr (fun z acc => (2:ℤ)^width*acc+z) 0 + (bits N:ℤ)).toNat &&& bits M = bits M
    rw [← eval_eq_signed_coefficients P N support]
    simpa only [globalNonneg,beq_iff_eq,Int.ofNat_eq_natCast] using test
  have hn := selected_nonneg width half (bits M) xs guard ⟨i,hi⟩
    (bit_lane M i hiM).ge test'
  simpa only [at_index] using hn

end MathLab.PhaseTen.GlobalMask


/- Source module: GlobalRowSound -/


namespace MathLab.PhaseTen.GlobalMask
open Polynomial Finset Packets Digits BlockConvolution MathLab.PhaseNine.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def entry (xs : List ℤ) (i : ℕ) : ℤ := xs[i]?.getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem entry_bound (xs : List ℤ) (A i : ℕ)
    (h : ∀ z ∈ xs, z.natAbs ≤ A) : (entry xs i).natAbs ≤ A := by
  unfold entry
  cases e : xs[i]? with
  | none => exact Nat.zero_le _
  | some z => exact h z (List.mem_of_getElem? e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem sum_bound (n C : ℕ) (f : ℕ → ℤ)
    (h : ∀ i, i < n → (f i).natAbs ≤ C) : (∑ i ∈ range n, f i).natAbs ≤ n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem product_coeff_bound (ks xs : List ℤ) (N A B i : ℕ)
    (hi : i < N) (hk : ∀ z ∈ ks, z.natAbs ≤ A) (hx : ∀ z ∈ xs, z.natAbs ≤ B) :
    ((listPoly ks*listPoly xs).coeff i).natAbs ≤ N*(A*B) := by
  rw [polynomial_convolution]
  unfold MathLab.PhaseTen.BlockConvolution.convolution
  have h := sum_bound (i+1) (A*B)
    (fun j => (listPoly ks).coeff j * (listPoly xs).coeff (i-j)) (by
      intro j _
      rw [Int.natAbs_mul,listPoly_coeff,listPoly_coeff]
      exact Nat.mul_le_mul (entry_bound ks A j hk) (entry_bound xs B (i-j) hx))
  exact h.trans (Nat.mul_le_mul_right _ (by omega : i+1 ≤ N))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem product_coeff_zero (ks xs : List ℤ) (i : ℕ)
    (hi : ks.length+xs.length ≤ i) : (listPoly ks*listPoly xs).coeff i=0 := by
  rw [polynomial_convolution]
  unfold MathLab.PhaseTen.BlockConvolution.convolution
  apply sum_eq_zero
  intro j hj
  dsimp only
  rw [listPoly_coeff,listPoly_coeff]
  by_cases hk : j < ks.length
  · have hx : xs.length ≤ i-j := by omega
    rw [List.getElem?_eq_none hx]
    simp
  · rw [List.getElem?_eq_none (by omega : ks.length ≤ j)]
    simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def rowPoly (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ) : ℤ[X] :=
  let direct := localRow 0 19893 xs cap slope + C correction
  if plus then direct + listPoly ks*listPoly xs else direct - listPoly ks*listPoly xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPoly_eval (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ) :
    (rowPoly plus ks xs cap slope correction).eval radix =
      if plus then cap*ones 19893+slope*indexed 0 xs+correction+encode ks*encode xs
      else cap*ones 19893+slope*indexed 0 xs+correction-encode ks*encode xs := by
  cases plus <;> simp only [rowPoly,Bool.false_eq_true,if_false,if_true,eval_add,eval_sub,eval_mul,
    eval_C,localRow_eval,← encode_eq_eval]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma rowPoly_coeff (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ)
    (i : ℕ) (hi : 0 < i) (hn : i < 19893) :
    (rowPoly plus ks xs cap slope correction).coeff i =
      if plus then cap+slope*(i:ℤ)*entry xs i+MathLab.PhaseTen.BlockConvolution.convolution (entry ks) (entry xs) i
      else cap+slope*(i:ℤ)*entry xs i-MathLab.PhaseTen.BlockConvolution.convolution (entry ks) (entry xs) i := by
  have prod : (listPoly ks*listPoly xs).coeff i = MathLab.PhaseTen.BlockConvolution.convolution (entry ks) (entry xs) i := by
    rw [polynomial_convolution]
    simp only [listPoly_coeff]
    rfl
  cases plus <;> simp only [rowPoly,Bool.false_eq_true,if_false,if_true,coeff_add,coeff_sub,
    coeff_C,localRow_coeff,if_pos hn,mul_one,Nat.zero_add,prod,
    if_neg (by omega : i≠0),add_zero] <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rowPoly_zero (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ)
    (hl : xs.length ≤ 18421) (hk : ks.length ≤ 1472) (i : ℕ) (hi : 19893 ≤ i) :
    (rowPoly plus ks xs cap slope correction).coeff i=0 := by
  have loc := localRow_zero 0 19893 i xs cap slope (by omega) hi
  have prod := product_coeff_zero ks xs i (by omega)
  cases plus <;> simp only [rowPoly,Bool.false_eq_true,if_false,if_true,coeff_add,coeff_sub,
    coeff_C,loc,prod,if_neg (by omega : i≠0),zero_add,zero_sub,neg_zero]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem global_carry_limit :
    (2:ℕ)^7736 + 2^7700*19892*2^7050 + 2^7736 + 19893*(2^7720*2^7050)  < 
      2^(width-1) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rowPoly_small (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ)
    (hl : xs.length ≤ 18421) (hk : ∀ z ∈ ks, z.natAbs ≤ 2^7720)
    (hx : ∀ z ∈ xs, z.natAbs ≤ 2^7050)
    (hc : cap.natAbs ≤ 2^7736) (hs : slope.natAbs ≤ 2^7700)
    (he : correction.natAbs ≤ 2^7736) (i : ℕ) (hi : i < 19893) :
    ((rowPoly plus ks xs cap slope correction).coeff i).natAbs  <  2^(width-1) := by
  have loc := localRow_bound 0 19893 i 19892 (2^7050) xs cap slope (by omega) (by omega) hx
  have loc' : ((localRow 0 19893 xs cap slope).coeff i).natAbs ≤ 
      2^7736+2^7700*19892*2^7050 :=
    loc.trans (Nat.add_le_add hc (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)))
  have cc : ((C correction:ℤ[X]).coeff i).natAbs ≤ 2^7736 := by
    rw [coeff_C]
    split
    · exact he
    · exact Nat.zero_le _
  have direct := (Int.natAbs_add_le ((localRow 0 19893 xs cap slope).coeff i)
      ((C correction:ℤ[X]).coeff i)).trans (Nat.add_le_add loc' cc)
  have prod := product_coeff_bound ks xs 19893 (2^7720) (2^7050) i hi hk hx
  have hsum : ∀ a b : ℤ, a.natAbs ≤ 2^7736+2^7700*19892*2^7050+2^7736 →
      b.natAbs ≤ 19893*(2^7720*2^7050) → (a+b).natAbs < 2^(width-1) := by
    intro a b ha hb
    exact ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)).trans_lt global_carry_limit
  cases plus
  · simp only [rowPoly,Bool.false_eq_true,if_false,coeff_sub,coeff_add,sub_eq_add_neg]
    exact hsum _ _ direct (by simpa only [coeff_neg,Int.natAbs_neg] using prod)
  · simp only [rowPoly,if_true,coeff_add]
    exact hsum _ _ direct prod

/- The arithmetic mask accepts every scalar residual coefficient in one
whole-row packed MathLab.PhaseTen.BlockConvolution.convolution, under the same numerical bounds as the blocks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_sign (plus : Bool) (ks xs : List ℤ) (cap slope correction : ℤ)
    (hl : xs.length ≤ 18421) (hkl : ks.length ≤ 1472)
    (hk : ∀ z ∈ ks, z.natAbs ≤ 2^7720) (hx : ∀ z ∈ xs, z.natAbs ≤ 2^7050)
    (hc : cap.natAbs ≤ 2^7736) (hs : slope.natAbs ≤ 2^7700) (he : correction.natAbs ≤ 2^7736)
    (test : globalNonneg
      (if plus then cap*ones 19893+slope*indexed 0 xs+correction+encode ks*encode xs
       else cap*ones 19893+slope*indexed 0 xs+correction-encode ks*encode xs) 19893 18421=true)
    (i : ℕ) (hi : 0 < i) (hn : i ≤ 18420) :
    0 ≤ (if plus then cap+slope*(i:ℤ)*entry xs i+MathLab.PhaseTen.BlockConvolution.convolution (entry ks) (entry xs) i
      else cap+slope*(i:ℤ)*entry xs i-MathLab.PhaseTen.BlockConvolution.convolution (entry ks) (entry xs) i) := by
  have h := global_polynomial (rowPoly plus ks xs cap slope correction) 19893 18421 i
    (rowPoly_zero plus ks xs cap slope correction hl hkl)
    (rowPoly_small plus ks xs cap slope correction hl hk hx hc hs he)
    (by omega) (by omega) (by rwa [rowPoly_eval])
  rwa [rowPoly_coeff plus ks xs cap slope correction i hi (by omega)] at h

end MathLab.PhaseTen.GlobalMask


/- Source module: BalancedEncoding -/

namespace MathLab.PhaseTen.Compressed.Global
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def encodeBalanced : Nat → List Int → Int
  | 0, xs => encode xs
  | fuel+1, xs =>
    if xs.length  ≤  32 then encode xs
    else
      let pair := xs.splitAt (xs.length/2)
      encodeBalanced fuel pair.1 +
        (encodeBalanced fuel pair.2 <<< (width*pair.1.length))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encode_append (xs ys : List Int) :
    encode (xs ++ ys) = encode xs + radix^xs.length * encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    change x + radix*encode (xs ++ ys) =
      x + radix*encode xs + radix^(xs.length+1)*encode ys
    rw [ih, pow_succ]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radix_power : radix = (2:Int)^width := by
  change (((1 <<< width : Nat) : Int)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shift_radix (z : Int) (n : Nat) :
    z <<< (width*n) = radix^n*z := by
  rw [Int.shiftLeft_eq, radix_power, ← pow_mul]
  exact mul_comm _ _

/- Balanced evaluation is exactly the original signed polynomial encoding. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem encodeBalanced_eq (fuel : Nat) (xs : List Int) :
    encodeBalanced fuel xs = encode xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [encodeBalanced]
    split
    · rfl
    · rw [ih, ih, shift_radix, ← encode_append]
      simp [List.splitAt_eq]

end MathLab.PhaseTen.Compressed.Global


/- Source module: CompactGlobalCheck -/

/-! Computational global residual checks for the MO462360 certificate.
The masks select coefficients 0 through 18420, and use an extra padding lane.
Soundness is proved separately by the generic polynomial masking lemmas. -/
namespace MathLab.PhaseTen.Compressed.Global
open MathLab.PhaseTen.Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rowSize : Nat := 18421
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelSize : Nat := 1472
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def supportSize : Nat := 19893

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packed (xs : List Int) : Int := encodeBalanced 17 xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexList (xs : List Int) : List Int :=
  xs.zipIdx.map fun (x,n) => (n : Int) * x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def absList (xs : List Int) : List Int :=
  xs.map fun x => Int.ofNat x.natAbs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerResidual (p k : List Int) : Int :=
  scale * packed (indexList p) - packed k * packed p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusResidual (r k : List Int) : Int :=
  scale * packed (indexList r) - packed (absList k) * packed r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerCap : Int := (defectLimit - 1) * ones supportSize

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusCap : Int := 2 * defectLimit * (ones supportSize - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def padding : Int := Int.ofNat (bits supportSize)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def selectedMask : Nat := bits rowSize

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def globalNonneg (value : Int) : Bool :=
  (((value + padding).toNat) &&& selectedMask) == selectedMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def residualChecks (p r k : List Int) : Bool :=
  let c := centerResidual p k
  let e := radiusResidual r k
  globalNonneg (centerCap + c) && globalNonneg (centerCap - c) &&
    globalNonneg (e - radiusCap)

/- The explicit shapes and coefficient bounds used by the soundness proof. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def shapeBounds (p r k : List Int) : Bool :=
  p.length == rowSize && r.length == rowSize && k.length == kernelSize &&
  p.all (fun x => x.natAbs  <  1 <<< 7050) &&
  r.all (fun x => 0  ≤  x && x.natAbs  <  1 <<< 6900) &&
  k.all (fun x => x.natAbs  <  1 <<< 7720)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def globalChecks (p r k : List Int) : Bool :=
  shapeBounds p r k && residualChecks p r k

end MathLab.PhaseTen.Compressed.Global


/- Source module: GlobalCheckSound -/

namespace MathLab.PhaseTen.Compressed.Global
open Packets GlobalMask BlockConvolution

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma packed_eq (xs : List ℤ) : packed xs=encode xs := encodeBalanced_eq 17 xs
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma indexed_eq (xs : List ℤ) : packed (indexList xs)=indexed 0 xs := by
  rw [packed_eq]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma encode_indexList (xs : List ℤ) : encode (indexList xs)=indexed 0 xs := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma entry_abs (xs : List ℤ) (i : ℕ) :
    GlobalMask.entry (absList xs) i=Int.ofNat (GlobalMask.entry xs i).natAbs := by
  simp only [GlobalMask.entry,absList,List.getElem?_map]
  cases xs[i]? <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cap_le (n : ℕ) (z : ℤ) (h : z.natAbs < 1 <<< n) : z.natAbs ≤  2^n := by
  simpa only [Nat.shiftLeft_eq,Nat.one_mul] using h.le

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem parameter_caps :
    (defectLimit-1).natAbs ≤  2^7736 ∧ scale.natAbs ≤  2^7700 ∧
    (-scale).natAbs ≤  2^7700 ∧ (-(2*defectLimit)).natAbs ≤  2^7736 ∧
    (2*defectLimit).natAbs ≤  2^7736 := by decide +kernel

/- The two whole-row packed products and their three masks imply every
integer defect bound and radius slack needed by the scalar recurrence. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem residuals_of_globalChecks (ps rs ks : List ℤ) (ok : globalChecks ps rs ks=true)
    (i : ℕ) (hi : 0 <  i) (hn : i ≤  18420) :
    (scale*(i:ℤ)*GlobalMask.entry ps i-
        convolution (GlobalMask.entry ks) (GlobalMask.entry ps) i).natAbs <  defectLimit.toNat ∧
      2*defectLimit ≤  scale*(i:ℤ)*GlobalMask.entry rs i-
        convolution (fun j => Int.ofNat (GlobalMask.entry ks j).natAbs) (GlobalMask.entry rs) i := by
  simp only [globalChecks,shapeBounds,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hp,hr⟩,hk⟩,hpc⟩,hrc⟩,hkc⟩,tests⟩ := ok
  have pbound : ∀ z ∈ ps, z.natAbs ≤  2^7050 := fun z hz => cap_le 7050 z (hpc z hz)
  have rbound : ∀ z ∈ rs, z.natAbs ≤  2^7050 := by
    intro z hz
    exact (cap_le 6900 z (hrc z hz).2).trans (Nat.pow_le_pow_right (by decide) (by decide : 6900 ≤  7050))
  have kbound : ∀ z ∈ ks, z.natAbs ≤  2^7720 := fun z hz => cap_le 7720 z (hkc z hz)
  have abound : ∀ z ∈ absList ks, z.natAbs ≤  2^7720 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact kbound a ha
  have hlp : ps.length ≤  18421 := hp.le
  have hlr : rs.length ≤  18421 := hr.le
  have hlk : ks.length ≤  1472 := hk.le
  have hla : (absList ks).length ≤  1472 := by simpa [absList] using hlk
  simp only [residualChecks,Bool.and_eq_true] at tests
  obtain ⟨⟨tl,tu⟩,tr⟩ := tests
  have low := GlobalMask.row_sign false ks ps (defectLimit-1) scale 0 hlp hlk
    kbound pbound parameter_caps.1 parameter_caps.2.1 (by simp) (by
      change GlobalMask.globalNonneg _ 19893 18421=true
      convert tl using 1
      apply congrArg (fun v => GlobalMask.globalNonneg v 19893 18421)
      simp only [supportSize,centerCap,centerResidual,
        packed_eq,encode_indexList,Bool.false_eq_true,if_false,if_true]
      ring) i hi hn
  have up := GlobalMask.row_sign true ks ps (defectLimit-1) (-scale) 0 hlp hlk
    kbound pbound parameter_caps.1 parameter_caps.2.2.1 (by simp) (by
      change GlobalMask.globalNonneg _ 19893 18421=true
      convert tu using 1
      apply congrArg (fun v => GlobalMask.globalNonneg v 19893 18421)
      simp only [supportSize,centerCap,centerResidual,
        packed_eq,encode_indexList,Bool.false_eq_true,if_false,if_true]
      ring) i hi hn
  have rad := GlobalMask.row_sign false (absList ks) rs (-(2*defectLimit)) scale (2*defectLimit)
    hlr hla abound rbound parameter_caps.2.2.2.1 parameter_caps.2.1 parameter_caps.2.2.2.2 (by
      change GlobalMask.globalNonneg _ 19893 18421=true
      convert tr using 1
      apply congrArg (fun v => GlobalMask.globalNonneg v 19893 18421)
      simp only [supportSize,radiusCap,radiusResidual,
        packed_eq,encode_indexList,Bool.false_eq_true,if_false,if_true]
      ring) i hi hn
  simp only [Bool.false_eq_true,if_false,if_true] at low up rad
  have aeq : GlobalMask.entry (absList ks) = fun j => Int.ofNat (GlobalMask.entry ks j).natAbs :=
    funext (entry_abs ks)
  rw [aeq] at rad
  apply row_middle_bounds
  · convert low using 1 <;> ring
  · convert up using 1 <;> ring
  · convert rad using 1 <;> ring

end MathLab.PhaseTen.Compressed.Global


/- Source module: GlobalSemanticAdapter -/

namespace MathLab.PhaseTen.Compressed.Certificate
open Packets BlockConvolution

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev asGlobalData (d : Data) : GlobalCertified.Data where
  rows := packetAt d.ps
  kernels := listAt d.ks
  marks := listAt d.us

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private abbrev asGlobalSquare (d : Data) : GlobalCertified.SquareData where
  rows := listAt d.ss

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem conv_congr (a b c d : ℕ → ℤ) (n : ℕ)
    (ha : ∀ i  ≤  n, a i=c i) (hb : ∀ i  ≤  n, b i=d i) :
    convolution a b n=convolution c d n := by
  unfold convolution
  apply Finset.sum_congr rfl
  intro i hi
  have ih := Finset.mem_range.mp hi
  rw [ha i (by omega),hb (n-i) (by omega)]

/- Global row masks plus the unchanged finite input, square and endpoint
checks suffice; the only additional interface is the raw-list/tape identity. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem global_sound (d : Data) (ps rs ks : List ℤ)
    (hg : Global.globalChecks ps rs ks=true)
    (hw : (List.range 288).all (fun b => within (packetAt d.ps b))=true)
    (hi : inputChecks d.ks d.us=true) (hs : squareChecks d.ss d.us=true)
    (hk : (listAt d.ks 0)[0]?.getD 0=0)
    (hp : (packetAt d.ps 0).center[0]?.getD 0=initialCenter)
    (ht : let e:=endpoints d.ps d.us d.ss; terminal e.1 e.2.1 e.2.2=true)
    (pEq : ∀ i  ≤  18420, @GlobalCertified.p (asGlobalData d) i=GlobalMask.entry ps i)
    (rEq : ∀ i  ≤  18420, @GlobalCertified.r (asGlobalData d) i=GlobalMask.entry rs i)
    (kEq : ∀ i, @GlobalCertified.k (asGlobalData d) i=GlobalMask.entry ks i) :
    ¬ (∀ n j : ℕ, 1  ≤  j →
      ∀ z ∈ ((OMA.S_mo_462360.T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0) := by
  letI : GlobalCertified.Data := asGlobalData d
  letI : GlobalCertified.Valid := {
    withinRows := by
      intro b hb
      exact List.all_eq_true.mp hw b (List.mem_range.mpr hb)
    inputs := by
      intro b hb
      change Input.good (b*64) (if b < 23 then listAt d.ks b else [])
        (if b < 23 then listAt d.us b else [])=true
      simp only [if_pos hb]
      exact inputs_of_checks d.ks d.us hi b hb
    residuals := by
      intro i ipos imax
      have pc := conv_congr GlobalCertified.k GlobalCertified.p (GlobalMask.entry ks)
        (GlobalMask.entry ps) i (fun j _ => kEq j) (fun j hj => pEq j (hj.trans imax))
      have rc := conv_congr (fun j => Int.ofNat (GlobalCertified.k j).natAbs) GlobalCertified.r
        (fun j => Int.ofNat (GlobalMask.entry ks j).natAbs) (GlobalMask.entry rs) i
        (fun j _ => by rw [kEq j]) (fun j hj => rEq j (hj.trans imax))
      rw [pEq i imax,rEq i imax,pc,rc]
      exact Global.residuals_of_globalChecks ps rs ks hg i ipos imax
  }
  letI : GlobalCertified.SquareData := asGlobalSquare d
  letI : GlobalCertified.SquareValid := {
    squares := by
      intro b hb
      change checkedSquare b (listAt d.ss) (fun i => if i < 23 then listAt d.us i else [])=true
      rw [Certified.checkedSquare_cutoff]
      exact squares_of_checks d.ss d.us hs b hb
  }
  have firstK : GlobalCertified.k 0=0 := by
    change (listAt d.ks 0)[0]?.getD 0=0
    exact hk
  have firstP : GlobalCertified.p 0=Int.ofNat Actual.Qnat := by
    change (packetAt d.ps 0).center[0]?.getD 0=initialCenter
    exact hp
  have dEq : GlobalCertified.finalD=(endpoints d.ps d.us d.ss).2.1 := by
    change sumTerms (fun b => dot (if b < 23 then listAt d.us b else []) (endCenters d.ps b)) 23 =
      sumTerms (fun b => dot (listAt d.us b) (endCenters d.ps b)) 23
    rw [sumTerms_eq_range,sumTerms_eq_range]
    apply Finset.sum_congr rfl
    intro b hb
    rw [if_pos (Finset.mem_range.mp hb)]
  have terminalOK : terminal GlobalCertified.finalP GlobalCertified.finalD GlobalCertified.finalH=true := by
    rw [dEq]
    exact ht
  exact GlobalCertified.site_disproof firstK firstP terminalOK

end MathLab.PhaseTen.Compressed.Certificate


/- Source module: CompactRadius -/

namespace MathLab.PhaseTen.Compressed

/- Prepending keeps the kernel's intermediate radius sequences shared. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusRunRev : Nat → Nat → Nat → List Int → Nat × List Int
  | 0, _, value, rev => (value, rev)
  | count + 1, multiplier, value, rev =>
    let next := (multiplier * value + 31) / 32
    radiusRunRev count multiplier next (Int.ofNat next :: rev)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusListFast : List Int :=
  let first := 1 <<< 46
  let result := radiusRuns.foldl (fun (state : Nat × List Int) run =>
    radiusRunRev run.1 run.2 state.1 state.2) (first, [Int.ofNat first])
  result.2.reverse

/- Compatibility interface; packet consumers can use the small-block interface. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusArrayFast : Array Int := radiusListFast.toArray

/- Each recursive call consumes one short block rather than rescanning the prefix. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusChunks : Nat → List Int → List (List Int)
  | 0, _ => []
  | n+1, values => values.take 64 :: radiusChunks n (values.drop 64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusBlocksFast : Array (List Int) :=
  (radiusChunks 288 (radiusListFast ++ List.replicate 11 0)).toArray

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusTapeFast (b : Nat) : List Int := radiusBlocksFast[b]?.getD []

end MathLab.PhaseTen.Compressed


/- Source module: CompactGlobalCertificate -/

namespace MathLab.PhaseTen.Compressed.GlobalCertificate
open Packets

/- The arithmetic certificate keeps long sequences as lists. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Data where
  p : List Int
  r : List Int
  k : List Int
  u : List Int
  ss : List Int

/- Consume each block once, padding a final short block with zeroes. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chunks : Nat → List Int → List (List Int)
  | 0, _ => []
  | n+1, xs =>
    let ys := xs.take 64
    (ys ++ List.replicate (64-ys.length) 0) :: chunks n (xs.drop 64)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packetBlocks (p r : List Int) : Array Packet :=
  ((chunks 288 p).zipWith (fun a b => (⟨a,b⟩ : Packet)) (chunks 288 r)).toArray

/- Only arrays of at most 288 small blocks are constructed. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def toOld (d : Data) : Certificate.Data :=
  ⟨packetBlocks d.p d.r, (chunks 23 d.k).toArray,
   (chunks 23 d.u).toArray, (chunks 46 d.ss).toArray⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def withinChecks (d : Certificate.Data) : Bool :=
  (List.range 288).all fun b => within (Certificate.packetAt d.ps b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def checks (d : Data) : Bool :=
  let old := toOld d
  let e := Certificate.endpoints old.ps old.us old.ss
  Global.globalChecks d.p d.r d.k && withinChecks old &&
    Certificate.inputChecks old.ks old.us && Certificate.squareChecks old.ss old.us &&
    ((Certificate.listAt old.ks 0)[0]?.getD 0 == 0) &&
    ((Certificate.packetAt old.ps 0).center[0]?.getD 0 == initialCenter) &&
    terminal e.1 e.2.1 e.2.2

/- The shared recursion caches powers and factorials without growing arrays. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inputListsLoop : Nat → Nat → Nat → Nat → List Int × List Int
  | 0, _, _, _ => ([], [])
  | fuel+1, n, power, factorial =>
    let common := scaleNat * power
    let k : Int :=
      if n = 0 then 0
      else if n  <  9 then Int.ofNat (common * n / factorial)
      else -(Int.ofNat (common * n * 60293 / (factorial * 125000)))
    let u : Int := if 9  ≤  n then Int.ofNat (common / factorial) else 0
    let rest := inputListsLoop fuel (n+1) (power*9) (factorial*(n+1))
    (k :: rest.1, u :: rest.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def inputLists : List Int × List Int := inputListsLoop 1472 0 1 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positivePackLeaf (xs : List Int) : Int :=
  xs.foldr (fun z acc => z + (acc <<< positiveRadixWidth)) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positivePackBalanced : Nat → List Int → Int
  | 0, xs => positivePackLeaf xs
  | fuel+1, xs =>
    if xs.length  ≤  24 then positivePackLeaf xs
    else
      let pair := xs.splitAt (xs.length/2)
      positivePackBalanced fuel pair.1 +
        (positivePackBalanced fuel pair.2 <<< (positiveRadixWidth*pair.1.length))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveUnpackLeaf : Nat → Nat → List Int
  | 0, _ => []
  | n+1, value => Int.ofNat (value % (1 <<< positiveRadixWidth)) ::
      positiveUnpackLeaf n (value >>> positiveRadixWidth)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveUnpackBalanced : Nat → Nat → Nat → List Int
  | 0, n, value => positiveUnpackLeaf n value
  | fuel+1, n, value =>
    if n  ≤  24 then positiveUnpackLeaf n value
    else
      let left := n/2
      let bits := positiveRadixWidth*left
      positiveUnpackBalanced fuel left (value % (1 <<< bits)) ++
        positiveUnpackBalanced fuel (n-left) (value >>> bits)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def positiveSquareList (u : List Int) : List Int :=
  let count := u.length*2-1
  let packed := positivePackBalanced 17 u
  positiveUnpackBalanced 17 count (packed*packed).toNat

/- A proposed certificate; acceptance is established separately by `checks`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ofCenters (p : List Int) : Data :=
  let inputs := inputLists
  ⟨p, radiusListFast, inputs.1, inputs.2, positiveSquareList inputs.2⟩

end MathLab.PhaseTen.Compressed.GlobalCertificate


/- Source module: CompactGlobalEntries -/

namespace MathLab.PhaseTen.Compressed.GlobalCertificate
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
@[simp] theorem chunks_length (n : Nat) (xs : List Int) : (chunks n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem padded_entry (xs : List Int) (j : Nat) (hj : j  <  64) :
    (((xs.take 64) ++ List.replicate (64-(xs.take 64).length) 0)[j]?).getD 0 =
      (xs[j]?).getD 0 := by
  by_cases h : j  <  (xs.take 64).length
  · rw [List.getElem?_append_left h, List.getElem?_take_of_lt hj]
  · have hlen : xs.length  ≤  j := by
      simp only [List.length_take] at h
      omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt h)]
    have hx : xs[j]? = none := List.getElem?_eq_none_iff.mpr hlen
    rw [hx, List.getElem?_replicate]
    split <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk_entry (n : Nat) (xs : List Int) (b j : Nat)
    (hb : b  <  n) (hj : j  <  64) :
    ((((chunks n xs)[b]?).getD [])[j]?).getD 0 = (xs[b*64+j]?).getD 0 := by
  induction n generalizing xs b with
  | zero => omega
  | succ n ih =>
    cases b with
    | zero =>
      simpa only [chunks, List.getElem?_cons_zero, Option.getD_some, Nat.zero_mul,
        Nat.zero_add] using padded_entry xs j hj
    | succ b =>
      simp only [chunks, List.getElem?_cons_succ]
      rw [ih (xs.drop 64) b (by omega)]
      rw [List.getElem?_drop]
      congr 2
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem toOld_packet (d : Data) (b : Nat) (hb : b  <  288) :
    Certificate.packetAt (toOld d).ps b =
      ⟨((chunks 288 d.p)[b]?).getD [], ((chunks 288 d.r)[b]?).getD []⟩ := by
  have hp : b  <  (chunks 288 d.p).length := by simpa using hb
  have hr : b  <  (chunks 288 d.r).length := by simpa using hb
  simp only [Certificate.packetAt, toOld, packetBlocks, List.getElem?_toArray,
    List.getElem?_zipWith, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hr,
    Option.getD_some]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem toOld_kernel (d : Data) (b : Nat) :
    Certificate.listAt (toOld d).ks b = ((chunks 23 d.k)[b]?).getD [] := by
  simp [Certificate.listAt, toOld]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem toOld_mark (d : Data) (b : Nat) :
    Certificate.listAt (toOld d).us b = ((chunks 23 d.u)[b]?).getD [] := by
  simp [Certificate.listAt, toOld]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem toOld_square (d : Data) (b : Nat) :
    Certificate.listAt (toOld d).ss b = ((chunks 46 d.ss)[b]?).getD [] := by
  simp [Certificate.listAt, toOld]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_entry (d : Data) (b j : Nat) (hb : b  <  288) (hj : j  <  64) :
    ((Certificate.packetAt (toOld d).ps b).center[j]?).getD 0 =
      (d.p[b*64+j]?).getD 0 := by
  rw [toOld_packet d b hb]
  exact chunk_entry 288 d.p b j hb hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_entry (d : Data) (b j : Nat) (hb : b  <  288) (hj : j  <  64) :
    ((Certificate.packetAt (toOld d).ps b).radius[j]?).getD 0 =
      (d.r[b*64+j]?).getD 0 := by
  rw [toOld_packet d b hb]
  exact chunk_entry 288 d.r b j hb hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernel_entry (d : Data) (b j : Nat) (hb : b  <  23) (hj : j  <  64) :
    ((Certificate.listAt (toOld d).ks b)[j]?).getD 0 =
      (d.k[b*64+j]?).getD 0 := by
  rw [toOld_kernel]
  exact chunk_entry 23 d.k b j hb hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mark_entry (d : Data) (b j : Nat) (hb : b  <  23) (hj : j  <  64) :
    ((Certificate.listAt (toOld d).us b)[j]?).getD 0 =
      (d.u[b*64+j]?).getD 0 := by
  rw [toOld_mark]
  exact chunk_entry 23 d.u b j hb hj

end MathLab.PhaseTen.Compressed.GlobalCertificate


/- Source module: GlobalCertificateSound -/

namespace MathLab.PhaseTen.Compressed.GlobalCertificate
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma center_tape (d : Data) (i : ℕ) (hi : i  ≤  18420) :
    @GlobalCertified.p (Certificate.asGlobalData (toOld d)) i=GlobalMask.entry d.p i := by
  have hb : i/64  <  288 := by omega
  have hj : i%64  <  64 := Nat.mod_lt _ (by decide)
  change ((if i/64  <  288 then (Certificate.packetAt (toOld d).ps (i/64)).center else [])[i%64]?).getD 0=_
  rw [if_pos hb,center_entry d (i/64) (i%64) hb hj,
    show i/64*64+i%64=i by omega]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma radius_tape (d : Data) (i : ℕ) (hi : i  ≤  18420) :
    @GlobalCertified.r (Certificate.asGlobalData (toOld d)) i=GlobalMask.entry d.r i := by
  have hb : i/64  <  288 := by omega
  have hj : i%64  <  64 := Nat.mod_lt _ (by decide)
  change ((if i/64  <  288 then (Certificate.packetAt (toOld d).ps (i/64)).radius else [])[i%64]?).getD 0=_
  rw [if_pos hb,radius_entry d (i/64) (i%64) hb hj,
    show i/64*64+i%64=i by omega]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma kernel_tape (d : Data) (hs : d.k.length=1472) (i : ℕ) :
    @GlobalCertified.k (Certificate.asGlobalData (toOld d)) i=GlobalMask.entry d.k i := by
  have hj : i%64  <  64 := Nat.mod_lt _ (by decide)
  change ((if i/64  <  23 then Certificate.listAt (toOld d).ks (i/64) else [])[i%64]?).getD 0=_
  by_cases hb : i/64  <  23
  · rw [if_pos hb,kernel_entry d (i/64) (i%64) hb hj,
      show i/64*64+i%64=i by omega]
    rfl
  · rw [if_neg hb]
    have he : d.k.length  ≤  i := by omega
    simp [GlobalMask.entry,List.getElem?_eq_none he]

/- The fast whole-row certificate proves the complete registered target,
with every numerical fact still supplied by the kernel-checked Boolean. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checks_sound (d : Data) (h : checks d=true) :
    ¬ (∀ n j : ℕ, 1  ≤  j →
      ∀ z ∈ ((OMA.S_mo_462360.T n j).map (algebraMap ℝ ℂ)).roots, z.im = 0) := by
  simp only [checks,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg,hw⟩,hi⟩,hs⟩,hk⟩,hp⟩,ht⟩ := h
  have klen : d.k.length=1472 := by
    have g := hg
    simp only [Global.globalChecks,Global.shapeBounds,Bool.and_eq_true,beq_iff_eq] at g
    exact g.1.1.1.1.2
  exact Certificate.global_sound (toOld d) d.p d.r d.k hg hw hi hs hk hp ht
    (center_tape d) (radius_tape d) (kernel_tape d klen)

end MathLab.PhaseTen.Compressed.GlobalCertificate


/- Source module: CompactTreeDecoder -/

/-!
Kernel-oriented alternative to the array-state CDQ decoder. Intermediate
values live in persistent binary trees. Arrays are constructed only once,
after a linear traversal of the final tree. This remains a computational
proposal whose output must pass the mathematical certificate checks.

The source data are Chengyi Fang's MIT-licensed row18420 certificate.
See CompactData and EXTERNAL-LICENSE for the retained copyright notice.
-/

namespace MathLab.PhaseTen.Compressed.TreeDecoder
open Decoder (laneBits baseNat halfNat bias)

inductive Store where
  | empty
  | tip (value : Int)
  | node (left right : Store)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def get : Nat → Store → Nat → Int
  | 0, .tip value, _ => value
  | 0, _, _ => 0
  | depth + 1, .node left right, index =>
    let half := 1 <<< depth
    if index  <  half then get depth left index
    else get depth right (index - half)
  | _ + 1, _, _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def set : Nat → Store → Nat → Int → Store
  | 0, _, _, value => .tip value
  | depth + 1, tree, index, value =>
    let (left, right) := match tree with
      | .node left right => (left, right)
      | _ => (.empty, .empty)
    let half := 1 <<< depth
    if index  <  half then .node (set depth left index value) right
    else .node left (set depth right (index - half) value)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def fromList : Nat → List Int → Store × List Int
  | _, [] => (.empty, [])
  | 0, value :: rest => (.tip value, rest)
  | depth + 1, xs =>
    let (left, rest) := fromList depth xs
    let (right, rest) := fromList depth rest
    (.node left right, rest)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def toListAux : Nat → Store → List Int → List Int
  | depth, .empty, tail => List.replicate (1 <<< depth) 0 ++ tail
  | 0, .tip value, tail => value :: tail
  | 0, .node _ _, tail => 0 :: tail
  | depth + 1, .node left right, tail =>
    toListAux depth left (toListAux depth right tail)
  | depth + 1, .tip _, tail => List.replicate (1 <<< (depth + 1)) 0 ++ tail

/- Compute the input coefficients into a list without retaining array prefixes. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelListLoop : Nat → Nat → Nat → Nat → List Int
  | 0, _, _, _ => []
  | fuel + 1, n, power, factorial =>
    let common := scaleNat * power
    let k : Int :=
      if n = 0 then 0
      else if n  <  9 then Int.ofNat (common * n / factorial)
      else -(Int.ofNat (common * n * 60293 / (factorial * 125000)))
    k :: kernelListLoop fuel (n + 1) (power * 9) (factorial * (n + 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packLeaf (depth : Nat) (tree : Store) (start len : Nat) : Int := Id.run do
  let mut v : Int := 0
  for i in [:len] do
    v := (v <<< laneBits) + get depth tree (start + len - 1 - i)
  return v

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack : Nat → Nat → Store → Nat → Nat → Int
  | 0, depth, tree, start, len => packLeaf depth tree start len
  | fuel + 1, depth, tree, start, len =>
    if len  ≤  24 then packLeaf depth tree start len
    else
      let left := len / 2
      pack fuel depth tree start left +
        (pack fuel depth tree (start + left) (len - left) <<< (laneBits * left))

/- Add decoded signed digits directly to the accumulator tree. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def addPackedLeaf (depth v start len : Nat) (tree : Store) : Store := Id.run do
  let mut q := v
  let mut tree := tree
  for i in [:len] do
    let value := Int.ofNat (q % baseNat) - Int.ofNat halfNat
    tree := set depth tree (start + i) (get depth tree (start + i) + value)
    q := q >>> laneBits
  return tree

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def addPacked : Nat → Nat → Nat → Nat → Nat → Store → Store
  | 0, depth, v, start, len, tree => addPackedLeaf depth v start len tree
  | fuel + 1, depth, v, start, len, tree =>
    if len  ≤  24 then addPackedLeaf depth v start len tree
    else
      let left := len / 2
      let bits := laneBits * left
      let low := v % (1 <<< bits)
      let high := v >>> bits
      let tree := addPacked fuel depth low start left tree
      addPacked fuel depth high (start + left) (len - left) tree

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure State where
  values : Store
  accum : Store

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaf (depth kernelDepth kernelSize : Nat) (kernel : Store)
    (errors : Nat → Int) (scale : Int) (lo hi : Nat) (s : State) : State := Id.run do
  let mut values := s.values
  let mut accum := s.accum
  for i in [lo:hi] do
    if i ≠ 0 then
      values := set depth values i (get depth accum i / (scale * Int.ofNat i) + errors i)
    let value := get depth values i
    for j in [i+1:min hi (i + kernelSize)] do
      accum := set depth accum j
        (get depth accum j + get kernelDepth kernel (j-i) * value)
  return ⟨values, accum⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def solve : Nat → Nat → Nat → Nat → Store → (Nat → Int) → Int → Nat → Nat → State → State
  | 0, depth, kd, ks, kernel, errors, scale, lo, hi, s =>
    leaf depth kd ks kernel errors scale lo hi s
  | fuel + 1, depth, kd, ks, kernel, errors, scale, lo, hi, s =>
    if hi - lo  ≤  24 then leaf depth kd ks kernel errors scale lo hi s
    else
      let mid := (lo + hi) / 2
      let s := solve fuel depth kd ks kernel errors scale lo mid s
      let start := max lo (mid + 1 - ks)
      let stop := min hi (mid + ks - 1)
      let leftCount := mid - start
      let kernelCount := min ks (stop - start)
      let product := pack 17 depth s.values start leftCount *
        pack 17 kd kernel 0 kernelCount + bias (leftCount + kernelCount - 1)
      let digits := product.toNat >>> (laneBits * (mid - start))
      let accum := addPacked 17 depth digits mid (stop - mid) s.accum
      solve fuel depth kd ks kernel errors scale mid hi ⟨s.values, accum⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def decodeList (n : Nat) : List Int :=
  let depth := (n + 1).log2 + 1
  let ks := min 1335 (n + 1)
  let kd := ks.log2 + 1
  let kernel := (fromList kd (kernelListLoop ks 0 1 1)).1
  let initial : State := ⟨set depth .empty 0 initialCenter, .empty⟩
  let out := solve 17 depth kd ks kernel centerError (Int.ofNat scaleNat) 0 (n + 1) initial
  (toListAux depth out.values []).take (n + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def decode (n : Nat) : Array Int := (decodeList n).toArray

end MathLab.PhaseTen.Compressed.TreeDecoder


/- Source module: CompactListDecoder -/

/-! CDQ reconstruction using only local interval lists. No persistent global
coefficient store is retained. The mathematical certificate validates its
computed output; the decoder itself is an untrusted proposal. -/

namespace MathLab.PhaseTen.Compressed.ListDecoder
open Decoder (laneBits baseNat halfNat bias)
open TreeDecoder (kernelListLoop)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def packLeaf : Nat → List Int → Int × List Int
  | 0, xs => (0, xs)
  | _ + 1, [] => (0, [])
  | len + 1, head :: tail =>
    let (value, rest) := packLeaf len tail
    (head + (value <<< laneBits), rest)

/- Consumes a list prefix, returning its packed value and the remaining list. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def pack : Nat → Nat → List Int → Int × List Int
  | 0, len, xs => packLeaf len xs
  | fuel + 1, len, xs =>
    if len  ≤  24 then packLeaf len xs else
    let left := len / 2
    let (low, rest) := pack fuel left xs
    let (high, rest) := pack fuel (len - left) rest
    (low + (high <<< (laneBits * left)), rest)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpackLeaf : Nat → Nat → List Int → List Int
  | 0, _, tail => tail
  | len + 1, value, tail =>
    (Int.ofNat (value % baseNat) - Int.ofNat halfNat) ::
      unpackLeaf len (value >>> laneBits) tail

/- Balanced extraction produces a list without repeated list concatenation. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def unpack : Nat → Nat → Nat → List Int → List Int
  | 0, len, value, tail => unpackLeaf len value tail
  | fuel + 1, len, value, tail =>
    if len  ≤  24 then unpackLeaf len value tail else
    let left := len / 2
    let bits := laneBits * left
    let tail := unpack fuel (len - left) (value >>> bits) tail
    unpack fuel left (value % (1 <<< bits)) tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def addPrefix : List Int → List Int → List Int
  | [], ys => ys
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: addPrefix xs ys

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def leaf : Nat → Nat → List Int → (Nat → Int) → Int → List Int → List Int
  | 0, _, _, _, _, _ => []
  | _ + 1, _, _, _, _, [] => []
  | fuel + 1, i, kernelTail, errors, scale, head :: tail =>
    let value := if i = 0 then initialCenter else head / (scale * Int.ofNat i) + errors i
    let next := List.zipWith (fun k a => a + k * value) kernelTail tail
    value :: leaf fuel (i + 1) kernelTail errors scale next

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def solve : Nat → Nat → List Int → List Int → (Nat → Int) → Int → Nat →
    Nat → List Int → List Int
  | 0, _, _, kernelTail, errors, scale, lo, len, accum =>
    leaf len lo kernelTail errors scale accum
  | fuel + 1, ks, kernel, kernelTail, errors, scale, lo, len, accum =>
    if len  ≤  24 then leaf len lo kernelTail errors scale accum else
    let leftCount := len / 2
    let (leftAccum, rightAccum) := accum.splitAt leftCount
    let leftValues := solve fuel ks kernel kernelTail errors scale lo leftCount leftAccum
    let relevantCount := min leftCount (ks - 1)
    let relevantValues := leftValues.drop (leftCount - relevantCount)
    let stopCount := min (len - leftCount) (ks - 1)
    let kernelCount := min ks (relevantCount + stopCount)
    let product := (pack 17 relevantCount relevantValues).1 *
      (pack 17 kernelCount kernel).1 + bias (relevantCount + kernelCount - 1)
    let digits := product.toNat >>> (laneBits * relevantCount)
    let rightAccum := addPrefix (unpack 17 stopCount digits []) rightAccum
    let rightValues := solve fuel ks kernel kernelTail errors scale
      (lo + leftCount) (len - leftCount) rightAccum
    leftValues ++ rightValues

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def decodeList (n : Nat) : List Int :=
  let ks := min 1335 (n + 1)
  let kernel := kernelListLoop ks 0 1 1
  solve 17 ks kernel (kernel.drop 1 |>.take 24) centerError (Int.ofNat scaleNat)
    0 (n + 1) (List.replicate (n + 1) 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def decode (n : Nat) : Array Int := (decodeList n).toArray

end MathLab.PhaseTen.Compressed.ListDecoder


/- Source module: GlobalSplitAcceptance -/

namespace MathLab.PhaseTen.Compressed.GlobalCertificate
open Packets

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checks_of_parts (d : Data)
    (hshape : Global.shapeBounds d.p d.r d.k = true)
    (hplus : Global.globalNonneg (Global.centerCap + Global.centerResidual d.p d.k) = true)
    (hminus : Global.globalNonneg (Global.centerCap - Global.centerResidual d.p d.k) = true)
    (hrad : Global.globalNonneg (Global.radiusResidual d.r d.k - Global.radiusCap) = true)
    (hwithin : withinChecks (toOld d) = true)
    (hinput : Certificate.inputChecks (toOld d).ks (toOld d).us = true)
    (hsquare : Certificate.squareChecks (toOld d).ss (toOld d).us = true)
    (hkzero : ((Certificate.listAt (toOld d).ks 0)[0]?.getD 0 == 0) = true)
    (hpzero : ((Certificate.packetAt (toOld d).ps 0).center[0]?.getD 0 == initialCenter) = true)
    (hend : let e := Certificate.endpoints (toOld d).ps (toOld d).us (toOld d).ss
      terminal e.1 e.2.1 e.2.2 = true) : checks d = true := by
  simp only [checks, Global.globalChecks, Global.residualChecks, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hshape, ⟨⟨hplus, hminus⟩, hrad⟩⟩, hwithin⟩,
    hinput⟩, hsquare⟩, hkzero⟩, hpzero⟩, hend⟩

end MathLab.PhaseTen.Compressed.GlobalCertificate


/- Source module: GlobalEvaluated -/

/- Candidate integer data are computed and quoted as ordinary literals by the
standard Mathlib term elaborator. No mathematical claim uses the correctness
of this generator: the separate certificate check must be proved by the kernel.
No custom elaborator or expression-reflection instance is defined here. -/
namespace MathLab.PhaseTen.Compressed.GlobalEvaluated

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centers : List Int := eval% ListDecoder.decodeList 18420

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radii : List Int := eval% radiusListFast

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernels : List Int := eval% GlobalCertificate.inputLists.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def marks : List Int := eval% GlobalCertificate.inputLists.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def squares : List Int := eval% GlobalCertificate.positiveSquareList marks

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def data : GlobalCertificate.Data := ⟨centers, radii, kernels, marks, squares⟩

end MathLab.PhaseTen.Compressed.GlobalEvaluated


/- Source module: GlobalPackedCandidate -/

/- Additional untrusted integer witnesses separate list encoding, arithmetic,
and mask validation. Every bridge back to the original check is proved in
GlobalPackedChecks; no generated equality is assumed. -/
namespace MathLab.PhaseTen.Compressed.GlobalPackedCandidate
open GlobalEvaluated (data)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centersPacked : Int := eval% Global.packed data.p
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexedCentersPacked : Int := eval% Global.packed (Global.indexList data.p)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiiPacked : Int := eval% Global.packed data.r
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def indexedRadiiPacked : Int := eval% Global.packed (Global.indexList data.r)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kernelsPacked : Int := eval% Global.packed data.k
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def absKernelsPacked : Int := eval% Global.packed (Global.absList data.k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def centerValue : Int := eval% Packets.scale * indexedCentersPacked - kernelsPacked * centersPacked
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def radiusValue : Int := eval% Packets.scale * indexedRadiiPacked - absKernelsPacked * radiiPacked

end MathLab.PhaseTen.Compressed.GlobalPackedCandidate


/- Source module: GlobalPackedChecks -/

namespace MathLab.PhaseTen.Compressed.GlobalPackedCandidate
open GlobalEvaluated (data)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem centers_packed : Global.packed data.p = centersPacked := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexed_centers_packed : Global.packed (Global.indexList data.p) = indexedCentersPacked := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radii_packed : Global.packed data.r = radiiPacked := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem indexed_radii_packed : Global.packed (Global.indexList data.r) = indexedRadiiPacked := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kernels_packed : Global.packed data.k = kernelsPacked := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem abs_kernels_packed : Global.packed (Global.absList data.k) = absKernelsPacked := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_arithmetic :
    Packets.scale * indexedCentersPacked - kernelsPacked * centersPacked = centerValue := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_arithmetic :
    Packets.scale * indexedRadiiPacked - absKernelsPacked * radiiPacked = radiusValue := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_eq : Global.centerResidual data.p data.k = centerValue := by
  unfold Global.centerResidual
  rw [indexed_centers_packed, kernels_packed, centers_packed]
  exact center_arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_eq : Global.radiusResidual data.r data.k = radiusValue := by
  unfold Global.radiusResidual
  rw [indexed_radii_packed, abs_kernels_packed, radii_packed]
  exact radius_arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_plus_mask : Global.globalNonneg (Global.centerCap + centerValue) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_minus_mask : Global.globalNonneg (Global.centerCap - centerValue) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_mask : Global.globalNonneg (radiusValue - Global.radiusCap) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_plus_checked :
    Global.globalNonneg (Global.centerCap + Global.centerResidual data.p data.k) = true := by
  rw [center_eq]
  exact center_plus_mask

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem center_minus_checked :
    Global.globalNonneg (Global.centerCap - Global.centerResidual data.p data.k) = true := by
  rw [center_eq]
  exact center_minus_mask

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_checked :
    Global.globalNonneg (Global.radiusResidual data.r data.k - Global.radiusCap) = true := by
  rw [radius_eq]
  exact radius_mask

end MathLab.PhaseTen.Compressed.GlobalPackedCandidate


/- Source module: GlobalEvaluatedCheck -/

namespace MathLab.PhaseTen.Compressed.GlobalEvaluated

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shape_checked : Global.shapeBounds data.p data.r data.k = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus_checked : Global.globalNonneg (Global.centerCap + Global.centerResidual data.p data.k) = true :=
  GlobalPackedCandidate.center_plus_checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem minus_checked : Global.globalNonneg (Global.centerCap - Global.centerResidual data.p data.k) = true :=
  GlobalPackedCandidate.center_minus_checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem radius_checked : Global.globalNonneg (Global.radiusResidual data.r data.k - Global.radiusCap) = true :=
  GlobalPackedCandidate.radius_checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem within_checked : GlobalCertificate.withinChecks (GlobalCertificate.toOld data) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inputs_checked : Certificate.inputChecks (GlobalCertificate.toOld data).ks (GlobalCertificate.toOld data).us = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem squares_checked : Certificate.squareChecks (GlobalCertificate.toOld data).ss (GlobalCertificate.toOld data).us = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem kzero_checked : ((Certificate.listAt (GlobalCertificate.toOld data).ks 0)[0]?.getD 0 == 0) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pzero_checked : ((Certificate.packetAt (GlobalCertificate.toOld data).ps 0).center[0]?.getD 0 == initialCenter) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem terminal_checked : let e := Certificate.endpoints (GlobalCertificate.toOld data).ps (GlobalCertificate.toOld data).us (GlobalCertificate.toOld data).ss
    Packets.terminal e.1 e.2.1 e.2.2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_checks : GlobalCertificate.checks data = true :=
  GlobalCertificate.checks_of_parts data shape_checked plus_checked minus_checked
    radius_checked within_checked inputs_checked squares_checked kzero_checked
    pzero_checked terminal_checked

end MathLab.PhaseTen.Compressed.GlobalEvaluated


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462360.main) :=
  MathLab.PhaseTen.Compressed.GlobalCertificate.checks_sound
    MathLab.PhaseTen.Compressed.GlobalEvaluated.data
    MathLab.PhaseTen.Compressed.GlobalEvaluated.actual_checks
