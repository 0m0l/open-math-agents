import OMAReductions.R_oeis_a379399_R2

namespace OMA.OeisA379399Certificate

private def bounded (r k n : ℕ) : Set (Multiset ℕ) :=
  {s | s.card ≤ k ∧ s.sum = n ∧ ∀ x ∈ s, ∃ a : ℕ, 0 < a ∧ a ≤ r ∧ x = a ^ 3}

private noncomputable def count (r k n : ℕ) : ℕ := (bounded r k n).ncard

private def asPartition {r k n : ℕ} (s : Multiset ℕ) (hs : s ∈ bounded r k n) :
    n.Partition :=
  ⟨s, by
    intro x hx
    obtain ⟨a, ha, _, rfl⟩ := hs.2.2 x hx
    exact pow_pos ha _, hs.2.1⟩

private theorem bounded_finite (r k n : ℕ) : (bounded r k n).Finite := by
  let f (s : ↥(bounded r k n)) : n.Partition := asPartition s.val s.property
  let : Finite ↥(bounded r k n) := Finite.of_injective f (fun _ _ h =>
    Subtype.ext (congrArg Nat.Partition.parts h))
  exact Set.toFinite _

private theorem count_only_empty {r k n : ℕ}
    (empty : ∀ s ∈ bounded r k n, s = 0) : count r k n = if n = 0 then 1 else 0 := by
  have zero_mem : (0 : Multiset ℕ) ∈ bounded r k n ↔ n = 0 := by
    simp [bounded, eq_comm]
  by_cases h : n = 0
  · rw [if_pos h]
    have he : bounded r k n = {0} := by
      ext s
      exact ⟨fun hs => empty s hs, fun hs => (Set.mem_singleton_iff.mp hs).symm ▸ zero_mem.mpr h⟩
    simp [count, he]
  · rw [if_neg h]
    have he : bounded r k n = ∅ := by
      ext s
      exact ⟨fun hs => h (zero_mem.mp (empty s hs ▸ hs)), False.elim⟩
    simp [count, he]

private theorem count_zero_root (k n : ℕ) : count 0 k n = if n = 0 then 1 else 0 := by
  apply count_only_empty
  intro s hs
  by_contra h
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨a, ha, ha', _⟩ := hs.2.2 x hx
  omega

private theorem count_zero_parts (r n : ℕ) : count r 0 n = if n = 0 then 1 else 0 := by
  apply count_only_empty
  exact fun s hs => Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs.1)

/-- Split the bounded multisets according to whether the largest allowed cube occurs. -/
private theorem bounded_step (r k n : ℕ) :
    bounded (r + 1) (k + 1) n = bounded r (k + 1) n ∪
      (if (r + 1) ^ 3 ≤ n then (fun s : Multiset ℕ => (r + 1) ^ 3 ::ₘ s) ''
        bounded (r + 1) k (n - (r + 1) ^ 3) else ∅) := by
  let c := (r + 1) ^ 3
  change _ = _ ∪ (if c ≤ n then (fun s : Multiset ℕ => c ::ₘ s) '' _ else ∅)
  ext s
  constructor
  · intro hs
    by_cases hc : c ∈ s
    · have hcn : c ≤ n := (Multiset.le_sum_of_mem hc).trans_eq hs.2.1
      right
      rw [if_pos hcn]
      refine ⟨s.erase c, ?_, Multiset.cons_erase hc⟩
      refine ⟨?_, ?_, fun x hx => hs.2.2 x (Multiset.mem_of_mem_erase hx)⟩
      · have hcard := congrArg Multiset.card (Multiset.cons_erase hc)
        rw [Multiset.card_cons] at hcard
        have := hs.1
        omega
      · have elim := Multiset.sum_erase hc
        rw [hs.2.1] at elim
        omega
    · left
      refine ⟨hs.1, hs.2.1, ?_⟩
      intro x hx
      obtain ⟨a, ha, har, he⟩ := hs.2.2 x hx
      have hne : a ≠ r + 1 := fun e => hc (by simpa only [he, e, c] using hx)
      exact ⟨a, ha, by omega, he⟩
  · intro h
    rcases h with h | h
    · exact ⟨h.1, h.2.1, fun x hx => by
        obtain ⟨a, ha, har, he⟩ := h.2.2 x hx
        exact ⟨a, ha, by omega, he⟩⟩
    · by_cases hcn : c ≤ n
      · rw [if_pos hcn] at h
        obtain ⟨t, ht, rfl⟩ := h
        refine ⟨by simpa only [Multiset.card_cons] using Nat.succ_le_succ ht.1, ?_, ?_⟩
        · rw [Multiset.sum_cons, ht.2.1, Nat.add_sub_of_le hcn]
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact ⟨r + 1, by omega, le_rfl, rfl⟩
          · exact ht.2.2 x hx
      · rw [if_neg hcn] at h
        exact h.elim

private theorem count_step (r k n : ℕ) :
    count (r + 1) (k + 1) n = count r (k + 1) n +
      if (r + 1) ^ 3 ≤ n then count (r + 1) k (n - (r + 1) ^ 3) else 0 := by
  let c := (r + 1) ^ 3
  let addCube (s : Multiset ℕ) := c ::ₘ s
  have hd : Disjoint (bounded r (k + 1) n) (addCube '' bounded (r + 1) k (n - c)) := by
    refine Set.disjoint_left.mpr fun s hs hs' => ?_
    obtain ⟨t, -, rfl⟩ := hs'
    obtain ⟨a, _, har, he⟩ := hs.2.2 c (Multiset.mem_cons_self _ _)
    have heq : r + 1 = a := (Nat.pow_left_strictMono (by decide : 3 ≠ 0)).injective he
    omega
  have hi : Function.Injective addCube := fun _ _ h => (Multiset.cons_inj_right _).mp h
  have he := bounded_step r k n
  change _ = _ ∪ (if c ≤ n then addCube '' _ else ∅) at he
  unfold count
  rw [he]
  change _ = (bounded r (k + 1) n).ncard + if c ≤ n then _ else 0
  by_cases h : c ≤ n
  · rw [if_pos h, if_pos h,
      Set.ncard_union_eq hd (bounded_finite ..) ((bounded_finite ..).image addCube),
      Set.ncard_image_of_injective _ hi]
  · simp [h]

private theorem counts_partitions {k n : ℕ} (hn : n ≤ 3145) :
    count 14 k n = {π : n.Partition | π.parts.card ≤ k ∧ ∀ x ∈ π.parts, ∃ a : ℕ, x = a ^ 3}.ncard := by
  unfold count
  refine Set.ncard_congr (fun s hs => asPartition s hs) ?_ ?_ ?_
  · intro s hs
    refine ⟨hs.1, ?_⟩
    intro x hx
    obtain ⟨a, _, _, ha⟩ := hs.2.2 x hx
    exact ⟨a, ha⟩
  · intro s t hs ht he
    exact congrArg Nat.Partition.parts he
  · intro π hπ
    have hb : π.parts ∈ bounded 14 k n := by
      refine ⟨hπ.1, π.parts_sum, ?_⟩
      intro x hx
      obtain ⟨a, rfl⟩ := hπ.2 x hx
      have ha : 0 < a := by
        by_contra! h
        have ha : a = 0 := by omega
        subst a
        exact (π.parts_pos hx).false
      have hau : a ≤ 14 := by
        by_contra! h
        have hlarge : 3375 ≤ a ^ 3 := Nat.pow_le_pow_left (show 15 ≤ a by omega) 3
        have hle := Nat.Partition.le_of_mem_parts hx
        omega
      exact ⟨a, ha, hau, rfl⟩
    exact ⟨π.parts, hb, Nat.Partition.ext rfl⟩

/-- The row of counts for the empty multiset up to sum `N`. -/
private def zeroRow (N : ℕ) : List ℕ := 1 :: List.replicate N 0

private def extendRow (w : ℕ) (old previous : List ℕ) : List ℕ :=
  old.zipWith (· + ·) (List.replicate w 0 ++ previous)

/-- Add one allowed cube to the table, processing the part bounds in increasing order. -/
private def update (w : ℕ) : List (List ℕ) → List ℕ → List (List ℕ)
  | [], _ => []
  | row :: rest, previous =>
    let new := extendRow w row previous
    new :: update w rest new

private def table (N K : ℕ) : ℕ → List (List ℕ)
  | 0 => List.replicate (K + 1) (zeroRow N)
  | r + 1 => zeroRow N :: update ((r + 1)^3) (table N K r).tail (zeroRow N)

private def rowOK (r k N : ℕ) (row : List ℕ) : Prop :=
  row.length = N + 1 ∧ ∀ n ≤ N, row[n]? = some (count r k n)

private def rowsOK (r N : ℕ) : ℕ → List (List ℕ) → Prop
  | _, [] => True
  | k, row :: rest => rowOK r k N row ∧ rowsOK r N (k + 1) rest

private theorem zeroRow_ok {r k N : ℕ} (h : ∀ n, count r k n = if n = 0 then 1 else 0) :
    rowOK r k N (zeroRow N) := by
  refine ⟨by simp [zeroRow], ?_⟩
  intro n hn
  rw [h]
  cases n with
  | zero => rfl
  | succ n => simp [zeroRow, show n < N by omega]

private theorem extendRow_ok {r k N : ℕ} {old prev : List ℕ}
    (hold : rowOK r (k + 1) N old) (hp : rowOK (r + 1) k N prev) :
    rowOK (r + 1) (k + 1) N (extendRow ((r + 1)^3) old prev) := by
  refine ⟨?_, ?_⟩
  · simp [extendRow, List.length_zipWith, hold.1, hp.1]
  · intro n hn
    unfold extendRow
    rw [List.getElem?_zipWith, hold.2 n hn, count_step]
    by_cases hw : (r + 1)^3 ≤ n
    · rw [if_pos hw, List.getElem?_append_right (by simpa using hw), List.length_replicate,
        hp.2 (n - (r + 1)^3) (by omega)]
    · have hlt : n < (r + 1)^3 := by omega
      rw [if_neg hw, List.getElem?_append_left (by simpa using hlt), List.getElem?_replicate,
        if_pos hlt]

private theorem update_ok (r N : ℕ) {k : ℕ} {old : List (List ℕ)} {prev : List ℕ}
    (hold : rowsOK r N (k + 1) old) (hp : rowOK (r + 1) k N prev) :
    rowsOK (r + 1) N (k + 1) (update ((r + 1)^3) old prev) := by
  induction old generalizing k prev with
  | nil => trivial
  | cons head rest ih =>
    have hnew := extendRow_ok hold.1 hp
    exact ⟨hnew, ih hold.2 hnew⟩

private theorem update_length (w : ℕ) (rows : List (List ℕ)) (prev : List ℕ) :
    (update w rows prev).length = rows.length := by
  induction rows generalizing prev with
  | nil => rfl
  | cons row rest ih => simp [update, ih]

private theorem table_length (N K r : ℕ) : (table N K r).length = K + 1 := by
  induction r with
  | zero => simp [table]
  | succ r ih => simp [table, update_length, List.length_tail, ih]

private theorem replicate_ok (N k len : ℕ) :
    rowsOK 0 N k (List.replicate len (zeroRow N)) := by
  induction len generalizing k with
  | zero => trivial
  | succ len ih =>
    simpa only [List.replicate_succ, rowsOK] using
      And.intro (zeroRow_ok (N := N) (count_zero_root k)) (ih (k + 1))

private theorem rowsOK_tail {r N k : ℕ} {rows : List (List ℕ)} (h : rowsOK r N k rows) :
    rowsOK r N (k + 1) rows.tail := by
  cases rows with
  | nil => trivial
  | cons row rest => exact h.2

private theorem table_ok (N K r : ℕ) : rowsOK r N 0 (table N K r) := by
  induction r with
  | zero => exact replicate_ok N 0 (K+1)
  | succ r ih =>
    have hz : rowOK (r+1) 0 N (zeroRow N) := zeroRow_ok (count_zero_parts (r+1))
    exact ⟨hz, update_ok r N (rowsOK_tail ih) hz⟩

private theorem rowsOK_getD {r N k : ℕ} {rows : List (List ℕ)} {j : ℕ}
    (h : rowsOK r N k rows) (hj : j < rows.length) : rowOK r (k + j) N (rows.getD j []) := by
  induction rows generalizing k j with
  | nil => simp at hj
  | cons row rest ih =>
    cases j with
    | zero => exact h.1
    | succ j =>
      have hr : j < rest.length := by simpa using hj
      have he : k + 1 + j = k + (j + 1) := by omega
      simpa only [he, List.getD_cons_succ] using ih h.2 hr

private def row (k : ℕ) : List ℕ := (table 3145 9 14).getD k []

private theorem row_sound {k : ℕ} (hk : k ≤ 9) : rowOK 14 k 3145 (row k) := by
  have hlen : k < (table 3145 9 14).length := by rw [table_length]; omega
  simpa only [row, zero_add] using rowsOK_getD (table_ok 3145 9 14) hlen

private def checkInterval (k l len : ℕ) : Bool :=
  (((row k).drop l).take len).all fun n => 5 ≤ n

private theorem interval_sound {k l len n : ℕ} (hk : k ≤ 9) (hn : n ≤ 3145)
    (hl : l ≤ n) (hu : n < l + len) (h : checkInterval k l len = true) :
    5 ≤ count 14 k n := by
  have hr := row_sound hk
  have hi : n - l < (((row k).drop l).take len).length := by
    rw [List.length_take, List.length_drop, hr.1]
    omega
  have hval : (row k)[n]'(by rw [hr.1]; omega) = count 14 k n := by
    have he := hr.2 n hn
    rwa [List.getElem?_eq_getElem (by rw [hr.1]; omega), Option.some.injEq] at he
  have hnum := of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hi))
  simpa only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hl, hval] using hnum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked : (row 9).getD 455 0 = 4 ∧
    checkInterval 9 456 254 = true ∧ checkInterval 8 709 2437 = true := by
  decide +kernel

end OMA.OeisA379399Certificate

/-- The counts are computed by adding each cube as an allowed part, with a bound on the number of parts. -/
theorem OMA.solution : OMA.R_oeis_a379399_R2.H2 := by
  open OMA.OeisA379399Certificate in
  refine ⟨?_, ?_, ?_⟩
  · change {π : (455 : ℕ).Partition | π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ a : ℕ, x = a ^ 3}.ncard = 4
    rw [← counts_partitions (by decide)]
    have h := (row_sound (k := 9) (by decide)).2 455 (by decide)
    simpa only [List.getD_eq_getElem?_getD, h, Option.getD_some] using checked.1
  · intro n hl hn
    change 5 ≤ {π : n.Partition | π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ a : ℕ, x = a ^ 3}.ncard
    rw [← counts_partitions (by omega)]
    exact interval_sound (by decide) (by omega) hl (by omega) checked.2.1
  · intro n hl hn
    rw [← counts_partitions hn]
    exact interval_sound (by decide) hn hl (by omega) checked.2.2
