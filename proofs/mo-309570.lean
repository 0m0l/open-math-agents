import OMAStatements.S_mo_309570
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Filter Finset Function

namespace OMA.S_mo_309570

private theorem reconstruction_correct (v f : Multiset ℕ) :
    (∀ g ∈ realize v f, g ∈ planeGraphs v.card ∧ g.1.signature = (v, f)) ∧
      ((realize v f).isSome ↔ ∃ g ∈ planeGraphs v.card, g.1.signature = (v, f)) := by
  constructor
  · intro g hg
    have h : realize v f = some g := by simpa using hg
    exact ⟨List.mem_of_find?_eq_some h, by simpa [realize] using List.find?_some h⟩
  · simp [realize, List.find?_isSome]

private theorem cutoff_card_mul_le_sum (s : Multiset ℕ) (k : ℕ) :
    ((s.filter (k < ·)).card) * (k + 1) ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : k < a
    · simp only [Multiset.filter_cons_of_pos (p := (k < ·)) s ha, Multiset.card_cons, Multiset.sum_cons,
        Nat.add_mul, Nat.one_mul]
      omega
    · simp only [Multiset.filter_cons_of_neg (p := (k < ·)) s ha, Multiset.sum_cons]
      omega

private theorem member_le_sum {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp at ha
  | cons b s ih =>
    rcases Multiset.mem_cons.mp ha with rfl | hs
    · simp
    · have := ih hs
      simp only [Multiset.sum_cons]
      omega

private abbrev BoundedMultiset (M : ℕ) :=
  {s : Multiset ℕ // s.card ≤ M ∧ s.sum ≤ M}

private abbrev MultisetEncoding (M k : ℕ) :=
  (Fin (k + 1) → Fin (M + 1)) × Fin (M + 1) × (Fin k → Fin (M + 1))

private def aboveList (k : ℕ) (s : Multiset ℕ) : List ℕ :=
  (s.filter (k < ·)).sort

private theorem aboveList_length {M k : ℕ} (h : M < (k + 1) * (k + 1))
    (s : BoundedMultiset M) : (aboveList k s.val).length ≤ k := by
  have hs := (cutoff_card_mul_le_sum s.val k).trans s.property.2
  have hk : (s.val.filter (k < ·)).card ≤ k := by
    by_contra! h'
    exact (not_le_of_gt h) ((Nat.mul_le_mul_right (k + 1) h').trans hs)
  simpa [aboveList] using hk

private def encodeMultiset (M k : ℕ) (s : BoundedMultiset M) : MultisetEncoding M k :=
  (fun i => ⟨s.val.count i.val, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.property.1)⟩,
    ⟨(aboveList k s.val).length, Nat.lt_succ_of_le (by
      simpa [aboveList] using (Multiset.card_le_card (Multiset.filter_le (k < ·) s.val)).trans s.property.1)⟩,
    fun i => ⟨((aboveList k s.val)[i.val]?).getD 0, Nat.lt_succ_of_le (by
      cases he : (aboveList k s.val)[i.val]? with
      | none => simp
      | some a =>
        have ha : a ∈ s.val := Multiset.mem_of_mem_filter (by
          simpa [aboveList] using List.mem_of_getElem? he)
        simpa using (member_le_sum ha).trans s.property.2)⟩)

private theorem encodeMultiset_injective {M k : ℕ} (h : M < (k + 1) * (k + 1)) :
    Injective (encodeMultiset M k) := by
  intro s t he
  have hs := aboveList_length h s
  have hlen : (aboveList k s.val).length = (aboveList k t.val).length :=
    congrArg (fun e : MultisetEncoding M k => e.2.1.val) he
  have hlarge : aboveList k s.val = aboveList k t.val := by
    apply List.ext_getElem hlen
    intro i hi hj
    have hp := congrArg (fun e : MultisetEncoding M k => (e.2.2 ⟨i, hi.trans_le hs⟩).val) he
    simpa [encodeMultiset, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hp
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro a
  by_cases ha : a ≤ k
  · exact congrArg (fun e : MultisetEncoding M k => (e.1 ⟨a, Nat.lt_succ_of_le ha⟩).val) he
  · have hk : k < a := by omega
    have hz := congrArg (fun l : List ℕ => (l : Multiset ℕ).count a) hlarge
    simpa [aboveList, Multiset.count_filter, hk] using hz

private theorem outcomes_mem {n : ℕ} {p : Signature × Finset (Key n)} :
    p ∈ outcomes n ↔ ∃ g ∈ planeGraphs n, (g.1.signature, isoClass g) = p := by
  classical
  simp [outcomes]

private theorem planeGraph_valid {n : ℕ} {g : PlaneGraph n} (hg : g ∈ planeGraphs n) :
    g.1.valid := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  simpa using (List.mem_filter.mp hd).2

private theorem unique_le {n k : ℕ} (h : 6 * n < (k + 1) * (k + 1)) :
    (uniquelyReconstructible n).card ≤ (6 * n + 1) ^ (4 * k + 4) := by
  classical
  let toSignature (p : uniquelyReconstructible n) :
      BoundedMultiset (6 * n) × BoundedMultiset (6 * n) := by
    refine (⟨p.val.1.1, ?_⟩, ⟨p.val.1.2, ?_⟩)
    all_goals
      have ho : p.val ∈ outcomes n := (Finset.mem_filter.mp p.property).1
      obtain ⟨g, hg, hgp⟩ := outcomes_mem.mp ho
      have hv := planeGraph_valid hg
      rw [← hgp]
      simp only [Drawing.valid] at hv
    · exact ⟨by simp [Drawing.signature, Drawing.vertexDegrees]; omega, hv.2.2.1⟩
    · exact ⟨by simp [Drawing.signature]; omega, hv.2.2.2.1⟩
  have hinj : Injective toSignature := by
    intro a b hab
    have hs : b.val.1 = a.val.1 := congrArg
      (fun p : BoundedMultiset (6 * n) × BoundedMultiset (6 * n) => (p.1.val, p.2.val)) hab.symm
    apply Subtype.ext
    exact Prod.ext hs.symm ((Finset.mem_filter.mp a.property).2 b.val
      (Finset.mem_filter.mp b.property).1 hs).symm
  let enc := Prod.map (encodeMultiset (6 * n) k) (encodeMultiset (6 * n) k)
  have hi : Injective (enc ∘ toSignature) :=
    ((encodeMultiset_injective h).prodMap (encodeMultiset_injective h)).comp hinj
  have hc := Fintype.card_le_of_injective _ hi
  let m := 6 * n + 1
  have hcard : Fintype.card (MultisetEncoding (6 * n) k) = m ^ (2 * k + 2) := by
    simp only [MultisetEncoding, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    change m ^ (k+1) * (m * m ^ k) = _
    calc
      _ = m ^ (k+1) * (m ^ 1 * m ^ k) := by simp
      _ = _ := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  simpa only [Fintype.card_coe, Fintype.card_prod, hcard, ← pow_add,
    show (2*k+2) + (2*k+2) = 4*k+4 by omega] using hc

private def wheelRim (q : ℕ) : List (Fin (3 * q + 1)) :=
  List.ofFn fun i : Fin (3 * q) => rim i

private def wheelInside (q : ℕ) : List (List (Fin (3 * q + 1))) :=
  List.ofFn fun i : Fin (3 * q) => [Fin.last (3 * q), rim (rimNext i), rim i]

private def blockVertex {q : ℕ} (i : Fin q) (j : Fin 3) : Fin (3 * q + 1) :=
  ⟨3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private def block {q : ℕ} (i : Fin q) : Ear (3 * q + 1) :=
  (blockVertex i 0, blockVertex i 1, blockVertex i 2)

private def mark {q : ℕ} (word : Fin q → Bool) (v : Fin (3 * q + 1)) : Bool :=
  if h : v.val / 3 < q then word ⟨v.val / 3, h⟩ else false

private def chosenEars {q : ℕ} (word : Fin q → Bool) : List (Ear (3 * q + 1)) :=
  faceEars (wheelRim q) (mark word)

private def chorded {q : ℕ} (word : Fin q → Bool) : Drawing (3 * q + 1) :=
  addEars (wheel (3 * q)) (wheelRim q) (wheelInside q) (chosenEars word)

private theorem wheelRim_get {q j : ℕ} (h : j < 3 * q) :
    (wheelRim q)[j]? = some (rim ⟨j, h⟩) := by
  simp [wheelRim, h]

private theorem mem_chosenEars {q : ℕ} (word : Fin q → Bool) (t : Ear (3 * q + 1)) :
    t ∈ chosenEars word ↔ ∃ i : Fin q, word i = true ∧ block i = t := by
  unfold chosenEars faceEars
  simp only [List.mem_filterMap, List.mem_range, wheelRim, List.length_ofFn,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have heval (i : Fin q) :
      (do
        let a ← (List.ofFn fun i : Fin (3 * q) => rim i)[3 * i.val]?
        let b ← (List.ofFn fun i : Fin (3 * q) => rim i)[3 * i.val + 1]?
        let c ← (List.ofFn fun i : Fin (3 * q) => rim i)[3 * i.val + 2]?
        if mark word b then some (a, b, c) else none) =
          if word i then some (block i) else none := by
    have hi : 3 * i.val + 2 < 3 * q := by have := i.isLt; omega
    change (do
        let a ← (wheelRim q)[3 * i.val]?
        let b ← (wheelRim q)[3 * i.val + 1]?
        let c ← (wheelRim q)[3 * i.val + 2]?
        if mark word b then some (a, b, c) else none) = _
    rw [wheelRim_get (by omega), wheelRim_get (by omega), wheelRim_get hi]
    have hd : (3 * i.val + 1) / 3 = i.val := by omega
    simp [block, blockVertex, rim, mark, hd, i.isLt]
  constructor
  · rintro ⟨j, hj, h⟩
    have hz := heval ⟨j, hj⟩
    rw [hz] at h
    by_cases hbit : word ⟨j, hj⟩ = true
    · exact ⟨⟨j, hj⟩, hbit, by simpa [hbit] using h⟩
    · simp [hbit] at h
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, i.isLt, by rw [heval i]; simp [hi]⟩

private theorem chosenEars_length {q : ℕ} (word : Fin q → Bool) :
    (chosenEars word).length ≤ q := by
  unfold chosenEars faceEars
  apply (List.length_filterMap_le _ _).trans
  simp [wheelRim, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private theorem rimNext_val {r : ℕ} (i : Fin r) :
    (rimNext i).val = if i.val + 1 < r then i.val + 1 else 0 := by
  by_cases h : i.val + 1 < r
  · simp [rimNext, h, Nat.mod_eq_of_lt]
  · have he : i.val + 1 = r := by have := i.isLt; omega
    simp [rimNext, he]

private theorem mem_wheel_darts {r : ℕ} {u v : Fin (r + 1)} :
    (u, v) ∈ (wheel r).darts ↔ ∃ i : Fin r,
      (u = rim i ∧ v = rim (rimNext i)) ∨
      (u = rim (rimNext i) ∧ v = rim i) ∨
      (u = Fin.last r ∧ v = rim i) ∨
      (u = rim i ∧ v = Fin.last r) := by
  simp [wheel, addDarts, Prod.mk.injEq]

private theorem chord_not_in_wheel {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    (blockVertex i 0, blockVertex i 2) ∉ (wheel (3 * q)).darts := by
  rw [mem_wheel_darts]
  rintro ⟨j, h | h | h | h⟩ <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp only [Fin.ext_iff, blockVertex, Fin.val_zero, Fin.val_two, Fin.val_castSucc,
      Fin.val_last, rim, rimNext_val] at h <;>
    (try split at h) <;> omega

private theorem wheelRim_nodup (q : ℕ) : (wheelRim q).Nodup := by
  rw [wheelRim, List.nodup_ofFn]
  intro i j h
  exact Fin.castSucc_injective _ h

private theorem mem_marks {n : ℕ} (mark : Fin n → Bool) : mark ∈ marks n := by
  induction n with
  | zero =>
    have he : mark = Fin.elim0 := funext fun i => i.elim0
    simp [marks, he]
  | succ n ih =>
    rw [marks, List.mem_flatMap]
    refine ⟨Fin.tail mark, ih _, ?_⟩
    have he := Fin.cons_self_tail mark
    cases hm : mark 0 <;> simp_all

private theorem chorded_mem_drawings {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool) :
    chorded word ∈ drawings (3 * q + 1) ((3 * q + 1) * (3 * q + 1)) := by
  have hw : wheel (3 * q) ∈ drawings (3 * q + 1) 0 := by
    simp [drawings, seeds, show 3 ≤ 3 * q by omega]
  have hg : chorded word ∈ grow (wheel (3 * q)) := by
    unfold grow
    apply List.mem_flatMap.mpr
    refine ⟨0, by simp [wheel], ?_⟩
    apply List.mem_append_right
    change chorded word ∈ growEars (wheel (3 * q)) (wheelRim q) (wheelInside q)
    unfold growEars
    apply List.mem_filterMap.mpr
    refine ⟨mark word, mem_marks _, ?_⟩
    have h : (wheelRim q).Nodup ∧
        ∀ ear ∈ chosenEars word, (ear.1, ear.2.2) ∉ (wheel (3 * q)).darts := by
      refine ⟨wheelRim_nodup q, ?_⟩
      intro t ht
      obtain ⟨i, _, rfl⟩ := (mem_chosenEars _ _).mp ht
      exact chord_not_in_wheel hq i
    change (if (wheelRim q).Nodup ∧
        (∀ ear ∈ chosenEars word, (ear.1, ear.2.2) ∉ (wheel (3 * q)).darts) then
        some (chorded word) else none) = some (chorded word)
    rw [if_pos h]
  have h₁ : chorded word ∈ drawings (3 * q + 1) 1 :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hw, hg⟩)
  generalize hn : (3 * q + 1) * (3 * q + 1) = n
  have hn' : 1 ≤ n := by
    rw [← hn]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  clear hn
  induction n, hn' using Nat.le_induction with
  | base => exact h₁
  | succ n _ ih => exact List.mem_append_left _ ih


private theorem rim_ne_center {r : ℕ} (i : Fin r) : rim i ≠ Fin.last r :=
  fun h => (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)

private theorem vertex_cases {r : ℕ} (v : Fin (r + 1)) :
    v = Fin.last r ∨ ∃ i : Fin r, rim i = v := by
  by_cases hv : v.val < r
  · exact Or.inr ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  · left
    apply Fin.ext
    have := v.isLt
    simp only [Fin.val_last]
    omega

private theorem wheel_spoke {r : ℕ} (i : Fin r) :
    (wheel r).graph.Adj (Fin.last r) (rim i) :=
  ⟨(rim_ne_center i).symm, mem_wheel_darts.mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
    mem_wheel_darts.mpr ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩

private theorem rimNext_eq_add_one {r : ℕ} [NeZero r] (hr : 1 < r) (i : Fin r) :
    rimNext i = i + 1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_eq_of_lt hr, rimNext]

private theorem wheel_rim_edge {r : ℕ} [NeZero r] (hr : 1 < r) (i : Fin r) :
    (wheel r).graph.Adj (rim i) (rim (i + 1)) := by
  rw [← rimNext_eq_add_one hr]
  refine ⟨?_, mem_wheel_darts.mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩,
    mem_wheel_darts.mpr ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  rw [rimNext_eq_add_one hr]
  intro he
  have hi : i = i + 1 := Fin.castSucc_injective _ he
  have h10 : (1 : Fin r) = 0 := add_left_cancel (hi.symm.trans (add_zero i).symm)
  have := congrArg Fin.val h10
  simp [Nat.mod_eq_of_lt hr] at this

private theorem wheel_rim_cycle {r : ℕ} [NeZero r] (hr : 1 < r) {i j : Fin r}
    (h : (SimpleGraph.cycleGraph r).Adj i j) : (wheel r).graph.Adj (rim i) (rim j) := by
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ r =>
      rcases SimpleGraph.cycleGraph_adj.mp h with h | h
      · have hi : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        rw [hi]
        exact (wheel_rim_edge hr j).symm
      · have hj : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        rw [hj]
        exact wheel_rim_edge hr i

private def after {r : ℕ} [NeZero r] (z : Fin r) (i : Fin (r - 1)) : Fin r :=
  z + (i.castLE (Nat.sub_le r 1) + 1)

private theorem after_offset_val {r : ℕ} [NeZero r] (hr : 1 < r) (i : Fin (r - 1)) :
    (i.castLE (Nat.sub_le r 1) + (1 : Fin r)).val = i.val + 1 := by
  have := i.isLt
  rw [Fin.val_add]
  simp [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (show i.val + 1 < r by omega)]

private theorem after_ne {r : ℕ} [NeZero r] (hr : 1 < r) (z : Fin r) (i : Fin (r - 1)) :
    after z i ≠ z := by
  intro he
  have he' : i.castLE (Nat.sub_le r 1) + (1 : Fin r) = 0 :=
    add_left_cancel (he.trans (add_zero z).symm)
  have hv := congrArg Fin.val he'
  rw [after_offset_val hr] at hv
  change i.val + 1 = 0 at hv
  omega

private theorem after_surjective {r : ℕ} [NeZero r] (hr : 1 < r) (z w : Fin r) (hw : w ≠ z) :
    ∃ i : Fin (r - 1), after z i = w := by
  have hn : (w - z).val ≠ 0 := by
    intro he
    apply hw
    exact sub_eq_zero.mp (Fin.ext he)
  have hlt := (w - z).isLt
  let i : Fin (r - 1) := ⟨(w - z).val - 1, by omega⟩
  have hi : i.castLE (Nat.sub_le r 1) + (1 : Fin r) = w - z := by
    apply Fin.ext
    rw [after_offset_val hr]
    change (w - z).val - 1 + 1 = (w - z).val
    omega
  exact ⟨i, by simp [after, hi, add_comm z]⟩

private theorem after_succ {r : ℕ} [NeZero r] (hr : 1 < r) (z : Fin r)
    {i j : Fin (r - 1)} (h : j.val = i.val + 1) :
    after z j = after z i + 1 := by
  have he : j.castLE (Nat.sub_le r 1) =
      i.castLE (Nat.sub_le r 1) + (1 : Fin r) := by
    apply Fin.ext
    simpa only [Fin.val_castLE, after_offset_val hr] using h
  simp [after, he, add_assoc]

private theorem wheel_threeConnected {r : ℕ} (hr : 3 ≤ r) : (wheel r).threeConnected := by
  let : NeZero r := ⟨by omega⟩
  refine ⟨by omega, ?_⟩
  intro removed hcard
  let survive : Set (Fin (r + 1)) := ↑(Finset.univ \ removed)
  change ((wheel r).graph.induce survive).Preconnected
  have hm (v : Fin (r + 1)) : v ∈ survive ↔ v ∉ removed := by simp [survive]
  by_cases hc : Fin.last r ∈ removed
  · have isRim (u : survive) : ∃ i : Fin r, rim i = u.val := by
      rcases vertex_cases u.val with he | hi
      · exact False.elim ((hm _).mp u.property (he.symm ▸ hc))
      · exact hi
    by_cases he : ∃ z : Fin r, rim z ∈ removed
    · obtain ⟨z, hz⟩ := he
      have nos (w : Fin r) (hw : w ≠ z) : rim w ∈ survive := by
        apply (hm _).mpr
        intro hwr
        have hzw : rim z ≠ rim w :=
          fun h => hw (Fin.castSucc_injective _ h).symm
        have hs : ({Fin.last r, rim z, rim w} : Finset _) ⊆ removed := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        have hn := (card_le_card hs).trans hcard
        simp [hzw, (rim_ne_center z).symm, (rim_ne_center w).symm] at hn
      let e : (SimpleGraph.pathGraph (r - 1)) →g (wheel r).graph.induce survive :=
        ⟨fun i => ⟨rim (after z i), nos _ (after_ne (by omega) _ _)⟩, by
          intro i j hij
          rw [SimpleGraph.pathGraph_adj] at hij
          rcases hij with hij | hij
          · change (wheel r).graph.Adj (rim (after z i)) (rim (after z j))
            rw [after_succ (by omega) z (show j.val = i.val + 1 by omega)]
            exact wheel_rim_edge (by omega) _
          · change (wheel r).graph.Adj (rim (after z i)) (rim (after z j))
            rw [after_succ (by omega) z (show i.val = j.val + 1 by omega)]
            exact (wheel_rim_edge (by omega) _).symm⟩
      apply (SimpleGraph.pathGraph_preconnected _).map e
      intro u
      obtain ⟨w, hw⟩ := isRim u
      have hn : w ≠ z := fun h => (hm _).mp u.property (hw ▸ (h.symm ▸ hz))
      obtain ⟨i, hi⟩ := after_surjective (by omega) z w hn
      exact ⟨i, Subtype.ext (by change rim (after z i) = u.val; rw [hi, hw])⟩
    · let e : SimpleGraph.cycleGraph r →g (wheel r).graph.induce survive :=
        ⟨fun i => ⟨rim i, (hm _).mpr (fun hi => he ⟨i, hi⟩)⟩,
          fun h => wheel_rim_cycle (by omega) h⟩
      apply SimpleGraph.cycleGraph_preconnected.map e
      intro u
      obtain ⟨i, hi⟩ := isRim u
      exact ⟨i, Subtype.ext hi⟩
  · let hub : survive := ⟨Fin.last r, (hm _).mpr hc⟩
    have connect (u : survive) : ((wheel r).graph.induce survive).Reachable hub u := by
      rcases vertex_cases u.val with hu | ⟨i, hi⟩
      · have he : u = hub := Subtype.ext hu
        rw [he]
      · apply SimpleGraph.Adj.reachable
        change (wheel r).graph.Adj (Fin.last r) u.val
        rw [← hi]
        exact wheel_spoke i
    intro u v
    exact (connect u).symm.trans (connect v)

private theorem vertexDegrees_sum {n : ℕ} (g : Drawing n) :
    g.vertexDegrees.sum = g.darts.card := by
  change (∑ v : Fin n, (g.darts.filter fun d => d.1 = v).card) = _
  exact (card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)).symm

private theorem addDarts_card_le {n : ℕ} (d : Finset (Fin n × Fin n)) (a b : Fin n) :
    (addDarts d a b).card ≤ d.card + 2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)

private theorem wheel_darts_card_le (r : ℕ) : (wheel r).darts.card ≤ 4 * r := by
  unfold wheel
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin r, 4 := by
      apply sum_le_sum
      intro i _
      exact (addDarts_card_le _ _ _).trans <|
        Nat.add_le_add_right (addDarts_card_le ∅ (Fin.last r) (rim i)) 2
    _ = _ := by simp [Nat.mul_comm]

private theorem chosenDarts_card_le {q : ℕ} (word : Fin q → Bool) :
    ((chosenEars word).toFinset.biUnion
      (fun (a, _, c) => addDarts ∅ a c)).card ≤ 2 * q := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ (chosenEars word).toFinset, 2 := by
      apply sum_le_sum
      rintro ⟨a, b, c⟩ _
      exact addDarts_card_le ∅ a c
    _ ≤ _ := by
      have h := (List.toFinset_card_le (chosenEars word)).trans (chosenEars_length word)
      simp
      omega

private theorem chorded_valid {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool) :
    (chorded word).valid := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have hw := wheel_threeConnected (r := 3 * q) (by omega)
    refine ⟨hw.1, fun s hs => (hw.2 s hs).mono ?_⟩
    intro u v h
    exact ⟨h.1, mem_union_left _ h.2.1, mem_union_left _ h.2.2⟩
  · rw [vertexDegrees_sum]
    have hu := card_union_le (s := (wheel (3 * q)).darts)
      (t := (chosenEars word).toFinset.biUnion (fun (a, _, c) => addDarts ∅ a c))
    have hw := wheel_darts_card_le (3 * q)
    have he := chosenDarts_card_le word
    change _ ≤ _
    exact hu.trans (by omega)
  · let boundary := (wheelRim q).filter
      (fun v => !((chosenEars word).any fun t => t.2.1 == v))
    have hf : boundary.length ≤ (wheelRim q).length := List.length_filter_le _ _
    have he := chosenEars_length word
    let triangle (t : Ear (3*q+1)) := [t.1, t.2.1, t.2.2]
    have sum_triangles (l : List (Ear (3*q+1))) :
        ((l.map triangle).map List.length).sum = 3 * l.length := by
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [ih]
        change 3 + 3 * l.length = 3 * (l.length + 1)
        omega
    have sum_inside : ((wheelInside q).map List.length).sum = 3 * (3 * q) := by
      rw [wheelInside, List.map_ofFn]
      change (List.ofFn (fun _ : Fin (3*q) => (3 : ℕ))).sum = _
      rw [List.ofFn_const]
      simp [Nat.mul_comm]
    change ((boundary :: ((chosenEars word).map triangle ++ wheelInside q)).map List.length).sum ≤ _
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      sum_triangles, sum_inside]
    have hl : (wheelRim q).length = 3*q := by simp [wheelRim]
    omega
  · have he := chosenEars_length word
    simp [chorded, addEars, wheelInside]
    omega


private def outerTriangle {q : ℕ} (hq : 2 ≤ q) : List (Fin (3 * q + 1)) :=
  [Fin.last (3 * q), rim (rimNext ⟨0, by omega⟩), rim ⟨0, by omega⟩]

private def sampleMap {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool) : PlaneGraph (3 * q + 1) :=
  (chorded word, outerTriangle hq)

private theorem sampleMap_mem {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool) :
    sampleMap hq word ∈ planeGraphs (3 * q + 1) := by
  apply List.mem_flatMap.mpr
  refine ⟨chorded word, List.mem_filter.mpr
    ⟨chorded_mem_drawings hq word, by simpa using chorded_valid hq word⟩, ?_⟩
  apply List.mem_map.mpr
  refine ⟨outerTriangle hq, ?_, rfl⟩
  simp only [chorded, addEars, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))

private theorem mem_chorded_darts {q : ℕ} (word : Fin q → Bool) {a b : Fin (3 * q + 1)} :
    (a, b) ∈ (chorded word).darts ↔ (a, b) ∈ (wheel (3 * q)).darts ∨
      ∃ i : Fin q, word i = true ∧
        ((a = blockVertex i 0 ∧ b = blockVertex i 2) ∨
          (a = blockVertex i 2 ∧ b = blockVertex i 0)) := by
  simp only [chorded, addEars, mem_union, mem_biUnion, List.mem_toFinset]
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact Or.inl h
    · obtain ⟨i, hi, rfl⟩ := (mem_chosenEars _ _).mp ht
      exact Or.inr ⟨i, hi, by simpa [block, addDarts] using h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨block i, (mem_chosenEars _ _).mpr ⟨i, hi, rfl⟩,
        by simpa [block, addDarts] using h⟩

private theorem chord_detect {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool) (i : Fin q) :
    (blockVertex i 0, blockVertex i 2) ∈ (chorded word).darts ↔ word i = true := by
  rw [mem_chorded_darts, or_iff_right (chord_not_in_wheel hq i)]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · have he := congrArg Fin.val h.1
      have hij : i = j := Fin.ext (by simp [blockVertex] at he; omega)
      simpa [hij] using hj
    · have he := congrArg Fin.val h.1
      simp [blockVertex] at he
      omega
  · intro h
    exact ⟨i, h, Or.inl ⟨rfl, rfl⟩⟩

private theorem no_dart_to_four {q : ℕ} (hq : 2 ≤ q) (word : Fin q → Bool)
    {a b : Fin (3 * q + 1)} (ha : a.val ≤ 1) (hb : b.val = 4) :
    (a, b) ∉ (chorded word).darts := by
  rw [mem_chorded_darts, mem_wheel_darts]
  rintro (⟨i, h | h | h | h⟩ | ⟨i, _, h | h⟩)
  all_goals
    have hi := i.isLt
    rcases h with ⟨he, hf⟩
    have h₁ := congrArg Fin.val he
    have h₂ := congrArg Fin.val hf
    simp only [blockVertex, rim, Fin.val_castSucc, Fin.val_last, rimNext_val,
      Fin.val_zero, Fin.val_two] at h₁ h₂
    (try split at h₁) <;> (try split at h₂) <;> omega

private theorem central_face {q : ℕ} (word : Fin q → Bool)
    {f : List (Fin (3 * q + 1))} (hf : f ∈ (chorded word).faces)
    (hc : Fin.last (3 * q) ∈ f) :
    ∃ i : Fin (3 * q), f = [Fin.last (3 * q), rim (rimNext i), rim i] := by
  simp only [chorded, addEars, List.mem_cons, List.mem_append, List.mem_map] at hf
  rcases hf with rfl | ⟨t, ht, rfl⟩ | hi
  · simp only [List.mem_filter, wheelRim, List.mem_ofFn] at hc
    obtain ⟨⟨i, hi⟩, _⟩ := hc
    exact False.elim (rim_ne_center i hi)
  · obtain ⟨i, _, rfl⟩ := (mem_chosenEars _ _).mp ht
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi := i.isLt
    rcases hc with h | h | h <;>
      have hv := congrArg Fin.val h <;>
      simp [blockVertex] at hv <;> omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
    exact ⟨i, rfl⟩

private theorem triangle_order {α : Type*} {z a b c d : α}
    (ha : a ≠ z) (hb : b ≠ z)
    (he : ([z, a, b] : Cycle α) = ([z, c, d] : Cycle α)) :
    a = c ∧ b = d := by
  obtain ⟨i, hi⟩ := Cycle.coe_eq_coe.mp he
  have hj : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have hh : ([z, a, b] : List α).rotate (i % 3) = [z, c, d] := by
    simpa only [← show ([z, a, b] : List α).length = 3 by rfl, List.rotate_mod] using hi
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hc with h | h | h <;> rw [h] at hh
  · simpa using hh
  · change [a,b,z] = [z,c,d] at hh
    exact False.elim (ha (List.cons.inj hh).1)
  · change [b,z,a] = [z,c,d] at hh
    exact False.elim (hb (List.cons.inj hh).1)

private theorem product_refl_embedding (α : Type*) :
    ((Equiv.refl α).prodCongr (Equiv.refl α)).toEmbedding =
      Function.Embedding.refl (α × α) := by
  apply DFunLike.ext
  intro x
  rfl

private theorem sampleKey_eq {q : ℕ} (hq : 2 ≤ q) {x y : Fin q → Bool}
    (e : Equiv.Perm (Fin (3 * q + 1)))
    (he : renamedKey (sampleMap hq x) e = renamedKey (sampleMap hq y) (Equiv.refl _)) :
    x = y := by
  let r := 3 * q
  let hub := Fin.last r
  let z : Fin r := ⟨0, by dsimp [r]; omega⟩
  let four : Fin (r + 1) := ⟨4, by dsimp [r]; omega⟩
  have hd : (chorded x).darts.map (e.prodCongr e).toEmbedding = (chorded y).darts := by
    simpa [renamedKey, sampleMap, product_refl_embedding] using congrArg Prod.fst he
  have hface : ([(e hub), e (rim (rimNext z)), e (rim z)] : Cycle (Fin (r+1))) =
      ([hub, rim (rimNext z), rim z] : Cycle (Fin (r+1))) := by
    exact congrArg (fun a => a.2.2) he
  have hz : (rimNext z).val = 1 := by
    rw [rimNext_val]
    simp [z, r, show 1 < 3 * q by omega]
  have ehub : e hub = hub := by
    have hm : e hub ∈ ([hub, rim (rimNext z), rim z] : Cycle (Fin (r+1))) := by
      rw [← hface, Cycle.mem_coe_iff]
      exact List.mem_cons_self
    simp only [Cycle.mem_coe_iff, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact h
    all_goals
      have hh : (e hub).val ≤ 1 := by
        rw [h]
        first | exact hz.le | exact Nat.zero_le _
      have hfour : e hub ≠ four := fun h => by
        rw [h] at hh
        exact (by decide : ¬ 4 ≤ 1) hh
      have hpre : e.symm four ≠ hub := by
        intro hv
        exact hfour (by simpa using (congrArg e hv).symm)
      obtain ⟨i, hi⟩ := (vertex_cases (e.symm four)).resolve_left hpre
      have hs : (hub, e.symm four) ∈ (chorded x).darts := by
        rw [← hi]
        exact (mem_chorded_darts x).mpr (Or.inl (wheel_spoke i).2.1)
      have hm' : (e hub, four) ∈ (chorded y).darts := by
        rw [← hd]
        exact Finset.mem_map.mpr ⟨_, hs, by simp⟩
      exact False.elim (no_dart_to_four hq y hh rfl hm')
  rw [ehub] at hface
  have rootOrder := triangle_order
    (fun h => rim_ne_center (rimNext z) (e.injective (h.trans ehub.symm)))
    (fun h => rim_ne_center z (e.injective (h.trans ehub.symm))) hface
  have step (i : Fin r) (hi : e (rim i) = rim i) :
      e (rim (rimNext i)) = rim (rimNext i) := by
    have hm : ([hub, e (rim (rimNext i)), e (rim i)] : Cycle (Fin (r+1))) ∈
        (renamedKey (sampleMap hq x) e).2.1 := by
      simp only [renamedKey, sampleMap, Multiset.mem_coe, List.mem_map]
      refine ⟨[hub, rim (rimNext i), rim i], ?_, by simp [ehub]⟩
      simp only [chorded, addEars, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [he] at hm
    simp only [renamedKey, sampleMap, Multiset.mem_coe, List.mem_map] at hm
    obtain ⟨f, hf, hcycle⟩ := hm
    have hfmap : f.map (Equiv.refl _) = f := List.map_id f
    rw [hfmap] at hcycle
    have hh : hub ∈ f := by
      rw [← Cycle.mem_coe_iff, hcycle, Cycle.mem_coe_iff]
      exact List.mem_cons_self
    obtain ⟨j, rfl⟩ := central_face y hf hh
    obtain ⟨hnext, hj⟩ := triangle_order
      (fun h => rim_ne_center (rimNext i) (e.injective (h.trans ehub.symm)))
      (fun h => rim_ne_center i (e.injective (h.trans ehub.symm))) hcycle.symm
    have hij : i = j := Fin.castSucc_injective _ (hi.symm.trans hj)
    simpa [← hij] using hnext
  have hfix : ∀ (k : ℕ) (hk : k < r), e (rim ⟨k,hk⟩) = rim ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact rootOrder.2
    | succ k ih =>
      intro hk
      have hlt : k < r := by omega
      have hn : rimNext (⟨k,hlt⟩ : Fin r) = ⟨k+1,hk⟩ := by
        apply Fin.ext
        simp [rimNext_val, hk]
      simpa only [hn] using step ⟨k,hlt⟩ (ih hlt)
  have he' : e = Equiv.refl _ := by
    apply Equiv.ext
    intro v
    rcases vertex_cases v with h | ⟨i, hi⟩
    · rw [h]
      exact ehub
    · simpa only [Equiv.refl_apply, ← hi] using hfix i.val i.isLt
  subst e
  simp [product_refl_embedding] at hd
  funext i
  have hmem : x i = true ↔ y i = true := by
    rw [← chord_detect hq x, ← chord_detect hq y, hd]
  exact Bool.eq_iff_iff.mpr hmem

private theorem outcomes_lower {q : ℕ} (hq : 2 ≤ q) :
    2 ^ q ≤ (outcomes (3 * q + 1)).card := by
  classical
  let embed (word : Fin q → Bool) : outcomes (3 * q + 1) :=
    ⟨((chorded word).signature, isoClass (sampleMap hq word)),
      outcomes_mem.mpr ⟨_, sampleMap_mem hq word, rfl⟩⟩
  have hi : Injective embed := by
    intro x y h
    have hh := congrArg (fun p : outcomes (3*q+1) => p.val.2) h
    change isoClass (sampleMap hq x) = isoClass (sampleMap hq y) at hh
    have hm : renamedKey (sampleMap hq y) (Equiv.refl _) ∈ isoClass (sampleMap hq y) :=
      mem_image_of_mem _ (mem_univ _)
    rw [← hh] at hm
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hm
    exact sampleKey_eq hq e he
  simpa using Fintype.card_le_of_injective _ hi


private theorem pow_two_large {k : ℕ} (hk : 20 ≤ k) : 256 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem small_probability {k : ℕ} (hk : 20 ≤ k) :
    uniquenessProbability (3 * (2^k * 2^k) + 1) ≤ (1 / 2 : ℝ) := by
  let s : ℕ := 2^k
  let q := s*s
  let n := 3*q+1
  let c := 5*s
  have hs : 256 * (k + 1) ≤ s := pow_two_large hk
  have hs' : 3 ≤ s := by omega
  have hq : 2 ≤ q := by dsimp [q]; nlinarith
  have hcut : 6*n < (c+1)*(c+1) := by
    dsimp only [n,q,c]
    nlinarith
  have hM : 6*n + 1 ≤ 2^(2*k+5) := by
    rw [pow_add, Nat.mul_comm 2 k, pow_mul]
    change 6 * (3 * (s*s) + 1) + 1 ≤ (2^k)^2 * 32
    change 6 * (3 * (s*s) + 1) + 1 ≤ s^2 * 32
    nlinarith
  have hexp : (2*k+5)*(4*c+4) + 1 ≤ q := by
    have h₁ : 4*c+4 ≤ 24*s := by dsimp [c]; omega
    have h₂ : (2*k+5)*24 + 1 ≤ s := by omega
    calc
      (2*k+5)*(4*c+4) + 1 ≤ (2*k+5)*(24*s) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _
      _ ≤ ((2*k+5)*24 + 1)*s := by
        rw [← Nat.mul_assoc]
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ q := Nat.mul_le_mul_right _ h₂
  have hnum := unique_le hcut
  have hden := outcomes_lower hq
  have hratio : 2 * (uniquelyReconstructible n).card ≤ (outcomes n).card := by
    calc
      2 * (uniquelyReconstructible n).card ≤ 2 * (6*n+1)^(4*c+4) :=
        Nat.mul_le_mul_left _ hnum
      _ ≤ 2 * (2^(2*k+5))^(4*c+4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM _)
      _ = 2^((2*k+5)*(4*c+4)+1) := by rw [pow_succ 2 ((2*k+5)*(4*c+4)), pow_mul, Nat.mul_comm 2]
      _ ≤ 2^q := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ (outcomes n).card := hden
  have hpos : (0 : ℝ) < (outcomes n).card := by
    exact_mod_cast (Nat.two_pow_pos q).trans_le hden
  have hratio' : (2 : ℝ) * (uniquelyReconstructible n).card ≤ (outcomes n).card := by
    exact_mod_cast hratio
  change uniquenessProbability n ≤ _
  rw [uniquenessProbability, div_le_iff₀ hpos]
  linarith

private theorem not_usual_uniqueness :
    ¬ Filter.Tendsto uniquenessProbability Filter.atTop (nhds 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    h.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))
  let k := N + 20
  have hk : 20 ≤ k := by omega
  have hs := pow_two_large hk
  have hn : N ≤ 3 * (2^k * 2^k) + 1 := by
    have h₁ : N ≤ 2^k := by
      have hk' : k = N + 20 := rfl
      omega
    have h₂ : 1 ≤ 2^k := Nat.two_pow_pos k
    have h₃ := Nat.mul_le_mul_left (2^k) h₂
    omega
  exact (not_lt_of_ge (small_probability hk)) (hN _ hn)

end OMA.S_mo_309570

theorem OMA.solution : type_of% @OMA.S_mo_309570.main :=
  ⟨OMA.S_mo_309570.reconstruction_correct, OMA.S_mo_309570.not_usual_uniqueness⟩
