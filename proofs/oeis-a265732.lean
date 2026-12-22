import OMAStatements.S_oeis_a265732

/-! The finite enumerations agree after filtering by the smaller cutoff.
They have unbounded lengths because each sufficiently large power of two
is the sum of two identical powers of two. -/

open OMA.S_oeis_a265732

private theorem trimRange {s n N : ℕ} (h : n ≤ N) (f : ℕ → List α)
    (hf : ∀ i, s + n ≤ i → f i = []) :
    (List.range' s N).flatMap f = (List.range' s n).flatMap f := by
  rw [show N = n + (N-n) by omega, ← List.range'_append_1, List.flatMap_append]
  have hn : (List.range' (s+n) (N-n)).flatMap f = [] :=
    List.flatMap_eq_nil_iff.mpr fun i hi => hf i (List.left_le_of_mem_range' hi)
  rw [hn, List.append_nil]

private def block (M m e : ℕ) : List ℕ :=
  (List.range' 2 (Nat.sqrt M - 1)).flatMap fun b =>
    if b^e ≤ m then [b^e] else []

private lemma block_map (M m e : ℕ) :
    (((List.range' 2 (Nat.sqrt M - 1)).map fun b => b^e).filter (· ≤ m)) = block M m e := by
  unfold block
  generalize List.range' 2 (Nat.sqrt M - 1) = l
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : x^e ≤ m <;> simp [h, ih]

private lemma block_filter (M m e : ℕ) (h : m ≤ M) :
    (block M M e).filter (· ≤ m) = block M m e := by
  unfold block
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro b _
  by_cases hb : b^e ≤ m
  · simp [hb, hb.trans h]
  · by_cases hb' : b^e ≤ M <;> simp [hb, hb']

private lemma block_shrink (M m e : ℕ) (h : m ≤ M) (he : 2 ≤ e) :
    block M m e = block m m e := by
  apply trimRange (Nat.sub_le_sub_right (Nat.sqrt_le_sqrt h) 1)
  intro b hb
  have hpos : 1 ≤ b := by omega
  have hpow : ¬ b^e ≤ m := by
    intro hbm
    have hs := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hpos he).trans hbm)
    omega
  simp [hpow]

private lemma block_vanish (M m e : ℕ) (he : Nat.log 2 m < e) : block M m e = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro b hb
  have hbase : 2 ≤ b := List.left_le_of_mem_range' hb
  have hpow : ¬ b^e ≤ m := by
    intro hbm
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hbase e).trans hbm)
    omega
  simp [hpow]

private lemma powers_filter {m M : ℕ} (h : m ≤ M) :
    (powerValuesUpTo M).filter (· ≤ m) = powerValuesUpTo m := by
  unfold powerValuesUpTo
  simp_rw [block_map]
  rw [List.filter_append, List.filter_flatMap]
  congr 1
  · by_cases hp : 1 ≤ m
    · simp [hp, hp.trans h]
    · by_cases hP : 1 ≤ M <;> simp [hp, hP]
  · simp_rw [block_filter M m _ h]
    rw [trimRange (s := 2) (n := Nat.log 2 m - 1)
      (Nat.sub_le_sub_right (Nat.log_mono_right h) 1) (block M m) (fun e he => block_vanish _ _ _ (by omega))]
    apply List.flatMap_congr
    exact fun e he => block_shrink _ _ _ h (List.left_le_of_mem_range' he)

private def row (p : List ℕ) (x : ℕ) (ys : List ℕ) : List ℕ :=
  ys.flatMap fun y => List.replicate (p.count (x+y)) (x+y)

private def sums (p : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => row p x (x::xs) ++ sums p xs

private lemma sums_tails (p l : List ℕ) :
    (l.tails.flatMap fun t => match t with
      | [] => []
      | x::_ => row p x t) = sums p l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.tails_cons, List.flatMap_cons, ih, sums]

private lemma row_filter (p : List ℕ) (m x : ℕ) (ys : List ℕ) :
    (row p x ys).filter (· ≤ m) =
      row (p.filter (· ≤ m)) x (ys.filter (· ≤ m)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x+y ≤ m
    · have hy : y ≤ m := by omega
      simp [row, h, hy, List.count_filter (p := fun z : ℕ => decide (z ≤ m)) (by simpa using h)] at ih ⊢
      exact ih
    · have hc : (p.filter (· ≤ m)).count (x+y) = 0 :=
        List.count_eq_zero.mpr (by simp [h])
      by_cases hy : y ≤ m <;> simp [row, h, hy, hc] at ih ⊢ <;> exact ih

private lemma row_large (p : List ℕ) (m x : ℕ) (hx : m < x) (ys : List ℕ) :
    row (p.filter (· ≤ m)) x ys = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro y _
  have h : ¬ x+y ≤ m := by omega
  have hc : (p.filter (· ≤ m)).count (x+y) = 0 := List.count_eq_zero.mpr (by simp [h])
  simp [hc]

private lemma sums_filter (p : List ℕ) (m : ℕ) (l : List ℕ) :
    (sums p l).filter (· ≤ m) =
      sums (p.filter (· ≤ m)) (l.filter (· ≤ m)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [sums, List.filter_append, row_filter, ih]
    by_cases hx : x ≤ m
    · simp [hx, sums]
    · simp [hx, row_large p m x (by omega)]

private lemma terms_as_sums (m : ℕ) : termsUpTo m =
    (sums (powerValuesUpTo m) (powerValuesUpTo m)).mergeSort := by
  exact congrArg (fun z : List ℕ => z.mergeSort) (sums_tails (powerValuesUpTo m) _)

private lemma terms_filter {m M : ℕ} (h : m ≤ M) :
    (termsUpTo M).filter (· ≤ m) = termsUpTo m := by
  rw [terms_as_sums, terms_as_sums]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact (List.sortedLE_mergeSort.pairwise).filter _
  · exact List.sortedLE_mergeSort.pairwise
  · apply ((List.mergeSort_perm _ _).filter _).trans
    rw [sums_filter, powers_filter h]
    exact (List.mergeSort_perm _ _).symm

private lemma power_mem {b e m : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e) (h : b^e ≤ m) :
    b^e ∈ powerValuesUpTo m := by
  have hs := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right (by omega : 1 ≤ b) he).trans h)
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left hb e).trans h)
  unfold powerValuesUpTo
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨e, List.mem_range'.mpr ⟨e-2, by omega, by omega⟩, ?_⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨b, List.mem_range'.mpr ⟨b-2, by omega, by omega⟩, rfl⟩, by simpa using h⟩

private lemma double_mem (p l : List ℕ) {v : ℕ} (h : v ∈ l) (h₂ : v+v ∈ p) :
    v+v ∈ sums p l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨v, by simp, ?_⟩
      simp [List.mem_replicate, List.count_eq_zero, h₂]
    · exact List.mem_append_right _ (ih ht)

private lemma large_term (m : ℕ) :
    ∃ M, m < M ∧ M ∈ termsUpTo M := by
  let e := m+2
  let v := 2^e
  have h : v + v = 2^(e+1) := by simp [v, pow_succ, Nat.mul_two]
  refine ⟨v+v, ?_, ?_⟩
  · have hbig := Nat.lt_two_pow_self (n := e)
    dsimp [v, e] at *; omega
  · rw [terms_as_sums, List.mem_mergeSort]
    apply double_mem
    · exact power_mem (by decide) (by dsimp [e]; omega) (Nat.le_add_right v v)
    · rw [h]; exact power_mem (by decide) (by dsimp [e]; omega) le_rfl

private lemma lengths (i : ℕ) : ∃ m, i < (termsUpTo m).length := by
  suffices h : ∀ k, ∃ m, k ≤ (termsUpTo m).length from h (i+1)
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨M, hM, hp⟩ := large_term m
    refine ⟨M, ?_⟩
    have hf := terms_filter hM.le
    have hlt : ((termsUpTo M).filter (· ≤ m)).length < (termsUpTo M).length := by
      by_contra! hh
      have eq := (List.filter_sublist (p := fun z : ℕ => decide (z ≤ m)) (l := termsUpTo M)).eq_of_length_le hh
      have := List.filter_eq_self.mp eq M hp
      simp at this
      omega
    rw [hf] at hlt; omega

private lemma cut_index {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (i x m : ℕ)
    (hx : l[i]? = some x) :
    (l.filter (· ≤ m))[i]? = if x ≤ m then some x else none := by
  induction l generalizing i with
  | nil => simp at hx
  | cons a l ih =>
    have ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    by_cases h : a ≤ m
    · cases i with
      | zero => simp at hx; simp [h, ← hx]
      | succ i => simpa [h] using ih ht i (by simpa using hx)
    · have hn : l.filter (· ≤ m) = [] := List.filter_eq_nil_iff.mpr (fun y hy => by
        have := ha y hy; simpa using (by omega : ¬ y ≤ m))
      have hax : a ≤ x := by
        rcases List.mem_cons.mp (List.mem_of_getElem? hx) with eq | hx'
        · omega
        · exact ha x hx'
      simp [h, hn, show ¬ x ≤ m by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a265732.main := by
  classical
  choose c hc using lengths
  let a := fun n : ℕ => (termsUpTo (c (n-1)))[n-1]'(hc (n-1))
  refine ⟨a, ?_⟩
  intro n m _
  let i := n-1
  let M := max m (c i)
  have hsort : (termsUpTo M).Pairwise (· ≤ ·) := by
    rw [terms_as_sums]; exact List.sortedLE_mergeSort.pairwise
  have hlen : i < (termsUpTo M).length := by
    have he := terms_filter (le_max_right m (c i))
    have hh := List.length_filter_le (fun z : ℕ => decide (z ≤ c i)) (termsUpTo M)
    rw [he] at hh; exact (hc i).trans_le hh
  let x := (termsUpTo M)[i]'hlen
  have hx : (termsUpTo M)[i]? = some x := List.getElem?_eq_getElem hlen
  have hcut := cut_index hsort i x (c i) hx
  rw [terms_filter (le_max_right m (c i)), List.getElem?_eq_getElem (hc i)] at hcut
  have heq : a n = x := by
    split at hcut <;> simp_all [a, i]
  change (termsUpTo m)[i]? = _
  rw [heq, ← terms_filter (le_max_left m (c i))]
  exact cut_index hsort i x m hx
