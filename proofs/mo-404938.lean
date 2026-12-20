import OMAStatements.S_mo_404938

namespace OMA.P_mo_404938

open OMA.S_mo_404938

/-! ## 1. Part 1: Schur-Functor Multilinear Projection and `k = 1` Collapse -/

private theorem foldl_add_zero {α : Type} (l : List α) (f : α → Nat) (hf : ∀ a ∈ l, f a = 0) :
    ∀ acc : Nat, l.foldl (fun s a => s + f a) acc = acc := by
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, hf x List.mem_cons_self, Nat.add_zero]
    exact ih (fun a ha => hf a (List.mem_cons_of_mem x ha)) acc

private theorem part1_single (μ : MultiPartition 1) :
    (∀ v : List Nat, lltInv 1 μ v = 0) ∧
    (∀ d : Nat, d ≠ 0 → lltStdCoeff 1 μ d = 0) := by
  have hinv : ∀ v : List Nat, lltInv 1 μ v = 0 := by
    intro v
    unfold lltInv
    apply foldl_add_zero
    intro b₁ _
    have hflt : (tupleBoxes 1 μ).filter (fun b₂ =>
        isAttacking b₁ b₂ && decide (entryAt 1 μ v b₂ < entryAt 1 μ v b₁)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b₂ _
      rcases b₁ with ⟨i₁, r₁, c₁⟩
      rcases b₂ with ⟨i₂, r₂, c₂⟩
      have hi1 : i₁.val = 0 := by omega
      have hi2 : i₂.val = 0 := by omega
      simp only [isAttacking, hi1, hi2, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.or_self,
        Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    rw [hflt]; rfl
  refine ⟨hinv, ?_⟩
  intro d hd
  unfold lltStdCoeff
  have hflt : (allLists (totalSize 1 μ) (totalSize 1 μ)).filter
      (fun v => isSYT 1 μ v && (lltInv 1 μ v == d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v _
    rw [hinv v]
    have hbeq : (0 == d) = false := beq_false_of_ne (Ne.symm hd)
    simp only [hbeq, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  rw [hflt]; rfl

private theorem hasWeight_ones_eq_isMultilinear (n : Nat) (v : List Nat) :
    hasWeight n (fun _ => 1) v = isMultilinear n v := by
  unfold hasWeight isMultilinear
  have hrange : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]; rfl
  rw [← hrange, List.all_map]
  rfl

private theorem count_ge_two_of_dup (v : List Nat) {i j : Nat}
    (hij : i < j) (hj : j < v.length) (heq : v.getD i 0 = v.getD j 0) :
    2 ≤ v.count (v.getD i 0) := by
  induction v generalizing i j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at heq ⊢
        simp only [List.length_cons] at hj
        have hmem : a ∈ xs := by
          have hj' : j' < xs.length := by omega
          have hget : xs[j'] = a := by
            have := List.getElem?_eq_getElem hj'
            rw [this, Option.getD_some] at heq
            exact heq.symm
          rw [← hget]
          exact List.getElem_mem hj'
        have hpos : 1 ≤ xs.count a := List.count_pos_iff.mpr hmem
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD, List.getElem?_cons_succ] at heq ⊢
        simp only [List.length_cons] at hj
        have hih := ih (by omega : i' < j') (by omega : j' < xs.length) heq
        simp only [List.getD] at hih
        simp only [List.count_cons]
        split <;> omega

private theorem getD_ne_of_multilinear {n : Nat} {v : List Nat}
    (hlen : v.length = n)
    (halt : v.all (fun x => decide (x < n)) = true)
    (hml : isMultilinear n v = true)
    {p₁ p₂ : Nat} (hp₁ : p₁ < n) (hp₂ : p₂ < n) (hne : p₁ ≠ p₂) :
    v.getD p₁ 0 ≠ v.getD p₂ 0 := by
  intro heq
  have hlt1 : v.getD p₁ 0 < n := by
    have hmem : v.getD p₁ 0 ∈ v := by
      have hp1' : p₁ < v.length := by omega
      simp only [List.getD, List.getElem?_eq_getElem hp1', Option.getD_some]
      exact List.getElem_mem hp1'
    exact of_decide_eq_true (List.all_eq_true.mp halt _ hmem)
  have hcnt1 : v.count (v.getD p₁ 0) = 1 := by
    have hmem : v.getD p₁ 0 ∈ List.range n := List.mem_range.mpr hlt1
    have h := List.all_eq_true.mp hml _ hmem
    exact beq_iff_eq.mp h
  by_cases h12 : p₁ < p₂
  · have h2 := count_ge_two_of_dup v h12 (by omega) heq
    omega
  · have h21 : p₂ < p₁ := by omega
    have h2 := count_ge_two_of_dup v h21 (by omega) heq.symm
    rw [heq] at hcnt1
    omega

private theorem mem_partBoxes_iff (μ : Partition) (r c : Nat) :
    (r, c) ∈ partBoxes μ ↔ r < μ.rows.length ∧ c < rowLen μ r := by
  simp only [partBoxes, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r', hr', c', hc', hpair⟩
    cases hpair
    exact ⟨hr', hc'⟩
  · rintro ⟨hr, hc⟩
    exact ⟨r, hr, c, hc, rfl⟩

private theorem mem_tupleBoxes_iff (k : Nat) (μ : MultiPartition k) (i : Fin k) (r c : Nat) :
    (i, r, c) ∈ tupleBoxes k μ ↔ r < (μ i).rows.length ∧ c < rowLen (μ i) r := by
  simp only [tupleBoxes, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i', rc, hrc, hpair⟩
    cases hpair
    exact (mem_partBoxes_iff (μ i) r c).mp hrc
  · rintro ⟨hr, hc⟩
    exact ⟨i, (r, c), (mem_partBoxes_iff (μ i) r c).mpr ⟨hr, hc⟩, rfl⟩

private theorem idxOf_ne_of_ne {α : Type} [BEq α] [LawfulBEq α] (l : List α) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : l.idxOf a ≠ l.idxOf b := by
  intro heq
  have h1 : l[l.idxOf a]'(List.idxOf_lt_length_of_mem ha) = a := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have h2 : l[l.idxOf b]'(List.idxOf_lt_length_of_mem hb) = b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  apply hne
  rw [← h1, ← h2]
  congr 1

private theorem part1_multilinear (k : Nat) (μ : MultiPartition k) (d : Nat) :
    lltCoeff k (totalSize k μ) μ (fun _ => 1) d = lltStdCoeff k μ d := by
  unfold lltCoeff lltStdCoeff
  congr 1
  apply List.filter_congr
  intro v _
  rw [hasWeight_ones_eq_isMultilinear]
  suffices h : (isSSYT k (totalSize k μ) μ v && isMultilinear (totalSize k μ) v) = isSYT k μ v by
    rw [h]
  unfold isSSYT isSYT
  by_cases hlen : (v.length == totalSize k μ) = true
  · by_cases halt : v.all (fun x => decide (x < totalSize k μ)) = true
    · by_cases hml : isMultilinear (totalSize k μ) v = true
      · simp only [hlen, halt, hml, Bool.true_and, Bool.and_true]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, Bool.and_eq_true]
        constructor
        · intro h b hb
          rcases h b hb with ⟨hR, hD⟩
          refine ⟨?_, hD⟩
          rcases b with ⟨i, r, c⟩
          dsimp only at hR ⊢
          split
          · rename_i hc1
            rw [if_pos hc1] at hR
            have hle : entryAt k μ v (i, r, c) ≤ entryAt k μ v (i, r, c + 1) :=
              of_decide_eq_true hR
            have hmem1 : (i, r, c) ∈ tupleBoxes k μ := hb
            have hr : r < (μ i).rows.length := ((mem_tupleBoxes_iff k μ i r c).mp hb).1
            have hmem2 : (i, r, c + 1) ∈ tupleBoxes k μ :=
              (mem_tupleBoxes_iff k μ i r (c + 1)).mpr ⟨hr, hc1⟩
            have hidx1 : (tupleBoxes k μ).idxOf (i, r, c) < totalSize k μ :=
              List.idxOf_lt_length_of_mem hmem1
            have hidx2 : (tupleBoxes k μ).idxOf (i, r, c + 1) < totalSize k μ :=
              List.idxOf_lt_length_of_mem hmem2
            have hidxne : (tupleBoxes k μ).idxOf (i, r, c) ≠ (tupleBoxes k μ).idxOf (i, r, c + 1) :=
              idxOf_ne_of_ne (tupleBoxes k μ) hmem1 hmem2 (by intro hpair; cases hpair)
            have hne := getD_ne_of_multilinear (beq_iff_eq.mp hlen) halt hml hidx1 hidx2 hidxne
            exact decide_eq_true (Nat.lt_of_le_of_ne hle hne)
          · rfl
        · intro h b hb
          rcases h b hb with ⟨hR, hD⟩
          refine ⟨?_, hD⟩
          rcases b with ⟨i, r, c⟩
          dsimp only at hR ⊢
          split
          · rename_i hc1
            rw [if_pos hc1] at hR
            exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true hR))
          · rfl
      · simp only [hml, Bool.and_false, Bool.false_and]
    · simp only [halt, Bool.and_false, Bool.false_and]
  · simp only [hlen, Bool.false_and]

/-! ## 2. Partition Row-Length, Removal, and Conjugate Infrastructure -/

private theorem antitone_getD {l : List Nat} (hant : IsAntitone l) :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → l.getD r₂ 0 ≤ l.getD r₁ 0 := by
  induction l with
  | nil => intro r₁ r₂ _; exact Nat.le_refl 0
  | cons a rest ih =>
    intro r₁ r₂ hle
    cases r₁ with
    | zero =>
      cases r₂ with
      | zero => exact Nat.le_refl _
      | succ r₂' =>
        cases rest with
        | nil =>
          simp only [List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
          exact Nat.zero_le _
        | cons b bs =>
          have h1 : (b :: bs).getD r₂' 0 ≤ (b :: bs).getD 0 0 := ih hant.2 (Nat.zero_le r₂')
          simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h1 ⊢
          exact Nat.le_trans h1 hant.1
    | succ r₁' =>
      cases r₂ with
      | zero => omega
      | succ r₂' =>
        cases rest with
        | nil =>
          simp only [List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
          exact Nat.le_refl 0
        | cons b bs =>
          exact ih hant.2 (Nat.le_of_succ_le_succ hle)

private theorem rowLen_antitone (μ : Partition) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    rowLen μ r₂ ≤ rowLen μ r₁ :=
  antitone_getD μ.antitone h

private theorem rowLen_pos_iff (μ : Partition) (r : Nat) :
    0 < rowLen μ r ↔ r < μ.rows.length := by
  unfold rowLen
  by_cases hr : r < μ.rows.length
  · simp only [List.getD, List.getElem?_eq_getElem hr, Option.getD_some, hr, iff_true]
    exact μ.pos _ (List.getElem_mem hr)
  · have hnone : μ.rows[r]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hr)
    simp only [List.getD, hnone, Option.getD_none, hr, iff_false]
    omega

private theorem rowLen_eq_zero_of_ge (μ : Partition) {r : Nat} (h : μ.rows.length ≤ r) :
    rowLen μ r = 0 := by
  have hnot : ¬ (0 < rowLen μ r) := fun hp => Nat.not_lt_of_ge h ((rowLen_pos_iff μ r).mp hp)
  omega

private theorem partition_ext {μ ν : Partition} (h : ∀ r : Nat, rowLen μ r = rowLen ν r) : μ = ν := by
  cases μ with
  | mk r1 p1 a1 =>
    cases ν with
    | mk r2 p2 a2 =>
      suffices hlist : r1 = r2 by subst hlist; rfl
      have hlen : r1.length = r2.length := by
        by_cases hne : r1.length = r2.length
        · exact hne
        · by_cases hlt : r1.length < r2.length
          · have hpos : 0 < rowLen ⟨r2, p2, a2⟩ r1.length := (rowLen_pos_iff ⟨r2, p2, a2⟩ r1.length).mpr hlt
            have hz : rowLen ⟨r1, p1, a1⟩ r1.length = 0 := rowLen_eq_zero_of_ge ⟨r1, p1, a1⟩ (Nat.le_refl _)
            have := h r1.length
            omega
          · have hlt2 : r2.length < r1.length := by omega
            have hpos : 0 < rowLen ⟨r1, p1, a1⟩ r2.length := (rowLen_pos_iff ⟨r1, p1, a1⟩ r2.length).mpr hlt2
            have hz : rowLen ⟨r2, p2, a2⟩ r2.length = 0 := rowLen_eq_zero_of_ge ⟨r2, p2, a2⟩ (Nat.le_refl _)
            have := h r2.length
            omega
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have hi := h i
      simp only [rowLen, List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Option.getD_some] at hi
      exact hi

private theorem getD_decRow_of_antitone :
    ∀ (l : List Nat) (r : Nat),
      IsAntitone l → l.getD (r + 1) 0 < l.getD r 0 →
      ∀ r' : Nat, (decRow l r).getD r' 0 = if r' = r then l.getD r 0 - 1 else l.getD r' 0
  | [], r, _, hlt, _ => by
      simp only [List.getD, List.getElem?_nil, Option.getD_none] at hlt
      omega
  | a :: rest, 0, hant, hlt, r' => by
      simp only [decRow]
      by_cases ha1 : a ≤ 1
      · rw [if_pos ha1]
        have hrest_zero : ∀ k : Nat, rest.getD k 0 = 0 := by
          intro k
          cases rest with
          | nil => rfl
          | cons b bs =>
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hlt
            have hle := antitone_getD hant.2 (Nat.zero_le k)
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hle ⊢
            omega
        cases r' with
        | zero =>
          rw [if_pos rfl, hrest_zero 0]
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hlt ⊢
          omega
        | succ r'' =>
          rw [if_neg (Nat.succ_ne_zero r'')]
          rw [hrest_zero (r'' + 1)]
          exact (hrest_zero r'').symm
      · rw [if_neg ha1]
        cases r' with
        | zero => rw [if_pos rfl]; rfl
        | succ r'' => rw [if_neg (Nat.succ_ne_zero r'')]; rfl
  | a :: rest, r + 1, hant, hlt, r' => by
      simp only [decRow]
      have hant_rest : IsAntitone rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hant.2
      cases r' with
      | zero => rw [if_neg (Ne.symm (Nat.succ_ne_zero r))]; rfl
      | succ r'' =>
        have ih := getD_decRow_of_antitone rest r hant_rest hlt r''
        simp only [List.getD, List.getElem?_cons_succ] at ih ⊢
        by_cases heq : r'' = r
        · subst heq; rw [if_pos rfl] at ih; rw [if_pos rfl]; exact ih
        · have hne : r'' + 1 ≠ r + 1 := by omega
          rw [if_neg heq] at ih
          rw [if_neg hne]
          exact ih

private theorem rowLen_removeBox (μ : Partition) (r c : Nat) (hrem : isRemovable μ r c = true) (r' : Nat) :
    rowLen (removeBox μ r c hrem) r' = if r' = r then rowLen μ r - 1 else rowLen μ r' := by
  have hlt : μ.rows.getD (r + 1) 0 < μ.rows.getD r 0 := by
    simp only [isRemovable, rowLen, Bool.and_eq_true] at hrem
    exact of_decide_eq_true hrem.2
  exact getD_decRow_of_antitone μ.rows r μ.antitone hlt r'

private theorem removeBox_len_le (μ : Partition) (r c : Nat) (hrem : isRemovable μ r c = true) :
    (removeBox μ r c hrem).rows.length ≤ μ.rows.length := by
  by_cases h0 : (removeBox μ r c hrem).rows.length = 0
  · omega
  · have hpos : 0 < rowLen (removeBox μ r c hrem) ((removeBox μ r c hrem).rows.length - 1) :=
      (rowLen_pos_iff _ _).mpr (by omega)
    rw [rowLen_removeBox] at hpos
    have hpos' : 0 < rowLen μ ((removeBox μ r c hrem).rows.length - 1) := by
      by_cases heq : (removeBox μ r c hrem).rows.length - 1 = r
      · rw [heq]; rw [if_pos heq] at hpos; omega
      · rw [if_neg heq] at hpos; exact hpos
    have hlt := (rowLen_pos_iff μ _).mp hpos'
    omega

private theorem isRemovable_iff (μ : Partition) (r c : Nat) :
    isRemovable μ r c = true ↔ c + 1 = rowLen μ r ∧ rowLen μ (r + 1) < rowLen μ r := by
  simp only [isRemovable, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isAddable_iff (μ : Partition) (r c : Nat) :
    isAddable μ r c = true ↔ c = rowLen μ r ∧ (r = 0 ∨ rowLen μ r < rowLen μ (r - 1)) := by
  simp only [isAddable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

/-! ## 3. Part 2: Fock-Space Weight Formula, BKW Defect Duality, and Large-`e` Collapse -/

private theorem boxRes_lt {e : Nat} (he : 2 ≤ e) (r c : Nat) :
    0 ≤ boxRes e r c ∧ boxRes e r c < (e : Int) := by
  unfold boxRes
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem boxRes_succ_col {e : Nat} (he : 2 ≤ e) (r c : Nat) :
    boxRes e r (c + 1) = ((((boxRes e r c).toNat + 1) % e : Nat) : Int) := by
  have ⟨hnn, hlt⟩ := boxRes_lt he r c
  unfold boxRes at hnn hlt ⊢
  have hcast : (((((c : Int) - (r : Int)) % (e : Int)).toNat + 1 : Nat) : Int) =
      ((c : Int) - (r : Int)) % (e : Int) + 1 := by omega
  rw [Int.natCast_emod, hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; omega

private theorem boxRes_pred_row {e : Nat} {r : Nat} (hr : 0 < r) (c : Nat) :
    boxRes e (r - 1) c = boxRes e r (c + 1) := by
  unfold boxRes
  congr 1; omega

private theorem boxRes_succ_row {e : Nat} (he : 2 ≤ e) (r c : Nat) :
    boxRes e (r + 1) c = ((((boxRes e r c).toNat + e - 1) % e : Nat) : Int) := by
  have ⟨hnn, hlt⟩ := boxRes_lt he r c
  unfold boxRes at hnn hlt ⊢
  have hcast : (((((c : Int) - (r : Int)) % (e : Int)).toNat + e - 1 : Nat) : Int) =
      ((c : Int) - (r : Int)) % (e : Int) + ((e : Int) - 1) := by omega
  rw [Int.natCast_emod, hcast, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have heq : (c : Int) - ((r + 1 : Nat) : Int) + (e : Int) = (c : Int) - (r : Int) + ((e : Int) - 1) := by omega
  rw [← heq, Int.add_emod_right]

private theorem boxRes_pred_col {e : Nat} (r : Nat) {c : Nat} (hc : 0 < c) :
    boxRes e r (c - 1) = boxRes e (r + 1) c := by
  unfold boxRes
  congr 1; omega

private theorem filter_range_extend {n m : Nat} (hnm : n ≤ m) (f : Nat → Bool)
    (hzero : ∀ r, n ≤ r → r < m → f r = false) :
    ((List.range m).filter f).length = ((List.range n).filter f).length := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst hn; rfl
  | succ k ih =>
    by_cases hle : n ≤ k
    · rw [List.range_succ, List.filter_append, List.length_append]
      have hk : f k = false := hzero k hle (Nat.lt_succ_self k)
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
      exact ih hle (fun r hr1 hr2 => hzero r hr1 (Nat.lt_succ_of_lt hr2))
    · have hnk : n = k + 1 := by omega
      subst hnk; rfl

private theorem countAddable_extend (e : Nat) (μ : Partition) (res : Int) (pred : Nat → Bool)
    {M : Nat} (hM : μ.rows.length + 1 ≤ M) :
    countAddable e μ res pred =
      ((List.range M).filter (fun r => pred r && isAddable μ r (rowLen μ r) && (boxRes e r (rowLen μ r) == res))).length := by
  unfold countAddable
  symm
  apply filter_range_extend hM
  intro r hr _
  have h0 : rowLen μ r = 0 := rowLen_eq_zero_of_ge μ (by omega)
  have h1 : rowLen μ (r - 1) = 0 := rowLen_eq_zero_of_ge μ (by omega)
  have hnot : isAddable μ r (rowLen μ r) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases (isAddable_iff μ r (rowLen μ r)).mp h with ⟨_, h0' | hlt⟩
    · omega
    · omega
  simp only [hnot, Bool.and_false, Bool.false_and]

private theorem countRemovable_extend (e : Nat) (μ : Partition) (res : Int) (pred : Nat → Bool)
    {M : Nat} (hM : μ.rows.length ≤ M) :
    countRemovable e μ res pred =
      ((List.range M).filter (fun r => pred r && isRemovable μ r (rowLen μ r - 1) && (boxRes e r (rowLen μ r - 1) == res))).length := by
  unfold countRemovable
  symm
  apply filter_range_extend hM
  intro r hr _
  have h0 : rowLen μ r = 0 := rowLen_eq_zero_of_ge μ hr
  have hnot : isRemovable μ r (rowLen μ r - 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases (isRemovable_iff μ r (rowLen μ r - 1)).mp h with ⟨_, hlt⟩
    omega
  simp only [hnot, Bool.and_false, Bool.false_and]

private theorem filter_length_as_foldl {α : Type} (l : List α) (f : α → Bool) :
    ((l.filter f).length : Int) = l.foldl (fun acc x => acc + if f x then (1 : Int) else 0) 0 := by
  have hgen : ∀ (acc : Int),
      acc + ((l.filter f).length : Int) = l.foldl (fun s x => s + if f x then (1 : Int) else 0) acc := by
    induction l with
    | nil => intro acc; simp only [List.filter_nil, List.length_nil, List.foldl_nil]; omega
    | cons a xs ih =>
      intro acc
      simp only [List.filter_cons, List.foldl_cons]
      cases hfa : f a with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have := ih (acc + 1)
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        exact ih acc
  have := hgen 0
  omega

private theorem foldl_int_add_const {α : Type} (l : List α) (f : α → Int) (c : Int) :
    l.foldl (fun acc x => acc + f x) c = c + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing c with
  | nil => simp only [List.foldl_nil, Int.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (c + f x), ih (0 + f x)]
    omega

private theorem foldl_int_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self]
    rw [foldl_int_add_const xs f, foldl_int_add_const xs g, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_int_zero {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self, Int.add_zero]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem foldl_int_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  have hgen : ∀ (a b : Int),
      l.foldl (fun acc x => acc + (f x + g x)) (a + b) =
      l.foldl (fun acc x => acc + f x) a + l.foldl (fun acc x => acc + g x) b := by
    induction l with
    | nil => intro a b; rfl
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons]
      have h1 : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
      rw [h1, ih]
  exact hgen 0 0

private theorem foldl_int_sub {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 =
    l.foldl (fun acc x => acc + (f x - g x)) 0 := by
  have hgen : ∀ (a b : Int),
      l.foldl (fun acc x => acc + f x) a - l.foldl (fun acc x => acc + g x) b =
      l.foldl (fun acc x => acc + (f x - g x)) (a - b) := by
    induction l with
    | nil => intro a b; rfl
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [ih (a + f x) (b + g x)]
      congr 1; omega
  exact hgen 0 0

private theorem foldl_range_single {M : Nat} (k : Nat) (hk : k < M) (v : Int) :
    (List.range M).foldl (fun acc i => acc + if i = k then v else 0) 0 = v := by
  induction M with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hkm : k = m
    · subst hkm
      rw [if_pos rfl]
      rw [foldl_int_zero (List.range k) _ (fun i hi => by
        have hlt := List.mem_range.mp hi
        rw [if_neg (Nat.ne_of_lt hlt)])]
      omega
    · rw [if_neg (Ne.symm hkm), Int.add_zero]
      exact ih (by omega)

private theorem foldl_range_support2 {M : Nat} {a b : Nat} (ha : a < M) (hb : b < M) (hab : a ≠ b)
    (f : Nat → Int) (hzero : ∀ r < M, r ≠ a → r ≠ b → f r = 0) :
    (List.range M).foldl (fun acc r => acc + f r) 0 = f a + f b := by
  have hcongr : (List.range M).foldl (fun acc r => acc + f r) 0 =
      (List.range M).foldl (fun acc r => acc + ((if r = a then f a else 0) + (if r = b then f b else 0))) 0 := by
    apply foldl_int_congr
    intro r hr
    have hrM := List.mem_range.mp hr
    by_cases hra : r = a
    · subst hra; rw [if_pos rfl, if_neg hab, Int.add_zero]
    · by_cases hrb : r = b
      · subst hrb; rw [if_neg hra, if_pos rfl, Int.zero_add]
      · rw [if_neg hra, if_neg hrb, Int.add_zero, hzero r hrM hra hrb]
  rw [hcongr, foldl_int_add, foldl_range_single a ha (f a), foldl_range_single b hb (f b)]

private theorem foldl_range_support3 {M : Nat} {a b c : Nat} (ha : a < M) (hb : b < M) (hc : c < M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Nat → Int) (hzero : ∀ r < M, r ≠ a → r ≠ b → r ≠ c → f r = 0) :
    (List.range M).foldl (fun acc r => acc + f r) 0 = f a + f b + f c := by
  have hcongr : (List.range M).foldl (fun acc r => acc + f r) 0 =
      (List.range M).foldl (fun acc r => acc +
        (((if r = a then f a else 0) + (if r = b then f b else 0)) + (if r = c then f c else 0))) 0 := by
    apply foldl_int_congr
    intro r hr
    have hrM := List.mem_range.mp hr
    by_cases hra : r = a
    · subst hra; rw [if_pos rfl, if_neg hab, if_neg hac, Int.add_zero, Int.add_zero]
    · by_cases hrb : r = b
      · subst hrb; rw [if_neg hra, if_pos rfl, if_neg hbc, Int.zero_add, Int.add_zero]
      · by_cases hrc : r = c
        · subst hrc; rw [if_neg hra, if_neg hrb, if_pos rfl, Int.add_zero, Int.zero_add]
        · rw [if_neg hra, if_neg hrb, if_neg hrc, Int.add_zero, Int.add_zero, hzero r hrM hra hrb hrc]
  rw [hcongr, foldl_int_add, foldl_int_add,
      foldl_range_single a ha (f a), foldl_range_single b hb (f b), foldl_range_single c hc (f c)]

private theorem countAddable_split (e : Nat) (μ : Partition) (res : Int) (r0 : Nat) :
    countAddable e μ res (fun _ => true) =
      countAddable e μ res (fun r' => decide (r' < r0)) +
      (if r0 ≤ μ.rows.length ∧ isAddable μ r0 (rowLen μ r0) = true ∧ boxRes e r0 (rowLen μ r0) = res then 1 else 0) +
      countAddable e μ res (fun r' => decide (r0 < r')) := by
  let M := max (μ.rows.length + 1) (r0 + 1)
  have hM : μ.rows.length + 1 ≤ M := Nat.le_max_left _ _
  have hr0M : r0 < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self r0) (Nat.le_max_right _ _)
  rw [countAddable_extend e μ res _ hM, countAddable_extend e μ res _ hM, countAddable_extend e μ res _ hM]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_add]
  rw [filter_length_as_foldl, filter_length_as_foldl, filter_length_as_foldl]
  have hmid : (((if r0 ≤ μ.rows.length ∧ isAddable μ r0 (rowLen μ r0) = true ∧ boxRes e r0 (rowLen μ r0) = res then 1 else 0) : Nat) : Int) =
      (List.range M).foldl (fun acc r' => acc +
        if r' = r0 then (if isAddable μ r' (rowLen μ r') = true ∧ boxRes e r' (rowLen μ r') = res then (1 : Int) else 0) else 0) 0 := by
    have hsingle := foldl_range_single (M := M) r0 hr0M
      (if isAddable μ r0 (rowLen μ r0) = true ∧ boxRes e r0 (rowLen μ r0) = res then (1 : Int) else 0)
    rw [foldl_int_congr (List.range M)
      (fun r' => if r' = r0 then (if isAddable μ r' (rowLen μ r') = true ∧ boxRes e r' (rowLen μ r') = res then (1 : Int) else 0) else 0)
      (fun r' => if r' = r0 then (if isAddable μ r0 (rowLen μ r0) = true ∧ boxRes e r0 (rowLen μ r0) = res then (1 : Int) else 0) else 0)
      (fun r' _ => by by_cases h : r' = r0 <;> simp only [h, ↓reduceIte])]
    rw [hsingle]
    by_cases hle : r0 ≤ μ.rows.length
    · by_cases ha : isAddable μ r0 (rowLen μ r0) = true ∧ boxRes e r0 (rowLen μ r0) = res
      · simp only [hle, ha, and_self, ↓reduceIte]; rfl
      · simp only [hle, ha, and_false, ↓reduceIte]; rfl
    · have hnot : ¬ (isAddable μ r0 (rowLen μ r0) = true) := by
        intro ha
        rcases (isAddable_iff μ r0 (rowLen μ r0)).mp ha with ⟨_, h0 | hlt⟩
        · omega
        · have h0' : rowLen μ (r0 - 1) = 0 := rowLen_eq_zero_of_ge μ (by omega)
          omega
      simp only [hle, hnot, false_and, ↓reduceIte]; rfl
  rw [hmid, ← foldl_int_add, ← foldl_int_add]
  apply foldl_int_congr
  intro r' _
  by_cases hlt : r' < r0
  · have hne : r' ≠ r0 := by omega
    have hgt : ¬ (r0 < r') := by omega
    simp only [Bool.true_and, decide_eq_true hlt, decide_eq_false hgt, Bool.false_and, hne, ↓reduceIte]
    cases isAddable μ r' (rowLen μ r') <;> cases (boxRes e r' (rowLen μ r') == res) <;> rfl
  · by_cases heq : r' = r0
    · subst heq
      have hirr : ¬ (r' < r') := Nat.lt_irrefl r'
      simp only [Bool.true_and, decide_eq_false hirr, Bool.false_and, ↓reduceIte]
      by_cases hcond : isAddable μ r' (rowLen μ r') = true ∧ boxRes e r' (rowLen μ r') = res
      · simp only [hcond.1, hcond.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]; rfl
      · have hbool : (isAddable μ r' (rowLen μ r') && (boxRes e r' (rowLen μ r') == res)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact hcond hb
        simp only [hbool, hcond, ↓reduceIte, Bool.false_eq_true]; rfl
    · have hgt : r0 < r' := by omega
      simp only [Bool.true_and, decide_eq_false hlt, decide_eq_true hgt, Bool.false_and, heq, ↓reduceIte]
      cases isAddable μ r' (rowLen μ r') <;> cases (boxRes e r' (rowLen μ r') == res) <;> rfl

private theorem countRemovable_split (e : Nat) (μ : Partition) (res : Int) (r0 : Nat) :
    countRemovable e μ res (fun _ => true) =
      countRemovable e μ res (fun r' => decide (r' < r0)) +
      (if r0 < μ.rows.length ∧ isRemovable μ r0 (rowLen μ r0 - 1) = true ∧ boxRes e r0 (rowLen μ r0 - 1) = res then 1 else 0) +
      countRemovable e μ res (fun r' => decide (r0 < r')) := by
  let M := max μ.rows.length (r0 + 1)
  have hM : μ.rows.length ≤ M := Nat.le_max_left _ _
  have hr0M : r0 < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self r0) (Nat.le_max_right _ _)
  rw [countRemovable_extend e μ res _ hM, countRemovable_extend e μ res _ hM, countRemovable_extend e μ res _ hM]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_add]
  rw [filter_length_as_foldl, filter_length_as_foldl, filter_length_as_foldl]
  have hmid : (((if r0 < μ.rows.length ∧ isRemovable μ r0 (rowLen μ r0 - 1) = true ∧ boxRes e r0 (rowLen μ r0 - 1) = res then 1 else 0) : Nat) : Int) =
      (List.range M).foldl (fun acc r' => acc +
        if r' = r0 then (if isRemovable μ r' (rowLen μ r' - 1) = true ∧ boxRes e r' (rowLen μ r' - 1) = res then (1 : Int) else 0) else 0) 0 := by
    have hsingle := foldl_range_single (M := M) r0 hr0M
      (if isRemovable μ r0 (rowLen μ r0 - 1) = true ∧ boxRes e r0 (rowLen μ r0 - 1) = res then (1 : Int) else 0)
    rw [foldl_int_congr (List.range M)
      (fun r' => if r' = r0 then (if isRemovable μ r' (rowLen μ r' - 1) = true ∧ boxRes e r' (rowLen μ r' - 1) = res then (1 : Int) else 0) else 0)
      (fun r' => if r' = r0 then (if isRemovable μ r0 (rowLen μ r0 - 1) = true ∧ boxRes e r0 (rowLen μ r0 - 1) = res then (1 : Int) else 0) else 0)
      (fun r' _ => by by_cases h : r' = r0 <;> simp only [h, ↓reduceIte])]
    rw [hsingle]
    by_cases hlt : r0 < μ.rows.length
    · by_cases hr : isRemovable μ r0 (rowLen μ r0 - 1) = true ∧ boxRes e r0 (rowLen μ r0 - 1) = res
      · simp only [hlt, hr, and_self, ↓reduceIte]; rfl
      · simp only [hlt, hr, and_false, ↓reduceIte]; rfl
    · have hnot : ¬ (isRemovable μ r0 (rowLen μ r0 - 1) = true) := by
        intro hr
        rcases (isRemovable_iff μ r0 (rowLen μ r0 - 1)).mp hr with ⟨_, hlt'⟩
        have h0 := rowLen_eq_zero_of_ge μ (Nat.le_of_not_lt hlt)
        omega
      simp only [hlt, hnot, false_and, ↓reduceIte]; rfl
  rw [hmid, ← foldl_int_add, ← foldl_int_add]
  apply foldl_int_congr
  intro r' _
  by_cases hlt : r' < r0
  · have hne : r' ≠ r0 := by omega
    have hgt : ¬ (r0 < r') := by omega
    simp only [Bool.true_and, decide_eq_true hlt, decide_eq_false hgt, Bool.false_and, hne, ↓reduceIte]
    cases isRemovable μ r' (rowLen μ r' - 1) <;> cases (boxRes e r' (rowLen μ r' - 1) == res) <;> rfl
  · by_cases heq : r' = r0
    · subst heq
      have hirr : ¬ (r' < r') := Nat.lt_irrefl r'
      simp only [Bool.true_and, decide_eq_false hirr, Bool.false_and, ↓reduceIte]
      by_cases hcond : isRemovable μ r' (rowLen μ r' - 1) = true ∧ boxRes e r' (rowLen μ r' - 1) = res
      · simp only [hcond.1, hcond.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]; rfl
      · have hbool : (isRemovable μ r' (rowLen μ r' - 1) && (boxRes e r' (rowLen μ r' - 1) == res)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact hcond hb
        simp only [hbool, hcond, ↓reduceIte, Bool.false_eq_true]; rfl
    · have hgt : r0 < r' := by omega
      simp only [Bool.true_and, decide_eq_false hlt, decide_eq_true hgt, Bool.false_and, heq, ↓reduceIte]
      cases isRemovable μ r' (rowLen μ r' - 1) <;> cases (boxRes e r' (rowLen μ r' - 1) == res) <;> rfl

private theorem degNode_add_codegNode {e : Nat} (he : 2 ≤ e) (μ : Partition) (r c : Nat)
    (hrem : isRemovable μ r c = true) :
    degNode e μ r c + codegNode e μ r c =
      (countAddable e μ (boxRes e r c) (fun _ => true) : Int) -
      (countRemovable e μ (boxRes e r c) (fun _ => true) : Int) + 1 := by
  rcases (isRemovable_iff μ r c).mp hrem with ⟨hc, hlt⟩
  have hrlt : r < μ.rows.length := (rowLen_pos_iff μ r).mp (by omega)
  have hcr : rowLen μ r - 1 = c := by omega
  have hadd_ne : boxRes e r (rowLen μ r) ≠ boxRes e r c := by
    rw [← hc, boxRes_succ_col he r c]
    have ⟨hnn, hlt_e⟩ := boxRes_lt he r c
    intro heq
    have h1 : (((boxRes e r c).toNat + 1) % e) = (boxRes e r c).toNat := by omega
    by_cases hlast : (boxRes e r c).toNat + 1 < e
    · rw [Nat.mod_eq_of_lt hlast] at h1; omega
    · have htop : (boxRes e r c).toNat + 1 = e := by omega
      rw [htop, Nat.mod_self] at h1; omega
  have ha := countAddable_split e μ (boxRes e r c) r
  have hr := countRemovable_split e μ (boxRes e r c) r
  rw [if_neg (by intro h; exact hadd_ne h.2.2)] at ha
  rw [if_pos ⟨hrlt, by rw [hcr]; exact hrem, by rw [hcr]⟩] at hr
  unfold degNode codegNode
  dsimp only
  omega

private theorem resCount_as_foldl (e : Nat) (ν : Partition) (i : Nat) {M : Nat} (hM : ν.rows.length ≤ M) :
    resCount e ν i =
      (List.range M).foldl (fun acc r =>
        acc + ((List.range (rowLen ν r)).filter (fun c => boxRes e r c == (i : Int))).length) 0 := by
  have hlen_eq : resCount e ν i =
      (List.range ν.rows.length).foldl (fun acc r =>
        acc + ((List.range (rowLen ν r)).filter (fun c => boxRes e r c == (i : Int))).length) 0 := by
    have hgen : ∀ (l : List Nat) (acc : Nat),
        acc + ((l.flatMap (fun r => (List.range (rowLen ν r)).map (fun c => (r, c)))).filter
          (fun rc => boxRes e rc.1 rc.2 == (i : Int))).length =
        l.foldl (fun s r => s + ((List.range (rowLen ν r)).filter (fun c => boxRes e r c == (i : Int))).length) acc := by
      intro l
      induction l with
      | nil => intro acc; simp only [List.flatMap_nil, List.filter_nil, List.length_nil, List.foldl_nil, Nat.add_zero]
      | cons r rs ih =>
        intro acc
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.foldl_cons]
        rw [List.filter_map, List.length_map]
        have hcomp : ((fun rc : Nat × Nat => boxRes e rc.1 rc.2 == (i : Int)) ∘ fun c => (r, c)) =
            (fun c => boxRes e r c == (i : Int)) := rfl
        rw [hcomp, ← Nat.add_assoc, ih]
    unfold resCount partBoxes
    simpa only [Nat.zero_add] using hgen (List.range ν.rows.length) 0
  rw [hlen_eq]
  induction M with
  | zero =>
    have h0 : ν.rows.length = 0 := Nat.eq_zero_of_le_zero hM
    rw [h0]
  | succ k ih =>
    by_cases hle : ν.rows.length ≤ k
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [rowLen_eq_zero_of_ge ν hle]
      simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero]
      exact ih hle
    · have heq : ν.rows.length = k + 1 := by omega
      rw [heq]

private theorem resCount_removeBox (e : Nat) (μ : Partition) (r0 c0 : Nat)
    (hrem : isRemovable μ r0 c0 = true) (i : Nat) :
    (resCount e μ i : Int) =
      (resCount e (removeBox μ r0 c0 hrem) i : Int) + (if boxRes e r0 c0 = (i : Int) then 1 else 0) := by
  let μ' := removeBox μ r0 c0 hrem
  rcases (isRemovable_iff μ r0 c0).mp hrem with ⟨hc0, hlt0⟩
  have hr0 : r0 < μ.rows.length := (rowLen_pos_iff μ r0).mp (by omega)
  have h1 := resCount_as_foldl e μ i (Nat.le_refl _)
  have h2 := resCount_as_foldl e μ' i (removeBox_len_le μ r0 c0 hrem)
  have hcast : ∀ (l : List Nat) (f : Nat → Nat),
      ((l.foldl (fun acc r => acc + f r) 0 : Nat) : Int) = l.foldl (fun acc r => acc + (f r : Int)) 0 := by
    intro l f
    have hgen : ∀ (a : Nat), ((l.foldl (fun acc r => acc + f r) a : Nat) : Int) =
        l.foldl (fun acc r => acc + (f r : Int)) (a : Int) := by
      induction l with
      | nil => intro a; rfl
      | cons x xs ih =>
        intro a; simp only [List.foldl_cons]; rw [← Int.natCast_add]; exact ih (a + f x)
    exact hgen 0
  rw [h1, h2, hcast, hcast]
  suffices hsub : (List.range μ.rows.length).foldl (fun acc r =>
      acc + (((List.range (rowLen μ r)).filter (fun c => boxRes e r c == (i : Int))).length : Int)) 0 -
    (List.range μ.rows.length).foldl (fun acc r =>
      acc + (((List.range (rowLen μ' r)).filter (fun c => boxRes e r c == (i : Int))).length : Int)) 0 =
    if boxRes e r0 c0 = (i : Int) then 1 else 0 by omega
  rw [foldl_int_sub]
  have hcongr : (List.range μ.rows.length).foldl (fun acc r =>
      acc + ((((List.range (rowLen μ r)).filter (fun c => boxRes e r c == (i : Int))).length : Int) -
             (((List.range (rowLen μ' r)).filter (fun c => boxRes e r c == (i : Int))).length : Int))) 0 =
    (List.range μ.rows.length).foldl (fun acc r =>
      acc + if r = r0 then (if boxRes e r0 c0 = (i : Int) then 1 else 0) else 0) 0 := by
    apply foldl_int_congr
    intro r _
    by_cases hrr : r = r0
    · subst hrr
      rw [if_pos rfl]
      have hlen' : rowLen μ' r = c0 := by
        dsimp only [μ']; rw [rowLen_removeBox, if_pos rfl]; omega
      rw [← hc0, hlen', List.range_succ, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil, Int.natCast_add]
      by_cases hres : boxRes e r c0 = (i : Int)
      · rw [if_pos hres, beq_iff_eq.mpr hres]; simp only [↓reduceIte, List.length_singleton]; omega
      · rw [if_neg hres, beq_false_of_ne hres]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · rw [if_neg hrr]
      have hlen' : rowLen μ' r = rowLen μ r := by
        dsimp only [μ']; rw [rowLen_removeBox, if_neg hrr]
      rw [hlen']; omega
  rw [hcongr, foldl_range_single r0 hr0]

private theorem add_sub_rem_removeBox (e : Nat) (μ : Partition) (r0 c0 : Nat)
    (hrem : isRemovable μ r0 c0 = true) (i : Nat) :
    ((countAddable e μ (i : Int) (fun _ => true) : Int) - (countRemovable e μ (i : Int) (fun _ => true) : Int)) -
    ((countAddable e (removeBox μ r0 c0 hrem) (i : Int) (fun _ => true) : Int) -
     (countRemovable e (removeBox μ r0 c0 hrem) (i : Int) (fun _ => true) : Int)) =
    -(if boxRes e r0 c0 = (i : Int) then (2 : Int) else 0) +
     (if boxRes e r0 (c0 + 1) = (i : Int) then (1 : Int) else 0) +
     (if boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) := by
  let μ' := removeBox μ r0 c0 hrem
  rcases (isRemovable_iff μ r0 c0).mp hrem with ⟨hc0, hlt0⟩
  have hr0 : r0 < μ.rows.length := (rowLen_pos_iff μ r0).mp (by omega)
  let M := μ.rows.length + 1
  have hM1 : μ.rows.length + 1 ≤ M := Nat.le_refl _
  have hM2 : μ'.rows.length + 1 ≤ M := Nat.succ_le_succ (removeBox_len_le μ r0 c0 hrem)
  rw [countAddable_extend e μ (i : Int) _ hM1, countRemovable_extend e μ (i : Int) _ (Nat.le_trans (Nat.le_succ _) hM1),
      countAddable_extend e μ' (i : Int) _ hM2, countRemovable_extend e μ' (i : Int) _ (Nat.le_trans (Nat.le_succ _) hM2)]
  rw [filter_length_as_foldl, filter_length_as_foldl, filter_length_as_foldl, filter_length_as_foldl]
  rw [foldl_int_sub, foldl_int_sub, foldl_int_sub]
  let dRow : Partition → Nat → Int := fun ν r =>
    (if (true && isAddable ν r (rowLen ν r) && (boxRes e r (rowLen ν r) == (i : Int))) = true then (1 : Int) else 0) -
    (if (true && isRemovable ν r (rowLen ν r - 1) && (boxRes e r (rowLen ν r - 1) == (i : Int))) = true then (1 : Int) else 0)
  have hrow_eq : ∀ r : Nat, r ≠ r0 → r ≠ r0 + 1 → (r0 = 0 ∨ r ≠ r0 - 1) → dRow μ r - dRow μ' r = 0 := by
    intro r hne0 hne1 hne_prev
    have h0 : rowLen μ' r = rowLen μ r := by dsimp only [μ']; rw [rowLen_removeBox, if_neg hne0]
    have h1 : rowLen μ' (r + 1) = rowLen μ (r + 1) := by
      dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
    have hp : r = 0 ∨ rowLen μ' (r - 1) = rowLen μ (r - 1) := by
      by_cases hz : r = 0
      · exact Or.inl hz
      · right; dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
    have ha : isAddable μ' r (rowLen μ' r) = isAddable μ r (rowLen μ r) := by
      rw [h0]
      apply Bool.eq_iff_iff.mpr
      simp only [isAddable_iff, h0]
      rcases hp with hz | hpm
      · subst hz; simp only [true_or, and_true]
      · rw [hpm]
    have hr : isRemovable μ' r (rowLen μ' r - 1) = isRemovable μ r (rowLen μ r - 1) := by
      rw [h0]
      apply Bool.eq_iff_iff.mpr
      simp only [isRemovable_iff, h0, h1]
    dsimp only [dRow]
    rw [ha, hr, h0]; omega
  -- Helper: evaluate indicator bool-to-Int cleanly
  have hind : ∀ (b : Bool) (x : Int),
      (if (true && b && (x == (i : Int))) = true then (1 : Int) else 0) =
      if b = true ∧ x = (i : Int) then (1 : Int) else 0 := by
    intro b x
    by_cases h : b = true ∧ x = (i : Int)
    · simp only [h.1, h.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
    · have hf : (true && b && (x == (i : Int))) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at ht
        exact h ht
      simp only [hf, h, Bool.false_eq_true, ↓reduceIte]
  -- Evaluate row r0
  have hr0_len : rowLen μ r0 = c0 + 1 := hc0.symm
  have hr0'_len : rowLen μ' r0 = c0 := by dsimp only [μ']; rw [rowLen_removeBox, if_pos rfl]; omega
  have hr1'_len : rowLen μ' (r0 + 1) = rowLen μ (r0 + 1) := by
    dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
  have hr2'_len : rowLen μ' (r0 + 2) = rowLen μ (r0 + 2) := by
    dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
  -- Row r0+1 contribution
  have hdiff_r1 : dRow μ (r0 + 1) - dRow μ' (r0 + 1) =
      if rowLen μ (r0 + 1) = c0 ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0 := by
    dsimp only [dRow]
    rw [hind, hind, hind, hind, hr1'_len]
    have hrem_eq : isRemovable μ' (r0 + 1) (rowLen μ (r0 + 1) - 1) = isRemovable μ (r0 + 1) (rowLen μ (r0 + 1) - 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [isRemovable_iff, hr1'_len, hr2'_len]
    rw [hrem_eq]
    have ha_mu : isAddable μ (r0 + 1) (rowLen μ (r0 + 1)) = true := by
      rw [isAddable_iff]; exact ⟨rfl, Or.inr (by simp only [Nat.add_sub_cancel]; omega)⟩
    have ha_mu' : isAddable μ' (r0 + 1) (rowLen μ (r0 + 1)) = true ↔ rowLen μ (r0 + 1) < c0 := by
      rw [isAddable_iff]
      simp only [Nat.add_sub_cancel, hr1'_len, hr0'_len, Nat.succ_ne_zero, false_or, true_and]
    by_cases heq : rowLen μ (r0 + 1) = c0
    · have hnot : ¬ (isAddable μ' (r0 + 1) (rowLen μ (r0 + 1)) = true) := by rw [ha_mu']; omega
      rw [heq] at ha_mu hnot ⊢
      have ha2 : (if isAddable μ' (r0 + 1) c0 = true ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hnot h.1)
      rw [ha2]
      by_cases hres : boxRes e (r0 + 1) c0 = (i : Int)
      · have ha1 : (if isAddable μ (r0 + 1) c0 = true ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) = 1 :=
          if_pos ⟨ha_mu, hres⟩
        have ha3 : (if c0 = c0 ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) = 1 :=
          if_pos ⟨rfl, hres⟩
        rw [ha1, ha3]; omega
      · have ha1 : (if isAddable μ (r0 + 1) c0 = true ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hres h.2)
        have ha3 : (if c0 = c0 ∧ boxRes e (r0 + 1) c0 = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hres h.2)
        rw [ha1, ha3]; omega
    · have hlt' : rowLen μ (r0 + 1) < c0 := by omega
      have ha' : isAddable μ' (r0 + 1) (rowLen μ (r0 + 1)) = true := ha_mu'.mpr hlt'
      simp only [ha_mu, ha', heq, false_and, ↓reduceIte]; omega
  -- Row r0 contribution (plus r0-1 if r0 > 0)
  have hrem_r0_mu : isRemovable μ r0 (rowLen μ r0 - 1) = true := by
    have : rowLen μ r0 - 1 = c0 := by omega
    rw [this]; exact hrem
  have hadd_r0_mu' : isAddable μ' r0 (rowLen μ' r0) = true := by
    rw [isAddable_iff]
    refine ⟨rfl, ?_⟩
    by_cases hz : r0 = 0
    · exact Or.inl hz
    · right
      have hp : rowLen μ' (r0 - 1) = rowLen μ (r0 - 1) := by
        dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
      have hant := rowLen_antitone μ (by omega : r0 - 1 ≤ r0)
      rw [hp, hr0'_len]; omega
  have hrem_r0_mu' : isRemovable μ' r0 (rowLen μ' r0 - 1) = true ↔ rowLen μ (r0 + 1) < c0 := by
    rw [isRemovable_iff, hr0'_len, hr1'_len]
    constructor
    · intro ⟨_, hlt⟩; exact hlt
    · intro hlt; exact ⟨by omega, hlt⟩
  have hrem_r0'_res : rowLen μ (r0 + 1) < c0 → boxRes e r0 (rowLen μ' r0 - 1) = boxRes e (r0 + 1) c0 := by
    intro hlt
    rw [hr0'_len]
    exact boxRes_pred_col r0 (by omega)
  cases r0 with
  | zero =>
    simp only [Nat.zero_add] at hlt0 hdiff_r1 hrem_r0_mu' hrem_r0'_res ⊢
    have hsum := foldl_range_support2 (M := M) (a := 0) (b := 1) (by omega) (by omega) (by omega)
      (fun r => dRow μ r - dRow μ' r)
      (fun r _ h0 h1 => hrow_eq r h0 h1 (Or.inl rfl))
    change (List.range M).foldl (fun acc r => acc + (dRow μ r - dRow μ' r)) 0 = _
    rw [hsum, hdiff_r1]
    dsimp only [dRow]
    rw [hind, hind, hind, hind]
    have ha_mu0 : isAddable μ 0 (rowLen μ 0) = true := by rw [isAddable_iff]; exact ⟨rfl, Or.inl rfl⟩
    rw [ha_mu0, hrem_r0_mu, hadd_r0_mu']
    have hcr0 : rowLen μ 0 - 1 = c0 := by omega
    rw [hcr0, hr0_len, hr0'_len]
    by_cases hlt1 : rowLen μ 1 = c0
    · have hnot : ¬ (isRemovable μ' 0 (c0 - 1) = true) := by
        rw [← hr0'_len, hrem_r0_mu']; omega
      have hrem0 : (if isRemovable μ' 0 (c0 - 1) = true ∧ boxRes e 0 (c0 - 1) = (i : Int) then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hnot h.1)
      rw [hrem0]
      simp only [hlt1, true_and]
      by_cases h1 : boxRes e 0 (c0 + 1) = (i : Int) <;>
      by_cases h2 : boxRes e 0 c0 = (i : Int) <;>
      by_cases h3 : boxRes e 1 c0 = (i : Int) <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> omega
    · have hlt' : rowLen μ 1 < c0 := by omega
      have hrem' : isRemovable μ' 0 (c0 - 1) = true := by
        rw [← hr0'_len, hrem_r0_mu']; exact hlt'
      have hres' : boxRes e 0 (c0 - 1) = boxRes e 1 c0 := boxRes_pred_col 0 (by omega)
      have hlt0_if : (if rowLen μ 1 = c0 ∧ boxRes e 1 c0 = (i : Int) then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hlt1 h.1)
      rw [hlt0_if]
      simp only [hrem', true_and, hres']
      by_cases h1 : boxRes e 0 (c0 + 1) = (i : Int) <;>
      by_cases h2 : boxRes e 0 c0 = (i : Int) <;>
      by_cases h3 : boxRes e 1 c0 = (i : Int) <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> omega
  | succ r0' =>
    have hsum := foldl_range_support3 (M := M) (a := r0') (b := r0' + 1) (c := r0' + 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun r => dRow μ r - dRow μ' r)
      (fun r _ ha hb hc => hrow_eq r hb hc (Or.inr ha))
    change (List.range M).foldl (fun acc r => acc + (dRow μ r - dRow μ' r)) 0 = _
    rw [hsum, hdiff_r1]
    have hp_len : rowLen μ' r0' = rowLen μ r0' := by
      dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
    have hant_p : c0 + 1 ≤ rowLen μ r0' := by
      have := rowLen_antitone μ (by omega : r0' ≤ r0' + 1)
      omega
    have hdiff_rp : dRow μ r0' - dRow μ' r0' =
        if rowLen μ r0' = c0 + 1 ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0 := by
      dsimp only [dRow]
      rw [hind, hind, hind, hind, hp_len]
      have ha_eq : isAddable μ' r0' (rowLen μ r0') = isAddable μ r0' (rowLen μ r0') := by
        apply Bool.eq_iff_iff.mpr
        simp only [isAddable_iff, hp_len]
        by_cases hz : r0' = 0
        · subst hz; simp only [true_or, and_true]
        · have hpp : rowLen μ' (r0' - 1) = rowLen μ (r0' - 1) := by
            dsimp only [μ']; rw [rowLen_removeBox, if_neg (by omega)]
          rw [hpp]
      rw [ha_eq]
      have hrem_p' : isRemovable μ' r0' (rowLen μ r0' - 1) = true := by
        rw [isRemovable_iff, hp_len, hr0'_len]
        exact ⟨by omega, by omega⟩
      have hrem_p : isRemovable μ r0' (rowLen μ r0' - 1) = true ↔ c0 + 1 < rowLen μ r0' := by
        rw [isRemovable_iff, hr0_len]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      by_cases heqp : rowLen μ r0' = c0 + 1
      · have hnot : ¬ (isRemovable μ r0' (rowLen μ r0' - 1) = true) := by rw [hrem_p]; omega
        have hres_p : boxRes e r0' (rowLen μ r0' - 1) = boxRes e (r0' + 1) (c0 + 1) := by
          have : rowLen μ r0' - 1 = c0 := by omega
          rw [this]
          exact boxRes_pred_row (Nat.succ_pos r0') c0
        have h1 : (if isRemovable μ r0' (rowLen μ r0' - 1) = true ∧ boxRes e r0' (rowLen μ r0' - 1) = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hnot h.1)
        rw [h1, hrem_p', hres_p]
        by_cases hres : boxRes e (r0' + 1) (c0 + 1) = (i : Int)
        · have h2 : (if true = true ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 1 :=
            if_pos ⟨rfl, hres⟩
          have h3 : (if rowLen μ r0' = c0 + 1 ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 1 :=
            if_pos ⟨heqp, hres⟩
          rw [h2, h3]; omega
        · have h2 : (if true = true ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 0 :=
            if_neg (fun h => hres h.2)
          have h3 : (if rowLen μ r0' = c0 + 1 ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 0 :=
            if_neg (fun h => hres h.2)
          rw [h2, h3]; omega
      · have hltp : c0 + 1 < rowLen μ r0' := by omega
        have hrem_pt : isRemovable μ r0' (rowLen μ r0' - 1) = true := hrem_p.mpr hltp
        simp only [heqp, false_and, hrem_pt, hrem_p', true_and, ↓reduceIte]; omega
    rw [hdiff_rp]
    dsimp only [dRow]
    rw [hind, hind, hind, hind]
    have ha_mu_r0 : isAddable μ (r0' + 1) (rowLen μ (r0' + 1)) = true ↔ c0 + 1 < rowLen μ r0' := by
      rw [isAddable_iff, hr0_len]
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or, true_and]
    rw [hrem_r0_mu, hadd_r0_mu']
    have hcr0 : rowLen μ (r0' + 1) - 1 = c0 := by omega
    rw [hcr0, hr0_len, hr0'_len]
    by_cases heqp : rowLen μ r0' = c0 + 1
    · have hna : ¬ (isAddable μ (r0' + 1) (c0 + 1) = true) := by rw [← hr0_len, ha_mu_r0]; omega
      have hna_if : (if isAddable μ (r0' + 1) (c0 + 1) = true ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 0 :=
        if_neg (fun h => hna h.1)
      rw [hna_if]
      by_cases hlt1 : rowLen μ (r0' + 1 + 1) = c0
      · have hnot : ¬ (isRemovable μ' (r0' + 1) (c0 - 1) = true) := by
          rw [← hr0'_len, hrem_r0_mu']; omega
        have hnot_if : (if isRemovable μ' (r0' + 1) (c0 - 1) = true ∧ boxRes e (r0' + 1) (c0 - 1) = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hnot h.1)
        rw [hnot_if]
        simp only [heqp, hlt1, true_and]
        by_cases h1 : boxRes e (r0' + 1) (c0 + 1) = (i : Int) <;>
        by_cases h2 : boxRes e (r0' + 1) c0 = (i : Int) <;>
        by_cases h3 : boxRes e (r0' + 1 + 1) c0 = (i : Int) <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> omega
      · have hlt' : rowLen μ (r0' + 1 + 1) < c0 := by omega
        have hrem' : isRemovable μ' (r0' + 1) (c0 - 1) = true := by
          rw [← hr0'_len, hrem_r0_mu']; exact hlt'
        have hres' : boxRes e (r0' + 1) (c0 - 1) = boxRes e (r0' + 1 + 1) c0 := boxRes_pred_col (r0' + 1) (by omega)
        have hlt1_if : (if rowLen μ (r0' + 1 + 1) = c0 ∧ boxRes e (r0' + 1 + 1) c0 = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hlt1 h.1)
        rw [hlt1_if]
        simp only [heqp, hrem', hres', true_and]
        by_cases h1 : boxRes e (r0' + 1) (c0 + 1) = (i : Int) <;>
        by_cases h2 : boxRes e (r0' + 1) c0 = (i : Int) <;>
        by_cases h3 : boxRes e (r0' + 1 + 1) c0 = (i : Int) <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> omega
    · have ha_t : isAddable μ (r0' + 1) (c0 + 1) = true := by rw [← hr0_len, ha_mu_r0]; omega
      have heqp_if : (if rowLen μ r0' = c0 + 1 ∧ boxRes e (r0' + 1) (c0 + 1) = (i : Int) then (1 : Int) else 0) = 0 :=
        if_neg (fun h => heqp h.1)
      rw [heqp_if]
      by_cases hlt1 : rowLen μ (r0' + 1 + 1) = c0
      · have hnot : ¬ (isRemovable μ' (r0' + 1) (c0 - 1) = true) := by
          rw [← hr0'_len, hrem_r0_mu']; omega
        have hnot_if : (if isRemovable μ' (r0' + 1) (c0 - 1) = true ∧ boxRes e (r0' + 1) (c0 - 1) = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hnot h.1)
        rw [hnot_if]
        simp only [ha_t, hlt1, true_and]
        by_cases h1 : boxRes e (r0' + 1) (c0 + 1) = (i : Int) <;>
        by_cases h2 : boxRes e (r0' + 1) c0 = (i : Int) <;>
        by_cases h3 : boxRes e (r0' + 1 + 1) c0 = (i : Int) <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> omega
      · have hlt' : rowLen μ (r0' + 1 + 1) < c0 := by omega
        have hrem' : isRemovable μ' (r0' + 1) (c0 - 1) = true := by
          rw [← hr0'_len, hrem_r0_mu']; exact hlt'
        have hres' : boxRes e (r0' + 1) (c0 - 1) = boxRes e (r0' + 1 + 1) c0 := boxRes_pred_col (r0' + 1) (by omega)
        have hlt1_if : (if rowLen μ (r0' + 1 + 1) = c0 ∧ boxRes e (r0' + 1 + 1) c0 = (i : Int) then (1 : Int) else 0) = 0 :=
          if_neg (fun h => hlt1 h.1)
        rw [hlt1_if]
        simp only [ha_t, hrem', hres', true_and]
        by_cases h1 : boxRes e (r0' + 1) (c0 + 1) = (i : Int) <;>
        by_cases h2 : boxRes e (r0' + 1) c0 = (i : Int) <;>
        by_cases h3 : boxRes e (r0' + 1 + 1) c0 = (i : Int) <;>
        simp only [h1, h2, h3, ↓reduceIte] <;> omega

private theorem mod_shift_iff {e s i : Nat} (he : 2 ≤ e) (hs : s < e) (hi : i < e) :
    ((s + 1) % e = i ↔ s = (i + e - 1) % e) ∧ ((s + e - 1) % e = i ↔ s = (i + 1) % e) := by
  have hsucc : ∀ x : Nat, x < e → (x + 1) % e = if x + 1 < e then x + 1 else 0 := by
    intro x hx
    by_cases h : x + 1 < e
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · have hEq : x + 1 = e := by omega
      rw [if_neg h, hEq, Nat.mod_self]
  have hpred : ∀ x : Nat, x < e → (x + e - 1) % e = if x = 0 then e - 1 else x - 1 := by
    intro x hx
    by_cases h : x = 0
    · rw [if_pos h, h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h, show x + e - 1 = (x - 1) + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsucc s hs, hpred i hi, hpred s hs, hsucc i hi]
  constructor
  · split <;> split <;> omega
  · split <;> split <;> omega

private theorem fock_weight_formula {e : Nat} (he : 2 ≤ e) {μ : Partition} {p : List (Nat × Nat)}
    (hp : IsValidSYTPath μ p) :
    ∀ i : Nat, i < e →
      (countAddable e μ (i : Int) (fun _ => true) : Int) -
      (countRemovable e μ (i : Int) (fun _ => true) : Int) =
      (if i = 0 then (1 : Int) else 0) +
      (resCount e μ ((i + e - 1) % e) : Int) +
      (resCount e μ ((i + 1) % e) : Int) -
      2 * (resCount e μ i : Int) := by
  induction hp with
  | nil =>
    intro i hi
    have hadd : countAddable e emptyPart (i : Int) (fun _ => true) = if i = 0 then 1 else 0 := by
      unfold countAddable emptyPart
      simp only [List.length_nil, Nat.zero_add, List.range_one, List.filter_cons, List.filter_nil,
        Bool.true_and]
      have ha0 : isAddable ⟨[], (fun _ h => nomatch h), trivial⟩ 0 0 = true := by rfl
      have hres0 : boxRes e 0 0 = 0 := by unfold boxRes; simp only [Int.sub_self, Int.zero_emod]
      have hrl : rowLen ⟨[], (fun _ h => nomatch h), trivial⟩ 0 = 0 := rfl
      rw [hrl, ha0, hres0, Bool.true_and]
      by_cases hi0 : i = 0
      · subst hi0; simp only [Int.natCast_zero, beq_self_eq_true, ↓reduceIte, List.length_singleton]
      · have hne : ((0 : Int) == (i : Int)) = false := beq_false_of_ne (by omega)
        simp only [hi0, hne, Bool.false_eq_true, ↓reduceIte, List.length_nil]
    have hrem : countRemovable e emptyPart (i : Int) (fun _ => true) = 0 := rfl
    have hrc : ∀ j, resCount e emptyPart j = 0 := fun _ => rfl
    rw [hadd, hrem, hrc, hrc, hrc]
    by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte] <;> omega
  | @snoc μ r0 c0 prev hrem hprev ih =>
    intro i hi
    have hstep := add_sub_rem_removeBox e μ r0 c0 hrem i
    have hih := ih i hi
    let s := (boxRes e r0 c0).toNat
    have ⟨hnn, hlt_e⟩ := boxRes_lt he r0 c0
    have hs_lt : s < e := by omega
    have hs_eq : boxRes e r0 c0 = (s : Int) := by omega
    have hr1 := resCount_removeBox e μ r0 c0 hrem i
    have hr2 := resCount_removeBox e μ r0 c0 hrem ((i + e - 1) % e)
    have hr3 := resCount_removeBox e μ r0 c0 hrem ((i + 1) % e)
    rw [boxRes_succ_col he r0 c0, boxRes_succ_row he r0 c0] at hstep
    have ⟨hm1, hm2⟩ := mod_shift_iff he hs_lt hi
    have heq1 : ((((s + 1) % e : Nat) : Int) = (i : Int)) ↔ ((s : Int) = (((i + e - 1) % e : Nat) : Int)) := by
      constructor <;> intro h <;> (have := hm1; omega)
    have heq2 : ((((s + e - 1) % e : Nat) : Int) = (i : Int)) ↔ ((s : Int) = (((i + 1) % e : Nat) : Int)) := by
      constructor <;> intro h <;> (have := hm2; omega)
    rw [hs_eq] at hr1 hr2 hr3
    have hc1 : (if (((s + 1) % e : Nat) : Int) = (i : Int) then (1 : Int) else 0) =
        if (s : Int) = (((i + e - 1) % e : Nat) : Int) then (1 : Int) else 0 := by
      by_cases h : (((s + 1) % e : Nat) : Int) = (i : Int)
      · rw [if_pos h, if_pos (heq1.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (heq1.mpr h'))]
    have hc2 : (if (((s + e - 1) % e : Nat) : Int) = (i : Int) then (1 : Int) else 0) =
        if (s : Int) = (((i + 1) % e : Nat) : Int) then (1 : Int) else 0 := by
      by_cases h : (((s + e - 1) % e : Nat) : Int) = (i : Int)
      · rw [if_pos h, if_pos (heq2.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (heq2.mpr h'))]
    have hstep' :
        ((countAddable e μ (i : Int) (fun _ => true) : Int) - (countRemovable e μ (i : Int) (fun _ => true) : Int)) -
        ((countAddable e (removeBox μ r0 c0 hrem) (i : Int) (fun _ => true) : Int) -
         (countRemovable e (removeBox μ r0 c0 hrem) (i : Int) (fun _ => true) : Int)) =
        -(if (s : Int) = (i : Int) then (2 : Int) else 0) +
         (if (s : Int) = (((i + e - 1) % e : Nat) : Int) then (1 : Int) else 0) +
         (if (s : Int) = (((i + 1) % e : Nat) : Int) then (1 : Int) else 0) := by
      rw [← hc1, ← hc2, ← hs_eq]
      exact hstep
    omega

private theorem fockDefect_removeBox {e : Nat} (he : 2 ≤ e) (μ : Partition) (r0 c0 : Nat)
    (hrem : isRemovable μ r0 c0 = true) :
    let s := (boxRes e r0 c0).toNat
    fockDefect e μ - fockDefect e (removeBox μ r0 c0 hrem) =
      (if s = 0 then (1 : Int) else 0) +
      (resCount e μ ((s + e - 1) % e) : Int) +
      (resCount e μ ((s + 1) % e) : Int) -
      2 * (resCount e μ s : Int) + 1 := by
  let μ' := removeBox μ r0 c0 hrem
  let s := (boxRes e r0 c0).toNat
  have ⟨hnn, hlt_e⟩ := boxRes_lt he r0 c0
  have hs_lt : s < e := by omega
  have hs_eq : boxRes e r0 c0 = (s : Int) := by omega
  have hrc : ∀ j : Nat, (resCount e μ j : Int) = (resCount e μ' j : Int) + (if j = s then 1 else 0) := by
    intro j
    have h := resCount_removeBox e μ r0 c0 hrem j
    rw [hs_eq] at h
    by_cases hjs : j = s
    · subst hjs; simp only [↓reduceIte] at h ⊢; exact h
    · have hne : (s : Int) ≠ (j : Int) := by omega
      simp only [hjs, hne, ↓reduceIte] at h ⊢; exact h
  -- Sum 1 difference: ∑ (n_i(μ)^2 - n_i(μ')^2) = 2 * n_s(μ') + 1
  have hsum1 :
      (List.range e).foldl (fun acc i => acc + (resCount e μ i : Int) * (resCount e μ i : Int)) 0 -
      (List.range e).foldl (fun acc i => acc + (resCount e μ' i : Int) * (resCount e μ' i : Int)) 0 =
      2 * (resCount e μ' s : Int) + 1 := by
    rw [foldl_int_sub]
    rw [foldl_int_congr (List.range e) _
      (fun i => if i = s then 2 * (resCount e μ' s : Int) + 1 else 0)
      (fun i _ => by
        rw [hrc i]
        by_cases his : i = s
        · subst his; simp only [↓reduceIte]; grind
        · simp only [his, ↓reduceIte]; grind)]
    exact foldl_range_single s hs_lt _
  -- Sum 2 difference: ∑ (n_i(μ) n_{(i+1)%e}(μ) - n_i(μ') n_{(i+1)%e}(μ')) = n_{(s+1)%e}(μ') + n_{(s+e-1)%e}(μ')
  have hs_ne_next : s ≠ (s + 1) % e := by
    by_cases h1 : s + 1 < e
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : s + 1 = e := by omega
      rw [this, Nat.mod_self]; omega
  have hs_ne_prev : s ≠ (s + e - 1) % e := by
    by_cases h0 : s = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show s + e - 1 = (s - 1) + e by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hsum2 :
      (List.range e).foldl (fun acc i => acc + (resCount e μ i : Int) * (resCount e μ ((i + 1) % e) : Int)) 0 -
      (List.range e).foldl (fun acc i => acc + (resCount e μ' i : Int) * (resCount e μ' ((i + 1) % e) : Int)) 0 =
      (resCount e μ' ((s + 1) % e) : Int) + (resCount e μ' ((s + e - 1) % e) : Int) := by
    rw [foldl_int_sub]
    have hpred_lt : (s + e - 1) % e < e := Nat.mod_lt _ (by omega)
    have hcongr : (List.range e).foldl (fun acc i => acc +
        ((resCount e μ i : Int) * (resCount e μ ((i + 1) % e) : Int) -
         (resCount e μ' i : Int) * (resCount e μ' ((i + 1) % e) : Int))) 0 =
      (List.range e).foldl (fun acc i => acc +
        ((if i = s then (resCount e μ' ((s + 1) % e) : Int) else 0) +
         (if i = (s + e - 1) % e then (resCount e μ' ((s + e - 1) % e) : Int) else 0))) 0 := by
      apply foldl_int_congr
      intro i hi
      have hi_lt := List.mem_range.mp hi
      rw [hrc i, hrc ((i + 1) % e)]
      have hiff : (i + 1) % e = s ↔ i = (s + e - 1) % e := (mod_shift_iff he hi_lt hs_lt).1
      by_cases his : i = s
      · subst his
        have hnot : (s + 1) % e ≠ s := Ne.symm hs_ne_next
        rw [if_pos rfl, if_neg hnot, if_pos rfl, if_neg hs_ne_prev]
        grind
      · by_cases hip : i = (s + e - 1) % e
        · have hnext : (i + 1) % e = s := hiff.mpr hip
          rw [if_neg his, if_pos hnext, if_neg his, if_pos hip, hip]
          grind
        · have hnot : (i + 1) % e ≠ s := fun h => hip (hiff.mp h)
          rw [if_neg his, if_neg hnot, if_neg his, if_neg hip]
          grind
    rw [hcongr, foldl_int_add, foldl_range_single s hs_lt _, foldl_range_single ((s + e - 1) % e) hpred_lt _]
  unfold fockDefect
  have hrc0 := hrc 0
  have hrcs := hrc s
  have hrc_next := hrc ((s + 1) % e)
  have hrc_prev := hrc ((s + e - 1) % e)
  simp only [↓reduceIte, hs_ne_next.symm, hs_ne_prev.symm] at hrcs hrc_next hrc_prev
  dsimp only [μ', s] at hsum1 hsum2 hrc0 hrcs hrc_next hrc_prev ⊢
  by_cases hs0 : (boxRes e r0 c0).toNat = 0
  · rw [if_pos hs0]
    rw [if_pos hs0.symm] at hrc0
    omega
  · have h0ne : (0 : Nat) ≠ (boxRes e r0 c0).toNat := Ne.symm hs0
    rw [if_neg h0ne] at hrc0
    rw [if_neg hs0]
    omega

private theorem part2_defect_duality (e : Nat) (μ : Partition) (p : List (Nat × Nat))
    (he : 2 ≤ e) (hp : IsValidSYTPath μ p) :
    bkwDeg e μ p + bkwCodeg e μ p = fockDefect e μ := by
  induction hp with
  | nil =>
    unfold bkwDeg bkwCodeg bkwDegRev bkwCodegRev fockDefect
    have hrc : ∀ j, resCount e emptyPart j = 0 := fun _ => rfl
    have h0 : (List.range e).foldl (fun acc i => acc + (resCount e emptyPart i : Int) * (resCount e emptyPart i : Int)) 0 = 0 :=
      foldl_int_zero _ _ (fun i _ => by rw [hrc]; rfl)
    have h1 : (List.range e).foldl (fun acc i => acc + (resCount e emptyPart i : Int) * (resCount e emptyPart ((i + 1) % e) : Int)) 0 = 0 :=
      foldl_int_zero _ _ (fun i _ => by rw [hrc]; rfl)
    rw [hrc 0, h0, h1]; rfl
  | @snoc μ r0 c0 prev hrem hprev ih =>
    unfold bkwDeg bkwCodeg at ih ⊢
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [bkwDegRev, bkwCodegRev, dif_pos hrem]
    have hnode := degNode_add_codegNode he μ r0 c0 hrem
    have ⟨hnn, hlt_e⟩ := boxRes_lt he r0 c0
    let s := (boxRes e r0 c0).toNat
    have hs_lt : s < e := by omega
    have hs_eq : boxRes e r0 c0 = (s : Int) := by omega
    have hfw := fock_weight_formula he (IsValidSYTPath.snoc hrem hprev) s hs_lt
    have hfd := fockDefect_removeBox he μ r0 c0 hrem
    dsimp only [s] at hfw hs_eq
    dsimp only at hfd
    rw [hs_eq] at hnode
    omega

private theorem enumSYTPathsAux_valid :
    ∀ (fuel : Nat) (μ : Partition) (p : List (Nat × Nat)),
      p ∈ enumSYTPathsAux fuel μ → IsValidSYTPath μ p
  | 0, μ, p, hp => by
      simp only [enumSYTPathsAux] at hp
      split at hp
      · rename_i hemp
        simp only [List.mem_singleton] at hp
        subst hp
        have hnil : μ.rows = [] := by cases h : μ.rows with | nil => rfl | cons _ _ => rw [h] at hemp; cases hemp
        have heq : μ = emptyPart := partition_ext (fun r => by
          unfold rowLen emptyPart; rw [hnil])
        rw [heq]; exact IsValidSYTPath.nil
      · cases hp
  | fuel + 1, μ, p, hp => by
      simp only [enumSYTPathsAux] at hp
      split at hp
      · rename_i hemp
        simp only [List.mem_singleton] at hp
        subst hp
        have hnil : μ.rows = [] := by cases h : μ.rows with | nil => rfl | cons _ _ => rw [h] at hemp; cases hemp
        have heq : μ = emptyPart := partition_ext (fun r => by
          unfold rowLen emptyPart; rw [hnil])
        rw [heq]; exact IsValidSYTPath.nil
      · simp only [List.mem_flatMap, List.mem_range] at hp
        rcases hp with ⟨r, _, hmem⟩
        split at hmem
        · rename_i hrem
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨prev, hprev_mem, rfl⟩
          exact IsValidSYTPath.snoc hrem (enumSYTPathsAux_valid fuel _ prev hprev_mem)
        · cases hmem

private theorem part2_semisimple (e : Nat) (μ : Partition) (he : μ.rows.length + rowLen μ 0 < e) :
    (∀ p : List (Nat × Nat), IsValidSYTPath μ p → bkwDeg e μ p = 0) ∧
    (∀ z : Int, z ≠ 0 → spechtGradedDim e μ z = 0) := by
  have hdeg0 : ∀ (ν : Partition) (p : List (Nat × Nat)),
      ν.rows.length + rowLen ν 0 < e → IsValidSYTPath ν p → bkwDeg e ν p = 0 := by
    intro ν p hbound hp
    induction hp with
    | nil => rfl
    | @snoc ν r0 c0 prev hrem hprev ih =>
      unfold bkwDeg at ih ⊢
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp only [bkwDegRev, dif_pos hrem]
      have hlen' : (removeBox ν r0 c0 hrem).rows.length ≤ ν.rows.length := removeBox_len_le ν r0 c0 hrem
      have hrow0' : rowLen (removeBox ν r0 c0 hrem) 0 ≤ rowLen ν 0 := by
        rw [rowLen_removeBox]
        by_cases h0 : 0 = r0
        · rw [if_pos h0, ← h0]; omega
        · rw [if_neg h0]; exact Nat.le_refl _
      have hih := ih (by omega)
      have hnode0 : degNode e ν r0 c0 = 0 := by
        rcases (isRemovable_iff ν r0 c0).mp hrem with ⟨hc0, hlt0⟩
        have hr0_lt : r0 < ν.rows.length := (rowLen_pos_iff ν r0).mp (by omega)
        have hc0_le : c0 < rowLen ν 0 := by
          have := rowLen_antitone ν (Nat.zero_le r0)
          omega
        have hdiff_ne : ∀ (r' c' : Nat), r0 < r' → r' ≤ ν.rows.length → c' ≤ c0 →
            boxRes e r' c' ≠ boxRes e r0 c0 := by
          intro r' c' hr' hrmax hc'
          unfold boxRes
          intro heq
          have hsub : ((c0 : Int) - (r0 : Int)) - ((c' : Int) - (r' : Int)) =
              ((c0 - c' + (r' - r0) : Nat) : Int) := by omega
          have hdvd : (e : Int) ∣ ((c0 - c' + (r' - r0) : Nat) : Int) := by
            rw [← hsub]
            exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq, Int.sub_self, Int.zero_emod])
          rcases hdvd with ⟨k, hk⟩
          have hpos : 0 < c0 - c' + (r' - r0) := by omega
          have hlt_e : c0 - c' + (r' - r0) < e := by omega
          have hk_pos : 0 < k := by
            by_cases hle : 0 < k
            · exact hle
            · have : (e : Int) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
              omega
          have : (e : Int) * 1 ≤ (e : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        have ha0 : countAddable e ν (boxRes e r0 c0) (fun r' => decide (r0 < r')) = 0 := by
          unfold countAddable
          have hflt : (List.range (ν.rows.length + 1)).filter (fun r' =>
              decide (r0 < r') && isAddable ν r' (rowLen ν r') && (boxRes e r' (rowLen ν r') == boxRes e r0 c0)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r' hr'
            have hr'le : r' ≤ ν.rows.length := by have := List.mem_range.mp hr'; omega
            intro htrue
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
            have hc' : rowLen ν r' ≤ c0 := by
              have := rowLen_antitone ν (by omega : r0 + 1 ≤ r')
              omega
            exact hdiff_ne r' (rowLen ν r') htrue.1.1 hr'le hc' htrue.2
          rw [hflt]; rfl
        have hr0_cnt : countRemovable e ν (boxRes e r0 c0) (fun r' => decide (r0 < r')) = 0 := by
          unfold countRemovable
          have hflt : (List.range ν.rows.length).filter (fun r' =>
              decide (r0 < r') && isRemovable ν r' (rowLen ν r' - 1) && (boxRes e r' (rowLen ν r' - 1) == boxRes e r0 c0)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro r' hr'
            have hr'le : r' ≤ ν.rows.length := by have := List.mem_range.mp hr'; omega
            intro htrue
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htrue
            have hc' : rowLen ν r' - 1 ≤ c0 := by
              have := rowLen_antitone ν (by omega : r0 + 1 ≤ r')
              omega
            exact hdiff_ne r' (rowLen ν r' - 1) htrue.1.1 hr'le hc' htrue.2
          rw [hflt]; rfl
        unfold degNode
        dsimp only
        rw [ha0, hr0_cnt]; rfl
      rw [hnode0, hih]; rfl
  refine ⟨fun p hp => hdeg0 μ p he hp, ?_⟩
  intro z hz
  unfold spechtGradedDim
  have hflt : (enumSYTPaths μ).filter (fun p => bkwDeg e μ p == z) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hvalid := enumSYTPathsAux_valid (partSize μ) μ p hp
    rw [hdeg0 μ p he hvalid]
    simp only [beq_false_of_ne (Ne.symm hz), Bool.false_eq_true, not_false_eq_true]
  rw [hflt]; rfl

/-! ## 4. Part 3: Exact Conjugation (Palindromic) Duality -/

private theorem lt_filter_length_iff_of_antitone :
    ∀ (l : List Nat), IsAntitone l → ∀ (r c : Nat),
      r < (l.filter (fun len => c < len)).length ↔ c < l.getD r 0
  | [], _, r, c => by
      simp only [List.filter_nil, List.length_nil, List.getD, List.getElem?_nil, Option.getD_none]
      omega
  | a :: rest, hant, r, c => by
      simp only [List.filter_cons]
      by_cases hca : c < a
      · simp only [decide_eq_true hca, ↓reduceIte, List.length_cons]
        cases r with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, hca, iff_true]
          exact Nat.zero_lt_succ _
        | succ r' =>
          have hant_rest : IsAntitone rest := by
            cases rest with
            | nil => trivial
            | cons _ _ => exact hant.2
          have ih := lt_filter_length_iff_of_antitone rest hant_rest r' c
          simp only [List.getD, List.getElem?_cons_succ] at ih ⊢
          omega
      · simp only [decide_eq_false hca, Bool.false_eq_true, ↓reduceIte]
        have hrest_le : ∀ k : Nat, rest.getD k 0 ≤ c := by
          intro k
          cases rest with
          | nil => simp only [List.getD, List.getElem?_nil, Option.getD_none]; omega
          | cons b bs =>
            have hle := antitone_getD hant.2 (Nat.zero_le k)
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hle ⊢
            have hba : b ≤ a := hant.1
            omega
        have hflt_nil : rest.filter (fun len => c < len) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have hlt_x : ¬ (c < x) := by
            rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
            have hle := hrest_le k
            simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some] at hle
            omega
          simp only [decide_eq_false hlt_x, Bool.false_eq_true, not_false_eq_true]
        rw [hflt_nil, List.length_nil]
        cases r with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          omega
        | succ r' =>
          simp only [List.getD, List.getElem?_cons_succ]
          have hle := hrest_le r'
          simp only [List.getD] at hle
          omega

private theorem box_mem_conjugate (μ : Partition) (r c : Nat) :
    r < rowLen (conjugate μ) c ↔ c < rowLen μ r := by
  unfold rowLen conjugate conjRows
  by_cases hc : c < rowLen μ 0
  · have hget : ((List.range (rowLen μ 0)).map (fun c' => (μ.rows.filter (fun len => c' < len)).length)).getD c 0 =
        (μ.rows.filter (fun len => c < len)).length := by
      simp only [List.getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
    rw [hget]
    exact lt_filter_length_iff_of_antitone μ.rows μ.antitone r c
  · have hlen : ((List.range (rowLen μ 0)).map (fun c' => (μ.rows.filter (fun len => c' < len)).length)).length ≤ c := by
      simp only [List.length_map, List.length_range]; omega
    have hnone : ((List.range (rowLen μ 0)).map (fun c' => (μ.rows.filter (fun len => c' < len)).length))[c]? = none :=
      List.getElem?_eq_none hlen
    simp only [List.getD, hnone, Option.getD_none]
    have hle := rowLen_antitone μ (Nat.zero_le r)
    unfold rowLen at hle hc
    simp only [List.getD] at hle hc
    omega

private theorem isRemovable_conjugate (μ : Partition) (r c : Nat) :
    isRemovable (conjugate μ) c r = isRemovable μ r c := by
  apply Bool.eq_iff_iff.mpr
  rw [isRemovable_iff, isRemovable_iff]
  have h1 := box_mem_conjugate μ r c
  have h2 := box_mem_conjugate μ r (c + 1)
  have h3 := box_mem_conjugate μ (r + 1) c
  constructor
  · intro ⟨hr, hlt⟩
    have hc1 : c < rowLen μ r := h1.mp (by omega)
    have hc2 : ¬ (c + 1 < rowLen μ r) := fun h => by have := h2.mpr h; omega
    have hc3 : ¬ (c < rowLen μ (r + 1)) := fun h => by have := h3.mpr h; omega
    exact ⟨by omega, by omega⟩
  · intro ⟨hc, hlt⟩
    have hr1 : r < rowLen (conjugate μ) c := h1.mpr (by omega)
    have hr2 : ¬ (r + 1 < rowLen (conjugate μ) c) := fun h => by have := h3.mp h; omega
    have hr3 : ¬ (r < rowLen (conjugate μ) (c + 1)) := fun h => by have := h2.mp h; omega
    exact ⟨by omega, by omega⟩

private theorem isAddable_conjugate (μ : Partition) (r c : Nat) :
    isAddable (conjugate μ) c r = isAddable μ r c := by
  apply Bool.eq_iff_iff.mpr
  rw [isAddable_iff, isAddable_iff]
  have h0 := box_mem_conjugate μ r c
  constructor
  · intro ⟨hr, htop⟩
    have hnot : ¬ (c < rowLen μ r) := fun h => by have := h0.mpr h; omega
    have hge : rowLen μ r ≤ c := by omega
    have hprev : c = 0 ∨ c - 1 < rowLen μ r := by
      rcases htop with hc0 | hlt
      · exact Or.inl hc0
      · right; exact (box_mem_conjugate μ r (c - 1)).mp (by omega)
    have heq : c = rowLen μ r := by
      rcases hprev with hc0 | hlt
      · omega
      · omega
    refine ⟨heq, ?_⟩
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have h1 : c < rowLen μ (r - 1) := (box_mem_conjugate μ (r - 1) c).mp (by omega)
      omega
  · intro ⟨hc, htop⟩
    have hnot : ¬ (r < rowLen (conjugate μ) c) := fun h => by have := h0.mp h; omega
    have hprev : r = 0 ∨ r - 1 < rowLen (conjugate μ) c := by
      rcases htop with hr0 | hlt
      · exact Or.inl hr0
      · right; exact (box_mem_conjugate μ (r - 1) c).mpr (by omega)
    have heq : r = rowLen (conjugate μ) c := by
      rcases hprev with hr0 | hlt
      · omega
      · omega
    refine ⟨heq, ?_⟩
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      have h1 : r < rowLen (conjugate μ) (c - 1) := (box_mem_conjugate μ r (c - 1)).mpr (by omega)
      omega

private theorem removeBox_conjugate (μ : Partition) (r c : Nat)
    (hrem : isRemovable μ r c = true) (hrem' : isRemovable (conjugate μ) c r = true) :
    removeBox (conjugate μ) c r hrem' = conjugate (removeBox μ r c hrem) := by
  apply partition_ext
  intro c'
  apply Nat.le_antisymm
  · by_cases h0 : rowLen (removeBox (conjugate μ) c r hrem') c' = 0
    · omega
    · suffices ∀ r' : Nat, r' < rowLen (removeBox (conjugate μ) c r hrem') c' →
          r' < rowLen (conjugate (removeBox μ r c hrem)) c' by
        have hlt := this (rowLen (removeBox (conjugate μ) c r hrem') c' - 1) (by omega)
        omega
      intro r' hr'
      rw [rowLen_removeBox] at hr'
      rw [box_mem_conjugate, rowLen_removeBox]
      rcases (isRemovable_iff μ r c).mp hrem with ⟨hc, _⟩
      rcases (isRemovable_iff (conjugate μ) c r).mp hrem' with ⟨hr, _⟩
      by_cases hcc : c' = c
      · subst hcc
        rw [if_pos rfl] at hr'
        have hr'lt : r' < r := by omega
        rw [if_neg (by omega)]
        exact (box_mem_conjugate μ r' c').mp (by omega)
      · rw [if_neg hcc] at hr'
        have hlt_mu : c' < rowLen μ r' := (box_mem_conjugate μ r' c').mp hr'
        by_cases hrr : r' = r
        · subst hrr; rw [if_pos rfl]; omega
        · rw [if_neg hrr]; exact hlt_mu
  · by_cases h0 : rowLen (conjugate (removeBox μ r c hrem)) c' = 0
    · omega
    · suffices ∀ r' : Nat, r' < rowLen (conjugate (removeBox μ r c hrem)) c' →
          r' < rowLen (removeBox (conjugate μ) c r hrem') c' by
        have hlt := this (rowLen (conjugate (removeBox μ r c hrem)) c' - 1) (by omega)
        omega
      intro r' hr'
      rw [box_mem_conjugate, rowLen_removeBox] at hr'
      rw [rowLen_removeBox]
      rcases (isRemovable_iff μ r c).mp hrem with ⟨hc, _⟩
      rcases (isRemovable_iff (conjugate μ) c r).mp hrem' with ⟨hr, _⟩
      by_cases hrr : r' = r
      · subst hrr
        rw [if_pos rfl] at hr'
        have hc'lt : c' < c := by omega
        rw [if_neg (by omega)]
        exact (box_mem_conjugate μ r' c').mpr (by omega)
      · rw [if_neg hrr] at hr'
        have hlt_conj : r' < rowLen (conjugate μ) c' := (box_mem_conjugate μ r' c').mpr hr'
        by_cases hcc : c' = c
        · subst hcc; rw [if_pos rfl]; omega
        · rw [if_neg hcc]; exact hlt_conj

private theorem foldl_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    la.foldl (fun acc a => acc + lb.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
    lb.foldl (fun acc b => acc + la.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction la with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact foldl_int_zero lb _ (fun _ _ => rfl)
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [foldl_int_add_const as _ (0 + _), Int.zero_add, ih]
    have hrhs : lb.foldl (fun acc b => acc + as.foldl (fun acc2 a' => acc2 + f a' b) (0 + f a b)) 0 =
        lb.foldl (fun acc b => acc + (f a b + as.foldl (fun acc2 a' => acc2 + f a' b) 0)) 0 := by
      apply foldl_int_congr
      intro b _
      rw [foldl_int_add_const as (fun a' => f a' b) (0 + f a b), Int.zero_add]
    rw [hrhs, foldl_int_add]

private theorem boxRes_swap_iff {e : Nat} (r₁ c₁ r₂ c₂ : Nat) :
    boxRes e c₁ r₁ = boxRes e c₂ r₂ ↔ boxRes e r₁ c₁ = boxRes e r₂ c₂ := by
  have h1 : ∀ a b : Int, (a % (e : Int) = b % (e : Int)) ↔ ((e : Int) ∣ a - b) := by
    intro a b
    constructor
    · intro h
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
    · intro ⟨k, hk⟩
      have ha : a = b + (e : Int) * k := by omega
      rw [ha, Int.add_mul_emod_self_left]
  unfold boxRes
  rw [h1, h1]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by grind⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by grind⟩

private theorem degNode_conjugate {e : Nat} (he : 2 ≤ e) (μ : Partition) (r c : Nat)
    (hrem : isRemovable μ r c = true) :
    degNode e (conjugate μ) c r = codegNode e μ r c := by
  rcases (isRemovable_iff μ r c).mp hrem with ⟨hc, hlt⟩
  let Mr := μ.rows.length + 1
  let Mc := rowLen μ 0 + 1
  have hconj_len : (conjugate μ).rows.length = rowLen μ 0 := by
    simp only [conjugate, conjRows, List.length_map, List.length_range]
  -- 1. Addable counts match
  have hadd : (countAddable e (conjugate μ) (boxRes e c r) (fun c' => decide (c < c')) : Int) =
      (countAddable e μ (boxRes e r c) (fun r' => decide (r' < r)) : Int) := by
    rw [countAddable_extend e (conjugate μ) (boxRes e c r) _ (by omega : (conjugate μ).rows.length + 1 ≤ Mc),
        countAddable_extend e μ (boxRes e r c) _ (Nat.le_refl Mr)]
    rw [filter_length_as_foldl, filter_length_as_foldl]
    have hL : (List.range Mc).foldl (fun acc c' => acc +
        if (decide (c < c') && isAddable (conjugate μ) c' (rowLen (conjugate μ) c') &&
            (boxRes e c' (rowLen (conjugate μ) c') == boxRes e c r)) = true then (1 : Int) else 0) 0 =
      (List.range Mc).foldl (fun acc c' => acc +
        (List.range Mr).foldl (fun acc2 r' => acc2 +
          if c < c' ∧ isAddable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r then (1 : Int) else 0) 0) 0 := by
      apply foldl_int_congr
      intro c' _
      have hr'_lt : rowLen (conjugate μ) c' < Mr := by
        by_cases h0 : rowLen (conjugate μ) c' = 0
        · omega
        · have hpos : c' < rowLen μ (rowLen (conjugate μ) c' - 1) :=
            (box_mem_conjugate μ (rowLen (conjugate μ) c' - 1) c').mp (by omega)
          have hlt_len := (rowLen_pos_iff μ (rowLen (conjugate μ) c' - 1)).mp (by omega)
          omega
      rw [foldl_int_congr (List.range Mr) _
        (fun r' => if r' = rowLen (conjugate μ) c' then
          (if c < c' ∧ isAddable (conjugate μ) c' (rowLen (conjugate μ) c') = true ∧
              boxRes e c' (rowLen (conjugate μ) c') = boxRes e c r then (1 : Int) else 0) else 0)
        (fun r' _ => by
          by_cases heq : r' = rowLen (conjugate μ) c'
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq, if_neg (by intro h; have := ((isAddable_iff _ _ _).mp h.2.1).1; exact heq this)])]
      rw [foldl_range_single (rowLen (conjugate μ) c') hr'_lt]
      by_cases hcond : c < c' ∧ isAddable (conjugate μ) c' (rowLen (conjugate μ) c') = true ∧
          boxRes e c' (rowLen (conjugate μ) c') = boxRes e c r
      · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
      · have hf : (decide (c < c') && isAddable (conjugate μ) c' (rowLen (conjugate μ) c') &&
            (boxRes e c' (rowLen (conjugate μ) c') == boxRes e c r)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
          exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
        simp only [hf, hcond, Bool.false_eq_true, ↓reduceIte]
    have hR : (List.range Mr).foldl (fun acc r' => acc +
        if (decide (r' < r) && isAddable μ r' (rowLen μ r') &&
            (boxRes e r' (rowLen μ r') == boxRes e r c)) = true then (1 : Int) else 0) 0 =
      (List.range Mr).foldl (fun acc r' => acc +
        (List.range Mc).foldl (fun acc2 c' => acc2 +
          if r' < r ∧ isAddable μ r' c' = true ∧ boxRes e r' c' = boxRes e r c then (1 : Int) else 0) 0) 0 := by
      apply foldl_int_congr
      intro r' _
      have hc'_lt : rowLen μ r' < Mc := by
        have := rowLen_antitone μ (Nat.zero_le r'); omega
      rw [foldl_int_congr (List.range Mc) _
        (fun c' => if c' = rowLen μ r' then
          (if r' < r ∧ isAddable μ r' (rowLen μ r') = true ∧
              boxRes e r' (rowLen μ r') = boxRes e r c then (1 : Int) else 0) else 0)
        (fun c' _ => by
          by_cases heq : c' = rowLen μ r'
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq, if_neg (by intro h; have := ((isAddable_iff _ _ _).mp h.2.1).1; exact heq this)])]
      rw [foldl_range_single (rowLen μ r') hc'_lt]
      by_cases hcond : r' < r ∧ isAddable μ r' (rowLen μ r') = true ∧
          boxRes e r' (rowLen μ r') = boxRes e r c
      · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
      · have hf : (decide (r' < r) && isAddable μ r' (rowLen μ r') &&
            (boxRes e r' (rowLen μ r') == boxRes e r c)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
          exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
        simp only [hf, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hL, hR, foldl_swap]
    apply foldl_int_congr; intro r' _
    apply foldl_int_congr; intro c' _
    have hiff : (c < c' ∧ isAddable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r) ↔
        (r' < r ∧ isAddable μ r' c' = true ∧ boxRes e r' c' = boxRes e r c) := by
      rw [isAddable_conjugate, boxRes_swap_iff]
      constructor
      · rintro ⟨hcc, ha, hres⟩
        refine ⟨?_, ha, hres⟩
        have hc'eq : c' = rowLen μ r' := ((isAddable_iff μ r' c').mp ha).1
        by_cases hlt_rr : r' < r
        · exact hlt_rr
        · exfalso
          by_cases hrr : r' = r
          · subst hrr
            have hc'1 : c' = c + 1 := by omega
            rw [hc'1, boxRes_succ_col he r' c] at hres
            have ⟨hnn, hlt_e⟩ := boxRes_lt he r' c
            have h1 : (((boxRes e r' c).toNat + 1) % e) = (boxRes e r' c).toNat := by omega
            by_cases hlast : (boxRes e r' c).toNat + 1 < e
            · rw [Nat.mod_eq_of_lt hlast] at h1; omega
            · have htop : (boxRes e r' c).toNat + 1 = e := by omega
              rw [htop, Nat.mod_self] at h1; omega
          · have := rowLen_antitone μ (by omega : r + 1 ≤ r')
            omega
      · rintro ⟨hrr, ha, hres⟩
        refine ⟨?_, ha, hres⟩
        have hc'eq : c' = rowLen μ r' := ((isAddable_iff μ r' c').mp ha).1
        have := rowLen_antitone μ (Nat.le_of_lt hrr)
        omega
    by_cases h : c < c' ∧ isAddable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- 2. Removable counts match
  have hrem_cnt : (countRemovable e (conjugate μ) (boxRes e c r) (fun c' => decide (c < c')) : Int) =
      (countRemovable e μ (boxRes e r c) (fun r' => decide (r' < r)) : Int) := by
    rw [countRemovable_extend e (conjugate μ) (boxRes e c r) _ (by omega : (conjugate μ).rows.length ≤ Mc),
        countRemovable_extend e μ (boxRes e r c) _ (by omega : μ.rows.length ≤ Mr)]
    rw [filter_length_as_foldl, filter_length_as_foldl]
    have hL : (List.range Mc).foldl (fun acc c' => acc +
        if (decide (c < c') && isRemovable (conjugate μ) c' (rowLen (conjugate μ) c' - 1) &&
            (boxRes e c' (rowLen (conjugate μ) c' - 1) == boxRes e c r)) = true then (1 : Int) else 0) 0 =
      (List.range Mc).foldl (fun acc c' => acc +
        (List.range Mr).foldl (fun acc2 r' => acc2 +
          if c < c' ∧ isRemovable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r then (1 : Int) else 0) 0) 0 := by
      apply foldl_int_congr
      intro c' _
      have hr'_lt : rowLen (conjugate μ) c' - 1 < Mr := by
        by_cases h0 : rowLen (conjugate μ) c' = 0
        · omega
        · have hpos : c' < rowLen μ (rowLen (conjugate μ) c' - 1) :=
            (box_mem_conjugate μ (rowLen (conjugate μ) c' - 1) c').mp (by omega)
          have hlt_len := (rowLen_pos_iff μ (rowLen (conjugate μ) c' - 1)).mp (by omega)
          omega
      rw [foldl_int_congr (List.range Mr) _
        (fun r' => if r' = rowLen (conjugate μ) c' - 1 then
          (if c < c' ∧ isRemovable (conjugate μ) c' (rowLen (conjugate μ) c' - 1) = true ∧
              boxRes e c' (rowLen (conjugate μ) c' - 1) = boxRes e c r then (1 : Int) else 0) else 0)
        (fun r' _ => by
          by_cases heq : r' = rowLen (conjugate μ) c' - 1
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq, if_neg (by intro h; have := ((isRemovable_iff _ _ _).mp h.2.1).1; omega)])]
      rw [foldl_range_single (rowLen (conjugate μ) c' - 1) hr'_lt]
      by_cases hcond : c < c' ∧ isRemovable (conjugate μ) c' (rowLen (conjugate μ) c' - 1) = true ∧
          boxRes e c' (rowLen (conjugate μ) c' - 1) = boxRes e c r
      · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
      · have hf : (decide (c < c') && isRemovable (conjugate μ) c' (rowLen (conjugate μ) c' - 1) &&
            (boxRes e c' (rowLen (conjugate μ) c' - 1) == boxRes e c r)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
          exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
        simp only [hf, hcond, Bool.false_eq_true, ↓reduceIte]
    have hR : (List.range Mr).foldl (fun acc r' => acc +
        if (decide (r' < r) && isRemovable μ r' (rowLen μ r' - 1) &&
            (boxRes e r' (rowLen μ r' - 1) == boxRes e r c)) = true then (1 : Int) else 0) 0 =
      (List.range Mr).foldl (fun acc r' => acc +
        (List.range Mc).foldl (fun acc2 c' => acc2 +
          if r' < r ∧ isRemovable μ r' c' = true ∧ boxRes e r' c' = boxRes e r c then (1 : Int) else 0) 0) 0 := by
      apply foldl_int_congr
      intro r' _
      have hc'_lt : rowLen μ r' - 1 < Mc := by
        have := rowLen_antitone μ (Nat.zero_le r'); omega
      rw [foldl_int_congr (List.range Mc) _
        (fun c' => if c' = rowLen μ r' - 1 then
          (if r' < r ∧ isRemovable μ r' (rowLen μ r' - 1) = true ∧
              boxRes e r' (rowLen μ r' - 1) = boxRes e r c then (1 : Int) else 0) else 0)
        (fun c' _ => by
          by_cases heq : c' = rowLen μ r' - 1
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq, if_neg (by intro h; have := ((isRemovable_iff _ _ _).mp h.2.1).1; omega)])]
      rw [foldl_range_single (rowLen μ r' - 1) hc'_lt]
      by_cases hcond : r' < r ∧ isRemovable μ r' (rowLen μ r' - 1) = true ∧
          boxRes e r' (rowLen μ r' - 1) = boxRes e r c
      · simp only [hcond.1, hcond.2.1, hcond.2.2, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
      · have hf : (decide (r' < r) && isRemovable μ r' (rowLen μ r' - 1) &&
            (boxRes e r' (rowLen μ r' - 1) == boxRes e r c)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
          exact hcond ⟨ht.1.1, ht.1.2, ht.2⟩
        simp only [hf, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hL, hR, foldl_swap]
    apply foldl_int_congr; intro r' _
    apply foldl_int_congr; intro c' _
    have hiff : (c < c' ∧ isRemovable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r) ↔
        (r' < r ∧ isRemovable μ r' c' = true ∧ boxRes e r' c' = boxRes e r c) := by
      rw [isRemovable_conjugate, boxRes_swap_iff]
      constructor
      · rintro ⟨hcc, hrem', hres⟩
        refine ⟨?_, hrem', hres⟩
        rcases (isRemovable_iff μ r' c').mp hrem' with ⟨hc'eq, _⟩
        by_cases hlt_rr : r' < r
        · exact hlt_rr
        · have := rowLen_antitone μ (by omega : r ≤ r')
          omega
      · rintro ⟨hrr, hrem', hres⟩
        refine ⟨?_, hrem', hres⟩
        rcases (isRemovable_iff μ r' c').mp hrem' with ⟨hc'eq, hlt'⟩
        have := rowLen_antitone μ (by omega : r' + 1 ≤ r)
        omega
    by_cases h : c < c' ∧ isRemovable (conjugate μ) c' r' = true ∧ boxRes e c' r' = boxRes e c r
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  unfold degNode codegNode
  dsimp only
  rw [hadd, hrem_cnt]

private theorem part3_conjugation (e : Nat) (μ : Partition) (p : List (Nat × Nat))
    (he : 2 ≤ e) (hp : IsValidSYTPath μ p) :
    IsValidSYTPath (conjugate μ) (transposePath p) ∧
    bkwDeg e (conjugate μ) (transposePath p) = bkwCodeg e μ p := by
  induction hp with
  | nil =>
    have hconj0 : conjugate emptyPart = emptyPart := partition_ext (fun _ => rfl)
    rw [hconj0]
    exact ⟨IsValidSYTPath.nil, rfl⟩
  | @snoc μ r0 c0 prev hrem hprev ih =>
    have hrem' : isRemovable (conjugate μ) c0 r0 = true := by
      rw [isRemovable_conjugate]; exact hrem
    have hrm_eq : removeBox (conjugate μ) c0 r0 hrem' = conjugate (removeBox μ r0 c0 hrem) :=
      removeBox_conjugate μ r0 c0 hrem hrem'
    have htr : transposePath (prev ++ [(r0, c0)]) = transposePath prev ++ [(c0, r0)] := by
      simp only [transposePath, List.map_append, List.map_cons, List.map_nil]
    rw [htr]
    refine ⟨IsValidSYTPath.snoc hrem' (by rw [hrm_eq]; exact ih.1), ?_⟩
    unfold bkwDeg bkwCodeg at ih ⊢
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [bkwDegRev, bkwCodegRev, dif_pos hrem', dif_pos hrem]
    rw [degNode_conjugate he μ r0 c0 hrem, hrm_eq, ih.2]

/-! ## 5. Part 4: Concrete Separation & Shifted Quadratic Match at `e = 2, λ = (2, 1)` -/

private theorem specht21_eval (z : Int) :
    spechtGradedDim 2 part21 z = (if (1 : Int) == z then 1 else 0) + (if (-1 : Int) == z then 1 else 0) := by
  have henum : enumSYTPaths part21 = [[(0, 0), (1, 0), (0, 1)], [(0, 0), (0, 1), (1, 0)]] := by decide
  have hd1 : bkwDeg 2 part21 [(0, 0), (0, 1), (1, 0)] = 1 := by decide
  have hd2 : bkwDeg 2 part21 [(0, 0), (1, 0), (0, 1)] = -1 := by decide
  unfold spechtGradedDim
  rw [henum]
  simp only [List.filter_cons, List.filter_nil, hd1, hd2]
  cases ((1 : Int) == z) <;> cases ((-1 : Int) == z) <;> rfl

private theorem llt11_eval (d : Nat) :
    lltStdCoeff 2 mp11 d = (if 0 == d then 1 else 0) + (if 1 == d then 1 else 0) := by
  have hall : (allLists (totalSize 2 mp11) (totalSize 2 mp11)).filter (isSYT 2 mp11) = [[0, 1], [1, 0]] := by decide
  have hi1 : lltInv 2 mp11 [0, 1] = 0 := by decide
  have hi2 : lltInv 2 mp11 [1, 0] = 1 := by decide
  unfold lltStdCoeff
  have hcomm : (allLists (totalSize 2 mp11) (totalSize 2 mp11)).filter
      (fun v => isSYT 2 mp11 v && (lltInv 2 mp11 v == d)) =
      ((allLists (totalSize 2 mp11) (totalSize 2 mp11)).filter (isSYT 2 mp11)).filter
        (fun v => lltInv 2 mp11 v == d) := by
    rw [List.filter_filter]
    congr 1; funext v; exact Bool.and_comm _ _
  rw [hcomm, hall]
  simp only [List.filter_cons, List.filter_nil, hi1, hi2]
  cases (0 == d) <;> cases (1 == d) <;> rfl

private theorem part4_concrete :
    spechtGradedDim 2 part21 1 = 1 ∧
    spechtGradedDim 2 part21 (-1) = 1 ∧
    (∀ z : Int, z ≠ 1 → z ≠ -1 → spechtGradedDim 2 part21 z = 0) ∧
    lltStdCoeff 1 mp21 0 = 2 ∧
    (∀ d : Nat, d ≠ 0 → lltStdCoeff 1 mp21 d = 0) ∧
    (∀ d : Nat, spechtGradedDim 2 part21 (2 * (d : Int) - 1) = lltStdCoeff 2 mp11 d) := by
  refine ⟨by rw [specht21_eval]; decide,
    by rw [specht21_eval]; decide,
    ?_,
    by decide,
    (part1_single mp21).2,
    ?_⟩
  · intro z h1 h2
    rw [specht21_eval, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)]
    rfl
  · intro d
    rw [specht21_eval, llt11_eval]
    cases d with
    | zero => decide
    | succ d' =>
      cases d' with
      | zero => decide
      | succ d'' =>
        have h1 : (1 : Int) ≠ 2 * ((d'' + 2 : Nat) : Int) - 1 := by omega
        have h2 : (-1 : Int) ≠ 2 * ((d'' + 2 : Nat) : Int) - 1 := by omega
        have h3 : 0 ≠ d'' + 2 := by omega
        have h4 : 1 ≠ d'' + 2 := by omega
        rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]

/-! ## 6. Assembly of the Main Theorem -/

private theorem main_proved :
    (∀ (k : Nat) (μ : MultiPartition k) (d : Nat),
      lltCoeff k (totalSize k μ) μ (fun _ => 1) d = lltStdCoeff k μ d) ∧
    (∀ (μ : MultiPartition 1),
      (∀ v : List Nat, lltInv 1 μ v = 0) ∧
      (∀ d : Nat, d ≠ 0 → lltStdCoeff 1 μ d = 0)) ∧
    (∀ (e : Nat) (μ : Partition) (p : List (Nat × Nat)),
      2 ≤ e → IsValidSYTPath μ p →
      bkwDeg e μ p + bkwCodeg e μ p = fockDefect e μ) ∧
    (∀ (e : Nat) (μ : Partition),
      μ.rows.length + rowLen μ 0 < e →
      (∀ p : List (Nat × Nat), IsValidSYTPath μ p → bkwDeg e μ p = 0) ∧
      (∀ z : Int, z ≠ 0 → spechtGradedDim e μ z = 0)) ∧
    (∀ (e : Nat) (μ : Partition) (p : List (Nat × Nat)),
      2 ≤ e → IsValidSYTPath μ p →
      IsValidSYTPath (conjugate μ) (transposePath p) ∧
      bkwDeg e (conjugate μ) (transposePath p) = bkwCodeg e μ p) ∧
    (spechtGradedDim 2 part21 1 = 1 ∧
      spechtGradedDim 2 part21 (-1) = 1 ∧
      (∀ z : Int, z ≠ 1 → z ≠ -1 → spechtGradedDim 2 part21 z = 0) ∧
      lltStdCoeff 1 mp21 0 = 2 ∧
      (∀ d : Nat, d ≠ 0 → lltStdCoeff 1 mp21 d = 0) ∧
      (∀ d : Nat, spechtGradedDim 2 part21 (2 * (d : Int) - 1) = lltStdCoeff 2 mp11 d)) :=
  ⟨part1_multilinear, part1_single, part2_defect_duality, part2_semisimple, part3_conjugation, part4_concrete⟩

end OMA.P_mo_404938

theorem OMA.solution : type_of% @OMA.S_mo_404938.main :=
  OMA.P_mo_404938.main_proved
