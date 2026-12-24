import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

open WeighingMatrix Matrix

namespace WMProof

private theorem pack {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ}
    (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (entries : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (gram : M * M.transpose = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  refine ⟨M.submatrix e e, fun i j => entries (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [submatrix_mul_equiv, gram]
  change (w : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
  rw [submatrix_one_equiv]

private theorem addOrders {a b w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} (ha : IsWeighingMatrix w A) (hb : IsWeighingMatrix w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  apply pack finSumFinEquiv.symm (fromBlocks A 0 0 B)
  · rintro (i|i) (j|j)
    exacts [ha.1 i j, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hb.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2, hb.2,
      ← fromBlocks_one, fromBlocks_smul]

private theorem doubleWeight {a w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    (ha : IsWeighingMatrix w A) :
    ∃ W, IsWeighingMatrix (n := a + a) (w + w) W := by
  apply pack finSumFinEquiv.symm (fromBlocks A A A (-A))
  · rintro (i|i) (j|j)
    exacts [ha.1 i j, ha.1 i j, ha.1 i j, ha.neg.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2,
      ← fromBlocks_one, fromBlocks_smul]

private theorem transport {n k targetN targetK : ℕ} (hn : n = targetN) (hk : k = targetK)
    (h : ∃ W, IsWeighingMatrix (n := n) k W) : ∃ W, IsWeighingMatrix (n := targetN) targetK W := by
  subst targetN targetK
  exact h

private def listDot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => 0

private def rotList (s : ℕ) (v : List ℤ) : List ℤ :=
  v.drop s ++ v.take s

private def pafSum (s : ℕ) (a b c d : List ℤ) : ℤ :=
  listDot a (rotList s a) + listDot b (rotList s b) +
  listDot c (rotList s c) + listDot d (rotList s d)

private def isTernaryList (v : List ℤ) : Bool :=
  v.all fun x => x == -1 || x == 0 || x == 1

private def pafZeroRange (m : ℕ) (a b c d : List ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => (pafSum (k + 1) a b c d == 0) && pafZeroRange m a b c d k

private def gsOk (m w : ℕ) (a b c d : List ℤ) : Bool :=
  (0 < m) &&
  (a.length == m) && (b.length == m) && (c.length == m) && (d.length == m) &&
  isTernaryList a && isTernaryList b && isTernaryList c && isTernaryList d &&
  (listDot a a + listDot b b + listDot c c + listDot d d == (w : ℤ)) &&
  pafZeroRange m a b c d (m / 2)

private theorem pafZeroRange_spec {m : ℕ} {a b c d : List ℤ} :
    ∀ k, pafZeroRange m a b c d k = true → ∀ s, 1 ≤ s → s ≤ k → pafSum s a b c d = 0
  | 0, _, _, _, _ => by omega
  | k + 1, h, s, hs1, hsk => by
    simp only [pafZeroRange, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hsk with rfl | hlt
    · exact h.1
    · exact pafZeroRange_spec k h.2 s hs1 (by omega)

private theorem isTernaryList_spec {v : List ℤ} (h : isTernaryList v = true) :
    ∀ i (hi : i < v.length), v[i] = -1 ∨ v[i] = 0 ∨ v[i] = 1 := by
  simp only [isTernaryList, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  intro i hi
  exact h v[i] (List.getElem_mem hi)

private theorem listDot_eq_sum : ∀ {m : ℕ} {a b : List ℤ} (ha : a.length = m) (hb : b.length = m),
    listDot a b = ∑ k : Fin m, a[k.val]'(ha ▸ k.isLt) * b[k.val]'(hb ▸ k.isLt)
  | 0, [], [], _, _ => by simp [listDot]
  | _ + 1, x :: xs, y :: ys, ha, hb => by
    have ha' : xs.length = _ := Nat.succ.inj ha
    have hb' : ys.length = _ := Nat.succ.inj hb
    rw [listDot, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [listDot_eq_sum ha' hb']
  | 0, _ :: _, _, ha, _ => by simp at ha
  | 0, _, _ :: _, _, hb => by simp at hb
  | _ + 1, [], _, ha, _ => by simp at ha
  | _ + 1, _, [], _, hb => by simp at hb

private theorem rotList_getElem {m s : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m)
    (hs : s < m) (k : Fin m) :
    (rotList s v)[k.val]'(by simp [rotList, hv]; omega) =
      v[(k + ⟨s, hs⟩).val]'(by rw [hv]; exact Fin.isLt _) := by
  have hfin : (k + ⟨s, hs⟩).val = (k.val + s) % m := rfl
  simp only [rotList]
  by_cases h : k.val < m - s
  · rw [List.getElem_append_left (by simp [hv]; omega), List.getElem_drop]
    congr 1
    rw [hfin, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [List.getElem_append_right (by simp [hv]; omega), List.getElem_take]
    simp only [List.length_drop, hv]
    congr 1
    rw [hfin]
    have hlt : k.val + s < m + m := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private def circ {m : ℕ} [NeZero m] (v : List ℤ) (hv : v.length = m) :
    Matrix (Fin m) (Fin m) ℤ :=
  fun i j => v[(j - i).val]'(hv ▸ (j - i).isLt)

private theorem circ_comm {m : ℕ} [NeZero m] {u v : List ℤ}
    (hu : u.length = m) (hv : v.length = m) :
    circ u hu * circ v hv = circ v hv * circ u hu := by
  ext i j
  simp only [Matrix.mul_apply, circ]
  refine Fintype.sum_equiv (Equiv.subLeft (i + j)) _ _ fun k => ?_
  have h1 : Equiv.subLeft (i + j) k - i = j - k := by dsimp [Equiv.subLeft]; abel
  have h2 : j - Equiv.subLeft (i + j) k = k - i := by dsimp [Equiv.subLeft]; abel
  simp only [h1, h2, mul_comm]

private theorem circ_transpose_comm {m : ℕ} [NeZero m] {u v : List ℤ}
    (hu : u.length = m) (hv : v.length = m) :
    (circ u hu).transpose * circ v hv = circ v hv * (circ u hu).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circ]
  let e : Fin m ≃ Fin m :=
    ⟨fun k => i + j - k, fun k => i + j - k, fun k => sub_sub_cancel (i + j) k, fun k => sub_sub_cancel (i + j) k⟩
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have h1 : e k - i = j - k := by dsimp [e]; abel
  have h2 : e k - j = i - k := by dsimp [e]; abel
  simp only [h1, h2]
  rw [mul_comm]

private theorem circ_transpose_comm_self {m : ℕ} [NeZero m] {u v : List ℤ}
    (hu : u.length = m) (hv : v.length = m) :
    (circ u hu).transpose * (circ v hv).transpose =
      (circ v hv).transpose * (circ u hu).transpose := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, circ_comm hv hu]

private def revMat (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if i + j = 0 then 1 else 0

private theorem revMat_transpose (m : ℕ) [NeZero m] : (revMat m).transpose = revMat m := by
  ext i j
  simp only [Matrix.transpose_apply, revMat, add_comm]

private theorem revMat_mul_revMat (m : ℕ) [NeZero m] : revMat m * revMat m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (-i)]
  · simp only [add_neg_cancel, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst j; simp
    · have hne : -i + j ≠ 0 := fun h => hij (neg_inj.mp (eq_neg_of_add_eq_zero_left h))
      simp [hij, hne]
  · intro k _ hk
    have hik : i + k ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_right h)
    simp [hik]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem circ_mul_revMat_transpose {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m) :
    (circ v hv * revMat m).transpose = circ v hv * revMat m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, circ, revMat]
  rw [Finset.sum_eq_single (-i), Finset.sum_eq_single (-j)]
  · simp only [neg_add_cancel, ↓reduceIte, mul_one]
    have hidx : (-i - j : Fin m) = -j - i := by abel
    simp only [hidx]
  · intro k _ hk
    have hjk : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    have hik : k + i ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem circT_mul_revMat_transpose {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m) :
    ((circ v hv).transpose * revMat m).transpose = (circ v hv).transpose * revMat m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, circ, revMat]
  rw [Finset.sum_eq_single (-i), Finset.sum_eq_single (-j)]
  · simp only [neg_add_cancel, ↓reduceIte, mul_one]
    have hidx : (j - -i : Fin m) = i - -j := by abel
    simp only [hidx]
  · intro k _ hk
    have hjk : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    have hik : k + i ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem revMat_mul_circT {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m) :
    revMat m * (circ v hv).transpose = circ v hv * revMat m := by
  have h := circ_mul_revMat_transpose hv
  rw [Matrix.transpose_mul, revMat_transpose] at h
  exact h

private theorem revMat_mul_circ {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m) :
    revMat m * circ v hv = (circ v hv).transpose * revMat m := by
  have h := circT_mul_revMat_transpose hv
  rw [Matrix.transpose_mul, revMat_transpose, Matrix.transpose_transpose] at h
  exact h

private theorem circ_mul_transpose_apply {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m)
    (i j : Fin m) :
    (circ v hv * (circ v hv).transpose) i j =
      ∑ k : Fin m, v[k.val]'(hv ▸ k.isLt) * v[(k + (i - j)).val]'(hv ▸ (k + (i - j)).isLt) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circ]
  let e : Fin m ≃ Fin m :=
    ⟨fun k => k - i, fun k => k + i, fun k => sub_add_cancel k i, fun k => add_sub_cancel_right k i⟩
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have h2 : (k - i) + (i - j) = k - j := by abel
  dsimp [e]
  simp only [h2]

private theorem paf_symm {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m) (s : Fin m) :
    (∑ k : Fin m, v[k.val]'(hv ▸ k.isLt) * v[(k + (-s)).val]'(hv ▸ (k + (-s)).isLt)) =
      ∑ k : Fin m, v[k.val]'(hv ▸ k.isLt) * v[(k + s).val]'(hv ▸ (k + s).isLt) := by
  let e : Fin m ≃ Fin m :=
    ⟨fun k => k - s, fun k => k + s, fun k => sub_add_cancel k s, fun k => add_sub_cancel_right k s⟩
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have h1 : k + -s + s = k := by abel
  have h2 : k - s = k + -s := sub_eq_add_neg k s
  dsimp [e]
  simp only [h2, h1]
  rw [mul_comm]

private theorem circ_mul_revMat_entries {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m)
    (ht : ∀ i (hi : i < v.length), v[i] = -1 ∨ v[i] = 0 ∨ v[i] = 1) (i j : Fin m) :
    (circ v hv * revMat m) i j = -1 ∨ (circ v hv * revMat m) i j = 0 ∨ (circ v hv * revMat m) i j = 1 := by
  simp only [Matrix.mul_apply, circ, revMat]
  rw [Finset.sum_eq_single (-j)]
  · simp only [neg_add_cancel, ↓reduceIte, mul_one]
    exact ht _ _
  · intro k _ hk
    have hjk : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem circT_mul_revMat_entries {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m)
    (ht : ∀ i (hi : i < v.length), v[i] = -1 ∨ v[i] = 0 ∨ v[i] = 1) (i j : Fin m) :
    ((circ v hv).transpose * revMat m) i j = -1 ∨
    ((circ v hv).transpose * revMat m) i j = 0 ∨
    ((circ v hv).transpose * revMat m) i j = 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, revMat]
  rw [Finset.sum_eq_single (-j)]
  · simp only [neg_add_cancel, ↓reduceIte, mul_one]
    exact ht _ _
  · intro k _ hk
    have hjk : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
    simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem circ_entries {m : ℕ} [NeZero m] {v : List ℤ} (hv : v.length = m)
    (ht : ∀ i (hi : i < v.length), v[i] = -1 ∨ v[i] = 0 ∨ v[i] = 1) (i j : Fin m) :
    circ v hv i j = -1 ∨ circ v hv i j = 0 ∨ circ v hv i j = 1 :=
  ht _ _

private theorem neg_ternary {x : ℤ} (h : x = -1 ∨ x = 0 ∨ x = 1) :
    -x = -1 ∨ -x = 0 ∨ -x = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

private def block4 {m : ℕ} (Q : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℤ :=
  fun i j => Q i.1 j.1 i.2 j.2

private theorem block4_mul_transpose {m : ℕ}
    (Q : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (i j : Fin 4 × Fin m) :
    (block4 Q * (block4 Q).transpose) i j =
      (∑ k : Fin 4, Q i.1 k * (Q j.1 k).transpose) i.2 j.2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, block4, Matrix.sum_apply, Fintype.sum_prod_type]

private theorem gs_exists_weighing {m w : ℕ} {a b c d : List ℤ} (hok : gsOk m w a b c d = true) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  simp only [gsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, ha⟩, hb⟩, hc⟩, hd⟩, hta⟩, htb⟩, htc⟩, htd⟩, hw⟩, hpaf⟩ := hok
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hpaf_spec := pafZeroRange_spec (m / 2) hpaf
  let A := circ a ha
  let B := circ b hb
  let C := circ c hc
  let D := circ d hd
  let R := revMat m
  have hgram : A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose = (w : ℤ) • 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [circ_mul_transpose_apply ha i j, circ_mul_transpose_apply hb i j,
        circ_mul_transpose_apply hc i j, circ_mul_transpose_apply hd i j]
    by_cases hij : i = j
    · subst j
      simp only [sub_self, add_zero, ↓reduceIte, mul_one]
      rw [← listDot_eq_sum ha ha, ← listDot_eq_sum hb hb,
          ← listDot_eq_sum hc hc, ← listDot_eq_sum hd hd]
      exact hw
    · simp only [if_neg hij, mul_zero]
      set s := i - j
      have hs0 : s ≠ 0 := sub_ne_zero.mpr hij
      have hsp : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs0 (Fin.ext h))
      by_cases hle : s.val ≤ m / 2
      · have hs_lt : s.val < m := s.isLt
        have hp := hpaf_spec s.val hsp hle
        simp only [pafSum] at hp
        rw [listDot_eq_sum ha (by simp [rotList, ha]),
            listDot_eq_sum hb (by simp [rotList, hb]),
            listDot_eq_sum hc (by simp [rotList, hc]),
            listDot_eq_sum hd (by simp [rotList, hd])] at hp
        simp_rw [rotList_getElem ha hs_lt, rotList_getElem hb hs_lt,
                 rotList_getElem hc hs_lt, rotList_getElem hd hs_lt] at hp
        exact hp
      · have hns_lt : (-s).val < m := (-s).isLt
        have hns_val : (-s).val = m - s.val := by
          rw [Fin.val_neg]
          simp [hs0]
        have hns_pos : 1 ≤ (-s).val := by omega
        have hns_le : (-s).val ≤ m / 2 := by omega
        have hp := hpaf_spec (-s).val hns_pos hns_le
        simp only [pafSum] at hp
        rw [listDot_eq_sum ha (by simp [rotList, ha]),
            listDot_eq_sum hb (by simp [rotList, hb]),
            listDot_eq_sum hc (by simp [rotList, hc]),
            listDot_eq_sum hd (by simp [rotList, hd])] at hp
        simp_rw [rotList_getElem ha hns_lt, rotList_getElem hb hns_lt,
                 rotList_getElem hc hns_lt, rotList_getElem hd hns_lt] at hp
        rw [paf_symm ha s, paf_symm hb s, paf_symm hc s, paf_symm hd s] at hp
        exact hp
  let Q : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ
    | 0, 0 => A | 0, 1 => B * R | 0, 2 => C * R | 0, 3 => D * R
    | 1, 0 => -(B * R) | 1, 1 => A | 1, 2 => -(D.transpose * R) | 1, 3 => C.transpose * R
    | 2, 0 => -(C * R) | 2, 1 => D.transpose * R | 2, 2 => A | 2, 3 => -(B.transpose * R)
    | 3, 0 => -(D * R) | 3, 1 => -(C.transpose * R) | 3, 2 => B.transpose * R | 3, 3 => A
  have e : Fin (4 * m) ≃ Fin 4 × Fin m := finProdFinEquiv.symm
  refine pack e (block4 Q) ?_ ?_
  · rintro ⟨i, r⟩ ⟨j, col⟩
    fin_cases i <;> fin_cases j <;> dsimp [Q, block4]
    · exact circ_entries ha (isTernaryList_spec hta) r col
    · exact circ_mul_revMat_entries hb (isTernaryList_spec htb) r col
    · exact circ_mul_revMat_entries hc (isTernaryList_spec htc) r col
    · exact circ_mul_revMat_entries hd (isTernaryList_spec htd) r col
    · exact neg_ternary (circ_mul_revMat_entries hb (isTernaryList_spec htb) r col)
    · exact circ_entries ha (isTernaryList_spec hta) r col
    · exact neg_ternary (circT_mul_revMat_entries hd (isTernaryList_spec htd) r col)
    · exact circT_mul_revMat_entries hc (isTernaryList_spec htc) r col
    · exact neg_ternary (circ_mul_revMat_entries hc (isTernaryList_spec htc) r col)
    · exact circT_mul_revMat_entries hd (isTernaryList_spec htd) r col
    · exact circ_entries ha (isTernaryList_spec hta) r col
    · exact neg_ternary (circT_mul_revMat_entries hb (isTernaryList_spec htb) r col)
    · exact neg_ternary (circ_mul_revMat_entries hd (isTernaryList_spec htd) r col)
    · exact neg_ternary (circT_mul_revMat_entries hc (isTernaryList_spec htc) r col)
    · exact circT_mul_revMat_entries hb (isTernaryList_spec htb) r col
    · exact circ_entries ha (isTernaryList_spec hta) r col
  · ext ⟨i, r⟩ ⟨j, col⟩
    rw [block4_mul_transpose]
    have hRR : R * R = 1 := revMat_mul_revMat m
    have rr (X Y : Matrix (Fin m) (Fin m) ℤ) : (X * R) * (R * Y) = X * Y := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR, Matrix.one_mul]
    have sqR (X : Matrix (Fin m) (Fin m) ℤ) (hRX : R * X.transpose = X * R) :
        (X * R) * (X * R) = X * X.transpose := by
      calc (X * R) * (X * R) = (X * R) * (R * X.transpose) := congrArg ((X * R) * ·) hRX.symm
        _ = X * X.transpose := rr X X.transpose
    have sqTR (X : Matrix (Fin m) (Fin m) ℤ) (hRX : R * X = X.transpose * R)
        (hXX : X * X.transpose = X.transpose * X) :
        (X.transpose * R) * (X.transpose * R) = X * X.transpose := by
      calc (X.transpose * R) * (X.transpose * R) = (X.transpose * R) * (R * X) :=
            congrArg ((X.transpose * R) * ·) hRX.symm
        _ = X.transpose * X := rr X.transpose X
        _ = X * X.transpose := hXX.symm
    have cR (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y = Y * X) (hRX : R * X.transpose = X * R) :
        X * -(Y * R) + (Y * R) * X.transpose = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_assoc Y R X.transpose, hRX, ← Matrix.mul_assoc Y X R,
          ← hXY, Matrix.mul_assoc X Y R, neg_add_cancel]
    have cRN (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y = Y * X) (hRX : R * X.transpose = X * R) :
        -(Y * R) * X.transpose + X * (Y * R) = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc Y R X.transpose, hRX, ← Matrix.mul_assoc Y X R,
          ← hXY, Matrix.mul_assoc X Y R, neg_add_cancel]
    have cTR (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y.transpose = Y.transpose * X)
        (hRX : R * X.transpose = X * R) :
        X * (Y.transpose * R) + -(Y.transpose * R) * X.transpose = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc Y.transpose R X.transpose, hRX,
          ← Matrix.mul_assoc Y.transpose X R, ← hXY, Matrix.mul_assoc X Y.transpose R, add_neg_cancel]
    have cTRN (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y.transpose = Y.transpose * X)
        (hRX : R * X.transpose = X * R) :
        X * -(Y.transpose * R) + (Y.transpose * R) * X.transpose = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_assoc Y.transpose R X.transpose, hRX,
          ← Matrix.mul_assoc Y.transpose X R, ← hXY, Matrix.mul_assoc X Y.transpose R, neg_add_cancel]
    have cD1 (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y = Y * X)
        (hRY : R * Y = Y.transpose * R) (hRX : R * X = X.transpose * R) :
        (X * R) * -(Y.transpose * R) + (Y * R) * (X.transpose * R) = 0 := by
      calc (X * R) * -(Y.transpose * R) + (Y * R) * (X.transpose * R)
          = -((X * R) * (R * Y)) + (Y * R) * (R * X) := by
              rw [Matrix.mul_neg, ← hRY, ← hRX]
        _ = -(X * Y) + Y * X := by rw [rr, rr]
        _ = 0 := by rw [hXY, neg_add_cancel]
    have cD2 (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y = Y * X)
        (hRY : R * Y = Y.transpose * R) (hRX : R * X = X.transpose * R) :
        (X * R) * (Y.transpose * R) + (Y * R) * -(X.transpose * R) = 0 := by
      rw [add_comm]
      calc (Y * R) * -(X.transpose * R) + (X * R) * (Y.transpose * R)
          = -((Y * R) * (R * X)) + (X * R) * (R * Y) := by rw [Matrix.mul_neg, ← hRX, ← hRY]
        _ = -(Y * X) + X * Y := by rw [rr, rr]
        _ = 0 := by rw [hXY, neg_add_cancel]
    have cD3 (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y = Y * X)
        (hRY : R * Y.transpose = Y * R) (hRX : R * X.transpose = X * R) :
        -(X.transpose * R) * (Y * R) + (Y.transpose * R) * (X * R) = 0 := by
      calc -(X.transpose * R) * (Y * R) + (Y.transpose * R) * (X * R)
          = -((X.transpose * R) * (R * Y.transpose)) + (Y.transpose * R) * (R * X.transpose) := by
              rw [Matrix.neg_mul, ← hRY, ← hRX]
        _ = -(X.transpose * Y.transpose) + Y.transpose * X.transpose := by rw [rr, rr]
        _ = -(Y * X).transpose + (X * Y).transpose := by simp only [Matrix.transpose_mul]
        _ = 0 := by rw [hXY, neg_add_cancel]
    have cD4 (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y.transpose = Y.transpose * X)
        (hRY : R * Y.transpose = Y * R) (hRX : R * X = X.transpose * R) :
        -(X * R) * -(Y * R) + (Y.transpose * R) * -(X.transpose * R) = 0 := by
      calc -(X * R) * -(Y * R) + (Y.transpose * R) * -(X.transpose * R)
          = (X * R) * (R * Y.transpose) + -((Y.transpose * R) * (R * X)) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_neg, ← hRY, ← hRX]
        _ = X * Y.transpose + -(Y.transpose * X) := by rw [rr, rr]
        _ = 0 := by rw [hXY, add_neg_cancel]
    have cD5 (X Y : Matrix (Fin m) (Fin m) ℤ) (hXY : X * Y.transpose = Y.transpose * X)
        (hRY : R * Y.transpose = Y * R) (hRX : R * X = X.transpose * R) :
        -(X * R) * -(Y * R) + -(Y.transpose * R) * (X.transpose * R) = 0 := by
      calc -(X * R) * -(Y * R) + -(Y.transpose * R) * (X.transpose * R)
          = (X * R) * (R * Y.transpose) + -((Y.transpose * R) * (R * X)) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, ← hRY, ← hRX]
        _ = X * Y.transpose + -(Y.transpose * X) := by rw [rr, rr]
        _ = 0 := by rw [hXY, add_neg_cancel]
    have hBR : (B * R).transpose = B * R := circ_mul_revMat_transpose hb
    have hCR : (C * R).transpose = C * R := circ_mul_revMat_transpose hc
    have hDR : (D * R).transpose = D * R := circ_mul_revMat_transpose hd
    have hBTR : (B.transpose * R).transpose = B.transpose * R := circT_mul_revMat_transpose hb
    have hCTR : (C.transpose * R).transpose = C.transpose * R := circT_mul_revMat_transpose hc
    have hDTR : (D.transpose * R).transpose = D.transpose * R := circT_mul_revMat_transpose hd
    have hAB : A * B = B * A := circ_comm ha hb
    have hAC : A * C = C * A := circ_comm ha hc
    have hAD : A * D = D * A := circ_comm ha hd
    have hBC : B * C = C * B := circ_comm hb hc
    have hBD : B * D = D * B := circ_comm hb hd
    have hCD : C * D = D * C := circ_comm hc hd
    have hABT : A * B.transpose = B.transpose * A := (circ_transpose_comm hb ha).symm
    have hACT : A * C.transpose = C.transpose * A := (circ_transpose_comm hc ha).symm
    have hADT : A * D.transpose = D.transpose * A := (circ_transpose_comm hd ha).symm
    have hBCT : B * C.transpose = C.transpose * B := (circ_transpose_comm hc hb).symm
    have hBDT : B * D.transpose = D.transpose * B := (circ_transpose_comm hd hb).symm
    have hCBT : C * B.transpose = B.transpose * C := (circ_transpose_comm hb hc).symm
    have hCDT : C * D.transpose = D.transpose * C := (circ_transpose_comm hd hc).symm
    have hDBT : D * B.transpose = B.transpose * D := (circ_transpose_comm hb hd).symm
    have hDCT : D * C.transpose = C.transpose * D := (circ_transpose_comm hc hd).symm
    have hBBT : B * B.transpose = B.transpose * B := (circ_transpose_comm hb hb).symm
    have hCCT : C * C.transpose = C.transpose * C := (circ_transpose_comm hc hc).symm
    have hDDT : D * D.transpose = D.transpose * D := (circ_transpose_comm hd hd).symm
    have hRA : R * A.transpose = A * R := revMat_mul_circT ha
    have hRB : R * B.transpose = B * R := revMat_mul_circT hb
    have hRC : R * C.transpose = C * R := revMat_mul_circT hc
    have hRD : R * D.transpose = D * R := revMat_mul_circT hd
    have hRBT : R * B = B.transpose * R := revMat_mul_circ hb
    have hRCT : R * C = C.transpose * R := revMat_mul_circ hc
    have hRDT : R * D = D.transpose * R := revMat_mul_circ hd
    fin_cases i <;> fin_cases j
    · -- (0, 0)
      have hM : ∑ k : Fin 4, Q 0 k * (Q 0 k).transpose = (w : ℤ) • 1 := by
        simp only [Fin.sum_univ_four, Q, hBR, hCR, hDR, sqR B hRB, sqR C hRC, sqR D hRD]
        exact hgram
      simp [hM, Matrix.one_apply]
    · -- (0, 1)
      have hM : ∑ k : Fin 4, Q 0 k * (Q 1 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hBR, hDTR, hCTR]
        calc A * -(B * R) + B * R * A.transpose + C * R * -(D.transpose * R) + D * R * (C.transpose * R)
            = (A * -(B * R) + (B * R) * A.transpose) + ((C * R) * -(D.transpose * R) + (D * R) * (C.transpose * R)) := by abel
          _ = 0 := by rw [cR A B hAB hRA, cD1 C D hCD hRDT hRCT, add_zero]
      simp [hM]
    · -- (0, 2)
      have hM : ∑ k : Fin 4, Q 0 k * (Q 2 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hCR, hDTR, hBTR]
        calc A * -(C * R) + B * R * (D.transpose * R) + C * R * A.transpose + D * R * -(B.transpose * R)
            = (A * -(C * R) + (C * R) * A.transpose) + ((B * R) * (D.transpose * R) + (D * R) * -(B.transpose * R)) := by abel
          _ = 0 := by rw [cR A C hAC hRA, cD2 B D hBD hRDT hRBT, add_zero]
      simp [hM]
    · -- (0, 3)
      have hM : ∑ k : Fin 4, Q 0 k * (Q 3 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hDR, hCTR, hBTR]
        calc A * -(D * R) + B * R * -(C.transpose * R) + C * R * (B.transpose * R) + D * R * A.transpose
            = (A * -(D * R) + (D * R) * A.transpose) + ((B * R) * -(C.transpose * R) + (C * R) * (B.transpose * R)) := by abel
          _ = 0 := by rw [cR A D hAD hRA, cD1 B C hBC hRCT hRBT, add_zero]
      simp [hM]
    · -- (1, 0)
      have hM : ∑ k : Fin 4, Q 1 k * (Q 0 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hBR, hCR, hDR]
        calc -(B * R) * A.transpose + A * (B * R) + -(D.transpose * R) * (C * R) + C.transpose * R * (D * R)
            = (-(B * R) * A.transpose + A * (B * R)) + (-(D.transpose * R) * (C * R) + (C.transpose * R) * (D * R)) := by abel
          _ = 0 := by rw [cRN A B hAB hRA, cD3 D C hCD.symm hRC hRD, add_zero]
      simp [hM]
    · -- (1, 1)
      have hM : ∑ k : Fin 4, Q 1 k * (Q 1 k).transpose = (w : ℤ) • 1 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hBR, hDTR, hCTR, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          sqR B hRB, sqTR D hRDT hDDT, sqTR C hRCT hCCT]
        calc B * B.transpose + A * A.transpose + D * D.transpose + C * C.transpose
            = A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose := by abel
          _ = (w : ℤ) • 1 := hgram
      simp [hM, Matrix.one_apply]
    · -- (1, 2)
      have hM : ∑ k : Fin 4, Q 1 k * (Q 2 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hCR, hDTR, hBTR]
        calc -(B * R) * -(C * R) + A * (D.transpose * R) + -(D.transpose * R) * A.transpose + C.transpose * R * -(B.transpose * R)
            = (-(B * R) * -(C * R) + (C.transpose * R) * -(B.transpose * R)) + (A * (D.transpose * R) + -(D.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD4 B C hBCT hRC hRBT, cTR A D hADT hRA, add_zero]
      simp [hM]
    · -- (1, 3)
      have hM : ∑ k : Fin 4, Q 1 k * (Q 3 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hDR, hCTR, hBTR]
        calc -(B * R) * -(D * R) + A * -(C.transpose * R) + -(D.transpose * R) * (B.transpose * R) + C.transpose * R * A.transpose
            = (-(B * R) * -(D * R) + -(D.transpose * R) * (B.transpose * R)) + (A * -(C.transpose * R) + (C.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD5 B D hBDT hRD hRBT, cTRN A C hACT hRA, add_zero]
      simp [hM]
    · -- (2, 0)
      have hM : ∑ k : Fin 4, Q 2 k * (Q 0 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hCR, hBR, hDR]
        calc -(C * R) * A.transpose + D.transpose * R * (B * R) + A * (C * R) + -(B.transpose * R) * (D * R)
            = (-(C * R) * A.transpose + A * (C * R)) + (-(B.transpose * R) * (D * R) + (D.transpose * R) * (B * R)) := by abel
          _ = 0 := by rw [cRN A C hAC hRA, cD3 B D hBD hRD hRB, add_zero]
      simp [hM]
    · -- (2, 1)
      have hM : ∑ k : Fin 4, Q 2 k * (Q 1 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hBR, hDTR, hCTR]
        calc -(C * R) * -(B * R) + D.transpose * R * A.transpose + A * -(D.transpose * R) + -(B.transpose * R) * (C.transpose * R)
            = (-(C * R) * -(B * R) + -(B.transpose * R) * (C.transpose * R)) + (A * -(D.transpose * R) + (D.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD5 C B hCBT hRB hRCT, cTRN A D hADT hRA, add_zero]
      simp [hM]
    · -- (2, 2)
      have hM : ∑ k : Fin 4, Q 2 k * (Q 2 k).transpose = (w : ℤ) • 1 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hCR, hDTR, hBTR, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          sqR C hRC, sqTR D hRDT hDDT, sqTR B hRBT hBBT]
        calc C * C.transpose + D * D.transpose + A * A.transpose + B * B.transpose
            = A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose := by abel
          _ = (w : ℤ) • 1 := hgram
      simp [hM, Matrix.one_apply]
    · -- (2, 3)
      have hM : ∑ k : Fin 4, Q 2 k * (Q 3 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hDR, hCTR, hBTR]
        calc -(C * R) * -(D * R) + D.transpose * R * -(C.transpose * R) + A * (B.transpose * R) + -(B.transpose * R) * A.transpose
            = (-(C * R) * -(D * R) + (D.transpose * R) * -(C.transpose * R)) + (A * (B.transpose * R) + -(B.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD4 C D hCDT hRD hRCT, cTR A B hABT hRA, add_zero]
      simp [hM]
    · -- (3, 0)
      have hM : ∑ k : Fin 4, Q 3 k * (Q 0 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hDR, hBR, hCR]
        calc -(D * R) * A.transpose + -(C.transpose * R) * (B * R) + B.transpose * R * (C * R) + A * (D * R)
            = (-(D * R) * A.transpose + A * (D * R)) + (-(C.transpose * R) * (B * R) + (B.transpose * R) * (C * R)) := by abel
          _ = 0 := by rw [cRN A D hAD hRA, cD3 C B hBC.symm hRB hRC, add_zero]
      simp [hM]
    · -- (3, 1)
      have hM : ∑ k : Fin 4, Q 3 k * (Q 1 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hBR, hDTR, hCTR]
        calc -(D * R) * -(B * R) + -(C.transpose * R) * A.transpose + B.transpose * R * -(D.transpose * R) + A * (C.transpose * R)
            = (-(D * R) * -(B * R) + (B.transpose * R) * -(D.transpose * R)) + (A * (C.transpose * R) + -(C.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD4 D B hDBT hRB hRDT, cTR A C hACT hRA, add_zero]
      simp [hM]
    · -- (3, 2)
      have hM : ∑ k : Fin 4, Q 3 k * (Q 2 k).transpose = 0 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hCR, hDTR, hBTR]
        calc -(D * R) * -(C * R) + -(C.transpose * R) * (D.transpose * R) + B.transpose * R * A.transpose + A * -(B.transpose * R)
            = (-(D * R) * -(C * R) + -(C.transpose * R) * (D.transpose * R)) + (A * -(B.transpose * R) + (B.transpose * R) * A.transpose) := by abel
          _ = 0 := by rw [cD5 D C hDCT hRC hRDT, cTRN A B hABT hRA, add_zero]
      simp [hM]
    · -- (3, 3)
      have hM : ∑ k : Fin 4, Q 3 k * (Q 3 k).transpose = (w : ℤ) • 1 := by
        simp only [Fin.sum_univ_four, Q, Matrix.transpose_neg, hDR, hCTR, hBTR, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          sqR D hRD, sqTR C hRCT hCCT, sqTR B hRBT hBBT]
        calc D * D.transpose + C * C.transpose + B * B.transpose + A * A.transpose
            = A * A.transpose + B * B.transpose + C * C.transpose + D * D.transpose := by abel
          _ = (w : ℤ) • 1 := hgram
      simp [hM, Matrix.one_apply]

private abbrev WEntry := ℕ × ℕ × List ℤ × List ℤ × List ℤ × List ℤ

private def chunkOk (L : List WEntry) : Bool :=
  L.all fun x => gsOk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

private theorem exists_of_chunk {L : List WEntry} (hL : chunkOk L = true) {m w : ℕ}
    (hmem : L.any (fun x => x.1 == m && x.2.1 == w) = true) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  simp only [chunkOk, List.all_eq_true] at hL
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
  obtain ⟨x, hx, rfl, rfl⟩ := hmem
  exact gs_exists_weighing (hL x hx)

private def chunk0 : List WEntry := [
  (3, 5, [1, 1, 0], [1, -1, 1], [0, 0, 0], [0, 0, 0]),
  (3, 6, [1, 0, 1], [0, 1, 0], [1, 1, -1], [0, 0, 0]),
  (3, 7, [1, 1, 0], [0, 1, 0], [-1, 1, 1], [0, 1, 0]),
  (3, 8, [1, 0, 1], [0, 1, 1], [1, -1, 0], [1, 0, -1]),
  (3, 9, [1, 1, 1], [0, 1, -1], [-1, 1, 0], [0, 1, -1]),
  (3, 10, [1, 1, 1], [1, 1, -1], [0, -1, 1], [0, -1, 1]),
  (3, 12, [1, 1, 1], [-1, 1, 1], [-1, 1, 1], [1, 1, -1]),
  (5, 9, [1, 1, 0, 1, 0], [0, 1, 0, -1, 0], [1, -1, -1, 1, 0], [0, 0, 0, 0, 0]),
  (5, 10, [0, 0, 1, 0, 1], [1, 0, 0, 0, 1], [1, 1, 0, -1, 0], [1, -1, 1, 0, 0]),
  (5, 11, [1, -1, 1, 1, 1], [0, -1, 1, 1, 0], [0, 0, 0, 1, 0], [0, 0, -1, 1, 0]),
  (5, 12, [1, 1, 1, -1, 1], [1, 0, 0, 0, 0], [1, -1, 1, 0, 0], [1, 0, -1, 0, 1]),
  (5, 13, [1, 0, 1, 1, 0], [-1, 1, 0, 1, 1], [1, 0, 0, 0, -1], [0, 1, 1, -1, -1]),
  (5, 14, [1, 1, 1, 1, -1], [0, 1, 1, 1, -1], [0, 1, 0, -1, 1], [1, -1, 0, 0, 0]),
  (5, 15, [1, 0, 0, 1, 1], [1, -1, 0, 1, 1], [1, 0, 0, -1, 1], [-1, 1, 1, -1, 1]),
  (5, 16, [1, 1, 1, 1, 0], [-1, 0, 1, 1, -1], [1, 0, -1, 1, -1], [1, 1, -1, 0, -1]),
  (5, 17, [1, 1, 0, 1, 1], [1, -1, 1, 1, -1], [1, -1, -1, 0, 1], [1, 1, -1, 0, -1]),
  (5, 18, [1, 0, 1, 1, 1], [-1, 1, -1, 1, 1], [1, 1, -1, -1, 1], [-1, 1, 0, 1, -1]),
  (5, 20, [1, 1, 1, 1, -1], [1, -1, 1, 1, 1], [1, 1, -1, 1, -1], [-1, 1, 1, 1, -1]),
  (6, 13, [1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1], [0, 1, -1, 1, 0, -1], [1, -1, 0, -1, 0, 1]),
  (6, 15, [-1, 0, 1, 1, 1, 1], [1, 1, 0, -1, 1, 0], [0, 0, 0, 0, 0, 1], [0, 1, 1, -1, 1, -1])
]
private def chunk1 : List WEntry := [
  (6, 17, [-1, 1, 1, 1, 1, 0], [-1, 1, 1, 1, -1, 1], [0, 1, 0, 1, 1, -1], [0, 0, 0, 1, 0, -1]),
  (6, 19, [1, -1, 1, 1, 1, 0], [1, 1, 1, -1, 1, 0], [0, 1, 1, 1, -1, -1], [0, 1, -1, 0, 1, -1]),
  (6, 21, [1, -1, 1, 1, 1, 1], [-1, 1, -1, 1, 1, 1], [1, -1, 1, 0, -1, 1], [1, 0, -1, -1, 0, 1]),
  (7, 13, [-1, 0, 1, -1, 1, 1, 1], [0, 0, 1, 0, 1, 0, 0], [0, 1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 0, 1, 1]),
  (7, 14, [1, 1, 1, 0, 0, -1, 1], [1, 1, -1, 0, 0, 1, 0], [-1, 1, 1, -1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0]),
  (7, 15, [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 1, -1, 0], [1, 1, 0, 0, 0, -1, 0], [0, 1, -1, 0, 1, -1, 1]),
  (7, 16, [1, 1, 1, 1, 1, 0, -1], [-1, -1, 1, 0, 1, -1, 1], [0, 1, 1, -1, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0]),
  (7, 17, [-1, 1, 1, 1, 1, 1, -1], [1, 1, 0, 0, 1, 0, -1], [1, 1, 0, 1, -1, 1, -1], [0, 0, 0, 0, 0, 0, 0]),
  (7, 18, [1, -1, 1, 1, 0, 1, 1], [1, 1, 0, 0, -1, 0, 0], [1, 1, 1, -1, 1, -1, -1], [0, 0, 0, 0, 0, 1, -1]),
  (7, 19, [1, 0, 1, 0, 0, 1, 1], [1, 1, 0, 0, -1, 0, 0], [1, 1, -1, 1, -1, -1, 1], [-1, 1, 1, -1, 0, 0, 1]),
  (7, 20, [1, -1, 1, 1, 0, 1, 1], [1, 1, 1, 0, 1, -1, -1], [0, -1, 0, 1, -1, 1, 0], [-1, -1, 0, 0, 1, 0, 1]),
  (7, 21, [1, 1, 1, 1, -1, 0, 1], [1, 0, 0, 0, -1, 1, 1], [-1, 1, 0, 1, 0, -1, 1], [0, -1, 1, -1, -1, 1, 1]),
  (7, 22, [1, 1, 0, 1, -1, 1, 1], [1, -1, 0, 1, -1, 1, 1], [-1, 0, 1, 1, 0, 0, 0], [1, -1, 1, 1, 1, -1, -1]),
  (7, 23, [1, 0, 1, 1, -1, 1, 0], [0, 1, 0, 1, 1, 1, -1], [-1, -1, 1, 0, 1, 1, 1], [1, -1, -1, 1, -1, 1, 1]),
  (7, 24, [1, 1, 1, 1, -1, 1, 0], [1, 0, 1, -1, -1, 1, 1], [-1, 1, 1, 0, 1, 1, -1], [-1, 1, -1, 1, 0, 1, -1]),
  (7, 25, [1, 1, 1, 1, -1, 1, 1], [0, -1, 1, 1, -1, 1, -1], [-1, 1, -1, -1, 1, 1, 0], [1, -1, 0, -1, -1, 1, 1]),
  (7, 26, [1, 1, 1, 1, 1, 1, -1], [1, -1, -1, 1, -1, 1, 1], [1, 0, -1, -1, 1, -1, 1], [-1, 1, -1, -1, 0, 1, 1]),
  (7, 28, [1, 1, 1, 1, 1, -1, 1], [1, 1, 1, -1, -1, 1, -1], [1, 1, 1, -1, 1, -1, -1], [1, -1, 1, -1, -1, 1, 1]),
  (9, 17, [1, 0, 0, -1, 1, 1, 1, 0, 1], [1, 0, 0, 0, 0, 0, -1, 0, 1], [1, -1, 1, -1, 0, 0, 0, -1, 1], [0, 0, -1, 0, 0, 0, 0, 1, 0]),
  (9, 18, [1, -1, 1, 1, 1, 0, 1, 0, 0], [0, 1, -1, 1, 0, -1, -1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0], [-1, 0, 0, -1, 0, 0, 1, 1, 0])
]
private def chunk2 : List WEntry := [
  (9, 19, [-1, 1, 0, 1, 1, 1, 1, 1, -1], [0, 1, 0, 0, 0, 0, 1, 0, -1], [0, 1, 0, 1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 0, 1, 0, 0, 0]),
  (9, 20, [1, 1, 0, 1, 0, 0, -1, 1, 1], [-1, 1, 1, -1, 1, 1, 0, 0, 0], [0, -1, -1, 0, 1, 0, 1, -1, 1], [-1, 0, 0, 0, 0, 0, 1, 0, 0]),
  (9, 21, [0, 1, 1, 0, 0, 1, -1, 1, 1], [-1, -1, 1, 0, 1, -1, 1, 1, 1], [-1, 0, 1, 0, 1, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0, 0, 0, 1]),
  (9, 22, [0, 1, 1, -1, 1, -1, 1, 1, 1], [-1, -1, 0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 0, 0, -1, 1, 1, -1], [0, 0, -1, 0, 1, 0, 1, 0, 0]),
  (9, 23, [1, 0, -1, 1, 0, -1, 1, 1, 1], [0, 0, 1, 1, 0, 0, -1, 1, 1], [-1, 1, 0, 1, 1, -1, 1, 0, 0], [1, -1, -1, 0, 0, 1, 0, 1, 0]),
  (9, 24, [1, 1, 1, 0, -1, -1, 1, 1, 1], [-1, 1, 1, -1, 0, 0, 1, 0, 1], [1, -1, 0, 1, 1, 0, 0, 1, -1], [-1, 0, 0, 0, 1, -1, 0, 1, 0]),
  (9, 25, [1, 1, 1, 1, 1, 1, 1, -1, -1], [0, 1, 0, -1, 1, -1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, -1, -1], [-1, 1, 1, -1, -1, 0, 1, -1, 1]),
  (9, 26, [0, 1, 1, 1, -1, 1, 1, 1, 0], [0, 1, 0, 0, 0, -1, 0, 0, 1], [-1, 1, 0, 1, 1, -1, -1, 1, -1], [-1, -1, 1, 1, 1, -1, 1, -1, 0]),
  (9, 27, [1, 1, 1, -1, 1, 1, 1, 1, -1], [0, 0, 0, -1, 0, 1, 0, 0, 1], [1, 1, 1, 1, -1, -1, -1, 1, -1], [1, 0, -1, 1, -1, 0, 0, -1, 1]),
  (9, 28, [0, 1, -1, 1, 0, 1, 0, 1, 1], [1, -1, 0, 1, 0, 1, 1, 0, -1], [-1, 0, 1, -1, 1, 1, 1, 1, -1], [-1, -1, 1, 1, -1, 1, 1, 1, 0]),
  (9, 29, [1, 1, 1, 1, -1, 1, -1, 1, 1], [1, 1, 1, 0, 1, -1, -1, 1, -1], [-1, -1, 1, 1, -1, 0, -1, 1, 1], [0, 0, 1, 0, -1, -1, 0, 0, 1]),
  (9, 30, [1, 1, -1, 1, 1, 1, 1, -1, 1], [1, 0, 0, 1, 0, 1, -1, 0, 0], [1, 1, 1, -1, 1, -1, -1, -1, 1], [0, -1, -1, 1, 1, -1, 1, 1, -1]),
  (9, 31, [1, 1, -1, 1, 1, -1, -1, 1, 1], [1, 1, 1, 0, -1, 0, 1, -1, 1], [-1, 1, 1, 1, 1, 0, -1, 0, 1], [0, -1, 1, -1, 1, -1, 1, 1, 1]),
  (9, 32, [0, 1, 1, 1, -1, 1, 1, 1, -1], [1, 1, -1, 1, 1, 0, 1, 1, -1], [-1, -1, -1, 0, 1, 1, 1, -1, 1], [-1, 1, -1, 1, 1, 1, -1, -1, 0]),
  (9, 33, [1, 1, 1, 1, 1, 1, -1, 1, -1], [-1, -1, 1, -1, 1, 1, 0, 1, 1], [-1, -1, 1, -1, 1, 0, 1, 1, 1], [1, 1, -1, -1, 1, 0, -1, -1, 1]),
  (9, 34, [-1, 1, -1, 1, 1, 1, 1, 1, 1], [1, -1, -1, 1, 1, 1, -1, 1, 1], [1, -1, 1, -1, -1, -1, 1, 0, 1], [-1, -1, 1, 1, 0, 1, -1, -1, 1]),
  (9, 35, [1, 1, -1, 1, 1, 1, -1, 1, 1], [1, 1, 1, -1, -1, -1, 1, 1, 1], [-1, -1, 1, 1, 1, -1, 1, -1, 1], [1, 1, -1, 1, 0, -1, 1, -1, -1]),
  (9, 36, [1, 1, 1, 1, 1, -1, -1, 1, 1], [-1, 1, 1, -1, 1, -1, 1, 1, 1], [-1, 1, 1, 1, -1, -1, -1, 1, 1], [1, -1, -1, 1, -1, 1, 1, 1, -1]),
  (10, 21, [1, 1, 1, 1, -1, 1, 1, -1, -1, 1], [1, 0, 0, 0, -1, 1, -1, 1, 1, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, -1], [1, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
  (10, 23, [-1, 1, 0, 1, -1, 1, 1, 1, 1, -1], [-1, 1, -1, 1, 1, 1, 0, 1, 1, -1], [0, -1, 0, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def chunk3 : List WEntry := [
  (10, 25, [1, 1, 0, 1, 1, 0, -1, 0, 1, 1], [1, 1, 0, 0, -1, 1, -1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 1, -1, 0, 0], [-1, -1, 1, -1, -1, 1, -1, 1, 1, 1]),
  (10, 27, [0, 1, 1, 0, 1, 0, 1, -1, 1, 1], [-1, 1, 1, 0, 0, -1, -1, 1, 1, 0], [0, 0, 1, -1, 0, 0, 1, 0, -1, 1], [1, -1, 1, 1, 1, 0, 0, -1, -1, -1]),
  (10, 29, [1, 1, -1, 1, 1, 1, 1, 0, -1, 1], [0, 0, 0, 1, 1, 1, 0, 0, 0, -1], [1, 1, -1, 1, -1, -1, 1, -1, -1, 1], [0, -1, 1, -1, 0, 0, 0, 1, 1, -1]),
  (10, 31, [1, 1, 1, 1, 1, -1, 1, 1, 0, -1], [1, -1, -1, 0, 1, 1, 1, 0, 0, 0], [-1, 0, 0, 0, 1, -1, 1, -1, 1, 1], [-1, 1, 1, 0, 1, 1, -1, -1, -1, 1]),
  (10, 33, [1, 1, 1, 1, -1, 0, 1, -1, 1, 1], [1, -1, 1, 1, 1, 0, -1, 0, 1, -1], [1, -1, -1, -1, 1, 1, 1, 1, -1, 1], [-1, 1, 0, 0, 0, 1, -1, -1, 0, 1]),
  (10, 35, [1, 1, 1, 1, -1, 1, 1, 1, -1, 0], [1, 1, 1, 1, -1, 1, 0, -1, 1, -1], [1, 1, 1, -1, 1, 0, -1, -1, 1, -1], [-1, -1, 1, 0, -1, 1, 1, 1, 0, -1]),
  (10, 37, [1, 1, -1, 1, 1, 1, 1, 1, 1, -1], [1, 1, -1, 1, 1, 1, 0, -1, -1, -1], [1, 1, -1, 1, -1, -1, -1, 1, -1, 1], [1, 0, 1, -1, -1, 1, 0, 1, -1, -1]),
  (11, 21, [1, 1, 1, 0, 1, 1, -1, 1, 0, -1, 0], [-1, 1, 1, 1, -1, 1, 0, 1, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0], [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (11, 22, [0, -1, 1, 1, 0, 1, 1, 1, 0, 1, -1], [0, 1, 1, 0, 0, -1, 1, 0, 0, 0, 0], [0, 1, -1, 0, 0, 0, 0, -1, 1, 1, 0], [0, 0, 1, 0, -1, 1, 1, 0, 0, -1, 0]),
  (11, 23, [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0], [1, 1, 0, 1, -1, 0, 0, 0, 0, 1, 0], [1, -1, -1, 1, 1, 0, -1, 1, 1, 1, -1], [-1, 0, 0, 0, 0, 1, 0, 1, 1, -1, 0]),
  (11, 24, [1, 1, 1, -1, 1, -1, 1, 0, -1, 1, 1], [1, 1, 0, 0, 1, 1, 0, -1, 0, -1, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, -1], [0, 0, -1, -1, 1, 0, 0, 0, 0, 0, 1]),
  (11, 25, [1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1], [1, 1, 0, 0, 0, -1, 0, 0, -1, -1, 1], [0, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0], [0, 0, 0, 1, 0, -1, 0, 0, -1, 1, 0]),
  (11, 26, [1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1], [0, 0, -1, 1, 0, 1, 0, 0, 0, 1, -1], [0, 0, 1, 1, -1, 0, -1, 1, 0, 0, -1], [0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0]),
  (11, 27, [1, 1, 1, 0, 1, 1, -1, 0, 0, 1, 0], [0, 0, 1, 1, -1, 0, 0, 0, 1, -1, 0], [1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1], [0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 1]),
  (11, 28, [1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1], [1, -1, 0, 1, 0, -1, 1, -1, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, -1, 0, 1, 1, 1, -1, 1]),
  (11, 29, [1, 0, 0, 0, 1, 1, 1, 0, 1, 1, -1], [-1, 0, -1, 0, 1, 1, 0, 1, 1, -1, 1], [0, 0, 0, 0, 1, -1, -1, 0, 1, 1, -1], [1, -1, -1, 0, 0, -1, 1, -1, 0, 1, 1]),
  (11, 30, [-1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1], [-1, 0, 1, 1, -1, 1, 0, -1, 0, 1, 1], [-1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0], [-1, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0]),
  (11, 31, [1, 1, 1, 1, 0, 1, -1, 1, 0, 0, 0], [1, -1, 1, -1, -1, 1, 1, 1, 0, -1, 1], [-1, 0, 0, 1, 0, 1, 0, 0, 0, 1, -1], [0, 1, 1, -1, 1, -1, -1, -1, 1, 1, 0]),
  (11, 32, [-1, 1, 0, 1, -1, 1, 1, 1, 1, 1, -1], [0, 0, 1, 1, 1, -1, 1, 1, -1, 1, 0], [0, 1, 0, 1, 0, -1, -1, 0, 0, 0, 0], [1, 1, 1, -1, 1, 0, -1, 1, -1, -1, -1]),
  (11, 33, [0, 1, 1, 0, 0, 1, 1, 1, 1, 0, -1], [-1, 1, 1, 1, 0, -1, 1, 1, -1, -1, 1], [0, 0, 1, 1, -1, 0, -1, 0, 1, 0, 1], [1, -1, -1, 0, -1, 1, -1, 1, 1, 1, -1])
]
private def chunk4 : List WEntry := [
  (11, 34, [-1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1], [1, 1, 1, 1, 0, -1, 1, 0, -1, -1, 1], [-1, -1, 0, 1, 0, 0, 0, 1, -1, 1, 0], [0, 1, 1, -1, 0, -1, -1, 1, 0, 1, -1]),
  (11, 35, [1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1, 0, -1, 1, -1], [1, -1, 0, 1, 0, -1, -1, 0, 1, 0, 1], [1, 0, 1, 1, -1, -1, 1, 1, -1, -1, -1]),
  (11, 36, [1, -1, 1, 1, 1, 1, 0, 1, -1, 1, 1], [-1, -1, 1, -1, -1, 0, -1, 1, 1, 1, 1], [1, 0, -1, -1, 0, 1, -1, 1, 0, 0, 0], [-1, 1, -1, 0, 1, -1, 1, 1, 1, -1, -1]),
  (11, 37, [-1, 0, 1, 1, -1, 1, 1, 1, 1, 1, 1], [-1, -1, 1, 1, -1, 1, -1, 1, 0, 1, 0], [-1, 0, -1, -1, 1, 1, -1, 1, 1, -1, 1], [-1, -1, -1, 0, 0, 0, -1, 1, 1, 1, 1]),
  (11, 38, [1, 0, 1, -1, 1, 1, 1, 1, -1, 1, 1], [1, -1, -1, 0, -1, 1, -1, 1, 1, 1, 0], [1, 1, 0, -1, 1, 1, -1, -1, -1, 0, 1], [1, -1, -1, 1, -1, -1, 1, 0, 1, -1, 1]),
  (11, 39, [-1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 0], [1, 1, 0, 1, 0, -1, -1, 1, -1, 1, -1], [-1, -1, 1, -1, -1, 0, 1, 0, 1, 1, 1], [-1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1]),
  (11, 40, [-1, 1, 1, 1, 0, 1, -1, 1, 1, 1, 1], [1, -1, -1, 1, 0, -1, 1, 1, -1, 1, 1], [-1, 0, -1, 1, 1, 1, 1, -1, 1, -1, -1], [1, -1, 1, 1, 0, -1, -1, -1, 1, 1, -1]),
  (11, 41, [1, 1, 1, 1, 1, 1, 0, -1, 1, 1, -1], [-1, 1, -1, 0, -1, 1, 1, 1, -1, 1, 1], [-1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1], [1, 1, 1, 0, 1, -1, 1, -1, -1, -1, -1]),
  (11, 42, [0, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1], [0, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1], [-1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1], [-1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1]),
  (11, 44, [1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1], [-1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1], [1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1], [-1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1]),
  (12, 25, [0, -1, 1, 0, 1, 1, 0, 1, -1, 1, 1, 1], [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0], [1, 1, 1, -1, -1, 1, -1, -1, 0, 0, -1, 1]),
  (12, 27, [1, 0, -1, 1, 1, 1, 0, 0, 1, 1, 0, 0], [0, 0, -1, 0, 1, 0, 1, 0, 0, 1, -1, 0], [0, 0, 0, -1, 0, 1, 0, 1, 0, 0, -1, 1], [-1, 1, 0, 1, 0, 1, -1, -1, -1, -1, 1, 1]),
  (12, 29, [1, 0, -1, 1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, -1, 0, 1, -1, 0, 0, 0, 1], [0, -1, 1, 1, 0, 1, -1, -1, -1, 0, 0, 1], [1, 1, 0, 0, 0, 1, -1, 1, -1, 0, -1, -1]),
  (12, 31, [1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 0, 1], [1, -1, 1, 1, -1, 1, -1, 1, 1, 0, -1, 0], [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 1, -1, 0, 0, 1, -1, 0, 0]),
  (12, 33, [1, -1, 1, -1, -1, 1, 1, 0, 1, 1, 1, 1], [1, 0, 0, 0, 1, -1, 0, 0, 1, 0, -1, 1], [0, 0, 1, 0, 0, 1, 0, 0, -1, 1, 0, 0], [1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1]),
  (12, 35, [1, 1, 1, -1, 1, 1, 0, 1, 1, -1, 1, -1], [0, 1, 1, 0, 1, 1, 0, -1, -1, 1, 0, 0], [0, 0, -1, 0, 0, 1, 0, 0, -1, 1, 1, 0], [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1]),
  (12, 37, [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1], [1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1]),
  (12, 39, [-1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1], [0, -1, 0, 0, 1, 0, -1, -1, 1, 1, 1, 0], [1, 1, 0, -1, -1, -1, 1, -1, 1, 1, 1, -1], [0, 1, -1, 0, 1, -1, -1, 0, 1, -1, 1, 1]),
  (12, 41, [-1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1], [1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1], [0, 0, 1, -1, 0, 0, 1, -1, -1, 1, 0, 1], [-1, 1, 0, -1, 0, -1, -1, 1, 1, 1, 1, -1]),
  (12, 43, [1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 0], [-1, -1, 1, -1, 0, 1, 1, 1, 1, 1, 0, 1], [0, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1], [-1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 0])
]
private def chunk5 : List WEntry := [
  (12, 45, [1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1], [1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1], [-1, -1, 0, 1, -1, 1, 1, -1, 0, 1, 1, 1], [1, -1, -1, 0, 1, 1, -1, 1, -1, 1, 1, -1]),
  (13, 25, [1, 0, 0, 1, -1, 1, 0, 1, 1, 1, 1, -1, 0], [0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 0, 1], [-1, -1, 0, -1, 1, 0, 0, 1, 0, 0, 1, 1, -1], [0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1]),
  (13, 26, [1, 0, 1, 0, 1, 1, 1, 0, -1, 1, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, -1, 1, 1, 1, 1, -1], [0, 0, 0, 0, -1, 1, 0, 0, -1, 0, -1, 1, 1], [0, 0, -1, 0, -1, 1, 1, -1, 0, 1, 0, 0, 0]),
  (13, 27, [-1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1], [0, -1, 0, 0, 1, 1, 0, 0, 0, 1, 0, -1, 0], [-1, 1, 0, 1, 0, 0, 0, 0, 1, -1, 1, 0, -1], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0]),
  (13, 28, [1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1], [0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0, 1, 0], [0, 0, -1, 0, 1, 1, 0, 0, 1, 0, 1, -1, -1]),
  (13, 29, [-1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1], [1, 1, 1, -1, -1, 1, -1, 0, 1, 1, -1, -1, 1], [0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0]),
  (13, 30, [-1, 0, 1, 1, 1, 1, 1, 0, -1, 0, 1, 1, 0], [0, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0], [-1, 1, -1, 1, 0, 1, 0, 1, 1, -1, -1, 1, -1], [-1, 0, 1, 0, 0, 0, 0, -1, 0, -1, 1, 0, 1]),
  (13, 31, [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1, -1, 1, -1, 0, -1, 0], [1, 0, -1, 1, 1, 1, 1, -1, -1, -1, 1, 0, -1], [0, 0, -1, 0, 1, 0, 0, 1, 1, -1, 0, -1, 1]),
  (13, 32, [1, 1, 0, -1, 0, 0, -1, 1, 1, 1, 1, 1, -1], [1, 0, 0, 1, 1, 1, -1, 0, 0, 0, 0, 0, 1], [1, 0, -1, 0, 1, -1, 1, 0, 1, -1, 0, -1, 0], [1, -1, 0, -1, -1, 1, 0, 0, 0, -1, 1, 1, 0]),
  (13, 33, [0, 0, 0, 1, -1, 1, -1, 1, 1, 1, 1, 1, 0], [1, 1, 0, 1, 0, 1, -1, -1, -1, 0, 1, 1, -1], [1, 1, -1, 0, 0, 1, 1, 0, -1, -1, 1, 1, -1], [1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0]),
  (13, 34, [1, 1, -1, 1, 0, 1, 1, -1, 1, 0, 0, 0, 1], [-1, 0, 0, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1], [0, 0, -1, 1, 0, -1, 0, 0, 0, 1, 1, 0, -1], [0, 0, 1, -1, -1, -1, 0, 1, -1, 0, 0, 1, 1]),
  (13, 35, [1, 1, 0, -1, 0, 1, 1, 1, -1, 1, 1, -1, 1], [0, 1, -1, 0, 0, 1, 0, 1, 1, 0, 0, 1, -1], [1, -1, 0, -1, 1, -1, 1, 1, 1, 1, 0, -1, -1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, -1, -1, -1]),
  (13, 36, [1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 0, 1, 1], [0, 1, -1, 1, -1, 1, -1, -1, 0, 1, -1, 1, 0], [-1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 0, -1, -1], [0, -1, 0, 0, 0, -1, 0, 1, -1, 1, 1, 0, 0]),
  (13, 37, [1, 1, 1, -1, 1, -1, 1, 1, 0, 1, 1, 1, -1], [0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, -1, 0, -1, -1, -1, 1, 1, 0, 0, 1], [-1, 1, -1, 1, 1, 0, 1, -1, -1, -1, 1, 1, -1]),
  (13, 38, [0, 0, -1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1], [-1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1], [1, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0], [0, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1]),
  (13, 39, [1, 1, 1, 1, 1, -1, 0, 1, -1, 1, 1, 1, -1], [0, 1, 0, 1, 1, 0, -1, 0, 0, 0, 0, -1, 0], [-1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1], [0, 0, 1, 0, 0, -1, -1, 1, -1, -1, 1, 1, 1]),
  (13, 40, [1, 0, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1], [-1, 0, 1, 1, 0, 1, 1, 0, 0, -1, 1, 0, -1], [0, 0, -1, 1, 1, -1, 1, 0, -1, -1, -1, 1, 1], [1, 1, 0, -1, 1, -1, -1, 1, -1, 0, -1, 1, 0]),
  (13, 41, [-1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1], [1, 0, -1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0], [1, -1, 1, 1, -1, -1, -1, 0, 1, 0, -1, 1, 0], [1, 1, 1, -1, 1, -1, 0, -1, -1, 1, -1, -1, 1]),
  (13, 42, [0, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1], [1, 1, 1, 1, 0, -1, -1, 1, 1, -1, -1, 1, -1], [0, 0, 0, 1, 0, 1, 0, 1, -1, 1, -1, -1, 0], [1, 1, -1, 0, 0, -1, 1, -1, 1, -1, -1, 1, 1]),
  (13, 43, [1, 0, -1, -1, 1, 1, 0, 1, 1, 1, -1, 1, 1], [1, 1, 1, 1, 0, -1, 1, -1, 1, 1, -1, -1, 1], [1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1], [0, 1, -1, 1, 0, 0, -1, 0, 0, -1, 0, 1, 1])
]
private def chunk6 : List WEntry := [
  (13, 44, [1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, -1, -1], [-1, 0, 0, 1, 0, 1, 1, 1, -1, 1, -1, -1, 1], [-1, -1, 1, 1, 1, 1, 0, -1, 1, -1, 1, -1, 1], [-1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 0, -1]),
  (13, 45, [1, 1, 0, 1, -1, -1, 1, 0, 1, 1, 1, 0, 1], [-1, 0, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1], [1, -1, -1, 1, 1, 1, 1, 0, -1, -1, 1, -1, 1], [-1, -1, -1, 0, 1, -1, 1, 1, 0, 1, -1, 1, 1]),
  (13, 46, [1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1], [-1, 1, 1, 0, -1, 1, 1, 0, 1, 0, 1, 1, -1], [0, -1, -1, 1, -1, 1, 1, 0, -1, 0, 1, 1, 1], [-1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1]),
  (13, 47, [1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 1], [-1, 1, -1, 1, 1, 1, -1, 0, 1, 0, -1, 1, 1], [-1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1], [0, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 0, 0]),
  (13, 48, [1, 0, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1], [1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 0, 1], [1, 1, 0, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1], [0, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1]),
  (13, 49, [1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1], [1, 0, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1], [1, 1, -1, 0, -1, -1, 1, -1, -1, 1, -1, 1, 1], [1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 0]),
  (13, 50, [1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1], [1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1], [-1, 1, 1, -1, 0, 1, -1, -1, 1, 1, 1, -1, -1], [-1, 1, -1, 1, -1, 1, -1, -1, 1, 0, -1, 1, 1]),
  (13, 51, [1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1], [1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, -1], [1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1], [1, -1, 0, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1]),
  (13, 52, [1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1], [1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1], [1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1], [1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1]),
  (14, 29, [1, -1, 1, 1, 1, 1, 1, 0, 1, -1, 1, -1, -1, 1], [1, 1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0], [0, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, 1, -1], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (14, 31, [1, 0, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1], [-1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1], [-1, 1, 0, 0, 1, 1, 1, -1, -1, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0]),
  (14, 33, [0, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1], [0, 0, 1, -1, 0, 1, 1, 0, 0, -1, 1, 0, 0, 0], [1, 0, -1, -1, 1, -1, 0, 1, 0, 0, 1, 0, 1, 0], [1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1, 0, -1]),
  (14, 35, [-1, 1, 1, 1, -1, -1, 1, 0, 1, 1, 1, 1, -1, 1], [1, 0, 1, 0, -1, 1, 1, -1, 0, 0, -1, 1, 0, 1], [1, -1, 0, 0, 1, -1, -1, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, -1, 0, -1, -1]),
  (14, 37, [1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1], [1, 0, 0, -1, 0, 1, 0, 1, 0, 0, -1, 1, 0, -1], [0, 0, 0, 0, 1, 0, -1, 1, 0, -1, 0, -1, 0, 1], [1, -1, 1, -1, -1, 1, 1, 0, 0, -1, 0, -1, 1, 0]),
  (14, 39, [1, 1, 1, -1, 1, 0, 1, 1, -1, 1, 1, -1, 1, -1], [1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, -1, -1, 1, 1, 0, -1, 0, 0, 1, 1, 1, 0, 0], [1, -1, 1, 1, 0, 1, 1, 1, -1, -1, 1, -1, -1, -1]),
  (14, 41, [-1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, -1, 1, -1, 1, 0, 0, 1, 1, -1, -1, 0, 0], [0, 1, -1, 0, 1, -1, -1, 1, 1, 1, 0, 0, -1, 0], [-1, 1, 1, -1, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0]),
  (14, 43, [1, 1, -1, -1, 0, 1, 0, -1, 1, 1, 1, 1, 1, 0], [1, -1, 0, 1, 1, 1, 1, 0, 0, 1, 1, -1, 0, -1], [-1, 1, 0, 0, 0, -1, 1, 1, -1, 1, 0, 0, -1, 1], [1, 0, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1]),
  (14, 45, [0, 1, 1, 1, 0, 0, -1, 1, 1, 1, 0, 0, 1, 0], [1, 1, 1, -1, -1, 0, 0, -1, 0, 1, 1, 0, 1, -1], [-1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1], [-1, 1, -1, 1, 1, -1, 1, 0, -1, 1, 1, -1, -1, 1]),
  (14, 47, [-1, 1, 1, 1, 1, 0, -1, 1, 1, 1, 1, -1, -1, 1], [-1, 1, 1, 1, 1, -1, 1, 1, 0, -1, -1, 1, -1, 1], [-1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, -1, 0, 0, 1, 1, -1, 1, 1, -1]),
  (14, 49, [1, 1, 1, -1, 1, 1, 1, 0, 1, 1, 1, -1, -1, 1], [-1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1], [-1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1], [-1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1])
]
private def chunk7 : List WEntry := [
  (14, 51, [-1, 1, 1, -1, 1, -1, 1, 0, 1, 1, 1, 1, 1, -1], [1, -1, -1, 1, -1, 1, 0, 1, 1, -1, 1, 1, 1, 1], [1, -1, 1, 1, -1, -1, 1, 1, 0, -1, -1, -1, 1, 1], [0, -1, 1, 1, -1, 1, 1, 0, 1, -1, 1, -1, -1, -1]),
  (14, 53, [-1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1], [-1, 0, -1, -1, 1, 1, -1, 1, 0, 1, 1, -1, 1, -1], [-1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1], [1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 0]),
  (15, 29, [1, -1, 1, 1, 0, 0, -1, 1, 0, -1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0], [0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, -1, -1, 0, 1, 0, 1, -1, 0, 1, -1, 0, 0, 1]),
  (15, 30, [1, 0, 1, 0, 1, 0, 1, 0, 0, -1, 1, 0, 0, 0, 1], [0, 1, -1, -1, 0, 0, 1, 0, -1, 1, 1, 0, 0, 0, 1], [1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1], [1, 0, -1, 1, -1, -1, -1, 0, 1, 1, 0, 1, 0, 0, -1]),
  (15, 31, [0, 1, -1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, -1, 0, 1, 0, 0, -1, 1, 0, 0], [1, 1, 1, 0, -1, 1, -1, -1, 1, 0, -1, -1, -1, 1, 1], [0, 0, -1, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
  (15, 32, [1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 0, 1, 0, 0, -1], [0, 0, 1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 1, 1], [-1, 0, -1, 1, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 1, -1]),
  (15, 33, [-1, 1, 1, -1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 0, 0, -1, 1, 1, 0, -1, 0, 0, 0], [-1, 1, 0, -1, -1, 1, 1, 1, 1, 1, 0, 0, -1, 0, 0], [-1, 1, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, 1]),
  (15, 34, [0, 1, 1, 1, 1, -1, 1, 1, 0, 0, -1, -1, 0, 1, 1], [-1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1], [-1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0]),
  (15, 35, [0, -1, 1, 0, 1, 1, 1, -1, 1, 1, 1, 0, 1, 0, -1], [0, 1, 1, -1, 0, -1, 1, 1, -1, 0, 1, 0, 0, 0, 1], [1, 0, -1, 1, 1, -1, 1, 0, 1, 1, 0, -1, -1, -1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, -1]),
  (15, 36, [-1, 1, 0, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1], [1, -1, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, -1, 0, 1], [0, 0, 0, -1, 1, -1, -1, -1, 0, 1, 1, 0, 1, 0, 0], [0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1, -1]),
  (15, 37, [-1, 1, -1, 0, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1], [-1, 0, 1, 0, 0, 1, -1, 0, 0, -1, 1, 0, 1, 1, -1], [0, 1, -1, -1, -1, 1, -1, 0, -1, -1, 1, 1, 1, 1, 0], [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
  (15, 38, [1, 1, 1, 0, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1], [-1, -1, -1, 1, 1, 1, -1, 0, 1, -1, 1, 0, -1, 1, 1], [-1, 0, 0, 0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 0, 0], [1, -1, 0, 0, 0, 0, 0, -1, 0, -1, 1, 0, 0, 1, 0]),
  (15, 39, [0, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1], [0, 1, -1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, -1, 0, 1, -1, 1, 0, 1, 0, 1, 0, 0, -1], [0, 1, 0, -1, 0, 1, 1, 1, -1, -1, 1, -1, 0, 1, -1]),
  (15, 40, [-1, 1, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1, 1], [0, -1, 0, -1, 0, 1, -1, 0, -1, 1, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, -1, -1, 1, 0], [0, -1, -1, 1, 1, 1, -1, 1, 0, 0, 1, 0, -1, 0, -1]),
  (15, 41, [1, 0, 1, 1, 0, 1, 0, 1, -1, 1, -1, 1, 1, -1, 1], [1, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, 0, -1, 1, -1], [1, 1, 0, -1, 1, 1, 1, 0, -1, 0, -1, -1, -1, 0, 1], [0, 1, -1, -1, 0, 1, 0, 1, 1, -1, -1, 0, 1, -1, 0]),
  (15, 42, [0, 1, 1, 1, 0, 1, 1, -1, 0, 1, 0, 0, 1, 0, 0], [1, 1, -1, -1, 0, 1, 1, 1, -1, 0, 0, -1, 1, -1, 1], [1, 0, 1, 0, -1, 1, 1, -1, 1, -1, 0, 0, -1, 0, 0], [1, -1, 1, 1, 1, 0, -1, 1, -1, -1, -1, 0, -1, 1, 1]),
  (15, 43, [-1, 1, 0, 1, -1, 1, 1, 0, -1, 1, 0, 1, 1, 0, 1], [1, -1, 1, 1, 1, 1, -1, 0, -1, -1, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0, -1, 0, 1, 0, -1, -1, 1, 1, 0, 0], [1, -1, 1, 0, 1, 1, -1, -1, -1, 0, -1, 1, 1, -1, 1]),
  (15, 44, [0, 1, 1, 0, 1, 1, 1, 0, 1, -1, 0, 1, -1, 1, 0], [1, 0, 1, -1, -1, 1, 1, -1, 0, -1, 0, -1, 1, 1, 1], [-1, -1, 1, 0, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, 1], [1, 1, -1, 0, -1, 1, 0, -1, 0, 0, 0, -1, 0, 0, 1]),
  (15, 45, [1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 0, 1, 1, -1, -1], [1, 0, 0, 0, -1, 1, 1, 0, 0, 0, -1, 1, 1, 0, 0], [1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 0, -1, -1, -1, 1], [1, 1, 0, -1, 1, 1, 0, 1, -1, 0, 0, -1, 0, -1, -1]),
  (15, 46, [1, 1, 0, 1, 1, 0, -1, -1, 1, 1, 1, 0, -1, 1, 1], [1, 1, 1, -1, -1, 1, -1, -1, 1, 0, 1, -1, 1, 1, 0], [-1, -1, 0, -1, 0, 1, 1, 1, 1, -1, 0, 1, -1, 0, 1], [0, -1, 1, 0, 1, 0, 0, -1, -1, 1, -1, 1, -1, 1, 0])
]
private def chunk8 : List WEntry := [
  (15, 47, [-1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 0, 1, -1], [-1, -1, 0, 1, 1, 1, 1, 1, -1, 1, 0, -1, 1, -1, 1], [0, 0, 1, 1, 0, -1, -1, 0, 1, 1, -1, 0, 0, -1, 1], [0, 1, -1, 0, 1, 1, -1, 1, 1, 0, 1, -1, 0, -1, -1]),
  (15, 48, [1, 1, 1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 1, 1, 1], [1, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, -1, 1, 1, 0], [1, 1, -1, 1, -1, 1, -1, -1, 0, 1, 1, -1, 1, 1, -1], [0, 1, -1, 0, 1, 0, 0, -1, 0, -1, 1, 1, 1, -1, 1]),
  (15, 49, [0, 0, -1, 1, 1, 1, -1, 1, 1, 0, 1, 1, 1, 0, 1], [-1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 0, 1], [1, 1, 0, -1, 1, 0, 0, -1, 0, -1, -1, 1, -1, 1, 0], [1, -1, 1, 1, -1, -1, 0, -1, -1, -1, 1, 1, 1, 1, -1]),
  (15, 50, [1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 0, 1, -1], [-1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1], [1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 0, 1], [0, 1, 0, 0, 0, 0, 1, 1, 1, 0, -1, -1, 0, 0, -1]),
  (15, 51, [1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1], [-1, 1, -1, 1, 0, -1, 1, -1, 1, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, -1, 0, 0], [1, 1, 1, -1, 0, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1]),
  (15, 52, [1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1], [-1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1], [-1, 1, 1, 1, -1, 0, -1, -1, 1, 1, -1, 1, -1, 1, 0], [0, 1, 1, 1, -1, 0, -1, -1, 0, 0, 0, -1, 1, 0, 1]),
  (15, 53, [-1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, -1, 0, 1, 0, -1, 1, 1, 1, 1, -1, 0, -1, -1], [-1, 1, 1, -1, -1, 0, 1, -1, -1, -1, 1, 1, 1, -1, 1], [0, 1, 1, -1, 1, -1, -1, 0, 1, 0, 1, -1, 1, -1, -1]),
  (15, 54, [1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1], [1, -1, 1, 0, 1, -1, 1, 1, 0, 1, -1, 1, 1, 0, -1], [1, 1, 1, 1, -1, 0, 1, 1, -1, 1, 0, -1, -1, -1, 1], [-1, 1, 1, 1, 0, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1]),
  (15, 55, [1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 0, 1, 1, 1, 1], [1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1], [1, -1, -1, -1, 0, 1, 0, -1, 1, 1, -1, 1, 1, 1, 1], [1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 0, 1, 0]),
  (15, 56, [-1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 0, 1, 1, -1, -1], [0, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1], [-1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 0, 1], [-1, -1, -1, -1, 1, -1, 1, 1, 0, 1, 1, 1, -1, -1, 1]),
  (17, 33, [0, 1, 1, 1, 0, 1, -1, 0, 1, -1, 1, 1, 0, -1, -1, 1, 1], [0, -1, 1, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 1], [1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 0]),
  (17, 34, [0, 1, 0, 0, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0], [1, -1, 0, 0, 1, -1, 0, -1, -1, 0, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, -1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1], [1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, -1, -1]),
  (17, 35, [1, -1, -1, 1, 1, 1, 1, 1, 0, 0, -1, 0, 1, 1, -1, 1, 0], [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, -1, 1, 1, 0, 1, 0, 1], [0, -1, 1, 0, 1, 1, 0, 0, 0, 1, -1, 1, -1, -1, -1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0]),
  (17, 36, [-1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, 1, -1], [0, 1, 0, 0, 0, 0, -1, -1, 0, -1, -1, 1, -1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0], [0, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]),
  (17, 37, [0, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1], [1, 0, -1, 0, 1, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0, -1, 1], [0, 1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (17, 38, [1, -1, 1, 1, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1], [1, -1, 0, 1, 1, -1, 1, 1, 0, -1, 1, 0, 0, -1, -1, 1, -1], [0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0], [0, -1, 0, 1, 0, 0, -1, -1, 0, 1, 0, 0, 1, 0, 0, 1, -1]),
  (17, 39, [1, 0, 1, 0, 0, 1, 1, -1, 1, 1, 1, -1, 0, 1, -1, 1, 0], [1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1], [0, 0, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0]),
  (17, 40, [-1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 0, -1], [-1, 1, 0, 0, 0, 1, 0, -1, 0, 1, -1, 1, 1, 0, 1, 0, -1], [0, 0, 0, -1, 1, 1, 0, 0, 1, -1, 0, -1, 0, 0, 0, -1, 1], [-1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 1, 0, 0, 0, 0]),
  (17, 41, [-1, -1, -1, 1, 1, 1, 1, 0, 1, 1, -1, 1, 1, 1, -1, 1, 1], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, -1, -1, -1, 0, 1, 0, 0, 1, -1, 0, 1], [0, -1, -1, 1, -1, 0, -1, 0, 0, 1, 1, -1, 1, -1, 1, 0, 1]),
  (17, 42, [1, 0, 1, -1, -1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, -1, -1], [0, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 0, 0, -1, 1, -1], [-1, 0, -1, 1, 1, 1, -1, 1, 0, -1, 0, 0, -1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
]
private def chunk9 : List WEntry := [
  (17, 43, [0, -1, 1, 1, 0, 0, 1, -1, 1, 1, 1, 1, 0, 1, -1, -1, 1], [1, -1, 1, -1, 0, 1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 1, -1], [0, 0, -1, 1, -1, 0, 1, 1, 1, -1, -1, -1, 1, 1, 0, 0, 0], [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0]),
  (17, 44, [1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 0, 1, -1, 1, 1, 1], [1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, -1, -1, 1, -1, -1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], [-1, -1, 1, 1, 1, 1, -1, 1, -1, 0, 1, -1, -1, 1, 1, -1, -1]),
  (17, 45, [-1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, -1], [-1, 0, 0, 1, 0, 1, 0, -1, 1, -1, 1, 1, 0, 0, 0, 1, -1], [1, 1, 1, 0, -1, 1, 1, 1, 0, 0, -1, 1, -1, -1, 0, 0, -1], [1, -1, -1, -1, 0, 0, 1, 1, -1, 1, 0, 1, -1, 0, 1, 1, -1]),
  (17, 46, [1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 0, 1, 1, 1, -1], [0, -1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 1, -1, 1, -1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, 0, -1], [-1, 1, -1, 1, 1, -1, -1, -1, 0, 0, 0, 0, 1, 0, 1, 1, -1]),
  (17, 47, [0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1, 1, 1, 1, -1], [0, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 0, 0, 1, -1, 0], [-1, 1, 1, 0, 1, 1, 1, 0, 0, -1, -1, 0, -1, 0, -1, 0, 1], [1, -1, -1, 0, -1, 1, 1, 1, -1, 1, 0, 0, -1, 0, 1, -1, 1]),
  (17, 48, [1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 1, 1, 1, -1], [0, 0, 0, -1, 1, 0, 0, 0, -1, 0, 0, 1, 1, 1, -1, 1, 0], [-1, -1, 1, 0, 1, 1, 1, 1, 0, -1, -1, 1, -1, 0, -1, 1, 1], [1, 0, 1, 0, -1, 1, 1, -1, 1, 0, 0, 0, -1, 0, -1, 1, 0]),
  (17, 49, [1, 0, 1, 1, 1, 1, 0, 1, 1, 0, -1, 1, 1, -1, 0, -1, 1], [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, -1, 0, -1, 1, 0], [1, -1, 1, 1, 1, 1, -1, 0, -1, -1, -1, 1, -1, 1, 1, -1, -1], [-1, 1, 1, 0, 1, -1, 0, 1, 1, 0, -1, -1, 0, -1, 1, -1, 0]),
  (17, 50, [-1, 1, -1, 1, 0, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1], [1, -1, 1, 1, 1, -1, 0, 1, 1, 0, 0, 0, -1, -1, 0, 0, 1], [1, 0, -1, 1, 0, -1, 0, -1, 1, 0, 1, 1, -1, 0, 1, -1, 1], [-1, 1, 0, -1, 0, -1, 1, 1, 1, -1, 0, 1, 0, 1, -1, 0, 0]),
  (17, 51, [1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1], [0, 1, 0, -1, 0, 0, -1, -1, 1, 0, 0, -1, 1, 1, 0, 1, 0], [-1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1], [-1, 0, -1, 0, 0, 0, -1, 1, 1, 0, 0, 1, -1, 0, 0, 0, 1]),
  (17, 52, [1, 1, 1, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, -1, 0, 1, 0], [-1, 1, -1, -1, 0, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1], [-1, 1, 1, -1, 1, -1, -1, 1, 1, 0, 1, -1, 1, -1, 1, -1, -1], [-1, 1, 1, 1, 1, 0, 0, 0, 0, -1, 0, -1, -1, 1, -1, 0, 0]),
  (17, 53, [1, 1, 0, 1, 1, 1, 1, -1, 0, 1, -1, 1, 1, -1, -1, 1, 1], [0, -1, 1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0], [-1, 1, -1, 1, 1, 1, 1, -1, 0, 1, -1, -1, -1, -1, 1, -1, 1], [1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 0]),
  (17, 54, [-1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1], [1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 1, -1], [1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1], [-1, -1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 1, -1]),
  (17, 55, [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 0, 1, 1, 1, -1, 1], [1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1], [-1, 0, 1, -1, -1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1], [1, 1, -1, -1, -1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, 1]),
  (17, 56, [-1, 1, -1, -1, 1, -1, 1, 1, 1, 0, -1, 1, 1, 1, 1, 1, 1], [1, -1, -1, 1, 1, 1, 1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1], [1, -1, -1, -1, 1, 1, 1, -1, 0, 1, 0, 0, 1, 1, -1, -1, 1], [1, -1, -1, -1, 0, 0, 0, -1, 0, 1, 0, 1, 1, -1, 1, 1, -1]),
  (18, 37, [0, 1, 1, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, 0], [0, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 0, -1, 1, -1, -1], [1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 0, 1, -1, 0, -1, 0, 0, -1]),
  (18, 39, [0, 1, 1, 1, 1, 1, 0, -1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0], [1, 1, 0, 1, 1, 0, 0, -1, 1, 0, 1, -1, 0, -1, -1, 1, 1, -1], [1, 1, -1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, -1, 1, 0, 0, -1, 0, 1, -1, 0, -1, 0, 1, -1]),
  (18, 41, [-1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, -1, 1, 1, 1, 0, 0, 1], [1, 1, -1, -1, -1, 0, 1, 1, -1, 0, 1, 1, -1, 1, -1, 1, 1, 1], [0, 0, 0, 0, 0, 0, -1, 1, 1, 0, 0, 1, 0, -1, 1, 0, 1, 0], [-1, -1, 1, 0, 1, 0, 0, 0, 1, 1, 0, -1, 1, 0, -1, 0, -1, 0]),
  (18, 43, [-1, 1, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 1, -1, 0, -1, 1, 1], [1, 0, 0, -1, 1, 0, -1, -1, 1, -1, 1, 1, 0, 1, 1, 0, 0, 0], [0, -1, -1, 0, 0, -1, 0, 1, 1, 1, 0, 0, 1, -1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, -1, -1, 1, 0, 0]),
  (18, 45, [-1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1], [0, 0, -1, 0, 0, 1, 1, 1, -1, 1, -1, 1, 0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 1, 0, 0, 1, -1, 1, 1, 0, 1, 0, 0, 0, -1, -1], [-1, 0, -1, -1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]),
  (18, 47, [-1, 1, 1, 0, 1, 1, 1, 1, -1, 1, 0, -1, -1, 0, 1, 1, 1, 0], [1, 0, 0, -1, 1, 0, -1, 1, 1, 1, 0, 0, -1, -1, 1, 1, 1, -1], [0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, -1, 0, -1, 0, 0], [1, 0, 0, -1, 1, -1, -1, 1, -1, 0, 0, -1, 1, 0, 1, -1, 1, 1])
]
private def chunk10 : List WEntry := [
  (18, 49, [1, 0, 0, 1, 1, 1, -1, 1, 0, 0, 0, 1, 1, -1, -1, 1, 1, 1], [1, -1, 1, 1, -1, 1, 0, -1, -1, -1, 0, -1, 0, 0, 1, 1, -1, 1], [-1, 0, 0, 1, -1, 0, -1, 0, 1, -1, 0, 0, 0, 0, 1, 1, 0, 0], [0, -1, -1, 1, 1, 0, 1, 1, 0, -1, -1, -1, 1, -1, 1, -1, 1, 0]),
  (18, 51, [1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 0, -1, -1, 1], [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1], [-1, 1, 0, -1, 1, 1, 0, 1, -1, 1, -1, -1, -1, 1, 1, 1, 0, -1], [0, 1, 1, 0, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 0, -1, 0, 1]),
  (18, 53, [-1, 1, 0, 1, 1, -1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 0, 1], [1, -1, 0, 1, 0, 1, 0, 1, 0, 1, -1, 0, 0, 0, -1, 0, -1, 1], [1, 0, 0, 1, -1, -1, 1, 1, 1, 1, 1, 0, -1, 0, -1, 1, -1, -1]),
  (18, 55, [1, 1, -1, 1, 1, 1, 1, 1, 1, 0, 1, -1, 1, 0, -1, -1, -1, 0], [1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, 1, 1, -1, 1, 1, -1], [1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 0, 1, -1, -1, 1, 1, -1, 0], [0, 0, 0, 0, 0, -1, 1, 0, 1, 1, -1, 0, 0, 0, 0, 1, -1, 0]),
  (19, 37, [1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0], [0, -1, 0, -1, 1, 1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]),
  (19, 38, [1, 0, 0, 1, 1, 1, 1, 1, -1, 1, 0, 1, 0, -1, -1, 1, 0, 0, 0], [-1, 1, 1, 0, 1, 0, -1, 0, 1, -1, 1, -1, 1, 1, 0, 0, -1, 0, -1], [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, -1, 0, 1, -1, -1, -1, 1, 1, 0, 1, 0, 0, 0, 1, -1, 0]),
  (19, 39, [1, 1, -1, 1, 1, 0, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1], [0, 0, -1, 1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0], [-1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, -1, -1, 0, -1, 0, 0]),
  (19, 40, [1, 1, 0, 1, -1, 1, 0, -1, -1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0], [0, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 0, 1, 1, -1, 0, 1], [1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, -1, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (19, 41, [0, 1, 1, 0, 0, -1, -1, 1, 1, 1, -1, 1, 0, -1, 1, 1, 1, 1, 0], [-1, 0, 1, -1, 0, -1, 1, -1, 1, 1, 1, 0, 1, 1, -1, 0, -1, 1, 0], [0, -1, 0, 0, 0, -1, -1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 1, -1, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
  (19, 42, [1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 0, 1, 1, -1, 1, 1], [0, -1, -1, -1, 1, 1, 0, 1, 1, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, -1, -1, 0, 0, 1, 0, 0, 1, -1, 0, -1, 1, 0, 0, 1, 1, -1]),
  (19, 43, [1, 1, 1, 1, 1, 1, 0, -1, -1, 1, 1, -1, 1, -1, 0, 0, -1, 0, 1], [1, -1, -1, 1, -1, 0, 1, 1, 1, -1, 1, 0, 1, 0, 1, -1, 0, 0, 1], [1, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, -1, 1, -1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0]),
  (19, 44, [0, 0, 1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1], [1, -1, 1, 0, 1, 1, 0, 0, 0, 1, 1, -1, -1, 0, -1, -1, 0, 0, 1], [-1, -1, 0, 1, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 1, 1, 1, -1, 1], [0, -1, 0, -1, 1, -1, 0, 0, 1, -1, 1, 1, -1, -1, 0, 0, 1, 1, 0]),
  (19, 45, [1, -1, 0, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 0, 1, -1, 0, 1, 1], [0, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 1, 0, 1, -1, 1, 1, 0, 0], [-1, 1, 1, -1, 0, 1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 1, 0, 0, 0], [1, 0, 0, -1, 1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (19, 46, [1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 0, 1, 1, 1, -1, 1, 1, -1, 1], [0, -1, 1, -1, -1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, -1, -1, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 1, 0], [1, 1, -1, 0, 1, -1, -1, 0, 0, 0, -1, 0, 0, 1, -1, 0, 0, 0, 1]),
  (19, 47, [1, 1, -1, 0, 1, 1, 0, 1, -1, -1, 1, 1, 1, -1, 1, 0, 1, 0, 0], [1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1], [-1, 1, 1, 0, 0, -1, -1, -1, -1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0]),
  (19, 48, [1, -1, 1, 1, 1, 1, -1, 0, -1, 1, -1, 1, 1, 1, 0, 1, -1, 0, 1], [1, -1, 1, 1, -1, -1, -1, 0, 1, 0, -1, 1, 1, 1, 0, 1, 1, -1, -1], [-1, -1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 1], [-1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
  (19, 49, [1, 1, -1, 1, 1, 1, 1, 1, 0, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1], [0, -1, 1, 1, 0, 1, -1, 0, 0, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0], [-1, 0, -1, 1, 0, 1, 0, 1, -1, 1, 0, -1, 1, -1, -1, 0, 1, 1, 1], [-1, 0, 1, 1, 1, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1]),
  (19, 50, [-1, 1, -1, 1, 0, 1, 1, 0, 1, 0, -1, 1, 1, 1, 1, -1, 1, 1, 0], [1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1], [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 1, -1], [-1, 0, 1, 0, 1, 0, 1, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1, 0]),
  (19, 51, [1, -1, 0, 1, 1, -1, 0, 1, 0, -1, 0, -1, 1, 1, 1, 1, 1, 1, -1], [0, 0, 0, -1, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, 1, 0, 0, -1, 0], [1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1], [0, 0, 0, -1, 0, 1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1]),
  (19, 52, [0, 0, -1, 1, 1, 1, 1, 1, 0, 0, -1, 0, 0, 1, 1, -1, -1, 1, 0], [0, 1, -1, 0, -1, -1, 1, -1, 1, 1, 1, 0, 1, 1, -1, 0, 0, 1, 1], [0, 1, -1, 0, 1, 1, 1, 1, -1, 1, 1, 1, -1, 0, 1, -1, -1, 0, 0], [1, 1, -1, 1, -1, 0, -1, 1, 1, -1, 0, 0, 0, 0, 1, 0, 1, -1, 0])
]
private def chunk11 : List WEntry := [
  (19, 53, [-1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1], [-1, 1, 0, 0, 0, 1, 1, 1, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, -1], [-1, 0, 1, 0, -1, 1, 1, 0, -1, 1, -1, 0, 1, 0, -1, -1, 0, 0, 1], [-1, -1, 1, 0, 0, 0, -1, 1, -1, 1, 1, 1, 1, 0, 0, 0, -1, -1, 0]),
  (19, 54, [1, 1, 1, 1, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 1, -1, -1, -1, 1], [1, 1, -1, -1, -1, 1, -1, 0, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1], [1, -1, 1, 1, 0, 0, 1, -1, 1, 0, -1, -1, -1, -1, 1, 1, -1, 1, 0], [0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
  (19, 55, [1, 0, 0, 1, -1, 1, 0, 1, -1, 1, 1, 1, 1, 1, -1, -1, 0, -1, 1], [1, -1, 1, 1, 0, 1, -1, 1, 1, 1, -1, 0, 1, 1, 1, -1, 0, 0, -1], [-1, -1, 0, 1, -1, -1, 0, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0, -1, 0, 1, -1, 1, 1]),
  (19, 56, [-1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 0, -1, 1, 1, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 0, -1, -1], [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0], [-1, 0, 1, -1, 0, -1, -1, 1, -1, -1, 1, 1, 1, 1, 0, -1, -1, 1, 1]),
  (20, 41, [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, -1, 1, 0, 1, 0, 0, 1, 0], [0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 0, 1, -1, 1], [0, 0, 1, 0, 0, 1, 1, 0, 1, -1, 0, 0, -1, -1, -1, 0, 1, 0, 1, 1], [0, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
  (20, 43, [1, 0, 0, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, 1], [0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 1, 1, 0, -1, 1, 0, 0, 0, 1, 0], [1, -1, -1, 1, -1, 1, -1, -1, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, 1], [-1, 1, 1, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0]),
  (20, 45, [0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 1, 1, 0, 1, -1, 0, 0, -1, 1, 1], [-1, 1, 0, 1, -1, 1, 1, 0, -1, 1, 1, -1, 0, 1, 1, 1, 1, -1, -1, -1], [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0, 0, 0], [0, 1, -1, 0, -1, 1, 0, 1, 0, 0, 1, 1, 0, -1, 0, 1, -1, -1, 0, -1]),
  (20, 47, [1, 0, 1, 1, 0, -1, -1, 0, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 0, 1], [0, 1, 1, -1, -1, 1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 1, -1, 1, 0, -1], [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, 1, 1, 0, 0], [0, 1, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 1, 0, -1, 1]),
  (20, 49, [-1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 0, 1, 1, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, -1, -1, 1, 1, 0, 1, 1, -1, 1, 0, 0, -1, 0, -1, 0, -1], [0, -1, 1, 0, 1, -1, -1, 1, 0, 1, 0, 1, 1, -1, -1, -1, -1, 1, 1, -1]),
  (20, 51, [1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 0, -1], [-1, -1, -1, -1, 1, 1, -1, 0, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1], [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1], [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 1, -1, 0, 0, 0, 0]),
  (20, 53, [-1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1], [0, -1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, -1, 1, -1, -1, -1, 1], [0, 0, 0, 0, -1, 1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0], [0, -1, 0, -1, 0, -1, -1, 1, 1, 0, 0, -1, 0, 1, 0, -1, 1, 1, 0, 1]),
  (20, 55, [1, 1, 1, 1, 0, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1], [0, 1, 1, 0, 0, -1, 0, -1, -1, 0, 1, 1, 0, 0, -1, -1, 1, 1, 1, 0], [1, 0, 0, 1, -1, 0, -1, 0, 1, -1, 1, -1, -1, 0, 1, -1, 1, 1, 1, -1], [0, -1, 0, 0, 0, 1, 1, -1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 1, -1, 1]),
  (21, 41, [1, -1, 1, 0, -1, 0, 1, 0, 0, 1, 1, 0, -1, 1, 0, 0, 0, -1, 1, 1, 0], [1, 1, 0, 1, 1, 1, 1, 0, 0, -1, 1, 0, 1, 0, 0, -1, -1, -1, 0, 1, -1], [1, 0, -1, 1, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0], [0, 0, 0, 1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0]),
  (21, 42, [1, 0, 1, 1, 1, 0, 1, -1, 0, 1, 0, 1, -1, 1, 0, 0, 1, 0, 0, 0, -1], [0, 0, 0, -1, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0, 0, -1, -1, 1, 0, 0, 0], [-1, 1, 0, 1, -1, 1, 1, 1, -1, 0, 1, 0, 1, 0, -1, 0, -1, -1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1, 1, 0, 0, 0, -1, -1, 0]),
  (21, 43, [1, -1, -1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0], [1, 1, 0, -1, 0, 0, 0, 0, -1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 1], [-1, -1, 0, 0, 1, 0, 0, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 0, -1]),
  (21, 44, [1, 0, 0, 1, 1, 1, 1, 0, -1, 1, 0, 1, 1, 0, 0, -1, 0, 1, 0, -1, 0], [0, -1, 0, -1, 0, 1, 0, 0, 1, 1, -1, 1, -1, 0, -1, 0, 1, 1, -1, 1, 1], [1, -1, 0, -1, -1, 0, 0, 1, -1, -1, 1, -1, 1, 0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
  (21, 45, [0, -1, -1, 1, 0, 1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1], [0, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 0, -1, 1, 0, 1], [0, 0, 1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1], [0, 1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0]),
  (21, 46, [0, 0, 0, 1, 1, 0, -1, 1, 1, 1, 1, -1, 1, -1, -1, 0, -1, 1, 1, 1, 1], [0, -1, -1, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1], [1, -1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [-1, -1, 1, -1, -1, 0, 1, -1, 0, -1, 0, 0, 1, 1, 0, 1, -1, 1, -1, 1, 1]),
  (21, 47, [0, 1, 1, 1, -1, 1, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1], [1, 1, 1, -1, 0, 1, 0, 1, 1, 1, -1, 1, -1, 0, -1, -1, 0, -1, 1, 1, -1], [1, -1, -1, 0, 0, 0, 1, 1, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1], [1, 0, 1, -1, -1, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 1, 1, 0, -1, 1, 0]),
  (21, 48, [-1, 1, 1, -1, 1, 0, 1, 1, 1, 1, 1, -1, -1, 1, 0, 1, -1, -1, -1, 0, 1], [1, 1, -1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, -1, 1, 0, -1, 0, -1, 1], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, -1, 1, 0, 0, -1, 0, 0], [0, -1, 1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0])
]
private def chunk12 : List WEntry := [
  (21, 49, [0, 1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, -1, 1, 1, 1, 1, 0, 0, -1], [1, 1, -1, 1, 1, 1, 0, 0, 0, 1, -1, 0, 1, -1, 0, -1, -1, 1, 1, 1, -1], [0, -1, 1, 1, 0, -1, -1, 0, 0, -1, 1, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1], [0, 1, -1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0]),
  (21, 50, [0, 0, 0, 0, 0, 0, -1, -1, 1, 1, -1, 1, 1, 1, 1, 0, 1, 1, -1, 1, 0], [1, 1, 1, -1, 1, 1, 1, 0, -1, 0, 0, 1, -1, 1, 0, 1, 1, -1, -1, 1, -1], [-1, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, -1, 1, 0, 0, -1], [-1, -1, 1, 0, 1, 1, -1, 0, -1, 0, -1, 0, 1, 1, 0, -1, 1, 0, 0, 0, 0]),
  (21, 51, [0, 0, 0, -1, 0, 1, -1, -1, 1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 1, -1, -1], [0, -1, 0, 0, 0, 0, -1, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, 1, 0, 1, 1], [-1, 0, -1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, 1, 0, -1, -1], [1, -1, 0, 1, 1, 1, -1, 1, -1, 1, 1, 0, 0, -1, -1, 1, 1, 0, 1, 1, 1]),
  (21, 52, [0, 1, 1, 0, -1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0], [1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 0, 1, 1, -1], [0, -1, -1, 1, 0, 1, 1, -1, -1, 0, 1, 0, 0, 0, 1, -1, 0, -1, 0, 0, 1], [0, 0, -1, 0, -1, 1, 0, 0, 0, 1, 0, 1, -1, 1, 1, -1, 0, -1, 0, 0, 0]),
  (21, 53, [1, 1, 0, -1, 1, 1, 0, 0, 1, 1, -1, 1, -1, 0, 0, 1, 0, 1, 1, 0, -1], [-1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1], [0, 0, 1, 1, -1, 1, -1, -1, -1, -1, 0, 1, 0, 0, 1, 1, 0, 1, -1, 1, 0], [-1, 1, 1, 0, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 0, 0, -1, -1, 1, -1]),
  (21, 54, [-1, 0, -1, 1, 1, 0, -1, 0, 1, 0, 1, 1, 1, 1, 0, 0, -1, 1, 0, 1, 0], [1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, -1, 0], [0, 0, 0, -1, 0, 0, 1, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, 0, -1], [0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, -1, 0, -1, 1, 1, -1]),
  (21, 55, [1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 1, -1, 1, 0, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, 0, -1, 1], [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 1, -1, 1, 1, -1, -1, -1, 1, 1, 0, -1, -1, 0, 0, 1, 0, 1, 1, 0, -1]),
  (21, 56, [0, 0, 1, 1, 0, 1, 0, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, 0, -1, 1, 1], [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0], [-1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 0, -1, 1, -1, 0, 1, -1, 0, -1, 1], [-1, -1, -1, -1, -1, 1, 1, 1, 1, 0, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1]),
  (22, 45, [1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 1, 1, 0, -1, 1, 0, 1], [1, 0, 1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 1, -1, 0, 0, 0, -1, 0, -1, 1, 0], [1, 0, 0, 1, 1, 1, 0, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], [1, 0, 1, 0, 1, -1, 1, 1, 0, 0, -1, 0, -1, -1, 1, -1, 0, 1, 1, 0, -1, -1]),
  (22, 47, [1, -1, -1, 1, 1, -1, 0, 0, 0, -1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 0, 1, 1, 1, 0, 0, 1, 0], [0, 1, -1, -1, 1, -1, 0, 1, 1, 1, 0, -1, -1, 0, 0, 1, -1, 1, 0, 1, 0, 1], [-1, -1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 1]),
  (22, 49, [-1, -1, 0, 1, -1, 1, 0, 0, 1, 1, 0, 1, 1, 1, -1, 0, 0, 1, -1, 1, 1, -1], [0, 0, 1, -1, 0, 1, 0, 1, -1, 1, 1, 1, 0, -1, -1, -1, 0, 1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 1], [-1, -1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, -1, -1, 1, -1, -1, 0, 1, 0, 0]),
  (22, 51, [0, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, -1, 0], [1, -1, 0, 0, 1, 1, 0, 0, 1, -1, 0, 1, 0, -1, -1, 1, 0, 1, 0, 0, 1, 1], [0, -1, -1, 1, 0, 0, -1, 1, -1, 1, -1, 0, -1, 1, 1, 0, 1, 1, 1, 1, -1, -1], [1, 0, -1, 1, 1, -1, 1, 0, 1, 1, -1, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0]),
  (22, 53, [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, -1, 1, 1, -1, -1, 0, 1], [0, 0, -1, -1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, -1, 1, 1, -1, 1, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, 0, 0], [1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, -1, 1, 0, -1, 1, 1, 1, -1, 1, -1, 0]),
  (22, 55, [1, -1, -1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 0, -1, 1, 0, 1, -1, -1], [0, 1, -1, -1, -1, 1, -1, 0, 1, 1, 1, -1, -1, -1, 1, 0, 1, 1, -1, 0, 1, 1], [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0], [-1, 0, 1, 0, -1, 0, -1, 1, 1, -1, 0, 1, 1, 0, -1, 0, -1, 1, -1, 1, 0, 1]),
  (23, 45, [0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 0, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1]),
  (23, 46, [1, 1, 0, 0, 0, 0, 0, -1, -1, 1, 0, 1, 0, 1, -1, 0, 0, 0, 0, 1, 1, 1, 0], [1, 1, 1, 0, 1, -1, 0, 1, 1, 0, -1, 0, 1, -1, -1, 1, 0, 0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0], [0, 1, 1, 0, -1, -1, 1, -1, 1, 0, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, -1, -1, -1]),
  (23, 47, [1, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1, 0, -1, 1, 1, 1, -1, -1, -1, 1, 0, -1, 1, -1, -1, -1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 1, 0, 0], [0, 0, -1, 0, 0, 1, 1, 1, 0, -1, 1, -1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1]),
  (23, 48, [-1, -1, 1, 1, 0, 0, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 1], [1, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 1, 0], [-1, 1, -1, 0, 0, 0, -1, 0, 0, -1, -1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]),
  (23, 49, [-1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 0, 1, -1, 0, 0, 1, 1, 0, -1, 0, 1, 1, 1], [-1, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, -1, 1, 1, 1, 1, 1, 0, 1, -1, -1, 1, 1], [0, 1, 0, 1, 0, -1, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1], [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1]),
  (23, 50, [0, 1, 0, 1, 0, 0, 0, 1, 1, 0, -1, -1, 1, 1, -1, 1, 1, -1, 0, 0, 0, 0, 1], [-1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, -1, -1, -1, 1, -1, 1], [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0], [-1, 0, -1, -1, 0, -1, 1, 1, 0, 0, 0, -1, 1, 1, 0, 1, 0, 0, -1, 1, 1, -1, 0])
]
private def chunk13 : List WEntry := [
  (23, 51, [0, 0, -1, 1, 1, -1, -1, -1, 1, 1, 1, 0, 1, 0, 1, -1, 1, 0, 0, -1, -1, 1, -1], [1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 1, 0, -1, 0, 1, 1, 1, 0, 1, -1, 0], [1, 1, 1, 0, 0, 0, -1, 1, -1, -1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, -1, 0, 0], [0, 1, 0, 0, 1, -1, 1, 1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1]),
  (23, 52, [0, 0, 1, -1, 1, 1, -1, 0, 1, 0, 1, 0, -1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, -1, 0, -1, 0, 1, 1, 1, 0, 1, 0, 1, -1, 1, -1, -1, -1, 0, 1, -1, -1], [0, 1, 1, 0, 0, -1, 0, -1, 1, 1, -1, 1, 0, 0, -1, 1, 1, 0, -1, -1, -1, 1, 0], [0, 1, 1, 1, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (23, 53, [0, -1, 0, -1, 0, 0, 1, 0, -1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, -1, 0, 1, 1], [0, 1, 0, 0, 1, -1, -1, 1, -1, 0, 1, 1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0], [-1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, 1, 0, 0], [1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 0, 1, -1, 0, -1, 1, -1, 0, -1, -1, 1]),
  (23, 54, [0, 1, 0, 1, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1], [1, 1, -1, 0, 1, -1, -1, -1, -1, 1, 1, 0, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, 1], [1, 1, -1, -1, -1, 0, 1, 1, 0, -1, -1, 0, 0, -1, 1, 1, 0, 1, 0, 0, 1, -1, 0], [1, -1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0]),
  (23, 55, [1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1], [1, 0, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 1, -1, 0, 1, 0, -1, 0, 1, -1], [0, 1, 1, 0, 0, 1, -1, 1, 1, 1, -1, 0, -1, -1, 0, 0, 0, 1, 0, 1, -1, -1, -1], [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0]),
  (23, 56, [1, 1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 0, 1, -1, 1, 1, -1, 1, 1, 1], [0, 0, 0, 1, -1, 0, -1, 0, 1, 1, 0, 1, 1, 1, 0, 0, -1, 0, 1, 1, -1, 0, 0], [1, 1, 0, -1, 0, 1, 0, 1, 0, 0, -1, 1, 0, 0, 0, -1, 1, -1, -1, -1, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, -1, 1, 0, -1, 1, 0, -1, 0, 0, 0, 0, 0, 0]),
  (24, 51, [0, 0, 1, 1, 1, 1, -1, 0, 1, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, -1, -1, 1, 0, 1], [1, 0, -1, 0, -1, 1, -1, 0, 1, 1, 1, 0, 1, 1, -1, 1, 1, -1, 0, -1, 1, 0, 0, 0], [0, 0, 0, -1, 1, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, 1, 1, -1, 0, 1, 0, 1, 1, -1], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (24, 53, [0, 1, -1, 1, 1, 0, 1, -1, 0, 1, 0, 1, 1, 1, 1, 0, 1, -1, -1, -1, 1, 1, 1, -1], [-1, -1, -1, 1, -1, 1, 0, -1, 1, 1, 1, -1, 0, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1], [0, 1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, -1, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]),
  (24, 55, [1, 0, 0, -1, -1, 1, -1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, -1, 1, 0, 1, 1], [1, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, -1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, -1], [-1, 0, 1, 1, 0, -1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0], [1, -1, -1, 1, 1, 1, 1, 0, -1, 1, -1, 1, -1, 0, -1, -1, 0, -1, 0, 1, 0, 1, -1, 1]),
  (25, 49, [0, 0, -1, 0, 1, -1, 1, -1, 0, 0, 1, 1, 1, 0, -1, 0, 1, -1, 1, 1, 1, 0, 1, -1, 1], [1, 0, 1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, 0, 1, -1, -1, 0, 1, 0, 0, 1, 0], [0, 0, -1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 1, -1, -1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0]),
  (25, 50, [1, 1, 1, 1, 0, 1, 0, -1, -1, 1, -1, 1, -1, -1, 1, 1, 0, -1, 1, 1, 0, 1, 0, 0, -1], [1, 1, 0, -1, -1, 0, -1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, -1, 1, 1, 0, -1, 1, -1], [-1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 0, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
  (25, 51, [0, 1, 0, 0, 0, 0, -1, -1, 1, 0, 1, 1, -1, 0, -1, 1, 1, 0, -1, -1, 1, 0, -1, 0, 0], [0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, -1, 0, -1, 0, -1, 1, -1, 0, -1], [0, 1, -1, -1, 0, 0, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 0, 1, 1, -1, 1, 1, 1, 1]),
  (25, 52, [-1, 0, 0, 0, 1, 1, -1, 0, 1, 1, -1, 1, 1, 0, 1, 0, 0, 1, -1, 1, 0, 1, 0, 0, -1], [1, 1, 0, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 0, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1], [0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 0, 0]),
  (25, 53, [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, -1, -1, -1, 1], [0, 1, 0, 1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0], [1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 0, -1, 1, 1, -1]),
  (25, 54, [0, 0, 0, 1, 0, 0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 1, -1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0], [1, -1, 1, 0, -1, 1, -1, 1, -1, 0, 0, 1, -1, 0, 1, 1, -1, 0, 1, 0, 1, 1, 0, 0, 0], [-1, -1, 1, 0, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1]),
  (25, 55, [-1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1, -1, 1, 0, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 0], [1, 0, 0, -1, 1, 0, -1, 0, 1, 0, 0, 1, -1, 1, -1, 0, -1, 1, 1, -1, 0, 0, 1, 1, 0], [0, 1, 1, -1, -1, 1, 0, 1, 1, 0, 0, 1, 1, 0, -1, 1, -1, 0, 0, 1, 1, 1, 0, 0, -1]),
  (25, 56, [0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1, 1, 1, -1, 0, 0, 1, 1], [-1, 1, 0, 1, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 1, -1, 1, 0, -1, 1, 1, -1, -1], [-1, 1, -1, -1, 1, 0, 1, 1, -1, -1, -1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, -1], [1, 0, 1, 0, 0, 1, 1, 1, -1, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0]),
  (26, 55, [1, 1, -1, 1, -1, 1, 1, -1, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, -1, 1, -1, -1, -1, 0, 0, 1], [1, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -1, 1, 0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1]),
  (27, 54, [-1, 0, 1, 1, 0, -1, 0, 0, -1, 0, -1, 1, -1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [-1, -1, 0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 1, 1, -1, 1, -1, 0, -1, 0, 0, 1, 0, 1, 1, 1, 1, 0, -1, 1, 0, 0, 0, 0], [0, -1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, 1, 1, -1, 0, 1]),
  (27, 55, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, -1, -1], [1, -1, 1, -1, 0, 0, 0, 0, 1, 0, 1, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0], [1, -1, 0, -1, -1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 0, -1, 1, 1, -1, 1, 1, 0, -1, 1, -1, 1, -1])
]
private def chunk14 : List WEntry := [
  (27, 56, [-1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 1, -1, 1, 1, 0, 1, 0, 0, 1, 1, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, -1, 0, 1, 0, 1, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 1, 1, -1, 1, 0, -1], [1, 1, 1, 0, -1, 1, -1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, -1, -1, 0, 1, 1, -1, -1, 0, -1, 1])
]

private theorem chunk0_ok : chunkOk chunk0 = true := by decide +kernel
private theorem chunk1_ok : chunkOk chunk1 = true := by decide +kernel
private theorem chunk2_ok : chunkOk chunk2 = true := by decide +kernel
private theorem chunk3_ok : chunkOk chunk3 = true := by decide +kernel
private theorem chunk4_ok : chunkOk chunk4 = true := by decide +kernel
private theorem chunk5_ok : chunkOk chunk5 = true := by decide +kernel
private theorem chunk6_ok : chunkOk chunk6 = true := by decide +kernel
private theorem chunk7_ok : chunkOk chunk7 = true := by decide +kernel
private theorem chunk8_ok : chunkOk chunk8 = true := by decide +kernel
private theorem chunk9_ok : chunkOk chunk9 = true := by decide +kernel
private theorem chunk10_ok : chunkOk chunk10 = true := by decide +kernel
private theorem chunk11_ok : chunkOk chunk11 = true := by decide +kernel
private theorem chunk12_ok : chunkOk chunk12 = true := by decide +kernel
private theorem chunk13_ok : chunkOk chunk13 = true := by decide +kernel
private theorem chunk14_ok : chunkOk chunk14 = true := by decide +kernel

private def anyChunk (m w : ℕ) : Bool :=
  chunk0.any (fun x => x.1 == m && x.2.1 == w) || chunk1.any (fun x => x.1 == m && x.2.1 == w) || chunk2.any (fun x => x.1 == m && x.2.1 == w) || chunk3.any (fun x => x.1 == m && x.2.1 == w) || chunk4.any (fun x => x.1 == m && x.2.1 == w) || chunk5.any (fun x => x.1 == m && x.2.1 == w) || chunk6.any (fun x => x.1 == m && x.2.1 == w) || chunk7.any (fun x => x.1 == m && x.2.1 == w) || chunk8.any (fun x => x.1 == m && x.2.1 == w) || chunk9.any (fun x => x.1 == m && x.2.1 == w) || chunk10.any (fun x => x.1 == m && x.2.1 == w) || chunk11.any (fun x => x.1 == m && x.2.1 == w) || chunk12.any (fun x => x.1 == m && x.2.1 == w) || chunk13.any (fun x => x.1 == m && x.2.1 == w) || chunk14.any (fun x => x.1 == m && x.2.1 == w)

private def isSmallCovered (m w : ℕ) : Bool :=
  (m == 0) || (w == 0) || (28 ≤ m) || (57 ≤ w) || (w ≤ 4 * (m / 2)) || (4 * m < w) ||
  (m == 1) || (m == 2) || (m == 4) || (m == 8) || (m == 16) ||
  (m % 2 == 0 && w % 2 == 0) ||
  ((w == 4 * m - 1) && (m == 3 || m == 5 || m == 6 || m == 7 || m == 11 || m == 12)) ||
  (m == 10 && w == 39) || (m == 14 && w == 55) ||
  (m == 24 && w == 49) || (m == 26 && w == 53) || (m == 27 && w == 53) ||
  anyChunk m w

private theorem all_small_covered :
    (List.range 28).all (fun m => (List.range 57).all (fun w => isSmallCovered m w)) = true := by
  decide +kernel

private theorem small_covered_of_bounds {m w : ℕ} (hm : m ≤ 27) (hw : w ≤ 56) :
    isSmallCovered m w = true := by
  have h := all_small_covered
  simp only [List.all_eq_true, List.mem_range] at h
  exact h m (by omega) w (by omega)

private theorem exists_of_chunks {m w : ℕ} (h : anyChunk m w = true) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  by_cases h0 : chunk0.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk0_ok h0
  by_cases h1 : chunk1.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk1_ok h1
  by_cases h2 : chunk2.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk2_ok h2
  by_cases h3 : chunk3.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk3_ok h3
  by_cases h4 : chunk4.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk4_ok h4
  by_cases h5 : chunk5.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk5_ok h5
  by_cases h6 : chunk6.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk6_ok h6
  by_cases h7 : chunk7.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk7_ok h7
  by_cases h8 : chunk8.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk8_ok h8
  by_cases h9 : chunk9.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk9_ok h9
  by_cases h10 : chunk10.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk10_ok h10
  by_cases h11 : chunk11.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk11_ok h11
  by_cases h12 : chunk12.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk12_ok h12
  by_cases h13 : chunk13.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk13_ok h13
  by_cases h14 : chunk14.any (fun x => x.1 == m && x.2.1 == w) = true
  · exact exists_of_chunk chunk14_ok h14
  · simp [anyChunk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at h

private theorem small_exists (m : ℕ) :
    ∀ w : ℕ, 0 < m → m ≤ 27 → w ≤ 56 → w ≤ 4 * m → ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hm hm27 hw56 hwm
    by_cases hw0 : w = 0
    · subst w; exact ⟨0, isWeighingMatrix_zero _⟩
    by_cases hlow : w ≤ 4 * (m / 2)
    · obtain ⟨A, hA⟩ := ih (m / 2) (by omega) w (by omega) (by omega) hw56 hlow
      obtain ⟨B, hB⟩ := ih (m - m / 2) (by omega) w (by omega) (by omega) hw56 (by omega)
      exact transport (by omega) rfl (addOrders hA hB)
    have hcov := small_covered_of_bounds hm27 hw56
    by_cases hm1 : m = 1
    · subst m; exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 2 w (by omega))
    by_cases hm2 : m = 2
    · subst m; exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 3 w (by omega))
    by_cases hm4 : m = 4
    · subst m; exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 w (by omega))
    by_cases hm8 : m = 8
    · subst m; exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 w (by omega))
    by_cases hm16 : m = 16
    · subst m; exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 w (by omega))
    by_cases heven : m % 2 = 0 ∧ w % 2 = 0
    · obtain ⟨A, hA⟩ := ih (m / 2) (by omega) (w / 2) (by omega) (by omega) (by omega) (by omega)
      exact transport (by omega) (by omega) (doubleWeight hA)
    by_cases hpal : w = 4 * m - 1 ∧ (m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 11 ∨ m = 12)
    · rcases hpal with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
      · exact transport (by decide) rfl (PaleyConference.ofPrimePow (by decide +kernel) (by decide))
    by_cases h10 : m = 10 ∧ w = 39
    · obtain ⟨rfl, rfl⟩ := h10
      obtain ⟨A, hA⟩ := PaleyConference.ofPrimePow (q := 19) (by decide +kernel) (by decide)
      obtain ⟨S, hS, hskew⟩ := ConferenceCompletion.exists_skew (m := 5) (by decide) ⟨A, hA⟩
      exact transport (by decide) rfl (WeighingPowerTwo.exists_dyadic_conference_interval hS hskew 1 39 (by decide) (by decide))
    by_cases h14 : m = 14 ∧ w = 55
    · obtain ⟨rfl, rfl⟩ := h14
      obtain ⟨A, hA⟩ := PaleyConference.ofPrimePow (q := 27) (by decide +kernel) (by decide)
      obtain ⟨S, hS, hskew⟩ := ConferenceCompletion.exists_skew (m := 7) (by decide) ⟨A, hA⟩
      exact transport (by decide) rfl (WeighingPowerTwo.exists_dyadic_conference_interval hS hskew 1 55 (by decide) (by decide))
    by_cases h24 : m = 24 ∧ w = 49
    · obtain ⟨rfl, rfl⟩ := h24
      obtain ⟨A, hA⟩ := ih 12 (by decide) 48 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨S, hS, hskew⟩ := SkewLift.lift (by decide) hA
      exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_dyadic_interval hS hskew 0 49 (by decide) (by decide))
    by_cases h26 : m = 26 ∧ w = 53
    · obtain ⟨rfl, rfl⟩ := h26
      obtain ⟨A, hA⟩ := ih 13 (by decide) 52 (by decide) (by decide) (by decide) (by decide)
      obtain ⟨S, hS, hskew⟩ := SkewLift.lift (by decide) hA
      exact transport (by decide) rfl (WeighingPowerTwo.exists_weighing_dyadic_interval hS hskew 0 53 (by decide) (by decide))
    by_cases h27 : m = 27 ∧ w = 53
    · obtain ⟨rfl, rfl⟩ := h27
      obtain ⟨A, hA⟩ := PaleyConference.ofPrimePow (q := 53) (by decide +kernel) (by decide)
      exact transport (by decide) rfl (addOrders hA hA)
    have hchunks : anyChunk m w = true := by
      simp only [isSmallCovered, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hcov
      have hne0 : m ≠ 0 := by omega
      have hne28 : ¬(28 ≤ m) := by omega
      have hne57 : ¬(57 ≤ w) := by omega
      have hne4m : ¬(4 * m < w) := by omega
      simp only [hne0, hw0, hne28, hne57, hlow, hne4m, hm1, hm2, hm4, hm8, hm16,
        heven, hpal, h10, h14, h24, h26, h27, false_or] at hcov
      exact hcov
    exact exists_of_chunks hchunks

end WMProof

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H1 := by
  intro m w hm hw56 hlow hhigh
  have hm27 : m ≤ 27 := by omega
  exact WMProof.small_exists m w hm hm27 hw56 hhigh
