import OMAReductions.R_oeis_a035312_R2

-- Step oeis-a035312.R2.H1: hypothesis H1 of reduction oeis-a035312.R2
-- Credit: @mkahugu
-- Method: Every integer in 1..100 appears in the first 56 rows (n <= 55) of the Zorach
-- additive triangle. We build the 56-row reference table from its explicit starting column,
-- certify global distinctness via bottom-up merge sort on the 56 rows, and certify minimality
-- of each row start using a 105-entry first-occurrence table plus 36 non-leading collision
-- witnesses. Strong induction on n < 56 pins any Zorach triangle to the reference table, and
-- the first-occurrence table then supplies (n, k) with n <= 55 <= 100 for every 1 <= m <= 100.

namespace ZorachH1

private def starts : List ℕ :=
  [1, 2, 4, 7, 5, 8, 10, 14, 15, 19, 16, 20, 21, 22,
   27, 30, 28, 33, 32, 38, 37, 39, 44, 45, 51, 46, 47, 54,
   55, 52, 59, 62, 60, 64, 50, 67, 72, 78, 74, 68, 81, 82,
   80, 85, 79, 87, 86, 91, 90, 94, 102, 98, 103, 99, 105, 100]

private def loc : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (1, 0), (1, 1), (2, 0), (4, 0), (2, 1), (3, 0), (5, 0), (2, 2),
   (6, 0), (3, 1), (4, 1), (5, 1), (7, 0), (8, 0), (10, 0), (3, 2), (6, 1), (9, 0),
   (11, 0), (12, 0), (13, 0), (4, 2), (7, 1), (5, 2), (3, 3), (14, 0), (16, 0), (8, 1),
   (15, 0), (6, 2), (18, 0), (17, 0), (9, 1), (10, 1), (11, 1), (20, 0), (19, 0), (21, 0),
   (4, 3), (12, 1), (7, 2), (13, 1), (22, 0), (23, 0), (25, 0), (26, 0), (5, 3), (14, 1),
   (34, 0), (24, 0), (29, 0), (8, 2), (27, 0), (28, 0), (6, 3), (15, 1), (16, 1), (30, 0),
   (32, 0), (17, 1), (31, 0), (9, 2), (33, 0), (18, 1), (4, 4), (35, 0), (39, 0), (10, 2),
   (19, 1), (11, 2), (36, 0), (7, 3), (38, 0), (20, 1), (21, 1), (12, 2), (37, 0), (44, 0),
   (42, 0), (40, 0), (41, 0), (22, 1), (13, 2), (43, 0), (46, 0), (45, 0), (5, 4), (23, 1),
   (48, 0), (47, 0), (14, 2), (26, 1), (49, 0), (8, 3), (24, 1), (25, 1), (51, 0), (53, 0),
   (55, 0), (27, 1), (50, 0), (52, 0), (6, 4), (54, 0)]

private def kpos : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 5, 1, 2, 2), (9, 16, 1, 6, 2), (15, 28, 2, 6, 4), (17, 32, 3, 7, 5),
   (19, 37, 1, 10, 2), (24, 46, 7, 15, 8), (24, 47, 1, 14, 2), (24, 50, 1, 8, 3),
   (27, 50, 1, 25, 1), (27, 52, 2, 6, 5), (28, 50, 1, 6, 4), (28, 52, 1, 15, 2),
   (29, 50, 6, 17, 7), (30, 50, 3, 7, 6), (31, 50, 1, 28, 1), (31, 60, 1, 17, 2),
   (32, 50, 2, 7, 5), (33, 50, 2, 31, 2), (36, 68, 1, 19, 2), (37, 68, 1, 11, 3),
   (37, 74, 3, 20, 4), (38, 68, 2, 21, 3), (40, 79, 2, 37, 2), (40, 80, 1, 12, 3),
   (41, 79, 2, 13, 4), (41, 80, 1, 13, 3), (42, 79, 1, 13, 3), (43, 79, 1, 22, 2),
   (45, 86, 1, 43, 1), (47, 90, 1, 14, 3), (50, 98, 1, 6, 5), (50, 99, 1, 25, 2),
   (50, 100, 1, 27, 2), (52, 99, 3, 16, 5), (52, 100, 1, 15, 3), (54, 100, 2, 52, 2)]

private def nextRowAux (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | a :: as => acc :: nextRowAux (acc + a) as

private def buildRowsAux (prev : List ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs =>
    let r := nextRowAux x prev
    r :: buildRowsAux r xs

private def table : List (List ℕ) := buildRowsAux [] starts

private def tbl (n k : ℕ) : ℕ := (table.getD n []).getD k 0

private lemma nextRowAux_length (acc : ℕ) (l : List ℕ) :
    (nextRowAux acc l).length = l.length + 1 := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih => simp [nextRowAux, ih]

private lemma nextRowAux_getD_zero (acc : ℕ) (l : List ℕ) :
    (nextRowAux acc l).getD 0 0 = acc := by
  cases l <;> rfl

private lemma nextRowAux_getD_succ (acc : ℕ) (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    (nextRowAux acc l).getD (k + 1) 0 = (nextRowAux acc l).getD k 0 + l.getD k 0 := by
  induction l generalizing acc k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => cases as <;> rfl
    | succ k' => exact ih (acc + a) k' (by simpa using hk)

private lemma buildRowsAux_length (prev xs : List ℕ) :
    (buildRowsAux prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [buildRowsAux, ih]

private lemma buildRowsAux_row_length (prev xs : List ℕ) (n : ℕ) (hn : n < xs.length) :
    ((buildRowsAux prev xs).getD n []).length = prev.length + n + 1 := by
  induction xs generalizing prev n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp [buildRowsAux, nextRowAux_length]
    | succ n' =>
      have h := ih (nextRowAux x prev) n' (by simpa using hn)
      rw [nextRowAux_length] at h
      simpa [buildRowsAux, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private lemma buildRowsAux_getD_zero (prev xs : List ℕ) (n : ℕ) (hn : n < xs.length) :
    ((buildRowsAux prev xs).getD n []).getD 0 0 = xs.getD n 0 := by
  induction xs generalizing prev n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => exact nextRowAux_getD_zero x prev
    | succ n' => exact ih (nextRowAux x prev) n' (by simpa using hn)

private lemma buildRowsAux_getD_succ_row (prev xs : List ℕ) (n : ℕ) (hn : n + 1 < xs.length) :
    (buildRowsAux prev xs).getD (n + 1) [] =
      nextRowAux (xs.getD (n + 1) 0) ((buildRowsAux prev xs).getD n []) := by
  induction xs generalizing prev n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero =>
      cases xs with
      | nil => simp at hn
      | cons y ys => rfl
    | succ n' => exact ih (nextRowAux x prev) n' (by simpa using hn)

private lemma starts_length : starts.length = 56 := by rfl

private lemma table_length : table.length = 56 := by
  rw [table, buildRowsAux_length, starts_length]

private lemma table_row_length (n : ℕ) (hn : n < 56) :
    (table.getD n []).length = n + 1 := by
  have h := buildRowsAux_row_length [] starts n (by simpa [starts_length] using hn)
  simpa [table] using h

private lemma tbl_zero (n : ℕ) (hn : n < 56) : tbl n 0 = starts.getD n 0 :=
  buildRowsAux_getD_zero [] starts n (by simpa [starts_length] using hn)

private lemma tbl_succ (n k : ℕ) (hn : n < 56) (hk : k < n) :
    tbl n (k + 1) = tbl n k + tbl (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrow : table.getD (m + 1) [] = nextRowAux (starts.getD (m + 1) 0) (table.getD m []) :=
    buildRowsAux_getD_succ_row [] starts m (by simpa [starts_length] using hn)
  have hlen : k < (table.getD m []).length := by
    rw [table_row_length m (by omega)]
    exact hk
  change (table.getD (m + 1) []).getD (k + 1) 0 =
    (table.getD (m + 1) []).getD k 0 + (table.getD m []).getD k 0
  rw [hrow]
  exact nextRowAux_getD_succ (starts.getD (m + 1) 0) (table.getD m []) k hlen

private lemma rowFrom_add_start (T : ℕ → ℕ → ℕ) (n x : ℕ) (hn : n < 56)
    (hprev : ∀ j < n, T (n - 1) j = tbl (n - 1) j) :
    ∀ k ≤ n, OMA.S_oeis_a035312.rowFrom T n x k + tbl n 0 = x + tbl n k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < n := by omega
    have h1 := ih (by omega)
    have h2 := tbl_succ n k hn hklt
    have h3 := hprev k hklt
    simp only [OMA.S_oeis_a035312.rowFrom, h3]
    omega

private def mergeNat : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    match Nat.ble x y with
    | true => x :: mergeNat f xs (y :: ys)
    | false => y :: mergeNat f (x :: xs) ys

private lemma mergeNat_perm : ∀ f xs ys, (mergeNat f xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, _ :: _, [] => by simp [mergeNat]
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeNat]
    cases Nat.ble x y
    · exact ((mergeNat_perm f (x :: xs) ys).cons y).trans
        (by simpa [List.cons_append] using
          (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm)
    · exact (mergeNat_perm f xs (y :: ys)).cons x

private def mergePairs : List (List ℕ) → List (List ℕ)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat (a.length + b.length) a b :: mergePairs rest

private lemma mergePairs_perm : ∀ xss : List (List ℕ), (mergePairs xss).flatten.Perm xss.flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (mergeNat_perm (a.length + b.length) a b).append (mergePairs_perm rest)

private def mergeAll : ℕ → List (List ℕ) → List ℕ
  | 0, xss => xss.flatten
  | fuel + 1, xss =>
    match xss with
    | [] => []
    | [xs] => xs
    | _ => mergeAll fuel (mergePairs xss)

private lemma mergeAll_perm :
    ∀ (fuel : ℕ) (xss : List (List ℕ)), (mergeAll fuel xss).Perm xss.flatten
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => by simp [mergeAll]
  | fuel + 1, a :: b :: rest =>
    (mergeAll_perm fuel (mergePairs (a :: b :: rest))).trans (mergePairs_perm (a :: b :: rest))

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictlyInc (b :: rest)

private lemma isStrictlyInc_pairwise :
    ∀ l : List ℕ, isStrictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlyInc, Bool.and_eq_true] at h
    have hab : a < b := by simpa [Nat.blt] using h.1
    have htail := isStrictlyInc_pairwise (b :: rest) h.2
    refine List.Pairwise.cons (fun c hc => ?_) htail
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hab
    · exact lt_trans hab (List.rel_of_pairwise_cons htail hc')

set_option maxRecDepth 8192 in
private lemma table_sorted_inc : isStrictlyInc (mergeAll 6 table) = true := by decide

private lemma table_flatten_nodup : table.flatten.Nodup := by
  have hpw := isStrictlyInc_pairwise (mergeAll 6 table) table_sorted_inc
  have hnd : (mergeAll 6 table).Nodup := hpw.imp ne_of_lt
  exact ((mergeAll_perm 6 table).nodup_iff).mp hnd

private lemma flatten_nodup_ne :
    ∀ (L : List (List ℕ)) (i n j k : ℕ),
      L.flatten.Nodup → i < n → n < L.length →
      j < (L.getD i []).length → k < (L.getD n []).length →
      (L.getD n []).getD k 0 ≠ (L.getD i []).getD j 0
  | [], _, _, _, _, _, _, hn, _, _ => by simp at hn
  | r :: rs, i, n, j, k, hnd, hin, hn, hj, hk => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases n with
    | zero => omega
    | succ n' =>
      cases i with
      | zero =>
        have hj' : j < r.length := hj
        have hmem_j : r.getD j 0 ∈ r := by
          rw [List.getD_eq_getElem _ _ hj']
          exact List.getElem_mem hj'
        have hn' : n' < rs.length := by simpa using hn
        have hrow_mem : rs.getD n' [] ∈ rs := by
          rw [List.getD_eq_getElem _ _ hn']
          exact List.getElem_mem hn'
        have hk' : k < (rs.getD n' []).length := hk
        have hmem_k_row : (rs.getD n' []).getD k 0 ∈ rs.getD n' [] := by
          rw [List.getD_eq_getElem _ _ hk']
          exact List.getElem_mem hk'
        have hmem_k : (rs.getD n' []).getD k 0 ∈ rs.flatten :=
          List.mem_flatten.mpr ⟨rs.getD n' [], hrow_mem, hmem_k_row⟩
        exact fun h => hnd.2.2 _ hmem_j _ hmem_k h.symm
      | succ i' =>
        exact flatten_nodup_ne rs i' n' j k hnd.2.1 (by omega) (by simpa using hn) hj hk

private lemma tbl_ne (n k i j : ℕ) (hn : n < 56) (hk : k ≤ n) (hi : i < n) (hj : j ≤ i) :
    tbl n k ≠ tbl i j := by
  refine flatten_nodup_ne table i n j k table_flatten_nodup hi (by simpa [table_length] using hn) ?_ ?_
  · rw [table_row_length i (by omega)]; omega
  · rw [table_row_length n hn]; omega

private def checkStartsB : Bool :=
  starts.all (fun x => Nat.ble 1 x && Nat.ble x 105)

private def checkLocB : Bool :=
  (List.range 105).all fun t =>
    let x := t + 1
    let p := loc.getD x (0, 0)
    Nat.blt p.1 56 && Nat.ble p.2 p.1 && Nat.beq (tbl p.1 p.2) x

private def checkKposB : Bool :=
  kpos.all fun e =>
    let (n, x, k, i, j) := e
    Nat.ble k n && Nat.blt i n && Nat.ble j i && Nat.beq (x + tbl n k) (tbl i j + tbl n 0)

private def checkCoverB : Bool :=
  (List.range 56).all fun n =>
    (List.range (starts.getD n 0 - 1)).all fun t =>
      let x := t + 1
      Nat.blt (loc.getD x (0, 0)).1 n ||
        kpos.any (fun e => Nat.beq e.1 n && Nat.beq e.2.1 x)

private lemma checkStarts_true : checkStartsB = true := by decide
private lemma checkLoc_true : checkLocB = true := by decide
private lemma checkKpos_true : checkKposB = true := by decide
private lemma checkCover_true : checkCoverB = true := by decide

private lemma starts_bounds (n : ℕ) (hn : n < 56) :
    1 ≤ starts.getD n 0 ∧ starts.getD n 0 ≤ 105 := by
  have hn' : n < starts.length := by simpa [starts_length] using hn
  have hmem : starts.getD n 0 ∈ starts := by
    rw [List.getD_eq_getElem _ _ hn']
    exact List.getElem_mem hn'
  have hall := List.all_eq_true.mp checkStarts_true _ hmem
  simp only [Bool.and_eq_true, Nat.ble_eq] at hall
  exact hall

private lemma loc_spec (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 105) :
    let p := loc.getD x (0, 0)
    p.1 < 56 ∧ p.2 ≤ p.1 ∧ tbl p.1 p.2 = x := by
  have ht : x - 1 ∈ List.range 105 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkLoc_true (x - 1) ht
  have hx : x - 1 + 1 = x := by omega
  simp only [hx, Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨by omega, h.1.2, h.2⟩

private lemma kpos_spec {n x k i j : ℕ} (hmem : (n, x, k, i, j) ∈ kpos) :
    k ≤ n ∧ i < n ∧ j ≤ i ∧ x + tbl n k = tbl i j + tbl n 0 := by
  have h := List.all_eq_true.mp checkKpos_true (n, x, k, i, j) hmem
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1, by omega, h.1.2, h.2⟩

private lemma cover_spec (n x : ℕ) (hn : n < 56) (hx1 : 1 ≤ x) (hx2 : x < starts.getD n 0) :
    (loc.getD x (0, 0)).1 < n ∨ ∃ k i j, (n, x, k, i, j) ∈ kpos := by
  have h1 := List.all_eq_true.mp checkCover_true n (List.mem_range.mpr hn)
  have h2 := List.all_eq_true.mp h1 (x - 1) (List.mem_range.mpr (by omega))
  have hx : x - 1 + 1 = x := by omega
  simp only [hx, Bool.or_eq_true] at h2
  rcases h2 with hlt | hany
  · left
    simp only [Nat.blt, Nat.ble_eq] at hlt
    omega
  · right
    rcases List.any_eq_true.mp hany with ⟨⟨n', x', k, i, j⟩, hmem, heq⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨k, i, j, hmem⟩

private lemma zorach_eq_tbl (T : ℕ → ℕ → ℕ) (hT : OMA.S_oeis_a035312.IsZorach T) :
    ∀ n < 56, ∀ k ≤ n, T n k = tbl n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hprev : ∀ j < n, T (n - 1) j = tbl (n - 1) j := by
      intro j hj
      exact ih (n - 1) (by omega) (by omega) j (by omega)
    have hrow_eq : ∀ x k, k ≤ n →
        OMA.S_oeis_a035312.rowFrom T n x k + tbl n 0 = x + tbl n k :=
      fun x k hk => rowFrom_add_start T n x hn hprev k hk
    obtain ⟨hAdm, hMin, hRow⟩ := hT n
    have hsb := starts_bounds n hn
    have hstart : tbl n 0 = starts.getD n 0 := tbl_zero n hn
    have hAdm_tbl : OMA.S_oeis_a035312.Admissible T n (tbl n 0) := by
      refine ⟨by omega, ?_⟩
      intro k hk i hi j hj
      have hrf : OMA.S_oeis_a035312.rowFrom T n (tbl n 0) k = tbl n k := by
        have := hrow_eq (tbl n 0) k hk
        omega
      rw [hrf, ih i hi (by omega) j hj]
      exact tbl_ne n k i j hn hk hi hj
    have hle : T n 0 ≤ tbl n 0 := by
      by_contra hlt
      exact hMin (tbl n 0) (by omega) hAdm_tbl
    have hge : tbl n 0 ≤ T n 0 := by
      by_contra hlt
      have hx1 : 1 ≤ T n 0 := hAdm.1
      have hx2 : T n 0 < starts.getD n 0 := by omega
      rcases cover_spec n (T n 0) hn hx1 hx2 with hloc | ⟨k, i, j, hmem⟩
      · have hls := loc_spec (T n 0) hx1 (by omega)
        set p := loc.getD (T n 0) (0, 0)
        have hcol : OMA.S_oeis_a035312.rowFrom T n (T n 0) 0 = T p.1 p.2 := by
          rw [ih p.1 hloc (by omega) p.2 hls.2.1]
          exact hls.2.2.symm
        exact hAdm.2 0 (Nat.zero_le n) p.1 hloc p.2 hls.2.1 hcol
      · obtain ⟨hk, hi, hj, heq⟩ := kpos_spec hmem
        have hrf := hrow_eq (T n 0) k hk
        have hcol : OMA.S_oeis_a035312.rowFrom T n (T n 0) k = T i j := by
          rw [ih i hi (by omega) j hj]
          omega
        exact hAdm.2 k hk i hi j hj hcol
    have h0 : T n 0 = tbl n 0 := by omega
    intro k hk
    rw [hRow k hk, h0]
    have := hrow_eq (tbl n 0) k hk
    omega

end ZorachH1

theorem OMA.solution : OMA.R_oeis_a035312_R2.H1 := by
  intro T hT m hm1 hm100
  have hls := ZorachH1.loc_spec m hm1 (by omega)
  set p := ZorachH1.loc.getD m (0, 0)
  refine ⟨p.1, p.2, by omega, hls.2.1, ?_⟩
  rw [ZorachH1.zorach_eq_tbl T hT p.1 hls.1 p.2 hls.2.1]
  exact hls.2.2
