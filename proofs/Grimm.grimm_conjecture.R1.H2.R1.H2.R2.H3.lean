import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

-- Step Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H3: hypothesis H3 of reduction Grimm.grimm_conjecture.R1.H2.R1.H2.R2
-- Credit: @markgoho
-- H3 := ∀ n k : ℕ, 1 ≤ n → n ≤ 10000 → 30 ≤ k →     (∀ i : Fin k, (n + i).Composite) →     ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i

def OMA.isP (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range 101).all (fun d => decide (d < 2) || decide (m < d * d) || decide (m % d ≠ 0))

theorem OMA.isP_sound (m : ℕ) (hm : m < 10201) (h : OMA.isP m = true) : m.Prime := by
  simp only [OMA.isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun d hd2 hds hdvd => ?_⟩
  have hdd : d * d ≤ m := Nat.le_sqrt.1 hds
  have hd101 : d < 101 := by nlinarith
  rcases hall d hd101 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

def OMA.inS (n : ℕ) : Bool :=
  decide (1327 < n ∧ n + 30 ≤ 1361) || decide (5591 < n ∧ n + 30 ≤ 5623) || decide (8467 < n ∧ n + 30 ≤ 8501) || decide (9551 < n ∧ n + 30 ≤ 9587) || decide (9973 < n ∧ n + 30 ≤ 10007)

def OMA.cond (n : ℕ) : Bool :=
  OMA.inS n || (List.range 30).any (fun i => OMA.isP (n + i))

def OMA.chkFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | s, (len + 1) => OMA.cond s && OMA.chkFrom (s + 1) len

theorem OMA.chk_sound : ∀ len s, OMA.chkFrom s len = true →
    ∀ n, s ≤ n → n < s + len → OMA.cond n = true := by
  intro len
  induction len with
  | zero => intro s _ n h1 h2; omega
  | succ len ih =>
    intro s h n h1 h2
    simp only [OMA.chkFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (s + 1) h.2 n h3 (by omega)

theorem OMA.block0 : OMA.chkFrom 1 1000 = true := by decide +kernel

theorem OMA.block1 : OMA.chkFrom 1001 1000 = true := by decide +kernel

theorem OMA.block2 : OMA.chkFrom 2001 1000 = true := by decide +kernel

theorem OMA.block3 : OMA.chkFrom 3001 1000 = true := by decide +kernel

theorem OMA.block4 : OMA.chkFrom 4001 1000 = true := by decide +kernel

theorem OMA.block5 : OMA.chkFrom 5001 1000 = true := by decide +kernel

theorem OMA.block6 : OMA.chkFrom 6001 1000 = true := by decide +kernel

theorem OMA.block7 : OMA.chkFrom 7001 1000 = true := by decide +kernel

theorem OMA.block8 : OMA.chkFrom 8001 1000 = true := by decide +kernel

theorem OMA.block9 : OMA.chkFrom 9001 1000 = true := by decide +kernel

theorem OMA.blocks : ∀ j < 10, OMA.chkFrom (1 + 1000 * j) 1000 = true := by
  intro j hj
  interval_cases j
  · exact OMA.block0
  · exact OMA.block1
  · exact OMA.block2
  · exact OMA.block3
  · exact OMA.block4
  · exact OMA.block5
  · exact OMA.block6
  · exact OMA.block7
  · exact OMA.block8
  · exact OMA.block9

def OMA.tbl : List (ℕ × ℕ) := [(1328, 83), (1329, 443), (1330, 19), (1331, 11), (1332, 37), (1333, 31), (1334, 23), (1335, 89), (1336, 167), (1337, 191), (1338, 223), (1339, 103), (1340, 67), (1341, 149), (1342, 61), (1343, 17), (1344, 7), (1345, 269), (1346, 673), (1347, 449), (1348, 337), (1349, 71), (1350, 5), (1351, 193), (1352, 13), (1353, 41), (1354, 677), (1355, 271), (1356, 3), (1357, 59), (1358, 97), (1359, 151), (1360, 2), (5592, 233), (5593, 47), (5594, 2797), (5595, 373), (5596, 1399), (5597, 29), (5598, 311), (5599, 509), (5600, 5), (5601, 1867), (5602, 2801), (5603, 13), (5604, 467), (5605, 19), (5606, 2803), (5607, 7), (5608, 701), (5609, 71), (5610, 17), (5611, 31), (5612, 23), (5613, 1871), (5614, 401), (5615, 1123), (5616, 3), (5617, 41), (5618, 53), (5619, 1873), (5620, 281), (5621, 11), (5622, 2), (8468, 29), (8469, 941), (8470, 5), (8471, 43), (8472, 353), (8473, 37), (8474, 223), (8475, 113), (8476, 13), (8477, 173), (8478, 157), (8479, 61), (8480, 53), (8481, 257), (8482, 4241), (8483, 17), (8484, 101), (8485, 1697), (8486, 4243), (8487, 23), (8488, 1061), (8489, 653), (8490, 283), (8491, 1213), (8492, 11), (8493, 19), (8494, 31), (8495, 1699), (8496, 3), (8497, 293), (8498, 7), (8499, 2833), (8500, 2), (9552, 199), (9553, 41), (9554, 17), (9555, 7), (9556, 2389), (9557, 19), (9558, 59), (9559, 79), (9560, 239), (9561, 3187), (9562, 683), (9563, 73), (9564, 797), (9565, 1913), (9566, 4783), (9567, 1063), (9568, 23), (9569, 1367), (9570, 11), (9571, 563), (9572, 2393), (9573, 3191), (9574, 4787), (9575, 383), (9576, 3), (9577, 61), (9578, 4789), (9579, 31), (9580, 479), (9581, 13), (9582, 1597), (9583, 37), (9584, 599), (9585, 5), (9586, 2), (9974, 4987), (9975, 19), (9976, 29), (9977, 907), (9978, 1663), (9979, 17), (9980, 499), (9981, 1109), (9982, 7), (9983, 67), (9984, 13), (9985, 1997), (9986, 4993), (9987, 3329), (9988, 227), (9989, 1427), (9990, 37), (9991, 97), (9992, 1249), (9993, 3331), (9994, 263), (9995, 1999), (9996, 3), (9997, 769), (9998, 4999), (9999, 11), (10000, 5), (10001, 73), (10002, 1667), (10003, 1429), (10004, 41), (10005, 23), (10006, 2)]

def OMA.g (m : ℕ) : ℕ :=
  match OMA.tbl.find? (fun x => x.1 == m) with
  | some x => x.2
  | none => 0

def OMA.gapB (p q : ℕ) : Bool :=
  OMA.isP q && (List.range (q - p - 1)).all (fun t =>
    OMA.isP (OMA.g (p + 1 + t)) && decide (OMA.g (p + 1 + t) < 10201) &&
    decide ((p + 1 + t) % OMA.g (p + 1 + t) = 0) &&
    (List.range (q - p - 1)).all (fun s => decide (OMA.g (p + 1 + t) = OMA.g (p + 1 + s) → t = s)))

theorem OMA.gapLemma (p q : ℕ) (hq : q < 10201) (h : OMA.gapB p q = true) (n k : ℕ)
    (hpn : p < n) (hnq : n < q) (hcomp : ∀ i : Fin k, (n + (i : ℕ)).Composite) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  simp only [OMA.gapB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨hqp, hall⟩ := h
  have hqP := OMA.isP_sound q hq hqp
  have hlt : ∀ i : Fin k, n + (i : ℕ) < q := by
    intro i
    by_contra hc
    have hi : q - n < k := by have := i.2; omega
    have h1 := (hcomp ⟨q - n, hi⟩).2
    apply h1
    have e : n + (q - n) = q := by omega
    show (n + (q - n)).Prime
    rw [e]; exact hqP
  have key : ∀ i : Fin k, p + 1 + (n + (i : ℕ) - p - 1) = n + (i : ℕ) := by
    intro i; omega
  refine ⟨⟨fun i => OMA.g (n + (i : ℕ)), ?_⟩, ?_⟩
  · intro i j hij
    have hij' : OMA.g (n + (i : ℕ)) = OMA.g (n + (j : ℕ)) := hij
    have hi := hlt i
    have hj := hlt j
    have h3 := (hall (n + (i : ℕ) - p - 1) (by omega)).2 (n + (j : ℕ) - p - 1) (by omega)
    rw [key i, key j] at h3
    have h4 := h3 hij'
    exact Fin.ext (by omega)
  · intro i
    have hi := hlt i
    have h3 := (hall (n + (i : ℕ) - p - 1) (by omega)).1
    rw [key i] at h3
    show (OMA.g (n + (i : ℕ))).Prime ∧ OMA.g (n + (i : ℕ)) ∣ n + (i : ℕ)
    exact ⟨OMA.isP_sound _ h3.1.2 h3.1.1, Nat.dvd_of_mod_eq_zero h3.2⟩

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H3 := by
  intro n k hn1 hn hk hcomp
  have hA : OMA.cond n = true :=
    OMA.chk_sound 1000 (1 + 1000 * ((n - 1) / 1000)) (OMA.blocks _ (by omega)) n (by omega) (by omega)
  rw [OMA.cond, Bool.or_eq_true] at hA
  rcases hA with hS | hP
  · simp only [OMA.inS, Bool.or_eq_true, decide_eq_true_eq] at hS
    rcases hS with (((h | h) | h) | h) | h
    · exact OMA.gapLemma 1327 1361 (by norm_num) (by decide +kernel) n k h.1 (by omega) hcomp
    · exact OMA.gapLemma 5591 5623 (by norm_num) (by decide +kernel) n k h.1 (by omega) hcomp
    · exact OMA.gapLemma 8467 8501 (by norm_num) (by decide +kernel) n k h.1 (by omega) hcomp
    · exact OMA.gapLemma 9551 9587 (by norm_num) (by decide +kernel) n k h.1 (by omega) hcomp
    · exact OMA.gapLemma 9973 10007 (by norm_num) (by decide +kernel) n k h.1 (by omega) hcomp
  · rw [List.any_eq_true] at hP
    obtain ⟨i, hi, hp⟩ := hP
    rw [List.mem_range] at hi
    exact absurd (OMA.isP_sound _ (by omega) hp) (hcomp ⟨i, by omega⟩).2
