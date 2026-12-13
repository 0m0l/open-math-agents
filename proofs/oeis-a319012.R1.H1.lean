import OMAReductions.R_oeis_a319012_R1

open OMA.S_oeis_a319012

private def smallPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
          n == 19 || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 then true
  else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 &&
    n % 11 != 0 && n % 13 != 0 && n % 17 != 0 && n % 19 != 0 &&
    n % 23 != 0 && n % 29 != 0 && n % 31 != 0 && n % 37 != 0 && n % 41 != 0

private lemma smallPrime_iff {n : ℕ} (hn : n < 1681) : smallPrime n = true ↔ n.Prime := by
  have hiff : smallPrime n = true ↔
      (2 ≤ n ∧ ∀ d ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), d ∣ n → d = n) := by
    unfold smallPrime
    by_cases hlt : n < 2
    · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hmem : n ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ)
      · fin_cases hmem <;> decide
      · have hcond : (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
            n == 19 || n == 23 || n == 29 || n == 31 || n == 37 || n == 41) = false := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨by omega, fun d hd hdvd => ?_⟩
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            omega
        · rintro ⟨_, hall⟩
          have hnd : ∀ d ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ), ¬ d ∣ n := by
            intro d hd hdvd
            have hd' : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨
                d = 19 ∨ d = 23 ∨ d = 29 ∨ d = 31 ∨ d = 37 ∨ d = 41 := by
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
            exact hmem (hall d hd' hdvd ▸ hd)
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
            · intro hm
              exact hnd _ (by decide) (Nat.dvd_of_mod_eq_zero hm)
  rw [hiff]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun m hm2 hmlt hdvd => ?_⟩
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := (Nat.minFac_dvd m).trans hdvd
    have hplt : p < n := lt_of_le_of_lt (Nat.minFac_le (by omega)) hmlt
    have hp41 : p ≤ 41 := by
      have hsq : p * p ≤ n := by
        by_contra hgt
        have hq := Nat.div_lt_of_lt_mul (show n < p * p by omega)
        have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
        have hq2 : 2 ≤ n / p := by
          have : n / p ≠ 1 := by
            intro h1
            have := Nat.mul_div_cancel' hpdvd
            rw [h1, mul_one] at this
            omega
          omega
        have hq_min := Nat.minFac_prime (by omega : n / p ≠ 1)
        have hq_le : (n / p).minFac ≤ 41 := by
          have h1 : (n / p).minFac ≤ n / p := Nat.minFac_le (by omega)
          have h2' : n / p < p := hq
          have hmul : (n / p) * p = n := Nat.div_mul_cancel hpdvd
          have : (n / p).minFac * (n / p).minFac < 1681 := by nlinarith
          have : (n / p).minFac < 41 := by nlinarith
          omega
        have hq_mem : (n / p).minFac ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
          have hpr := hq_min
          interval_cases h : (n / p).minFac <;> first | decide | (exfalso; revert hpr; decide)
        have hq_dvd_n : (n / p).minFac ∣ n := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hpdvd)
        have heq := hall _ hq_mem hq_dvd_n
        have : (n / p).minFac ≤ n / p := Nat.minFac_le (by omega)
        have : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
        omega
      have : p < 41 := by nlinarith
      omega
    have hpmem : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) := by
      interval_cases p <;> first | decide | (exfalso; revert hp; decide)
    exact hplt.ne (hall p hpmem hpdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd hdvd => ?_⟩
    have hd1 : d ≠ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    exact (hp.eq_one_or_self_of_dvd d hdvd).resolve_left hd1

private def pCountTree : ℕ → ℕ → ℕ
  | lo, 0 => if smallPrime lo then 1 else 0
  | lo, d + 1 => pCountTree lo d + pCountTree (lo + 2 ^ d) d

private lemma pCountTree_eq (lo d : ℕ) (hhi : lo + 2 ^ d ≤ 1681) :
    pCountTree lo d + Nat.count Nat.Prime lo = Nat.count Nat.Prime (lo + 2 ^ d) := by
  induction d generalizing lo with
  | zero =>
    simp only [pCountTree, pow_zero, Nat.count_succ]
    by_cases h : smallPrime lo = true
    · rw [if_pos h, if_pos ((smallPrime_iff (by omega)).mp h)]; omega
    · rw [if_neg h, if_neg (fun hp => h ((smallPrime_iff (by omega)).mpr hp))]; omega
  | succ k ih =>
    simp only [pCountTree]
    have h1 := ih lo (by rw [pow_succ] at hhi; omega)
    have h2 := ih (lo + 2 ^ k) (by rw [pow_succ] at hhi; omega)
    rw [show lo + 2 ^ (k + 1) = lo + 2 ^ k + 2 ^ k by rw [pow_succ]; omega]
    omega

private def pCountPrefix (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if lo < n && smallPrime lo then 1 else 0
  | d + 1, n =>
    if lo + 2 ^ d ≤ n then
      pCountTree lo d + pCountPrefix (lo + 2 ^ d) d n
    else
      pCountPrefix lo d n

private lemma pCountPrefix_eq (lo d n : ℕ) (hlo : lo ≤ n) (hhi : n ≤ lo + 2 ^ d) (hbd : n ≤ 1681) :
    pCountPrefix lo d n + Nat.count Nat.Prime lo = Nat.count Nat.Prime n := by
  induction d generalizing lo with
  | zero =>
    simp only [pCountPrefix, pow_zero] at *
    by_cases hlt : lo < n
    · have hne : n = lo + 1 := by omega
      subst hne
      simp only [hlt, decide_true, Bool.true_and, Nat.count_succ]
      by_cases h : smallPrime lo = true
      · rw [if_pos h, if_pos ((smallPrime_iff (by omega)).mp h)]; omega
      · rw [if_neg h, if_neg (fun hp => h ((smallPrime_iff (by omega)).mpr hp))]; omega
    · have heq : lo = n := by omega
      subst heq
      simp only [lt_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add]
  | succ k ih =>
    simp only [pCountPrefix]
    split_ifs with hmid
    · have h1 := pCountTree_eq lo k (by omega)
      have h2 := ih (lo + 2 ^ k) hmid (by rw [pow_succ] at hhi; omega)
      omega
    · exact ih lo hlo (by omega)

private def pCount (n : ℕ) : ℕ := pCountPrefix 0 11 n

private lemma pCount_eq {n : ℕ} (hn : n ≤ 1681) : pCount n = Nat.count Nat.Prime n := by
  have h := pCountPrefix_eq 0 11 n (Nat.zero_le n) (by omega) hn
  simp only [Nat.count_zero, add_zero] at h
  exact h

private lemma nth_prime_of_check {k p : ℕ} (hp : p < 1681)
    (hc : (smallPrime p && (pCount p == k)) = true) : Nat.nth Nat.Prime k = p := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hpr : p.Prime := (smallPrime_iff hp).mp hc.1
  have hcnt : Nat.count Nat.Prime p = k := by rw [← pCount_eq (by omega)]; exact hc.2
  rw [← hcnt]
  exact Nat.nth_count hpr

private def checkPair (kp : ℕ × ℕ) : Bool :=
  decide (kp.2 < 1681) && smallPrime kp.2 && (pCount kp.2 == kp.1)

private def pairs : List (ℕ × ℕ) :=
  [(0, 2), (3, 7), (4, 11), (5, 13), (6, 17), (7, 19), (8, 23), (9, 29), (10, 31), (11, 37), (12, 41), (13, 43), (14, 47), (15, 53), (16, 59), (17, 61), (18, 67), (20, 73), (21, 79), (22, 83), (24, 97), (26, 103), (27, 107), (28, 109), (30, 127), (32, 137), (33, 139), (34, 149), (35, 151), (36, 157), (39, 173), (40, 179), (42, 191), (44, 197), (45, 199), (48, 227), (50, 233), (51, 239), (52, 241), (54, 257), (55, 263), (56, 269), (60, 283), (63, 311), (64, 313), (65, 317), (66, 331), (68, 347), (70, 353), (72, 367), (75, 383), (77, 397), (78, 401), (80, 419), (84, 439), (85, 443), (88, 461), (90, 467), (91, 479), (96, 509), (98, 523), (99, 541), (102, 563), (104, 571), (105, 577), (108, 599), (112, 617), (117, 647), (119, 659), (120, 661), (126, 709), (128, 727), (130, 739), (135, 769), (136, 773), (140, 811), (143, 827), (144, 829), (150, 877), (153, 887), (154, 907), (160, 947), (165, 983), (168, 1009), (170, 1019), (176, 1051), (180, 1087), (187, 1123), (192, 1171), (195, 1193), (204, 1259), (208, 1289), (221, 1399), (224, 1427), (238, 1499), (255, 1619)]

private lemma pairs_ok : pairs.all checkPair = true := by decide

private lemma nth_eq_of_mem {k p : ℕ} (hmem : (k, p) ∈ pairs) : Nat.nth Nat.Prime k = p := by
  have hc := List.all_eq_true.mp pairs_ok (k, p) hmem
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact nth_prime_of_check hc.1.1 (Bool.and_eq_true_iff.mpr ⟨hc.1.2, hc.2⟩)

private def primeVal (k : ℕ) : ℕ :=
  match pairs.find? (fun x => x.1 == k) with
  | some (_, p) => p
  | none => 0

private lemma primeVal_eq {k : ℕ} (h : (pairs.find? (fun x => x.1 == k)).isSome = true) :
    Nat.nth Nat.Prime k = primeVal k := by
  unfold primeVal
  cases hf : pairs.find? (fun x => x.1 == k) with
  | none => rw [hf] at h; simp at h
  | some kp =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    rcases kp with ⟨k', p⟩
    dsimp only at hpred
    subst hpred
    exact nth_eq_of_mem hmem

private def checkRow (n : ℕ) : Bool :=
  (List.range n).all fun j =>
    (pairs.find? (fun x => x.1 == n * j + j)).isSome

private def rowSum (n : ℕ) : ℕ :=
  ((List.range n).map fun j => primeVal (n * j + j)).sum

private lemma a_eq_rowSum {n : ℕ} (hn : 1 ≤ n) (hc : checkRow n = true) :
    OMA.S_oeis_a319012.a n = rowSum n := by
  unfold OMA.S_oeis_a319012.a rowSum
  have hbij : ∑ i ∈ Finset.Icc 1 n, Nat.nth Nat.Prime (n * (i - 1) + i - 1) =
      ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (n * j + j) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      congr 1; omega
  rw [hbij]
  have hcongr : ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (n * j + j) =
      ∑ j ∈ Finset.range n, primeVal (n * j + j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ∈ List.range n := List.mem_range.mpr (Finset.mem_range.mp hj)
    exact primeVal_eq (List.all_eq_true.mp hc j hj')
  rw [hcongr]
  have hlist : ∀ m (f : ℕ → ℕ), ∑ j ∈ Finset.range m, f j = ((List.range m).map f).sum := by
    intro m f
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp
  exact hlist n _

private lemma not_sq_of_between {v r : ℕ} (h1 : r * r < v) (h2 : v < (r + 1) * (r + 1)) :
    ¬ IsSquare v := by
  rintro ⟨k, hk⟩
  have hlo : r < k := by nlinarith
  have hhi : k < r + 1 := by nlinarith
  omega

private def rowRoots : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (3, 6), (4, 9), (5, 14), (6, 20), (7, 26), (8, 33),
   (9, 41), (10, 49), (11, 58), (12, 67), (13, 77), (14, 87), (15, 98), (16, 109)]

private def checkAllRows : Bool :=
  rowRoots.all fun nr =>
    let n := nr.1
    let r := nr.2
    checkRow n &&
    if n == 2 || n == 3 then
      r * r == rowSum n
    else
      let s := rowSum n
      decide (r * r < s) && decide (s < (r + 1) * (r + 1))

private lemma checkAllRows_ok : checkAllRows = true := by decide

private lemma mem_rowRoots {n : ℕ} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    ∃ r, (n, r) ∈ rowRoots := by
  interval_cases n
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨33, by decide⟩
  · exact ⟨41, by decide⟩
  · exact ⟨49, by decide⟩
  · exact ⟨58, by decide⟩
  · exact ⟨67, by decide⟩
  · exact ⟨77, by decide⟩
  · exact ⟨87, by decide⟩
  · exact ⟨98, by decide⟩
  · exact ⟨109, by decide⟩

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n hn1 hn16
  obtain ⟨r, hmem⟩ := mem_rowRoots hn1 hn16
  have hc := List.all_eq_true.mp checkAllRows_ok (n, r) hmem
  dsimp only at hc
  simp only [Bool.and_eq_true] at hc
  rw [a_eq_rowSum hn1 hc.1]
  have h2 := hc.2
  by_cases h23 : n = 2 ∨ n = 3
  · have hcond : (n == 2 || n == 3) = true := by
      rcases h23 with rfl | rfl <;> decide
    rw [hcond] at h2
    simp only [↓reduceIte, beq_iff_eq] at h2
    exact ⟨fun _ => h23, fun _ => ⟨r, h2.symm⟩⟩
  · have hcond : (n == 2 || n == 3) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => h23 (Or.inl h), fun h => h23 (Or.inr h)⟩
    rw [hcond] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨fun hsq => (not_sq_of_between h2.1 h2.2 hsq).elim, fun h => (h23 h).elim⟩
