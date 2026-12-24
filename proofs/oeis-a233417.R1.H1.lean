import OMAReductions.R_oeis_a233417_R1

-- Step oeis-a233417.R1.H1: hypothesis H1 of reduction oeis-a233417.R1
-- Credit: @dicksonsam
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 100 → 0 < a n ∧ (5 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (q k * q (n - k) - 1).Prime)

namespace OeisA233417H1Proof

open OMA.S_oeis_a233417

private def addShifted (m : ℕ) (xs : List ℕ) : List ℕ :=
  List.zipWith (· + ·) xs (List.replicate m 0 ++ xs)

private def dpRow : ℕ → List ℕ
  | 0 => 1 :: List.replicate 100 0
  | m + 1 => addShifted (m + 1) (dpRow m)

private def qLit : List ℕ :=
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54,
   64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512,
   585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
   2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
   10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130,
   29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488,
   77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046,
   173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856,
   376256, 409174, 444793]

private def plusK : List ℕ :=
  [0, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 4, 6, 1,
   2, 5, 3, 4, 5, 3, 4, 13, 1, 2, 2, 2, 5, 3, 1, 2, 5, 5, 1, 2,
   1, 2, 5, 1, 2, 4, 3, 4, 1, 2, 10, 1, 2, 1, 2, 7, 1, 2, 2, 4,
   7, 7, 6, 14, 8, 7, 5, 7, 12, 5, 3, 4, 1, 2, 2, 13, 8, 3, 4, 4,
   1, 2, 3, 4, 16, 1, 2, 14, 7, 3, 1, 2, 26, 7, 5, 8, 8, 1, 2, 10, 23]

private def minusK : List ℕ :=
  [0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 1, 2, 1, 2, 4, 1, 2, 2,
   1, 2, 3, 4, 1, 2, 5, 9, 1, 2, 3, 4, 4, 1, 2, 5, 5, 11, 6, 1,
   2, 5, 1, 2, 1, 2, 4, 3, 4, 1, 2, 4, 17, 7, 1, 2, 2, 7, 5, 1,
   2, 2, 3, 4, 3, 4, 1, 2, 4, 5, 8, 7, 5, 5, 3, 4, 3, 4, 5, 5,
   1, 2, 4, 1, 2, 7, 8, 1, 2, 2, 7, 7, 9, 12, 8, 23, 7, 8, 7, 8, 5]

private theorem dpRow_length (m : ℕ) : (dpRow m).length = 101 := by
  induction m with
  | zero => simp [dpRow]
  | succ m ih =>
    simp [dpRow, addShifted, ih]

private theorem addShifted_getD (m : ℕ) (xs : List ℕ) (s : ℕ) (hs : s < xs.length) :
    (addShifted m xs).getD s 0 =
      xs.getD s 0 + (if m ≤ s then xs.getD (s - m) 0 else 0) := by
  have hlen : (addShifted m xs).length = xs.length := by
    simp [addShifted]
  have hs1 : s < (addShifted m xs).length := hlen.symm ▸ hs
  rw [List.getD_eq_getElem _ _ hs1, List.getD_eq_getElem _ _ hs]
  simp only [addShifted, List.getElem_zipWith]
  by_cases hle : m ≤ s
  · rw [if_pos hle]
    have hsm : s - m < xs.length := by omega
    rw [List.getD_eq_getElem _ _ hsm]
    have hnot : ¬ s < (List.replicate m 0).length := by simp; omega
    rw [List.getElem_append_right (by simp; omega)]
    simp
  · rw [if_neg hle]
    rw [List.getElem_append_left (by simp; omega)]
    simp

private def subsetSums (m s : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter (fun t => t.sum id = s)

private theorem card_subsetSums_zero {s : ℕ} (hs : s ≤ 100) :
    (subsetSums 0 s).card = (dpRow 0).getD s 0 := by
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  cases s with
  | zero =>
    have hf : ({∅} : Finset (Finset ℕ)).filter (fun t => t.sum id = 0) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      simp
    unfold subsetSums dpRow
    rw [hIcc, Finset.powerset_empty, hf]
    rfl
  | succ s =>
    have hs100 : s < 100 := by omega
    have hfilt : ({∅} : Finset (Finset ℕ)).filter (fun t => t.sum id = s + 1) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      simp
    have hlhs : (subsetSums 0 (s + 1)).card = 0 := by
      simp only [subsetSums, hIcc, Finset.powerset_empty, hfilt, Finset.card_empty]
    rw [hlhs]
    change 0 = (List.replicate 100 0).getD s 0
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

private theorem card_subsetSums_succ (m s : ℕ) :
    (subsetSums (m + 1) s).card =
      (subsetSums m s).card + if m + 1 ≤ s then (subsetSums m (s - (m + 1))).card else 0 := by
  have hdisj : Disjoint ((subsetSums (m + 1) s).filter (fun t => m + 1 ∈ t))
      ((subsetSums (m + 1) s).filter (fun t => m + 1 ∉ t)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : (subsetSums (m + 1) s).filter (fun t => m + 1 ∈ t) ∪
      (subsetSums (m + 1) s).filter (fun t => m + 1 ∉ t) = subsetSums (m + 1) s := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : ((subsetSums (m + 1) s).filter (fun t => m + 1 ∈ t)).card +
      ((subsetSums (m + 1) s).filter (fun t => m + 1 ∉ t)).card = (subsetSums (m + 1) s).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hwithout : (subsetSums (m + 1) s).filter (fun t => m + 1 ∉ t) = subsetSums m s := by
    ext t
    simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hsub, hsum⟩, hnot⟩
      refine ⟨fun x hx => ?_, hsum⟩
      have hx' := hsub hx
      have hne : x ≠ m + 1 := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hsub, hsum⟩
      refine ⟨⟨fun x hx => ?_, hsum⟩, fun hmem => ?_⟩
      · have hx' := hsub hx
        omega
      · have hm' := hsub hmem
        omega
  have hwith :
      ((subsetSums (m + 1) s).filter (fun t => m + 1 ∈ t)).card =
        if m + 1 ≤ s then (subsetSums m (s - (m + 1))).card else 0 := by
    split_ifs with hle
    · refine Finset.card_bij (fun t _ => t.erase (m + 1)) ?_ ?_ ?_
      · intro t ht
        simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at ht ⊢
        rcases ht with ⟨⟨hsub, hsum⟩, hmem⟩
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases Finset.mem_erase.mp hx with ⟨hne, hxt⟩
          have hx' := hsub hxt
          omega
        · have hadd := Finset.add_sum_erase t id hmem
          simp only [id_eq] at hadd hsum ⊢
          omega
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : m + 1 ∈ t₁ := (Finset.mem_filter.mp ht₁).2
        have h2 : m + 1 ∈ t₂ := (Finset.mem_filter.mp ht₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro u hu
        simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc] at hu
        rcases hu with ⟨hsub, hsum⟩
        have hnot : m + 1 ∉ u := fun hmem => by
          have hm' := hsub hmem
          omega
        refine ⟨insert (m + 1) u, ?_, Finset.erase_insert hnot⟩
        simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_Icc, Finset.mem_insert]
        refine ⟨⟨fun x hx => ?_, ?_⟩, Or.inl trivial⟩
        · rcases hx with rfl | hxu
          · omega
          · have hx' := hsub hxu
            omega
        · rw [Finset.sum_insert hnot, id_eq, hsum]
          omega
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      intro t ht hmem
      have hsum : t.sum id = s := (Finset.mem_filter.mp ht).2
      have hle' : m + 1 ≤ t.sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
      omega
  rw [hwithout, hwith] at hsplit
  omega

private theorem card_subsetSums_eq_dpRow (m : ℕ) :
    ∀ s ≤ 100, (subsetSums m s).card = (dpRow m).getD s 0 := by
  induction m with
  | zero =>
    intro s hs
    exact card_subsetSums_zero hs
  | succ m ih =>
    intro s hs
    rw [card_subsetSums_succ, dpRow,
      addShifted_getD (m + 1) (dpRow m) s (by rw [dpRow_length]; omega), ih s hs]
    split_ifs with hle
    · rw [ih (s - (m + 1)) (by omega)]
    · rfl

private theorem q_eq_subsetSums {n : ℕ} (hn : n ≤ 100) :
    q n = (subsetSums 100 n).card := by
  unfold q
  refine Finset.card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc, Multiset.mem_toFinset]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hpos : 0 < x := p.parts_pos hx
      have hle : x ≤ p.parts.sum := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      omega
    · change (p.parts.toFinset.val.map id).sum = n
      rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd, p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq
    have hnd₁ : p₁.parts.Nodup := (Finset.mem_filter.mp hp₁).2
    have hnd₂ : p₂.parts.Nodup := (Finset.mem_filter.mp hp₂).2
    have hval := congrArg Finset.val heq
    simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd₁,
      Multiset.dedup_eq_self.mpr hnd₂] at hval
    exact Nat.Partition.ext hval
  · intro t ht
    simp only [subsetSums, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_Icc] at ht
    rcases ht with ⟨hsub, hsum⟩
    let p : Nat.Partition n :=
      { parts := t.val
        parts_pos := fun {i} hi => by
          have hi' := hsub hi
          omega
        parts_sum := by
          simpa using hsum }
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.nodup⟩, ?_⟩
    ext x
    simp [p]

private theorem dpRow_100_eq : dpRow 100 = qLit := by
  decide +kernel

private theorem q_eq_qLit {n : ℕ} (hn : n ≤ 100) : q n = qLit.getD n 0 := by
  rw [q_eq_subsetSums hn, card_subsetSums_eq_dpRow 100 n hn, dpRow_100_eq]

private def checkWheel (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (p < d * d)
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d == 0 || p % (d + 2) == 0 then false
    else checkWheel p fuel (d + 6)

private def isPrimeFast (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 then true
  else if p % 2 == 0 || p % 3 == 0 then false
  else checkWheel p 420 5

private theorem checkWheel_sound (p : ℕ) :
    ∀ fuel d : ℕ, checkWheel p fuel d = true → d % 6 = 5 →
      ∀ m : ℕ, d ≤ m → (m % 6 = 1 ∨ m % 6 = 5) → m * m ≤ p → ¬ m ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d h _ m hdm _ hsq
    simp only [checkWheel, decide_eq_true_eq] at h
    have hle : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ fuel ih =>
    intro d h hd6 m hdm hm6 hsq
    unfold checkWheel at h
    by_cases hgt : p < d * d
    · have hle : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hdiv : (p % d == 0 || p % (d + 2) == 0) = true
      · simp [hgt, hdiv] at h
      · simp only [hgt, hdiv, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv
        by_cases hmd : m = d
        · subst hmd
          exact fun hdv => hdiv.1 (Nat.mod_eq_zero_of_dvd hdv)
        · by_cases hmd2 : m = d + 2
          · subst hmd2
            exact fun hdv => hdiv.2 (Nat.mod_eq_zero_of_dvd hdv)
          · have hm6' : d + 6 ≤ m := by omega
            exact ih (d + 6) h (by omega) m hm6' hm6 hsq

private theorem isPrimeFast_sound {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  unfold isPrimeFast at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · by_cases h23 : (p == 2 || p == 3) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h23
      rcases h23 with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    · by_cases hdiv23 : (p % 2 == 0 || p % 3 == 0) = true
      · simp [hlt, h23, hdiv23] at h
      · simp only [hlt, h23, hdiv23, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv23
        have hp1 : p ≠ 1 := by omega
        by_contra hnp
        set m := p.minFac
        have hm_prime : m.Prime := Nat.minFac_prime hp1
        have hm_dvd : m ∣ p := Nat.minFac_dvd p
        have hm_sq : m * m ≤ p := by
          have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
          simpa [sq] using hsq
        have hm2 : m ≠ 2 := by
          intro h2
          rw [h2] at hm_dvd
          exact hdiv23.1 (Nat.mod_eq_zero_of_dvd hm_dvd)
        have hm3 : m ≠ 3 := by
          intro h3
          rw [h3] at hm_dvd
          exact hdiv23.2 (Nat.mod_eq_zero_of_dvd hm_dvd)
        have hm5 : 5 ≤ m := by
          have hmge2 := hm_prime.two_le
          have hm4 : m ≠ 4 := by
            intro h4
            rw [h4] at hm_prime
            exact (by decide : ¬ Nat.Prime 4) hm_prime
          omega
        have hm_ndvd2 : ¬ 2 ∣ m := fun hd =>
          hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hm_prime).mp hd).symm
        have hm_ndvd3 : ¬ 3 ∣ m := fun hd =>
          hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hm_prime).mp hd).symm
        have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
          have h2 : m % 2 ≠ 0 := fun h0 => hm_ndvd2 (Nat.dvd_of_mod_eq_zero h0)
          have h3 : m % 3 ≠ 0 := fun h0 => hm_ndvd3 (Nat.dvd_of_mod_eq_zero h0)
          omega
        exact checkWheel_sound p 420 5 h rfl m hm5 hm6 hm_sq hm_dvd

private def checkPlus (n : ℕ) : Bool :=
  let k := plusK.getD n 0
  decide (1 ≤ k ∧ k ≤ n / 2) &&
    isPrimeFast (qLit.getD k 0 * qLit.getD (n - k) 0 + 1)

private def checkMinus (n : ℕ) : Bool :=
  let k := minusK.getD n 0
  decide (0 < k ∧ k < n) &&
    isPrimeFast (qLit.getD k 0 * qLit.getD (n - k) 0 - 1)

private def checkRange : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if 1 < n + 1 then checkPlus (n + 1) else true) &&
    (if 5 < n + 1 then checkMinus (n + 1) else true) &&
    checkRange n

private theorem checkRange_sound :
    ∀ N n : ℕ, checkRange N = true → n ≤ N →
      (1 < n → checkPlus n = true) ∧ (5 < n → checkMinus n = true) := by
  intro N
  induction N with
  | zero =>
    intro n _ hn
    omega
  | succ N ih =>
    intro n h hn
    simp only [checkRange, Bool.and_eq_true] at h
    rcases h with ⟨⟨hp, hm⟩, hr⟩
    by_cases hne : n = N + 1
    · subst hne
      constructor
      · intro h1
        simpa [h1] using hp
      · intro h5
        simpa [h5] using hm
    · exact ih n hr (by omega)

set_option maxHeartbeats 0 in
private theorem checkRange_100 : checkRange 100 = true := by
  decide +kernel

end OeisA233417H1Proof

theorem OMA.solution : OMA.R_oeis_a233417_R1.H1 := by
  intro n h1 h100
  have hchk := OeisA233417H1Proof.checkRange_sound 100 n OeisA233417H1Proof.checkRange_100 h100
  constructor
  · have hp := hchk.1 h1
    simp only [OeisA233417H1Proof.checkPlus, Bool.and_eq_true, decide_eq_true_eq] at hp
    set k := OeisA233417H1Proof.plusK.getD n 0
    have hprime := OeisA233417H1Proof.isPrimeFast_sound hp.2
    rw [← OeisA233417H1Proof.q_eq_qLit (by omega : k ≤ 100),
      ← OeisA233417H1Proof.q_eq_qLit (by omega : n - k ≤ 100)] at hprime
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1, hprime⟩⟩
  · intro h5
    have hm := hchk.2 h5
    simp only [OeisA233417H1Proof.checkMinus, Bool.and_eq_true, decide_eq_true_eq] at hm
    set k := OeisA233417H1Proof.minusK.getD n 0
    have hprime := OeisA233417H1Proof.isPrimeFast_sound hm.2
    rw [← OeisA233417H1Proof.q_eq_qLit (by omega : k ≤ 100),
      ← OeisA233417H1Proof.q_eq_qLit (by omega : n - k ≤ 100)] at hprime
    exact ⟨k, hm.1.1, hm.1.2, hprime⟩
