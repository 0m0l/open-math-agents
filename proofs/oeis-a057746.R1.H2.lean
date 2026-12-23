import OMAReductions.R_oeis_a057746_R1

-- Problem: oeis-a057746.R1.H2
-- Credit: @zebramaster

/-!
Finite verification of hypothesis `H2` of `oeis-a057746.R1`:
each of the nine even numbers `2, 292, 324, 356, 372, 612, 1074, 1202, 1842`
is positive, even, and not the sum of two twin even-lucky numbers (A045955/A045956).

We prove monotonicity and stabilization of `evenLuckyStage`, certify an `O(N)` list
sieve computing the first 271 survivors after 53 stages (where the stage-53 step size
is `278 > 271` and the 270th survivor is `1846 > 1844`), and verify by kernel
computation that none of the nine numbers is a sum of two twin even-lucky numbers.
-/

namespace OMAProof_oeis_a057746_R1_H2

open OMA.S_oeis_a057746

private lemma evenLuckyStage_strictMono : ∀ k : ℕ, StrictMono (evenLuckyStage k)
  | 0 => fun _ _ h => by dsimp [evenLuckyStage]; omega
  | k + 1 => fun i j hij => by
    dsimp [evenLuckyStage]
    apply evenLuckyStage_strictMono k
    have hdiv : i / (evenLuckyStage k (k + 1) - 1) ≤ j / (evenLuckyStage k (k + 1) - 1) :=
      Nat.div_le_div_right (Nat.le_of_lt hij)
    omega

private lemma evenLuckyStage_ge : ∀ k i : ℕ, 2 * i + 2 ≤ evenLuckyStage k i
  | 0, i => by dsimp [evenLuckyStage]; omega
  | k + 1, i => by
    dsimp [evenLuckyStage]
    have hle : i ≤ i + i / (evenLuckyStage k (k + 1) - 1) := Nat.le_add_right _ _
    have h := evenLuckyStage_ge k (i + i / (evenLuckyStage k (k + 1) - 1))
    omega

private lemma evenLuckyStage_step_le (k i : ℕ) :
    evenLuckyStage k i ≤ evenLuckyStage (k + 1) i := by
  dsimp [evenLuckyStage]
  exact (evenLuckyStage_strictMono k).monotone (Nat.le_add_right _ _)

private lemma evenLuckyStage_mono_k {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : ℕ) :
    evenLuckyStage k₁ i ≤ evenLuckyStage k₂ i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (evenLuckyStage_step_le _ i)

private lemma evenLuckyStage_diag_strictMono : StrictMono (fun n => evenLuckyStage n n) := by
  intro i j hij
  exact lt_of_lt_of_le (evenLuckyStage_strictMono i hij)
    (evenLuckyStage_mono_k (Nat.le_of_lt hij) j)

private lemma evenLuckyStage_next_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    evenLuckyStage k₁ (k₁ + 1) ≤ evenLuckyStage k₂ (k₂ + 1) :=
  le_trans ((evenLuckyStage_strictMono k₁).monotone (Nat.add_le_add_right h 1))
    (evenLuckyStage_mono_k h (k₂ + 1))

private lemma evenLuckyStage_step_eq {k i : ℕ} (hi : i + 1 < evenLuckyStage k (k + 1)) :
    evenLuckyStage (k + 1) i = evenLuckyStage k i := by
  dsimp [evenLuckyStage]
  have hge : 4 ≤ evenLuckyStage k (k + 1) := by
    have := evenLuckyStage_ge k (k + 1)
    omega
  have hdiv : i / (evenLuckyStage k (k + 1) - 1) = 0 :=
    Nat.div_eq_of_lt (by omega)
  rw [hdiv, Nat.add_zero]

private lemma evenLuckyStage_eq_of_le_k {k i : ℕ} (hik : i ≤ k) :
    evenLuckyStage k i = evenLuckyStage i i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases h : i = k + 1
    · subst h; rfl
    · have hik' : i ≤ k := by omega
      have hlt : i + 1 < evenLuckyStage k (k + 1) := by
        have := evenLuckyStage_ge k (k + 1)
        omega
      rw [evenLuckyStage_step_eq hlt, ih hik']

private lemma evenLuckyStage_eq_of_ge {k₀ k i : ℕ} (hk : k₀ ≤ k)
    (hi : i + 1 < evenLuckyStage k₀ (k₀ + 1)) :
    evenLuckyStage k i = evenLuckyStage k₀ i := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    have hlt : i + 1 < evenLuckyStage m (m + 1) :=
      lt_of_lt_of_le hi (evenLuckyStage_next_mono hm)
    rw [evenLuckyStage_step_eq hlt, ih]

private lemma evenLuckyStage_diag_eq {k₀ i : ℕ} (hi : i + 1 < evenLuckyStage k₀ (k₀ + 1)) :
    evenLuckyStage i i = evenLuckyStage k₀ i := by
  by_cases hik : i ≤ k₀
  · exact (evenLuckyStage_eq_of_le_k hik).symm
  · exact evenLuckyStage_eq_of_ge (by omega) hi

private def dropEveryAux (d : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, _ :: xs => dropEveryAux d d xs
  | r + 1, x :: xs => x :: dropEveryAux d r xs

private def dropIdx (d r i : ℕ) : ℕ :=
  if i < r then i else i + 1 + (i - r) / d

private lemma dropIdx_self {d : ℕ} (hd : 0 < d) (i : ℕ) :
    dropIdx d d i = i + i / d := by
  unfold dropIdx
  split_ifs with h
  · rw [Nat.div_eq_of_lt h, Nat.add_zero]
  · have h1 : d ≤ i := by omega
    have h2 : i = (i - d) + d := by omega
    have h3 : i / d = (i - d) / d + 1 := by
      conv_lhs => rw [h2]
      exact Nat.add_div_right (i - d) hd
    omega

private lemma dropEveryAux_getElem? (d : ℕ) (hd : 0 < d) :
    ∀ (xs : List ℕ) (r i : ℕ), (dropEveryAux d r xs)[i]? = xs[dropIdx d r i]?
  | [], _, _ => by simp [dropEveryAux]
  | _ :: xs, 0, i => by
    have h0 : dropIdx d 0 i = (i + i / d) + 1 := by
      unfold dropIdx
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      omega
    rw [dropEveryAux, dropEveryAux_getElem? d hd xs d i, dropIdx_self hd i, h0,
      List.getElem?_cons_succ]
  | x :: xs, r + 1, 0 => by
    simp [dropEveryAux, dropIdx]
  | x :: xs, r + 1, i + 1 => by
    have hsub : i + 1 - (r + 1) = i - r := by omega
    have hstep : dropIdx d (r + 1) (i + 1) = dropIdx d r i + 1 := by
      unfold dropIdx
      rw [hsub]
      split_ifs <;> omega
    rw [dropEveryAux, List.getElem?_cons_succ, hstep, List.getElem?_cons_succ]
    exact dropEveryAux_getElem? d hd xs r i

private lemma dropEveryAux_length_le (d : ℕ) :
    ∀ (r : ℕ) (xs : List ℕ), (dropEveryAux d r xs).length ≤ xs.length
  | _, [] => by simp [dropEveryAux]
  | 0, _ :: xs => by
    dsimp [dropEveryAux]
    exact le_trans (dropEveryAux_length_le d d xs) (Nat.le_succ _)
  | r + 1, _ :: xs => by
    dsimp [dropEveryAux]
    exact Nat.succ_le_succ (dropEveryAux_length_le d r xs)

private def initList : List ℕ := (List.range 923).map (fun i => 2 * i + 2)

private def sieveList : ℕ → List ℕ
  | 0 => initList
  | k + 1 =>
    let xs := sieveList k
    let d := xs.getD (k + 1) 0 - 1
    dropEveryAux d d xs

private lemma sieveList_length_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (sieveList k₂).length ≤ (sieveList k₁).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact le_trans (dropEveryAux_length_le _ _ _) ih

private lemma sieveList_sound (h53 : 270 < (sieveList 53).length) :
    ∀ k ≤ 53, ∀ i v, (sieveList k)[i]? = some v → v = evenLuckyStage k i := by
  intro k
  induction k with
  | zero =>
    intro _ i v hv
    dsimp [sieveList, initList] at hv
    rw [List.getElem?_map] at hv
    by_cases hi : i < 923
    · rw [List.getElem?_range hi] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      rw [← hv]
      rfl
    · rw [List.getElem?_eq_none (by simp; omega)] at hv
      simp at hv
  | succ k ih =>
    intro hk i v hv
    have hk53 : k ≤ 53 := by omega
    have hlen : k + 1 < (sieveList k).length := by
      have hanti := sieveList_length_anti hk53
      omega
    have hget : (sieveList k).getD (k + 1) 0 = evenLuckyStage k (k + 1) := by
      have hsome : (sieveList k)[k + 1]? = some ((sieveList k)[k + 1]'hlen) :=
        List.getElem?_eq_getElem hlen
      have heq := ih hk53 (k + 1) _ hsome
      rw [List.getD_eq_getElem?_getD, hsome]
      exact heq
    have hge4 : 4 ≤ evenLuckyStage k (k + 1) := by
      have := evenLuckyStage_ge k (k + 1)
      omega
    have hdpos : 0 < evenLuckyStage k (k + 1) - 1 := by omega
    dsimp only [sieveList] at hv
    rw [hget, dropEveryAux_getElem? _ hdpos, dropIdx_self hdpos] at hv
    exact ih hk53 _ v hv

private def targetList : List ℕ := [2, 292, 324, 356, 372, 612, 1074, 1202, 1842]

private def twinsOf (luck : List ℕ) : List ℕ :=
  luck.filter fun m =>
    luck.contains (m + 2) || (decide (2 ≤ m) && luck.contains (m - 2))

private def checkFrom (s53 : List ℕ) : Bool :=
  let luck := s53.take 270
  let twins := twinsOf luck
  decide (270 < s53.length) &&
  decide (s53[54]? = some 278) &&
  decide (s53[270]? = some 1846) &&
  targetList.all fun n =>
    twins.all fun p =>
      !(decide (p ≤ n) && twins.contains (n - p))

set_option maxRecDepth 8000 in
private lemma checkFrom_sieve53 : checkFrom (sieveList 53) = true := by
  decide

private lemma main_from_check (s53 : List ℕ)
    (hsound : ∀ i v, s53[i]? = some v → v = evenLuckyStage 53 i)
    (hchk : checkFrom s53 = true) :
    ∀ n ∈ targetList, n ≤ 1842 → ¬ IsTwinEvenLuckySum n := by
  dsimp [checkFrom] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hlen53 : 270 < s53.length := hchk.1.1.1
  have h54 : s53[54]? = some 278 := hchk.1.1.2
  have h270 : s53[270]? = some 1846 := hchk.1.2
  have hno : ∀ n ∈ targetList, ∀ p ∈ twinsOf (s53.take 270),
      ∀ q ∈ twinsOf (s53.take 270), p + q ≠ n := by
    have hall := List.all_eq_true.mp hchk.2
    intro n hn p hp q hq hpq
    have hpcheck := List.all_eq_true.mp (hall n hn) p hp
    have hle : p ≤ n := by omega
    have hsub : n - p = q := by omega
    simp only [hle, decide_true, Bool.true_and, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hpcheck
    exact hpcheck (hsub ▸ hq)
  have hstage53_54 : evenLuckyStage 53 54 = 278 :=
    (hsound 54 278 h54).symm
  have hstage270_270 : evenLuckyStage 270 270 = 1846 := by
    have hlt : 270 + 1 < evenLuckyStage 53 54 := by rw [hstage53_54]; omega
    rw [evenLuckyStage_diag_eq hlt]
    exact (hsound 270 1846 h270).symm
  have hmem_luck : ∀ {m : ℕ}, IsEvenLucky m → m ≤ 1844 → m ∈ s53.take 270 := by
    intro m hm hle
    rcases hm with ⟨k, rfl⟩
    have hk : k < 270 := by
      by_contra hge
      have h1 : 270 ≤ k := by omega
      have h2 : evenLuckyStage 270 270 ≤ evenLuckyStage k k :=
        evenLuckyStage_diag_strictMono.monotone h1
      rw [hstage270_270] at h2
      omega
    have hlt : k + 1 < evenLuckyStage 53 54 := by rw [hstage53_54]; omega
    rw [evenLuckyStage_diag_eq hlt]
    have hkl : k < s53.length := lt_trans hk hlen53
    have hsome : s53[k]? = some (s53[k]'hkl) := List.getElem?_eq_getElem hkl
    have heq : s53[k]'hkl = evenLuckyStage 53 k := hsound k _ hsome
    rw [← heq]
    have htake_len : k < (s53.take 270).length := by
      rw [List.length_take]
      omega
    have htake_get : (s53.take 270)[k]'htake_len = s53[k]'hkl := List.getElem_take
    rw [← htake_get]
    exact List.getElem_mem htake_len
  have hmem_twins : ∀ {m : ℕ}, IsTwinEvenLucky m → m ≤ 1842 → m ∈ twinsOf (s53.take 270) := by
    intro m hm hle
    rcases hm with ⟨hl, hnb⟩
    have hmem : m ∈ s53.take 270 := hmem_luck hl (by omega)
    dsimp [twinsOf]
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem]
    rcases hnb with hplus | ⟨h2, hminus⟩
    · exact Or.inl (hmem_luck hplus (by omega))
    · exact Or.inr ⟨h2, hmem_luck hminus (by omega)⟩
  intro n hn hle ⟨p, q, hp, hq, hpq⟩
  exact hno n hn p (hmem_twins hp (by omega)) q (hmem_twins hq (by omega)) hpq

private lemma not_isTwinEvenLuckySum_of_mem {n : ℕ} (hn : n ∈ targetList) (hle : n ≤ 1842) :
    ¬ IsTwinEvenLuckySum n := by
  have hlen : 270 < (sieveList 53).length := by
    have h := checkFrom_sieve53
    dsimp [checkFrom] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  exact main_from_check (sieveList 53) (sieveList_sound hlen 53 le_rfl) checkFrom_sieve53 n hn hle

end OMAProof_oeis_a057746_R1_H2

theorem OMA.solution : OMA.R_oeis_a057746_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
  · exact ⟨by decide, by decide,
      OMAProof_oeis_a057746_R1_H2.not_isTwinEvenLuckySum_of_mem (by decide) (by decide)⟩
