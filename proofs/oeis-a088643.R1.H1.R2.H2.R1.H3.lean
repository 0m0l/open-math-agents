import OMAReductions.R_oeis_a088643_R1_H1_R2_H2_R1

/-!
# Verification of greedy prime-sum pair contraction for m = 44, p = 83

Proves `OMA.R_oeis_a088643_R1_H1_R2_H2_R1.H3`.

1. The constraints `43 ≤ m ≤ 45`, `Even m`, `m < p < 2*m`, `p.Prime`, and maximality of `p`
   uniquely force `m = 44` and `p = 83` (since `83` is prime and `84, 85, 86, 87` are composite).
2. We define a fast computable trial-division primality test `isPrime90` proved equivalent to
   `Nat.Prime` on `n < 121`, together with a `List ℕ` greedy step `stepL` proved equivalent to
   the `Finset ℕ` step on duplicate-free lists bounded in `Icc 1 41` and `cur ≤ 44`.
3. Kernel `decide` verifies `(stepL^[40] (39, (List.range' 1 41).erase 39)).2 = []`, yielding
   `(step^[40] (39, (Icc 1 41).erase 39)).2 = ∅`.
-/

namespace OEISA088643H3

open Finset

private def isPrime90 (n : ℕ) : Bool :=
  n == 2 || n == 3 || n == 5 || n == 7 ||
  (decide (2 ≤ n) && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0)

private lemma isPrime90_iff {n : ℕ} (hn : n < 121) : isPrime90 n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrime90 at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | ⟨⟨⟨⟨hge, h2⟩, h3⟩, h5⟩, h7⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · by_contra hnp
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hle : n.minFac ≤ 10 := by
        by_contra hgt
        push Not at hgt
        nlinarith
      have hcases :
          n.minFac = 0 ∨ n.minFac = 1 ∨ n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨
          n.minFac = 5 ∨ n.minFac = 6 ∨ n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨
          n.minFac = 10 := by omega
      rcases hcases with h0 | h1 | h2' | h3' | h4 | h5' | h6 | h7' | h8 | h9 | h10
      · rw [h0] at hmp; norm_num at hmp
      · rw [h1] at hmp; norm_num at hmp
      · rw [h2'] at hdvd; exact h2 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · rw [h3'] at hdvd; exact h3 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · rw [h4] at hmp; norm_num at hmp
      · rw [h5'] at hdvd; exact h5 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · rw [h6] at hmp; norm_num at hmp
      · rw [h7'] at hdvd; exact h7 (Nat.dvd_iff_mod_eq_zero.mp hdvd)
      · rw [h8] at hmp; norm_num at hmp
      · rw [h9] at hmp; norm_num at hmp
      · rw [h10] at hmp; norm_num at hmp
  · intro hp
    unfold isPrime90
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    by_cases h2 : n = 2
    · left; left; left; left; exact h2
    by_cases h3 : n = 3
    · left; left; left; right; exact h3
    by_cases h5 : n = 5
    · left; left; right; exact h5
    by_cases h7 : n = 7
    · left; right; exact h7
    right
    refine ⟨⟨⟨⟨hp.two_le, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hmod
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · intro hmod
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · intro hmod
      rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · intro hmod
      rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private def expandF (C : Finset ℕ) : Finset ℕ :=
  C ∪ (C.filter (fun z => 39 ≤ z)).image (fun z => 83 - z)

private def stepF (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
  let choices := (expandF st.2).filter (fun y => (y + st.1).Prime)
  if h : choices.Nonempty then
    let y := choices.max' h
    (if 39 ≤ y then 83 - y else y, st.2.erase (min y (83 - y)))
  else st

private def expandL (L : List ℕ) : List ℕ :=
  L ++ (L.filter (fun z => decide (39 ≤ z))).map (fun z => 83 - z)

private def maxList : List ℕ → Option ℕ
  | [] => none
  | x :: xs =>
    match maxList xs with
    | none => some x
    | some m => some (max x m)

private def stepL (st : ℕ × List ℕ) : ℕ × List ℕ :=
  let choices := (expandL st.2).filter (fun y => isPrime90 (y + st.1))
  match maxList choices with
  | some y => (if 39 ≤ y then 83 - y else y, st.2.erase (min y (83 - y)))
  | none => st

private lemma maxList_eq_none {l : List ℕ} (h : maxList l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    unfold maxList at h
    cases hm : maxList xs with
    | none => simp [hm] at h
    | some m => simp [hm] at h

private lemma maxList_eq_some {l : List ℕ} {y : ℕ} (h : maxList l = some y) :
    y ∈ l ∧ ∀ z ∈ l, z ≤ y := by
  induction l generalizing y with
  | nil => simp [maxList] at h
  | cons x xs ih =>
    unfold maxList at h
    cases hm : maxList xs with
    | none =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      subst h
      have hxs : xs = [] := maxList_eq_none hm
      subst hxs
      simp
    | some m =>
      rw [hm] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hm_mem, hm_max⟩ := ih hm
      constructor
      · rcases le_total x m with hxm | hmx
        · rw [max_eq_right hxm]
          exact List.mem_cons_of_mem x hm_mem
        · rw [max_eq_left hmx]
          exact List.mem_cons_self
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzs
        · exact le_max_left z m
        · exact (hm_max z hzs).trans (le_max_right x m)

private lemma mem_erase_nodup {L : List ℕ} (hnd : L.Nodup) (a b : ℕ) :
    a ∈ L.erase b ↔ a ≠ b ∧ a ∈ L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    by_cases hxb : x = b
    · subst hxb
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro ha
        exact ⟨fun h => hx_not (h ▸ ha), Or.inr ha⟩
      · rintro ⟨hab, rfl | ha⟩
        · exact absurd rfl hab
        · exact ha
    · have hbeq : (x == b) = false := beq_false_of_ne hxb
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hxs_nd]
      constructor
      · rintro (rfl | ⟨hab, ha⟩)
        · exact ⟨hxb, Or.inl rfl⟩
        · exact ⟨hab, Or.inr ha⟩
      · rintro ⟨hab, rfl | ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hab, ha⟩

private lemma toFinset_erase_of_nodup {L : List ℕ} (hnd : L.Nodup) (k : ℕ) :
    (L.erase k).toFinset = L.toFinset.erase k := by
  ext a
  simp only [List.mem_toFinset, Finset.mem_erase, mem_erase_nodup hnd]

private lemma toFinset_expandL (L : List ℕ) :
    (expandL L).toFinset = expandF L.toFinset := by
  ext y
  simp only [expandL, expandF, List.mem_toFinset, List.mem_append, List.mem_map,
             List.mem_filter, decide_eq_true_eq, Finset.mem_union, Finset.mem_image,
             Finset.mem_filter]

private def Good (st : ℕ × List ℕ) : Prop :=
  st.1 ≤ 44 ∧ st.2.Nodup ∧ ∀ x ∈ st.2, 1 ≤ x ∧ x ≤ 41

private lemma stepL_good {st : ℕ × List ℕ} (hg : Good st) : Good (stepL st) := by
  obtain ⟨hcur, hnd, hbnd⟩ := hg
  unfold stepL
  dsimp only
  cases hm : maxList ((expandL st.2).filter (fun y => isPrime90 (y + st.1))) with
  | none => exact ⟨hcur, hnd, hbnd⟩
  | some y =>
    obtain ⟨hy_mem, _⟩ := maxList_eq_some hm
    simp only [List.mem_filter, expandL, List.mem_append, List.mem_map, decide_eq_true_eq] at hy_mem
    have hy_le : y ≤ 44 := by
      rcases hy_mem.1 with hyl | ⟨z, ⟨_, hzge⟩, rfl⟩
      · have := (hbnd y hyl).2; omega
      · omega
    dsimp only [Good]
    refine ⟨?_, hnd.erase _, fun x hx => hbnd x ((mem_erase_nodup hnd x _).mp hx).2⟩
    split_ifs <;> omega

private lemma stepF_eq_stepL {st : ℕ × List ℕ} (hg : Good st) :
    stepF (st.1, st.2.toFinset) = ((stepL st).1, (stepL st).2.toFinset) := by
  obtain ⟨hcur, hnd, hbnd⟩ := hg
  let choicesL := (expandL st.2).filter (fun y => isPrime90 (y + st.1))
  let choicesF := (expandF st.2.toFinset).filter (fun y => (y + st.1).Prime)
  have hchoices : choicesL.toFinset = choicesF := by
    ext y
    simp only [choicesL, choicesF, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
               ← toFinset_expandL]
    constructor
    · rintro ⟨hy, hp⟩
      refine ⟨hy, (isPrime90_iff ?_).mp hp⟩
      simp only [expandL, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with hyl | ⟨z, ⟨_, hzge⟩, rfl⟩
      · have := (hbnd y hyl).2; omega
      · omega
    · rintro ⟨hy, hp⟩
      refine ⟨hy, (isPrime90_iff ?_).mpr hp⟩
      simp only [expandL, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with hyl | ⟨z, ⟨_, hzge⟩, rfl⟩
      · have := (hbnd y hyl).2; omega
      · omega
  change (if h : choicesF.Nonempty then
      let y := choicesF.max' h
      (if 39 ≤ y then 83 - y else y, st.2.toFinset.erase (min y (83 - y)))
    else (st.1, st.2.toFinset)) =
    ((match maxList choicesL with
      | some y => (if 39 ≤ y then 83 - y else y, st.2.erase (min y (83 - y)))
      | none => st).1,
     (match maxList choicesL with
      | some y => (if 39 ≤ y then 83 - y else y, st.2.erase (min y (83 - y)))
      | none => st).2.toFinset)
  cases hm : maxList choicesL with
  | none =>
    have hnil : choicesL = [] := maxList_eq_none hm
    have hemp : ¬ choicesF.Nonempty := by
      rw [← hchoices, hnil]
      simp
    simp [hemp]
  | some y =>
    obtain ⟨hy_mem, hy_max⟩ := maxList_eq_some hm
    have hne : choicesF.Nonempty := by
      refine ⟨y, ?_⟩
      rw [← hchoices, List.mem_toFinset]
      exact hy_mem
    have hmax_eq : choicesF.max' hne = y := by
      rw [Finset.max'_eq_iff]
      refine ⟨by rw [← hchoices, List.mem_toFinset]; exact hy_mem, fun z hz => ?_⟩
      rw [← hchoices, List.mem_toFinset] at hz
      exact hy_max z hz
    simp only [hne, ↓reduceDIte, hmax_eq, toFinset_erase_of_nodup hnd]

private lemma iterate_stepF_eq_stepL (n : ℕ) {st : ℕ × List ℕ} (hg : Good st) :
    stepF^[n] (st.1, st.2.toFinset) = ((stepL^[n] st).1, (stepL^[n] st).2.toFinset) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hgn : Good (stepL^[n] st) := by
      clear ih
      induction n with
      | zero => exact hg
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact stepL_good ihk
    exact stepF_eq_stepL hgn

private def initL : List ℕ := (List.range' 1 41).erase 39

private lemma initL_good : Good (39, initL) := by
  refine ⟨by omega, ?_, ?_⟩
  · decide
  · intro x hx
    have h : ∀ z ∈ initL, 1 ≤ z ∧ z ≤ 41 := by decide
    exact h x hx

private lemma initL_toFinset : initL.toFinset = (Icc 1 41).erase 39 := by
  ext x
  have hnd : (List.range' 1 41).Nodup := by decide
  simp only [initL, List.mem_toFinset, Finset.mem_erase, Finset.mem_Icc,
             mem_erase_nodup hnd, List.mem_range'_1]
  omega

private def st5 : ℕ × List ℕ :=
  (38, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31, 32, 33, 34, 35])
private def st10 : ℕ × List ℕ :=
  (31, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 33, 34])
private def st15 : ℕ × List ℕ :=
  (26, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25])
private def st20 : ℕ × List ℕ :=
  (23, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24])
private def st25 : ℕ × List ℕ :=
  (20, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16])
private def st30 : ℕ × List ℕ :=
  (13, [1, 2, 3, 4, 5, 6, 7, 9, 10, 14])
private def st35 : ℕ × List ℕ :=
  (6, [1, 2, 3, 4, 7])

private lemma step5_1 : stepL^[5] (39, initL) = st5 := by decide
private lemma step5_2 : stepL^[5] st5 = st10 := by decide
private lemma step5_3 : stepL^[5] st10 = st15 := by decide
private lemma step5_4 : stepL^[5] st15 = st20 := by decide
private lemma step5_5 : stepL^[5] st20 = st25 := by decide
private lemma step5_6 : stepL^[5] st25 = st30 := by decide
private lemma step5_7 : stepL^[5] st30 = st35 := by decide
private lemma step5_8 : stepL^[5] st35 = (1, []) := by decide

private lemma stepL_40_empty : (stepL^[40] (39, initL)).2 = [] := by
  have h : stepL^[40] (39, initL) = (1, []) := by
    change stepL^[5 + (5 + (5 + (5 + (5 + (5 + (5 + 5))))))] (39, initL) = (1, [])
    simp only [Function.iterate_add_apply, step5_1, step5_2, step5_3, step5_4,
               step5_5, step5_6, step5_7, step5_8]
  rw [h]

end OEISA088643H3

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2_H2_R1.H3 := by
  intro m p hm43 hm45 _ heven _ hmp hpm hp hmax
  obtain ⟨k, hk⟩ := heven
  have hm44 : m = 44 := by omega
  subst hm44
  have h83 : 83 ≤ p := hmax 83 (by norm_num) (by omega)
  have hp83 : p = 83 := by
    have hcases : p = 83 ∨ p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
  subst hp83
  change (OEISA088643H3.stepF^[40] (39, (Finset.Icc 1 41).erase 39)).2 = ∅
  rw [← OEISA088643H3.initL_toFinset,
      OEISA088643H3.iterate_stepF_eq_stepL 40 OEISA088643H3.initL_good,
      OEISA088643H3.stepL_40_empty]
  rfl
