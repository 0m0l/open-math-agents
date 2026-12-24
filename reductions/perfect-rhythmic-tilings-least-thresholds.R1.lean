import OMAStatements.S_perfect_rhythmic_tilings_least_thresholds

-- Reduction perfect-rhythmic-tilings-least-thresholds.R1 (Problem 8.1 of Grochowski, Grytczuk and Przybylo,
-- Perfect rhythmic tilings, arXiv 2612.27446: is n0(3) = 7 and n0(4) = 15?)
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here, with no gaps:
-- * no perfect rhythmic tiling of 1..18 by triplets (order 6), by an exhaustive search on bit masks
--   (search_complete: the least uncovered point is the first term of its progression, so a search
--   that always extends at the least uncovered point finds every tiling; the search is run by the kernel);
-- * explicit tilings, found by computer and checked by the kernel, for triplets of every order 7..42
--   and quadruplets of every order 15..25 (tiling_of_check turns bit-mask checks into a tiling).
-- Open steps:
-- H1: triplet tilings for every order n >= 43;
-- H2: quadruplet tilings for every order n >= 26;
-- H3: no quadruplet tiling of 1..56 (order 14). Our exhaustive search (same method as for order 6) finds
--     none after about 1.1 million search nodes, which is too long for one kernel check in this file.

namespace OMA.R_perfect_rhythmic_tilings_least_thresholds_R1
open OMA.S_perfect_rhythmic_tilings_least_thresholds

/-- Triplets: every order n >= 43 has a perfect rhythmic tiling (orders 7 to 42 are proved below). -/
def H1 : Prop := ∀ n : ℕ, 43 ≤ n → HasPerfectRhythmicTiling 3 n

/-- Quadruplets: every order n >= 26 has a perfect rhythmic tiling (orders 15 to 25 are proved below). -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → HasPerfectRhythmicTiling 4 n

/-- Quadruplets: the interval 1..56 has no perfect rhythmic tiling (order 14). -/
def H3 : Prop := ¬ HasPerfectRhythmicTiling 4 14

theorem mem_prog {k a d x : ℕ} : x ∈ progression k a d ↔ ∃ j < k, a + j * d = x := by
  simp [progression]

/-- bits of a fold that ors in powers of two -/
theorem testBit_foldl (l : List ℕ) (g : ℕ → ℕ) (acc x : ℕ) :
    (l.foldl (fun s j => s ||| 2 ^ g j) acc).testBit x = true ↔ acc.testBit x = true ∨ ∃ j ∈ l, g j = x := by
  induction l generalizing acc with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    tauto

theorem testBit_ap (k a d x : ℕ) :
    ((List.range k).foldl (fun s j => s ||| 2 ^ (a + j * d)) 0).testBit x = true ↔
      x ∈ progression k a d := by
  rw [testBit_foldl _ (fun j => a + j * d)]
  simp [mem_prog]

/-- Completeness of the search: if a tiling exists, the search from any state that is a union of
some tiles, with all points below `p` covered, succeeds. -/
theorem search_complete (k n : ℕ) (hk : 2 ≤ k) (G : ℕ → ℕ → ℕ → ℕ → Bool)
    (hGs : ∀ f p c u, G (f + 1) p c u =
      if k * n < p then true
      else if c.testBit p then G f (p + 1) c u
      else (List.range' 1 (k * n)).any (fun e => !(u.testBit e) && decide (p + (k - 1) * e ≤ k * n) &&
        (c &&& (List.range k).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0 == 0) &&
        G f (p + 1) (c ||| (List.range k).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0) (u ||| 2 ^ e)))
    (a d : Fin n → ℕ) (hpos : ∀ i, 0 < d i) (hinj : Function.Injective d)
    (hdisj : Pairwise fun i j => Disjoint (progression k (a i) (d i)) (progression k (a j) (d j)))
    (hcov : Finset.univ.biUnion (fun i => progression k (a i) (d i)) = Finset.Icc 1 (k * n)) :
    ∀ f p c u (I : Finset (Fin n)),
      (∀ x, c.testBit x = true ↔ ∃ i ∈ I, x ∈ progression k (a i) (d i)) →
      (∀ e, u.testBit e = true ↔ ∃ i ∈ I, d i = e) →
      (∀ x, 1 ≤ x → x < p → ∃ i ∈ I, x ∈ progression k (a i) (d i)) →
      1 ≤ p → p ≤ k * n + 1 → k * n + 2 ≤ f + p → G f p c u = true := by
  have memIcc : ∀ i x, x ∈ progression k (a i) (d i) → 1 ≤ x ∧ x ≤ k * n := by
    intro i x hx
    have : x ∈ Finset.univ.biUnion (fun i => progression k (a i) (d i)) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    rw [hcov] at this
    exact Finset.mem_Icc.mp this
  intro f
  induction f with
  | zero => intro p c u I _ _ _ _ hp2 hf; omega
  | succ f ih =>
    intro p c u I hc hu hp hp1 hp2 hf
    rw [hGs]
    by_cases hN : k * n < p
    · simp [hN]
    simp only [hN, if_false]
    by_cases hcp : c.testBit p = true
    · simp only [hcp, if_true]
      apply ih (p + 1) c u I hc hu _ (by omega) (by omega) (by omega)
      intro x hx1 hx2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with h | h
      · exact hp x hx1 h
      · subst h; exact (hc x).mp hcp
    simp only [hcp, Bool.false_eq_true, if_false]
    -- p is covered by some tile j outside I
    have hpI : p ∈ Finset.Icc 1 (k * n) := Finset.mem_Icc.mpr ⟨hp1, by omega⟩
    rw [← hcov] at hpI
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hpI
    have hjI : j ∉ I := by
      intro hjI; exact hcp ((hc p).mpr ⟨j, hjI, hj⟩)
    -- the first term of tile j is p
    have haj : a j ∈ progression k (a j) (d j) := mem_prog.mpr ⟨0, by omega, by simp⟩
    have hap : a j = p := by
      obtain ⟨t, ht, hpt⟩ := mem_prog.mp hj
      have h1 : a j ≤ p := by rw [← hpt]; omega
      by_contra hne
      have hlt : a j < p := lt_of_le_of_ne h1 hne
      obtain ⟨i, hiI, hi⟩ := hp (a j) (memIcc j _ haj).1 hlt
      have hij : i ≠ j := fun h => hjI (h ▸ hiI)
      exact Finset.disjoint_left.mp (hdisj hij) hi haj
    have hlast : a j + (k - 1) * d j ∈ progression k (a j) (d j) :=
      mem_prog.mpr ⟨k - 1, by omega, rfl⟩
    have hlastN := (memIcc j _ hlast).2
    rw [List.any_eq_true]
    refine ⟨d j, ?_, ?_⟩
    · rw [List.mem_range'_1]
      have := hpos j
      constructor
      · omega
      · have : d j ≤ (k - 1) * d j := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hu' : u.testBit (d j) = false := by
      by_contra h
      simp only [Bool.not_eq_false] at h
      obtain ⟨i, hiI, hi⟩ := (hu _).mp h
      exact hjI (hinj hi ▸ hiI)
    have hA : ∀ x, ((List.range k).foldl (fun s t => s ||| 2 ^ (p + t * d j)) 0).testBit x = true ↔
        x ∈ progression k (a j) (d j) := by
      intro x; rw [testBit_ap, hap]
    have hand : (c &&& (List.range k).foldl (fun s t => s ||| 2 ^ (p + t * d j)) 0) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro x
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_contra h
      simp only [Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h
      obtain ⟨i, hiI, hi⟩ := (hc x).mp h.1
      have hij : i ≠ j := fun e => hjI (e ▸ hiI)
      exact Finset.disjoint_left.mp (hdisj hij) hi ((hA x).mp h.2)
    simp only [hu', Bool.not_false, Bool.true_and, hand, beq_self_eq_true, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [← hap]; exact hlastN, ?_⟩
    apply ih (p + 1) _ _ (insert j I) _ _ _ (by omega) (by omega) (by omega)
    · intro x
      rw [Nat.testBit_or, Bool.or_eq_true, hc, hA]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩
        · exact ⟨j, Finset.mem_insert_self _ _, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
    · intro e
      rw [Nat.testBit_or, Bool.or_eq_true, hu, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩
        · exact ⟨j, Finset.mem_insert_self _ _, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
    · intro x hx1 hx2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx2 with h | h
      · obtain ⟨i, hi, hx⟩ := hp x hx1 h
        exact ⟨i, Finset.mem_insert_of_mem hi, hx⟩
      · subst h
        exact ⟨j, Finset.mem_insert_self _ _, hj⟩

/-- No tiling if the search fails. -/
theorem no_tiling_of_search (k n : ℕ) (hk : 2 ≤ k) (G : ℕ → ℕ → ℕ → ℕ → Bool)
    (hGs : ∀ f p c u, G (f + 1) p c u =
      if k * n < p then true
      else if c.testBit p then G f (p + 1) c u
      else (List.range' 1 (k * n)).any (fun e => !(u.testBit e) && decide (p + (k - 1) * e ≤ k * n) &&
        (c &&& (List.range k).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0 == 0) &&
        G f (p + 1) (c ||| (List.range k).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0) (u ||| 2 ^ e)))
    (hfalse : G (k * n + 1) 1 0 0 = false) : ¬ HasPerfectRhythmicTiling k n := by
  rintro ⟨a, d, hpos, hinj, hdisj, hcov⟩
  have := search_complete k n hk G hGs a d hpos hinj hdisj hcov (k * n + 1) 1 0 0 ∅
    (by simp) (by simp) (by intro x h1 h2; omega) le_rfl (by omega) (by omega)
  rw [hfalse] at this
  exact Bool.false_ne_true this

theorem no_triplets_6 : ¬ HasPerfectRhythmicTiling 3 6 :=
  no_tiling_of_search 3 6 (by decide)
    (fun f => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false)
      (fun _ ih p c u =>
        if 3 * 6 < p then true
        else if c.testBit p then ih (p + 1) c u
        else (List.range' 1 (3 * 6)).any (fun e => !(u.testBit e) && decide (p + (3 - 1) * e ≤ 3 * 6) &&
          (c &&& (List.range 3).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0 == 0) &&
          ih (p + 1) (c ||| (List.range 3).foldl (fun s j => s ||| 2 ^ (p + j * e)) 0) (u ||| 2 ^ e))) f)
    (fun _ _ _ _ => rfl) (by decide +kernel)


/-- A tiling from finitely many bit-mask checks. -/
theorem tiling_of_check (k n : ℕ) (hk : 1 ≤ k) (a d : Fin n → ℕ) (h1 : ∀ i, 0 < d i)
    (h2 : ∀ i j, d i = d j → i = j)
    (h3 : ∀ i j, i ≠ j → ((List.range k).foldl (fun s t => s ||| 2 ^ (a i + t * d i)) 0 &&&
      (List.range k).foldl (fun s t => s ||| 2 ^ (a j + t * d j)) 0) = 0)
    (h4 : ∀ i, 1 ≤ a i ∧ a i + (k - 1) * d i ≤ k * n)
    (h5 : ∀ x ∈ Finset.Icc 1 (k * n), ∃ i, ((List.range k).foldl (fun s t => s ||| 2 ^ (a i + t * d i)) 0).testBit x = true) :
    HasPerfectRhythmicTiling k n := by
  refine ⟨a, d, h1, fun i j h => h2 i j h, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have := congrArg (fun m => m.testBit x) (h3 i j hij)
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    rw [(testBit_ap k (a i) (d i) x).mpr hxi, (testBit_ap k (a j) (d j) x).mpr hxj] at this
    exact Bool.false_ne_true this.symm
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨t, ht, rfl⟩ := mem_prog.mp hx
      have := h4 i
      have : t * d i ≤ (k - 1) * d i := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro hx
      obtain ⟨i, hi⟩ := h5 x (Finset.mem_Icc.mpr hx)
      exact ⟨i, (testBit_ap k (a i) (d i) x).mp hi⟩

theorem tiling_3_7 : HasPerfectRhythmicTiling 3 7 :=
  tiling_of_check 3 7 (by decide) (fun i => [1, 2, 4, 6, 9, 12, 13].getD i.val 0) (fun i => [2, 9, 6, 1, 5, 3, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_8 : HasPerfectRhythmicTiling 3 8 :=
  tiling_of_check 3 8 (by decide) (fun i => [1, 4, 5, 6, 8, 9, 11, 18].getD i.val 0) (fun i => [1, 3, 8, 9, 4, 5, 6, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_9 : HasPerfectRhythmicTiling 3 9 :=
  tiling_of_check 3 9 (by decide) (fun i => [1, 4, 5, 6, 7, 9, 10, 11, 20].getD i.val 0) (fun i => [1, 4, 8, 9, 10, 5, 6, 7, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_10 : HasPerfectRhythmicTiling 3 10 :=
  tiling_of_check 3 10 (by decide) (fun i => [1, 4, 5, 7, 9, 10, 11, 12, 19, 22].getD i.val 0) (fun i => [1, 2, 9, 10, 6, 3, 7, 8, 5, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_11 : HasPerfectRhythmicTiling 3 11 :=
  tiling_of_check 3 11 (by decide) (fun i => [1, 4, 5, 7, 10, 11, 12, 14, 16, 17, 24].getD i.val 0) (fun i => [1, 2, 4, 11, 5, 10, 7, 9, 6, 8, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_12 : HasPerfectRhythmicTiling 3 12 :=
  tiling_of_check 3 12 (by decide) (fun i => [1, 4, 5, 7, 9, 11, 12, 14, 16, 18, 19, 26].getD i.val 0) (fun i => [1, 2, 5, 14, 4, 11, 8, 10, 7, 9, 6, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_13 : HasPerfectRhythmicTiling 3 13 :=
  tiling_of_check 3 13 (by decide) (fun i => [1, 4, 5, 7, 10, 11, 12, 14, 15, 16, 18, 19, 29].getD i.val 0) (fun i => [1, 2, 4, 13, 14, 10, 5, 11, 12, 7, 8, 9, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_14 : HasPerfectRhythmicTiling 3 14 :=
  tiling_of_check 3 14 (by decide) (fun i => [1, 4, 5, 7, 9, 11, 12, 13, 14, 17, 18, 22, 29, 30].getD i.val 0) (fun i => [1, 2, 5, 16, 11, 13, 14, 3, 7, 8, 9, 10, 6, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_15 : HasPerfectRhythmicTiling 3 15 :=
  tiling_of_check 3 15 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 21, 28, 29, 35].getD i.val 0) (fun i => [9, 12, 21, 14, 10, 17, 15, 4, 2, 13, 11, 6, 8, 5, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_16 : HasPerfectRhythmicTiling 3 16 :=
  tiling_of_check 3 16 (by decide) (fun i => [1, 2, 4, 6, 7, 8, 10, 11, 12, 13, 17, 20, 23, 28, 33, 38].getD i.val 0) (fun i => [2, 23, 5, 9, 20, 14, 8, 10, 17, 3, 13, 12, 11, 7, 4, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_17 : HasPerfectRhythmicTiling 3 17 :=
  tiling_of_check 3 17 (by decide) (fun i => [1, 2, 3, 4, 5, 8, 11, 12, 14, 15, 19, 20, 23, 25, 26, 28, 29].getD i.val 0) (fun i => [21, 4, 18, 20, 2, 5, 19, 15, 17, 1, 16, 13, 9, 11, 12, 6, 8].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_18 : HasPerfectRhythmicTiling 3 18 :=
  tiling_of_check 3 18 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 18, 22, 31, 32, 41, 49].getD i.val 0) (fun i => [22, 26, 9, 15, 4, 18, 13, 19, 20, 14, 12, 1, 17, 7, 6, 8, 3, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_19 : HasPerfectRhythmicTiling 3 19 :=
  tiling_of_check 3 19 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 21, 24, 27, 31, 32, 37, 45, 50].getD i.val 0) (fun i => [9, 7, 20, 26, 6, 19, 13, 14, 3, 21, 12, 18, 11, 1, 10, 8, 5, 4, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_20 : HasPerfectRhythmicTiling 3 20 :=
  tiling_of_check 3 20 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 20, 21, 23, 24, 26, 30, 40, 43, 55].getD i.val 0) (fun i => [24, 25, 13, 5, 17, 11, 6, 26, 23, 21, 3, 15, 10, 14, 12, 16, 8, 7, 1, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_21 : HasPerfectRhythmicTiling 3 21 :=
  tiling_of_check 3 21 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 21, 30, 31, 46, 49, 51].getD i.val 0) (fun i => [27, 23, 19, 29, 21, 18, 10, 6, 14, 24, 25, 3, 16, 22, 20, 11, 5, 13, 4, 7, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_22 : HasPerfectRhythmicTiling 3 22 :=
  tiling_of_check 3 22 (by decide) (fun i => [1, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 19, 22, 23, 25, 31, 37, 40, 46, 48, 57].getD i.val 0) (fun i => [1, 24, 5, 14, 23, 4, 17, 22, 19, 25, 12, 3, 8, 20, 21, 11, 7, 13, 9, 10, 6, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_23 : HasPerfectRhythmicTiling 3 23 :=
  tiling_of_check 3 23 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 22, 30, 32, 33, 48, 49, 52, 56, 59].getD i.val 0) (fun i => [12, 32, 16, 6, 19, 15, 31, 18, 9, 20, 17, 25, 13, 3, 23, 10, 5, 14, 7, 8, 1, 2, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_24 : HasPerfectRhythmicTiling 3 24 :=
  tiling_of_check 3 24 (by decide) (fun i => [1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 22, 23, 26, 36, 37, 39, 40, 45, 49, 58, 60].getD i.val 0) (fun i => [1, 13, 33, 9, 14, 4, 16, 18, 22, 7, 20, 24, 12, 25, 21, 3, 17, 15, 11, 8, 6, 10, 5, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_25 : HasPerfectRhythmicTiling 3 25 :=
  tiling_of_check 3 25 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 21, 22, 32, 34, 37, 45, 49, 53, 60, 68].getD i.val 0) (fun i => [27, 25, 14, 22, 28, 12, 29, 31, 1, 17, 30, 21, 26, 4, 19, 2, 18, 15, 8, 7, 9, 10, 11, 6, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_26 : HasPerfectRhythmicTiling 3 26 :=
  tiling_of_check 3 26 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 16, 17, 18, 20, 22, 26, 27, 35, 37, 38, 41, 52, 61, 62, 63, 72].getD i.val 0) (fun i => [24, 27, 20, 15, 4, 26, 7, 2, 17, 9, 14, 19, 21, 11, 28, 22, 13, 16, 10, 8, 18, 12, 5, 3, 6, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_27 : HasPerfectRhythmicTiling 3 27 :=
  tiling_of_check 3 27 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 16, 18, 20, 21, 25, 28, 30, 32, 37, 39, 40, 43, 50, 51, 58, 59, 62].getD i.val 0) (fun i => [9, 5, 14, 25, 22, 20, 15, 32, 34, 1, 18, 29, 2, 27, 19, 7, 3, 24, 16, 21, 17, 12, 11, 13, 10, 6, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_28 : HasPerfectRhythmicTiling 3 28 :=
  tiling_of_check 3 28 (by decide) (fun i => [1, 2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 36, 38, 40, 41, 44, 52, 54, 63, 65, 82].getD i.val 0) (fun i => [28, 5, 24, 2, 27, 33, 10, 22, 13, 17, 31, 21, 26, 29, 3, 7, 11, 25, 14, 15, 16, 19, 18, 9, 12, 4, 8, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_29 : HasPerfectRhythmicTiling 3 29 :=
  tiling_of_check 3 29 (by decide) (fun i => [1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 15, 16, 18, 19, 20, 22, 25, 28, 29, 31, 32, 34, 46, 56, 57, 59, 60, 61, 73].getD i.val 0) (fun i => [16, 21, 3, 41, 32, 14, 2, 38, 25, 26, 35, 27, 6, 17, 19, 29, 1, 24, 13, 23, 15, 7, 18, 9, 11, 8, 12, 10, 5].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_30 : HasPerfectRhythmicTiling 3 30 :=
  tiling_of_check 3 30 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 26, 30, 31, 34, 43, 47, 49, 57, 60, 64, 71, 74, 87].getD i.val 0) (fun i => [17, 18, 36, 20, 14, 39, 33, 21, 27, 31, 37, 15, 4, 9, 22, 35, 3, 26, 23, 24, 12, 13, 7, 16, 5, 10, 2, 6, 8, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_31 : HasPerfectRhythmicTiling 3 31 :=
  tiling_of_check 3 31 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 22, 25, 30, 31, 32, 36, 41, 45, 52, 62, 63, 65, 66, 75].getD i.val 0) (fun i => [38, 42, 7, 44, 28, 9, 14, 41, 25, 36, 34, 40, 23, 24, 10, 35, 3, 33, 2, 21, 27, 18, 20, 1, 12, 15, 11, 8, 13, 4, 6].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_32 : HasPerfectRhythmicTiling 3 32 :=
  tiling_of_check 3 32 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 20, 22, 23, 25, 26, 29, 35, 38, 41, 44, 45, 50, 51, 62, 69, 72, 73, 79, 80].getD i.val 0) (fun i => [47, 26, 29, 10, 14, 12, 3, 38, 25, 5, 24, 34, 23, 19, 15, 4, 31, 21, 28, 18, 27, 1, 11, 22, 20, 13, 16, 6, 2, 9, 7, 8].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_33 : HasPerfectRhythmicTiling 3 33 :=
  tiling_of_check 3 33 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 21, 23, 26, 27, 28, 31, 32, 36, 37, 41, 44, 52, 57, 65, 66, 69, 70, 84].getD i.val 0) (fun i => [46, 18, 21, 35, 12, 6, 9, 34, 13, 20, 42, 30, 41, 33, 15, 25, 28, 7, 32, 26, 27, 29, 31, 19, 23, 24, 10, 3, 17, 11, 14, 8, 5].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_34 : HasPerfectRhythmicTiling 3 34 :=
  tiling_of_check 3 34 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 26, 29, 33, 34, 35, 38, 40, 48, 49, 52, 61, 64, 66, 68, 77, 85, 87].getD i.val 0) (fun i => [27, 42, 33, 19, 46, 9, 36, 45, 32, 11, 14, 25, 41, 31, 2, 5, 28, 37, 1, 13, 24, 15, 29, 17, 23, 21, 4, 20, 8, 18, 10, 6, 7, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_35 : HasPerfectRhythmicTiling 3 35 :=
  tiling_of_check 3 35 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20, 21, 22, 25, 26, 28, 33, 37, 39, 43, 50, 54, 55, 59, 61, 68, 75, 76, 84, 91].getD i.val 0) (fun i => [48, 45, 8, 19, 33, 47, 29, 4, 36, 46, 14, 10, 31, 34, 17, 12, 39, 9, 32, 22, 1, 30, 25, 28, 15, 16, 20, 24, 5, 11, 18, 13, 2, 6, 7].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_36 : HasPerfectRhythmicTiling 3 36 :=
  tiling_of_check 3 36 (by decide) (fun i => [1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 27, 28, 29, 30, 32, 35, 36, 41, 42, 44, 46, 51, 66, 69, 72, 78, 79, 80, 83].getD i.val 0) (fun i => [24, 29, 47, 50, 1, 31, 7, 12, 13, 40, 34, 6, 44, 45, 35, 21, 22, 36, 5, 28, 26, 32, 33, 19, 17, 3, 23, 30, 20, 18, 4, 14, 15, 8, 9, 11].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_37 : HasPerfectRhythmicTiling 3 37 :=
  tiling_of_check 3 37 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 24, 26, 28, 30, 31, 33, 34, 37, 42, 48, 54, 57, 60, 65, 73, 75, 80, 82, 84, 87].getD i.val 0) (fun i => [24, 34, 40, 46, 48, 16, 3, 43, 30, 35, 20, 1, 12, 27, 4, 39, 42, 31, 18, 19, 5, 33, 38, 22, 21, 32, 28, 7, 10, 25, 23, 17, 14, 11, 13, 8, 6].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_38 : HasPerfectRhythmicTiling 3 38 :=
  tiling_of_check 3 38 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 34, 35, 38, 39, 40, 48, 51, 61, 66, 69, 72, 78, 79, 82, 107].getD i.val 0) (fun i => [42, 6, 22, 41, 25, 54, 3, 9, 38, 29, 44, 21, 39, 43, 13, 31, 35, 45, 20, 37, 4, 24, 34, 8, 19, 33, 36, 27, 32, 23, 15, 18, 12, 17, 10, 11, 14, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_39 : HasPerfectRhythmicTiling 3 39 :=
  tiling_of_check 3 39 (by decide) (fun i => [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 27, 28, 29, 34, 35, 36, 37, 41, 43, 45, 46, 67, 68, 70, 89, 91, 94, 99, 104].getD i.val 0) (fun i => [5, 38, 45, 29, 51, 31, 49, 7, 37, 19, 50, 30, 17, 42, 48, 32, 33, 9, 2, 46, 27, 24, 13, 39, 25, 28, 21, 34, 22, 16, 26, 15, 20, 10, 11, 12, 1, 3, 6].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_40 : HasPerfectRhythmicTiling 3 40 :=
  tiling_of_check 3 40 (by decide) (fun i => [1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 27, 28, 29, 31, 32, 36, 41, 45, 47, 48, 51, 54, 68, 70, 77, 87, 88, 94, 99, 106].getD i.val 0) (fun i => [45, 4, 15, 38, 54, 43, 13, 47, 42, 31, 52, 53, 20, 50, 22, 25, 40, 18, 7, 1, 11, 24, 28, 33, 39, 36, 21, 37, 16, 27, 30, 32, 5, 14, 12, 9, 2, 10, 8, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_41 : HasPerfectRhythmicTiling 3 41 :=
  tiling_of_check 3 41 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 20, 22, 23, 27, 29, 31, 34, 35, 38, 40, 41, 49, 50, 54, 55, 59, 60, 63, 69, 70, 73, 78, 83, 86, 94, 96].getD i.val 0) (fun i => [23, 50, 8, 21, 59, 52, 29, 20, 33, 2, 49, 15, 5, 40, 43, 24, 45, 14, 39, 42, 1, 19, 4, 18, 37, 38, 27, 34, 26, 32, 31, 28, 22, 12, 25, 9, 11, 16, 6, 7, 13].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_3_42 : HasPerfectRhythmicTiling 3 42 :=
  tiling_of_check 3 42 (by decide) (fun i => [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 31, 32, 34, 35, 41, 42, 43, 47, 56, 57, 60, 69, 70, 71, 78, 79, 88, 92, 101, 110, 114].getD i.val 0) (fun i => [48, 12, 35, 1, 22, 29, 53, 43, 57, 9, 6, 52, 17, 44, 54, 16, 26, 40, 15, 28, 31, 45, 33, 24, 5, 23, 2, 37, 30, 19, 27, 21, 20, 25, 14, 13, 7, 18, 8, 11, 3, 4].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_15 : HasPerfectRhythmicTiling 4 15 :=
  tiling_of_check 4 15 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 9, 11, 12, 19, 25, 29, 34, 48, 53].getD i.val 0) (fun i => [7, 18, 14, 3, 9, 12, 15, 5, 16, 8, 11, 4, 6, 1, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_16 : HasPerfectRhythmicTiling 4 16 :=
  tiling_of_check 4 16 (by decide) (fun i => [1, 2, 3, 4, 6, 7, 8, 15, 16, 17, 18, 23, 25, 34, 36, 53].getD i.val 0) (fun i => [4, 9, 16, 17, 18, 19, 2, 13, 14, 5, 15, 8, 12, 6, 7, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_17 : HasPerfectRhythmicTiling 4 17 :=
  tiling_of_check 4 17 (by decide) (fun i => [1, 2, 3, 7, 8, 9, 10, 11, 14, 17, 19, 22, 24, 29, 39, 48, 61].getD i.val 0) (fun i => [12, 19, 1, 8, 4, 9, 16, 17, 18, 13, 15, 11, 14, 6, 7, 3, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_18 : HasPerfectRhythmicTiling 4 18 :=
  tiling_of_check 4 18 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 23, 25, 28, 32, 48, 58, 59].getD i.val 0) (fun i => [6, 14, 18, 16, 22, 9, 3, 17, 12, 19, 11, 15, 10, 13, 5, 8, 4, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_19 : HasPerfectRhythmicTiling 4 19 :=
  tiling_of_check 4 19 (by decide) (fun i => [1, 2, 3, 4, 6, 7, 9, 10, 13, 14, 17, 22, 26, 32, 33, 48, 51, 59, 67].getD i.val 0) (fun i => [15, 3, 20, 24, 6, 14, 10, 5, 17, 13, 19, 16, 8, 12, 4, 9, 7, 1, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_20 : HasPerfectRhythmicTiling 4 20 :=
  tiling_of_check 4 20 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 17, 20, 22, 25, 28, 42, 51, 52, 60, 65].getD i.val 0) (fun i => [20, 16, 10, 11, 22, 24, 12, 8, 1, 21, 19, 9, 18, 14, 17, 2, 6, 7, 4, 5].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_21 : HasPerfectRhythmicTiling 4 21 :=
  tiling_of_check 4 21 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 17, 18, 19, 22, 27, 29, 38, 48, 52, 69, 76].getD i.val 0) (fun i => [12, 21, 23, 4, 5, 18, 25, 19, 10, 20, 13, 22, 16, 14, 6, 17, 15, 11, 3, 2, 1].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_22 : HasPerfectRhythmicTiling 4 22 :=
  tiling_of_check 4 22 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 17, 19, 20, 22, 26, 31, 43, 51, 60, 64, 66, 72].getD i.val 0) (fun i => [17, 28, 10, 12, 24, 2, 25, 6, 13, 11, 22, 23, 14, 16, 15, 18, 1, 4, 8, 5, 7, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_23 : HasPerfectRhythmicTiling 4 23 :=
  tiling_of_check 4 23 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 27, 28, 34, 39, 44, 47, 69, 73, 80].getD i.val 0) (fun i => [22, 17, 28, 26, 19, 20, 14, 21, 23, 27, 1, 25, 2, 8, 15, 10, 18, 12, 16, 7, 5, 4, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_24 : HasPerfectRhythmicTiling 4 24 :=
  tiling_of_check 4 24 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 20, 29, 35, 41, 42, 48, 55, 68, 69, 76, 83].getD i.val 0) (fun i => [21, 16, 23, 29, 3, 13, 20, 22, 14, 27, 4, 25, 7, 8, 17, 19, 10, 18, 11, 1, 9, 5, 6, 2].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiling_4_25 : HasPerfectRhythmicTiling 4 25 :=
  tiling_of_check 4 25 (by decide) (fun i => [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 23, 24, 26, 30, 31, 42, 43, 56, 57, 60, 69, 82, 86].getD i.val 0) (fun i => [13, 16, 17, 24, 14, 26, 28, 30, 1, 4, 7, 23, 18, 25, 19, 21, 22, 2, 12, 5, 8, 10, 9, 6, 3].getD i.val 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_perfect_rhythmic_tilings_least_thresholds.main := by
  intro h1 h2 h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn
    by_cases h : 43 ≤ n
    · exact h1 n h
    · have hn' : 7 ≤ n := hn
      interval_cases n
      exacts [tiling_3_7, tiling_3_8, tiling_3_9, tiling_3_10, tiling_3_11, tiling_3_12, tiling_3_13, tiling_3_14, tiling_3_15, tiling_3_16, tiling_3_17, tiling_3_18, tiling_3_19, tiling_3_20, tiling_3_21, tiling_3_22, tiling_3_23, tiling_3_24, tiling_3_25, tiling_3_26, tiling_3_27, tiling_3_28, tiling_3_29, tiling_3_30, tiling_3_31, tiling_3_32, tiling_3_33, tiling_3_34, tiling_3_35, tiling_3_36, tiling_3_37, tiling_3_38, tiling_3_39, tiling_3_40, tiling_3_41, tiling_3_42]
  · intro m hm
    by_contra h
    exact no_triplets_6 (hm 6 (by omega))
  · intro n hn
    by_cases h : 26 ≤ n
    · exact h2 n h
    · have hn' : 15 ≤ n := hn
      interval_cases n
      exacts [tiling_4_15, tiling_4_16, tiling_4_17, tiling_4_18, tiling_4_19, tiling_4_20, tiling_4_21, tiling_4_22, tiling_4_23, tiling_4_24, tiling_4_25]
  · intro m hm
    by_contra h
    exact h3 (hm 14 (by omega))
end OMA.R_perfect_rhythmic_tilings_least_thresholds_R1
