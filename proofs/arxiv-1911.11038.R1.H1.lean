import OMAReductions.R_arxiv_1911_11038_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace Arxiv191111038R1H1

open Finset
open scoped BigOperators

/-! ### Section 1: Fast closed-form binomials `ch0..ch5` and 6-tuple DP algebra -/

private def ch0 (_ : ℕ) : ℕ := 1
private def ch1 (n : ℕ) : ℕ := n
private def ch2 (n : ℕ) : ℕ := n * (n - 1) / 2
private def ch3 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) / 6
private def ch4 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) / 24
private def ch5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120

private lemma ch0_eq (n : ℕ) : ch0 n = n.choose 0 := (Nat.choose_zero_right n).symm
private lemma ch1_eq (n : ℕ) : ch1 n = n.choose 1 := (Nat.choose_one_right n).symm
private lemma ch2_eq (n : ℕ) : ch2 n = n.choose 2 := (Nat.choose_two_right n).symm

private lemma ch3_eq (n : ℕ) : ch3 n = n.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hfac : Nat.factorial 3 = 6 := by decide
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [hfac, hdesc] at h
  unfold ch3
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

private lemma ch4_eq (n : ℕ) : ch4 n = n.choose 4 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hfac : Nat.factorial 4 = 24 := by decide
  have hdesc : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [hfac, hdesc] at h
  unfold ch4
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

private lemma ch5_eq (n : ℕ) : ch5 n = n.choose 5 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 5
  have hfac : Nat.factorial 5 = 120 := by decide
  have hdesc : n.descFactorial 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [hfac, hdesc] at h
  unfold ch5
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

private lemma ch1_succ (n : ℕ) : ch1 (n + 1) = ch1 n + ch0 n := by
  simp [ch1, ch0]

private lemma ch2_succ (n : ℕ) : ch2 (n + 1) = ch2 n + ch1 n := by
  rw [ch2_eq, ch2_eq, ch1_eq, Nat.choose_succ_succ, Nat.add_comm]

private lemma ch3_succ (n : ℕ) : ch3 (n + 1) = ch3 n + ch2 n := by
  rw [ch3_eq, ch3_eq, ch2_eq, Nat.choose_succ_succ, Nat.add_comm]

private lemma ch4_succ (n : ℕ) : ch4 (n + 1) = ch4 n + ch3 n := by
  rw [ch4_eq, ch4_eq, ch3_eq, Nat.choose_succ_succ, Nat.add_comm]

private lemma ch5_succ (n : ℕ) : ch5 (n + 1) = ch5 n + ch4 n := by
  rw [ch5_eq, ch5_eq, ch4_eq, Nat.choose_succ_succ, Nat.add_comm]

private structure Vec6 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  deriving DecidableEq

private def zeroVec6 : Vec6 := ⟨0, 0, 0, 0, 0, 0⟩

private def stepFalse (v : Vec6) : Vec6 :=
  ⟨v.c0 + v.c1, v.c1 + v.c2, v.c2 + v.c3, v.c3 + v.c4, v.c4 + v.c5, v.c5⟩

private def stepTrue (p2 : ℕ) (v : Vec6) : Vec6 :=
  ⟨v.c0 + p2, v.c1 + v.c0, v.c2 + v.c1, v.c3 + v.c2, v.c4 + v.c3, v.c5 + v.c4⟩

private def shift6 (t : ℕ) (v : Vec6) : Vec6 :=
  let b1 := ch1 t
  let b2 := ch2 t
  let b3 := ch3 t
  let b4 := ch4 t
  let b5 := ch5 t
  ⟨v.c0 + b1 * v.c1 + b2 * v.c2 + b3 * v.c3 + b4 * v.c4 + b5 * v.c5,
   v.c1 + b1 * v.c2 + b2 * v.c3 + b3 * v.c4 + b4 * v.c5,
   v.c2 + b1 * v.c3 + b2 * v.c4 + b3 * v.c5,
   v.c3 + b1 * v.c4 + b2 * v.c5,
   v.c4 + b1 * v.c5,
   v.c5⟩

private def eval6 (v : Vec6) (t : ℕ) : ℕ :=
  (shift6 t v).c0

private def leVec6Bool (a b : Vec6) : Bool :=
  decide (a.c0 ≤ b.c0) && decide (a.c1 ≤ b.c1) && decide (a.c2 ≤ b.c2) &&
  decide (a.c3 ≤ b.c3) && decide (a.c4 ≤ b.c4) && decide (a.c5 ≤ b.c5)

private def LeVec6 (a b : Vec6) : Prop :=
  a.c0 ≤ b.c0 ∧ a.c1 ≤ b.c1 ∧ a.c2 ≤ b.c2 ∧ a.c3 ≤ b.c3 ∧ a.c4 ≤ b.c4 ∧ a.c5 ≤ b.c5

private lemma leVec6_of_bool {a b : Vec6} (h : leVec6Bool a b = true) : LeVec6 a b := by
  unfold leVec6Bool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma shift6_zero (v : Vec6) : shift6 0 v = v := by
  cases v
  simp [shift6, ch1, ch2, ch3, ch4, ch5]

private lemma shift6_succ (t : ℕ) (v : Vec6) : shift6 (t + 1) v = stepFalse (shift6 t v) := by
  cases v with
  | mk c0 c1 c2 c3 c4 c5 =>
      simp only [shift6, stepFalse, ch1_succ, ch2_succ, ch3_succ, ch4_succ, ch5_succ, ch0]
      congr 1 <;> ring

private lemma shift6_add (a b : ℕ) (v : Vec6) : shift6 (a + b) v = shift6 b (shift6 a v) := by
  induction b with
  | zero =>
      simp [shift6_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, shift6_succ, ih, ← shift6_succ]

private lemma eval6_add (v : Vec6) (K u : ℕ) : eval6 v (K + u) = eval6 (shift6 K v) u :=
  congr_arg Vec6.c0 (shift6_add K u v)

private lemma eval6_mono_t (v : Vec6) {t1 t2 : ℕ} (h : t1 ≤ t2) : eval6 v t1 ≤ eval6 v t2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hstep : eval6 v m ≤ eval6 v (m + 1) := by
        unfold eval6
        rw [shift6_succ]
        exact Nat.le_add_right _ _
      exact le_trans ih hstep

private lemma eval6_mono_vec {a b : Vec6} (h : LeVec6 a b) (u : ℕ) : eval6 a u ≤ eval6 b u := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold eval6 shift6
  dsimp only
  have m1 := Nat.mul_le_mul_left (ch1 u) h1
  have m2 := Nat.mul_le_mul_left (ch2 u) h2
  have m3 := Nat.mul_le_mul_left (ch3 u) h3
  have m4 := Nat.mul_le_mul_left (ch4 u) h4
  have m5 := Nat.mul_le_mul_left (ch5 u) h5
  omega

/-! ### Section 2: `goodSet`, `badCount`, recurrence, and exact `badVec6` equivalence -/

private def goodSet (B : Finset ℕ) (M s : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 M).powerset.filter fun μ =>
    ∀ x ∈ μ, (B.filter (fun y => x ≤ y ∧ y ≤ M)).card ≤
      ((Finset.Icc 1 M \ μ).filter (fun y => x ≤ y)).card + s

private def badCount (B : Finset ℕ) (M s : ℕ) : ℕ :=
  2 ^ M - (goodSet B M s).card

private lemma goodSet_card_le (B : Finset ℕ) (M s : ℕ) :
    (goodSet B M s).card ≤ 2 ^ M := by
  have h := Finset.card_le_card
    (Finset.filter_subset
      (fun μ => ∀ x ∈ μ, (B.filter (fun y => x ≤ y ∧ y ≤ M)).card ≤
        ((Finset.Icc 1 M \ μ).filter (fun y => x ≤ y)).card + s)
      (Finset.Icc 1 M).powerset)
  simpa [goodSet] using h

private lemma goodSet_zero (B : Finset ℕ) (s : ℕ) : (goodSet B 0 s).card = 1 := by
  have h : goodSet B 0 s = {∅} := by
    ext μ
    simp only [goodSet, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, _⟩
      exact Finset.subset_empty.mp hsub
    · rintro rfl
      exact ⟨Finset.empty_subset _, by simp⟩
  rw [h, Finset.card_singleton]

private lemma badCount_zero (B : Finset ℕ) (s : ℕ) : badCount B 0 s = 0 := by
  simp [badCount, goodSet_zero]

private lemma badCount_eq_zero_of_card_le (B : Finset ℕ) (M s : ℕ)
    (hle : (B.filter (fun y => y ≤ M)).card ≤ s) : badCount B M s = 0 := by
  have hall : goodSet B M s = (Finset.Icc 1 M).powerset := by
    apply Finset.filter_true_of_mem
    intro μ _ x _
    have hsub : B.filter (fun y => x ≤ y ∧ y ≤ M) ⊆ B.filter (fun y => y ≤ M) := by
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.2⟩
    have hc := Finset.card_le_card hsub
    omega
  unfold badCount
  rw [hall]
  simp

private lemma filter_B_succ (B : Finset ℕ) (M x : ℕ) (hx : x ≤ M) :
    (B.filter (fun y => x ≤ y ∧ y ≤ M + 1)).card =
      (B.filter (fun y => x ≤ y ∧ y ≤ M)).card + (if M + 1 ∈ B then 1 else 0) := by
  by_cases hM : M + 1 ∈ B
  · have heq : B.filter (fun y => x ≤ y ∧ y ≤ M + 1) =
        insert (M + 1) (B.filter (fun y => x ≤ y ∧ y ≤ M)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hyB, hxy, hyM1⟩
        by_cases hy : y = M + 1
        · exact Or.inl hy
        · exact Or.inr ⟨hyB, hxy, by omega⟩
      · rintro (rfl | ⟨hyB, hxy, hyM⟩)
        · exact ⟨hM, by omega, le_rfl⟩
        · exact ⟨hyB, hxy, by omega⟩
    have hnot : M + 1 ∉ B.filter (fun y => x ≤ y ∧ y ≤ M) := by
      simp
    rw [heq, Finset.card_insert_of_notMem hnot, if_pos hM]
  · have heq : B.filter (fun y => x ≤ y ∧ y ≤ M + 1) = B.filter (fun y => x ≤ y ∧ y ≤ M) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hyB, hxy, hyM1⟩
        have hyne : y ≠ M + 1 := fun h => hM (h ▸ hyB)
        exact ⟨hyB, hxy, by omega⟩
      · rintro ⟨hyB, hxy, hyM⟩
        exact ⟨hyB, hxy, by omega⟩
    rw [heq, if_neg hM, Nat.add_zero]

private lemma filter_B_self (B : Finset ℕ) (M : ℕ) :
    (B.filter (fun y => M + 1 ≤ y ∧ y ≤ M + 1)).card = if M + 1 ∈ B then 1 else 0 := by
  by_cases hM : M + 1 ∈ B
  · have heq : B.filter (fun y => M + 1 ≤ y ∧ y ≤ M + 1) = {M + 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, h2⟩; omega
      · rintro rfl; exact ⟨hM, le_rfl, le_rfl⟩
    rw [heq, Finset.card_singleton, if_pos hM]
  · have heq : B.filter (fun y => M + 1 ≤ y ∧ y ≤ M + 1) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hyB, h1, h2⟩
      have : y = M + 1 := by omega
      exact hM (this ▸ hyB)
    rw [heq, Finset.card_empty, if_neg hM]

private lemma filter_sdiff_succ_notMem {μ : Finset ℕ} {M x : ℕ}
    (hμ : μ ⊆ Finset.Icc 1 M) (hx : x ≤ M) :
    ((Finset.Icc 1 (M + 1) \ μ).filter (fun y => x ≤ y)).card =
      ((Finset.Icc 1 M \ μ).filter (fun y => x ≤ y)).card + 1 := by
  have hMnot : M + 1 ∉ μ := fun hm => by
    have := Finset.mem_Icc.mp (hμ hm)
    omega
  have heq : (Finset.Icc 1 (M + 1) \ μ).filter (fun y => x ≤ y) =
      insert (M + 1) ((Finset.Icc 1 M \ μ).filter (fun y => x ≤ y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hnm⟩, hxy⟩
      by_cases hy : y = M + 1
      · exact Or.inl hy
      · exact Or.inr ⟨⟨⟨h1, by omega⟩, hnm⟩, hxy⟩
    · rintro (rfl | ⟨⟨⟨h1, h2⟩, hnm⟩, hxy⟩)
      · exact ⟨⟨⟨by omega, le_rfl⟩, hMnot⟩, by omega⟩
      · exact ⟨⟨⟨h1, by omega⟩, hnm⟩, hxy⟩
  have hnot : M + 1 ∉ (Finset.Icc 1 M \ μ).filter (fun y => x ≤ y) := by
    simp
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma filter_sdiff_succ_insert {μ : Finset ℕ} {M x : ℕ} :
    (Finset.Icc 1 (M + 1) \ insert (M + 1) μ).filter (fun y => x ≤ y) =
      (Finset.Icc 1 M \ μ).filter (fun y => x ≤ y) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hne, hnm⟩, hxy⟩
    exact ⟨⟨⟨h1, by omega⟩, hnm⟩, hxy⟩
  · rintro ⟨⟨⟨h1, h2⟩, hnm⟩, hxy⟩
    exact ⟨⟨⟨h1, by omega⟩, by omega, hnm⟩, hxy⟩

private lemma split_goodSet_succ (B : Finset ℕ) (M s : ℕ) :
    (goodSet B (M + 1) s).card =
      ((goodSet B (M + 1) s).filter (fun μ => M + 1 ∉ μ)).card +
      ((goodSet B (M + 1) s).filter (fun μ => M + 1 ∈ μ)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := goodSet B (M + 1) s)
    (p := fun μ => M + 1 ∈ μ)
  omega

private lemma goodSet_succ_notMem_B {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∉ B) (s : ℕ) :
    (goodSet B (M + 1) s).card = (goodSet B M (s + 1)).card + (goodSet B M s).card := by
  rw [split_goodSet_succ]
  congr 1
  · -- `M + 1 ∉ μ` matches `goodSet B M (s + 1)` identically
    congr 1
    ext μ
    simp only [Finset.mem_filter, goodSet, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcond⟩, hnm⟩
      have hsubM : μ ⊆ Finset.Icc 1 M := by
        intro y hy
        have := Finset.mem_Icc.mp (hsub hy)
        have hne : y ≠ M + 1 := fun h => hnm (h ▸ hy)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      refine ⟨hsubM, fun x hx => ?_⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x hx
      rw [filter_B_succ B M x hxM, if_neg hM, Nat.add_zero,
          filter_sdiff_succ_notMem hsubM hxM] at h1
      omega
    · rintro ⟨hsubM, hcond⟩
      have hsub : μ ⊆ Finset.Icc 1 (M + 1) :=
        Finset.Subset.trans hsubM (Finset.Icc_subset_Icc_right (Nat.le_succ M))
      have hnm : M + 1 ∉ μ := fun hm => by
        have := Finset.mem_Icc.mp (hsubM hm)
        omega
      refine ⟨⟨hsub, fun x hx => ?_⟩, hnm⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x hx
      rw [filter_B_succ B M x hxM, if_neg hM, Nat.add_zero,
          filter_sdiff_succ_notMem hsubM hxM]
      omega
  · -- `M + 1 ∈ μ` bijects via `insert (M + 1)` with `goodSet B M s`
    symm
    refine Finset.card_bij (fun μ _ => insert (M + 1) μ) ?_ ?_ ?_
    · intro μ hμ
      simp only [goodSet, Finset.mem_filter, Finset.mem_powerset] at hμ ⊢
      rcases hμ with ⟨hsubM, hcond⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ M) (hsubM hy')
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [filter_B_self, if_neg hM]
          exact Nat.zero_le _
        · have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx')).2
          rw [filter_B_succ B M x hxM, if_neg hM, Nat.add_zero, filter_sdiff_succ_insert]
          exact hcond x hx'
    · intro μ1 hμ1 μ2 hμ2 heq
      have hsub1 : μ1 ⊆ Finset.Icc 1 M := (Finset.mem_powerset.mp (Finset.mem_filter.mp hμ1).1)
      have hsub2 : μ2 ⊆ Finset.Icc 1 M := (Finset.mem_powerset.mp (Finset.mem_filter.mp hμ2).1)
      have h1 : M + 1 ∉ μ1 := fun hm => by have := Finset.mem_Icc.mp (hsub1 hm); omega
      have h2 : M + 1 ∉ μ2 := fun hm => by have := Finset.mem_Icc.mp (hsub2 hm); omega
      have := congr_arg (fun S => S.erase (M + 1)) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro μ hμ
      simp only [Finset.mem_filter, goodSet, Finset.mem_powerset] at hμ
      rcases hμ with ⟨⟨hsub, hcond⟩, hmem⟩
      let μ' := μ.erase (M + 1)
      have hμeq : insert (M + 1) μ' = μ := Finset.insert_erase hmem
      have hsubM : μ' ⊆ Finset.Icc 1 M := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hne, hyμ⟩
        have := Finset.mem_Icc.mp (hsub hyμ)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      refine ⟨μ', ?_, hμeq⟩
      simp only [goodSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hsubM, fun x hx => ?_⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x (Finset.erase_subset _ _ hx)
      rw [← hμeq, filter_B_succ B M x hxM, if_neg hM, Nat.add_zero,
          filter_sdiff_succ_insert] at h1
      exact h1

private lemma goodSet_succ_mem_B_zero {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∈ B) :
    (goodSet B (M + 1) 0).card = (goodSet B M 0).card := by
  rw [split_goodSet_succ]
  have hmem_empty : (goodSet B (M + 1) 0).filter (fun μ => M + 1 ∈ μ) = ∅ := by
    ext μ
    simp only [Finset.mem_filter, goodSet, Finset.mem_powerset, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hcond⟩, hmem⟩
    have h1 := hcond (M + 1) hmem
    rw [filter_B_self, if_pos hM] at h1
    have h0 : ((Finset.Icc 1 (M + 1) \ μ).filter (fun y => M + 1 ≤ y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyI, hynm⟩
      have := Finset.mem_Icc.mp hyI
      have hne : y ≠ M + 1 := fun h => hynm (h ▸ hmem)
      omega
    omega
  rw [hmem_empty, Finset.card_empty, Nat.add_zero]
  congr 1
  ext μ
  simp only [Finset.mem_filter, goodSet, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hsub, hcond⟩, hnm⟩
    have hsubM : μ ⊆ Finset.Icc 1 M := by
      intro y hy
      have := Finset.mem_Icc.mp (hsub hy)
      have hne : y ≠ M + 1 := fun h => hnm (h ▸ hy)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    refine ⟨hsubM, fun x hx => ?_⟩
    have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
    have h1 := hcond x hx
    rw [filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_notMem hsubM hxM] at h1
    omega
  · rintro ⟨hsubM, hcond⟩
    have hsub : μ ⊆ Finset.Icc 1 (M + 1) :=
      Finset.Subset.trans hsubM (Finset.Icc_subset_Icc_right (Nat.le_succ M))
    have hnm : M + 1 ∉ μ := fun hm => by
      have := Finset.mem_Icc.mp (hsubM hm)
      omega
    refine ⟨⟨hsub, fun x hx => ?_⟩, hnm⟩
    have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
    have h1 := hcond x hx
    rw [filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_notMem hsubM hxM]
    omega

private lemma goodSet_succ_mem_B_succ {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∈ B) (s : ℕ) :
    (goodSet B (M + 1) (s + 1)).card = (goodSet B M (s + 1)).card + (goodSet B M s).card := by
  rw [split_goodSet_succ]
  congr 1
  · congr 1
    ext μ
    simp only [Finset.mem_filter, goodSet, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcond⟩, hnm⟩
      have hsubM : μ ⊆ Finset.Icc 1 M := by
        intro y hy
        have := Finset.mem_Icc.mp (hsub hy)
        have hne : y ≠ M + 1 := fun h => hnm (h ▸ hy)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      refine ⟨hsubM, fun x hx => ?_⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x hx
      rw [filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_notMem hsubM hxM] at h1
      omega
    · rintro ⟨hsubM, hcond⟩
      have hsub : μ ⊆ Finset.Icc 1 (M + 1) :=
        Finset.Subset.trans hsubM (Finset.Icc_subset_Icc_right (Nat.le_succ M))
      have hnm : M + 1 ∉ μ := fun hm => by
        have := Finset.mem_Icc.mp (hsubM hm)
        omega
      refine ⟨⟨hsub, fun x hx => ?_⟩, hnm⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x hx
      rw [filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_notMem hsubM hxM]
      omega
  · symm
    refine Finset.card_bij (fun μ _ => insert (M + 1) μ) ?_ ?_ ?_
    · intro μ hμ
      simp only [goodSet, Finset.mem_filter, Finset.mem_powerset] at hμ ⊢
      rcases hμ with ⟨hsubM, hcond⟩
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · exact Finset.Icc_subset_Icc_right (Nat.le_succ M) (hsubM hy')
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [filter_B_self, if_pos hM]
          omega
        · have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx')).2
          rw [filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_insert]
          have h1 := hcond x hx'
          omega
    · intro μ1 hμ1 μ2 hμ2 heq
      have hsub1 : μ1 ⊆ Finset.Icc 1 M := (Finset.mem_powerset.mp (Finset.mem_filter.mp hμ1).1)
      have hsub2 : μ2 ⊆ Finset.Icc 1 M := (Finset.mem_powerset.mp (Finset.mem_filter.mp hμ2).1)
      have h1 : M + 1 ∉ μ1 := fun hm => by have := Finset.mem_Icc.mp (hsub1 hm); omega
      have h2 : M + 1 ∉ μ2 := fun hm => by have := Finset.mem_Icc.mp (hsub2 hm); omega
      have := congr_arg (fun S => S.erase (M + 1)) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro μ hμ
      simp only [Finset.mem_filter, goodSet, Finset.mem_powerset] at hμ
      rcases hμ with ⟨⟨hsub, hcond⟩, hmem⟩
      let μ' := μ.erase (M + 1)
      have hμeq : insert (M + 1) μ' = μ := Finset.insert_erase hmem
      have hsubM : μ' ⊆ Finset.Icc 1 M := by
        intro y hy
        rcases Finset.mem_erase.mp hy with ⟨hne, hyμ⟩
        have := Finset.mem_Icc.mp (hsub hyμ)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      refine ⟨μ', ?_, hμeq⟩
      simp only [goodSet, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hsubM, fun x hx => ?_⟩
      have hxM : x ≤ M := (Finset.mem_Icc.mp (hsubM hx)).2
      have h1 := hcond x (Finset.erase_subset _ _ hx)
      rw [← hμeq, filter_B_succ B M x hxM, if_pos hM, filter_sdiff_succ_insert] at h1
      omega

private lemma badCount_succ_notMem {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∉ B) (s : ℕ) :
    badCount B (M + 1) s = badCount B M s + badCount B M (s + 1) := by
  unfold badCount
  rw [goodSet_succ_notMem_B hM s, Nat.pow_succ]
  have h1 := goodSet_card_le B M s
  have h2 := goodSet_card_le B M (s + 1)
  omega

private lemma badCount_succ_mem_zero {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∈ B) :
    badCount B (M + 1) 0 = badCount B M 0 + 2 ^ M := by
  unfold badCount
  rw [goodSet_succ_mem_B_zero hM, Nat.pow_succ]
  have h1 := goodSet_card_le B M 0
  omega

private lemma badCount_succ_mem_succ {B : Finset ℕ} {M : ℕ} (hM : M + 1 ∈ B) (s : ℕ) :
    badCount B (M + 1) (s + 1) = badCount B M (s + 1) + badCount B M s := by
  unfold badCount
  rw [goodSet_succ_mem_B_succ hM s, Nat.pow_succ]
  have h1 := goodSet_card_le B M s
  have h2 := goodSet_card_le B M (s + 1)
  omega

private def badVec6 (B : Finset ℕ) : ℕ → Vec6
  | 0 => zeroVec6
  | M + 1 =>
      if M + 1 ∈ B then stepTrue (2 ^ M) (badVec6 B M) else stepFalse (badVec6 B M)

private lemma badVec6_eq (B : Finset ℕ) (hcard : B.card ≤ 6) (M : ℕ) :
    badVec6 B M =
      ⟨badCount B M 0, badCount B M 1, badCount B M 2,
       badCount B M 3, badCount B M 4, badCount B M 5⟩ := by
  induction M with
  | zero =>
      simp [badVec6, zeroVec6, badCount_zero]
  | succ M ih =>
      have h6 : badCount B M 6 = 0 := by
        apply badCount_eq_zero_of_card_le
        exact le_trans (Finset.card_le_card (Finset.filter_subset _ B)) hcard
      simp only [badVec6]
      split_ifs with hM
      · rw [ih]
        simp only [stepTrue, badCount_succ_mem_zero hM, badCount_succ_mem_succ hM]
      · rw [ih]
        simp only [stepFalse, badCount_succ_notMem hM, h6, Nat.add_zero]

private lemma badVec6_add_of_le (B : Finset ℕ) {M : ℕ} (hle : ∀ y ∈ B, y ≤ M) (t : ℕ) :
    badVec6 B (M + t) = shift6 t (badVec6 B M) := by
  induction t with
  | zero =>
      simp [shift6_zero]
  | succ t ih =>
      have hnm : M + t + 1 ∉ B := fun hm => by
        have := hle _ hm
        omega
      rw [← Nat.add_assoc, badVec6, if_neg hnm, ih, ← shift6_succ]

private lemma badCount_eval6 {B : Finset ℕ} {d N : ℕ}
    (hsub : B ⊆ Finset.Icc 1 d) (hcard : B.card ≤ 6) (hdN : d ≤ N) :
    badCount B N 0 = eval6 (badVec6 B d) (N - d) := by
  have hle : ∀ y ∈ B, y ≤ d := fun y hy => (Finset.mem_Icc.mp (hsub hy)).2
  have h1 : badVec6 B N = shift6 (N - d) (badVec6 B d) := by
    have hN : N = d + (N - d) := by omega
    conv_lhs => rw [hN]
    exact badVec6_add_of_le B hle (N - d)
  have h2 := congr_arg Vec6.c0 (badVec6_eq B hcard N)
  dsimp only at h2
  rw [← h2, h1]
  rfl

/-! ### Section 3: Complement bridge to `count` and cardinality bound `B.card ≤ 6` -/

private lemma sum_Icc_one (N : ℕ) : (∑ x ∈ Finset.Icc 1 N, x) = (N + 1).choose 2 := by
  induction N with
  | zero => decide
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
      rw [Nat.choose_succ_succ (N + 1) 1, Nat.choose_one_right, Nat.add_comm]

private lemma sum_ge_triangle : ∀ (n : ℕ) (B : Finset ℕ),
    B.card = n → (∀ x ∈ B, 1 ≤ x) → B.card * (B.card + 1) ≤ 2 * ∑ x ∈ B, x
  | 0, B, hcard, _ => by simp [hcard]
  | n + 1, B, hcard, hpos => by
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      let m := B.max' hne
      have hm_mem : m ∈ B := Finset.max'_mem B hne
      let B' := B.erase m
      have hB'_card : B'.card = n := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hB_sub : B ⊆ Finset.Icc 1 m := fun x hx =>
        Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' B x hx⟩
      have hm_ge : n + 1 ≤ m := by
        have hc := Finset.card_le_card hB_sub
        rw [Nat.card_Icc, hcard] at hc
        omega
      have hih := sum_ge_triangle n B' hB'_card (fun x hx => hpos x (Finset.erase_subset _ _ hx))
      have hsum : ∑ x ∈ B, x = (∑ x ∈ B', x) + m := by
        rw [← Finset.add_sum_erase B (fun x => x) hm_mem, Nat.add_comm]
      rw [hB'_card] at hih
      rw [hcard, hsum]
      nlinarith

private lemma card_le_six_of_sum_le_25 {B : Finset ℕ} {d : ℕ}
    (hsub : B ⊆ Finset.Icc 1 d) (hsum : ∑ x ∈ B, x = d) (hd25 : d ≤ 25) :
    B.card ≤ 6 := by
  have htri := sum_ge_triangle B.card B rfl (fun x hx => (Finset.mem_Icc.mp (hsub hx)).1)
  rw [hsum] at htri
  by_contra hgt
  have hge7 : 7 ≤ B.card := by omega
  have hmul : 7 * 8 ≤ B.card * (B.card + 1) := Nat.mul_le_mul hge7 (by omega)
  omega

private lemma count_eq_goodSet_card {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧
      ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card}.ncard =
    (goodSet (Finset.Icc 1 N \ A) N 0).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext μ
  simp only [Finset.mem_coe, goodSet, Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq,
    Nat.add_zero]
  constructor
  · rintro ⟨hμ, hcond⟩
    refine ⟨hμ, fun x hx => ?_⟩
    have h1 := hcond x hx
    have htopA : (A.filter (x ≤ ·)).card + ((Finset.Icc 1 N \ A).filter (fun y => x ≤ y ∧ y ≤ N)).card =
        ((Finset.Icc 1 N).filter (x ≤ ·)).card := by
      have hfilt : (Finset.Icc 1 N \ A).filter (fun y => x ≤ y ∧ y ≤ N) =
          (Finset.Icc 1 N).filter (x ≤ ·) \ A.filter (x ≤ ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hna⟩, hxy, _⟩
          exact ⟨⟨⟨h1, h2⟩, hxy⟩, fun h => hna h.1⟩
        · rintro ⟨⟨⟨h1, h2⟩, hxy⟩, hna⟩
          exact ⟨⟨⟨h1, h2⟩, fun ha => hna ⟨ha, hxy⟩⟩, hxy, h2⟩
      rw [hfilt, Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hA)
    have htopμ : (μ.filter (x ≤ ·)).card + ((Finset.Icc 1 N \ μ).filter (x ≤ ·)).card =
        ((Finset.Icc 1 N).filter (x ≤ ·)).card := by
      have hfilt : (Finset.Icc 1 N \ μ).filter (x ≤ ·) =
          (Finset.Icc 1 N).filter (x ≤ ·) \ μ.filter (x ≤ ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hyI, hnm⟩, hxy⟩
          exact ⟨⟨hyI, hxy⟩, fun h => hnm h.1⟩
        · rintro ⟨⟨hyI, hxy⟩, hnm⟩
          exact ⟨⟨hyI, fun hm => hnm ⟨hm, hxy⟩⟩, hxy⟩
      rw [hfilt, Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hμ)
    omega
  · rintro ⟨hμ, hcond⟩
    refine ⟨hμ, fun x hx => ?_⟩
    have h1 := hcond x hx
    have htopA : (A.filter (x ≤ ·)).card + ((Finset.Icc 1 N \ A).filter (fun y => x ≤ y ∧ y ≤ N)).card =
        ((Finset.Icc 1 N).filter (x ≤ ·)).card := by
      have hfilt : (Finset.Icc 1 N \ A).filter (fun y => x ≤ y ∧ y ≤ N) =
          (Finset.Icc 1 N).filter (x ≤ ·) \ A.filter (x ≤ ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hna⟩, hxy, _⟩
          exact ⟨⟨⟨h1, h2⟩, hxy⟩, fun h => hna h.1⟩
        · rintro ⟨⟨⟨h1, h2⟩, hxy⟩, hna⟩
          exact ⟨⟨⟨h1, h2⟩, fun ha => hna ⟨ha, hxy⟩⟩, hxy, h2⟩
      rw [hfilt, Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hA)
    have htopμ : (μ.filter (x ≤ ·)).card + ((Finset.Icc 1 N \ μ).filter (x ≤ ·)).card =
        ((Finset.Icc 1 N).filter (x ≤ ·)).card := by
      have hfilt : (Finset.Icc 1 N \ μ).filter (x ≤ ·) =
          (Finset.Icc 1 N).filter (x ≤ ·) \ μ.filter (x ≤ ·) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hyI, hnm⟩, hxy⟩
          exact ⟨⟨hyI, hxy⟩, fun h => hnm h.1⟩
        · rintro ⟨⟨hyI, hxy⟩, hnm⟩
          exact ⟨⟨hyI, fun hm => hnm ⟨hm, hxy⟩⟩, hxy⟩
      rw [hfilt, Nat.add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hμ)
    omega

private lemma count_le_of_badCount_ge {N : ℕ} {A1 A2 : Finset ℕ}
    (h1 : A1 ⊆ Finset.Icc 1 N) (h2 : A2 ⊆ Finset.Icc 1 N)
    (hbad : badCount (Finset.Icc 1 N \ A2) N 0 ≤ badCount (Finset.Icc 1 N \ A1) N 0) :
    {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧
      ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A1.filter (x ≤ ·)).card}.ncard ≤
    {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧
      ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A2.filter (x ≤ ·)).card}.ncard := by
  rw [count_eq_goodSet_card h1, count_eq_goodSet_card h2]
  unfold badCount at hbad
  have hc1 := goodSet_card_le (Finset.Icc 1 N \ A1) N 0
  have hc2 := goodSet_card_le (Finset.Icc 1 N \ A2) N 0
  omega

/-! ### Section 4: Computable witness `badVec6` and pruned kernel DFS checker -/

private def badVec6Rev (j k : ℕ) : ℕ → Vec6
  | 0 => zeroVec6
  | M + 1 =>
      if M + 1 < j ∧ M + 1 ≠ k then stepTrue (2 ^ M) (badVec6Rev j k M)
      else stepFalse (badVec6Rev j k M)

private lemma badVec6_rev_eq (j k M : ℕ) :
    badVec6 ((Finset.Icc 1 (j - 1)).erase k) M = badVec6Rev j k M := by
  induction M with
  | zero => rfl
  | succ M ih =>
      simp only [badVec6, badVec6Rev, ih]
      have hiff : M + 1 ∈ (Finset.Icc 1 (j - 1)).erase k ↔ M + 1 < j ∧ M + 1 ≠ k := by
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      by_cases h : M + 1 < j ∧ M + 1 ≠ k
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h]

private lemma badVec6_singleton (d : ℕ) (hd : 1 ≤ d) :
    badVec6 {d} d = ⟨2 ^ (d - 1), 0, 0, 0, 0, 0⟩ := by
  have hzero : ∀ M < d, badVec6 {d} M = zeroVec6 := by
    intro M
    induction M with
    | zero => intro _; rfl
    | succ M ih =>
        intro hlt
        simp only [badVec6, Finset.mem_singleton]
        rw [if_neg (by omega), ih (by omega)]
        rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp only [badVec6, Finset.mem_singleton, ↓reduceIte, hzero m (Nat.lt_succ_self m),
    stepTrue, zeroVec6, Nat.zero_add, Nat.succ_sub_one]

private def checkLeaf (K : ℕ) (revShift : Vec6) (lexBound : ℕ) (v : Vec6) : Bool :=
  (decide (K = 0) || decide (eval6 v (K - 1) ≤ lexBound)) && leVec6Bool (shift6 K v) revShift

private def checkDFS (K : ℕ) (revShift : Vec6) (lexBound : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Vec6 → Bool
  | 0, _, rem, _, v =>
      if rem = 0 then checkLeaf K revShift lexBound v else true
  | fuel + 1, x, rem, p2, v =>
      if rem = 0 then
        checkLeaf K revShift lexBound (shift6 (fuel + 1) v)
      else if rem < x then
        true
      else
        checkDFS K revShift lexBound fuel (x + 1) rem (2 * p2) (stepFalse v) &&
        checkDFS K revShift lexBound fuel (x + 1) (rem - x) (2 * p2) (stepTrue p2 v)

private lemma checkLeaf_sound {K : ℕ} {revShift v : Vec6} {lexBound : ℕ}
    (h : checkLeaf K revShift lexBound v = true) :
    (K = 0 ∨ eval6 v (K - 1) ≤ lexBound) ∧ LeVec6 (shift6 K v) revShift := by
  unfold checkLeaf at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, leVec6_of_bool h.2⟩

private lemma checkDFS_sound_aux {d K : ℕ} {revShift : Vec6} {lexBound : ℕ}
    {B : Finset ℕ} (hsub : B ⊆ Finset.Icc 1 d) :
    ∀ (fuel x rem p2 : ℕ) (v : Vec6),
      fuel + x = d + 1 →
      1 ≤ x →
      rem = ∑ y ∈ B.filter (x ≤ ·), y →
      p2 = 2 ^ (x - 1) →
      v = badVec6 B (x - 1) →
      checkDFS K revShift lexBound fuel x rem p2 v = true →
      checkLeaf K revShift lexBound (badVec6 B d) = true
  | 0, x, rem, p2, v, hfx, hx1, hrem, _, hv, hchk => by
      have hxd : x = d + 1 := by omega
      subst hxd
      have hempty : B.filter (d + 1 ≤ ·) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hyB, hy⟩
        have := (Finset.mem_Icc.mp (hsub hyB)).2
        omega
      have hrem0 : rem = 0 := by rw [hrem, hempty, Finset.sum_empty]
      subst hrem0
      simp only [checkDFS, ↓reduceIte] at hchk
      simpa [hv] using hchk
  | fuel + 1, x, rem, p2, v, hfx, hx1, hrem, hp2, hv, hchk => by
      simp only [checkDFS] at hchk
      by_cases hrem0 : rem = 0
      · rw [if_pos hrem0] at hchk
        have hall_le : ∀ y ∈ B, y ≤ x - 1 := by
          intro y hyB
          by_contra hgt
          have hy_mem : y ∈ B.filter (x ≤ ·) := Finset.mem_filter.mpr ⟨hyB, by omega⟩
          have hy_pos : 1 ≤ y := (Finset.mem_Icc.mp (hsub hyB)).1
          have hle := Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hy_mem
          omega
        have hstep : badVec6 B d = shift6 (fuel + 1) v := by
          have hd_eq : d = (x - 1) + (fuel + 1) := by omega
          rw [hd_eq, badVec6_add_of_le B hall_le (fuel + 1), ← hv]
        rw [hstep]
        exact hchk
      · rw [if_neg hrem0] at hchk
        have hrem_ge : x ≤ rem := by
          have hne : (B.filter (x ≤ ·)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hrem
            exact hrem0 hrem
          rcases hne with ⟨y0, hy0⟩
          have hle := Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hy0
          have hx0 : x ≤ y0 := (Finset.mem_filter.mp hy0).2
          omega
        rw [if_neg (by omega : ¬ rem < x)] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hp2_next : 2 * p2 = 2 ^ x := by
          rw [hp2]
          have hx_eq : x = (x - 1) + 1 := by omega
          conv_rhs => rw [hx_eq, Nat.pow_succ]
          ring
        have hfx_next : fuel + (x + 1) = d + 1 := by omega
        by_cases hxB : x ∈ B
        · have hfilt : B.filter (x ≤ ·) = insert x (B.filter (x + 1 ≤ ·)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hyB, hxy⟩
              by_cases h : y = x
              · exact Or.inl h
              · exact Or.inr ⟨hyB, by omega⟩
            · rintro (rfl | ⟨hyB, hxy⟩)
              · exact ⟨hxB, le_rfl⟩
              · exact ⟨hyB, by omega⟩
          have hnot : x ∉ B.filter (x + 1 ≤ ·) := by simp
          have hrem_next : rem - x = ∑ y ∈ B.filter (x + 1 ≤ ·), y := by
            rw [hrem, hfilt, Finset.sum_insert hnot]
            omega
          have hv_next : stepTrue p2 v = badVec6 B x := by
            have hx_eq : x = (x - 1) + 1 := by omega
            conv_rhs => rw [hx_eq, badVec6]
            rw [if_pos (by rwa [← hx_eq]), ← hp2, ← hv]
          exact checkDFS_sound_aux hsub fuel (x + 1) (rem - x) (2 * p2) (stepTrue p2 v)
            hfx_next (by omega) hrem_next hp2_next (by simpa using hv_next) hchk.2
        · have hfilt : B.filter (x + 1 ≤ ·) = B.filter (x ≤ ·) := by
            ext y
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hyB, hxy⟩; exact ⟨hyB, by omega⟩
            · rintro ⟨hyB, hxy⟩
              have hne : y ≠ x := fun h => hxB (h ▸ hyB)
              exact ⟨hyB, by omega⟩
          have hrem_next : rem = ∑ y ∈ B.filter (x + 1 ≤ ·), y := by
            rw [hfilt]; exact hrem
          have hv_next : stepFalse v = badVec6 B x := by
            have hx_eq : x = (x - 1) + 1 := by omega
            conv_rhs => rw [hx_eq, badVec6]
            rw [if_neg (by rwa [← hx_eq]), ← hv]
          exact checkDFS_sound_aux hsub fuel (x + 1) rem (2 * p2) (stepFalse v)
            hfx_next (by omega) hrem_next hp2_next (by simpa using hv_next) hchk.1

private def checkD (d j k K : ℕ) : Bool :=
  checkDFS K (shift6 K (badVec6Rev j k d)) (2 ^ (d - 1)) d 1 d 1 zeroVec6

private lemma checkD_sound {d j k K : ℕ} (hchk : checkD d j k K = true)
    {B : Finset ℕ} (hsub : B ⊆ Finset.Icc 1 d) (hsum : ∑ y ∈ B, y = d) :
    (K = 0 ∨ eval6 (badVec6 B d) (K - 1) ≤ 2 ^ (d - 1)) ∧
    LeVec6 (shift6 K (badVec6 B d)) (shift6 K (badVec6Rev j k d)) := by
  have hfilt : B.filter (1 ≤ ·) = B := by
    apply Finset.filter_true_of_mem
    intro y hy
    exact (Finset.mem_Icc.mp (hsub hy)).1
  have hleaf := checkDFS_sound_aux hsub d 1 d 1 zeroVec6 (by omega) le_rfl
    (by rw [hfilt, hsum]) rfl rfl hchk
  exact checkLeaf_sound hleaf

/-! ### Section 5: Pure kernel `decide` certificates for `d = 3 .. 25` -/

private lemma ok_3  : checkD  3 3 0  0 = true := by decide
private lemma ok_4  : checkD  4 4 2  2 = true := by decide
private lemma ok_5  : checkD  5 4 1  3 = true := by decide
private lemma ok_6  : checkD  6 4 0  2 = true := by decide
private lemma ok_7  : checkD  7 5 3  4 = true := by decide
private lemma ok_8  : checkD  8 5 2  7 = true := by decide
private lemma ok_9  : checkD  9 5 1  8 = true := by decide
private lemma ok_10 : checkD 10 5 0  5 = true := by decide
private lemma ok_11 : checkD 11 6 4  8 = true := by decide
private lemma ok_12 : checkD 12 6 3 11 = true := by decide
private lemma ok_13 : checkD 13 6 2 16 = true := by decide
private lemma ok_14 : checkD 14 6 1 17 = true := by decide
private lemma ok_15 : checkD 15 6 0 11 = true := by decide
private lemma ok_16 : checkD 16 7 5 15 = true := by decide
private lemma ok_17 : checkD 17 7 4 19 = true := by decide
private lemma ok_18 : checkD 18 7 3 25 = true := by decide
private lemma ok_19 : checkD 19 7 2 31 = true := by decide
private lemma ok_20 : checkD 20 7 1 32 = true := by decide
private lemma ok_21 : checkD 21 7 0 22 = true := by decide
private lemma ok_22 : checkD 22 8 6 27 = true := by decide
private lemma ok_23 : checkD 23 8 5 33 = true := by decide
private lemma ok_24 : checkD 24 8 4 41 = true := by decide
private lemma ok_25 : checkD 25 8 3 49 = true := by decide

private lemma cert_for_d {d : ℕ} (h3 : 3 ≤ d) (h25 : d ≤ 25) :
    ∃ j k K : ℕ, 0 < j ∧ j ≤ d ∧ k < j ∧ j.choose 2 = d + k ∧ checkD d j k K = true := by
  interval_cases d
  · exact ⟨3, 0,  0, by decide, by decide, by decide, by decide, ok_3⟩
  · exact ⟨4, 2,  2, by decide, by decide, by decide, by decide, ok_4⟩
  · exact ⟨4, 1,  3, by decide, by decide, by decide, by decide, ok_5⟩
  · exact ⟨4, 0,  2, by decide, by decide, by decide, by decide, ok_6⟩
  · exact ⟨5, 3,  4, by decide, by decide, by decide, by decide, ok_7⟩
  · exact ⟨5, 2,  7, by decide, by decide, by decide, by decide, ok_8⟩
  · exact ⟨5, 1,  8, by decide, by decide, by decide, by decide, ok_9⟩
  · exact ⟨5, 0,  5, by decide, by decide, by decide, by decide, ok_10⟩
  · exact ⟨6, 4,  8, by decide, by decide, by decide, by decide, ok_11⟩
  · exact ⟨6, 3, 11, by decide, by decide, by decide, by decide, ok_12⟩
  · exact ⟨6, 2, 16, by decide, by decide, by decide, by decide, ok_13⟩
  · exact ⟨6, 1, 17, by decide, by decide, by decide, by decide, ok_14⟩
  · exact ⟨6, 0, 11, by decide, by decide, by decide, by decide, ok_15⟩
  · exact ⟨7, 5, 15, by decide, by decide, by decide, by decide, ok_16⟩
  · exact ⟨7, 4, 19, by decide, by decide, by decide, by decide, ok_17⟩
  · exact ⟨7, 3, 25, by decide, by decide, by decide, by decide, ok_18⟩
  · exact ⟨7, 2, 31, by decide, by decide, by decide, by decide, ok_19⟩
  · exact ⟨7, 1, 32, by decide, by decide, by decide, by decide, ok_20⟩
  · exact ⟨7, 0, 22, by decide, by decide, by decide, by decide, ok_21⟩
  · exact ⟨8, 6, 27, by decide, by decide, by decide, by decide, ok_22⟩
  · exact ⟨8, 5, 33, by decide, by decide, by decide, by decide, ok_23⟩
  · exact ⟨8, 4, 41, by decide, by decide, by decide, by decide, ok_24⟩
  · exact ⟨8, 3, 49, by decide, by decide, by decide, by decide, ok_25⟩

/-! ### Section 6: Assembly of `OMA.R_arxiv_1911_11038_R1.H1` -/

private lemma sdiff_rev_eq {N j k : ℕ} (hj : j ≤ N) (hkj : k < j) :
    Finset.Icc 1 N \ (Finset.Icc j N ∪ (if k = 0 then ∅ else {k})) =
      (Finset.Icc 1 (j - 1)).erase k := by
  ext x
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Finset.union_empty, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_erase]
    omega
  · simp only [hk0, ↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton, Finset.mem_erase, not_or]
    omega

private lemma rev_subset_Icc {N j k : ℕ} (hj0 : 0 < j) (hjN : j ≤ N) (hkj : k < j) :
    Finset.Icc j N ∪ (if k = 0 then ∅ else {k}) ⊆ Finset.Icc 1 N := by
  intro x hx
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Finset.union_empty, Finset.mem_Icc] at hx ⊢
    omega
  · simp only [hk0, ↓reduceIte, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨h1, h2⟩ | rfl <;> omega

private lemma sum_rev_complement {d j k : ℕ} (hj0 : 0 < j) (hkj : k < j)
    (hch : j.choose 2 = d + k) :
    (∑ x ∈ (Finset.Icc 1 (j - 1)).erase k, x) = d := by
  have hsum_full : (∑ x ∈ Finset.Icc 1 (j - 1), x) = j.choose 2 := by
    rw [sum_Icc_one]
    have : j - 1 + 1 = j := by omega
    rw [this]
  by_cases hk0 : k = 0
  · subst hk0
    have hnm : (0 : ℕ) ∉ Finset.Icc 1 (j - 1) := by simp
    rw [Finset.erase_eq_of_notMem hnm, hsum_full, hch, Nat.add_zero]
  · have hmem : k ∈ Finset.Icc 1 (j - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hadd := Finset.add_sum_erase (Finset.Icc 1 (j - 1)) (fun x => x) hmem
    rw [hsum_full] at hadd
    omega

private lemma main_proof : OMA.R_arxiv_1911_11038_R1.H1 := by
  intro N v hN hv hlo hhi d hd2 hd25
  dsimp only
  have hdc : (N + 1).choose 2 = N.choose 2 + N := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  have hdN : d ≤ N := by dsimp [d]; omega
  have hB_props : ∀ μ : Finset ℕ, μ ⊆ Finset.Icc 1 N → (∑ x ∈ μ, x) = v →
      (Finset.Icc 1 N \ μ) ⊆ Finset.Icc 1 d ∧
      (∑ x ∈ Finset.Icc 1 N \ μ, x) = d ∧
      (Finset.Icc 1 N \ μ).card ≤ 6 := by
    intro μ hμ_sub hμ_sum
    have hs := Finset.sum_sdiff (f := fun x : ℕ => x) hμ_sub
    rw [sum_Icc_one, hμ_sum] at hs
    have hB_sum : (∑ x ∈ Finset.Icc 1 N \ μ, x) = d := by dsimp [d]; omega
    have hB_sub : Finset.Icc 1 N \ μ ⊆ Finset.Icc 1 d := by
      intro x hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
      have hxd : x ≤ d := by
        rw [← hB_sum]
        exact Finset.single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
      exact Finset.mem_Icc.mpr ⟨hx1, hxd⟩
    exact ⟨hB_sub, hB_sum, card_le_six_of_sum_le_25 hB_sub hB_sum hd25⟩
  by_cases hd2_eq : d = 2
  · -- Case `d = 2`: `B = {2}` is unique
    let A := (Finset.Icc 1 N).erase 2
    have h2mem : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hAsum : (∑ x ∈ A, x) = v := by
      have hadd := Finset.add_sum_erase (Finset.Icc 1 N) (fun x => x) h2mem
      rw [sum_Icc_one] at hadd
      dsimp [A, d] at hadd hd2_eq ⊢
      omega
    refine ⟨A, ⟨Finset.erase_subset _ _, hAsum⟩, Or.inl ⟨2, by omega, rfl⟩, ?_⟩
    intro μ ⟨hμ_sub, hμ_sum⟩
    rcases hB_props μ hμ_sub hμ_sum with ⟨hB_sub, hB_sum, _⟩
    have hBeq : Finset.Icc 1 N \ μ = {2} := by
      have hB2 : Finset.Icc 1 N \ μ ⊆ {1, 2} := by
        intro x hx
        have := Finset.mem_Icc.mp (hB_sub hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have h1nm : 1 ∉ Finset.Icc 1 N \ μ := by
        intro h1
        by_cases h2 : 2 ∈ Finset.Icc 1 N \ μ
        · have heq : Finset.Icc 1 N \ μ = {1, 2} := by
            ext x
            constructor
            · exact fun hx => hB2 hx
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
          rw [heq] at hB_sum
          simp at hB_sum
          omega
        · have heq : Finset.Icc 1 N \ μ = {1} := by
            ext x
            constructor
            · intro hx
              have hx12 := hB2 hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢
              rcases hx12 with rfl | rfl
              · rfl
              · exact False.elim (h2 hx)
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact h1
          rw [heq] at hB_sum
          simp at hB_sum
          omega
      have h2m : 2 ∈ Finset.Icc 1 N \ μ := by
        by_contra h2
        have hemp : Finset.Icc 1 N \ μ = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hx12 := hB2 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
          rcases hx12 with rfl | rfl
          · exact h1nm hx
          · exact h2 hx
        rw [hemp] at hB_sum
        simp at hB_sum
        omega
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hx12 := hB2 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
        rcases hx12 with rfl | rfl
        · exact False.elim (h1nm hx)
        · rfl
      · rintro rfl; exact h2m
    have hμeq : μ = A := by
      ext x
      simp only [A, Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨?_, hμ_sub hx⟩
        intro hx2
        subst hx2
        have h2in : 2 ∈ Finset.Icc 1 N \ μ := by rw [hBeq]; exact Finset.mem_singleton_self 2
        exact (Finset.mem_sdiff.mp h2in).2 hx
      · rintro ⟨hne, hxI⟩
        by_contra hnm
        have hxin : x ∈ Finset.Icc 1 N \ μ := Finset.mem_sdiff.mpr ⟨hxI, hnm⟩
        rw [hBeq, Finset.mem_singleton] at hxin
        exact hne hxin
    rw [hμeq]
  · -- Case `3 ≤ d ≤ 25`
    have hd3 : 3 ≤ d := by omega
    rcases cert_for_d hd3 hd25 with ⟨j, k, K, hj0, hjd, hkj, hch, hchk⟩
    by_cases htK : N - d < K
    · -- Choose lex witness `A_lex = (Icc 1 N).erase d`
      let A_lex := (Finset.Icc 1 N).erase d
      have hdmem : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hdN⟩
      have hAsum : (∑ x ∈ A_lex, x) = v := by
        have hadd := Finset.add_sum_erase (Finset.Icc 1 N) (fun x => x) hdmem
        rw [sum_Icc_one] at hadd
        dsimp [A_lex, d] at hadd ⊢
        omega
      have hBlex : Finset.Icc 1 N \ A_lex = {d} := by
        ext x
        simp only [A_lex, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxI, h⟩
          by_contra hne
          exact h ⟨hne, hxI⟩
        · rintro rfl
          exact ⟨hdmem, fun h => h.1 rfl⟩
      have hbad_lex : badCount (Finset.Icc 1 N \ A_lex) N 0 = 2 ^ (d - 1) := by
        rw [hBlex, badCount_eval6 (d := d) (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          (by simp) hdN, badVec6_singleton d (by omega)]
        simp [eval6, shift6]
      refine ⟨A_lex, ⟨Finset.erase_subset _ _, hAsum⟩, Or.inl ⟨d, hdN, rfl⟩, ?_⟩
      intro μ ⟨hμ_sub, hμ_sum⟩
      rcases hB_props μ hμ_sub hμ_sum with ⟨hB_sub, hB_sum, hB_card⟩
      apply count_le_of_badCount_ge (Finset.erase_subset _ _) hμ_sub
      rw [hbad_lex, badCount_eval6 hB_sub hB_card hdN]
      have hcert := (checkD_sound hchk hB_sub hB_sum).1
      have hKne : K ≠ 0 := by omega
      have hbound : eval6 (badVec6 (Finset.Icc 1 N \ μ) d) (K - 1) ≤ 2 ^ (d - 1) :=
        hcert.resolve_left hKne
      exact le_trans (eval6_mono_t _ (by omega : N - d ≤ K - 1)) hbound
    · -- Choose reverse-lex witness `A_rev = Icc j N ∪ (if k = 0 then ∅ else {k})`
      let A_rev := Finset.Icc j N ∪ (if k = 0 then ∅ else {k})
      have hA_sub : A_rev ⊆ Finset.Icc 1 N := rev_subset_Icc hj0 (le_trans hjd hdN) hkj
      have hB_rev : Finset.Icc 1 N \ A_rev = (Finset.Icc 1 (j - 1)).erase k :=
        sdiff_rev_eq (le_trans hjd hdN) hkj
      have hB_rev_sum : (∑ x ∈ Finset.Icc 1 N \ A_rev, x) = d := by
        rw [hB_rev]
        exact sum_rev_complement hj0 hkj hch
      have hAsum : (∑ x ∈ A_rev, x) = v := by
        have hs := Finset.sum_sdiff (f := fun x : ℕ => x) hA_sub
        rw [sum_Icc_one, hB_rev_sum] at hs
        dsimp [d] at hs ⊢
        omega
      have hB_rev_sub : Finset.Icc 1 N \ A_rev ⊆ Finset.Icc 1 d := by
        rw [hB_rev]
        intro x hx
        have hxI := Finset.mem_Icc.mp (Finset.erase_subset _ _ hx)
        exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
      have hB_rev_card : (Finset.Icc 1 N \ A_rev).card ≤ 6 :=
        card_le_six_of_sum_le_25 hB_rev_sub hB_rev_sum hd25
      refine ⟨A_rev, ⟨hA_sub, hAsum⟩, Or.inr ⟨j, k, hj0, le_trans hjd hdN, hkj, rfl⟩, ?_⟩
      intro μ ⟨hμ_sub, hμ_sum⟩
      rcases hB_props μ hμ_sub hμ_sum with ⟨hB_sub, hB_sum, hB_card⟩
      apply count_le_of_badCount_ge hA_sub hμ_sub
      rw [badCount_eval6 hB_sub hB_card hdN, badCount_eval6 hB_rev_sub hB_rev_card hdN]
      have hu : N - d = K + (N - d - K) := by omega
      rw [hu, eval6_add, eval6_add]
      have hle_vec := (checkD_sound hchk hB_sub hB_sum).2
      rw [hB_rev, badVec6_rev_eq j k d]
      exact eval6_mono_vec hle_vec (N - d - K)

end Arxiv191111038R1H1

theorem OMA.solution : OMA.R_arxiv_1911_11038_R1.H1 := Arxiv191111038R1H1.main_proof
