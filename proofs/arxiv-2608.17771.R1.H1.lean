import OMAReductions.R_arxiv_2608_17771_R1
open Finset

/-! In degree one the allowed exponent vectors are zero and the unit vectors in the last `k` coordinates.
Descending lexicographic order puts those unit vectors in increasing coordinate order, then zero. -/
open OMA.S_arxiv_2608_17771
open scoped BigOperators Classical
noncomputable section

def unitVec (m j : ℕ) : Exponents m 1 :=
  fun i => if i.1 = j then 1 else 0

lemma unit_val (m j : ℕ) (i : Fin m) :
    (unitVec m j i).1 = if i.1 = j then 1 else 0 := by
  by_cases h : i.1 = j <;> simp [unitVec, h]

lemma unit_mem {m k j : ℕ} (hj : m-k ≤ j) :
    unitVec m j ∈ exponentBox m 1 k := by
  classical
  simp only [exponentBox, mem_filter, mem_univ, true_and]
  constructor
  · simp only [unit_val]
    by_cases h : j < m
    · let i : Fin m := ⟨j,h⟩
      rw [sum_eq_single i]
      · simp [i]
      · intro b _ hn
        have : b.1 ≠ j := fun he => hn (Fin.ext he)
        simp [this]
      · simp
    · simp [show ∀ b : Fin m, b.1 ≠ j from fun b he => h (he ▸ b.isLt)]
  · intro i hi
    rw [unit_val, if_neg (by omega)]
    decide

lemma unit_class {m k : ℕ} {a : Exponents m 1}
    (ha : a ∈ exponentBox m 1 k) :
    ∃ j, m-k ≤ j ∧ j ≤ m ∧ a = unitVec m j := by
  classical
  simp only [exponentBox, mem_filter, mem_univ, true_and] at ha
  by_cases h : ∃ i : Fin m, (a i).1 = 1
  · obtain ⟨i, hi⟩ := h
    refine ⟨i.1, ?_, i.isLt.le, ?_⟩
    · by_contra! h
      have := ha.2 i h
      omega
    · funext b
      apply Fin.ext
      rw [unit_val]
      split_ifs with he
      · rwa [show b = i from Fin.ext he]
      · have le : (a b).1 + (a i).1 ≤ ∑ v : Fin m, (a v).1 := by
          have hb : b ≠ i := fun hh => he (congrArg Fin.val hh)
          rw [← sum_pair (f := fun v : Fin m => (a v).1) hb]
          exact sum_le_sum_of_subset (subset_univ _)
        omega
  · refine ⟨m, Nat.sub_le .., le_rfl, ?_⟩
    funext b
    apply Fin.ext
    rw [unit_val, if_neg b.isLt.ne]
    have hb := (a b).isLt
    have hn : (a b).1 ≠ 1 := fun h1 => h ⟨b,h1⟩
    omega

lemma unit_lex {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    lexGreater (unitVec m i) (unitVec m j) ↔ i < j := by
  constructor
  · rintro ⟨b, hb, hlt⟩
    change (unitVec m j b).1 < (unitVec m i b).1 at hlt
    rw [unit_val, unit_val] at hlt
    split_ifs at hlt with hbj hbi <;> try omega
    by_contra! h
    have jlt : j < m := by have := b.isLt; omega
    let x : Fin m := ⟨j,jlt⟩
    have hx : x < b := by change j < b.1; omega
    have eq := congrArg Fin.val (hb x hx)
    rw [unit_val, unit_val] at eq
    have hne : x.1 ≠ i := by change j ≠ i; omega
    simp [x, hne] at eq
  · intro h
    let x : Fin m := ⟨i,by omega⟩
    refine ⟨x, ?_, ?_⟩
    · intro b hb
      change b.1 < i at hb
      apply Fin.ext
      simp [unit_val, show b.1 ≠ i by omega, show b.1 ≠ j by omega]
    · change (unitVec m j x).1 < (unitVec m i x).1
      simp [unit_val, x, h.ne]

lemma unit_inj {m i j : ℕ} (hi : i < m) (_hj : j ≤ m)
    (h : unitVec m i = unitVec m j) : i = j := by
  let x : Fin m := ⟨i,hi⟩
  have hh := congrArg (fun f : Exponents m 1 => (f x).1) h
  simp only [unit_val] at hh
  by_contra hn
  simp [x, hn] at hh

lemma rank_card {m k j : ℕ} (hj : j ≤ m) :
    ((exponentBox m 1 k).filter (fun a => lexGreater a (unitVec m j))).card =
      j - (m-k) := by
  classical
  rw [← Nat.card_Ico]
  symm
  refine card_bij (fun i _ => unitVec m i) ?_ ?_ ?_
  · intro i hi
    have hh := mem_Ico.1 hi
    exact mem_filter.2 ⟨unit_mem hh.1, (unit_lex (by omega) hj).2 hh.2⟩
  · intro i hi b hb eq
    have h1 := (mem_Ico.1 hi).2
    have h2 := (mem_Ico.1 hb).2
    exact unit_inj (by omega) (by omega) eq
  · intro a ha
    obtain ⟨i,hlo,hhi,rfl⟩ := unit_class (mem_filter.1 ha).1
    exact ⟨i,mem_Ico.2 ⟨hlo,(unit_lex hhi hj).1 (mem_filter.1 ha).2⟩,rfl⟩

lemma weight {m k q j : ℕ} (hj : m-k ≤ j) (_hjm : j ≤ m) :
    mixedRadixValue (d := 1) k q (unitVec m j) =
      if j < m then q ^ (m - (j+1)) else 0 := by
  classical
  unfold mixedRadixValue
  simp only [unit_val]
  split_ifs with h
  · let x : Fin m := ⟨j,h⟩
    rw [sum_eq_single x]
    · simp [x, show ¬j+1 < m-k by omega]
    · intro i _ hi
      have hn : i.1 ≠ j := fun hh => hi (Fin.ext hh)
      simp [hn]
    · simp
  · have hn (i : Fin m) : i.1 ≠ j := fun hh => h (hh ▸ i.isLt)
    simp [hn]

lemma exactLinear (m k r q : ℕ) (hkm : k < m) (hl : m-k ≤ r) (hr : r ≤ m+1) :
    predictedMaximum 1 m k r q = if r ≤ m then q^(m-r) else 0 := by
  classical
  unfold predictedMaximum
  by_cases he : r = m-k
  · simp [he, show m - (m-k) = k by omega, show m-k ≤ m by omega]
  · let j := r-1
    have hj : m-k ≤ j := by dsimp [j]; omega
    have hjm : j ≤ m := by dsimp [j]; omega
    have hset : (exponentBox m 1 k).filter
        (fun a => ((exponentBox m 1 k).filter fun b => lexGreater b a).card + 1 =
          r - (m-k)) = {unitVec m j} := by
      ext a
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨ha,h⟩
        obtain ⟨i,hlo,hhi,rfl⟩ := unit_class ha
        rw [rank_card hhi] at h
        have eq : i = j := by dsimp [j]; omega
        rw [eq]
      · rintro rfl
        refine ⟨unit_mem hj,?_⟩
        rw [rank_card hjm]
        dsimp [j]
        omega
    rw [if_neg he, hset, sum_singleton, weight hj hjm]
    have hjr : j+1 = r := by dsimp [j]; omega
    rw [hjr]
    simp [show j < m ↔ r ≤ m by omega]

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1.H1 := exactLinear
