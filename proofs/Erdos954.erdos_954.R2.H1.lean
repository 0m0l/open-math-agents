import OMAReductions.R_Erdos954_erdos_954_R2
-- Step Erdos954.erdos_954.R2.H1: hypothesis H1 of reduction Erdos954.erdos_954.R2
-- Credit: @ehsanmok
import Mathlib

/-! Rosen's sequence is strictly increasing, the stage counts stabilise, the
solution count is at least x and equals x at each term, and it splits into the
pairs with first index 0 plus the positive pairs B. The greedy recurrence
then follows by cases on whether n+1 is a term. -/

namespace OMA.S954
open Finset Erdos954

theorem aux_ne (k i : ℕ) (h : i ≠ k+2) : rosenAux (k+1) i = rosenAux k i := by
  show (if i = k + 2 then _ else _) = _
  rw [if_neg h]

theorem stab : ∀ k i, i ≤ k+1 → rosenAux k i = rosen i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    interval_cases i
    · rfl
    · show rosenAux 0 1 = rosenAux 1 1
      rw [aux_ne 0 1 (by omega)]
  | succ k ih =>
    intro i hi
    by_cases h : i = k+2
    · subst h
      show rosenAux (k+1) (k+2) = rosenAux (k+2) (k+2)
      rw [aux_ne (k+1) (k+2) (by omega)]
    · rw [aux_ne k i h]
      exact ih i (by omega)

theorem r0 : rosen 0 = 0 := rfl

theorem pc_congr (f g : ℕ → ℕ) (m n : ℕ) (h : ∀ i ≤ m, f i = g i) :
    pairCount f m n = pairCount g m n := by
  unfold pairCount
  congr 1
  apply filter_congr
  intro p hp
  simp only [mem_product, mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

theorem rec_succ (m : ℕ) : rosen (m+1) = sInf {n : ℕ | pairCount rosen m n < n} := by
  cases m with
  | zero =>
    have h0 : ∀ n, pairCount rosen 0 n = 0 := by
      intro n
      unfold pairCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      simp only [mem_product, mem_range] at hp
      omega
    simp only [h0]
    have : rosen 1 = 1 := by
      show rosenAux 1 1 = 1
      rw [aux_ne 0 1 (by omega)]
      rfl
    rw [this]
    symm
    apply le_antisymm
    · exact Nat.sInf_le (by simp)
    · apply le_csInf ⟨1, by simp⟩
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb
      omega
  | succ k =>
    show rosenAux (k+2) (k+2) = _
    rw [aux_ne (k+1) (k+2) (by omega)]
    show (if k + 2 = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n}
      else rosenAux k (k+2)) = _
    rw [if_pos rfl]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [pc_congr (rosenAux k) rosen (k+1) n (fun i hi => stab k i hi)]

theorem pc_le (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m+1)^2 := by
  unfold pairCount
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range, sq]

theorem ne_set (m : ℕ) : {n : ℕ | pairCount rosen m n < n}.Nonempty :=
  ⟨(m+1)^2+1, by simp only [Set.mem_ofPred_eq]; have := pc_le rosen m ((m+1)^2+1); omega⟩

theorem spec1 (m : ℕ) : pairCount rosen m (rosen (m+1)) < rosen (m+1) := by
  have h := Nat.sInf_mem (ne_set m)
  rw [← rec_succ] at h
  exact h

theorem spec2 (m n : ℕ) (h : n < rosen (m+1)) : n ≤ pairCount rosen m n := by
  rw [rec_succ] at h
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_lt] at this
  exact this

theorem mono_n (a : ℕ → ℕ) (m n n' : ℕ) (h : n ≤ n') : pairCount a m n ≤ pairCount a m n' := by
  unfold pairCount
  apply card_le_card
  intro p
  simp only [mem_filter]
  intro hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩

theorem mono_m (a : ℕ → ℕ) (m m' n : ℕ) (h : m ≤ m') : pairCount a m n ≤ pairCount a m' n := by
  unfold pairCount
  apply card_le_card
  intro p
  simp only [mem_filter, mem_product, mem_range]
  intro hp
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

theorem step_ge (a : ℕ → ℕ) (h0 : a 0 = 0) (m n : ℕ) (h : a (m+1) ≤ n) :
    pairCount a m n + 1 ≤ pairCount a (m+1) n := by
  unfold pairCount
  rw [← card_insert_of_notMem (s := (range (m + 1) ×ˢ range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n) (a := (0, m+1))]
  · apply card_le_card
    intro p
    simp only [mem_insert, mem_filter, mem_product, mem_range]
    rintro (rfl | hp)
    · simp only [h0]
      omega
    · exact ⟨⟨by omega, by omega⟩, hp.2⟩
  · simp

theorem rpos (m : ℕ) : 0 < rosen (m+1) := by
  have := spec1 m
  omega

theorem lt_succ' (m : ℕ) : rosen m < rosen (m+1) := by
  cases m with
  | zero => exact rpos 0
  | succ k =>
    by_contra hc
    push Not at hc
    have h1 := spec1 (k+1)
    have hp := rpos k
    have key : ∀ n ≤ rosen (k+1), n ≤ pairCount rosen (k+1) n := by
      intro n hn
      rcases Nat.lt_or_ge n (rosen (k+1)) with hl | hl
      · exact (spec2 k n hl).trans (mono_m rosen k (k+1) n (by omega))
      · have e : n = rosen (k+1) := by omega
        subst e
        have s1 := step_ge rosen r0 k (rosen (k+1)) le_rfl
        have s2 := spec2 k (rosen (k+1) - 1) (by omega)
        have s3 := mono_n rosen k (rosen (k+1) - 1) (rosen (k+1)) (by omega)
        omega
    have := key _ hc
    omega

theorem smono : StrictMono rosen := strictMono_nat_of_lt_succ lt_succ'

theorem idle (j : ℕ) : j ≤ rosen j := smono.le_apply

theorem trunc (m M n : ℕ) (h : n < rosen (m+1)) (hM : m ≤ M) :
    pairCount rosen M n = pairCount rosen m n := by
  apply le_antisymm _ (mono_m rosen m M n hM)
  unfold pairCount
  apply card_le_card
  intro p
  simp only [mem_filter, mem_product, mem_range]
  intro hp
  refine ⟨⟨?_, ?_⟩, hp.2⟩
  · by_contra hc
    have : rosen (m+1) ≤ rosen p.1 := smono.monotone (by omega)
    omega
  · by_contra hc
    have : rosen (m+1) ≤ rosen p.2 := smono.monotone (by omega)
    omega

theorem F1 (n : ℕ) : n ≤ solutionCount n := by
  have h := spec2 n n (by have := idle (n+1); omega)
  exact h

theorem F2 (k : ℕ) : solutionCount (rosen (k+1)) ≤ rosen (k+1) := by
  set x := rosen (k+1) with hx
  have h1 := spec1 k
  rw [← hx] at h1
  have sub : ((range (x + 1) ×ˢ range (x + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x) ⊆
      insert (0, k+1) ((range (k + 1) ×ˢ range (k + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x) := by
    intro p
    simp only [mem_insert, mem_filter, mem_product, mem_range]
    intro hp
    have hv : p.2 ≤ k+1 := by
      by_contra hc
      have : rosen (k+2) ≤ rosen p.2 := smono.monotone (by omega)
      have := show rosen (k+1) < rosen (k+2) from lt_succ' (k+1)
      omega
    rcases Nat.lt_or_ge p.2 (k+1) with hl | hl
    · right
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    · left
      have e2 : p.2 = k+1 := by omega
      have e1 : p.1 = 0 := by
        rw [e2] at hp
        have : rosen p.1 = 0 := by omega
        by_contra hc
        have := smono (show 0 < p.1 by omega)
        rw [r0] at this
        omega
      exact Prod.ext e1 e2
  have := card_le_card sub
  have h2 := card_insert_le (0, k+1) ((range (k + 1) ×ˢ range (k + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
  unfold solutionCount pairCount
  unfold pairCount at h1
  omega

noncomputable def Acount (y : ℕ) : ℕ := ((range (y+1)).filter (fun j => 1 ≤ j ∧ rosen j ≤ y)).card

theorem F3 (y : ℕ) : solutionCount y = Acount y +
    ((range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ y)).card := by
  unfold solutionCount pairCount
  rw [← card_filter_add_card_filter_not (s := (range (y+1) ×ˢ range (y+1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ y) (fun p : ℕ × ℕ => p.1 = 0)]
  congr 1
  · have : ((range (y+1) ×ˢ range (y+1)).filter
        (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ y)).filter
        (fun p : ℕ × ℕ => p.1 = 0) =
        ({0} : Finset ℕ) ×ˢ (range (y+1)).filter (fun j => 1 ≤ j ∧ rosen j ≤ y) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_product, mem_range, mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hv⟩, _, h1, h2⟩, rfl⟩
        rw [r0] at h2
        exact ⟨rfl, hv, h1, by omega⟩
      · rintro ⟨rfl, hv, h1, h2⟩
        rw [r0]
        exact ⟨⟨⟨by omega, hv⟩, by omega, h1, by omega⟩, rfl⟩
    rw [this, card_product, card_singleton, one_mul]
    rfl
  · rw [filter_filter]
    congr 1
    apply filter_congr
    intro p _
    omega

theorem A_term (n j : ℕ) (hj : rosen j = n+1) : Acount (n+1) = Acount n + 1 := by
  have hjn : j ≤ n+1 := by have := idle j; omega
  have hj1 : 1 ≤ j := by
    by_contra hc
    have : j = 0 := by omega
    subst this
    rw [r0] at hj
    omega
  unfold Acount
  rw [← card_insert_of_notMem (s := (range (n+1)).filter (fun j => 1 ≤ j ∧ rosen j ≤ n)) (a := j)]
  · congr 1
    ext k
    simp only [mem_filter, mem_range, mem_insert]
    constructor
    · rintro ⟨hk, h1, h2⟩
      rcases Nat.lt_or_ge (rosen k) (n+1) with hl | hl
      · right
        have := idle k
        exact ⟨by omega, h1, by omega⟩
      · left
        exact smono.injective (by omega)
    · rintro (rfl | ⟨hk, h1, h2⟩)
      · exact ⟨by omega, hj1, by omega⟩
      · exact ⟨by omega, h1, by omega⟩
  · simp only [mem_filter, mem_range]
    omega

theorem A_non (n : ℕ) (hj : ∀ j, rosen j ≠ n+1) : Acount (n+1) = Acount n := by
  unfold Acount
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hk, h1, h2⟩
    have := hj k
    have := idle k
    exact ⟨by omega, h1, by omega⟩
  · rintro ⟨hk, h1, h2⟩
    exact ⟨by omega, h1, by omega⟩

theorem arith (s0 s1 a0 a1 b0 b1 n : ℕ) (e1 : s0 = a0+b0) (e2 : s1 = a1+b1)
    (hc : (a1 = a0+1 ∧ s1 = n+1) ∨ (a1 = a0 ∧ n+1 ≤ s1)) :
    (s1:ℝ) - (n+1:ℕ) = max 0 ((s0:ℝ) - n + b1 - b0 - 1) := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst e1 e2 h1
    have h2' : ((a0 + 1 + b1 : ℕ) : ℝ) = (n+1 : ℕ) := by exact_mod_cast h2
    push_cast at h2' ⊢
    rw [max_eq_left (by linarith)]
    linarith
  · subst e1 e2 h1
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at h2' ⊢
    rw [max_eq_right (by linarith)]
    ring

end OMA.S954

open Finset Erdos954 OMA.S954 in
theorem OMA.solution : OMA.R_Erdos954_erdos_954_R2.H1 := by
  refine ⟨fun y => ((range (y+1) ×ˢ range (y+1)).filter (fun p : ℕ × ℕ =>
    0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ y)).card, fun y => rfl, ?_, ?_⟩
  · have := F3 0
    have h1 : Acount 0 = 0 := by
      unfold Acount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj
      simp only [mem_range] at hj
      omega
    have h2 : ((range (0+1) ×ˢ range (0+1)).filter (fun p : ℕ × ℕ =>
        0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p hp
      simp only [mem_product, mem_range] at hp
      omega
    omega
  · intro n
    refine arith _ _ _ _ _ _ n (F3 n) (F3 (n+1)) ?_
    by_cases h : ∃ j, rosen j = n+1
    · obtain ⟨j, hj⟩ := h
      left
      refine ⟨A_term n j hj, ?_⟩
      have hj1 : 1 ≤ j := by
        by_contra hc
        have : j = 0 := by omega
        subst this
        rw [r0] at hj
        omega
      obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have hS := F2 k
      have hS' := F1 (n+1)
      rw [hj] at hS
      exact le_antisymm hS hS'
    · push Not at h
      right
      exact ⟨A_non n h, F1 (n+1)⟩
