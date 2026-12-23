import OMAStatements.S_arxiv_2412_09797
import Mathlib


namespace OMA.S_arxiv_2412_09797

theorem eval_append {G : Type} [Monoid G] (σ : ℕ → G) (l1 l2 : List ℕ) :
    eval σ (l1 ++ l2) = eval σ l1 * eval σ l2 := by
  simp [eval, List.map_append, List.prod_append]

theorem eval_cons {G : Type} [Monoid G] (σ : ℕ → G) (a : ℕ) (l : List ℕ) :
    eval σ (a :: l) = σ a * eval σ l := by
  simp [eval]

theorem eval_range_succ {G : Type} [Monoid G] (σ : ℕ → G) (k : ℕ) :
    eval σ (List.range' 1 (k + 1)) = eval σ (List.range' 1 k) * σ (k + 1) := by
  rw [List.range'_concat, eval_append]
  simp [eval, add_comm]

theorem comm_range {G : Type} [Monoid G] (σ : ℕ → G) (x : G) (k : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ k → σ i * x = x * σ i) :
    eval σ (List.range' 1 k) * x = x * eval σ (List.range' 1 k) := by
  induction k with
  | zero => simp [eval]
  | succ k ih =>
    rw [eval_range_succ, mul_assoc, h (k + 1) (by omega) le_rfl, ← mul_assoc,
      ih (fun i h1 h2 => h i h1 (by omega)), mul_assoc]

theorem shift {G : Type} [Monoid G] (n : ℕ) (σ : ℕ → G)
    (hc : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1))
    (j : ℕ) (hj : 2 ≤ j) : ∀ k, j + 1 ≤ k → k ≤ 2 * n →
    eval σ (List.range' 1 k) * σ j = σ (j + 1) * eval σ (List.range' 1 k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hk2
    obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rw [eval_range_succ, eval_range_succ]
    have hA := comm_range σ (σ (a + 1 + 1)) a
      (fun i h1 h2 => hc i (a + 1 + 1) h1 hk2 (by omega))
    have hB := hb (a + 1) (by omega) hk2
    calc eval σ (List.range' 1 a) * σ (a + 1) * σ (a + 1 + 1) * σ (a + 1)
        = eval σ (List.range' 1 a) * (σ (a + 1) * σ (a + 1 + 1) * σ (a + 1)) := by
          simp only [mul_assoc]
      _ = eval σ (List.range' 1 a) * σ (a + 1 + 1) * (σ (a + 1) * σ (a + 1 + 1)) := by
          rw [hB]; simp only [mul_assoc]
      _ = σ (a + 1 + 1) * (eval σ (List.range' 1 a) * σ (a + 1) * σ (a + 1 + 1)) := by
          rw [hA]; simp only [mul_assoc]
  | succ k hk ih =>
    intro hk2
    rw [eval_range_succ, mul_assoc, ← hc j (k + 1) (by omega) hk2 (by omega), ← mul_assoc,
      ih (by omega), mul_assoc]

theorem out3 (n m : ℕ) (k : ℕ) (t : List ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (ht : ∀ i ∈ t, 1 < i ∧ i ≤ 2 * n) : outcome n (m :: (List.range' 1 k ++ t)) := by
  right; right
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  refine ⟨[m], List.range' 2 b ++ t, ?_, by simp, ?_, ?_⟩
  · rw [List.range'_succ]; simp
  · simp; omega
  · simp only [List.mem_append, List.mem_range'_1, not_or]
    refine ⟨by omega, fun h => ?_⟩
    have := (ht 1 h).1; omega

theorem gen {G : Type} [Monoid G] (n : ℕ) (σ : ℕ → G)
    (hc : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ i * σ j = σ j * σ i)
    (hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
      σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1)) :
    ∀ t : List ℕ, (∀ i ∈ t, 1 < i ∧ i ≤ 2 * n) → ∀ k, 1 ≤ k → k ≤ 2 * n →
    ∃ w, (∀ i ∈ w, 1 ≤ i ∧ i ≤ 2 * n) ∧ w.length = k + t.length ∧
      eval σ w = eval σ (List.range' 1 k ++ t) ∧ outcome n w := by
  intro t
  induction t with
  | nil =>
    intro _ k hk1 hk2
    refine ⟨List.range' 1 k, ?_, by simp, by simp, Or.inl ⟨k, hk1, hk2, rfl⟩⟩
    intro i hi
    rw [List.mem_range'_1] at hi
    omega
  | cons j t ih =>
    intro ht k hk1 hk2
    have hj := ht j (by simp)
    have ht' : ∀ i ∈ t, 1 < i ∧ i ≤ 2 * n := fun i hi => ht i (by simp [hi])
    have hmem : ∀ i ∈ List.range' 1 k ++ t, 1 ≤ i ∧ i ≤ 2 * n := by
      intro i hi
      rw [List.mem_append, List.mem_range'_1] at hi
      rcases hi with hi | hi
      · omega
      · have := ht' i hi; omega
    rcases lt_trichotomy j (k + 1) with h | h | h
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h' | h'
      · -- 2 ≤ j < k : braid shift
        refine ⟨(j + 1) :: (List.range' 1 k ++ t), ?_, by simp; omega, ?_, out3 n _ k t (by omega) hk1 ht'⟩
        · intro i hi
          rw [List.mem_cons] at hi
          rcases hi with hi | hi
          · omega
          · exact hmem i hi
        · have e : eval σ [j] = σ j := by simp [eval]
          rw [eval_cons, eval_append, List.append_cons, eval_append, eval_append, e,
            shift n σ hc hb j (by omega) k (by omega) hk2, mul_assoc]
      · -- j = k : a square
        subst h'
        obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
        refine ⟨List.range' 1 (b + 1) ++ (b + 1) :: t, ?_, by simp, rfl, ?_⟩
        · intro i hi
          rw [List.mem_append, List.mem_cons] at hi
          rcases hi with hi | hi | hi
          · rw [List.mem_range'_1] at hi; omega
          · omega
          · have := ht' i hi; omega
        · right; left
          refine ⟨List.range' 1 b, t, b + 1, by omega, hk2, ?_⟩
          rw [List.range'_concat]
          simp [add_comm]
    · -- j = k + 1 : extend the range
      subst h
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := ih ht' (k + 1) (by omega) hj.2
      refine ⟨w, hw1, by rw [hw2]; simp; omega, ?_, hw4⟩
      rw [hw3, List.range'_concat]
      simp [add_comm]
    · -- j ≥ k + 2 : commute to the front
      refine ⟨j :: (List.range' 1 k ++ t), ?_, by simp; omega, ?_, out3 n _ k t (by omega) hk1 ht'⟩
      · intro i hi
        rw [List.mem_cons] at hi
        rcases hi with hi | hi
        · omega
        · exact hmem i hi
      · have e : eval σ [j] = σ j := by simp [eval]
        rw [eval_cons, eval_append, List.append_cons, eval_append, eval_append, e,
          comm_range σ (σ j) k (fun i h1 h2 => hc i j h1 hj.2 (by omega)), mul_assoc]

theorem eval_op {G : Type} [Monoid G] (σ : ℕ → G) (l : List ℕ) :
    eval (fun i => MulOpposite.op (σ i)) l = MulOpposite.op (eval σ l.reverse) := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    rw [eval_cons, ih, List.reverse_cons, eval_append]
    simp [eval]


end OMA.S_arxiv_2412_09797

open OMA.S_arxiv_2412_09797

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797.main := by
  intro G _ n σ hc hb hn tail ht
  constructor
  · obtain ⟨w, h1, h2, h3, h4⟩ := gen n σ hc hb tail ht 1 le_rfl hn
    exact ⟨w, h1, by rw [h2]; ring, by rw [h3]; rfl, h4⟩
  · let σ' : ℕ → Gᵐᵒᵖ := fun i => MulOpposite.op (σ i)
    have hc' : ∀ i j, 1 ≤ i → j ≤ 2 * n → i + 2 ≤ j → σ' i * σ' j = σ' j * σ' i := by
      intro i j h1 h2 h3
      simp only [σ', ← MulOpposite.op_mul, hc i j h1 h2 h3]
    have hb' : ∀ i, 1 ≤ i → i + 1 ≤ 2 * n →
        σ' i * σ' (i + 1) * σ' i = σ' (i + 1) * σ' i * σ' (i + 1) := by
      intro i h1 h2
      simp only [σ', ← MulOpposite.op_mul]
      congr 1
      simpa [mul_assoc] using hb i h1 h2
    obtain ⟨w, h1, h2, h3, h4⟩ := gen n σ' hc' hb' tail.reverse
      (fun i hi => ht i (List.mem_reverse.1 hi)) 1 le_rfl hn
    refine ⟨w.reverse, fun i hi => h1 i (List.mem_reverse.1 hi), by simp [h2]; ring, ?_,
      by simpa using h4⟩
    have e1 := eval_op σ w
    have e2 := eval_op σ (List.range' 1 1 ++ tail.reverse)
    have : eval σ' w = eval σ' (List.range' 1 1 ++ tail.reverse) := h3
    simp only [σ'] at this
    rw [e1, e2] at this
    have := MulOpposite.op_injective this
    rw [this]
    simp
