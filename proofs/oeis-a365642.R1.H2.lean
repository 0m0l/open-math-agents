import OMAReductions.R_oeis_a365642_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A365642Proof
open OMA.S_oeis_a365642

private noncomputable def pick (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (l.getD 0 0 + l.getD 1 0).primeFactors ∧ k ∉ l}

private theorem step_eq (l : List ℕ) (hl : 2 ≤ l.length) :
    step l = pick l :: l := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    cases l with
    | nil => simp at hl
    | cons y l => rfl

private theorem pick_spec (l : List ℕ) (hl : 2 ≤ l.length)
    (hp : ∀ x ∈ l, 0 < x) : 0 < pick l ∧ pick l ∉ l := by
  classical
  cases l with
  | nil => simp at hl
  | cons x l =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      have hxy : 1 < x + y := by
        have := hp x (by simp)
        have := hp y (by simp)
        omega
      have hf : (x + y) ^ (x :: y :: l).sum ∉ x :: y :: l := by
        intro hm
        have hle := List.le_sum_of_mem hm
        have hlt := Nat.lt_pow_self (n := (x :: y :: l).sum) hxy
        omega
      have hd : ((x + y) ^ (x :: y :: l).sum).primeFactors ⊆ (x + y).primeFactors := by
        intro q hq
        obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        exact Nat.mem_primeFactors.mpr
          ⟨hq, hq.dvd_of_dvd_pow hqd, by omega⟩
      have hn : {k : ℕ | 0 < k ∧ k.primeFactors ⊆ (x + y).primeFactors ∧
          k ∉ x :: y :: l}.Nonempty :=
        ⟨_, pow_pos (by omega) _, hd, hf⟩
      exact ⟨(Nat.sInf_mem hn).1, (Nat.sInf_mem hn).2.2⟩

private theorem lst_length (n : ℕ) : (lst n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step (lst n)).length = _
    rw [step_eq _ (by omega), List.length_cons, ih]

private theorem lst_succ (n : ℕ) : lst (n+1) = pick (lst n) :: lst n :=
  step_eq _ (by rw [lst_length]; omega)

private theorem positive (n : ℕ) : ∀ x ∈ lst n, 0 < x := by
  induction n with
  | zero => simp [lst]
  | succ n ih =>
    rw [lst_succ]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (pick_spec _ (by rw [lst_length]; omega) ih).1
    · exact ih _ hx

private theorem fresh (n : ℕ) : pick (lst n) ∉ lst n :=
  (pick_spec _ (by rw [lst_length]; omega) (positive n)).2

private theorem head_mem (n : ℕ) : (lst n).headD 0 ∈ lst n := by
  cases n with
  | zero => simp [lst]
  | succ n => rw [lst_succ]; simp

private theorem mem_mono {i j : ℕ} (h : i ≤ j) {x : ℕ} :
    x ∈ lst i → x ∈ lst j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j h ih =>
    intro hx
    rw [lst_succ]
    exact List.mem_cons_of_mem _ (ih hx)

private theorem head_ne {i j : ℕ} (h : i < j) :
    (lst i).headD 0 ≠ (lst j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_mono (show i ≤ j by omega) (head_mem i)
    rw [he, lst_succ] at hm
    exact fresh j hm

private theorem a_shift (n : ℕ) : a (n + 2) = (lst n).headD 0 := by
  unfold a
  have hl : n + 2 - 1 < (lst (n + 2)).length := by rw [lst_length]; omega
  rw [List.getD_reverse _ hl, lst_length]
  have hi : n + 2 + 2 - 1 - (n + 2 - 1) = 2 := by omega
  rw [hi]
  rw [show n + 2 = (n+1)+1 by omega, lst_succ, lst_succ]
  change (lst n).getD 0 0 = (lst n).headD 0
  cases lst n <;> rfl

private theorem a_one : a 1 = 1 := by rfl

private theorem head_ne_one (k : ℕ) : (lst k).headD 0 ≠ 1 := by
  cases k with
  | zero => decide
  | succ k =>
    have hm : 1 ∈ lst k := mem_mono (Nat.zero_le k) (by simp [lst])
    rw [lst_succ]
    change pick (lst k) ≠ 1
    intro he
    exact fresh k (he.symm ▸ hm)

end A365642Proof

open OMA.S_oeis_a365642

theorem OMA.solution : OMA.R_oeis_a365642_R1.H2 := by
  intro x hx y hy he
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have one_ne (z : ℕ) (hz : 2 ≤ z) : a z ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, z = k + 2 := ⟨z - 2, by omega⟩
    rw [A365642Proof.a_shift]
    exact A365642Proof.head_ne_one k
  have one : a 1 = 1 := A365642Proof.a_one
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · by_cases h1 : x = 1
    · subst x
      rw [one] at he
      exact one_ne y (by omega) he.symm
    · obtain ⟨i, rfl⟩ : ∃ i, x = i + 2 := ⟨x - 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 2 := ⟨y - 2, by omega⟩
      rw [A365642Proof.a_shift, A365642Proof.a_shift] at he
      exact A365642Proof.head_ne (show i < j by omega) he
  · by_cases h1 : y = 1
    · subst y
      rw [one] at he
      exact one_ne x (by omega) he
    · obtain ⟨i, rfl⟩ : ∃ i, y = i + 2 := ⟨y - 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, x = j + 2 := ⟨x - 2, by omega⟩
      rw [A365642Proof.a_shift, A365642Proof.a_shift] at he
      exact A365642Proof.head_ne (show i < j by omega) he.symm
