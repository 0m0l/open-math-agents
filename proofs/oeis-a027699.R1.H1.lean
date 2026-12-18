import OMAReductions.R_oeis_a027699_R1

namespace OMA.A027699Proof

open Finset

def tm (n : ℕ) : ℤ := if (Nat.digits 2 n).sum % 2 = 0 then 1 else -1

def term (n : ℕ) : ℤ := if n % 3 = 1 then tm n else 0

def total (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, tm k

def residue (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, term k

lemma tm_bounds (n : ℕ) : -1 ≤ tm n ∧ tm n ≤ 1 := by
  unfold tm
  split_ifs <;> norm_num

lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hd := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
    simpa [tm] using congrArg (fun l : List ℕ => if l.sum % 2 = 0 then (1 : ℤ) else -1) hd

lemma tm_odd (n : ℕ) : tm (2 * n + 1) = -tm n := by
  have hd := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  have hs : (Nat.digits 2 (2 * n + 1)).sum = 1 + (Nat.digits 2 n).sum := by
    simpa [Nat.add_comm] using congrArg List.sum hd
  have hr := Nat.mod_lt (Nat.digits 2 n).sum (by decide : 0 < 2)
  unfold tm
  rw [hs]
  omega

lemma tm_four (n : ℕ) :
    tm (4 * n) = tm n ∧ tm (4 * n + 1) = -tm n ∧
    tm (4 * n + 2) = -tm n ∧ tm (4 * n + 3) = tm n := by
  have h0 : 4 * n = 2 * (2 * n) := by omega
  have h1 : 4 * n + 1 = 2 * (2 * n) + 1 := by omega
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  have h3 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, tm_even, tm_even]
  · rw [h1, tm_odd, tm_even]
  · rw [h2, tm_even, tm_odd]
  · rw [h3, tm_odd, tm_odd, neg_neg]

lemma total_succ (n : ℕ) : total (n + 1) = total n + tm n := by
  simp [total, Finset.sum_range_succ]

lemma residue_succ (n : ℕ) : residue (n + 1) = residue n + term n := by
  simp [residue, Finset.sum_range_succ]

lemma total_even (n : ℕ) : total (2 * n) = 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [he, total_succ, total_succ, ih, tm_even, tm_odd]
    omega

lemma total_bounds (n : ℕ) : -1 ≤ total n ∧ total n ≤ 1 := by
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div n 2
  have hb := tm_bounds (n / 2)
  have he := total_even (n / 2)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, he]
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, total_succ, he, tm_even]
    omega

lemma term_block (n : ℕ) :
    term (4 * n) + term (4 * n + 1) + term (4 * n + 2) + term (4 * n + 3) =
      3 * term n - tm n := by
  rcases tm_four n with ⟨h0,h1,h2,h3⟩
  have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold term
  rw [h0,h1,h2,h3]
  omega

lemma term_prefix (n : ℕ) :
    term (4 * n) ≤ 1 ∧
    term (4 * n) + term (4 * n + 1) ≤ 1 ∧
    term (4 * n) + term (4 * n + 1) + term (4 * n + 2) ≤ 1 := by
  rcases tm_four n with ⟨h0,h1,h2,h3⟩
  have hb := tm_bounds n
  have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold term
  rw [h0,h1,h2]
  omega

lemma residue_four (n : ℕ) : residue (4 * n) = 3 * residue n - total n := by
  induction n with
  | zero => simp [residue,total]
  | succ n ih =>
    have he : 4 * (n + 1) = (((4 * n + 1) + 1) + 1) + 1 := by omega
    rw [he, residue_succ, residue_succ, residue_succ, residue_succ,
      residue_succ, total_succ, ih]
    have hb := term_block n
    omega

lemma residue_negative (n : ℕ) (hn : 2 ≤ n) : residue n ≤ -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 8
    · interval_cases n <;> norm_num [residue,term,tm,Finset.sum_range_succ] at *
    · have hk : 2 ≤ n / 4 := by omega
      have hklt : n / 4 < n := by omega
      have hi := ih (n / 4) hklt hk
      have ht := (total_bounds (n / 4)).1
      have hf := residue_four (n / 4)
      rcases term_prefix (n / 4) with ⟨h0,h1,h2⟩
      have hm : n % 4 < 4 := Nat.mod_lt _ (by decide)
      have he : n = 4 * (n / 4) + n % 4 := by omega
      interval_cases hr : n % 4
      · have he' : n = 4 * (n / 4) := by omega
        rw [he']
        omega
      · have he' : n = 4 * (n / 4) + 1 := by omega
        rw [he', residue_succ]
        omega
      · have he' : n = (4 * (n / 4) + 1) + 1 := by omega
        rw [he', residue_succ, residue_succ]
        omega
      · have he' : n = ((4 * (n / 4) + 1) + 1) + 1 := by omega
        rw [he', residue_succ, residue_succ, residue_succ]
        omega

end OMA.A027699Proof

namespace OMA.A027699Proof

open Finset

def aterm (n : ℕ) : ℤ :=
  if n % 6 = 1 ∨ n % 6 = 5 then -tm n else 0

def ambient (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, aterm k

lemma aterm_even (n : ℕ) : aterm (2 * n) = 0 := by
  unfold aterm
  split_ifs <;> omega

lemma aterm_odd (n : ℕ) : aterm (2 * n + 1) = tm n - term n := by
  unfold aterm term
  rw [tm_odd]
  split_ifs <;> omega

lemma ambient_succ (n : ℕ) : ambient (n + 1) = ambient n + aterm n := by
  simp [ambient, Finset.sum_range_succ]

lemma ambient_even (n : ℕ) : ambient (2 * n) = total n - residue n := by
  induction n with
  | zero => simp [ambient, total, residue]
  | succ n ih =>
    have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [he, ambient_succ, ambient_succ, ih, aterm_even, aterm_odd,
      total_succ, residue_succ]
    omega

lemma ambient_eq (n : ℕ) : ambient n = total (n / 2) - residue (n / 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = 2 * (n / 2) := by omega
    calc
      ambient n = ambient (2 * (n / 2)) := congrArg ambient hn
      _ = total (n / 2) - residue (n / 2) := ambient_even _
  · have hn : n = 2 * (n / 2) + 1 := by omega
    calc
      ambient n = ambient (2 * (n / 2) + 1) := congrArg ambient hn
      _ = total (n / 2) - residue (n / 2) := by
        rw [ambient_succ, ambient_even, aterm_even, add_zero]

lemma sign_eq (n : ℕ) :
    (if (Nat.digits 2 n).sum % 2 = 1 then (1 : ℤ) else -1) = -tm n := by
  have hm : (Nat.digits 2 n).sum % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold tm
  split_ifs <;> omega

lemma original_eq (m : ℕ) :
    (∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if (Nat.digits 2 n).sum % 2 = 1 then (1 : ℤ) else -1) = ambient (m + 1) := by
  rw [Finset.sum_filter]
  unfold ambient
  apply Finset.sum_congr rfl
  intro n hn
  simp only [aterm, sign_eq]

theorem h1_core (m : ℕ) (hm : 32 ≤ m) :
    0 ≤ ∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if (Nat.digits 2 n).sum % 2 = 1 then (1 : ℤ) else -1 := by
  rw [original_eq, ambient_eq]
  have ht := (total_bounds ((m + 1) / 2)).1
  have hg := residue_negative ((m + 1) / 2) (by omega)
  omega

end OMA.A027699Proof


theorem OMA.solution : OMA.R_oeis_a027699_R1.H1 := by
  intro m hm
  convert OMA.A027699Proof.h1_core m hm using 1
  simp only [OMA.S_oeis_a027699.s2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> simp_all
