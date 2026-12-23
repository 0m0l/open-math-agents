import OMAReductions.R_oeis_a085574_R1
import Mathlib

namespace OMA.R_oeis_a085574_R1.H1p

open OMA.S_oeis_a085574

def palB (m : ℕ) : Bool := (Nat.digits 10 m).reverse == Nat.digits 10 m

def chk (n : ℕ) : Bool := !palB (n * (n + 1) * (n + 2)) && !palB (n * (n + 1) * (n + 2) + 1)

lemma nines (d : ℕ) : Nat.ofDigits 10 (List.replicate d 9) + 1 = 10 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma pal_nines (d : ℕ) (_hd : 0 < d) : IsPalindrome (Nat.ofDigits 10 (List.replicate d 9)) := by
  unfold IsPalindrome
  rw [Nat.digits_ofDigits 10 (by norm_num) _ (by intro l hl; rw [List.eq_of_mem_replicate hl]; norm_num)
    (by intro h; simp [List.getLast_replicate])]
  simp

lemma nonempty (N : ℕ) : {k : ℕ | IsPalindrome (N + k)}.Nonempty := by
  have h1 : N < 10 ^ N := Nat.lt_pow_self (by norm_num)
  have := nines (N + 1)
  have h2 : 10 ^ N ≤ 10 ^ (N+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨Nat.ofDigits 10 (List.replicate (N+1) 9) - N, ?_⟩
  have : N + (Nat.ofDigits 10 (List.replicate (N+1) 9) - N) = Nat.ofDigits 10 (List.replicate (N+1) 9) := by omega
  show IsPalindrome (N + _)
  rw [this]; exact pal_nines _ (by omega)

lemma chk_sound (n : ℕ) (h : chk n = true) : 1 < a n := by
  by_contra hc
  have hm := Nat.sInf_mem (nonempty (n * (n + 1) * (n + 2)))
  change IsPalindrome (n * (n + 1) * (n + 2) + a n) at hm
  simp only [chk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h0, h1⟩ := h
  have : a n = 0 ∨ a n = 1 := by omega
  rcases this with e | e
  · rw [e, Nat.add_zero] at hm; unfold IsPalindrome at hm
    simp only [palB, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h0
    exact h0 hm
  · rw [e] at hm; unfold IsPalindrome at hm
    simp only [palB, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
    exact h1 hm

set_option maxRecDepth 100000 in
lemma c0 : ∀ n ∈ List.range' 109 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c1 : ∀ n ∈ List.range' 609 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : ∀ n ∈ List.range' 1109 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : ∀ n ∈ List.range' 1609 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : ∀ n ∈ List.range' 2109 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : ∀ n ∈ List.range' 2609 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c6 : ∀ n ∈ List.range' 3109 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c7 : ∀ n ∈ List.range' 3609 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c8 : ∀ n ∈ List.range' 4109 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c9 : ∀ n ∈ List.range' 4609 392, chk n = true := by decide +kernel

lemma all (n : ℕ) (h1 : 108 < n) (h2 : n ≤ 5000) : chk n = true := by
  have : n ∈ List.range' 109 500 ∨ n ∈ List.range' 609 500 ∨ n ∈ List.range' 1109 500 ∨ n ∈ List.range' 1609 500 ∨ n ∈ List.range' 2109 500 ∨ n ∈ List.range' 2609 500 ∨ n ∈ List.range' 3109 500 ∨ n ∈ List.range' 3609 500 ∨ n ∈ List.range' 4109 500 ∨ n ∈ List.range' 4609 392 := by
    simp only [List.mem_range'_1]; omega
  rcases this with h | h | h | h | h | h | h | h | h | h
  exacts [c0 n h, c1 n h, c2 n h, c3 n h, c4 n h, c5 n h, c6 n h, c7 n h, c8 n h, c9 n h]

end OMA.R_oeis_a085574_R1.H1p

theorem OMA.solution : OMA.R_oeis_a085574_R1.H1 := by
  intro n h1 h2
  exact OMA.R_oeis_a085574_R1.H1p.chk_sound n (OMA.R_oeis_a085574_R1.H1p.all n h1 h2)
