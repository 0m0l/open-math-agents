import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R3.H3.R2.H4: Shannon counting. Every table accepted by p is
-- computed by a circuit decoded from a finite code (length, padded gate array, output index);
-- there are at most (t+1)(16N^2)^t N codes with t = 2^m, N = qm + t, far fewer than 2^(2^(qm))/2.

open Finset
open scoped BigOperators

private lemma bits_exist : ∀ n j : ℕ, j < 2^n → ∃ x : List Bool, x.length = n ∧
    x.foldl (fun a b => 2*a + cond b 1 0) 0 = j := by
  intro n
  induction n with
  | zero => intro j hj; exact ⟨[], rfl, by simp at hj ⊢; omega⟩
  | succ n ih =>
    intro j hj
    obtain ⟨x, hx, hf⟩ := ih (j/2) (by rw [pow_succ] at hj; omega)
    refine ⟨x ++ [decide (j % 2 = 1)], by simp [hx], ?_⟩
    rw [List.foldl_append, hf]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

private lemma growth (q : ℕ) : ∀ m, 4*q+20 ≤ m → q*m + 4*m + 20 ≤ 2^m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := Nat.lt_two_pow_self (n := 2*q+10)
    have h2 : 2^(4*q+20) = 2^(2*q+10) * 2^(2*q+10) := by rw [← pow_add]; ring_nf
    rw [h2]
    nlinarith
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

private lemma arith (q m : ℕ) (hq : 2 ≤ q) (hm : 4*q+20 ≤ m) :
    2 * ((2^m+1) * (16*(q*m+2^m)*(q*m+2^m))^(2^m) * (q*m+2^m)) ≤ 2^(2^(q*m)) := by
  have hg := growth q m hm
  set t := 2^m with ht
  have hN : q*m + t ≤ 2*t := by omega
  have h1 : (16*(q*m+t)*(q*m+t))^t ≤ (2^(6+2*m))^t := by
    apply Nat.pow_le_pow_left
    have e : 2^(6+2*m) = 64*t*t := by rw [ht]; ring
    rw [e]
    nlinarith [Nat.mul_le_mul hN hN]
  have h2 : 2 * ((t+1) * (16*(q*m+t)*(q*m+t))^t * (q*m+t)) ≤
      2 * ((2*t) * (2^(6+2*m))^t * (2*t)) := by
    gcongr <;> omega
  refine h2.trans ?_
  have h3 : 2 * ((2*t) * (2^(6+2*m))^t * (2*t)) = 2^(3+2*m+(6+2*m)*t) := by
    rw [ht]; rw [← pow_mul]; ring_nf
  rw [h3]
  apply Nat.pow_le_pow_right (by norm_num)
  have h4 : t * t ≤ 2^(q*m) := by
    rw [ht, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    nlinarith
  nlinarith


theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H4 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2.H4
  intro C ok run q hq
  classical
  refine ⟨4*q+20, fun m hm => ?_⟩
  intro n p hp
  set t := 2^m with ht
  have htpos : 0 < t := by positivity
  set N := n + t with hN
  -- codes
  let decode : Fin (t+1) × (Fin t → (Bool → Bool → Bool) × Fin N × Fin N) × Fin N → C :=
    fun k => (List.ofFn (fun i : Fin k.1.val =>
      let g := k.2.1 ⟨i.val, by have := k.1.isLt; omega⟩
      (g.1, g.2.1.val, g.2.2.val)), k.2.2.val)
  have hsurj : ∀ c : C, ok n c → c.1.length ≤ t → ∃ k, decode k = c := by
    intro c hc hl
    refine ⟨(⟨c.1.length, by omega⟩, fun i => if h : i.val < c.1.length then
      (c.1[i.val].1, ⟨c.1[i.val].2.1, (by have := (hc.2 i.val h).1; omega)⟩,
        ⟨c.1[i.val].2.2, (by have := (hc.2 i.val h).2; omega)⟩)
      else (fun _ _ => false, ⟨0, (by omega)⟩, ⟨0, (by omega)⟩), ⟨c.2, (by have := hc.1; omega)⟩), ?_⟩
    obtain ⟨l, o⟩ := c
    refine Prod.ext ?_ rfl
    apply List.ext_getElem (by simp [decode])
    intro i h1 h2
    have hi : i < l.length := h2
    simp [decode, List.getElem_ofFn, hi]
  have hbits : ∀ j : Fin (2^n), ∃ x : List Bool, x.length = n ∧
      x.foldl (fun a b => 2*a + cond b 1 0) 0 = j.val := fun j => bits_exist n j.val j.isLt
  choose bits hbl hbv using hbits
  -- injection from true tables into circuits
  let A := (Finset.univ : Finset (Fin (2^n) → Bool)).filter (fun w => p (List.ofFn w) = true)
  have hcirc : ∀ w ∈ A, ∃ c : C, ok n c ∧ c.1.length ≤ t ∧ ∀ j, run c (bits j) = w j := by
    intro w hw
    obtain ⟨c, hc, hl, hr⟩ := hp (List.ofFn w) (by simp) (by simpa [A] using hw)
    refine ⟨c, hc, hl, fun j => ?_⟩
    rw [hr _ (hbl j), hbv j]
    simp
  have hcard : A.card ≤ (Finset.univ.image decode).card := by
    classical
    let f : (Fin (2^n) → Bool) → C := fun w =>
      if h : w ∈ A then Classical.choose (hcirc w h) else ([], 0)
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      have := Classical.choose_spec (hcirc w hw)
      obtain ⟨k, hk⟩ := hsurj _ this.1 this.2.1
      simp only [f, dif_pos hw, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      refine ⟨k, ?_⟩
      rw [hk]
      split_ifs with h
      · rfl
      · exact (h (by simpa using hw)).elim
    · intro w hw w' hw' he
      have hs := Classical.choose_spec (hcirc w hw)
      have hs' := Classical.choose_spec (hcirc w' hw')
      simp only [f, dif_pos (show w ∈ A from hw), dif_pos (show w' ∈ A from hw')] at he
      funext j
      rw [← hs.2.2 j, ← hs'.2.2 j, he]
  have hcard2 : (Finset.univ.image decode).card ≤ (t+1) * (16*N*N)^t * N := by
    refine (Finset.card_image_le).trans ?_
    simp [Fintype.card_prod, Fintype.card_fun]
    apply le_of_eq; ring
  have har := arith q m hq hm
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ w : Fin (2^n) → Bool, ((p (List.ofFn w)).toNat : ℝ)) = A.card := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    cases p (List.ofFn w) <;> simp
  rw [hsum]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [div_le_iff₀ (by positivity)]
  have har' : 2 * ((t+1)*(16*N*N)^t*N) ≤ 2^(2^n) := har
  have : 2 * A.card ≤ 2^(2^n) := by
    have := hcard.trans hcard2
    omega
  have h' : (2 * A.card : ℝ) ≤ 2^(2^n) := by exact_mod_cast this
  push_cast
  linarith
