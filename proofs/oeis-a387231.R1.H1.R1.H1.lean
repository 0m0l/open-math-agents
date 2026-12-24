import OMAReductions.R_oeis_a387231_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A387231Finite
open OMA.S_oeis_a387231

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| mask xs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask_spec (l : List ℕ) (m : ℕ) : (mask l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, ih]
    tauto

private def ok (b cur prev m : ℕ) : Bool :=
  decide (0 < m ∧ b.testBit m = false ∧
    ((prev < cur ∧ 1 < Nat.gcd m cur) ∨ (cur < prev ∧ Nat.gcd m cur = 1)))

private def valid (b cur prev n : ℕ) : Bool :=
  ok b cur prev n && (List.range n).all (fun m => !(ok b cur prev m))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok_spec (l : List ℕ) (m : ℕ) :
    ok (mask l) (l.headD 0) (l.getD 1 0) m = true ↔
      0 < m ∧ m ∉ l ∧
        ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
         (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1)) := by
  simp only [ok, decide_eq_true_eq]
  have h : (mask l).testBit m = false ↔ m ∉ l := by
    rw [← mask_spec]
    cases (mask l).testBit m <;> simp
  rw [h]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem next_eq (l : List ℕ) (n : ℕ)
    (h : valid (mask l) (l.headD 0) (l.getD 1 0) n = true) : next l = n := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  have hn := (ok_spec l n).mp h.1
  have hm (m : ℕ) (hm : m < n) : ok (mask l) (l.headD 0) (l.getD 1 0) m = false := by
    have ht := h.2 m (List.mem_range.mpr hm)
    simpa using ht
  unfold next
  apply le_antisymm (Nat.sInf_le hn)
  apply le_csInf ⟨n, hn⟩
  intro m hm'
  by_contra! hmn
  have ht := (ok_spec l m).mpr hm'
  rw [hm m hmn] at ht
  contradiction


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self] <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem next_mask (l : List ℕ) (b cur prev n : ℕ)
    (hb : mask l = b) (hc : l.headD 0 = cur) (hp : l.getD 1 0 = prev)
    (hv : valid b cur prev n = true) : next l = n := by
  apply next_eq l n
  simpa only [hb, hc, hp] using hv

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step0 : next (terms 0) = 4 := by
  apply next_eq
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask0 : mask (terms 0) = 6 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head0 : (terms 0).headD 0 = 2 := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev0 : (terms 0).getD 1 0 = 1 := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask1 : mask (terms 1) = 22 := by
  rw [terms, step0]
  change 2 ^ 4 ||| mask (terms 0) = 22
  rw [mask0]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head1 : (terms 1).headD 0 = 4 := by rw [terms, step0]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev1 : (terms 1).getD 1 0 = 2 := by
  rw [terms, step0]
  change (terms 0).headD 0 = 2
  exact head0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step1 : next (terms 1) = 6 := by
  apply next_mask (terms 1) 22 4 2 6 mask1 head1 prev1
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask2 : mask (terms 2) = 86 := by
  rw [terms, step1]
  change 2 ^ 6 ||| mask (terms 1) = 86
  rw [mask1]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head2 : (terms 2).headD 0 = 6 := by rw [terms, step1]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev2 : (terms 2).getD 1 0 = 4 := by
  rw [terms, step1]
  change (terms 1).headD 0 = 4
  exact head1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step2 : next (terms 2) = 3 := by
  apply next_mask (terms 2) 86 6 4 3 mask2 head2 prev2
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask3 : mask (terms 3) = 94 := by
  rw [terms, step2]
  change 2 ^ 3 ||| mask (terms 2) = 94
  rw [mask2]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head3 : (terms 3).headD 0 = 3 := by rw [terms, step2]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev3 : (terms 3).getD 1 0 = 6 := by
  rw [terms, step2]
  change (terms 2).headD 0 = 6
  exact head2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step3 : next (terms 3) = 5 := by
  apply next_mask (terms 3) 94 3 6 5 mask3 head3 prev3
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask4 : mask (terms 4) = 126 := by
  rw [terms, step3]
  change 2 ^ 5 ||| mask (terms 3) = 126
  rw [mask3]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head4 : (terms 4).headD 0 = 5 := by rw [terms, step3]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev4 : (terms 4).getD 1 0 = 3 := by
  rw [terms, step3]
  change (terms 3).headD 0 = 3
  exact head3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step4 : next (terms 4) = 10 := by
  apply next_mask (terms 4) 126 5 3 10 mask4 head4 prev4
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask5 : mask (terms 5) = 1150 := by
  rw [terms, step4]
  change 2 ^ 10 ||| mask (terms 4) = 1150
  rw [mask4]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head5 : (terms 5).headD 0 = 10 := by rw [terms, step4]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev5 : (terms 5).getD 1 0 = 5 := by
  rw [terms, step4]
  change (terms 4).headD 0 = 5
  exact head4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step5 : next (terms 5) = 8 := by
  apply next_mask (terms 5) 1150 10 5 8 mask5 head5 prev5
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask6 : mask (terms 6) = 1406 := by
  rw [terms, step5]
  change 2 ^ 8 ||| mask (terms 5) = 1406
  rw [mask5]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head6 : (terms 6).headD 0 = 8 := by rw [terms, step5]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev6 : (terms 6).getD 1 0 = 10 := by
  rw [terms, step5]
  change (terms 5).headD 0 = 10
  exact head5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step6 : next (terms 6) = 7 := by
  apply next_mask (terms 6) 1406 8 10 7 mask6 head6 prev6
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask7 : mask (terms 7) = 1534 := by
  rw [terms, step6]
  change 2 ^ 7 ||| mask (terms 6) = 1534
  rw [mask6]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head7 : (terms 7).headD 0 = 7 := by rw [terms, step6]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev7 : (terms 7).getD 1 0 = 8 := by
  rw [terms, step6]
  change (terms 6).headD 0 = 8
  exact head6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step7 : next (terms 7) = 9 := by
  apply next_mask (terms 7) 1534 7 8 9 mask7 head7 prev7
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask8 : mask (terms 8) = 2046 := by
  rw [terms, step7]
  change 2 ^ 9 ||| mask (terms 7) = 2046
  rw [mask7]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head8 : (terms 8).headD 0 = 9 := by rw [terms, step7]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev8 : (terms 8).getD 1 0 = 7 := by
  rw [terms, step7]
  change (terms 7).headD 0 = 7
  exact head7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step8 : next (terms 8) = 12 := by
  apply next_mask (terms 8) 2046 9 7 12 mask8 head8 prev8
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask9 : mask (terms 9) = 6142 := by
  rw [terms, step8]
  change 2 ^ 12 ||| mask (terms 8) = 6142
  rw [mask8]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head9 : (terms 9).headD 0 = 12 := by rw [terms, step8]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev9 : (terms 9).getD 1 0 = 9 := by
  rw [terms, step8]
  change (terms 8).headD 0 = 9
  exact head8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step9 : next (terms 9) = 14 := by
  apply next_mask (terms 9) 6142 12 9 14 mask9 head9 prev9
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask10 : mask (terms 10) = 22526 := by
  rw [terms, step9]
  change 2 ^ 14 ||| mask (terms 9) = 22526
  rw [mask9]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head10 : (terms 10).headD 0 = 14 := by rw [terms, step9]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev10 : (terms 10).getD 1 0 = 12 := by
  rw [terms, step9]
  change (terms 9).headD 0 = 12
  exact head9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step10 : next (terms 10) = 16 := by
  apply next_mask (terms 10) 22526 14 12 16 mask10 head10 prev10
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask11 : mask (terms 11) = 88062 := by
  rw [terms, step10]
  change 2 ^ 16 ||| mask (terms 10) = 88062
  rw [mask10]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head11 : (terms 11).headD 0 = 16 := by rw [terms, step10]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev11 : (terms 11).getD 1 0 = 14 := by
  rw [terms, step10]
  change (terms 10).headD 0 = 14
  exact head10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step11 : next (terms 11) = 18 := by
  apply next_mask (terms 11) 88062 16 14 18 mask11 head11 prev11
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask12 : mask (terms 12) = 350206 := by
  rw [terms, step11]
  change 2 ^ 18 ||| mask (terms 11) = 350206
  rw [mask11]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head12 : (terms 12).headD 0 = 18 := by rw [terms, step11]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev12 : (terms 12).getD 1 0 = 16 := by
  rw [terms, step11]
  change (terms 11).headD 0 = 16
  exact head11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step12 : next (terms 12) = 15 := by
  apply next_mask (terms 12) 350206 18 16 15 mask12 head12 prev12
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask13 : mask (terms 13) = 382974 := by
  rw [terms, step12]
  change 2 ^ 15 ||| mask (terms 12) = 382974
  rw [mask12]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head13 : (terms 13).headD 0 = 15 := by rw [terms, step12]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev13 : (terms 13).getD 1 0 = 18 := by
  rw [terms, step12]
  change (terms 12).headD 0 = 18
  exact head12
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step13 : next (terms 13) = 11 := by
  apply next_mask (terms 13) 382974 15 18 11 mask13 head13 prev13
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask14 : mask (terms 14) = 385022 := by
  rw [terms, step13]
  change 2 ^ 11 ||| mask (terms 13) = 385022
  rw [mask13]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head14 : (terms 14).headD 0 = 11 := by rw [terms, step13]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev14 : (terms 14).getD 1 0 = 15 := by
  rw [terms, step13]
  change (terms 13).headD 0 = 15
  exact head13
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step14 : next (terms 14) = 13 := by
  apply next_mask (terms 14) 385022 11 15 13 mask14 head14 prev14
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask15 : mask (terms 15) = 393214 := by
  rw [terms, step14]
  change 2 ^ 13 ||| mask (terms 14) = 393214
  rw [mask14]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head15 : (terms 15).headD 0 = 13 := by rw [terms, step14]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev15 : (terms 15).getD 1 0 = 11 := by
  rw [terms, step14]
  change (terms 14).headD 0 = 11
  exact head14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step15 : next (terms 15) = 26 := by
  apply next_mask (terms 15) 393214 13 11 26 mask15 head15 prev15
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask16 : mask (terms 16) = 67502078 := by
  rw [terms, step15]
  change 2 ^ 26 ||| mask (terms 15) = 67502078
  rw [mask15]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head16 : (terms 16).headD 0 = 26 := by rw [terms, step15]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev16 : (terms 16).getD 1 0 = 13 := by
  rw [terms, step15]
  change (terms 15).headD 0 = 13
  exact head15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step16 : next (terms 16) = 20 := by
  apply next_mask (terms 16) 67502078 26 13 20 mask16 head16 prev16
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask17 : mask (terms 17) = 68550654 := by
  rw [terms, step16]
  change 2 ^ 20 ||| mask (terms 16) = 68550654
  rw [mask16]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head17 : (terms 17).headD 0 = 20 := by rw [terms, step16]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev17 : (terms 17).getD 1 0 = 26 := by
  rw [terms, step16]
  change (terms 16).headD 0 = 26
  exact head16
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step17 : next (terms 17) = 17 := by
  apply next_mask (terms 17) 68550654 20 26 17 mask17 head17 prev17
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask18 : mask (terms 18) = 68681726 := by
  rw [terms, step17]
  change 2 ^ 17 ||| mask (terms 17) = 68681726
  rw [mask17]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head18 : (terms 18).headD 0 = 17 := by rw [terms, step17]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev18 : (terms 18).getD 1 0 = 20 := by
  rw [terms, step17]
  change (terms 17).headD 0 = 20
  exact head17
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step18 : next (terms 18) = 19 := by
  apply next_mask (terms 18) 68681726 17 20 19 mask18 head18 prev18
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask19 : mask (terms 19) = 69206014 := by
  rw [terms, step18]
  change 2 ^ 19 ||| mask (terms 18) = 69206014
  rw [mask18]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head19 : (terms 19).headD 0 = 19 := by rw [terms, step18]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev19 : (terms 19).getD 1 0 = 17 := by
  rw [terms, step18]
  change (terms 18).headD 0 = 17
  exact head18
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step19 : next (terms 19) = 38 := by
  apply next_mask (terms 19) 69206014 19 17 38 mask19 head19 prev19
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask20 : mask (terms 20) = 274947112958 := by
  rw [terms, step19]
  change 2 ^ 38 ||| mask (terms 19) = 274947112958
  rw [mask19]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head20 : (terms 20).headD 0 = 38 := by rw [terms, step19]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev20 : (terms 20).getD 1 0 = 19 := by
  rw [terms, step19]
  change (terms 19).headD 0 = 19
  exact head19
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step20 : next (terms 20) = 22 := by
  apply next_mask (terms 20) 274947112958 38 19 22 mask20 head20 prev20
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask21 : mask (terms 21) = 274951307262 := by
  rw [terms, step20]
  change 2 ^ 22 ||| mask (terms 20) = 274951307262
  rw [mask20]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head21 : (terms 21).headD 0 = 22 := by rw [terms, step20]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev21 : (terms 21).getD 1 0 = 38 := by
  rw [terms, step20]
  change (terms 20).headD 0 = 38
  exact head20
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step21 : next (terms 21) = 21 := by
  apply next_mask (terms 21) 274951307262 22 38 21 mask21 head21 prev21
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask22 : mask (terms 22) = 274953404414 := by
  rw [terms, step21]
  change 2 ^ 21 ||| mask (terms 21) = 274953404414
  rw [mask21]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head22 : (terms 22).headD 0 = 21 := by rw [terms, step21]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev22 : (terms 22).getD 1 0 = 22 := by
  rw [terms, step21]
  change (terms 21).headD 0 = 22
  exact head21
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step22 : next (terms 22) = 23 := by
  apply next_mask (terms 22) 274953404414 21 22 23 mask22 head22 prev22
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask23 : mask (terms 23) = 274961793022 := by
  rw [terms, step22]
  change 2 ^ 23 ||| mask (terms 22) = 274961793022
  rw [mask22]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head23 : (terms 23).headD 0 = 23 := by rw [terms, step22]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev23 : (terms 23).getD 1 0 = 21 := by
  rw [terms, step22]
  change (terms 22).headD 0 = 21
  exact head22
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step23 : next (terms 23) = 46 := by
  apply next_mask (terms 23) 274961793022 23 21 46 mask23 head23 prev23
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask24 : mask (terms 24) = 70643705970686 := by
  rw [terms, step23]
  change 2 ^ 46 ||| mask (terms 23) = 70643705970686
  rw [mask23]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head24 : (terms 24).headD 0 = 46 := by rw [terms, step23]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev24 : (terms 24).getD 1 0 = 23 := by
  rw [terms, step23]
  change (terms 23).headD 0 = 23
  exact head23
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step24 : next (terms 24) = 24 := by
  apply next_mask (terms 24) 70643705970686 46 23 24 mask24 head24 prev24
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask25 : mask (terms 25) = 70643722747902 := by
  rw [terms, step24]
  change 2 ^ 24 ||| mask (terms 24) = 70643722747902
  rw [mask24]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head25 : (terms 25).headD 0 = 24 := by rw [terms, step24]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev25 : (terms 25).getD 1 0 = 46 := by
  rw [terms, step24]
  change (terms 24).headD 0 = 46
  exact head24
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step25 : next (terms 25) = 25 := by
  apply next_mask (terms 25) 70643722747902 24 46 25 mask25 head25 prev25
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask26 : mask (terms 26) = 70643756302334 := by
  rw [terms, step25]
  change 2 ^ 25 ||| mask (terms 25) = 70643756302334
  rw [mask25]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head26 : (terms 26).headD 0 = 25 := by rw [terms, step25]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev26 : (terms 26).getD 1 0 = 24 := by
  rw [terms, step25]
  change (terms 25).headD 0 = 24
  exact head25
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step26 : next (terms 26) = 30 := by
  apply next_mask (terms 26) 70643756302334 25 24 30 mask26 head26 prev26
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask27 : mask (terms 27) = 70644830044158 := by
  rw [terms, step26]
  change 2 ^ 30 ||| mask (terms 26) = 70644830044158
  rw [mask26]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head27 : (terms 27).headD 0 = 30 := by rw [terms, step26]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev27 : (terms 27).getD 1 0 = 25 := by
  rw [terms, step26]
  change (terms 26).headD 0 = 25
  exact head26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step27 : next (terms 27) = 27 := by
  apply next_mask (terms 27) 70644830044158 30 25 27 mask27 head27 prev27
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask28 : mask (terms 28) = 70644964261886 := by
  rw [terms, step27]
  change 2 ^ 27 ||| mask (terms 27) = 70644964261886
  rw [mask27]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head28 : (terms 28).headD 0 = 27 := by rw [terms, step27]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev28 : (terms 28).getD 1 0 = 30 := by
  rw [terms, step27]
  change (terms 27).headD 0 = 30
  exact head27
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step28 : next (terms 28) = 28 := by
  apply next_mask (terms 28) 70644964261886 27 30 28 mask28 head28 prev28
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask29 : mask (terms 29) = 70645232697342 := by
  rw [terms, step28]
  change 2 ^ 28 ||| mask (terms 28) = 70645232697342
  rw [mask28]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head29 : (terms 29).headD 0 = 28 := by rw [terms, step28]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev29 : (terms 29).getD 1 0 = 27 := by
  rw [terms, step28]
  change (terms 28).headD 0 = 27
  exact head28
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step29 : next (terms 29) = 32 := by
  apply next_mask (terms 29) 70645232697342 28 27 32 mask29 head29 prev29
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask30 : mask (terms 30) = 70649527664638 := by
  rw [terms, step29]
  change 2 ^ 32 ||| mask (terms 29) = 70649527664638
  rw [mask29]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head30 : (terms 30).headD 0 = 32 := by rw [terms, step29]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev30 : (terms 30).getD 1 0 = 28 := by
  rw [terms, step29]
  change (terms 29).headD 0 = 28
  exact head29
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step30 : next (terms 30) = 34 := by
  apply next_mask (terms 30) 70649527664638 32 28 34 mask30 head30 prev30
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask31 : mask (terms 31) = 70666707533822 := by
  rw [terms, step30]
  change 2 ^ 34 ||| mask (terms 30) = 70666707533822
  rw [mask30]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head31 : (terms 31).headD 0 = 34 := by rw [terms, step30]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev31 : (terms 31).getD 1 0 = 32 := by
  rw [terms, step30]
  change (terms 30).headD 0 = 32
  exact head30
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step31 : next (terms 31) = 36 := by
  apply next_mask (terms 31) 70666707533822 34 32 36 mask31 head31 prev31
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask32 : mask (terms 32) = 70735427010558 := by
  rw [terms, step31]
  change 2 ^ 36 ||| mask (terms 31) = 70735427010558
  rw [mask31]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head32 : (terms 32).headD 0 = 36 := by rw [terms, step31]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev32 : (terms 32).getD 1 0 = 34 := by
  rw [terms, step31]
  change (terms 31).headD 0 = 34
  exact head31
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step32 : next (terms 32) = 33 := by
  apply next_mask (terms 32) 70735427010558 36 34 33 mask32 head32 prev32
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask33 : mask (terms 33) = 70744016945150 := by
  rw [terms, step32]
  change 2 ^ 33 ||| mask (terms 32) = 70744016945150
  rw [mask32]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head33 : (terms 33).headD 0 = 33 := by rw [terms, step32]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev33 : (terms 33).getD 1 0 = 36 := by
  rw [terms, step32]
  change (terms 32).headD 0 = 36
  exact head32
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step33 : next (terms 33) = 29 := by
  apply next_mask (terms 33) 70744016945150 33 36 29 mask33 head33 prev33
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask34 : mask (terms 34) = 70744553816062 := by
  rw [terms, step33]
  change 2 ^ 29 ||| mask (terms 33) = 70744553816062
  rw [mask33]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head34 : (terms 34).headD 0 = 29 := by rw [terms, step33]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev34 : (terms 34).getD 1 0 = 33 := by
  rw [terms, step33]
  change (terms 33).headD 0 = 33
  exact head33
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step34 : next (terms 34) = 31 := by
  apply next_mask (terms 34) 70744553816062 29 33 31 mask34 head34 prev34
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask35 : mask (terms 35) = 70746701299710 := by
  rw [terms, step34]
  change 2 ^ 31 ||| mask (terms 34) = 70746701299710
  rw [mask34]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head35 : (terms 35).headD 0 = 31 := by rw [terms, step34]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev35 : (terms 35).getD 1 0 = 29 := by
  rw [terms, step34]
  change (terms 34).headD 0 = 29
  exact head34
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step35 : next (terms 35) = 62 := by
  apply next_mask (terms 35) 70746701299710 31 29 62 mask35 head35 prev35
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask36 : mask (terms 36) = 4611756765128687614 := by
  rw [terms, step35]
  change 2 ^ 62 ||| mask (terms 35) = 4611756765128687614
  rw [mask35]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head36 : (terms 36).headD 0 = 62 := by rw [terms, step35]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev36 : (terms 36).getD 1 0 = 31 := by
  rw [terms, step35]
  change (terms 35).headD 0 = 31
  exact head35
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step36 : next (terms 36) = 40 := by
  apply next_mask (terms 36) 4611756765128687614 62 31 40 mask36 head36 prev36
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask37 : mask (terms 37) = 4611757864640315390 := by
  rw [terms, step36]
  change 2 ^ 40 ||| mask (terms 36) = 4611757864640315390
  rw [mask36]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head37 : (terms 37).headD 0 = 40 := by rw [terms, step36]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev37 : (terms 37).getD 1 0 = 62 := by
  rw [terms, step36]
  change (terms 36).headD 0 = 62
  exact head36
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step37 : next (terms 37) = 37 := by
  apply next_mask (terms 37) 4611757864640315390 40 62 37 mask37 head37 prev37
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask38 : mask (terms 38) = 4611758002079268862 := by
  rw [terms, step37]
  change 2 ^ 37 ||| mask (terms 37) = 4611758002079268862
  rw [mask37]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head38 : (terms 38).headD 0 = 37 := by rw [terms, step37]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev38 : (terms 38).getD 1 0 = 40 := by
  rw [terms, step37]
  change (terms 37).headD 0 = 40
  exact head37
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step38 : next (terms 38) = 35 := by
  apply next_mask (terms 38) 4611758002079268862 37 40 35 mask38 head38 prev38
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask39 : mask (terms 39) = 4611758036439007230 := by
  rw [terms, step38]
  change 2 ^ 35 ||| mask (terms 38) = 4611758036439007230
  rw [mask38]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head39 : (terms 39).headD 0 = 35 := by rw [terms, step38]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev39 : (terms 39).getD 1 0 = 37 := by
  rw [terms, step38]
  change (terms 38).headD 0 = 37
  exact head38
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step39 : next (terms 39) = 39 := by
  apply next_mask (terms 39) 4611758036439007230 35 37 39 mask39 head39 prev39
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask40 : mask (terms 40) = 4611758586194821118 := by
  rw [terms, step39]
  change 2 ^ 39 ||| mask (terms 39) = 4611758586194821118
  rw [mask39]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head40 : (terms 40).headD 0 = 39 := by rw [terms, step39]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev40 : (terms 40).getD 1 0 = 35 := by
  rw [terms, step39]
  change (terms 39).headD 0 = 35
  exact head39
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step40 : next (terms 40) = 42 := by
  apply next_mask (terms 40) 4611758586194821118 39 35 42 mask40 head40 prev40
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask41 : mask (terms 41) = 4611762984241332222 := by
  rw [terms, step40]
  change 2 ^ 42 ||| mask (terms 40) = 4611762984241332222
  rw [mask40]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head41 : (terms 41).headD 0 = 42 := by rw [terms, step40]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev41 : (terms 41).getD 1 0 = 39 := by
  rw [terms, step40]
  change (terms 40).headD 0 = 39
  exact head40
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step41 : next (terms 41) = 44 := by
  apply next_mask (terms 41) 4611762984241332222 42 39 44 mask41 head41 prev41
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask42 : mask (terms 42) = 4611780576427376638 := by
  rw [terms, step41]
  change 2 ^ 44 ||| mask (terms 41) = 4611780576427376638
  rw [mask41]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head42 : (terms 42).headD 0 = 44 := by rw [terms, step41]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev42 : (terms 42).getD 1 0 = 42 := by
  rw [terms, step41]
  change (terms 41).headD 0 = 42
  exact head41
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step42 : next (terms 42) = 48 := by
  apply next_mask (terms 42) 4611780576427376638 44 42 48 mask42 head42 prev42
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask43 : mask (terms 43) = 4612062051404087294 := by
  rw [terms, step42]
  change 2 ^ 48 ||| mask (terms 42) = 4612062051404087294
  rw [mask42]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head43 : (terms 43).headD 0 = 48 := by rw [terms, step42]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev43 : (terms 43).getD 1 0 = 44 := by
  rw [terms, step42]
  change (terms 42).headD 0 = 44
  exact head42
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step43 : next (terms 43) = 45 := by
  apply next_mask (terms 43) 4612062051404087294 48 44 45 mask43 head43 prev43
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask44 : mask (terms 44) = 4612097235776176126 := by
  rw [terms, step43]
  change 2 ^ 45 ||| mask (terms 43) = 4612097235776176126
  rw [mask43]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head44 : (terms 44).headD 0 = 45 := by rw [terms, step43]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev44 : (terms 44).getD 1 0 = 48 := by
  rw [terms, step43]
  change (terms 43).headD 0 = 48
  exact head43
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step44 : next (terms 44) = 41 := by
  apply next_mask (terms 44) 4612097235776176126 45 48 41 mask44 head44 prev44
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask45 : mask (terms 45) = 4612099434799431678 := by
  rw [terms, step44]
  change 2 ^ 41 ||| mask (terms 44) = 4612099434799431678
  rw [mask44]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head45 : (terms 45).headD 0 = 41 := by rw [terms, step44]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev45 : (terms 45).getD 1 0 = 45 := by
  rw [terms, step44]
  change (terms 44).headD 0 = 45
  exact head44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step45 : next (terms 45) = 43 := by
  apply next_mask (terms 45) 4612099434799431678 41 45 43 mask45 head45 prev45
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask46 : mask (terms 46) = 4612108230892453886 := by
  rw [terms, step45]
  change 2 ^ 43 ||| mask (terms 45) = 4612108230892453886
  rw [mask45]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head46 : (terms 46).headD 0 = 43 := by rw [terms, step45]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev46 : (terms 46).getD 1 0 = 41 := by
  rw [terms, step45]
  change (terms 45).headD 0 = 41
  exact head45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step46 : next (terms 46) = 86 := by
  apply next_mask (terms 46) 4612108230892453886 43 41 86 mask46 head46 prev46
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask47 : mask (terms 47) = 77371257067444498073649150 := by
  rw [terms, step46]
  change 2 ^ 86 ||| mask (terms 46) = 77371257067444498073649150
  rw [mask46]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head47 : (terms 47).headD 0 = 86 := by rw [terms, step46]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev47 : (terms 47).getD 1 0 = 43 := by
  rw [terms, step46]
  change (terms 46).headD 0 = 43
  exact head46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step47 : next (terms 47) = 50 := by
  apply next_mask (terms 47) 77371257067444498073649150 86 43 50 mask47 head47 prev47
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask48 : mask (terms 48) = 77371257068570397980491774 := by
  rw [terms, step47]
  change 2 ^ 50 ||| mask (terms 47) = 77371257068570397980491774
  rw [mask47]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head48 : (terms 48).headD 0 = 50 := by rw [terms, step47]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev48 : (terms 48).getD 1 0 = 86 := by
  rw [terms, step47]
  change (terms 47).headD 0 = 86
  exact head47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step48 : next (terms 48) = 47 := by
  apply next_mask (terms 48) 77371257068570397980491774 50 86 47 mask48 head48 prev48
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask49 : mask (terms 49) = 77371257068711135468847102 := by
  rw [terms, step48]
  change 2 ^ 47 ||| mask (terms 48) = 77371257068711135468847102
  rw [mask48]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head49 : (terms 49).headD 0 = 47 := by rw [terms, step48]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev49 : (terms 49).getD 1 0 = 50 := by
  rw [terms, step48]
  change (terms 48).headD 0 = 50
  exact head48
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step49 : next (terms 49) = 49 := by
  apply next_mask (terms 49) 77371257068711135468847102 47 50 49 mask49 head49 prev49
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask50 : mask (terms 50) = 77371257069274085422268414 := by
  rw [terms, step49]
  change 2 ^ 49 ||| mask (terms 49) = 77371257069274085422268414
  rw [mask49]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head50 : (terms 50).headD 0 = 49 := by rw [terms, step49]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev50 : (terms 50).getD 1 0 = 47 := by
  rw [terms, step49]
  change (terms 49).headD 0 = 47
  exact head49
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step50 : next (terms 50) = 56 := by
  apply next_mask (terms 50) 77371257069274085422268414 49 47 56 mask50 head50 prev50
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask51 : mask (terms 51) = 77371257141331679460196350 := by
  rw [terms, step50]
  change 2 ^ 56 ||| mask (terms 50) = 77371257141331679460196350
  rw [mask50]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head51 : (terms 51).headD 0 = 56 := by rw [terms, step50]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev51 : (terms 51).getD 1 0 = 49 := by
  rw [terms, step50]
  change (terms 50).headD 0 = 49
  exact head50
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step51 : next (terms 51) = 52 := by
  apply next_mask (terms 51) 77371257141331679460196350 56 49 52 mask51 head51 prev51
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask52 : mask (terms 52) = 77371257145835279087566846 := by
  rw [terms, step51]
  change 2 ^ 52 ||| mask (terms 51) = 77371257145835279087566846
  rw [mask51]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head52 : (terms 52).headD 0 = 52 := by rw [terms, step51]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev52 : (terms 52).getD 1 0 = 56 := by
  rw [terms, step51]
  change (terms 51).headD 0 = 56
  exact head51
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step52 : next (terms 52) = 51 := by
  apply next_mask (terms 52) 77371257145835279087566846 52 56 51 mask52 head52 prev52
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask53 : mask (terms 53) = 77371257148087078901252094 := by
  rw [terms, step52]
  change 2 ^ 51 ||| mask (terms 52) = 77371257148087078901252094
  rw [mask52]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head53 : (terms 53).headD 0 = 51 := by rw [terms, step52]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev53 : (terms 53).getD 1 0 = 52 := by
  rw [terms, step52]
  change (terms 52).headD 0 = 52
  exact head52
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step53 : next (terms 53) = 53 := by
  apply next_mask (terms 53) 77371257148087078901252094 51 52 53 mask53 head53 prev53
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask54 : mask (terms 54) = 77371257157094278155993086 := by
  rw [terms, step53]
  change 2 ^ 53 ||| mask (terms 53) = 77371257157094278155993086
  rw [mask53]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head54 : (terms 54).headD 0 = 53 := by rw [terms, step53]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev54 : (terms 54).getD 1 0 = 51 := by
  rw [terms, step53]
  change (terms 53).headD 0 = 51
  exact head53
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step54 : next (terms 54) = 106 := by
  apply next_mask (terms 54) 77371257157094278155993086 53 51 106 mask54 head54 prev54
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask55 : mask (terms 55) = 81129715785863838790067161137150 := by
  rw [terms, step54]
  change 2 ^ 106 ||| mask (terms 54) = 81129715785863838790067161137150
  rw [mask54]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head55 : (terms 55).headD 0 = 106 := by rw [terms, step54]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev55 : (terms 55).getD 1 0 = 53 := by
  rw [terms, step54]
  change (terms 54).headD 0 = 53
  exact head54
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step55 : next (terms 55) = 54 := by
  apply next_mask (terms 55) 81129715785863838790067161137150 106 53 54 mask55 head55 prev55
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask56 : mask (terms 56) = 81129715785863856804465670619134 := by
  rw [terms, step55]
  change 2 ^ 54 ||| mask (terms 55) = 81129715785863856804465670619134
  rw [mask55]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head56 : (terms 56).headD 0 = 54 := by rw [terms, step55]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev56 : (terms 56).getD 1 0 = 106 := by
  rw [terms, step55]
  change (terms 55).headD 0 = 106
  exact head55
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step56 : next (terms 56) = 55 := by
  apply next_mask (terms 56) 81129715785863856804465670619134 54 106 55 mask56 head56 prev56
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask57 : mask (terms 57) = 81129715785863892833262689583102 := by
  rw [terms, step56]
  change 2 ^ 55 ||| mask (terms 56) = 81129715785863892833262689583102
  rw [mask56]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head57 : (terms 57).headD 0 = 55 := by rw [terms, step56]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev57 : (terms 57).getD 1 0 = 54 := by
  rw [terms, step56]
  change (terms 56).headD 0 = 54
  exact head56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step57 : next (terms 57) = 60 := by
  apply next_mask (terms 57) 81129715785863892833262689583102 55 54 60 mask57 head57 prev57
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask58 : mask (terms 58) = 81129715785865045754767296430078 := by
  rw [terms, step57]
  change 2 ^ 60 ||| mask (terms 57) = 81129715785865045754767296430078
  rw [mask57]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head58 : (terms 58).headD 0 = 60 := by rw [terms, step57]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev58 : (terms 58).getD 1 0 = 55 := by
  rw [terms, step57]
  change (terms 57).headD 0 = 55
  exact head57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step58 : next (terms 58) = 57 := by
  apply next_mask (terms 58) 81129715785865045754767296430078 60 55 57 mask58 head58 prev58
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask59 : mask (terms 59) = 81129715785865189869955372285950 := by
  rw [terms, step58]
  change 2 ^ 57 ||| mask (terms 58) = 81129715785865189869955372285950
  rw [mask58]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head59 : (terms 59).headD 0 = 57 := by rw [terms, step58]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev59 : (terms 59).getD 1 0 = 60 := by
  rw [terms, step58]
  change (terms 58).headD 0 = 60
  exact head58
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step59 : next (terms 59) = 58 := by
  apply next_mask (terms 59) 81129715785865189869955372285950 57 60 58 mask59 head59 prev59
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask60 : mask (terms 60) = 81129715785865478100331523997694 := by
  rw [terms, step59]
  change 2 ^ 58 ||| mask (terms 59) = 81129715785865478100331523997694
  rw [mask59]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head60 : (terms 60).headD 0 = 58 := by rw [terms, step59]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev60 : (terms 60).getD 1 0 = 57 := by
  rw [terms, step59]
  change (terms 59).headD 0 = 57
  exact head59
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step60 : next (terms 60) = 64 := by
  apply next_mask (terms 60) 81129715785865478100331523997694 58 57 64 mask60 head60 prev60
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask61 : mask (terms 61) = 81129715785883924844405233549310 := by
  rw [terms, step60]
  change 2 ^ 64 ||| mask (terms 60) = 81129715785883924844405233549310
  rw [mask60]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head61 : (terms 61).headD 0 = 64 := by rw [terms, step60]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev61 : (terms 61).getD 1 0 = 58 := by
  rw [terms, step60]
  change (terms 60).headD 0 = 58
  exact head60
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step61 : next (terms 61) = 66 := by
  apply next_mask (terms 61) 81129715785883924844405233549310 64 58 66 mask61 head61 prev61
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask62 : mask (terms 62) = 81129715785957711820700071755774 := by
  rw [terms, step61]
  change 2 ^ 66 ||| mask (terms 61) = 81129715785957711820700071755774
  rw [mask61]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head62 : (terms 62).headD 0 = 66 := by rw [terms, step61]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev62 : (terms 62).getD 1 0 = 64 := by
  rw [terms, step61]
  change (terms 61).headD 0 = 64
  exact head61
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step62 : next (terms 62) = 63 := by
  apply next_mask (terms 62) 81129715785957711820700071755774 66 64 63 mask62 head62 prev62
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask63 : mask (terms 63) = 81129715785966935192736926531582 := by
  rw [terms, step62]
  change 2 ^ 63 ||| mask (terms 62) = 81129715785966935192736926531582
  rw [mask62]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head63 : (terms 63).headD 0 = 63 := by rw [terms, step62]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev63 : (terms 63).getD 1 0 = 66 := by
  rw [terms, step62]
  change (terms 62).headD 0 = 66
  exact head62
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step63 : next (terms 63) = 59 := by
  apply next_mask (terms 63) 81129715785966935192736926531582 63 66 59 mask63 head63 prev63
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask64 : mask (terms 64) = 81129715785967511653489229955070 := by
  rw [terms, step63]
  change 2 ^ 59 ||| mask (terms 63) = 81129715785967511653489229955070
  rw [mask63]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head64 : (terms 64).headD 0 = 59 := by rw [terms, step63]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev64 : (terms 64).getD 1 0 = 63 := by
  rw [terms, step63]
  change (terms 63).headD 0 = 63
  exact head63
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step64 : next (terms 64) = 61 := by
  apply next_mask (terms 64) 81129715785967511653489229955070 59 63 61 mask64 head64 prev64
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask65 : mask (terms 65) = 81129715785969817496498443649022 := by
  rw [terms, step64]
  change 2 ^ 61 ||| mask (terms 64) = 81129715785969817496498443649022
  rw [mask64]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head65 : (terms 65).headD 0 = 61 := by rw [terms, step64]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev65 : (terms 65).getD 1 0 = 59 := by
  rw [terms, step64]
  change (terms 64).headD 0 = 59
  exact head64
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step65 : next (terms 65) = 122 := by
  apply next_mask (terms 65) 81129715785969817496498443649022 61 59 122 mask65 head65 prev65
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask66 : mask (terms 66) = 5316993112855449461432724739565027326 := by
  rw [terms, step65]
  change 2 ^ 122 ||| mask (terms 65) = 5316993112855449461432724739565027326
  rw [mask65]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head66 : (terms 66).headD 0 = 122 := by rw [terms, step65]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev66 : (terms 66).getD 1 0 = 61 := by
  rw [terms, step65]
  change (terms 65).headD 0 = 61
  exact head65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step66 : next (terms 66) = 68 := by
  apply next_mask (terms 66) 5316993112855449461432724739565027326 122 61 68 mask66 head66 prev66
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask67 : mask (terms 67) = 5316993112855449756580629918917853182 := by
  rw [terms, step66]
  change 2 ^ 68 ||| mask (terms 66) = 5316993112855449756580629918917853182
  rw [mask66]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head67 : (terms 67).headD 0 = 68 := by rw [terms, step66]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev67 : (terms 67).getD 1 0 = 122 := by
  rw [terms, step66]
  change (terms 66).headD 0 = 122
  exact head66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step67 : next (terms 67) = 65 := by
  apply next_mask (terms 67) 5316993112855449756580629918917853182 68 122 65 mask67 head67 prev67
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask68 : mask (terms 68) = 5316993112855449793474118066336956414 := by
  rw [terms, step67]
  change 2 ^ 65 ||| mask (terms 67) = 5316993112855449793474118066336956414
  rw [mask67]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head68 : (terms 68).headD 0 = 65 := by rw [terms, step67]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev68 : (terms 68).getD 1 0 = 68 := by
  rw [terms, step67]
  change (terms 67).headD 0 = 68
  exact head67
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step68 : next (terms 68) = 67 := by
  apply next_mask (terms 68) 5316993112855449793474118066336956414 65 68 67 mask68 head68 prev68
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask69 : mask (terms 69) = 5316993112855449941048070656013369342 := by
  rw [terms, step68]
  change 2 ^ 67 ||| mask (terms 68) = 5316993112855449941048070656013369342
  rw [mask68]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head69 : (terms 69).headD 0 = 67 := by rw [terms, step68]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev69 : (terms 69).getD 1 0 = 65 := by
  rw [terms, step68]
  change (terms 68).headD 0 = 65
  exact head68
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step69 : next (terms 69) = 134 := by
  apply next_mask (terms 69) 5316993112855449941048070656013369342 67 65 134 mask69 head69 prev69
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask70 : mask (terms 70) = 21783388476052917111597022946289178902526 := by
  rw [terms, step69]
  change 2 ^ 134 ||| mask (terms 69) = 21783388476052917111597022946289178902526
  rw [mask69]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head70 : (terms 70).headD 0 = 134 := by rw [terms, step69]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev70 : (terms 70).getD 1 0 = 67 := by
  rw [terms, step69]
  change (terms 69).headD 0 = 67
  exact head69
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step70 : next (terms 70) = 70 := by
  apply next_mask (terms 70) 21783388476052917111597022946289178902526 134 67 70 mask70 head70 prev70
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask71 : mask (terms 71) = 21783388476052917112777614567006590205950 := by
  rw [terms, step70]
  change 2 ^ 70 ||| mask (terms 70) = 21783388476052917112777614567006590205950
  rw [mask70]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head71 : (terms 71).headD 0 = 70 := by rw [terms, step70]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev71 : (terms 71).getD 1 0 = 134 := by
  rw [terms, step70]
  change (terms 70).headD 0 = 134
  exact head70
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step71 : next (terms 71) = 69 := by
  apply next_mask (terms 71) 21783388476052917112777614567006590205950 70 134 69 mask71 head71 prev71
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask72 : mask (terms 72) = 21783388476052917113367910377365295857662 := by
  rw [terms, step71]
  change 2 ^ 69 ||| mask (terms 71) = 21783388476052917113367910377365295857662
  rw [mask71]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head72 : (terms 72).headD 0 = 69 := by rw [terms, step71]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev72 : (terms 72).getD 1 0 = 70 := by
  rw [terms, step71]
  change (terms 71).headD 0 = 70
  exact head71
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step72 : next (terms 72) = 71 := by
  apply next_mask (terms 72) 21783388476052917113367910377365295857662 69 70 71 mask72 head72 prev72
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask73 : mask (terms 73) = 21783388476052917115729093618800118464510 := by
  rw [terms, step72]
  change 2 ^ 71 ||| mask (terms 72) = 21783388476052917115729093618800118464510
  rw [mask72]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head73 : (terms 73).headD 0 = 71 := by rw [terms, step72]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev73 : (terms 73).getD 1 0 = 69 := by
  rw [terms, step72]
  change (terms 72).headD 0 = 69
  exact head72
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step73 : next (terms 73) = 142 := by
  apply next_mask (terms 73) 21783388476052917115729093618800118464510 71 69 142 mask73 head73 prev73
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask74 : mask (terms 74) = 5596969688108708702499658661780890494959614 := by
  rw [terms, step73]
  change 2 ^ 142 ||| mask (terms 73) = 5596969688108708702499658661780890494959614
  rw [mask73]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head74 : (terms 74).headD 0 = 142 := by rw [terms, step73]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev74 : (terms 74).getD 1 0 = 71 := by
  rw [terms, step73]
  change (terms 73).headD 0 = 71
  exact head73
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step74 : next (terms 74) = 72 := by
  apply next_mask (terms 74) 5596969688108708702499658661780890494959614 142 71 72 mask74 head74 prev74
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask75 : mask (terms 75) = 5596969688108708702504381028263760140173310 := by
  rw [terms, step74]
  change 2 ^ 72 ||| mask (terms 74) = 5596969688108708702504381028263760140173310
  rw [mask74]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head75 : (terms 75).headD 0 = 72 := by rw [terms, step74]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev75 : (terms 75).getD 1 0 = 142 := by
  rw [terms, step74]
  change (terms 74).headD 0 = 142
  exact head74
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step75 : next (terms 75) = 73 := by
  apply next_mask (terms 75) 5596969688108708702504381028263760140173310 72 142 73 mask75 head75 prev75
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask76 : mask (terms 76) = 5596969688108708702513825761229499430600702 := by
  rw [terms, step75]
  change 2 ^ 73 ||| mask (terms 75) = 5596969688108708702513825761229499430600702
  rw [mask75]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head76 : (terms 76).headD 0 = 73 := by rw [terms, step75]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev76 : (terms 76).getD 1 0 = 72 := by
  rw [terms, step75]
  change (terms 75).headD 0 = 72
  exact head75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step76 : next (terms 76) = 146 := by
  apply next_mask (terms 76) 5596969688108708702513825761229499430600702 73 72 146 mask76 head76 prev76
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask77 : mask (terms 77) = 94799950482231201268656698851822945454522366 := by
  rw [terms, step76]
  change 2 ^ 146 ||| mask (terms 76) = 94799950482231201268656698851822945454522366
  rw [mask76]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head77 : (terms 77).headD 0 = 146 := by rw [terms, step76]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev77 : (terms 77).getD 1 0 = 73 := by
  rw [terms, step76]
  change (terms 76).headD 0 = 73
  exact head76
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step77 : next (terms 77) = 74 := by
  apply next_mask (terms 77) 94799950482231201268656698851822945454522366 146 73 74 mask77 head77 prev77
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask78 : mask (terms 78) = 94799950482231201268675588317754424035377150 := by
  rw [terms, step77]
  change 2 ^ 74 ||| mask (terms 77) = 94799950482231201268675588317754424035377150
  rw [mask77]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head78 : (terms 78).headD 0 = 74 := by rw [terms, step77]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev78 : (terms 78).getD 1 0 = 146 := by
  rw [terms, step77]
  change (terms 77).headD 0 = 146
  exact head77
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step78 : next (terms 78) = 75 := by
  apply next_mask (terms 78) 94799950482231201268675588317754424035377150 74 146 75 mask78 head78 prev78
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask79 : mask (terms 79) = 94799950482231201268713367249617381197086718 := by
  rw [terms, step78]
  change 2 ^ 75 ||| mask (terms 78) = 94799950482231201268713367249617381197086718
  rw [mask78]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head79 : (terms 79).headD 0 = 75 := by rw [terms, step78]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev79 : (terms 79).getD 1 0 = 74 := by
  rw [terms, step78]
  change (terms 78).headD 0 = 74
  exact head78
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step79 : next (terms 79) = 78 := by
  apply next_mask (terms 79) 94799950482231201268713367249617381197086718 75 74 78 mask79 head79 prev79
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask80 : mask (terms 80) = 94799950482231201269015598704521038490763262 := by
  rw [terms, step79]
  change 2 ^ 78 ||| mask (terms 79) = 94799950482231201269015598704521038490763262
  rw [mask79]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head80 : (terms 80).headD 0 = 78 := by rw [terms, step79]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev80 : (terms 80).getD 1 0 = 75 := by
  rw [terms, step79]
  change (terms 79).headD 0 = 75
  exact head79
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step80 : next (terms 80) = 76 := by
  apply next_mask (terms 80) 94799950482231201269015598704521038490763262 78 75 76 mask80 head80 prev80
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask81 : mask (terms 81) = 94799950482231201269091156568246952814182398 := by
  rw [terms, step80]
  change 2 ^ 76 ||| mask (terms 80) = 94799950482231201269091156568246952814182398
  rw [mask80]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head81 : (terms 81).headD 0 = 76 := by rw [terms, step80]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev81 : (terms 81).getD 1 0 = 78 := by
  rw [terms, step80]
  change (terms 80).headD 0 = 78
  exact head80
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step81 : next (terms 81) = 77 := by
  apply next_mask (terms 81) 94799950482231201269091156568246952814182398 76 78 77 mask81 head81 prev81
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask82 : mask (terms 82) = 94799950482231201269242272295698781461020670 := by
  rw [terms, step81]
  change 2 ^ 77 ||| mask (terms 81) = 94799950482231201269242272295698781461020670
  rw [mask81]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head82 : (terms 82).headD 0 = 77 := by rw [terms, step81]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev82 : (terms 82).getD 1 0 = 76 := by
  rw [terms, step81]
  change (terms 81).headD 0 = 76
  exact head81
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step82 : next (terms 82) = 84 := by
  apply next_mask (terms 82) 94799950482231201269242272295698781461020670 77 76 84 mask82 head82 prev82
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask83 : mask (terms 83) = 94799950482231201288585085409532848256319486 := by
  rw [terms, step82]
  change 2 ^ 84 ||| mask (terms 82) = 94799950482231201288585085409532848256319486
  rw [mask82]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head83 : (terms 83).headD 0 = 84 := by rw [terms, step82]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev83 : (terms 83).getD 1 0 = 77 := by
  rw [terms, step82]
  change (terms 82).headD 0 = 77
  exact head82
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step83 : next (terms 83) = 80 := by
  apply next_mask (terms 83) 94799950482231201288585085409532848256319486 84 77 80 mask83 head83 prev83
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask84 : mask (terms 84) = 94799950482231201289794011229147477431025662 := by
  rw [terms, step83]
  change 2 ^ 80 ||| mask (terms 83) = 94799950482231201289794011229147477431025662
  rw [mask83]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head84 : (terms 84).headD 0 = 80 := by rw [terms, step83]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev84 : (terms 84).getD 1 0 = 84 := by
  rw [terms, step83]
  change (terms 83).headD 0 = 84
  exact head83
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step84 : next (terms 84) = 79 := by
  apply next_mask (terms 84) 94799950482231201289794011229147477431025662 80 84 79 mask84 head84 prev84
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask85 : mask (terms 85) = 94799950482231201290398474138954792018378750 := by
  rw [terms, step84]
  change 2 ^ 79 ||| mask (terms 84) = 94799950482231201290398474138954792018378750
  rw [mask84]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head85 : (terms 85).headD 0 = 79 := by rw [terms, step84]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev85 : (terms 85).getD 1 0 = 80 := by
  rw [terms, step84]
  change (terms 84).headD 0 = 80
  exact head84
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step85 : next (terms 85) = 81 := by
  apply next_mask (terms 85) 94799950482231201290398474138954792018378750 79 80 81 mask85 head85 prev85
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask86 : mask (terms 86) = 94799950482231201292816325778184050367791102 := by
  rw [terms, step85]
  change 2 ^ 81 ||| mask (terms 85) = 94799950482231201292816325778184050367791102
  rw [mask85]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head86 : (terms 86).headD 0 = 81 := by rw [terms, step85]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev86 : (terms 86).getD 1 0 = 79 := by
  rw [terms, step85]
  change (terms 85).headD 0 = 79
  exact head85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step86 : next (terms 86) = 87 := by
  apply next_mask (terms 86) 94799950482231201292816325778184050367791102 81 79 87 mask86 head86 prev86
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask87 : mask (terms 87) = 94799950482231201447558830688856584730181630 := by
  rw [terms, step86]
  change 2 ^ 87 ||| mask (terms 86) = 94799950482231201447558830688856584730181630
  rw [mask86]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head87 : (terms 87).headD 0 = 87 := by rw [terms, step86]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev87 : (terms 87).getD 1 0 = 81 := by
  rw [terms, step86]
  change (terms 86).headD 0 = 81
  exact head86
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step87 : next (terms 87) = 90 := by
  apply next_mask (terms 87) 94799950482231201447558830688856584730181630 87 81 90 mask87 head87 prev87
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask88 : mask (terms 88) = 94799950482231202685498869974236859629305854 := by
  rw [terms, step87]
  change 2 ^ 90 ||| mask (terms 87) = 94799950482231202685498869974236859629305854
  rw [mask87]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head88 : (terms 88).headD 0 = 90 := by rw [terms, step87]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev88 : (terms 88).getD 1 0 = 87 := by
  rw [terms, step87]
  change (terms 87).headD 0 = 87
  exact head87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step88 : next (terms 88) = 82 := by
  apply next_mask (terms 88) 94799950482231202685498869974236859629305854 90 87 82 mask88 head88 prev88
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask89 : mask (terms 89) = 94799950482231202690334573252695376328130558 := by
  rw [terms, step88]
  change 2 ^ 82 ||| mask (terms 88) = 94799950482231202690334573252695376328130558
  rw [mask88]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head89 : (terms 89).headD 0 = 82 := by rw [terms, step88]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev89 : (terms 89).getD 1 0 = 90 := by
  rw [terms, step88]
  change (terms 88).headD 0 = 90
  exact head88
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step89 : next (terms 89) = 83 := by
  apply next_mask (terms 89) 94799950482231202690334573252695376328130558 82 90 83 mask89 head89 prev89
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask90 : mask (terms 90) = 94799950482231202700005979809612409725779966 := by
  rw [terms, step89]
  change 2 ^ 83 ||| mask (terms 89) = 94799950482231202700005979809612409725779966
  rw [mask89]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head90 : (terms 90).headD 0 = 83 := by rw [terms, step89]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev90 : (terms 90).getD 1 0 = 82 := by
  rw [terms, step89]
  change (terms 89).headD 0 = 82
  exact head89
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step90 : next (terms 90) = 166 := by
  apply next_mask (terms 90) 94799950482231202700005979809612409725779966 83 82 166 mask90 head90 prev90
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask91 : mask (terms 91) = 93536199589128268996238529299821922870389408530430 := by
  rw [terms, step90]
  change 2 ^ 166 ||| mask (terms 90) = 93536199589128268996238529299821922870389408530430
  rw [mask90]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head91 : (terms 91).headD 0 = 166 := by rw [terms, step90]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev91 : (terms 91).getD 1 0 = 83 := by
  rw [terms, step90]
  change (terms 90).headD 0 = 83
  exact head90
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step91 : next (terms 91) = 88 := by
  apply next_mask (terms 91) 93536199589128268996238529299821922870389408530430 166 83 88 mask91 head91 prev91
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask92 : mask (terms 92) = 93536199589128268996238838784831744215458133311486 := by
  rw [terms, step91]
  change 2 ^ 88 ||| mask (terms 91) = 93536199589128268996238838784831744215458133311486
  rw [mask91]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head92 : (terms 92).headD 0 = 88 := by rw [terms, step91]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev92 : (terms 92).getD 1 0 = 166 := by
  rw [terms, step91]
  change (terms 91).headD 0 = 166
  exact head91
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step92 : next (terms 92) = 85 := by
  apply next_mask (terms 92) 93536199589128268996238838784831744215458133311486 88 166 85 mask92 head92 prev92
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask93 : mask (terms 93) = 93536199589128268996238877470457971883591723909118 := by
  rw [terms, step92]
  change 2 ^ 85 ||| mask (terms 92) = 93536199589128268996238877470457971883591723909118
  rw [mask92]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head93 : (terms 93).headD 0 = 85 := by rw [terms, step92]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev93 : (terms 93).getD 1 0 = 88 := by
  rw [terms, step92]
  change (terms 92).headD 0 = 88
  exact head92
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step93 : next (terms 93) = 89 := by
  apply next_mask (terms 93) 93536199589128268996238877470457971883591723909118 85 88 89 mask93 head93 prev93
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask94 : mask (terms 94) = 93536199589128268996239496440477614573729173471230 := by
  rw [terms, step93]
  change 2 ^ 89 ||| mask (terms 93) = 93536199589128268996239496440477614573729173471230
  rw [mask93]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head94 : (terms 94).headD 0 = 89 := by rw [terms, step93]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev94 : (terms 94).getD 1 0 = 85 := by
  rw [terms, step93]
  change (terms 93).headD 0 = 85
  exact head93
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step94 : next (terms 94) = 178 := by
  apply next_mask (terms 94) 93536199589128268996239496440477614573729173471230 89 85 178 mask94 head94 prev94
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask95 : mask (terms 95) = 383217421416061342858582996284017773519258509719371774 := by
  rw [terms, step94]
  change 2 ^ 178 ||| mask (terms 94) = 383217421416061342858582996284017773519258509719371774
  rw [mask94]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head95 : (terms 95).headD 0 = 178 := by rw [terms, step94]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev95 : (terms 95).getD 1 0 = 89 := by
  rw [terms, step94]
  change (terms 94).headD 0 = 89
  exact head94
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step95 : next (terms 95) = 92 := by
  apply next_mask (terms 95) 383217421416061342858582996284017773519258509719371774 178 89 92 mask95 head95 prev95
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask96 : mask (terms 96) = 383217421416061342858583001235777930660779609315868670 := by
  rw [terms, step95]
  change 2 ^ 92 ||| mask (terms 95) = 383217421416061342858583001235777930660779609315868670
  rw [mask95]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head96 : (terms 96).headD 0 = 92 := by rw [terms, step95]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev96 : (terms 96).getD 1 0 = 178 := by
  rw [terms, step95]
  change (terms 95).headD 0 = 178
  exact head95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step96 : next (terms 96) = 91 := by
  apply next_mask (terms 96) 383217421416061342858583001235777930660779609315868670 92 178 91 mask96 head96 prev96
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask97 : mask (terms 97) = 383217421416061342858583003711658009231540159114117118 := by
  rw [terms, step96]
  change 2 ^ 91 ||| mask (terms 96) = 383217421416061342858583003711658009231540159114117118
  rw [mask96]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head97 : (terms 97).headD 0 = 91 := by rw [terms, step96]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev97 : (terms 97).getD 1 0 = 92 := by
  rw [terms, step96]
  change (terms 96).headD 0 = 92
  exact head96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step97 : next (terms 97) = 93 := by
  apply next_mask (terms 97) 383217421416061342858583003711658009231540159114117118 91 92 93 mask97 head97 prev97
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask98 : mask (terms 98) = 383217421416061342858583013615178323514582358307110910 := by
  rw [terms, step97]
  change 2 ^ 93 ||| mask (terms 97) = 383217421416061342858583013615178323514582358307110910
  rw [mask97]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head98 : (terms 98).headD 0 = 93 := by rw [terms, step97]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev98 : (terms 98).getD 1 0 = 91 := by
  rw [terms, step97]
  change (terms 97).headD 0 = 91
  exact head97
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step98 : next (terms 98) = 96 := by
  apply next_mask (terms 98) 383217421416061342858583013615178323514582358307110910 93 91 96 mask98 head98 prev98
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask99 : mask (terms 99) = 383217421416061342858583092843340837778919951851061246 := by
  rw [terms, step98]
  change 2 ^ 96 ||| mask (terms 98) = 383217421416061342858583092843340837778919951851061246
  rw [mask98]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head99 : (terms 99).headD 0 = 96 := by rw [terms, step98]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev99 : (terms 99).getD 1 0 = 93 := by
  rw [terms, step98]
  change (terms 98).headD 0 = 93
  exact head98
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step99 : next (terms 99) = 94 := by
  apply next_mask (terms 99) 383217421416061342858583092843340837778919951851061246 96 93 94 mask99 head99 prev99
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask100 : mask (terms 100) = 383217421416061342858583112650381466345004350237048830 := by
  rw [terms, step99]
  change 2 ^ 94 ||| mask (terms 99) = 383217421416061342858583112650381466345004350237048830
  rw [mask99]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head100 : (terms 100).headD 0 = 94 := by rw [terms, step99]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev100 : (terms 100).getD 1 0 = 96 := by
  rw [terms, step99]
  change (terms 99).headD 0 = 96
  exact head99
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step100 : next (terms 100) = 95 := by
  apply next_mask (terms 100) 383217421416061342858583112650381466345004350237048830 94 96 95 mask100 head100 prev100
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask101 : mask (terms 101) = 383217421416061342858583152264462723477173147009023998 := by
  rw [terms, step100]
  change 2 ^ 95 ||| mask (terms 100) = 383217421416061342858583152264462723477173147009023998
  rw [mask100]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head101 : (terms 101).headD 0 = 95 := by rw [terms, step100]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev101 : (terms 101).getD 1 0 = 94 := by
  rw [terms, step100]
  change (terms 100).headD 0 = 94
  exact head100
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step101 : next (terms 101) = 100 := by
  apply next_mask (terms 101) 383217421416061342858583152264462723477173147009023998 95 94 100 mask101 head101 prev101
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask102 : mask (terms 102) = 383217421416061342858584419915062951706574643712229374 := by
  rw [terms, step101]
  change 2 ^ 100 ||| mask (terms 101) = 383217421416061342858584419915062951706574643712229374
  rw [mask101]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head102 : (terms 102).headD 0 = 100 := by rw [terms, step101]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev102 : (terms 102).getD 1 0 = 95 := by
  rw [terms, step101]
  change (terms 101).headD 0 = 95
  exact head101
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step102 : next (terms 102) = 98 := by
  apply next_mask (terms 102) 383217421416061342858584419915062951706574643712229374 100 95 98 mask102 head102 prev102
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask103 : mask (terms 103) = 383217421416061342858584736827713008763925017888030718 := by
  rw [terms, step102]
  change 2 ^ 98 ||| mask (terms 102) = 383217421416061342858584736827713008763925017888030718
  rw [mask102]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head103 : (terms 103).headD 0 = 98 := by rw [terms, step102]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev103 : (terms 103).getD 1 0 = 100 := by
  rw [terms, step102]
  change (terms 102).headD 0 = 100
  exact head102
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step103 : next (terms 103) = 97 := by
  apply next_mask (terms 103) 383217421416061342858584736827713008763925017888030718 98 100 97 mask103 head103 prev103
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask104 : mask (terms 104) = 383217421416061342858584895284038037292600204975931390 := by
  rw [terms, step103]
  change 2 ^ 97 ||| mask (terms 103) = 383217421416061342858584895284038037292600204975931390
  rw [mask103]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head104 : (terms 104).headD 0 = 97 := by rw [terms, step103]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev104 : (terms 104).getD 1 0 = 98 := by
  rw [terms, step103]
  change (terms 103).headD 0 = 98
  exact head103
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step104 : next (terms 104) = 99 := by
  apply next_mask (terms 104) 383217421416061342858584895284038037292600204975931390 97 98 99 mask104 head104 prev104
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask105 : mask (terms 105) = 383217421416061342858585529109338151407300953327534078 := by
  rw [terms, step104]
  change 2 ^ 99 ||| mask (terms 104) = 383217421416061342858585529109338151407300953327534078
  rw [mask104]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head105 : (terms 105).headD 0 = 99 := by rw [terms, step104]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev105 : (terms 105).getD 1 0 = 97 := by
  rw [terms, step104]
  change (terms 104).headD 0 = 97
  exact head104
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step105 : next (terms 105) = 102 := by
  apply next_mask (terms 105) 383217421416061342858585529109338151407300953327534078 99 97 102 mask105 head105 prev105
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask106 : mask (terms 106) = 383217421416061342858590599711739064324906940140355582 := by
  rw [terms, step105]
  change 2 ^ 102 ||| mask (terms 105) = 383217421416061342858590599711739064324906940140355582
  rw [mask105]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head106 : (terms 106).headD 0 = 102 := by rw [terms, step105]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev106 : (terms 106).getD 1 0 = 99 := by
  rw [terms, step105]
  change (terms 105).headD 0 = 99
  exact head105
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step106 : next (terms 106) = 104 := by
  apply next_mask (terms 106) 383217421416061342858590599711739064324906940140355582 102 99 104 mask106 head106 prev106
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask107 : mask (terms 107) = 383217421416061342858610882121342715995330887391641598 := by
  rw [terms, step106]
  change 2 ^ 104 ||| mask (terms 106) = 383217421416061342858610882121342715995330887391641598
  rw [mask106]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head107 : (terms 107).headD 0 = 104 := by rw [terms, step106]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev107 : (terms 107).getD 1 0 = 102 := by
  rw [terms, step106]
  change (terms 106).headD 0 = 102
  exact head106
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step107 : next (terms 107) = 108 := by
  apply next_mask (terms 107) 383217421416061342858610882121342715995330887391641598 104 102 108 mask107 head107 prev107
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask108 : mask (terms 108) = 383217421416061342858935400675001142722114043412217854 := by
  rw [terms, step107]
  change 2 ^ 108 ||| mask (terms 107) = 383217421416061342858935400675001142722114043412217854
  rw [mask107]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head108 : (terms 108).headD 0 = 108 := by rw [terms, step107]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev108 : (terms 108).getD 1 0 = 104 := by
  rw [terms, step107]
  change (terms 107).headD 0 = 104
  exact head107
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step108 : next (terms 108) = 105 := by
  apply next_mask (terms 108) 383217421416061342858935400675001142722114043412217854 108 104 105 mask108 head108 prev108
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask109 : mask (terms 109) = 383217421416061342858975965494208446062961937914789886 := by
  rw [terms, step108]
  change 2 ^ 105 ||| mask (terms 108) = 383217421416061342858975965494208446062961937914789886
  rw [mask108]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head109 : (terms 109).headD 0 = 105 := by rw [terms, step108]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev109 : (terms 109).getD 1 0 = 108 := by
  rw [terms, step108]
  change (terms 108).headD 0 = 108
  exact head108
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step109 : next (terms 109) = 101 := by
  apply next_mask (terms 109) 383217421416061342858975965494208446062961937914789886 105 108 101 mask109 head109 prev109
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask110 : mask (terms 110) = 383217421416061342858978500795408902521764931321200638 := by
  rw [terms, step109]
  change 2 ^ 101 ||| mask (terms 109) = 383217421416061342858978500795408902521764931321200638
  rw [mask109]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head110 : (terms 110).headD 0 = 101 := by rw [terms, step109]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev110 : (terms 110).getD 1 0 = 105 := by
  rw [terms, step109]
  change (terms 109).headD 0 = 105
  exact head109
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step110 : next (terms 110) = 103 := by
  apply next_mask (terms 110) 383217421416061342858978500795408902521764931321200638 101 105 103 mask110 head110 prev110
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask111 : mask (terms 111) = 383217421416061342858988642000210728356976904946843646 := by
  rw [terms, step110]
  change 2 ^ 103 ||| mask (terms 110) = 383217421416061342858988642000210728356976904946843646
  rw [mask110]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head111 : (terms 111).headD 0 = 103 := by rw [terms, step110]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev111 : (terms 111).getD 1 0 = 101 := by
  rw [terms, step110]
  change (terms 110).headD 0 = 101
  exact head110
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step111 : next (terms 111) = 206 := by
  apply next_mask (terms 111) 383217421416061342858988642000210728356976904946843646 103 101 206 mask111 head111 prev111
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask112 : mask (terms 112) = 102844035215792799050746916768823048561631719959075646406131710 := by
  rw [terms, step111]
  change 2 ^ 206 ||| mask (terms 111) = 102844035215792799050746916768823048561631719959075646406131710
  rw [mask111]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head112 : (terms 112).headD 0 = 206 := by rw [terms, step111]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev112 : (terms 112).getD 1 0 = 103 := by
  rw [terms, step111]
  change (terms 111).headD 0 = 103
  exact head111
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step112 : next (terms 112) = 110 := by
  apply next_mask (terms 112) 102844035215792799050746916768823048561631719959075646406131710 206 103 110 mask112 head112 prev112
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask113 : mask (terms 113) = 102844035215792799050746916770121122776265426866208270488436734 := by
  rw [terms, step112]
  change 2 ^ 110 ||| mask (terms 112) = 102844035215792799050746916770121122776265426866208270488436734
  rw [mask112]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head113 : (terms 113).headD 0 = 110 := by rw [terms, step112]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev113 : (terms 113).getD 1 0 = 206 := by
  rw [terms, step112]
  change (terms 112).headD 0 = 206
  exact head112
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step113 : next (terms 113) = 107 := by
  apply next_mask (terms 113) 102844035215792799050746916770121122776265426866208270488436734 110 206 107 mask113 head113 prev113
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask114 : mask (terms 114) = 102844035215792799050746916770283382053094640229599848498724862 := by
  rw [terms, step113]
  change 2 ^ 107 ||| mask (terms 113) = 102844035215792799050746916770283382053094640229599848498724862
  rw [mask113]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head114 : (terms 114).headD 0 = 107 := by rw [terms, step113]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev114 : (terms 114).getD 1 0 = 110 := by
  rw [terms, step113]
  change (terms 113).headD 0 = 110
  exact head113
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step114 : next (terms 114) = 109 := by
  apply next_mask (terms 114) 102844035215792799050746916770283382053094640229599848498724862 107 110 109 mask114 head114 prev114
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask115 : mask (terms 115) = 102844035215792799050746916770932419160411493683166160539877374 := by
  rw [terms, step114]
  change 2 ^ 109 ||| mask (terms 114) = 102844035215792799050746916770932419160411493683166160539877374
  rw [mask114]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head115 : (terms 115).headD 0 = 109 := by rw [terms, step114]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev115 : (terms 115).getD 1 0 = 107 := by
  rw [terms, step114]
  change (terms 114).headD 0 = 107
  exact head114
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step115 : next (terms 115) = 218 := by
  apply next_mask (terms 115) 102844035215792799050746916770932419160411493683166160539877374 109 107 218 mask115 head115 prev115
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask116 : mask (terms 116) = 421352010709444539590722857651452661694740793095879611177783787518 := by
  rw [terms, step115]
  change 2 ^ 218 ||| mask (terms 115) = 421352010709444539590722857651452661694740793095879611177783787518
  rw [mask115]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head116 : (terms 116).headD 0 = 218 := by rw [terms, step115]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev116 : (terms 116).getD 1 0 = 109 := by
  rw [terms, step115]
  change (terms 115).headD 0 = 109
  exact head115
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step116 : next (terms 116) = 112 := by
  apply next_mask (terms 116) 421352010709444539590722857651452661694740793095879611177783787518 218 109 112 mask116 head116 prev116
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask117 : mask (terms 117) = 421352010709444539590722857651457853991599327923508141674113007614 := by
  rw [terms, step116]
  change 2 ^ 112 ||| mask (terms 116) = 421352010709444539590722857651457853991599327923508141674113007614
  rw [mask116]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head117 : (terms 117).headD 0 = 112 := by rw [terms, step116]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev117 : (terms 117).getD 1 0 = 218 := by
  rw [terms, step116]
  change (terms 116).headD 0 = 218
  exact head116
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step117 : next (terms 117) = 111 := by
  apply next_mask (terms 117) 421352010709444539590722857651457853991599327923508141674113007614 112 218 111 mask117 head117 prev117
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask118 : mask (terms 118) = 421352010709444539590722857651460450140028595337322406922277617662 := by
  rw [terms, step117]
  change 2 ^ 111 ||| mask (terms 117) = 421352010709444539590722857651460450140028595337322406922277617662
  rw [mask117]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head118 : (terms 118).headD 0 = 111 := by rw [terms, step117]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev118 : (terms 118).getD 1 0 = 112 := by
  rw [terms, step117]
  change (terms 117).headD 0 = 112
  exact head117
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step118 : next (terms 118) = 113 := by
  apply next_mask (terms 118) 421352010709444539590722857651460450140028595337322406922277617662 111 112 113 mask118 head118 prev118
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask119 : mask (terms 119) = 421352010709444539590722857651470834733745664992579467914936057854 := by
  rw [terms, step118]
  change 2 ^ 113 ||| mask (terms 118) = 421352010709444539590722857651470834733745664992579467914936057854
  rw [mask118]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head119 : (terms 119).headD 0 = 113 := by rw [terms, step118]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev119 : (terms 119).getD 1 0 = 111 := by
  rw [terms, step118]
  change (terms 118).headD 0 = 111
  exact head118
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step119 : next (terms 119) = 226 := by
  apply next_mask (terms 119) 421352010709444539590722857651470834733745664992579467914936057854 113 111 226 mask119 head119 prev119
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask120 : mask (terms 120) = 108261138679312003718258783205729993529282323355154869392329377054718 := by
  rw [terms, step119]
  change 2 ^ 226 ||| mask (terms 119) = 108261138679312003718258783205729993529282323355154869392329377054718
  rw [mask119]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head120 : (terms 120).headD 0 = 226 := by rw [terms, step119]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev120 : (terms 120).getD 1 0 = 113 := by
  rw [terms, step119]
  change (terms 119).headD 0 = 113
  exact head119
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step120 : next (terms 120) = 114 := by
  apply next_mask (terms 120) 108261138679312003718258783205729993529282323355154869392329377054718 226 113 114 mask120 head120 prev120
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask121 : mask (terms 121) = 108261138679312003718258783205730014298469757494465383514314693935102 := by
  rw [terms, step120]
  change 2 ^ 114 ||| mask (terms 120) = 108261138679312003718258783205730014298469757494465383514314693935102
  rw [mask120]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head121 : (terms 121).headD 0 = 114 := by rw [terms, step120]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev121 : (terms 121).getD 1 0 = 226 := by
  rw [terms, step120]
  change (terms 120).headD 0 = 226
  exact head120
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step121 : next (terms 121) = 115 := by
  apply next_mask (terms 121) 108261138679312003718258783205730014298469757494465383514314693935102 114 226 115 mask121 head121 prev121
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask122 : mask (terms 122) = 108261138679312003718258783205730055836844625773086411758285327695870 := by
  rw [terms, step121]
  change 2 ^ 115 ||| mask (terms 121) = 108261138679312003718258783205730055836844625773086411758285327695870
  rw [mask121]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head122 : (terms 122).headD 0 = 115 := by rw [terms, step121]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev122 : (terms 122).getD 1 0 = 114 := by
  rw [terms, step121]
  change (terms 121).headD 0 = 114
  exact head121
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step122 : next (terms 122) = 120 := by
  apply next_mask (terms 122) 108261138679312003718258783205730055836844625773086411758285327695870 115 114 120 mask122 head122 prev122
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask123 : mask (terms 123) = 108261138679312003718258783205731385064840410688959315565345608040446 := by
  rw [terms, step122]
  change 2 ^ 120 ||| mask (terms 122) = 108261138679312003718258783205731385064840410688959315565345608040446
  rw [mask122]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head123 : (terms 123).headD 0 = 120 := by rw [terms, step122]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev123 : (terms 123).getD 1 0 = 115 := by
  rw [terms, step122]
  change (terms 122).headD 0 = 115
  exact head122
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step123 : next (terms 123) = 116 := by
  apply next_mask (terms 123) 108261138679312003718258783205731385064840410688959315565345608040446 120 115 116 mask123 head123 prev123
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask124 : mask (terms 124) = 108261138679312003718258783205731468141590147246201372053286875561982 := by
  rw [terms, step123]
  change 2 ^ 116 ||| mask (terms 123) = 108261138679312003718258783205731468141590147246201372053286875561982
  rw [mask123]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head124 : (terms 124).headD 0 = 116 := by rw [terms, step123]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev124 : (terms 124).getD 1 0 = 120 := by
  rw [terms, step123]
  change (terms 123).headD 0 = 120
  exact head123
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step124 : next (terms 124) = 117 := by
  apply next_mask (terms 124) 108261138679312003718258783205731468141590147246201372053286875561982 116 120 117 mask124 head124 prev124
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask125 : mask (terms 125) = 108261138679312003718258783205731634295089620360685485029169410605054 := by
  rw [terms, step124]
  change 2 ^ 117 ||| mask (terms 124) = 108261138679312003718258783205731634295089620360685485029169410605054
  rw [mask124]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head125 : (terms 125).headD 0 = 117 := by rw [terms, step124]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev125 : (terms 125).getD 1 0 = 116 := by
  rw [terms, step124]
  change (terms 124).headD 0 = 116
  exact head124
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step125 : next (terms 125) = 123 := by
  apply next_mask (terms 125) 108261138679312003718258783205731634295089620360685485029169410605054 117 116 123 mask125 head125 prev125
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask126 : mask (terms 126) = 108261138679312003718258783205742268119055899687668715485651653361662 := by
  rw [terms, step125]
  change 2 ^ 123 ||| mask (terms 125) = 108261138679312003718258783205742268119055899687668715485651653361662
  rw [mask125]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head126 : (terms 126).headD 0 = 123 := by rw [terms, step125]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev126 : (terms 126).getD 1 0 = 117 := by
  rw [terms, step125]
  change (terms 125).headD 0 = 117
  exact head125
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step126 : next (terms 126) = 126 := by
  apply next_mask (terms 126) 108261138679312003718258783205742268119055899687668715485651653361662 123 117 126 mask126 head126 prev126
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask127 : mask (terms 127) = 108261138679312003718258783205827338710786134303534559137509595414526 := by
  rw [terms, step126]
  change 2 ^ 126 ||| mask (terms 126) = 108261138679312003718258783205827338710786134303534559137509595414526
  rw [mask126]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head127 : (terms 127).headD 0 = 126 := by rw [terms, step126]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev127 : (terms 127).getD 1 0 = 123 := by
  rw [terms, step126]
  change (terms 126).headD 0 = 123
  exact head126
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step127 : next (terms 127) = 118 := by
  apply next_mask (terms 127) 108261138679312003718258783205827338710786134303534559137509595414526 126 123 118 mask127 head127 prev127
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask128 : mask (terms 128) = 108261138679312003718258783205827671017785080532502785089274665500670 := by
  rw [terms, step127]
  change 2 ^ 118 ||| mask (terms 127) = 108261138679312003718258783205827671017785080532502785089274665500670
  rw [mask127]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head128 : (terms 128).headD 0 = 118 := by rw [terms, step127]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev128 : (terms 128).getD 1 0 = 126 := by
  rw [terms, step127]
  change (terms 127).headD 0 = 126
  exact head127
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step128 : next (terms 128) = 119 := by
  apply next_mask (terms 128) 108261138679312003718258783205827671017785080532502785089274665500670 118 126 119 mask128 head128 prev128
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask129 : mask (terms 129) = 108261138679312003718258783205828335631782972990439236992804805672958 := by
  rw [terms, step128]
  change 2 ^ 119 ||| mask (terms 128) = 108261138679312003718258783205828335631782972990439236992804805672958
  rw [mask128]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head129 : (terms 129).headD 0 = 119 := by rw [terms, step128]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev129 : (terms 129).getD 1 0 = 118 := by
  rw [terms, step128]
  change (terms 128).headD 0 = 118
  exact head128
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step129 : next (terms 129) = 133 := by
  apply next_mask (terms 129) 108261138679312003718258783205828335631782972990439236992804805672958 119 118 133 mask129 head129 prev129
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask130 : mask (terms 130) = 108261138679312003718258783216717371373253003821267224430621388439550 := by
  rw [terms, step129]
  change 2 ^ 133 ||| mask (terms 129) = 108261138679312003718258783216717371373253003821267224430621388439550
  rw [mask129]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head130 : (terms 130).headD 0 = 133 := by rw [terms, step129]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev130 : (terms 130).getD 1 0 = 119 := by
  rw [terms, step129]
  change (terms 129).headD 0 = 119
  exact head129
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step130 : next (terms 130) = 140 := by
  apply next_mask (terms 130) 108261138679312003718258783216717371373253003821267224430621388439550 133 119 140 mask130 head130 prev130
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask131 : mask (terms 131) = 108261138679312003718258784610513946281416950167249616471143982563326 := by
  rw [terms, step130]
  change 2 ^ 140 ||| mask (terms 130) = 108261138679312003718258784610513946281416950167249616471143982563326
  rw [mask130]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head131 : (terms 131).headD 0 = 140 := by rw [terms, step130]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev131 : (terms 131).getD 1 0 = 133 := by
  rw [terms, step130]
  change (terms 130).headD 0 = 133
  exact head130
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step131 : next (terms 131) = 124 := by
  apply next_mask (terms 131) 108261138679312003718258784610513946281416950167249616471143982563326 140 133 124 mask131 head131 prev131
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask132 : mask (terms 132) = 108261138679312003718258784610535213929349508821216077384108468076542 := by
  rw [terms, step131]
  change 2 ^ 124 ||| mask (terms 131) = 108261138679312003718258784610535213929349508821216077384108468076542
  rw [mask131]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head132 : (terms 132).headD 0 = 124 := by rw [terms, step131]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev132 : (terms 132).getD 1 0 = 140 := by
  rw [terms, step131]
  change (terms 131).headD 0 = 140
  exact head131
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step132 : next (terms 132) = 121 := by
  apply next_mask (terms 132) 108261138679312003718258784610535213929349508821216077384108468076542 124 140 121 mask132 head132 prev132
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask133 : mask (terms 133) = 108261138679312003718258784610537872385341078652961884998229028765694 := by
  rw [terms, step132]
  change 2 ^ 121 ||| mask (terms 132) = 108261138679312003718258784610537872385341078652961884998229028765694
  rw [mask132]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head133 : (terms 133).headD 0 = 121 := by rw [terms, step132]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev133 : (terms 133).getD 1 0 = 124 := by
  rw [terms, step132]
  change (terms 132).headD 0 = 124
  exact head132
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step133 : next (terms 133) = 125 := by
  apply next_mask (terms 133) 108261138679312003718258784610537872385341078652961884998229028765694 121 124 125 mask133 head133 prev133
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask134 : mask (terms 134) = 108261138679312003718258784610580407681206195960894806824157999792126 := by
  rw [terms, step133]
  change 2 ^ 125 ||| mask (terms 133) = 108261138679312003718258784610580407681206195960894806824157999792126
  rw [mask133]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head134 : (terms 134).headD 0 = 125 := by rw [terms, step133]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev134 : (terms 134).getD 1 0 = 121 := by
  rw [terms, step133]
  change (terms 133).headD 0 = 121
  exact head133
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step134 : next (terms 134) = 130 := by
  apply next_mask (terms 134) 108261138679312003718258784610580407681206195960894806824157999792126 125 121 130 mask134 head134 prev134
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask135 : mask (terms 135) = 108261138679312003718258784611941537148889949814748305253885072637950 := by
  rw [terms, step134]
  change 2 ^ 130 ||| mask (terms 134) = 108261138679312003718258784611941537148889949814748305253885072637950
  rw [mask134]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head135 : (terms 135).headD 0 = 130 := by rw [terms, step134]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev135 : (terms 135).getD 1 0 = 125 := by
  rw [terms, step134]
  change (terms 134).headD 0 = 125
  exact head134
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step135 : next (terms 135) = 128 := by
  apply next_mask (terms 135) 108261138679312003718258784611941537148889949814748305253885072637950 130 125 128 mask135 head135 prev135
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask136 : mask (terms 136) = 108261138679312003718258784612281819515810888278211679861316840849406 := by
  rw [terms, step135]
  change 2 ^ 128 ||| mask (terms 135) = 108261138679312003718258784612281819515810888278211679861316840849406
  rw [mask135]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head136 : (terms 136).headD 0 = 128 := by rw [terms, step135]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev136 : (terms 136).getD 1 0 = 130 := by
  rw [terms, step135]
  change (terms 135).headD 0 = 130
  exact head135
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step136 : next (terms 136) = 127 := by
  apply next_mask (terms 136) 108261138679312003718258784612281819515810888278211679861316840849406 128 130 127 mask136 head136 prev136
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask137 : mask (terms 137) = 108261138679312003718258784612451960699271357509943367165032724955134 := by
  rw [terms, step136]
  change 2 ^ 127 ||| mask (terms 136) = 108261138679312003718258784612451960699271357509943367165032724955134
  rw [mask136]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head137 : (terms 137).headD 0 = 127 := by rw [terms, step136]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev137 : (terms 137).getD 1 0 = 128 := by
  rw [terms, step136]
  change (terms 136).headD 0 = 128
  exact head136
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step137 : next (terms 137) = 129 := by
  apply next_mask (terms 137) 108261138679312003718258784612451960699271357509943367165032724955134 127 128 129 mask137 head137 prev137
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask138 : mask (terms 138) = 108261138679312003718258784613132525433113234436870116379896261378046 := by
  rw [terms, step137]
  change 2 ^ 129 ||| mask (terms 137) = 108261138679312003718258784613132525433113234436870116379896261378046
  rw [mask137]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head138 : (terms 138).headD 0 = 129 := by rw [terms, step137]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev138 : (terms 138).getD 1 0 = 127 := by
  rw [terms, step137]
  change (terms 137).headD 0 = 127
  exact head137
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step138 : next (terms 138) = 132 := by
  apply next_mask (terms 138) 108261138679312003718258784613132525433113234436870116379896261378046 129 127 132 mask138 head138 prev138
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask139 : mask (terms 139) = 108261138679312003718258784618577043303848249852284110098804552761342 := by
  rw [terms, step138]
  change 2 ^ 132 ||| mask (terms 138) = 108261138679312003718258784618577043303848249852284110098804552761342
  rw [mask138]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head139 : (terms 139).headD 0 = 132 := by rw [terms, step138]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev139 : (terms 139).getD 1 0 = 129 := by
  rw [terms, step138]
  change (terms 138).headD 0 = 129
  exact head138
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step139 : next (terms 139) = 135 := by
  apply next_mask (terms 139) 108261138679312003718258784618577043303848249852284110098804552761342 132 129 135 mask139 head139 prev139
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask140 : mask (terms 140) = 108261138679312003718258784662133186269728373175596059850070883827710 := by
  rw [terms, step139]
  change 2 ^ 135 ||| mask (terms 139) = 108261138679312003718258784662133186269728373175596059850070883827710
  rw [mask139]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head140 : (terms 140).headD 0 = 135 := by rw [terms, step139]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev140 : (terms 140).getD 1 0 = 132 := by
  rw [terms, step139]
  change (terms 139).headD 0 = 132
  exact head139
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step140 : next (terms 140) = 138 := by
  apply next_mask (terms 140) 108261138679312003718258784662133186269728373175596059850070883827710 135 132 138 mask140 head140 prev140
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask141 : mask (terms 141) = 108261138679312003718258785010582329996769359762091657860201532358654 := by
  rw [terms, step140]
  change 2 ^ 138 ||| mask (terms 140) = 108261138679312003718258785010582329996769359762091657860201532358654
  rw [mask140]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head141 : (terms 141).headD 0 = 138 := by rw [terms, step140]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev141 : (terms 141).getD 1 0 = 135 := by
  rw [terms, step140]
  change (terms 140).headD 0 = 135
  exact head140
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step141 : next (terms 141) = 136 := by
  apply next_mask (terms 141) 108261138679312003718258785010582329996769359762091657860201532358654 138 135 136 mask141 head141 prev141
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask142 : mask (terms 142) = 108261138679312003718258785097694615928529606408715557362734194491390 := by
  rw [terms, step141]
  change 2 ^ 136 ||| mask (terms 141) = 108261138679312003718258785097694615928529606408715557362734194491390
  rw [mask141]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head142 : (terms 142).headD 0 = 136 := by rw [terms, step141]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev142 : (terms 142).getD 1 0 = 138 := by
  rw [terms, step141]
  change (terms 141).headD 0 = 138
  exact head141
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step142 : next (terms 142) = 131 := by
  apply next_mask (terms 142) 108261138679312003718258785097694615928529606408715557362734194491390 136 138 131 mask142 head142 prev142
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask143 : mask (terms 143) = 108261138679312003718258785100416874863897114116422554222188340183038 := by
  rw [terms, step142]
  change 2 ^ 131 ||| mask (terms 142) = 108261138679312003718258785100416874863897114116422554222188340183038
  rw [mask142]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head143 : (terms 143).headD 0 = 131 := by rw [terms, step142]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev143 : (terms 143).getD 1 0 = 136 := by
  rw [terms, step142]
  change (terms 142).headD 0 = 136
  exact head142
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step143 : next (terms 143) = 137 := by
  apply next_mask (terms 143) 108261138679312003718258785100416874863897114116422554222188340183038 131 136 137 mask143 head143 prev143
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask144 : mask (terms 144) = 108261138679312003718258785274641446727417607409670353227253664448510 := by
  rw [terms, step143]
  change 2 ^ 137 ||| mask (terms 143) = 108261138679312003718258785274641446727417607409670353227253664448510
  rw [mask143]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head144 : (terms 144).headD 0 = 137 := by rw [terms, step143]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev144 : (terms 144).getD 1 0 = 131 := by
  rw [terms, step143]
  change (terms 143).headD 0 = 131
  exact head143
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step144 : next (terms 144) = 274 := by
  apply next_mask (terms 144) 108261138679312003718258785274641446727417607409670353227253664448510 137 131 274 mask144 head144 prev144
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask145 : mask (terms 145) = 30354201441027124994255271606121201175072881501636407437166978572523606709995831294 := by
  rw [terms, step144]
  change 2 ^ 274 ||| mask (terms 144) = 30354201441027124994255271606121201175072881501636407437166978572523606709995831294
  rw [mask144]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head145 : (terms 145).headD 0 = 274 := by rw [terms, step144]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev145 : (terms 145).getD 1 0 = 137 := by
  rw [terms, step144]
  change (terms 144).headD 0 = 137
  exact head144
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step145 : next (terms 145) = 144 := by
  apply next_mask (terms 145) 30354201441027124994255271606121201175072881501636407437166978572523606709995831294 274 137 144 mask145 head145 prev145
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask146 : mask (terms 146) = 30354201441027124994255271606121201175095182246834938060308514290796255071501811710 := by
  rw [terms, step145]
  change 2 ^ 144 ||| mask (terms 145) = 30354201441027124994255271606121201175095182246834938060308514290796255071501811710
  rw [mask145]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head146 : (terms 146).headD 0 = 144 := by rw [terms, step145]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev146 : (terms 146).getD 1 0 = 274 := by
  rw [terms, step145]
  change (terms 145).headD 0 = 274
  exact head145
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step146 : next (terms 146) = 139 := by
  apply next_mask (terms 146) 30354201441027124994255271606121201175095182246834938060308514290796255071501811710 144 274 139 mask146 head146 prev146
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask147 : mask (terms 147) = 30354201441027124994255271606121201175095879145122392142281687281992275332798873598 := by
  rw [terms, step146]
  change 2 ^ 139 ||| mask (terms 146) = 30354201441027124994255271606121201175095879145122392142281687281992275332798873598
  rw [mask146]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head147 : (terms 147).headD 0 = 139 := by rw [terms, step146]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev147 : (terms 147).getD 1 0 = 144 := by
  rw [terms, step146]
  change (terms 146).headD 0 = 144
  exact head146
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step147 : next (terms 147) = 141 := by
  apply next_mask (terms 147) 30354201441027124994255271606121201175095879145122392142281687281992275332798873598 139 144 141 mask147 head147 prev147
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask148 : mask (terms 148) = 30354201441027124994255271606121201175098666738272208470174379246776356377987121150 := by
  rw [terms, step147]
  change 2 ^ 141 ||| mask (terms 147) = 30354201441027124994255271606121201175098666738272208470174379246776356377987121150
  rw [mask147]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head148 : (terms 148).headD 0 = 141 := by rw [terms, step147]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev148 : (terms 148).getD 1 0 = 139 := by
  rw [terms, step147]
  change (terms 147).headD 0 = 139
  exact head147
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step148 : next (terms 148) = 147 := by
  apply next_mask (terms 148) 30354201441027124994255271606121201175098666738272208470174379246776356377987121150 141 139 147 mask148 head148 prev148
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask149 : mask (terms 149) = 30354201441027124994255271606121201175277072699860453455306664992957543270034964478 := by
  rw [terms, step148]
  change 2 ^ 147 ||| mask (terms 148) = 30354201441027124994255271606121201175277072699860453455306664992957543270034964478
  rw [mask148]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head149 : (terms 149).headD 0 = 147 := by rw [terms, step148]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev149 : (terms 149).getD 1 0 = 141 := by
  rw [terms, step148]
  change (terms 148).headD 0 = 141
  exact head148
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step149 : next (terms 149) = 150 := by
  apply next_mask (terms 149) 30354201441027124994255271606121201175277072699860453455306664992957543270034964478 147 141 150 mask149 head149 prev149
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask150 : mask (terms 150) = 30354201441027124994255271606121201176704320392566413336364950962407038406417711102 := by
  rw [terms, step149]
  change 2 ^ 150 ||| mask (terms 149) = 30354201441027124994255271606121201176704320392566413336364950962407038406417711102
  rw [mask149]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head150 : (terms 150).headD 0 = 150 := by rw [terms, step149]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev150 : (terms 150).getD 1 0 = 147 := by
  rw [terms, step149]
  change (terms 149).headD 0 = 147
  exact head149
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step150 : next (terms 150) = 145 := by
  apply next_mask (terms 150) 30354201441027124994255271606121201176704320392566413336364950962407038406417711102 150 147 145 mask150 head150 prev150
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask151 : mask (terms 151) = 30354201441027124994255271606121201176748921882963474582648022398952335129429671934 := by
  rw [terms, step150]
  change 2 ^ 145 ||| mask (terms 150) = 30354201441027124994255271606121201176748921882963474582648022398952335129429671934
  rw [mask150]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head151 : (terms 151).headD 0 = 145 := by rw [terms, step150]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev151 : (terms 151).getD 1 0 = 150 := by
  rw [terms, step150]
  change (terms 150).headD 0 = 150
  exact head150
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step151 : next (terms 151) = 143 := by
  apply next_mask (terms 151) 30354201441027124994255271606121201176748921882963474582648022398952335129429671934 145 150 143 mask151 head151 prev151
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask152 : mask (terms 152) = 30354201441027124994255271606121201176760072255562739894218790258088659310182662142 := by
  rw [terms, step151]
  change 2 ^ 143 ||| mask (terms 151) = 30354201441027124994255271606121201176760072255562739894218790258088659310182662142
  rw [mask151]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head152 : (terms 152).headD 0 = 143 := by rw [terms, step151]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev152 : (terms 152).getD 1 0 = 145 := by
  rw [terms, step151]
  change (terms 151).headD 0 = 145
  exact head151
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step152 : next (terms 152) = 148 := by
  apply next_mask (terms 152) 30354201441027124994255271606121201176760072255562739894218790258088659310182662142 143 145 148 mask152 head152 prev152
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask153 : mask (terms 153) = 30354201441027124994255271606121201177116884178739229864483361750451033094278348798 := by
  rw [terms, step152]
  change 2 ^ 148 ||| mask (terms 152) = 30354201441027124994255271606121201177116884178739229864483361750451033094278348798
  rw [mask152]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head153 : (terms 153).headD 0 = 148 := by rw [terms, step152]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev153 : (terms 153).getD 1 0 = 143 := by
  rw [terms, step152]
  change (terms 152).headD 0 = 143
  exact head152
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step153 : next (terms 153) = 152 := by
  apply next_mask (terms 153) 30354201441027124994255271606121201177116884178739229864483361750451033094278348798 148 143 152 mask153 head153 prev153
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask154 : mask (terms 154) = 30354201441027124994255271606121201182825874949563069388716505628249013639809335294 := by
  rw [terms, step153]
  change 2 ^ 152 ||| mask (terms 153) = 30354201441027124994255271606121201182825874949563069388716505628249013639809335294
  rw [mask153]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head154 : (terms 154).headD 0 = 152 := by rw [terms, step153]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev154 : (terms 154).getD 1 0 = 148 := by
  rw [terms, step153]
  change (terms 153).headD 0 = 148
  exact head153
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step154 : next (terms 154) = 154 := by
  apply next_mask (terms 154) 30354201441027124994255271606121201182825874949563069388716505628249013639809335294 152 148 154 mask154 head154 prev154
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask155 : mask (terms 155) = 30354201441027124994255271606121201205661838032858427485649081139440935821933281278 := by
  rw [terms, step154]
  change 2 ^ 154 ||| mask (terms 154) = 30354201441027124994255271606121201205661838032858427485649081139440935821933281278
  rw [mask154]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head155 : (terms 155).headD 0 = 154 := by rw [terms, step154]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev155 : (terms 155).getD 1 0 = 152 := by
  rw [terms, step154]
  change (terms 154).headD 0 = 152
  exact head154
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step155 : next (terms 155) = 156 := by
  apply next_mask (terms 155) 30354201441027124994255271606121201205661838032858427485649081139440935821933281278 154 152 156 mask155 head155 prev155
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask156 : mask (terms 156) = 30354201441027124994255271606121201297005690366039859873379383184208624550429065214 := by
  rw [terms, step155]
  change 2 ^ 156 ||| mask (terms 155) = 30354201441027124994255271606121201297005690366039859873379383184208624550429065214
  rw [mask155]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head156 : (terms 156).headD 0 = 156 := by rw [terms, step155]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev156 : (terms 156).getD 1 0 = 154 := by
  rw [terms, step155]
  change (terms 155).headD 0 = 154
  exact head155
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step156 : next (terms 156) = 153 := by
  apply next_mask (terms 156) 30354201441027124994255271606121201297005690366039859873379383184208624550429065214 156 154 153 mask156 head156 prev156
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask157 : mask (terms 157) = 30354201441027124994255271606121201308423671907687538921845670939804585641491038206 := by
  rw [terms, step156]
  change 2 ^ 153 ||| mask (terms 156) = 30354201441027124994255271606121201308423671907687538921845670939804585641491038206
  rw [mask156]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head157 : (terms 157).headD 0 = 153 := by rw [terms, step156]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev157 : (terms 157).getD 1 0 = 156 := by
  rw [terms, step156]
  change (terms 156).headD 0 = 156
  exact head156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step157 : next (terms 157) = 149 := by
  apply next_mask (terms 157) 30354201441027124994255271606121201308423671907687538921845670939804585641491038206 153 156 149 mask157 head157 prev157
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask158 : mask (terms 158) = 30354201441027124994255271606121201309137295754040518862374813924529333209682411518 := by
  rw [terms, step157]
  change 2 ^ 149 ||| mask (terms 157) = 30354201441027124994255271606121201309137295754040518862374813924529333209682411518
  rw [mask157]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head158 : (terms 158).headD 0 = 149 := by rw [terms, step157]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev158 : (terms 158).getD 1 0 = 153 := by
  rw [terms, step157]
  change (terms 157).headD 0 = 153
  exact head157
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step158 : next (terms 158) = 151 := by
  apply next_mask (terms 158) 30354201441027124994255271606121201309137295754040518862374813924529333209682411518 149 153 151 mask158 head158 prev158
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask159 : mask (terms 159) = 30354201441027124994255271606121201311991791139452438624491385863428323482447904766 := by
  rw [terms, step158]
  change 2 ^ 151 ||| mask (terms 158) = 30354201441027124994255271606121201311991791139452438624491385863428323482447904766
  rw [mask158]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head159 : (terms 159).headD 0 = 151 := by rw [terms, step158]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev159 : (terms 159).getD 1 0 = 149 := by
  rw [terms, step158]
  change (terms 158).headD 0 = 149
  exact head158
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step159 : next (terms 159) = 302 := by
  apply next_mask (terms 159) 30354201441027124994255271606121201311991791139452438624491385863428323482447904766 151 149 302 mask159 head159 prev159
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask160 : mask (terms 160) = 8148143935692145786100907747892784250327074886655536141997000421908911062481670307181494270 := by
  rw [terms, step159]
  change 2 ^ 302 ||| mask (terms 159) = 8148143935692145786100907747892784250327074886655536141997000421908911062481670307181494270
  rw [mask159]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head160 : (terms 160).headD 0 = 302 := by rw [terms, step159]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev160 : (terms 160).getD 1 0 = 151 := by
  rw [terms, step159]
  change (terms 159).headD 0 = 151
  exact head159
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step160 : next (terms 160) = 158 := by
  apply next_mask (terms 160) 8148143935692145786100907747892784250327074886655536141997000421908911062481670307181494270 302 151 158 mask160 head160 prev160
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask161 : mask (terms 161) = 8148143935692145786100907747892784250327075252030945474722729972830119241552425221164630014 := by
  rw [terms, step160]
  change 2 ^ 158 ||| mask (terms 160) = 8148143935692145786100907747892784250327075252030945474722729972830119241552425221164630014
  rw [mask160]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head161 : (terms 161).headD 0 = 158 := by rw [terms, step160]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev161 : (terms 161).getD 1 0 = 302 := by
  rw [terms, step160]
  change (terms 160).headD 0 = 302
  exact head160
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step161 : next (terms 161) = 155 := by
  apply next_mask (terms 161) 8148143935692145786100907747892784250327075252030945474722729972830119241552425221164630014 158 302 155 mask161 head161 prev161
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask162 : mask (terms 162) = 8148143935692145786100907747892784250327075297702871641313446166695270263936269585412521982 := by
  rw [terms, step161]
  change 2 ^ 155 ||| mask (terms 161) = 8148143935692145786100907747892784250327075297702871641313446166695270263936269585412521982
  rw [mask161]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head162 : (terms 162).headD 0 = 155 := by rw [terms, step161]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev162 : (terms 162).getD 1 0 = 158 := by
  rw [terms, step161]
  change (terms 161).headD 0 = 158
  exact head161
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step162 : next (terms 162) = 157 := by
  apply next_mask (terms 162) 8148143935692145786100907747892784250327075297702871641313446166695270263936269585412521982 155 158 157 mask162 head162 prev162
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask163 : mask (terms 163) = 8148143935692145786100907747892784250327075480390576307676310942155874353471647042404089854 := by
  rw [terms, step162]
  change 2 ^ 157 ||| mask (terms 162) = 8148143935692145786100907747892784250327075480390576307676310942155874353471647042404089854
  rw [mask162]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head163 : (terms 163).headD 0 = 157 := by rw [terms, step162]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev163 : (terms 163).getD 1 0 = 155 := by
  rw [terms, step162]
  change (terms 162).headD 0 = 155
  exact head162
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step163 : next (terms 163) = 314 := by
  apply next_mask (terms 163) 8148143935692145786100907747892784250327075480390576307676310942155874353471647042404089854 157 155 314 mask163 head163 prev163
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask164 : mask (terms 164) = 33382945580199912183208315066647144574917585237303090106730201433164339089675980241151186698238 := by
  rw [terms, step163]
  change 2 ^ 314 ||| mask (terms 163) = 33382945580199912183208315066647144574917585237303090106730201433164339089675980241151186698238
  rw [mask163]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head164 : (terms 164).headD 0 = 314 := by rw [terms, step163]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev164 : (terms 164).getD 1 0 = 157 := by
  rw [terms, step163]
  change (terms 163).headD 0 = 157
  exact head163
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step164 : next (terms 164) = 160 := by
  apply next_mask (terms 164) 33382945580199912183208315066647144574917585237303090106730201433164339089675980241151186698238 314 157 160 mask164 head164 prev164
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask165 : mask (terms 165) = 33382945580199912183208315066647144574917585238764591744061104351368023922392263260807119241214 := by
  rw [terms, step164]
  change 2 ^ 160 ||| mask (terms 164) = 33382945580199912183208315066647144574917585238764591744061104351368023922392263260807119241214
  rw [mask164]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head165 : (terms 165).headD 0 = 160 := by rw [terms, step164]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev165 : (terms 165).getD 1 0 = 314 := by
  rw [terms, step164]
  change (terms 164).headD 0 = 314
  exact head164
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step165 : next (terms 165) = 159 := by
  apply next_mask (terms 165) 33382945580199912183208315066647144574917585238764591744061104351368023922392263260807119241214 160 314 159 mask165 head165 prev165
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask166 : mask (terms 166) = 33382945580199912183208315066647144574917585239495342562726555810469866338750404770635085512702 := by
  rw [terms, step165]
  change 2 ^ 159 ||| mask (terms 165) = 33382945580199912183208315066647144574917585239495342562726555810469866338750404770635085512702
  rw [mask165]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head166 : (terms 166).headD 0 = 159 := by rw [terms, step165]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev166 : (terms 166).getD 1 0 = 160 := by
  rw [terms, step165]
  change (terms 165).headD 0 = 160
  exact head165
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step166 : next (terms 166) = 161 := by
  apply next_mask (terms 166) 33382945580199912183208315066647144574917585239495342562726555810469866338750404770635085512702 159 160 161 mask166 head166 prev166
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask167 : mask (terms 167) = 33382945580199912183208315066647144574917585242418345837388361646877236004182970809946950598654 := by
  rw [terms, step166]
  change 2 ^ 161 ||| mask (terms 166) = 33382945580199912183208315066647144574917585242418345837388361646877236004182970809946950598654
  rw [mask166]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head167 : (terms 167).headD 0 = 161 := by rw [terms, step166]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev167 : (terms 167).getD 1 0 = 159 := by
  rw [terms, step166]
  change (terms 166).headD 0 = 159
  exact head166
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step167 : next (terms 167) = 168 := by
  apply next_mask (terms 167) 33382945580199912183208315066647144574917585242418345837388361646877236004182970809946950598654 161 159 168 mask167 head167 prev167
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask168 : mask (terms 168) = 33382945580199912183208315066647144574917585616562764994099508707020553179551423841865681600510 := by
  rw [terms, step167]
  change 2 ^ 168 ||| mask (terms 167) = 33382945580199912183208315066647144574917585616562764994099508707020553179551423841865681600510
  rw [mask167]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head168 : (terms 168).headD 0 = 168 := by rw [terms, step167]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev168 : (terms 168).getD 1 0 = 161 := by
  rw [terms, step167]
  change (terms 167).headD 0 = 161
  exact head167
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step168 : next (terms 168) = 162 := by
  apply next_mask (terms 168) 33382945580199912183208315066647144574917585616562764994099508707020553179551423841865681600510 168 161 162 mask168 head168 prev168
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask169 : mask (terms 169) = 33382945580199912183208315066647144574917585622408771543423120379835292510416555920489411772414 := by
  rw [terms, step168]
  change 2 ^ 162 ||| mask (terms 168) = 33382945580199912183208315066647144574917585622408771543423120379835292510416555920489411772414
  rw [mask168]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head169 : (terms 169).headD 0 = 162 := by rw [terms, step168]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev169 : (terms 169).getD 1 0 = 168 := by
  rw [terms, step168]
  change (terms 168).headD 0 = 168
  exact head168
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step169 : next (terms 169) = 163 := by
  apply next_mask (terms 169) 33382945580199912183208315066647144574917585622408771543423120379835292510416555920489411772414 162 168 163 mask169 head169 prev169
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask170 : mask (terms 170) = 33382945580199912183208315066647144574917585634100784642070343725464771172146820077736872116222 := by
  rw [terms, step169]
  change 2 ^ 163 ||| mask (terms 169) = 33382945580199912183208315066647144574917585634100784642070343725464771172146820077736872116222
  rw [mask169]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head170 : (terms 170).headD 0 = 163 := by rw [terms, step169]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev170 : (terms 170).getD 1 0 = 162 := by
  rw [terms, step169]
  change (terms 169).headD 0 = 162
  exact head169
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step170 : next (terms 170) = 326 := by
  apply next_mask (terms 170) 33382945580199912183208315066647144574917585634100784642070343725464771172146820077736872116222 163 162 326 mask170 head170 prev170
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask171 : mask (terms 171) = 136736553244518445185464597509917982479148007016459878061252733244347527221133142021547310436057086 := by
  rw [terms, step170]
  change 2 ^ 326 ||| mask (terms 170) = 136736553244518445185464597509917982479148007016459878061252733244347527221133142021547310436057086
  rw [mask170]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head171 : (terms 171).headD 0 = 326 := by rw [terms, step170]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev171 : (terms 171).getD 1 0 = 163 := by
  rw [terms, step170]
  change (terms 170).headD 0 = 163
  exact head170
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step171 : next (terms 171) = 164 := by
  apply next_mask (terms 171) 136736553244518445185464597509917982479148007016459878061252733244347527221133142021547310436057086 326 163 164 mask171 head171 prev171
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask172 : mask (terms 172) = 136736553244518445185464597509917982479148007016483262087450027691038786178456602549861805356744702 := by
  rw [terms, step171]
  change 2 ^ 164 ||| mask (terms 171) = 136736553244518445185464597509917982479148007016483262087450027691038786178456602549861805356744702
  rw [mask171]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head172 : (terms 172).headD 0 = 164 := by rw [terms, step171]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev172 : (terms 172).getD 1 0 = 326 := by
  rw [terms, step171]
  change (terms 171).headD 0 = 326
  exact head171
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step172 : next (terms 172) = 165 := by
  apply next_mask (terms 172) 136736553244518445185464597509917982479148007016483262087450027691038786178456602549861805356744702 164 326 165 mask172 head172 prev172
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask173 : mask (terms 173) = 136736553244518445185464597509917982479148007016530030139844616584421304093103523606490795198119934 := by
  rw [terms, step172]
  change 2 ^ 165 ||| mask (terms 172) = 136736553244518445185464597509917982479148007016530030139844616584421304093103523606490795198119934
  rw [mask172]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head173 : (terms 173).headD 0 = 165 := by rw [terms, step172]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev173 : (terms 173).getD 1 0 = 164 := by
  rw [terms, step172]
  change (terms 172).headD 0 = 164
  exact head172
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step173 : next (terms 173) = 170 := by
  apply next_mask (terms 173) 136736553244518445185464597509917982479148007016530030139844616584421304093103523606490795198119934 165 164 170 mask173 head173 prev173
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask174 : mask (terms 174) = 136736553244518445185464597509917982479148007018026607816471461172661877361804997418618470122127358 := by
  rw [terms, step173]
  change 2 ^ 170 ||| mask (terms 173) = 136736553244518445185464597509917982479148007018026607816471461172661877361804997418618470122127358
  rw [mask173]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head174 : (terms 174).headD 0 = 170 := by rw [terms, step173]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev174 : (terms 174).getD 1 0 = 165 := by
  rw [terms, step173]
  change (terms 173).headD 0 = 165
  exact head173
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step174 : next (terms 174) = 172 := by
  apply next_mask (terms 174) 136736553244518445185464597509917982479148007018026607816471461172661877361804997418618470122127358 170 165 172 mask174 head174 prev174
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask175 : mask (terms 175) = 136736553244518445185464597509917982479148007024012918522978839525624170436610892667129169818157054 := by
  rw [terms, step174]
  change 2 ^ 172 ||| mask (terms 174) = 136736553244518445185464597509917982479148007024012918522978839525624170436610892667129169818157054
  rw [mask174]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head175 : (terms 175).headD 0 = 172 := by rw [terms, step174]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev175 : (terms 175).getD 1 0 = 170 := by
  rw [terms, step174]
  change (terms 174).headD 0 = 170
  exact head174
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step175 : next (terms 175) = 174 := by
  apply next_mask (terms 175) 136736553244518445185464597509917982479148007024012918522978839525624170436610892667129169818157054 172 170 174 mask175 head175 prev175
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask176 : mask (terms 176) = 136736553244518445185464597509917982479148007047958161349008352937473342735834473661171968602275838 := by
  rw [terms, step175]
  change 2 ^ 174 ||| mask (terms 175) = 136736553244518445185464597509917982479148007047958161349008352937473342735834473661171968602275838
  rw [mask175]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head176 : (terms 176).headD 0 = 174 := by rw [terms, step175]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev176 : (terms 176).getD 1 0 = 172 := by
  rw [terms, step175]
  change (terms 175).headD 0 = 172
  exact head175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step176 : next (terms 176) = 171 := by
  apply next_mask (terms 176) 136736553244518445185464597509917982479148007047958161349008352937473342735834473661171968602275838 174 172 171 mask176 head176 prev176
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask177 : mask (terms 177) = 136736553244518445185464597509917982479148007050951316702262042113954489273237421285427318450290686 := by
  rw [terms, step176]
  change 2 ^ 171 ||| mask (terms 176) = 136736553244518445185464597509917982479148007050951316702262042113954489273237421285427318450290686
  rw [mask176]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head177 : (terms 177).headD 0 = 171 := by rw [terms, step176]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev177 : (terms 177).getD 1 0 = 174 := by
  rw [terms, step176]
  change (terms 176).headD 0 = 174
  exact head176
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step177 : next (terms 177) = 167 := by
  apply next_mask (terms 177) 136736553244518445185464597509917982479148007050951316702262042113954489273237421285427318450290686 171 174 167 mask177 head177 prev177
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask178 : mask (terms 178) = 136736553244518445185464597509917982479148007051138388911840397687484560931825105511943277815791614 := by
  rw [terms, step177]
  change 2 ^ 167 ||| mask (terms 177) = 136736553244518445185464597509917982479148007051138388911840397687484560931825105511943277815791614
  rw [mask177]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head178 : (terms 178).headD 0 = 167 := by rw [terms, step177]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev178 : (terms 178).getD 1 0 = 171 := by
  rw [terms, step177]
  change (terms 177).headD 0 = 171
  exact head177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step178 : next (terms 178) = 169 := by
  apply next_mask (terms 178) 136736553244518445185464597509917982479148007051138388911840397687484560931825105511943277815791614 167 171 169 mask178 head178 prev178
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask179 : mask (terms 179) = 136736553244518445185464597509917982479148007051886677750153819981604847566175842418007115277795326 := by
  rw [terms, step178]
  change 2 ^ 169 ||| mask (terms 178) = 136736553244518445185464597509917982479148007051886677750153819981604847566175842418007115277795326
  rw [mask178]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head179 : (terms 179).headD 0 = 169 := by rw [terms, step178]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev179 : (terms 179).getD 1 0 = 167 := by
  rw [terms, step178]
  change (terms 178).headD 0 = 167
  exact head178
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step179 : next (terms 179) = 182 := by
  apply next_mask (terms 179) 136736553244518445185464597509917982479148007051886677750153819981604847566175842418007115277795326 169 167 182 mask179 head179 prev179
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask180 : mask (terms 180) = 136736553244518445185464597509917982479148013181868841213709253414992956167412576892963604012204030 := by
  rw [terms, step179]
  change 2 ^ 182 ||| mask (terms 179) = 136736553244518445185464597509917982479148013181868841213709253414992956167412576892963604012204030
  rw [mask179]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head180 : (terms 180).headD 0 = 182 := by rw [terms, step179]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev180 : (terms 180).getD 1 0 = 169 := by
  rw [terms, step179]
  change (terms 179).headD 0 = 169
  exact head179
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step180 : next (terms 180) = 175 := by
  apply next_mask (terms 180) 136736553244518445185464597509917982479148013181868841213709253414992956167412576892963604012204030 182 169 175 mask180 head180 prev180
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask181 : mask (terms 181) = 136736553244518445185464597509917982479148013229759326865768280238691300765859738881049201580441598 := by
  rw [terms, step180]
  change 2 ^ 175 ||| mask (terms 180) = 136736553244518445185464597509917982479148013229759326865768280238691300765859738881049201580441598
  rw [mask180]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head181 : (terms 181).headD 0 = 175 := by rw [terms, step180]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev181 : (terms 181).getD 1 0 = 182 := by
  rw [terms, step180]
  change (terms 180).headD 0 = 182
  exact head180
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step181 : next (terms 181) = 173 := by
  apply next_mask (terms 181) 136736553244518445185464597509917982479148013229759326865768280238691300765859738881049201580441598 175 182 173 mask181 head181 prev181
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask182 : mask (terms 182) = 136736553244518445185464597509917982479148013241731948278783036944615886915471529378070600972500990 := by
  rw [terms, step181]
  change 2 ^ 173 ||| mask (terms 181) = 136736553244518445185464597509917982479148013241731948278783036944615886915471529378070600972500990
  rw [mask181]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head182 : (terms 182).headD 0 = 173 := by rw [terms, step181]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev182 : (terms 182).getD 1 0 = 175 := by
  rw [terms, step181]
  change (terms 181).headD 0 = 175
  exact head181
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step182 : next (terms 182) = 176 := by
  apply next_mask (terms 182) 136736553244518445185464597509917982479148013241731948278783036944615886915471529378070600972500990 173 175 176 mask182 head182 prev182
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask183 : mask (terms 183) = 136736553244518445185464597509917982479148013337512919582901090592012576112365853354241796108976126 := by
  rw [terms, step182]
  change 2 ^ 176 ||| mask (terms 182) = 136736553244518445185464597509917982479148013337512919582901090592012576112365853354241796108976126
  rw [mask182]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head183 : (terms 183).headD 0 = 176 := by rw [terms, step182]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev183 : (terms 183).getD 1 0 = 173 := by
  rw [terms, step182]
  change (terms 182).headD 0 = 173
  exact head182
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step183 : next (terms 183) = 180 := by
  apply next_mask (terms 183) 136736553244518445185464597509917982479148013337512919582901090592012576112365853354241796108976126 176 173 180 mask183 head183 prev183
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask184 : mask (terms 184) = 136736553244518445185464597509917982479148014870008460448789948950359603262675036972980918292578302 := by
  rw [terms, step183]
  change 2 ^ 180 ||| mask (terms 183) = 136736553244518445185464597509917982479148014870008460448789948950359603262675036972980918292578302
  rw [mask183]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head184 : (terms 184).headD 0 = 180 := by rw [terms, step183]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev184 : (terms 184).getD 1 0 = 176 := by
  rw [terms, step183]
  change (terms 183).headD 0 = 176
  exact head183
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step184 : next (terms 184) = 177 := by
  apply next_mask (terms 184) 136736553244518445185464597509917982479148014870008460448789948950359603262675036972980918292578302 180 176 177 mask184 head184 prev184
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask185 : mask (terms 185) = 136736553244518445185464597509917982479148015061570403057026056245152981656463684925323308565528574 := by
  rw [terms, step184]
  change 2 ^ 177 ||| mask (terms 184) = 136736553244518445185464597509917982479148015061570403057026056245152981656463684925323308565528574
  rw [mask184]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head185 : (terms 185).headD 0 = 177 := by rw [terms, step184]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev185 : (terms 185).getD 1 0 = 180 := by
  rw [terms, step184]
  change (terms 184).headD 0 = 180
  exact head184
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step185 : next (terms 185) = 179 := by
  apply next_mask (terms 185) 136736553244518445185464597509917982479148015061570403057026056245152981656463684925323308565528574 177 180 179 mask185 head185 prev185
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask186 : mask (terms 186) = 136736553244518445185464597509917982479148015827818173489970485424326495231618276734692869657329662 := by
  rw [terms, step185]
  change 2 ^ 179 ||| mask (terms 185) = 136736553244518445185464597509917982479148015827818173489970485424326495231618276734692869657329662
  rw [mask185]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head186 : (terms 186).headD 0 = 179 := by rw [terms, step185]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev186 : (terms 186).getD 1 0 = 177 := by
  rw [terms, step185]
  change (terms 185).headD 0 = 177
  exact head185
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step186 : next (terms 186) = 358 := by
  apply next_mask (terms 186) 136736553244518445185464597509917982479148015827818173489970485424326495231618276734692869657329662 179 177 358 mask186 head186 prev186
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask187 : mask (terms 187) = 587135645830194860216888594382798854353838619706227983504640916373022741702978606097543026330885045415313406 := by
  rw [terms, step186]
  change 2 ^ 358 ||| mask (terms 186) = 587135645830194860216888594382798854353838619706227983504640916373022741702978606097543026330885045415313406
  rw [mask186]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head187 : (terms 187).headD 0 = 358 := by rw [terms, step186]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev187 : (terms 187).getD 1 0 = 179 := by
  rw [terms, step186]
  change (terms 186).headD 0 = 179
  exact head186
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step187 : next (terms 187) = 184 := by
  apply next_mask (terms 187) 587135645830194860216888594382798854353838619706227983504640916373022741702978606097543026330885045415313406 358 179 184 mask187 head187 prev187
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask188 : mask (terms 188) = 587135645830194860216888594382798854353838619706228008024569570227244475436531040502489964230711000352948222 := by
  rw [terms, step187]
  change 2 ^ 184 ||| mask (terms 187) = 587135645830194860216888594382798854353838619706228008024569570227244475436531040502489964230711000352948222
  rw [mask187]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head188 : (terms 188).headD 0 = 184 := by rw [terms, step187]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev188 : (terms 188).getD 1 0 = 358 := by
  rw [terms, step187]
  change (terms 187).headD 0 = 358
  exact head187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step188 : next (terms 188) = 181 := by
  apply next_mask (terms 188) 587135645830194860216888594382798854353838619706228008024569570227244475436531040502489964230711000352948222 184 358 181 mask188 head188 prev188
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask189 : mask (terms 189) = 587135645830194860216888594382798854353838619706228011089560651959022192153225094803108331468189244720152574 := by
  rw [terms, step188]
  change 2 ^ 181 ||| mask (terms 188) = 587135645830194860216888594382798854353838619706228011089560651959022192153225094803108331468189244720152574
  rw [mask188]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head189 : (terms 189).headD 0 = 181 := by rw [terms, step188]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev189 : (terms 189).getD 1 0 = 184 := by
  rw [terms, step188]
  change (terms 188).headD 0 = 184
  exact head188
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step189 : next (terms 189) = 183 := by
  apply next_mask (terms 189) 587135645830194860216888594382798854353838619706228011089560651959022192153225094803108331468189244720152574 181 184 183 mask189 head189 prev189
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask190 : mask (terms 190) = 587135645830194860216888594382798854353838619706228023349524978886133059020001312005581800418102222188969982 := by
  rw [terms, step189]
  change 2 ^ 183 ||| mask (terms 189) = 587135645830194860216888594382798854353838619706228023349524978886133059020001312005581800418102222188969982
  rw [mask189]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head190 : (terms 190).headD 0 = 183 := by rw [terms, step189]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev190 : (terms 190).getD 1 0 = 181 := by
  rw [terms, step189]
  change (terms 189).headD 0 = 181
  exact head189
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step190 : next (terms 190) = 186 := by
  apply next_mask (terms 190) 587135645830194860216888594382798854353838619706228023349524978886133059020001312005581800418102222188969982 183 181 186 mask190 head190 prev190
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask191 : mask (terms 191) = 587135645830194860216888594382798854353838619706228121429239594303019993954211049625369552017406041939509246 := by
  rw [terms, step190]
  change 2 ^ 186 ||| mask (terms 190) = 587135645830194860216888594382798854353838619706228121429239594303019993954211049625369552017406041939509246
  rw [mask190]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head191 : (terms 191).headD 0 = 186 := by rw [terms, step190]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev191 : (terms 191).getD 1 0 = 183 := by
  rw [terms, step190]
  change (terms 190).headD 0 = 183
  exact head190
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step191 : next (terms 191) = 188 := by
  apply next_mask (terms 191) 587135645830194860216888594382798854353838619706228121429239594303019993954211049625369552017406041939509246 186 183 188 mask191 head191 prev191
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask192 : mask (terms 192) = 587135645830194860216888594382798854353838619706228513748098055970567733691050000104520558414621320941666302 := by
  rw [terms, step191]
  change 2 ^ 188 ||| mask (terms 191) = 587135645830194860216888594382798854353838619706228513748098055970567733691050000104520558414621320941666302
  rw [mask191]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head192 : (terms 192).headD 0 = 188 := by rw [terms, step191]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev192 : (terms 192).getD 1 0 = 186 := by
  rw [terms, step191]
  change (terms 191).headD 0 = 186
  exact head191
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step192 : next (terms 192) = 190 := by
  apply next_mask (terms 192) 587135645830194860216888594382798854353838619706228513748098055970567733691050000104520558414621320941666302 188 186 190 mask192 head192 prev192
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask193 : mask (terms 193) = 587135645830194860216888594382798854353838619706230083023531902640758692638405802021124584003482436950294526 := by
  rw [terms, step192]
  change 2 ^ 190 ||| mask (terms 192) = 587135645830194860216888594382798854353838619706230083023531902640758692638405802021124584003482436950294526
  rw [mask192]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head193 : (terms 193).headD 0 = 190 := by rw [terms, step192]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev193 : (terms 193).getD 1 0 = 188 := by
  rw [terms, step192]
  change (terms 192).headD 0 = 188
  exact head192
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step193 : next (terms 193) = 185 := by
  apply next_mask (terms 193) 587135645830194860216888594382798854353838619706230083023531902640758692638405802021124584003482436950294526 190 188 185 mask193 head193 prev193
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask194 : mask (terms 194) = 587135645830194860216888594382798854353838619706230132063389210349202160105510670831018459803134346825564158 := by
  rw [terms, step193]
  change 2 ^ 185 ||| mask (terms 193) = 587135645830194860216888594382798854353838619706230132063389210349202160105510670831018459803134346825564158
  rw [mask193]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head194 : (terms 194).headD 0 = 185 := by rw [terms, step193]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev194 : (terms 194).getD 1 0 = 190 := by
  rw [terms, step193]
  change (terms 193).headD 0 = 190
  exact head193
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step194 : next (terms 194) = 187 := by
  apply next_mask (terms 194) 587135645830194860216888594382798854353838619706230132063389210349202160105510670831018459803134346825564158 185 190 187 mask194 head194 prev194
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask195 : mask (terms 195) = 587135645830194860216888594382798854353838619706230328222818441182976029973930146070593963001741986326642686 := by
  rw [terms, step194]
  change 2 ^ 187 ||| mask (terms 194) = 587135645830194860216888594382798854353838619706230328222818441182976029973930146070593963001741986326642686
  rw [mask194]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head195 : (terms 195).headD 0 = 187 := by rw [terms, step194]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev195 : (terms 195).getD 1 0 = 185 := by
  rw [terms, step194]
  change (terms 194).headD 0 = 185
  exact head194
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step195 : next (terms 195) = 198 := by
  apply next_mask (terms 195) 587135645830194860216888594382798854353838619706230328222818441182976029973930146070593963001741986326642686 187 185 198 mask195 head195 prev195
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask196 : mask (terms 196) = 587135645830194860216888594382798854353838619706632062733883188751861520497015436721224513750187684535468030 := by
  rw [terms, step195]
  change 2 ^ 198 ||| mask (terms 195) = 587135645830194860216888594382798854353838619706632062733883188751861520497015436721224513750187684535468030
  rw [mask195]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head196 : (terms 196).headD 0 = 198 := by rw [terms, step195]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev196 : (terms 196).getD 1 0 = 187 := by
  rw [terms, step195]
  change (terms 195).headD 0 = 187
  exact head195
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step196 : next (terms 196) = 189 := by
  apply next_mask (terms 196) 587135645830194860216888594382798854353838619706632062733883188751861520497015436721224513750187684535468030 198 187 189 mask196 head196 prev196
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask197 : mask (terms 197) = 587135645830194860216888594382798854353838619706632847371600112086956999970693337679526526544618242539782142 := by
  rw [terms, step196]
  change 2 ^ 189 ||| mask (terms 196) = 587135645830194860216888594382798854353838619706632847371600112086956999970693337679526526544618242539782142
  rw [mask196]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head197 : (terms 197).headD 0 = 189 := by rw [terms, step196]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev197 : (terms 197).getD 1 0 = 198 := by
  rw [terms, step196]
  change (terms 196).headD 0 = 198
  exact head196
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step197 : next (terms 197) = 191 := by
  apply next_mask (terms 197) 587135645830194860216888594382798854353838619706632847371600112086956999970693337679526526544618242539782142 189 198 191 mask197 head197 prev197
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask198 : mask (terms 198) = 587135645830194860216888594382798854353838619706635985922467805427338917865404941512734577722340474557038590 := by
  rw [terms, step197]
  change 2 ^ 191 ||| mask (terms 197) = 587135645830194860216888594382798854353838619706635985922467805427338917865404941512734577722340474557038590
  rw [mask197]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head198 : (terms 198).headD 0 = 191 := by rw [terms, step197]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev198 : (terms 198).getD 1 0 = 189 := by
  rw [terms, step197]
  change (terms 197).headD 0 = 189
  exact head197
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step198 : next (terms 198) = 382 := by
  apply next_mask (terms 198) 587135645830194860216888594382798854353838619706635985922467805427338917865404941512734577722340474557038590 191 189 382 mask198 head198 prev198
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask199 : mask (terms 199) = 9850502136234265633264620241924497834068789171454981373623059273529235870213220518258508076455806632542131554615294 := by
  rw [terms, step198]
  change 2 ^ 382 ||| mask (terms 198) = 9850502136234265633264620241924497834068789171454981373623059273529235870213220518258508076455806632542131554615294
  rw [mask198]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head199 : (terms 199).headD 0 = 382 := by rw [terms, step198]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev199 : (terms 199).getD 1 0 = 191 := by
  rw [terms, step198]
  change (terms 198).headD 0 = 191
  exact head198
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step199 : next (terms 199) = 192 := by
  apply next_mask (terms 199) 9850502136234265633264620241924497834068789171454981373623059273529235870213220518258508076455806632542131554615294 382 191 192 mask199 head199 prev199
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask200 : mask (terms 200) = 9850502136234265633264620241924497834068789171454981373629336375264622550977056307681715742871908987986595589128190 := by
  rw [terms, step199]
  change 2 ^ 192 ||| mask (terms 199) = 9850502136234265633264620241924497834068789171454981373629336375264622550977056307681715742871908987986595589128190
  rw [mask199]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head200 : (terms 200).headD 0 = 192 := by rw [terms, step199]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev200 : (terms 200).getD 1 0 = 382 := by
  rw [terms, step199]
  change (terms 199).headD 0 = 382
  exact head199
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step200 : next (terms 200) = 193 := by
  apply next_mask (terms 200) 9850502136234265633264620241924497834068789171454981373629336375264622550977056307681715742871908987986595589128190 192 382 193 mask200 head200 prev200
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask201 : mask (terms 201) = 9850502136234265633264620241924497834068789171454981373641890578735395912504727886528131075704113698875523658153982 := by
  rw [terms, step200]
  change 2 ^ 193 ||| mask (terms 200) = 9850502136234265633264620241924497834068789171454981373641890578735395912504727886528131075704113698875523658153982
  rw [mask200]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head201 : (terms 201).headD 0 = 193 := by rw [terms, step200]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev201 : (terms 201).getD 1 0 = 192 := by
  rw [terms, step200]
  change (terms 200).headD 0 = 192
  exact head200
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step201 : next (terms 201) = 386 := by
  apply next_mask (terms 201) 9850502136234265633264620241924497834068789171454981373641890578735395912504727886528131075704113698875523658153982 193 192 386 mask201 head201 prev201
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask202 : mask (terms 202) = 167458526921812182482380780642498953054387746253316768045435064195718282998493570332185196095243776262102035619381246 := by
  rw [terms, step201]
  change 2 ^ 386 ||| mask (terms 201) = 167458526921812182482380780642498953054387746253316768045435064195718282998493570332185196095243776262102035619381246
  rw [mask201]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head202 : (terms 202).headD 0 = 386 := by rw [terms, step201]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev202 : (terms 202).getD 1 0 = 193 := by
  rw [terms, step201]
  change (terms 201).headD 0 = 193
  exact head201
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step202 : next (terms 202) = 194 := by
  apply next_mask (terms 202) 167458526921812182482380780642498953054387746253316768045435064195718282998493570332185196095243776262102035619381246 386 193 194 mask202 head202 prev202
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask203 : mask (terms 203) = 167458526921812182482380780642498953054387746253316768045460172602659829721548913489878026760908185683879891757432830 := by
  rw [terms, step202]
  change 2 ^ 194 ||| mask (terms 202) = 167458526921812182482380780642498953054387746253316768045460172602659829721548913489878026760908185683879891757432830
  rw [mask202]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head203 : (terms 203).headD 0 = 194 := by rw [terms, step202]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev203 : (terms 203).getD 1 0 = 386 := by
  rw [terms, step202]
  change (terms 202).headD 0 = 386
  exact head202
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step203 : next (terms 203) = 195 := by
  apply next_mask (terms 203) 167458526921812182482380780642498953054387746253316768045460172602659829721548913489878026760908185683879891757432830 194 386 195 mask203 head203 prev203
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask204 : mask (terms 204) = 167458526921812182482380780642498953054387746253316768045510389416542923167659599805263688092237004527435604033535998 := by
  rw [terms, step203]
  change 2 ^ 195 ||| mask (terms 203) = 167458526921812182482380780642498953054387746253316768045510389416542923167659599805263688092237004527435604033535998
  rw [mask203]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head204 : (terms 204).headD 0 = 195 := by rw [terms, step203]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev204 : (terms 204).getD 1 0 = 194 := by
  rw [terms, step203]
  change (terms 203).headD 0 = 194
  exact head203
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step204 : next (terms 204) = 200 := by
  apply next_mask (terms 204) 167458526921812182482380780642498953054387746253316768045510389416542923167659599805263688092237004527435604033535998 195 194 200 mask204 head204 prev204
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask205 : mask (terms 205) = 167458526921812182482380780642498953054387746253316768047117327460801913443201561897604850694759207521218396868837374 := by
  rw [terms, step204]
  change 2 ^ 200 ||| mask (terms 204) = 167458526921812182482380780642498953054387746253316768047117327460801913443201561897604850694759207521218396868837374
  rw [mask204]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head205 : (terms 205).headD 0 = 200 := by rw [terms, step204]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev205 : (terms 205).getD 1 0 = 195 := by
  rw [terms, step204]
  change (terms 204).headD 0 = 195
  exact head204
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step205 : next (terms 205) = 196 := by
  apply next_mask (terms 205) 167458526921812182482380780642498953054387746253316768047117327460801913443201561897604850694759207521218396868837374 200 195 196 mask205 head205 prev205
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask206 : mask (terms 206) = 167458526921812182482380780642498953054387746253316768047217761088568100335422934528376173357416845208329821421043710 := by
  rw [terms, step205]
  change 2 ^ 196 ||| mask (terms 205) = 167458526921812182482380780642498953054387746253316768047217761088568100335422934528376173357416845208329821421043710
  rw [mask205]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head206 : (terms 206).headD 0 = 196 := by rw [terms, step205]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev206 : (terms 206).getD 1 0 = 200 := by
  rw [terms, step205]
  change (terms 205).headD 0 = 200
  exact head205
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step206 : next (terms 206) = 197 := by
  apply next_mask (terms 206) 167458526921812182482380780642498953054387746253316768047217761088568100335422934528376173357416845208329821421043710 196 200 197 mask206 head206 prev206
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask207 : mask (terms 207) = 167458526921812182482380780642498953054387746253316768047418628344100474119865679789918818682732120582552670525456382 := by
  rw [terms, step206]
  change 2 ^ 197 ||| mask (terms 206) = 167458526921812182482380780642498953054387746253316768047418628344100474119865679789918818682732120582552670525456382
  rw [mask206]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head207 : (terms 207).headD 0 = 197 := by rw [terms, step206]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev207 : (terms 207).getD 1 0 = 196 := by
  rw [terms, step206]
  change (terms 206).headD 0 = 196
  exact head206
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step207 : next (terms 207) = 394 := by
  apply next_mask (terms 207) 167458526921812182482380780642498953054387746253316768047418628344100474119865679789918818682732120582552670525456382 197 196 394 mask207 head207 prev207
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask208 : mask (terms 208) = 40515112872029758895856117843189559489456040759209934156026471074291719568133009345878127463684885736768539732599635966 := by
  rw [terms, step207]
  change 2 ^ 394 ||| mask (terms 207) = 40515112872029758895856117843189559489456040759209934156026471074291719568133009345878127463684885736768539732599635966
  rw [mask207]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head208 : (terms 208).headD 0 = 394 := by rw [terms, step207]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev208 : (terms 208).getD 1 0 = 197 := by
  rw [terms, step207]
  change (terms 207).headD 0 = 197
  exact head207
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step208 : next (terms 208) = 202 := by
  apply next_mask (terms 208) 40515112872029758895856117843189559489456040759209934156026471074291719568133009345878127463684885736768539732599635966 394 197 202 mask208 head208 prev208
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask209 : mask (terms 209) = 40515112872029758895856117843189559489456040759209934156032898826468755529235177194247492114094974548743670903940841470 := by
  rw [terms, step208]
  change 2 ^ 202 ||| mask (terms 208) = 40515112872029758895856117843189559489456040759209934156032898826468755529235177194247492114094974548743670903940841470
  rw [mask208]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head209 : (terms 209).headD 0 = 202 := by rw [terms, step208]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev209 : (terms 209).getD 1 0 = 394 := by
  rw [terms, step208]
  change (terms 208).headD 0 = 394
  exact head208
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step209 : next (terms 209) = 199 := by
  apply next_mask (terms 209) 40515112872029758895856117843189559489456040759209934156032898826468755529235177194247492114094974548743670903940841470 202 394 199 mask209 head209 prev209
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask210 : mask (terms 210) = 40515112872029758895856117843189559489456040759209934156033702295490885024372948175293662695396235650240562300358492158 := by
  rw [terms, step209]
  change 2 ^ 199 ||| mask (terms 209) = 40515112872029758895856117843189559489456040759209934156033702295490885024372948175293662695396235650240562300358492158
  rw [mask209]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head210 : (terms 210).headD 0 = 199 := by rw [terms, step209]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev210 : (terms 210).getD 1 0 = 202 := by
  rw [terms, step209]
  change (terms 209).headD 0 = 202
  exact head209
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step210 : next (terms 210) = 201 := by
  apply next_mask (terms 210) 40515112872029758895856117843189559489456040759209934156033702295490885024372948175293662695396235650240562300358492158 199 202 201 mask210 head210 prev210
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask211 : mask (terms 211) = 40515112872029758895856117843189559489456040759209934156036916171579403004924032099478345020601280056228127886029094910 := by
  rw [terms, step210]
  change 2 ^ 201 ||| mask (terms 210) = 40515112872029758895856117843189559489456040759209934156036916171579403004924032099478345020601280056228127886029094910
  rw [mask210]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head211 : (terms 211).headD 0 = 201 := by rw [terms, step210]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev211 : (terms 211).getD 1 0 = 199 := by
  rw [terms, step210]
  change (terms 210).headD 0 = 199
  exact head210
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step211 : next (terms 211) = 204 := by
  apply next_mask (terms 211) 40515112872029758895856117843189559489456040759209934156036916171579403004924032099478345020601280056228127886029094910 201 199 204 mask211 head211 prev211
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask212 : mask (terms 212) = 40515112872029758895856117843189559489456040759209934156062627180287546849332703492955803622241635304128652571393916926 := by
  rw [terms, step211]
  change 2 ^ 204 ||| mask (terms 211) = 40515112872029758895856117843189559489456040759209934156062627180287546849332703492955803622241635304128652571393916926
  rw [mask211]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head212 : (terms 212).headD 0 = 204 := by rw [terms, step211]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev212 : (terms 212).getD 1 0 = 201 := by
  rw [terms, step211]
  change (terms 211).headD 0 = 201
  exact head211
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step212 : next (terms 212) = 207 := by
  apply next_mask (terms 212) 40515112872029758895856117843189559489456040759209934156062627180287546849332703492955803622241635304128652571393916926 204 201 207 mask212 head212 prev212
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask213 : mask (terms 213) = 40515112872029758895856117843189559489456040759209934156268315249952697604602074640775472435364477287332850054312493054 := by
  rw [terms, step212]
  change 2 ^ 207 ||| mask (terms 212) = 40515112872029758895856117843189559489456040759209934156268315249952697604602074640775472435364477287332850054312493054
  rw [mask212]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head213 : (terms 213).headD 0 = 207 := by rw [terms, step212]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev213 : (terms 213).getD 1 0 = 204 := by
  rw [terms, step212]
  change (terms 212).headD 0 = 204
  exact head212
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step213 : next (terms 213) = 210 := by
  apply next_mask (terms 213) 40515112872029758895856117843189559489456040759209934156268315249952697604602074640775472435364477287332850054312493054 207 204 210 mask213 head213 prev213
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask214 : mask (terms 214) = 40515112872029758895856117843189559489456040759209934157913819807273903646757043823332822940347213152966429917661102078 := by
  rw [terms, step213]
  change 2 ^ 210 ||| mask (terms 213) = 40515112872029758895856117843189559489456040759209934157913819807273903646757043823332822940347213152966429917661102078
  rw [mask213]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head214 : (terms 214).headD 0 = 210 := by rw [terms, step213]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev214 : (terms 214).getD 1 0 = 207 := by
  rw [terms, step213]
  change (terms 213).headD 0 = 207
  exact head213
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step214 : next (terms 214) = 203 := by
  apply next_mask (terms 214) 40515112872029758895856117843189559489456040759209934157913819807273903646757043823332822940347213152966429917661102078 210 207 203 mask214 head214 prev214
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask215 : mask (terms 215) = 40515112872029758895856117843189559489456040759209934157926675311627975568961379520071552241167390776916692260343513086 := by
  rw [terms, step214]
  change 2 ^ 203 ||| mask (terms 214) = 40515112872029758895856117843189559489456040759209934157926675311627975568961379520071552241167390776916692260343513086
  rw [mask214]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head215 : (terms 215).headD 0 = 203 := by rw [terms, step214]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev215 : (terms 215).getD 1 0 = 210 := by
  rw [terms, step214]
  change (terms 214).headD 0 = 210
  exact head214
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step215 : next (terms 215) = 205 := by
  apply next_mask (terms 215) 40515112872029758895856117843189559489456040759209934157926675311627975568961379520071552241167390776916692260343513086 203 210 205 mask215 head215 prev215
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask216 : mask (terms 216) = 40515112872029758895856117843189559489456040759209934157978097329044263257778722307026469444448101272717741631073157118 := by
  rw [terms, step215]
  change 2 ^ 205 ||| mask (terms 215) = 40515112872029758895856117843189559489456040759209934157978097329044263257778722307026469444448101272717741631073157118
  rw [mask215]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head216 : (terms 216).headD 0 = 205 := by rw [terms, step215]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev216 : (terms 216).getD 1 0 = 203 := by
  rw [terms, step215]
  change (terms 215).headD 0 = 203
  exact head215
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step216 : next (terms 216) = 215 := by
  apply next_mask (terms 216) 40515112872029758895856117843189559489456040759209934157978097329044263257778722307026469444448101272717741631073157118 205 203 215 mask216 head216 prev216
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask217 : mask (terms 217) = 40515112872029758895856117843189559489456040759209934210634243163322856606737736148861685603895648972992297258228645886 := by
  rw [terms, step216]
  change 2 ^ 215 ||| mask (terms 216) = 40515112872029758895856117843189559489456040759209934210634243163322856606737736148861685603895648972992297258228645886
  rw [mask216]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head217 : (terms 217).headD 0 = 215 := by rw [terms, step216]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev217 : (terms 217).getD 1 0 = 205 := by
  rw [terms, step216]
  change (terms 216).headD 0 = 205
  exact head216
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step217 : next (terms 217) = 220 := by
  apply next_mask (terms 217) 40515112872029758895856117843189559489456040759209934210634243163322856606737736148861685603895648972992297258228645886 215 205 220 mask217 head217 prev217
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask218 : mask (terms 218) = 40515112872029758895856117843189559489456040759209935895630909860237843773426179087588602706217175381778077327204286462 := by
  rw [terms, step217]
  change 2 ^ 220 ||| mask (terms 217) = 40515112872029758895856117843189559489456040759209935895630909860237843773426179087588602706217175381778077327204286462
  rw [mask217]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head218 : (terms 218).headD 0 = 220 := by rw [terms, step217]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev218 : (terms 218).getD 1 0 = 215 := by
  rw [terms, step217]
  change (terms 217).headD 0 = 215
  exact head217
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step218 : next (terms 218) = 208 := by
  apply next_mask (terms 218) 40515112872029758895856117843189559489456040759209935895630909860237843773426179087588602706217175381778077327204286462 220 215 208 mask218 head218 prev218
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask219 : mask (terms 219) = 40515112872029758895856117843189559489456040759209935896042285999568145283964921383227940332462859348186472293041438718 := by
  rw [terms, step218]
  change 2 ^ 208 ||| mask (terms 218) = 40515112872029758895856117843189559489456040759209935896042285999568145283964921383227940332462859348186472293041438718
  rw [mask218]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head219 : (terms 219).headD 0 = 208 := by rw [terms, step218]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev219 : (terms 219).getD 1 0 = 220 := by
  rw [terms, step218]
  change (terms 218).headD 0 = 220
  exact head218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step219 : next (terms 219) = 209 := by
  apply next_mask (terms 219) 40515112872029758895856117843189559489456040759209935896042285999568145283964921383227940332462859348186472293041438718 208 220 209 mask219 head219 prev219
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask220 : mask (terms 220) = 40515112872029758895856117843189559489456040759209935896865038278228748305042405974506615584954227281003262224715743230 := by
  rw [terms, step219]
  change 2 ^ 209 ||| mask (terms 219) = 40515112872029758895856117843189559489456040759209935896865038278228748305042405974506615584954227281003262224715743230
  rw [mask219]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head220 : (terms 220).headD 0 = 209 := by rw [terms, step219]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev220 : (terms 220).getD 1 0 = 208 := by
  rw [terms, step219]
  change (terms 219).headD 0 = 208
  exact head219
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step220 : next (terms 220) = 228 := by
  apply next_mask (terms 220) 40515112872029758895856117843189559489456040759209935896865038278228748305042405974506615584954227281003262224715743230 209 208 228 mask220 head220 prev220
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask221 : mask (terms 221) = 40515112872029758895856117843189559489456040759210367256011712688465462977283798288597393779264987930162959882479730686 := by
  rw [terms, step220]
  change 2 ^ 228 ||| mask (terms 220) = 40515112872029758895856117843189559489456040759210367256011712688465462977283798288597393779264987930162959882479730686
  rw [mask220]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head221 : (terms 221).headD 0 = 228 := by rw [terms, step220]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev221 : (terms 221).getD 1 0 = 209 := by
  rw [terms, step220]
  change (terms 220).headD 0 = 209
  exact head220
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step221 : next (terms 221) = 212 := by
  apply next_mask (terms 221) 40515112872029758895856117843189559489456040759210367256011712688465462977283798288597393779264987930162959882479730686 228 209 212 mask221 head221 prev221
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask222 : mask (terms 222) = 40515112872029758895856117843189559489456040759210367262593730917750287145903675018826795799195931392697279335874166782 := by
  rw [terms, step221]
  change 2 ^ 212 ||| mask (terms 221) = 40515112872029758895856117843189559489456040759210367262593730917750287145903675018826795799195931392697279335874166782
  rw [mask221]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head222 : (terms 222).headD 0 = 212 := by rw [terms, step221]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev222 : (terms 222).getD 1 0 = 228 := by
  rw [terms, step221]
  change (terms 221).headD 0 = 228
  exact head221
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step222 : next (terms 222) = 211 := by
  apply next_mask (terms 222) 40515112872029758895856117843189559489456040759210367262593730917750287145903675018826795799195931392697279335874166782 212 228 211 mask222 head222 prev222
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask223 : mask (terms 223) = 40515112872029758895856117843189559489456040759210367265884740032392699230213613383941496809161403123964439062571384830 := by
  rw [terms, step222]
  change 2 ^ 211 ||| mask (terms 222) = 40515112872029758895856117843189559489456040759210367265884740032392699230213613383941496809161403123964439062571384830
  rw [mask222]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head223 : (terms 223).headD 0 = 211 := by rw [terms, step222]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev223 : (terms 223).getD 1 0 = 212 := by
  rw [terms, step222]
  change (terms 222).headD 0 = 212
  exact head222
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step223 : next (terms 223) = 213 := by
  apply next_mask (terms 223) 40515112872029758895856117843189559489456040759210367265884740032392699230213613383941496809161403123964439062571384830 211 212 213 mask223 head223 prev223
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask224 : mask (terms 224) = 40515112872029758895856117843189559489456040759210367279048776490962347567453366844400300849023290049033077969360257022 := by
  rw [terms, step223]
  change 2 ^ 213 ||| mask (terms 223) = 40515112872029758895856117843189559489456040759210367279048776490962347567453366844400300849023290049033077969360257022
  rw [mask223]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head224 : (terms 224).headD 0 = 213 := by rw [terms, step223]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev224 : (terms 224).getD 1 0 = 211 := by
  rw [terms, step223]
  change (terms 223).headD 0 = 211
  exact head223
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step224 : next (terms 224) = 216 := by
  apply next_mask (terms 224) 40515112872029758895856117843189559489456040759210367279048776490962347567453366844400300849023290049033077969360257022 213 211 216 mask224 head224 prev224
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask225 : mask (terms 225) = 40515112872029758895856117843189559489456040759210367384361068159519534265371394528070733167918385449582189223671234558 := by
  rw [terms, step224]
  change 2 ^ 216 ||| mask (terms 224) = 40515112872029758895856117843189559489456040759210367384361068159519534265371394528070733167918385449582189223671234558
  rw [mask224]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head225 : (terms 225).headD 0 = 216 := by rw [terms, step224]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev225 : (terms 225).getD 1 0 = 213 := by
  rw [terms, step224]
  change (terms 224).headD 0 = 213
  exact head224
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step225 : next (terms 225) = 214 := by
  apply next_mask (terms 225) 40515112872029758895856117843189559489456040759210367384361068159519534265371394528070733167918385449582189223671234558 216 213 214 mask225 head225 prev225
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask226 : mask (terms 226) = 40515112872029758895856117843189559489456040759210367410689141076658830939850901448988341247642159299719467037248978942 := by
  rw [terms, step225]
  change 2 ^ 214 ||| mask (terms 225) = 40515112872029758895856117843189559489456040759210367410689141076658830939850901448988341247642159299719467037248978942
  rw [mask225]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head226 : (terms 226).headD 0 = 214 := by rw [terms, step225]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev226 : (terms 226).getD 1 0 = 216 := by
  rw [terms, step225]
  change (terms 225).headD 0 = 216
  exact head225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step226 : next (terms 226) = 217 := by
  apply next_mask (terms 226) 40515112872029758895856117843189559489456040759210367410689141076658830939850901448988341247642159299719467037248978942 214 216 217 mask226 head226 prev226
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask227 : mask (terms 227) = 40515112872029758895856117843189559489456040759210367621313724413773204335686956816329205885432350100817689545870934014 := by
  rw [terms, step226]
  change 2 ^ 217 ||| mask (terms 226) = 40515112872029758895856117843189559489456040759210367621313724413773204335686956816329205885432350100817689545870934014
  rw [mask226]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head227 : (terms 227).headD 0 = 217 := by rw [terms, step226]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev227 : (terms 227).getD 1 0 = 214 := by
  rw [terms, step226]
  change (terms 226).headD 0 = 214
  exact head226
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step227 : next (terms 227) = 224 := by
  apply next_mask (terms 227) 40515112872029758895856117843189559489456040759210367621313724413773204335686956816329205885432350100817689545870934014 217 214 224 mask227 head227 prev227
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask228 : mask (terms 228) = 40515112872029758895856117843189559489456040759210394581260391564412999002702043835959879522576772641390170649481183230 := by
  rw [terms, step227]
  change 2 ^ 224 ||| mask (terms 227) = 40515112872029758895856117843189559489456040759210394581260391564412999002702043835959879522576772641390170649481183230
  rw [mask227]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head228 : (terms 228).headD 0 = 224 := by rw [terms, step227]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev228 : (terms 228).getD 1 0 = 217 := by
  rw [terms, step227]
  change (terms 227).headD 0 = 217
  exact head227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step228 : next (terms 228) = 222 := by
  apply next_mask (terms 228) 40515112872029758895856117843189559489456040759210394581260391564412999002702043835959879522576772641390170649481183230 224 217 222 mask228 head228 prev228
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask229 : mask (terms 229) = 40515112872029758895856117843189559489456040759210401321247058352072947669455815590867547931862878276533290925383745534 := by
  rw [terms, step228]
  change 2 ^ 222 ||| mask (terms 228) = 40515112872029758895856117843189559489456040759210401321247058352072947669455815590867547931862878276533290925383745534
  rw [mask228]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head229 : (terms 229).headD 0 = 222 := by rw [terms, step228]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev229 : (terms 229).getD 1 0 = 224 := by
  rw [terms, step228]
  change (terms 228).headD 0 = 224
  exact head228
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step229 : next (terms 229) = 221 := by
  apply next_mask (terms 229) 40515112872029758895856117843189559489456040759210401321247058352072947669455815590867547931862878276533290925383745534 222 224 221 mask229 head229 prev229
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask230 : mask (terms 230) = 40515112872029758895856117843189559489456040759210404691240391745902922002832701468321382136505931094104851063335026686 := by
  rw [terms, step229]
  change 2 ^ 221 ||| mask (terms 229) = 40515112872029758895856117843189559489456040759210404691240391745902922002832701468321382136505931094104851063335026686
  rw [mask229]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head230 : (terms 230).headD 0 = 221 := by rw [terms, step229]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev230 : (terms 230).getD 1 0 = 222 := by
  rw [terms, step229]
  change (terms 229).headD 0 = 222
  exact head229
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step230 : next (terms 230) = 219 := by
  apply next_mask (terms 230) 40515112872029758895856117843189559489456040759210404691240391745902922002832701468321382136505931094104851063335026686 221 222 219 mask230 head230 prev230
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask231 : mask (terms 231) = 40515112872029758895856117843189559489456040759210405533738725094360415586176922937684840687666694298497741097822846974 := by
  rw [terms, step230]
  change 2 ^ 219 ||| mask (terms 230) = 40515112872029758895856117843189559489456040759210405533738725094360415586176922937684840687666694298497741097822846974
  rw [mask230]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head231 : (terms 231).headD 0 = 219 := by rw [terms, step230]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev231 : (terms 231).getD 1 0 = 221 := by
  rw [terms, step230]
  change (terms 230).headD 0 = 221
  exact head230
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step231 : next (terms 231) = 223 := by
  apply next_mask (terms 231) 40515112872029758895856117843189559489456040759210405533738725094360415586176922937684840687666694298497741097822846974 219 221 223 mask231 head231 prev231
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask232 : mask (terms 232) = 40515112872029758895856117843189559489456040759210419013712058669680312919684466447500177506238905568783981649627971582 := by
  rw [terms, step231]
  change 2 ^ 223 ||| mask (terms 231) = 40515112872029758895856117843189559489456040759210419013712058669680312919684466447500177506238905568783981649627971582
  rw [mask231]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head232 : (terms 232).headD 0 = 223 := by rw [terms, step231]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev232 : (terms 232).getD 1 0 = 219 := by
  rw [terms, step231]
  change (terms 231).headD 0 = 219
  exact head231
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step232 : next (terms 232) = 446 := by
  apply next_mask (terms 232) 40515112872029758895856117843189559489456040759210419013712058669680312919684466447500177506238905568783981649627971582 223 219 446 mask232 head232 prev232
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask233 : mask (terms 233) = 181709681073901763152443824001760029444528183361389004526413309005578835740408150511860682362907338890368136640472113267365300035125246 := by
  rw [terms, step232]
  change 2 ^ 446 ||| mask (terms 232) = 181709681073901763152443824001760029444528183361389004526413309005578835740408150511860682362907338890368136640472113267365300035125246
  rw [mask232]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head233 : (terms 233).headD 0 = 446 := by rw [terms, step232]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev233 : (terms 233).getD 1 0 = 223 := by
  rw [terms, step232]
  change (terms 232).headD 0 = 223
  exact head232
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step233 : next (terms 233) = 230 := by
  apply next_mask (terms 233) 181709681073901763152443824001760029444528183361389004526413309005578835740408150511860682362907338890368136640472113267365300035125246 446 223 230 mask233 head233 prev233
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask234 : mask (terms 234) = 181709681073901763152443824001760029444528183361389004526413309007304272327105791458719371328476595253480913883514709906155931091075070 := by
  rw [terms, step233]
  change 2 ^ 230 ||| mask (terms 233) = 181709681073901763152443824001760029444528183361389004526413309007304272327105791458719371328476595253480913883514709906155931091075070
  rw [mask233]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head234 : (terms 234).headD 0 = 230 := by rw [terms, step233]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev234 : (terms 234).getD 1 0 = 446 := by
  rw [terms, step233]
  change (terms 233).headD 0 = 446
  exact head233
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step234 : next (terms 234) = 227 := by
  apply next_mask (terms 234) 181709681073901763152443824001760029444528183361389004526413309007304272327105791458719371328476595253480913883514709906155931091075070 230 446 227 mask234 head234 prev234
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask235 : mask (terms 235) = 181709681073901763152443824001760029444528183361389004526413309007519951900442996577076707449172752298870011038895034486004759973068798 := by
  rw [terms, step234]
  change 2 ^ 227 ||| mask (terms 234) = 181709681073901763152443824001760029444528183361389004526413309007519951900442996577076707449172752298870011038895034486004759973068798
  rw [mask234]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head235 : (terms 235).headD 0 = 227 := by rw [terms, step234]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev235 : (terms 235).getD 1 0 = 230 := by
  rw [terms, step234]
  change (terms 234).headD 0 = 230
  exact head234
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step235 : next (terms 235) = 225 := by
  apply next_mask (terms 235) 181709681073901763152443824001760029444528183361389004526413309007519951900442996577076707449172752298870011038895034486004759973068798 227 230 225 mask235 head235 prev235
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mask236 : mask (terms 236) = 181709681073901763152443824001760029444528183361389004526413309007573871793777297856666041479346791560217285327740115630966967193567230 := by
  rw [terms, step235]
  change 2 ^ 225 ||| mask (terms 235) = 181709681073901763152443824001760029444528183361389004526413309007573871793777297856666041479346791560217285327740115630966967193567230
  rw [mask235]
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem head236 : (terms 236).headD 0 = 225 := by rw [terms, step235]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem prev236 : (terms 236).getD 1 0 = 227 := by
  rw [terms, step235]
  change (terms 235).headD 0 = 227
  exact head235
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem step236 : next (terms 236) = 229 := by
  apply next_mask (terms 236) 181709681073901763152443824001760029444528183361389004526413309007573871793777297856666041479346791560217285327740115630966967193567230 225 227 229 mask236 head236 prev236
  decide +kernel

end A387231Finite

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a387231_R1_H1_R1.H1 := by
  intro m hm hle ho
  have hodd : m % 2 = 1 := Nat.odd_iff.mp ho
  have hc : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by exact A387231Finite.a_one⟩
  · exact ⟨10, by decide, by rw [show 10 = 8 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head8⟩
  · exact ⟨28, by decide, by rw [show 28 = 26 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head26⟩
  · exact ⟨52, by decide, by rw [show 52 = 50 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head50⟩
  · exact ⟨88, by decide, by rw [show 88 = 86 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head86⟩
  · exact ⟨135, by decide, by rw [show 135 = 133 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head133⟩
  · exact ⟨181, by decide, by rw [show 181 = 179 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head179⟩
  · exact ⟨238, by decide, by rw [show 238 = 236 + 2 by decide, A387231Finite.a_head]; exact A387231Finite.head236⟩

