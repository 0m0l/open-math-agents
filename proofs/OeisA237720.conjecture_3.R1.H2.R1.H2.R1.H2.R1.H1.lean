import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private abbrev Row (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

private def entry (n d : ℕ) : Bool :=
  decide (d < n) && primeOK (min 103 (d-1)) d && primeOK 13 (Nat.sqrt (n+d))

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, primeOK_sound h.1.2, h.1.1, primeOK_sound h.2⟩

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => entry a x && checkRows (a + 1) xs

private theorem checked {n a : ℕ} (xs : List ℕ)
    (hs : checkRows a xs = true) (lo : a ≤ n) (hi : n < a + xs.length) : Row n := by
  induction xs generalizing a with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at hs
    rw [List.length_cons] at hi
    by_cases e : n = a
    · subst n
      exact entry_sound a x hs.1
    · exact ih hs.2 (by omega) (by omega)

private def data10153 : List ℕ :=
  [53,47,47,47,47,43,43,41,41,41,41,37,37,37,37,37,37,31,31,29,29,29,
   29,29,29]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10153 (n : ℕ) (lo : 10153 ≤ n) (hi : n ≤ 10177) : Row n :=
  checked data10153 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10178 : List ℕ :=
  [23,23,23,23,19,19,17,17,17,17,13,13,11,11,11,11,7,7,5,5,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10178 (n : ℕ) (lo : 10178 ≤ n) (hi : n ≤ 10202) : Row n :=
  checked data10178 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10203 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10203 (n : ℕ) (lo : 10203 ≤ n) (hi : n ≤ 10227) : Row n :=
  checked data10203 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10228 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10228 (n : ℕ) (lo : 10228 ≤ n) (hi : n ≤ 10252) : Row n :=
  checked data10228 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10253 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10253 (n : ℕ) (lo : 10253 ≤ n) (hi : n ≤ 10277) : Row n :=
  checked data10253 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10278 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10278 (n : ℕ) (lo : 10278 ≤ n) (hi : n ≤ 10302) : Row n :=
  checked data10278 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10303 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10303 (n : ℕ) (lo : 10303 ≤ n) (hi : n ≤ 10327) : Row n :=
  checked data10303 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10328 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10328 (n : ℕ) (lo : 10328 ≤ n) (hi : n ≤ 10352) : Row n :=
  checked data10328 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10353 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,3,3]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10353 (n : ℕ) (lo : 10353 ≤ n) (hi : n ≤ 10377) : Row n :=
  checked data10353 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10378 : List ℕ :=
  [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
   3,211,211]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10378 (n : ℕ) (lo : 10378 ≤ n) (hi : n ≤ 10402) : Row n :=
  checked data10378 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10403 : List ℕ :=
  [211,211,211,211,211,211,211,199,199,197,197,197,197,193,193,191,191,191,191,191,191,191,
   191,191,191]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10403 (n : ℕ) (lo : 10403 ≤ n) (hi : n ≤ 10427) : Row n :=
  checked data10403 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data10428 : List ℕ :=
  [181,181,179,179,179,179,179,179,173,173,173,173,173,173,167,167,167,167,163,163,163,163,
   163,163,157]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part10428 (n : ℕ) (lo : 10428 ≤ n) (hi : n ≤ 10452) : Row n :=
  checked data10428 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 10153 ≤ n) (hi : n ≤ 10452) : Row n := by
  by_cases h10153 : n ≤ 10177
  · exact part10153 n (by omega) h10153
  by_cases h10178 : n ≤ 10202
  · exact part10178 n (by omega) h10178
  by_cases h10203 : n ≤ 10227
  · exact part10203 n (by omega) h10203
  by_cases h10228 : n ≤ 10252
  · exact part10228 n (by omega) h10228
  by_cases h10253 : n ≤ 10277
  · exact part10253 n (by omega) h10253
  by_cases h10278 : n ≤ 10302
  · exact part10278 n (by omega) h10278
  by_cases h10303 : n ≤ 10327
  · exact part10303 n (by omega) h10303
  by_cases h10328 : n ≤ 10352
  · exact part10328 n (by omega) h10328
  by_cases h10353 : n ≤ 10377
  · exact part10353 n (by omega) h10353
  by_cases h10378 : n ≤ 10402
  · exact part10378 n (by omega) h10378
  by_cases h10403 : n ≤ 10427
  · exact part10403 n (by omega) h10403
  exact part10428 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hl hh
  exact interval n (by omega) hh
