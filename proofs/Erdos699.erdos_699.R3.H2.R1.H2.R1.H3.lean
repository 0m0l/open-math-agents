import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1_H2_R1

/-! A kernel-checked prime counting table. Starting at 7, 49 and 256, we
use the factorial of the starting point to sieve candidates. The remaining
blocks reuse 256! and carry the count forward in steps of 2048. -/

namespace PrimeTable699

private def bound (p k : ℕ) : Prop :=
  let a := 30 * ((p ^ 235).log2 + 1)
  5000 * k * a ^ 2 ≤ p * 10171 * (5000 * a + 6381 * 10171)

private def valid (n k : ℕ) : Prop :=
  Nat.primeCounting n ≤ k ∧
    ∀ p : ℕ, p ≤ n → 8 ≤ p → p.Prime → bound p (Nat.primeCounting p)

-- Look for log₂ x in the half-open interval [b, b + 2^i).
-- Each comparison halves the interval, even for a several-thousand-bit x.
private def search (x : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | i+1, b =>
    let mid := b + 2^i
    if 2^mid ≤ x then search x i mid else search x i b

private theorem search_eq {x : ℕ} (hx : x ≠ 0) (i b : ℕ)
    (lo : b ≤ x.log2) (hi : x.log2 < b + 2^i) : search x i b = x.log2 := by
  induction i generalizing b with
  | zero =>
    rw [search]
    rw [pow_zero] at hi
    omega
  | succ i ih =>
    rw [pow_succ] at hi
    rw [search]
    split
    · rename_i h
      exact ih _ ((Nat.le_log2 hx).2 h) (by omega)
    · rename_i h
      exact ih _ lo ((Nat.log2_lt hx).2 (lt_of_not_ge h))

-- Twelve comparisons suffice throughout the table since 16 * 235 < 4096.
private def fastLog (i x : ℕ) : ℕ :=
  if x < 2^(2^i) then search x i 0 else x.log2

private theorem fastLog_eq {x : ℕ} (hx : x ≠ 0) (i : ℕ) : fastLog i x = x.log2 := by
  unfold fastLog
  split
  · rename_i h
    rw [← Nat.log2_lt hx] at h
    exact search_eq hx i 0 (Nat.zero_le _) (by simpa only [zero_add] using h)
  · rfl

-- Count every survivor of the sieve. Only the implication from primality
-- to survival is needed, so no factorization certificate is required.
private def scan (m endCount : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, k => decide (k ≤ endCount)
  | len + 1, n, k =>
    if Nat.gcd (n+1) m == 1 then
      let a := 30 * (fastLog 12 ((n+1) ^ 235) + 1)
      decide (5000 * (k+1) * a ^ 2 ≤ (n+1) * 10171 * (5000 * a + 6381 * 10171)) &&
        scan m endCount len (n+1) (k+1)
    else scan m endCount len (n+1) k

private theorem step {n k j : ℕ} (v : valid n k) (le : k ≤ j)
    (hit : (n+1).Prime → k+1 ≤ j ∧ bound (n+1) j) : valid (n+1) j := by
  have count : Nat.primeCounting (n+1) ≤ j := by
    have h := v.1
    rw [← Nat.primesLE_card_eq_primeCounting] at h ⊢
    rw [Nat.primesLE_succ]
    split
    · rename_i hp
      rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n)]
      exact (Nat.succ_le_succ h).trans (hit hp).1
    · exact h.trans le
  refine ⟨count, ?_⟩
  intro p h lo hp
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5000 count)) (hit hp).2
  · exact v.2 p (Nat.le_of_lt_succ lt) lo hp

private theorem block {n k : ℕ} (d len j : ℕ) (v : valid n k)
    (hd : d ≤ n) (ok : scan d.factorial j len n k = true) : valid (n+len) j := by
  induction len generalizing n k with
  | zero =>
    simp only [scan, decide_eq_true_eq] at ok
    exact ⟨v.1.trans ok, v.2⟩
  | succ len ih =>
    rw [scan] at ok
    rw [show n + (len + 1) = n + 1 + len by omega]
    split at ok
    · rw [Bool.and_eq_true, decide_eq_true_eq, fastLog_eq (show (n+1)^235 ≠ 0 by positivity)] at ok
      exact ih (step v (Nat.le_succ k) (fun _ => ⟨le_rfl, ok.1⟩)) (by omega) ok.2
    · rename_i miss
      apply ih (step v le_rfl ?_) (by omega) ok
      intro hp
      exact False.elim (miss (beq_iff_eq.mpr
        (hp.coprime_factorial_of_lt (Nat.lt_succ_of_le hd)).gcd_eq_one))

private theorem initial : valid 7 4 := by
  constructor
  · rw [← Nat.primesLE_card_eq_primeCounting]
    decide +kernel
  · intro p h lo
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem table : valid 65536 6542 := by
  have h : valid 49 15 := block 7 42 15 initial (by decide) (by decide +kernel)
  have h : valid 256 54 := block 49 207 54 h (by decide) (by decide +kernel)
  have h : valid 2048 309 := block 256 1792 309 h (by decide) (by decide +kernel)
  have h : valid 4096 564 := block 256 2048 564 h (by decide) (by decide +kernel)
  have h : valid 6144 801 := block 256 2048 801 h (by decide) (by decide +kernel)
  have h : valid 8192 1028 := block 256 2048 1028 h (by decide) (by decide +kernel)
  have h : valid 10240 1254 := block 256 2048 1254 h (by decide) (by decide +kernel)
  have h : valid 12288 1469 := block 256 2048 1469 h (by decide) (by decide +kernel)
  have h : valid 14336 1681 := block 256 2048 1681 h (by decide) (by decide +kernel)
  have h : valid 16384 1900 := block 256 2048 1900 h (by decide) (by decide +kernel)
  have h : valid 18432 2110 := block 256 2048 2110 h (by decide) (by decide +kernel)
  have h : valid 20480 2312 := block 256 2048 2312 h (by decide) (by decide +kernel)
  have h : valid 22528 2517 := block 256 2048 2517 h (by decide) (by decide +kernel)
  have h : valid 24576 2725 := block 256 2048 2725 h (by decide) (by decide +kernel)
  have h : valid 26624 2918 := block 256 2048 2918 h (by decide) (by decide +kernel)
  have h : valid 28672 3124 := block 256 2048 3124 h (by decide) (by decide +kernel)
  have h : valid 30720 3314 := block 256 2048 3314 h (by decide) (by decide +kernel)
  have h : valid 32768 3512 := block 256 2048 3512 h (by decide) (by decide +kernel)
  have h : valid 34816 3716 := block 256 2048 3716 h (by decide) (by decide +kernel)
  have h : valid 36864 3908 := block 256 2048 3908 h (by decide) (by decide +kernel)
  have h : valid 38912 4098 := block 256 2048 4098 h (by decide) (by decide +kernel)
  have h : valid 40960 4288 := block 256 2048 4288 h (by decide) (by decide +kernel)
  have h : valid 43008 4495 := block 256 2048 4495 h (by decide) (by decide +kernel)
  have h : valid 45056 4678 := block 256 2048 4678 h (by decide) (by decide +kernel)
  have h : valid 47104 4858 := block 256 2048 4858 h (by decide) (by decide +kernel)
  have h : valid 49152 5051 := block 256 2048 5051 h (by decide) (by decide +kernel)
  have h : valid 51200 5239 := block 256 2048 5239 h (by decide) (by decide +kernel)
  have h : valid 53248 5432 := block 256 2048 5432 h (by decide) (by decide +kernel)
  have h : valid 55296 5616 := block 256 2048 5616 h (by decide) (by decide +kernel)
  have h : valid 57344 5814 := block 256 2048 5814 h (by decide) (by decide +kernel)
  have h : valid 59392 6003 := block 256 2048 6003 h (by decide) (by decide +kernel)
  have h : valid 61440 6179 := block 256 2048 6179 h (by decide) (by decide +kernel)
  have h : valid 63488 6363 := block 256 2048 6363 h (by decide) (by decide +kernel)
  have h : valid 65536 6542 := block 256 2048 6542 h (by decide) (by decide +kernel)
  exact h

end PrimeTable699

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1.H3 := by
  intro p h lo hp
  exact PrimeTable699.table.2 p h.le lo hp
