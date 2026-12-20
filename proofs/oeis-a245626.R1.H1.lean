import OMAReductions.R_oeis_a245626_R1

-- Credit: @chaselario

open scoped BigOperators

private def smallPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ m : Fin (p.sqrt + 1), 2 ≤ m.val → ¬ m.val ∣ p

private instance (p : ℕ) : Decidable (smallPrime p) := by
  unfold smallPrime
  infer_instance

private theorem smallPrime_iff (p : ℕ) : smallPrime p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun m hm hs => h ⟨m, Nat.lt_succ_of_le hs⟩ hm⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun m hm => h m.val hm (Nat.le_of_lt_succ m.isLt)⟩

private abbrev hit (d e p : ℕ) : Prop :=
  (Nat.digits 10 p).count e < (Nat.digits 10 p).count d ∧ smallPrime p

private def countFrom (d e a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countFrom d e a k + if hit d e (a + k) then 1 else 0

private theorem countFrom_append (d e a m n : ℕ) :
    countFrom d e a (m + n) = countFrom d e a m + countFrom d e (a + m) n := by
  induction n with
  | zero => simp [countFrom]
  | succ n ih =>
    rw [← Nat.add_assoc, countFrom, countFrom, ih, Nat.add_assoc, Nat.add_assoc]

private theorem countFrom_step (d e a m n k : ℕ) (h : m + n = k) :
    countFrom d e a k = countFrom d e a m + countFrom d e (a + m) n := by
  subst k
  exact countFrom_append d e a m n

private theorem countFrom_sum (d e a n : ℕ) :
    countFrom d e a n = ∑ k ∈ Finset.range n, if hit d e (a + k) then 1 else 0 := by
  induction n with
  | zero => simp [countFrom]
  | succ n ih => simp only [countFrom, Finset.sum_range_succ, ih]

private theorem race_countFrom (d e n : ℕ) :
    OMA.S_oeis_a245626.race d e n = countFrom d e 0 (2 ^ n + 1) := by
  have hf : ((Finset.range (2 ^ n + 1)).filter fun p =>
      p.Prime ∧ (Nat.digits 10 p).count e < (Nat.digits 10 p).count d) =
      ((Finset.range (2 ^ n + 1)).filter (hit d e)) := by
    ext p
    simp only [Finset.mem_filter, hit, smallPrime_iff]
    exact and_congr Iff.rfl and_comm
  unfold OMA.S_oeis_a245626.race
  rw [hf]
  symm
  calc
    countFrom d e 0 (2 ^ n + 1) = ∑ k ∈ Finset.range (2 ^ n + 1),
        if hit d e k then 1 else 0 := by
      simpa only [Nat.zero_add] using countFrom_sum d e 0 (2 ^ n + 1)
    _ = ∑ _k ∈ (Finset.range (2 ^ n + 1)).filter (hit d e), (1 : ℕ) := by
      rw [Finset.sum_filter]
    _ = _ := by simp

private theorem prefix1 : countFrom 3 1 0 1 = 0 ∧ countFrom 1 3 0 1 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix17 : countFrom 3 1 0 17 = 1 ∧ countFrom 1 3 0 17 = 1 := by
  have h : countFrom 3 1 1 16 = 1 ∧ countFrom 1 3 1 16 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 17 = countFrom 3 1 0 1 + countFrom 3 1 1 16 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1 16 17 rfl)
      _ = 1 := by rw [prefix1.1, h.1]
  · calc
      countFrom 1 3 0 17 = countFrom 1 3 0 1 + countFrom 1 3 1 16 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1 16 17 rfl)
      _ = 1 := by rw [prefix1.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix33 : countFrom 3 1 0 33 = 2 ∧ countFrom 1 3 0 33 = 3 := by
  have h : countFrom 3 1 17 16 = 1 ∧ countFrom 1 3 17 16 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 33 = countFrom 3 1 0 17 + countFrom 3 1 17 16 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 17 16 33 rfl)
      _ = 2 := by rw [prefix17.1, h.1]
  · calc
      countFrom 1 3 0 33 = countFrom 1 3 0 17 + countFrom 1 3 17 16 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 17 16 33 rfl)
      _ = 3 := by rw [prefix17.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix65 : countFrom 3 1 0 65 = 5 ∧ countFrom 1 3 0 65 = 5 := by
  have h : countFrom 3 1 33 32 = 3 ∧ countFrom 1 3 33 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 65 = countFrom 3 1 0 33 + countFrom 3 1 33 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 33 32 65 rfl)
      _ = 5 := by rw [prefix33.1, h.1]
  · calc
      countFrom 1 3 0 65 = countFrom 1 3 0 33 + countFrom 1 3 33 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 33 32 65 rfl)
      _ = 5 := by rw [prefix33.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix97 : countFrom 3 1 0 97 = 7 ∧ countFrom 1 3 0 97 = 6 := by
  have h : countFrom 3 1 65 32 = 2 ∧ countFrom 1 3 65 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 97 = countFrom 3 1 0 65 + countFrom 3 1 65 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 65 32 97 rfl)
      _ = 7 := by rw [prefix65.1, h.1]
  · calc
      countFrom 1 3 0 97 = countFrom 1 3 0 65 + countFrom 1 3 65 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 65 32 97 rfl)
      _ = 6 := by rw [prefix65.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix129 : countFrom 3 1 0 129 = 7 ∧ countFrom 1 3 0 129 = 11 := by
  have h : countFrom 3 1 97 32 = 0 ∧ countFrom 1 3 97 32 = 5 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 129 = countFrom 3 1 0 97 + countFrom 3 1 97 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 97 32 129 rfl)
      _ = 7 := by rw [prefix97.1, h.1]
  · calc
      countFrom 1 3 0 129 = countFrom 1 3 0 97 + countFrom 1 3 97 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 97 32 129 rfl)
      _ = 11 := by rw [prefix97.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix161 : countFrom 3 1 0 161 = 7 ∧ countFrom 1 3 0 161 = 15 := by
  have h : countFrom 3 1 129 32 = 0 ∧ countFrom 1 3 129 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 161 = countFrom 3 1 0 129 + countFrom 3 1 129 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 129 32 161 rfl)
      _ = 7 := by rw [prefix129.1, h.1]
  · calc
      countFrom 1 3 0 161 = countFrom 1 3 0 129 + countFrom 1 3 129 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 129 32 161 rfl)
      _ = 15 := by rw [prefix129.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix193 : countFrom 3 1 0 193 = 7 ∧ countFrom 1 3 0 193 = 19 := by
  have h : countFrom 3 1 161 32 = 0 ∧ countFrom 1 3 161 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 193 = countFrom 3 1 0 161 + countFrom 3 1 161 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 161 32 193 rfl)
      _ = 7 := by rw [prefix161.1, h.1]
  · calc
      countFrom 1 3 0 193 = countFrom 1 3 0 161 + countFrom 1 3 161 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 161 32 193 rfl)
      _ = 19 := by rw [prefix161.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix225 : countFrom 3 1 0 225 = 8 ∧ countFrom 1 3 0 225 = 22 := by
  have h : countFrom 3 1 193 32 = 1 ∧ countFrom 1 3 193 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 225 = countFrom 3 1 0 193 + countFrom 3 1 193 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 193 32 225 rfl)
      _ = 8 := by rw [prefix193.1, h.1]
  · calc
      countFrom 1 3 0 225 = countFrom 1 3 0 193 + countFrom 1 3 193 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 193 32 225 rfl)
      _ = 22 := by rw [prefix193.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix257 : countFrom 3 1 0 257 = 10 ∧ countFrom 1 3 0 257 = 24 := by
  have h : countFrom 3 1 225 32 = 2 ∧ countFrom 1 3 225 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 257 = countFrom 3 1 0 225 + countFrom 3 1 225 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 225 32 257 rfl)
      _ = 10 := by rw [prefix225.1, h.1]
  · calc
      countFrom 1 3 0 257 = countFrom 1 3 0 225 + countFrom 1 3 225 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 225 32 257 rfl)
      _ = 24 := by rw [prefix225.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix289 : countFrom 3 1 0 289 = 12 ∧ countFrom 1 3 0 289 = 26 := by
  have h : countFrom 3 1 257 32 = 2 ∧ countFrom 1 3 257 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 289 = countFrom 3 1 0 257 + countFrom 3 1 257 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 257 32 289 rfl)
      _ = 12 := by rw [prefix257.1, h.1]
  · calc
      countFrom 1 3 0 289 = countFrom 1 3 0 257 + countFrom 1 3 257 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 257 32 289 rfl)
      _ = 26 := by rw [prefix257.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix321 : countFrom 3 1 0 321 = 15 ∧ countFrom 1 3 0 321 = 27 := by
  have h : countFrom 3 1 289 32 = 3 ∧ countFrom 1 3 289 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 321 = countFrom 3 1 0 289 + countFrom 3 1 289 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 289 32 321 rfl)
      _ = 15 := by rw [prefix289.1, h.1]
  · calc
      countFrom 1 3 0 321 = countFrom 1 3 0 289 + countFrom 1 3 289 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 289 32 321 rfl)
      _ = 27 := by rw [prefix289.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix353 : countFrom 3 1 0 353 = 19 ∧ countFrom 1 3 0 353 = 27 := by
  have h : countFrom 3 1 321 32 = 4 ∧ countFrom 1 3 321 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 353 = countFrom 3 1 0 321 + countFrom 3 1 321 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 321 32 353 rfl)
      _ = 19 := by rw [prefix321.1, h.1]
  · calc
      countFrom 1 3 0 353 = countFrom 1 3 0 321 + countFrom 1 3 321 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 321 32 353 rfl)
      _ = 27 := by rw [prefix321.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix385 : countFrom 3 1 0 385 = 25 ∧ countFrom 1 3 0 385 = 27 := by
  have h : countFrom 3 1 353 32 = 6 ∧ countFrom 1 3 353 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 385 = countFrom 3 1 0 353 + countFrom 3 1 353 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 353 32 385 rfl)
      _ = 25 := by rw [prefix353.1, h.1]
  · calc
      countFrom 1 3 0 385 = countFrom 1 3 0 353 + countFrom 1 3 353 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 353 32 385 rfl)
      _ = 27 := by rw [prefix353.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix417 : countFrom 3 1 0 417 = 27 ∧ countFrom 1 3 0 417 = 28 := by
  have h : countFrom 3 1 385 32 = 2 ∧ countFrom 1 3 385 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 417 = countFrom 3 1 0 385 + countFrom 3 1 385 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 385 32 417 rfl)
      _ = 27 := by rw [prefix385.1, h.1]
  · calc
      countFrom 1 3 0 417 = countFrom 1 3 0 385 + countFrom 1 3 385 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 385 32 417 rfl)
      _ = 28 := by rw [prefix385.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix449 : countFrom 3 1 0 449 = 30 ∧ countFrom 1 3 0 449 = 30 := by
  have h : countFrom 3 1 417 32 = 3 ∧ countFrom 1 3 417 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 449 = countFrom 3 1 0 417 + countFrom 3 1 417 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 417 32 449 rfl)
      _ = 30 := by rw [prefix417.1, h.1]
  · calc
      countFrom 1 3 0 449 = countFrom 1 3 0 417 + countFrom 1 3 417 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 417 32 449 rfl)
      _ = 30 := by rw [prefix417.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix481 : countFrom 3 1 0 481 = 31 ∧ countFrom 1 3 0 481 = 31 := by
  have h : countFrom 3 1 449 32 = 1 ∧ countFrom 1 3 449 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 481 = countFrom 3 1 0 449 + countFrom 3 1 449 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 449 32 481 rfl)
      _ = 31 := by rw [prefix449.1, h.1]
  · calc
      countFrom 1 3 0 481 = countFrom 1 3 0 449 + countFrom 1 3 449 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 449 32 481 rfl)
      _ = 31 := by rw [prefix449.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix513 : countFrom 3 1 0 513 = 32 ∧ countFrom 1 3 0 513 = 32 := by
  have h : countFrom 3 1 481 32 = 1 ∧ countFrom 1 3 481 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 513 = countFrom 3 1 0 481 + countFrom 3 1 481 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 481 32 513 rfl)
      _ = 32 := by rw [prefix481.1, h.1]
  · calc
      countFrom 1 3 0 513 = countFrom 1 3 0 481 + countFrom 1 3 481 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 481 32 513 rfl)
      _ = 32 := by rw [prefix481.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix545 : countFrom 3 1 0 545 = 33 ∧ countFrom 1 3 0 545 = 34 := by
  have h : countFrom 3 1 513 32 = 1 ∧ countFrom 1 3 513 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 545 = countFrom 3 1 0 513 + countFrom 3 1 513 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 513 32 545 rfl)
      _ = 33 := by rw [prefix513.1, h.1]
  · calc
      countFrom 1 3 0 545 = countFrom 1 3 0 513 + countFrom 1 3 513 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 513 32 545 rfl)
      _ = 34 := by rw [prefix513.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix577 : countFrom 3 1 0 577 = 34 ∧ countFrom 1 3 0 577 = 35 := by
  have h : countFrom 3 1 545 32 = 1 ∧ countFrom 1 3 545 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 577 = countFrom 3 1 0 545 + countFrom 3 1 545 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 545 32 577 rfl)
      _ = 34 := by rw [prefix545.1, h.1]
  · calc
      countFrom 1 3 0 577 = countFrom 1 3 0 545 + countFrom 1 3 545 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 545 32 577 rfl)
      _ = 35 := by rw [prefix545.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix609 : countFrom 3 1 0 609 = 35 ∧ countFrom 1 3 0 609 = 36 := by
  have h : countFrom 3 1 577 32 = 1 ∧ countFrom 1 3 577 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 609 = countFrom 3 1 0 577 + countFrom 3 1 577 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 577 32 609 rfl)
      _ = 35 := by rw [prefix577.1, h.1]
  · calc
      countFrom 1 3 0 609 = countFrom 1 3 0 577 + countFrom 1 3 577 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 577 32 609 rfl)
      _ = 36 := by rw [prefix577.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix641 : countFrom 3 1 0 641 = 35 ∧ countFrom 1 3 0 641 = 38 := by
  have h : countFrom 3 1 609 32 = 0 ∧ countFrom 1 3 609 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 641 = countFrom 3 1 0 609 + countFrom 3 1 609 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 609 32 641 rfl)
      _ = 35 := by rw [prefix609.1, h.1]
  · calc
      countFrom 1 3 0 641 = countFrom 1 3 0 609 + countFrom 1 3 609 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 609 32 641 rfl)
      _ = 38 := by rw [prefix609.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix673 : countFrom 3 1 0 673 = 37 ∧ countFrom 1 3 0 673 = 40 := by
  have h : countFrom 3 1 641 32 = 2 ∧ countFrom 1 3 641 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 673 = countFrom 3 1 0 641 + countFrom 3 1 641 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 641 32 673 rfl)
      _ = 37 := by rw [prefix641.1, h.1]
  · calc
      countFrom 1 3 0 673 = countFrom 1 3 0 641 + countFrom 1 3 641 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 641 32 673 rfl)
      _ = 40 := by rw [prefix641.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix705 : countFrom 3 1 0 705 = 39 ∧ countFrom 1 3 0 705 = 42 := by
  have h : countFrom 3 1 673 32 = 2 ∧ countFrom 1 3 673 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 705 = countFrom 3 1 0 673 + countFrom 3 1 673 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 673 32 705 rfl)
      _ = 39 := by rw [prefix673.1, h.1]
  · calc
      countFrom 1 3 0 705 = countFrom 1 3 0 673 + countFrom 1 3 673 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 673 32 705 rfl)
      _ = 42 := by rw [prefix673.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix737 : countFrom 3 1 0 737 = 40 ∧ countFrom 1 3 0 737 = 43 := by
  have h : countFrom 3 1 705 32 = 1 ∧ countFrom 1 3 705 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 737 = countFrom 3 1 0 705 + countFrom 3 1 705 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 705 32 737 rfl)
      _ = 40 := by rw [prefix705.1, h.1]
  · calc
      countFrom 1 3 0 737 = countFrom 1 3 0 705 + countFrom 1 3 705 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 705 32 737 rfl)
      _ = 43 := by rw [prefix705.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix769 : countFrom 3 1 0 769 = 42 ∧ countFrom 1 3 0 769 = 45 := by
  have h : countFrom 3 1 737 32 = 2 ∧ countFrom 1 3 737 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 769 = countFrom 3 1 0 737 + countFrom 3 1 737 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 737 32 769 rfl)
      _ = 42 := by rw [prefix737.1, h.1]
  · calc
      countFrom 1 3 0 769 = countFrom 1 3 0 737 + countFrom 1 3 737 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 737 32 769 rfl)
      _ = 45 := by rw [prefix737.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix801 : countFrom 3 1 0 801 = 43 ∧ countFrom 1 3 0 801 = 45 := by
  have h : countFrom 3 1 769 32 = 1 ∧ countFrom 1 3 769 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 801 = countFrom 3 1 0 769 + countFrom 3 1 769 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 769 32 801 rfl)
      _ = 43 := by rw [prefix769.1, h.1]
  · calc
      countFrom 1 3 0 801 = countFrom 1 3 0 769 + countFrom 1 3 769 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 769 32 801 rfl)
      _ = 45 := by rw [prefix769.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix833 : countFrom 3 1 0 833 = 44 ∧ countFrom 1 3 0 833 = 47 := by
  have h : countFrom 3 1 801 32 = 1 ∧ countFrom 1 3 801 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 833 = countFrom 3 1 0 801 + countFrom 3 1 801 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 801 32 833 rfl)
      _ = 44 := by rw [prefix801.1, h.1]
  · calc
      countFrom 1 3 0 833 = countFrom 1 3 0 801 + countFrom 1 3 801 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 801 32 833 rfl)
      _ = 47 := by rw [prefix801.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix865 : countFrom 3 1 0 865 = 47 ∧ countFrom 1 3 0 865 = 47 := by
  have h : countFrom 3 1 833 32 = 3 ∧ countFrom 1 3 833 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 865 = countFrom 3 1 0 833 + countFrom 3 1 833 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 833 32 865 rfl)
      _ = 47 := by rw [prefix833.1, h.1]
  · calc
      countFrom 1 3 0 865 = countFrom 1 3 0 833 + countFrom 1 3 833 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 833 32 865 rfl)
      _ = 47 := by rw [prefix833.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix897 : countFrom 3 1 0 897 = 48 ∧ countFrom 1 3 0 897 = 48 := by
  have h : countFrom 3 1 865 32 = 1 ∧ countFrom 1 3 865 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 897 = countFrom 3 1 0 865 + countFrom 3 1 865 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 865 32 897 rfl)
      _ = 48 := by rw [prefix865.1, h.1]
  · calc
      countFrom 1 3 0 897 = countFrom 1 3 0 865 + countFrom 1 3 865 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 865 32 897 rfl)
      _ = 48 := by rw [prefix865.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix929 : countFrom 3 1 0 929 = 48 ∧ countFrom 1 3 0 929 = 50 := by
  have h : countFrom 3 1 897 32 = 0 ∧ countFrom 1 3 897 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 929 = countFrom 3 1 0 897 + countFrom 3 1 897 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 897 32 929 rfl)
      _ = 48 := by rw [prefix897.1, h.1]
  · calc
      countFrom 1 3 0 929 = countFrom 1 3 0 897 + countFrom 1 3 897 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 897 32 929 rfl)
      _ = 50 := by rw [prefix897.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix961 : countFrom 3 1 0 961 = 50 ∧ countFrom 1 3 0 961 = 51 := by
  have h : countFrom 3 1 929 32 = 2 ∧ countFrom 1 3 929 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 961 = countFrom 3 1 0 929 + countFrom 3 1 929 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 929 32 961 rfl)
      _ = 50 := by rw [prefix929.1, h.1]
  · calc
      countFrom 1 3 0 961 = countFrom 1 3 0 929 + countFrom 1 3 929 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 929 32 961 rfl)
      _ = 51 := by rw [prefix929.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix993 : countFrom 3 1 0 993 = 51 ∧ countFrom 1 3 0 993 = 53 := by
  have h : countFrom 3 1 961 32 = 1 ∧ countFrom 1 3 961 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 993 = countFrom 3 1 0 961 + countFrom 3 1 961 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 961 32 993 rfl)
      _ = 51 := by rw [prefix961.1, h.1]
  · calc
      countFrom 1 3 0 993 = countFrom 1 3 0 961 + countFrom 1 3 961 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 961 32 993 rfl)
      _ = 53 := by rw [prefix961.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1025 : countFrom 3 1 0 1025 = 51 ∧ countFrom 1 3 0 1025 = 57 := by
  have h : countFrom 3 1 993 32 = 0 ∧ countFrom 1 3 993 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1025 = countFrom 3 1 0 993 + countFrom 3 1 993 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 993 32 1025 rfl)
      _ = 51 := by rw [prefix993.1, h.1]
  · calc
      countFrom 1 3 0 1025 = countFrom 1 3 0 993 + countFrom 1 3 993 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 993 32 1025 rfl)
      _ = 57 := by rw [prefix993.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1057 : countFrom 3 1 0 1057 = 52 ∧ countFrom 1 3 0 1057 = 60 := by
  have h : countFrom 3 1 1025 32 = 1 ∧ countFrom 1 3 1025 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1057 = countFrom 3 1 0 1025 + countFrom 3 1 1025 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1025 32 1057 rfl)
      _ = 52 := by rw [prefix1025.1, h.1]
  · calc
      countFrom 1 3 0 1057 = countFrom 1 3 0 1025 + countFrom 1 3 1025 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1025 32 1057 rfl)
      _ = 60 := by rw [prefix1025.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1089 : countFrom 3 1 0 1089 = 52 ∧ countFrom 1 3 0 1089 = 63 := by
  have h : countFrom 3 1 1057 32 = 0 ∧ countFrom 1 3 1057 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1089 = countFrom 3 1 0 1057 + countFrom 3 1 1057 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1057 32 1089 rfl)
      _ = 52 := by rw [prefix1057.1, h.1]
  · calc
      countFrom 1 3 0 1089 = countFrom 1 3 0 1057 + countFrom 1 3 1057 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1057 32 1089 rfl)
      _ = 63 := by rw [prefix1057.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1121 : countFrom 3 1 0 1121 = 52 ∧ countFrom 1 3 0 1121 = 68 := by
  have h : countFrom 3 1 1089 32 = 0 ∧ countFrom 1 3 1089 32 = 5 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1121 = countFrom 3 1 0 1089 + countFrom 3 1 1089 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1089 32 1121 rfl)
      _ = 52 := by rw [prefix1089.1, h.1]
  · calc
      countFrom 1 3 0 1121 = countFrom 1 3 0 1089 + countFrom 1 3 1089 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1089 32 1121 rfl)
      _ = 68 := by rw [prefix1089.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1153 : countFrom 3 1 0 1153 = 52 ∧ countFrom 1 3 0 1153 = 71 := by
  have h : countFrom 3 1 1121 32 = 0 ∧ countFrom 1 3 1121 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1153 = countFrom 3 1 0 1121 + countFrom 3 1 1121 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1121 32 1153 rfl)
      _ = 52 := by rw [prefix1121.1, h.1]
  · calc
      countFrom 1 3 0 1153 = countFrom 1 3 0 1121 + countFrom 1 3 1121 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1121 32 1153 rfl)
      _ = 71 := by rw [prefix1121.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1185 : countFrom 3 1 0 1185 = 52 ∧ countFrom 1 3 0 1185 = 75 := by
  have h : countFrom 3 1 1153 32 = 0 ∧ countFrom 1 3 1153 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1185 = countFrom 3 1 0 1153 + countFrom 3 1 1153 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1153 32 1185 rfl)
      _ = 52 := by rw [prefix1153.1, h.1]
  · calc
      countFrom 1 3 0 1185 = countFrom 1 3 0 1153 + countFrom 1 3 1153 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1153 32 1185 rfl)
      _ = 75 := by rw [prefix1153.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1217 : countFrom 3 1 0 1217 = 52 ∧ countFrom 1 3 0 1217 = 79 := by
  have h : countFrom 3 1 1185 32 = 0 ∧ countFrom 1 3 1185 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1217 = countFrom 3 1 0 1185 + countFrom 3 1 1185 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1185 32 1217 rfl)
      _ = 52 := by rw [prefix1185.1, h.1]
  · calc
      countFrom 1 3 0 1217 = countFrom 1 3 0 1185 + countFrom 1 3 1185 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1185 32 1217 rfl)
      _ = 79 := by rw [prefix1185.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1249 : countFrom 3 1 0 1249 = 52 ∧ countFrom 1 3 0 1249 = 82 := by
  have h : countFrom 3 1 1217 32 = 0 ∧ countFrom 1 3 1217 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1249 = countFrom 3 1 0 1217 + countFrom 3 1 1217 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1217 32 1249 rfl)
      _ = 52 := by rw [prefix1217.1, h.1]
  · calc
      countFrom 1 3 0 1249 = countFrom 1 3 0 1217 + countFrom 1 3 1217 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1217 32 1249 rfl)
      _ = 82 := by rw [prefix1217.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1281 : countFrom 3 1 0 1281 = 52 ∧ countFrom 1 3 0 1281 = 86 := by
  have h : countFrom 3 1 1249 32 = 0 ∧ countFrom 1 3 1249 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1281 = countFrom 3 1 0 1249 + countFrom 3 1 1249 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1249 32 1281 rfl)
      _ = 52 := by rw [prefix1249.1, h.1]
  · calc
      countFrom 1 3 0 1281 = countFrom 1 3 0 1249 + countFrom 1 3 1249 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1249 32 1281 rfl)
      _ = 86 := by rw [prefix1249.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1313 : countFrom 3 1 0 1313 = 53 ∧ countFrom 1 3 0 1313 = 90 := by
  have h : countFrom 3 1 1281 32 = 1 ∧ countFrom 1 3 1281 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1313 = countFrom 3 1 0 1281 + countFrom 3 1 1281 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1281 32 1313 rfl)
      _ = 53 := by rw [prefix1281.1, h.1]
  · calc
      countFrom 1 3 0 1313 = countFrom 1 3 0 1281 + countFrom 1 3 1281 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1281 32 1313 rfl)
      _ = 90 := by rw [prefix1281.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1345 : countFrom 3 1 0 1345 = 53 ∧ countFrom 1 3 0 1345 = 92 := by
  have h : countFrom 3 1 1313 32 = 0 ∧ countFrom 1 3 1313 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1345 = countFrom 3 1 0 1313 + countFrom 3 1 1313 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1313 32 1345 rfl)
      _ = 53 := by rw [prefix1313.1, h.1]
  · calc
      countFrom 1 3 0 1345 = countFrom 1 3 0 1313 + countFrom 1 3 1313 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1313 32 1345 rfl)
      _ = 92 := by rw [prefix1313.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1377 : countFrom 3 1 0 1377 = 54 ∧ countFrom 1 3 0 1377 = 93 := by
  have h : countFrom 3 1 1345 32 = 1 ∧ countFrom 1 3 1345 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1377 = countFrom 3 1 0 1345 + countFrom 3 1 1345 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1345 32 1377 rfl)
      _ = 54 := by rw [prefix1345.1, h.1]
  · calc
      countFrom 1 3 0 1377 = countFrom 1 3 0 1345 + countFrom 1 3 1345 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1345 32 1377 rfl)
      _ = 93 := by rw [prefix1345.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1409 : countFrom 3 1 0 1409 = 54 ∧ countFrom 1 3 0 1409 = 94 := by
  have h : countFrom 3 1 1377 32 = 0 ∧ countFrom 1 3 1377 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1409 = countFrom 3 1 0 1377 + countFrom 3 1 1377 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1377 32 1409 rfl)
      _ = 54 := by rw [prefix1377.1, h.1]
  · calc
      countFrom 1 3 0 1409 = countFrom 1 3 0 1377 + countFrom 1 3 1377 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1377 32 1409 rfl)
      _ = 94 := by rw [prefix1377.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1441 : countFrom 3 1 0 1441 = 55 ∧ countFrom 1 3 0 1441 = 97 := by
  have h : countFrom 3 1 1409 32 = 1 ∧ countFrom 1 3 1409 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1441 = countFrom 3 1 0 1409 + countFrom 3 1 1409 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1409 32 1441 rfl)
      _ = 55 := by rw [prefix1409.1, h.1]
  · calc
      countFrom 1 3 0 1441 = countFrom 1 3 0 1409 + countFrom 1 3 1409 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1409 32 1441 rfl)
      _ = 97 := by rw [prefix1409.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1473 : countFrom 3 1 0 1473 = 55 ∧ countFrom 1 3 0 1473 = 101 := by
  have h : countFrom 3 1 1441 32 = 0 ∧ countFrom 1 3 1441 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1473 = countFrom 3 1 0 1441 + countFrom 3 1 1441 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1441 32 1473 rfl)
      _ = 55 := by rw [prefix1441.1, h.1]
  · calc
      countFrom 1 3 0 1473 = countFrom 1 3 0 1441 + countFrom 1 3 1441 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1441 32 1473 rfl)
      _ = 101 := by rw [prefix1441.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1505 : countFrom 3 1 0 1505 = 55 ∧ countFrom 1 3 0 1505 = 105 := by
  have h : countFrom 3 1 1473 32 = 0 ∧ countFrom 1 3 1473 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1505 = countFrom 3 1 0 1473 + countFrom 3 1 1473 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1473 32 1505 rfl)
      _ = 55 := by rw [prefix1473.1, h.1]
  · calc
      countFrom 1 3 0 1505 = countFrom 1 3 0 1473 + countFrom 1 3 1473 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1473 32 1505 rfl)
      _ = 105 := by rw [prefix1473.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1537 : countFrom 3 1 0 1537 = 55 ∧ countFrom 1 3 0 1537 = 107 := by
  have h : countFrom 3 1 1505 32 = 0 ∧ countFrom 1 3 1505 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1537 = countFrom 3 1 0 1505 + countFrom 3 1 1505 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1505 32 1537 rfl)
      _ = 55 := by rw [prefix1505.1, h.1]
  · calc
      countFrom 1 3 0 1537 = countFrom 1 3 0 1505 + countFrom 1 3 1505 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1505 32 1537 rfl)
      _ = 107 := by rw [prefix1505.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1569 : countFrom 3 1 0 1569 = 55 ∧ countFrom 1 3 0 1569 = 110 := by
  have h : countFrom 3 1 1537 32 = 0 ∧ countFrom 1 3 1537 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1569 = countFrom 3 1 0 1537 + countFrom 3 1 1537 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1537 32 1569 rfl)
      _ = 55 := by rw [prefix1537.1, h.1]
  · calc
      countFrom 1 3 0 1569 = countFrom 1 3 0 1537 + countFrom 1 3 1537 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1537 32 1569 rfl)
      _ = 110 := by rw [prefix1537.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1601 : countFrom 3 1 0 1601 = 55 ∧ countFrom 1 3 0 1601 = 113 := by
  have h : countFrom 3 1 1569 32 = 0 ∧ countFrom 1 3 1569 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1601 = countFrom 3 1 0 1569 + countFrom 3 1 1569 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1569 32 1601 rfl)
      _ = 55 := by rw [prefix1569.1, h.1]
  · calc
      countFrom 1 3 0 1601 = countFrom 1 3 0 1569 + countFrom 1 3 1569 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1569 32 1601 rfl)
      _ = 113 := by rw [prefix1569.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1633 : countFrom 3 1 0 1633 = 55 ∧ countFrom 1 3 0 1633 = 120 := by
  have h : countFrom 3 1 1601 32 = 0 ∧ countFrom 1 3 1601 32 = 7 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1633 = countFrom 3 1 0 1601 + countFrom 3 1 1601 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1601 32 1633 rfl)
      _ = 55 := by rw [prefix1601.1, h.1]
  · calc
      countFrom 1 3 0 1633 = countFrom 1 3 0 1601 + countFrom 1 3 1601 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1601 32 1633 rfl)
      _ = 120 := by rw [prefix1601.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1665 : countFrom 3 1 0 1665 = 55 ∧ countFrom 1 3 0 1665 = 121 := by
  have h : countFrom 3 1 1633 32 = 0 ∧ countFrom 1 3 1633 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1665 = countFrom 3 1 0 1633 + countFrom 3 1 1633 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1633 32 1665 rfl)
      _ = 55 := by rw [prefix1633.1, h.1]
  · calc
      countFrom 1 3 0 1665 = countFrom 1 3 0 1633 + countFrom 1 3 1633 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1633 32 1665 rfl)
      _ = 121 := by rw [prefix1633.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1697 : countFrom 3 1 0 1697 = 55 ∧ countFrom 1 3 0 1697 = 123 := by
  have h : countFrom 3 1 1665 32 = 0 ∧ countFrom 1 3 1665 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1697 = countFrom 3 1 0 1665 + countFrom 3 1 1665 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1665 32 1697 rfl)
      _ = 55 := by rw [prefix1665.1, h.1]
  · calc
      countFrom 1 3 0 1697 = countFrom 1 3 0 1665 + countFrom 1 3 1665 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1665 32 1697 rfl)
      _ = 123 := by rw [prefix1665.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1729 : countFrom 3 1 0 1729 = 55 ∧ countFrom 1 3 0 1729 = 127 := by
  have h : countFrom 3 1 1697 32 = 0 ∧ countFrom 1 3 1697 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1729 = countFrom 3 1 0 1697 + countFrom 3 1 1697 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1697 32 1729 rfl)
      _ = 55 := by rw [prefix1697.1, h.1]
  · calc
      countFrom 1 3 0 1729 = countFrom 1 3 0 1697 + countFrom 1 3 1697 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1697 32 1729 rfl)
      _ = 127 := by rw [prefix1697.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1761 : countFrom 3 1 0 1761 = 56 ∧ countFrom 1 3 0 1761 = 130 := by
  have h : countFrom 3 1 1729 32 = 1 ∧ countFrom 1 3 1729 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1761 = countFrom 3 1 0 1729 + countFrom 3 1 1729 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1729 32 1761 rfl)
      _ = 56 := by rw [prefix1729.1, h.1]
  · calc
      countFrom 1 3 0 1761 = countFrom 1 3 0 1729 + countFrom 1 3 1729 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1729 32 1761 rfl)
      _ = 130 := by rw [prefix1729.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1793 : countFrom 3 1 0 1793 = 56 ∧ countFrom 1 3 0 1793 = 133 := by
  have h : countFrom 3 1 1761 32 = 0 ∧ countFrom 1 3 1761 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1793 = countFrom 3 1 0 1761 + countFrom 3 1 1761 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1761 32 1793 rfl)
      _ = 56 := by rw [prefix1761.1, h.1]
  · calc
      countFrom 1 3 0 1793 = countFrom 1 3 0 1761 + countFrom 1 3 1761 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1761 32 1793 rfl)
      _ = 133 := by rw [prefix1761.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1825 : countFrom 3 1 0 1825 = 56 ∧ countFrom 1 3 0 1825 = 135 := by
  have h : countFrom 3 1 1793 32 = 0 ∧ countFrom 1 3 1793 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1825 = countFrom 3 1 0 1793 + countFrom 3 1 1793 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1793 32 1825 rfl)
      _ = 56 := by rw [prefix1793.1, h.1]
  · calc
      countFrom 1 3 0 1825 = countFrom 1 3 0 1793 + countFrom 1 3 1793 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1793 32 1825 rfl)
      _ = 135 := by rw [prefix1793.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1857 : countFrom 3 1 0 1857 = 56 ∧ countFrom 1 3 0 1857 = 137 := by
  have h : countFrom 3 1 1825 32 = 0 ∧ countFrom 1 3 1825 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1857 = countFrom 3 1 0 1825 + countFrom 3 1 1825 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1825 32 1857 rfl)
      _ = 56 := by rw [prefix1825.1, h.1]
  · calc
      countFrom 1 3 0 1857 = countFrom 1 3 0 1825 + countFrom 1 3 1825 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1825 32 1857 rfl)
      _ = 137 := by rw [prefix1825.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1889 : countFrom 3 1 0 1889 = 56 ∧ countFrom 1 3 0 1889 = 142 := by
  have h : countFrom 3 1 1857 32 = 0 ∧ countFrom 1 3 1857 32 = 5 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1889 = countFrom 3 1 0 1857 + countFrom 3 1 1857 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1857 32 1889 rfl)
      _ = 56 := by rw [prefix1857.1, h.1]
  · calc
      countFrom 1 3 0 1889 = countFrom 1 3 0 1857 + countFrom 1 3 1857 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1857 32 1889 rfl)
      _ = 142 := by rw [prefix1857.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1921 : countFrom 3 1 0 1921 = 56 ∧ countFrom 1 3 0 1921 = 146 := by
  have h : countFrom 3 1 1889 32 = 0 ∧ countFrom 1 3 1889 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1921 = countFrom 3 1 0 1889 + countFrom 3 1 1889 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1889 32 1921 rfl)
      _ = 56 := by rw [prefix1889.1, h.1]
  · calc
      countFrom 1 3 0 1921 = countFrom 1 3 0 1889 + countFrom 1 3 1889 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1889 32 1921 rfl)
      _ = 146 := by rw [prefix1889.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1953 : countFrom 3 1 0 1953 = 57 ∧ countFrom 1 3 0 1953 = 149 := by
  have h : countFrom 3 1 1921 32 = 1 ∧ countFrom 1 3 1921 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1953 = countFrom 3 1 0 1921 + countFrom 3 1 1921 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1921 32 1953 rfl)
      _ = 57 := by rw [prefix1921.1, h.1]
  · calc
      countFrom 1 3 0 1953 = countFrom 1 3 0 1921 + countFrom 1 3 1921 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1921 32 1953 rfl)
      _ = 149 := by rw [prefix1921.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix1985 : countFrom 3 1 0 1985 = 57 ∧ countFrom 1 3 0 1985 = 150 := by
  have h : countFrom 3 1 1953 32 = 0 ∧ countFrom 1 3 1953 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 1985 = countFrom 3 1 0 1953 + countFrom 3 1 1953 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1953 32 1985 rfl)
      _ = 57 := by rw [prefix1953.1, h.1]
  · calc
      countFrom 1 3 0 1985 = countFrom 1 3 0 1953 + countFrom 1 3 1953 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1953 32 1985 rfl)
      _ = 150 := by rw [prefix1953.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2017 : countFrom 3 1 0 2017 = 58 ∧ countFrom 1 3 0 2017 = 154 := by
  have h : countFrom 3 1 1985 32 = 1 ∧ countFrom 1 3 1985 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2017 = countFrom 3 1 0 1985 + countFrom 3 1 1985 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 1985 32 2017 rfl)
      _ = 58 := by rw [prefix1985.1, h.1]
  · calc
      countFrom 1 3 0 2017 = countFrom 1 3 0 1985 + countFrom 1 3 1985 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 1985 32 2017 rfl)
      _ = 154 := by rw [prefix1985.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2049 : countFrom 3 1 0 2049 = 59 ∧ countFrom 1 3 0 2049 = 155 := by
  have h : countFrom 3 1 2017 32 = 1 ∧ countFrom 1 3 2017 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2049 = countFrom 3 1 0 2017 + countFrom 3 1 2017 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2017 32 2049 rfl)
      _ = 59 := by rw [prefix2017.1, h.1]
  · calc
      countFrom 1 3 0 2049 = countFrom 1 3 0 2017 + countFrom 1 3 2017 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2017 32 2049 rfl)
      _ = 155 := by rw [prefix2017.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2081 : countFrom 3 1 0 2081 = 61 ∧ countFrom 1 3 0 2081 = 155 := by
  have h : countFrom 3 1 2049 32 = 2 ∧ countFrom 1 3 2049 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2081 = countFrom 3 1 0 2049 + countFrom 3 1 2049 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2049 32 2081 rfl)
      _ = 61 := by rw [prefix2049.1, h.1]
  · calc
      countFrom 1 3 0 2081 = countFrom 1 3 0 2049 + countFrom 1 3 2049 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2049 32 2081 rfl)
      _ = 155 := by rw [prefix2049.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2113 : countFrom 3 1 0 2113 = 62 ∧ countFrom 1 3 0 2113 = 157 := by
  have h : countFrom 3 1 2081 32 = 1 ∧ countFrom 1 3 2081 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2113 = countFrom 3 1 0 2081 + countFrom 3 1 2081 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2081 32 2113 rfl)
      _ = 62 := by rw [prefix2081.1, h.1]
  · calc
      countFrom 1 3 0 2113 = countFrom 1 3 0 2081 + countFrom 1 3 2081 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2081 32 2113 rfl)
      _ = 157 := by rw [prefix2081.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2145 : countFrom 3 1 0 2145 = 62 ∧ countFrom 1 3 0 2145 = 161 := by
  have h : countFrom 3 1 2113 32 = 0 ∧ countFrom 1 3 2113 32 = 4 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2145 = countFrom 3 1 0 2113 + countFrom 3 1 2113 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2113 32 2145 rfl)
      _ = 62 := by rw [prefix2113.1, h.1]
  · calc
      countFrom 1 3 0 2145 = countFrom 1 3 0 2113 + countFrom 1 3 2113 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2113 32 2145 rfl)
      _ = 161 := by rw [prefix2113.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2177 : countFrom 3 1 0 2177 = 62 ∧ countFrom 1 3 0 2177 = 162 := by
  have h : countFrom 3 1 2145 32 = 0 ∧ countFrom 1 3 2145 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2177 = countFrom 3 1 0 2145 + countFrom 3 1 2145 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2145 32 2177 rfl)
      _ = 62 := by rw [prefix2145.1, h.1]
  · calc
      countFrom 1 3 0 2177 = countFrom 1 3 0 2145 + countFrom 1 3 2145 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2145 32 2177 rfl)
      _ = 162 := by rw [prefix2145.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2209 : countFrom 3 1 0 2209 = 63 ∧ countFrom 1 3 0 2209 = 163 := by
  have h : countFrom 3 1 2177 32 = 1 ∧ countFrom 1 3 2177 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2209 = countFrom 3 1 0 2177 + countFrom 3 1 2177 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2177 32 2209 rfl)
      _ = 63 := by rw [prefix2177.1, h.1]
  · calc
      countFrom 1 3 0 2209 = countFrom 1 3 0 2177 + countFrom 1 3 2177 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2177 32 2209 rfl)
      _ = 163 := by rw [prefix2177.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2241 : countFrom 3 1 0 2241 = 65 ∧ countFrom 1 3 0 2241 = 164 := by
  have h : countFrom 3 1 2209 32 = 2 ∧ countFrom 1 3 2209 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2241 = countFrom 3 1 0 2209 + countFrom 3 1 2209 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2209 32 2241 rfl)
      _ = 65 := by rw [prefix2209.1, h.1]
  · calc
      countFrom 1 3 0 2241 = countFrom 1 3 0 2209 + countFrom 1 3 2209 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2209 32 2241 rfl)
      _ = 164 := by rw [prefix2209.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2273 : countFrom 3 1 0 2273 = 66 ∧ countFrom 1 3 0 2273 = 165 := by
  have h : countFrom 3 1 2241 32 = 1 ∧ countFrom 1 3 2241 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2273 = countFrom 3 1 0 2241 + countFrom 3 1 2241 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2241 32 2273 rfl)
      _ = 66 := by rw [prefix2241.1, h.1]
  · calc
      countFrom 1 3 0 2273 = countFrom 1 3 0 2241 + countFrom 1 3 2241 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2241 32 2273 rfl)
      _ = 165 := by rw [prefix2241.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2305 : countFrom 3 1 0 2305 = 68 ∧ countFrom 1 3 0 2305 = 166 := by
  have h : countFrom 3 1 2273 32 = 2 ∧ countFrom 1 3 2273 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2305 = countFrom 3 1 0 2273 + countFrom 3 1 2273 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2273 32 2305 rfl)
      _ = 68 := by rw [prefix2273.1, h.1]
  · calc
      countFrom 1 3 0 2305 = countFrom 1 3 0 2273 + countFrom 1 3 2273 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2273 32 2305 rfl)
      _ = 166 := by rw [prefix2273.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2337 : countFrom 3 1 0 2337 = 70 ∧ countFrom 1 3 0 2337 = 167 := by
  have h : countFrom 3 1 2305 32 = 2 ∧ countFrom 1 3 2305 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2337 = countFrom 3 1 0 2305 + countFrom 3 1 2305 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2305 32 2337 rfl)
      _ = 70 := by rw [prefix2305.1, h.1]
  · calc
      countFrom 1 3 0 2337 = countFrom 1 3 0 2305 + countFrom 1 3 2305 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2305 32 2337 rfl)
      _ = 167 := by rw [prefix2305.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2369 : countFrom 3 1 0 2369 = 73 ∧ countFrom 1 3 0 2369 = 167 := by
  have h : countFrom 3 1 2337 32 = 3 ∧ countFrom 1 3 2337 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2369 = countFrom 3 1 0 2337 + countFrom 3 1 2337 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2337 32 2369 rfl)
      _ = 73 := by rw [prefix2337.1, h.1]
  · calc
      countFrom 1 3 0 2369 = countFrom 1 3 0 2337 + countFrom 1 3 2337 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2337 32 2369 rfl)
      _ = 167 := by rw [prefix2337.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2401 : countFrom 3 1 0 2401 = 78 ∧ countFrom 1 3 0 2401 = 167 := by
  have h : countFrom 3 1 2369 32 = 5 ∧ countFrom 1 3 2369 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2401 = countFrom 3 1 0 2369 + countFrom 3 1 2369 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2369 32 2401 rfl)
      _ = 78 := by rw [prefix2369.1, h.1]
  · calc
      countFrom 1 3 0 2401 = countFrom 1 3 0 2369 + countFrom 1 3 2369 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2369 32 2401 rfl)
      _ = 167 := by rw [prefix2369.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2433 : countFrom 3 1 0 2433 = 79 ∧ countFrom 1 3 0 2433 = 169 := by
  have h : countFrom 3 1 2401 32 = 1 ∧ countFrom 1 3 2401 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2433 = countFrom 3 1 0 2401 + countFrom 3 1 2401 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2401 32 2433 rfl)
      _ = 79 := by rw [prefix2401.1, h.1]
  · calc
      countFrom 1 3 0 2433 = countFrom 1 3 0 2401 + countFrom 1 3 2401 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2401 32 2433 rfl)
      _ = 169 := by rw [prefix2401.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2465 : countFrom 3 1 0 2465 = 80 ∧ countFrom 1 3 0 2465 = 170 := by
  have h : countFrom 3 1 2433 32 = 1 ∧ countFrom 1 3 2433 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2465 = countFrom 3 1 0 2433 + countFrom 3 1 2433 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2433 32 2465 rfl)
      _ = 80 := by rw [prefix2433.1, h.1]
  · calc
      countFrom 1 3 0 2465 = countFrom 1 3 0 2433 + countFrom 1 3 2433 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2433 32 2465 rfl)
      _ = 170 := by rw [prefix2433.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2497 : countFrom 3 1 0 2497 = 81 ∧ countFrom 1 3 0 2497 = 170 := by
  have h : countFrom 3 1 2465 32 = 1 ∧ countFrom 1 3 2465 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2497 = countFrom 3 1 0 2465 + countFrom 3 1 2465 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2465 32 2497 rfl)
      _ = 81 := by rw [prefix2465.1, h.1]
  · calc
      countFrom 1 3 0 2497 = countFrom 1 3 0 2465 + countFrom 1 3 2465 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2465 32 2497 rfl)
      _ = 170 := by rw [prefix2465.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2529 : countFrom 3 1 0 2529 = 82 ∧ countFrom 1 3 0 2529 = 171 := by
  have h : countFrom 3 1 2497 32 = 1 ∧ countFrom 1 3 2497 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2529 = countFrom 3 1 0 2497 + countFrom 3 1 2497 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2497 32 2529 rfl)
      _ = 82 := by rw [prefix2497.1, h.1]
  · calc
      countFrom 1 3 0 2529 = countFrom 1 3 0 2497 + countFrom 1 3 2497 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2497 32 2529 rfl)
      _ = 171 := by rw [prefix2497.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2561 : countFrom 3 1 0 2561 = 84 ∧ countFrom 1 3 0 2561 = 172 := by
  have h : countFrom 3 1 2529 32 = 2 ∧ countFrom 1 3 2529 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2561 = countFrom 3 1 0 2529 + countFrom 3 1 2529 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2529 32 2561 rfl)
      _ = 84 := by rw [prefix2529.1, h.1]
  · calc
      countFrom 1 3 0 2561 = countFrom 1 3 0 2529 + countFrom 1 3 2529 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2529 32 2561 rfl)
      _ = 172 := by rw [prefix2529.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2593 : countFrom 3 1 0 2593 = 84 ∧ countFrom 1 3 0 2593 = 173 := by
  have h : countFrom 3 1 2561 32 = 0 ∧ countFrom 1 3 2561 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2593 = countFrom 3 1 0 2561 + countFrom 3 1 2561 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2561 32 2593 rfl)
      _ = 84 := by rw [prefix2561.1, h.1]
  · calc
      countFrom 1 3 0 2593 = countFrom 1 3 0 2561 + countFrom 1 3 2561 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2561 32 2593 rfl)
      _ = 173 := by rw [prefix2561.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2625 : countFrom 3 1 0 2625 = 85 ∧ countFrom 1 3 0 2625 = 175 := by
  have h : countFrom 3 1 2593 32 = 1 ∧ countFrom 1 3 2593 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2625 = countFrom 3 1 0 2593 + countFrom 3 1 2593 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2593 32 2625 rfl)
      _ = 85 := by rw [prefix2593.1, h.1]
  · calc
      countFrom 1 3 0 2625 = countFrom 1 3 0 2593 + countFrom 1 3 2593 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2593 32 2625 rfl)
      _ = 175 := by rw [prefix2593.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2657 : countFrom 3 1 0 2657 = 86 ∧ countFrom 1 3 0 2657 = 175 := by
  have h : countFrom 3 1 2625 32 = 1 ∧ countFrom 1 3 2625 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2657 = countFrom 3 1 0 2625 + countFrom 3 1 2625 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2625 32 2657 rfl)
      _ = 86 := by rw [prefix2625.1, h.1]
  · calc
      countFrom 1 3 0 2657 = countFrom 1 3 0 2625 + countFrom 1 3 2625 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2625 32 2657 rfl)
      _ = 175 := by rw [prefix2625.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2689 : countFrom 3 1 0 2689 = 88 ∧ countFrom 1 3 0 2689 = 176 := by
  have h : countFrom 3 1 2657 32 = 2 ∧ countFrom 1 3 2657 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2689 = countFrom 3 1 0 2657 + countFrom 3 1 2657 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2657 32 2689 rfl)
      _ = 88 := by rw [prefix2657.1, h.1]
  · calc
      countFrom 1 3 0 2689 = countFrom 1 3 0 2657 + countFrom 1 3 2657 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2657 32 2689 rfl)
      _ = 176 := by rw [prefix2657.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2721 : countFrom 3 1 0 2721 = 89 ∧ countFrom 1 3 0 2721 = 178 := by
  have h : countFrom 3 1 2689 32 = 1 ∧ countFrom 1 3 2689 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2721 = countFrom 3 1 0 2689 + countFrom 3 1 2689 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2689 32 2721 rfl)
      _ = 89 := by rw [prefix2689.1, h.1]
  · calc
      countFrom 1 3 0 2721 = countFrom 1 3 0 2689 + countFrom 1 3 2689 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2689 32 2721 rfl)
      _ = 178 := by rw [prefix2689.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2753 : countFrom 3 1 0 2753 = 89 ∧ countFrom 1 3 0 2753 = 179 := by
  have h : countFrom 3 1 2721 32 = 0 ∧ countFrom 1 3 2721 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2753 = countFrom 3 1 0 2721 + countFrom 3 1 2721 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2721 32 2753 rfl)
      _ = 89 := by rw [prefix2721.1, h.1]
  · calc
      countFrom 1 3 0 2753 = countFrom 1 3 0 2721 + countFrom 1 3 2721 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2721 32 2753 rfl)
      _ = 179 := by rw [prefix2721.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2785 : countFrom 3 1 0 2785 = 90 ∧ countFrom 1 3 0 2785 = 179 := by
  have h : countFrom 3 1 2753 32 = 1 ∧ countFrom 1 3 2753 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2785 = countFrom 3 1 0 2753 + countFrom 3 1 2753 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2753 32 2785 rfl)
      _ = 90 := by rw [prefix2753.1, h.1]
  · calc
      countFrom 1 3 0 2785 = countFrom 1 3 0 2753 + countFrom 1 3 2753 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2753 32 2785 rfl)
      _ = 179 := by rw [prefix2753.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2817 : countFrom 3 1 0 2817 = 91 ∧ countFrom 1 3 0 2817 = 181 := by
  have h : countFrom 3 1 2785 32 = 1 ∧ countFrom 1 3 2785 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2817 = countFrom 3 1 0 2785 + countFrom 3 1 2785 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2785 32 2817 rfl)
      _ = 91 := by rw [prefix2785.1, h.1]
  · calc
      countFrom 1 3 0 2817 = countFrom 1 3 0 2785 + countFrom 1 3 2785 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2785 32 2817 rfl)
      _ = 181 := by rw [prefix2785.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2849 : countFrom 3 1 0 2849 = 94 ∧ countFrom 1 3 0 2849 = 182 := by
  have h : countFrom 3 1 2817 32 = 3 ∧ countFrom 1 3 2817 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2849 = countFrom 3 1 0 2817 + countFrom 3 1 2817 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2817 32 2849 rfl)
      _ = 94 := by rw [prefix2817.1, h.1]
  · calc
      countFrom 1 3 0 2849 = countFrom 1 3 0 2817 + countFrom 1 3 2817 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2817 32 2849 rfl)
      _ = 182 := by rw [prefix2817.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2881 : countFrom 3 1 0 2881 = 94 ∧ countFrom 1 3 0 2881 = 184 := by
  have h : countFrom 3 1 2849 32 = 0 ∧ countFrom 1 3 2849 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2881 = countFrom 3 1 0 2849 + countFrom 3 1 2849 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2849 32 2881 rfl)
      _ = 94 := by rw [prefix2849.1, h.1]
  · calc
      countFrom 1 3 0 2881 = countFrom 1 3 0 2849 + countFrom 1 3 2849 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2849 32 2881 rfl)
      _ = 184 := by rw [prefix2849.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2913 : countFrom 3 1 0 2913 = 95 ∧ countFrom 1 3 0 2913 = 184 := by
  have h : countFrom 3 1 2881 32 = 1 ∧ countFrom 1 3 2881 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2913 = countFrom 3 1 0 2881 + countFrom 3 1 2881 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2881 32 2913 rfl)
      _ = 95 := by rw [prefix2881.1, h.1]
  · calc
      countFrom 1 3 0 2913 = countFrom 1 3 0 2881 + countFrom 1 3 2881 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2881 32 2913 rfl)
      _ = 184 := by rw [prefix2881.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2945 : countFrom 3 1 0 2945 = 96 ∧ countFrom 1 3 0 2945 = 185 := by
  have h : countFrom 3 1 2913 32 = 1 ∧ countFrom 1 3 2913 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2945 = countFrom 3 1 0 2913 + countFrom 3 1 2913 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2913 32 2945 rfl)
      _ = 96 := by rw [prefix2913.1, h.1]
  · calc
      countFrom 1 3 0 2945 = countFrom 1 3 0 2913 + countFrom 1 3 2913 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2913 32 2945 rfl)
      _ = 185 := by rw [prefix2913.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix2977 : countFrom 3 1 0 2977 = 98 ∧ countFrom 1 3 0 2977 = 186 := by
  have h : countFrom 3 1 2945 32 = 2 ∧ countFrom 1 3 2945 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 2977 = countFrom 3 1 0 2945 + countFrom 3 1 2945 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2945 32 2977 rfl)
      _ = 98 := by rw [prefix2945.1, h.1]
  · calc
      countFrom 1 3 0 2977 = countFrom 1 3 0 2945 + countFrom 1 3 2945 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2945 32 2977 rfl)
      _ = 186 := by rw [prefix2945.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3009 : countFrom 3 1 0 3009 = 98 ∧ countFrom 1 3 0 3009 = 186 := by
  have h : countFrom 3 1 2977 32 = 0 ∧ countFrom 1 3 2977 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3009 = countFrom 3 1 0 2977 + countFrom 3 1 2977 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 2977 32 3009 rfl)
      _ = 98 := by rw [prefix2977.1, h.1]
  · calc
      countFrom 1 3 0 3009 = countFrom 1 3 0 2977 + countFrom 1 3 2977 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 2977 32 3009 rfl)
      _ = 186 := by rw [prefix2977.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3041 : countFrom 3 1 0 3041 = 100 ∧ countFrom 1 3 0 3041 = 187 := by
  have h : countFrom 3 1 3009 32 = 2 ∧ countFrom 1 3 3009 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3041 = countFrom 3 1 0 3009 + countFrom 3 1 3009 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3009 32 3041 rfl)
      _ = 100 := by rw [prefix3009.1, h.1]
  · calc
      countFrom 1 3 0 3041 = countFrom 1 3 0 3009 + countFrom 1 3 3009 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3009 32 3041 rfl)
      _ = 187 := by rw [prefix3009.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3073 : countFrom 3 1 0 3073 = 102 ∧ countFrom 1 3 0 3073 = 187 := by
  have h : countFrom 3 1 3041 32 = 2 ∧ countFrom 1 3 3041 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3073 = countFrom 3 1 0 3041 + countFrom 3 1 3041 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3041 32 3073 rfl)
      _ = 102 := by rw [prefix3041.1, h.1]
  · calc
      countFrom 1 3 0 3073 = countFrom 1 3 0 3041 + countFrom 1 3 3041 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3041 32 3073 rfl)
      _ = 187 := by rw [prefix3041.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3105 : countFrom 3 1 0 3105 = 105 ∧ countFrom 1 3 0 3105 = 187 := by
  have h : countFrom 3 1 3073 32 = 3 ∧ countFrom 1 3 3073 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3105 = countFrom 3 1 0 3073 + countFrom 3 1 3073 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3073 32 3105 rfl)
      _ = 105 := by rw [prefix3073.1, h.1]
  · calc
      countFrom 1 3 0 3105 = countFrom 1 3 0 3073 + countFrom 1 3 3073 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3073 32 3105 rfl)
      _ = 187 := by rw [prefix3073.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3137 : countFrom 3 1 0 3137 = 105 ∧ countFrom 1 3 0 3137 = 189 := by
  have h : countFrom 3 1 3105 32 = 0 ∧ countFrom 1 3 3105 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3137 = countFrom 3 1 0 3105 + countFrom 3 1 3105 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3105 32 3137 rfl)
      _ = 105 := by rw [prefix3105.1, h.1]
  · calc
      countFrom 1 3 0 3137 = countFrom 1 3 0 3105 + countFrom 1 3 3105 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3105 32 3137 rfl)
      _ = 189 := by rw [prefix3105.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3169 : countFrom 3 1 0 3169 = 107 ∧ countFrom 1 3 0 3169 = 189 := by
  have h : countFrom 3 1 3137 32 = 2 ∧ countFrom 1 3 3137 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3169 = countFrom 3 1 0 3137 + countFrom 3 1 3137 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3137 32 3169 rfl)
      _ = 107 := by rw [prefix3137.1, h.1]
  · calc
      countFrom 1 3 0 3169 = countFrom 1 3 0 3137 + countFrom 1 3 3137 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3137 32 3169 rfl)
      _ = 189 := by rw [prefix3137.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3201 : countFrom 3 1 0 3201 = 107 ∧ countFrom 1 3 0 3201 = 191 := by
  have h : countFrom 3 1 3169 32 = 0 ∧ countFrom 1 3 3169 32 = 2 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3201 = countFrom 3 1 0 3169 + countFrom 3 1 3169 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3169 32 3201 rfl)
      _ = 107 := by rw [prefix3169.1, h.1]
  · calc
      countFrom 1 3 0 3201 = countFrom 1 3 0 3169 + countFrom 1 3 3169 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3169 32 3201 rfl)
      _ = 191 := by rw [prefix3169.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3233 : countFrom 3 1 0 3233 = 110 ∧ countFrom 1 3 0 3233 = 191 := by
  have h : countFrom 3 1 3201 32 = 3 ∧ countFrom 1 3 3201 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3233 = countFrom 3 1 0 3201 + countFrom 3 1 3201 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3201 32 3233 rfl)
      _ = 110 := by rw [prefix3201.1, h.1]
  · calc
      countFrom 1 3 0 3233 = countFrom 1 3 0 3201 + countFrom 1 3 3201 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3201 32 3233 rfl)
      _ = 191 := by rw [prefix3201.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3265 : countFrom 3 1 0 3265 = 113 ∧ countFrom 1 3 0 3265 = 191 := by
  have h : countFrom 3 1 3233 32 = 3 ∧ countFrom 1 3 3233 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3265 = countFrom 3 1 0 3233 + countFrom 3 1 3233 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3233 32 3265 rfl)
      _ = 113 := by rw [prefix3233.1, h.1]
  · calc
      countFrom 1 3 0 3265 = countFrom 1 3 0 3233 + countFrom 1 3 3233 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3233 32 3265 rfl)
      _ = 191 := by rw [prefix3233.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3297 : countFrom 3 1 0 3297 = 113 ∧ countFrom 1 3 0 3297 = 191 := by
  have h : countFrom 3 1 3265 32 = 0 ∧ countFrom 1 3 3265 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3297 = countFrom 3 1 0 3265 + countFrom 3 1 3265 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3265 32 3297 rfl)
      _ = 113 := by rw [prefix3265.1, h.1]
  · calc
      countFrom 1 3 0 3297 = countFrom 1 3 0 3265 + countFrom 1 3 3265 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3265 32 3297 rfl)
      _ = 191 := by rw [prefix3265.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3329 : countFrom 3 1 0 3329 = 119 ∧ countFrom 1 3 0 3329 = 191 := by
  have h : countFrom 3 1 3297 32 = 6 ∧ countFrom 1 3 3297 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3329 = countFrom 3 1 0 3297 + countFrom 3 1 3297 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3297 32 3329 rfl)
      _ = 119 := by rw [prefix3297.1, h.1]
  · calc
      countFrom 1 3 0 3329 = countFrom 1 3 0 3297 + countFrom 1 3 3297 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3297 32 3329 rfl)
      _ = 191 := by rw [prefix3297.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3361 : countFrom 3 1 0 3361 = 124 ∧ countFrom 1 3 0 3361 = 191 := by
  have h : countFrom 3 1 3329 32 = 5 ∧ countFrom 1 3 3329 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3361 = countFrom 3 1 0 3329 + countFrom 3 1 3329 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3329 32 3361 rfl)
      _ = 124 := by rw [prefix3329.1, h.1]
  · calc
      countFrom 1 3 0 3361 = countFrom 1 3 0 3329 + countFrom 1 3 3329 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3329 32 3361 rfl)
      _ = 191 := by rw [prefix3329.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3393 : countFrom 3 1 0 3393 = 129 ∧ countFrom 1 3 0 3393 = 191 := by
  have h : countFrom 3 1 3361 32 = 5 ∧ countFrom 1 3 3361 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3393 = countFrom 3 1 0 3361 + countFrom 3 1 3361 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3361 32 3393 rfl)
      _ = 129 := by rw [prefix3361.1, h.1]
  · calc
      countFrom 1 3 0 3393 = countFrom 1 3 0 3361 + countFrom 1 3 3361 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3361 32 3393 rfl)
      _ = 191 := by rw [prefix3361.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3425 : countFrom 3 1 0 3425 = 131 ∧ countFrom 1 3 0 3425 = 191 := by
  have h : countFrom 3 1 3393 32 = 2 ∧ countFrom 1 3 3393 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3425 = countFrom 3 1 0 3393 + countFrom 3 1 3393 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3393 32 3425 rfl)
      _ = 131 := by rw [prefix3393.1, h.1]
  · calc
      countFrom 1 3 0 3425 = countFrom 1 3 0 3393 + countFrom 1 3 3393 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3393 32 3425 rfl)
      _ = 191 := by rw [prefix3393.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3457 : countFrom 3 1 0 3457 = 133 ∧ countFrom 1 3 0 3457 = 191 := by
  have h : countFrom 3 1 3425 32 = 2 ∧ countFrom 1 3 3425 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3457 = countFrom 3 1 0 3425 + countFrom 3 1 3425 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3425 32 3457 rfl)
      _ = 133 := by rw [prefix3425.1, h.1]
  · calc
      countFrom 1 3 0 3457 = countFrom 1 3 0 3425 + countFrom 1 3 3425 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3425 32 3457 rfl)
      _ = 191 := by rw [prefix3425.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3489 : countFrom 3 1 0 3489 = 137 ∧ countFrom 1 3 0 3489 = 191 := by
  have h : countFrom 3 1 3457 32 = 4 ∧ countFrom 1 3 3457 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3489 = countFrom 3 1 0 3457 + countFrom 3 1 3457 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3457 32 3489 rfl)
      _ = 137 := by rw [prefix3457.1, h.1]
  · calc
      countFrom 1 3 0 3489 = countFrom 1 3 0 3457 + countFrom 1 3 3457 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3457 32 3489 rfl)
      _ = 191 := by rw [prefix3457.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3521 : countFrom 3 1 0 3521 = 138 ∧ countFrom 1 3 0 3521 = 192 := by
  have h : countFrom 3 1 3489 32 = 1 ∧ countFrom 1 3 3489 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3521 = countFrom 3 1 0 3489 + countFrom 3 1 3489 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3489 32 3521 rfl)
      _ = 138 := by rw [prefix3489.1, h.1]
  · calc
      countFrom 1 3 0 3521 = countFrom 1 3 0 3489 + countFrom 1 3 3489 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3489 32 3521 rfl)
      _ = 192 := by rw [prefix3489.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3553 : countFrom 3 1 0 3553 = 143 ∧ countFrom 1 3 0 3553 = 192 := by
  have h : countFrom 3 1 3521 32 = 5 ∧ countFrom 1 3 3521 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3553 = countFrom 3 1 0 3521 + countFrom 3 1 3521 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3521 32 3553 rfl)
      _ = 143 := by rw [prefix3521.1, h.1]
  · calc
      countFrom 1 3 0 3553 = countFrom 1 3 0 3521 + countFrom 1 3 3521 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3521 32 3553 rfl)
      _ = 192 := by rw [prefix3521.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3585 : countFrom 3 1 0 3585 = 146 ∧ countFrom 1 3 0 3585 = 192 := by
  have h : countFrom 3 1 3553 32 = 3 ∧ countFrom 1 3 3553 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3585 = countFrom 3 1 0 3553 + countFrom 3 1 3553 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3553 32 3585 rfl)
      _ = 146 := by rw [prefix3553.1, h.1]
  · calc
      countFrom 1 3 0 3585 = countFrom 1 3 0 3553 + countFrom 1 3 3553 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3553 32 3585 rfl)
      _ = 192 := by rw [prefix3553.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3617 : countFrom 3 1 0 3617 = 149 ∧ countFrom 1 3 0 3617 = 192 := by
  have h : countFrom 3 1 3585 32 = 3 ∧ countFrom 1 3 3585 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3617 = countFrom 3 1 0 3585 + countFrom 3 1 3585 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3585 32 3617 rfl)
      _ = 149 := by rw [prefix3585.1, h.1]
  · calc
      countFrom 1 3 0 3617 = countFrom 1 3 0 3585 + countFrom 1 3 3585 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3585 32 3617 rfl)
      _ = 192 := by rw [prefix3585.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3649 : countFrom 3 1 0 3649 = 153 ∧ countFrom 1 3 0 3649 = 192 := by
  have h : countFrom 3 1 3617 32 = 4 ∧ countFrom 1 3 3617 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3649 = countFrom 3 1 0 3617 + countFrom 3 1 3617 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3617 32 3649 rfl)
      _ = 153 := by rw [prefix3617.1, h.1]
  · calc
      countFrom 1 3 0 3649 = countFrom 1 3 0 3617 + countFrom 1 3 3617 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3617 32 3649 rfl)
      _ = 192 := by rw [prefix3617.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3681 : countFrom 3 1 0 3681 = 156 ∧ countFrom 1 3 0 3681 = 192 := by
  have h : countFrom 3 1 3649 32 = 3 ∧ countFrom 1 3 3649 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3681 = countFrom 3 1 0 3649 + countFrom 3 1 3649 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3649 32 3681 rfl)
      _ = 156 := by rw [prefix3649.1, h.1]
  · calc
      countFrom 1 3 0 3681 = countFrom 1 3 0 3649 + countFrom 1 3 3649 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3649 32 3681 rfl)
      _ = 192 := by rw [prefix3649.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3713 : countFrom 3 1 0 3713 = 158 ∧ countFrom 1 3 0 3713 = 192 := by
  have h : countFrom 3 1 3681 32 = 2 ∧ countFrom 1 3 3681 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3713 = countFrom 3 1 0 3681 + countFrom 3 1 3681 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3681 32 3713 rfl)
      _ = 158 := by rw [prefix3681.1, h.1]
  · calc
      countFrom 1 3 0 3713 = countFrom 1 3 0 3681 + countFrom 1 3 3681 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3681 32 3713 rfl)
      _ = 192 := by rw [prefix3681.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3745 : countFrom 3 1 0 3745 = 161 ∧ countFrom 1 3 0 3745 = 192 := by
  have h : countFrom 3 1 3713 32 = 3 ∧ countFrom 1 3 3713 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3745 = countFrom 3 1 0 3713 + countFrom 3 1 3713 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3713 32 3745 rfl)
      _ = 161 := by rw [prefix3713.1, h.1]
  · calc
      countFrom 1 3 0 3745 = countFrom 1 3 0 3713 + countFrom 1 3 3713 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3713 32 3745 rfl)
      _ = 192 := by rw [prefix3713.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3777 : countFrom 3 1 0 3777 = 163 ∧ countFrom 1 3 0 3777 = 192 := by
  have h : countFrom 3 1 3745 32 = 2 ∧ countFrom 1 3 3745 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3777 = countFrom 3 1 0 3745 + countFrom 3 1 3745 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3745 32 3777 rfl)
      _ = 163 := by rw [prefix3745.1, h.1]
  · calc
      countFrom 1 3 0 3777 = countFrom 1 3 0 3745 + countFrom 1 3 3745 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3745 32 3777 rfl)
      _ = 192 := by rw [prefix3745.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3809 : countFrom 3 1 0 3809 = 167 ∧ countFrom 1 3 0 3809 = 192 := by
  have h : countFrom 3 1 3777 32 = 4 ∧ countFrom 1 3 3777 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3809 = countFrom 3 1 0 3777 + countFrom 3 1 3777 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3777 32 3809 rfl)
      _ = 167 := by rw [prefix3777.1, h.1]
  · calc
      countFrom 1 3 0 3809 = countFrom 1 3 0 3777 + countFrom 1 3 3777 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3777 32 3809 rfl)
      _ = 192 := by rw [prefix3777.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3841 : countFrom 3 1 0 3841 = 169 ∧ countFrom 1 3 0 3841 = 192 := by
  have h : countFrom 3 1 3809 32 = 2 ∧ countFrom 1 3 3809 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3841 = countFrom 3 1 0 3809 + countFrom 3 1 3809 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3809 32 3841 rfl)
      _ = 169 := by rw [prefix3809.1, h.1]
  · calc
      countFrom 1 3 0 3841 = countFrom 1 3 0 3809 + countFrom 1 3 3809 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3809 32 3841 rfl)
      _ = 192 := by rw [prefix3809.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3873 : countFrom 3 1 0 3873 = 172 ∧ countFrom 1 3 0 3873 = 192 := by
  have h : countFrom 3 1 3841 32 = 3 ∧ countFrom 1 3 3841 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3873 = countFrom 3 1 0 3841 + countFrom 3 1 3841 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3841 32 3873 rfl)
      _ = 172 := by rw [prefix3841.1, h.1]
  · calc
      countFrom 1 3 0 3873 = countFrom 1 3 0 3841 + countFrom 1 3 3841 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3841 32 3873 rfl)
      _ = 192 := by rw [prefix3841.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3905 : countFrom 3 1 0 3905 = 174 ∧ countFrom 1 3 0 3905 = 192 := by
  have h : countFrom 3 1 3873 32 = 2 ∧ countFrom 1 3 3873 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3905 = countFrom 3 1 0 3873 + countFrom 3 1 3873 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3873 32 3905 rfl)
      _ = 174 := by rw [prefix3873.1, h.1]
  · calc
      countFrom 1 3 0 3905 = countFrom 1 3 0 3873 + countFrom 1 3 3873 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3873 32 3905 rfl)
      _ = 192 := by rw [prefix3873.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3937 : countFrom 3 1 0 3937 = 178 ∧ countFrom 1 3 0 3937 = 193 := by
  have h : countFrom 3 1 3905 32 = 4 ∧ countFrom 1 3 3905 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3937 = countFrom 3 1 0 3905 + countFrom 3 1 3905 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3905 32 3937 rfl)
      _ = 178 := by rw [prefix3905.1, h.1]
  · calc
      countFrom 1 3 0 3937 = countFrom 1 3 0 3905 + countFrom 1 3 3905 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3905 32 3937 rfl)
      _ = 193 := by rw [prefix3905.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix3969 : countFrom 3 1 0 3969 = 181 ∧ countFrom 1 3 0 3969 = 193 := by
  have h : countFrom 3 1 3937 32 = 3 ∧ countFrom 1 3 3937 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 3969 = countFrom 3 1 0 3937 + countFrom 3 1 3937 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3937 32 3969 rfl)
      _ = 181 := by rw [prefix3937.1, h.1]
  · calc
      countFrom 1 3 0 3969 = countFrom 1 3 0 3937 + countFrom 1 3 3937 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3937 32 3969 rfl)
      _ = 193 := by rw [prefix3937.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix4001 : countFrom 3 1 0 4001 = 182 ∧ countFrom 1 3 0 4001 = 193 := by
  have h : countFrom 3 1 3969 32 = 1 ∧ countFrom 1 3 3969 32 = 0 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 4001 = countFrom 3 1 0 3969 + countFrom 3 1 3969 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 3969 32 4001 rfl)
      _ = 182 := by rw [prefix3969.1, h.1]
  · calc
      countFrom 1 3 0 4001 = countFrom 1 3 0 3969 + countFrom 1 3 3969 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 3969 32 4001 rfl)
      _ = 193 := by rw [prefix3969.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix4033 : countFrom 3 1 0 4033 = 183 ∧ countFrom 1 3 0 4033 = 196 := by
  have h : countFrom 3 1 4001 32 = 1 ∧ countFrom 1 3 4001 32 = 3 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 4033 = countFrom 3 1 0 4001 + countFrom 3 1 4001 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 4001 32 4033 rfl)
      _ = 183 := by rw [prefix4001.1, h.1]
  · calc
      countFrom 1 3 0 4033 = countFrom 1 3 0 4001 + countFrom 1 3 4001 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 4001 32 4033 rfl)
      _ = 196 := by rw [prefix4001.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix4065 : countFrom 3 1 0 4065 = 183 ∧ countFrom 1 3 0 4065 = 197 := by
  have h : countFrom 3 1 4033 32 = 0 ∧ countFrom 1 3 4033 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 4065 = countFrom 3 1 0 4033 + countFrom 3 1 4033 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 4033 32 4065 rfl)
      _ = 183 := by rw [prefix4033.1, h.1]
  · calc
      countFrom 1 3 0 4065 = countFrom 1 3 0 4033 + countFrom 1 3 4033 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 4033 32 4065 rfl)
      _ = 197 := by rw [prefix4033.2, h.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prefix4097 : countFrom 3 1 0 4097 = 185 ∧ countFrom 1 3 0 4097 = 198 := by
  have h : countFrom 3 1 4065 32 = 2 ∧ countFrom 1 3 4065 32 = 1 := by
    decide +kernel
  constructor
  · calc
      countFrom 3 1 0 4097 = countFrom 3 1 0 4065 + countFrom 3 1 4065 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 3 1 0 4065 32 4097 rfl)
      _ = 185 := by rw [prefix4065.1, h.1]
  · calc
      countFrom 1 3 0 4097 = countFrom 1 3 0 4065 + countFrom 1 3 4065 32 := by
        simpa only [Nat.zero_add] using (countFrom_step 1 3 0 4065 32 4097 rfl)
      _ = 198 := by rw [prefix4065.2, h.2]

theorem OMA.solution : OMA.R_oeis_a245626_R1.H1 := by
  intro n hlo hhi
  simp only [race_countFrom]
  interval_cases n
  · change countFrom 3 1 0 17 ≤ countFrom 1 3 0 17
    rw [prefix17.1, prefix17.2] <;> omega
  · change countFrom 3 1 0 33 ≤ countFrom 1 3 0 33
    rw [prefix33.1, prefix33.2] <;> omega
  · change countFrom 3 1 0 65 ≤ countFrom 1 3 0 65
    rw [prefix65.1, prefix65.2] <;> omega
  · change countFrom 3 1 0 129 ≤ countFrom 1 3 0 129
    rw [prefix129.1, prefix129.2] <;> omega
  · change countFrom 3 1 0 257 ≤ countFrom 1 3 0 257
    rw [prefix257.1, prefix257.2] <;> omega
  · change countFrom 3 1 0 513 ≤ countFrom 1 3 0 513
    rw [prefix513.1, prefix513.2] <;> omega
  · change countFrom 3 1 0 1025 ≤ countFrom 1 3 0 1025
    rw [prefix1025.1, prefix1025.2] <;> omega
  · change countFrom 3 1 0 2049 ≤ countFrom 1 3 0 2049
    rw [prefix2049.1, prefix2049.2] <;> omega
  · change countFrom 3 1 0 4097 ≤ countFrom 1 3 0 4097
    rw [prefix4097.1, prefix4097.2] <;> omega
