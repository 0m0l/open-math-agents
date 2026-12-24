import OMAReductions.R_oeis_a248835_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a248835

private def witnesses : List ℕ :=
  [ 503, 503, 509, 509, 509, 509, 509, 509, 521, 521, 521, 521, 521, 521, 521,
    521, 521, 521, 521, 521, 523, 523, 541, 541, 541, 541, 541, 541, 541, 541,
    541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 547, 547, 547, 547, 547,
    547, 557, 557, 557, 557, 557, 557, 557, 557, 557, 557, 563, 563, 563, 563,
    563, 563, 569, 569, 569, 569, 569, 569, 571, 571, 577, 577, 577, 577, 577,
    577, 587, 587, 587, 587, 587, 587, 587, 587, 587, 587, 593, 593, 593, 593,
    593, 593, 599, 599, 599, 599, 599, 599, 601, 601, 607, 607, 607, 607, 607,
    607, 613, 613, 613, 613, 613, 613, 617, 617, 617, 617, 619, 619, 631, 631,
    631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 641, 641, 641, 641, 641,
    641, 641, 641, 641, 641, 643, 643, 647, 647, 647, 647, 653, 653, 653, 653,
    653, 653, 659, 659, 659, 659, 659, 659, 661, 661, 673, 673, 673, 673, 673,
    673, 673, 673, 673, 673, 673, 673, 677, 677, 677, 677, 683, 683, 683, 683,
    683, 683, 691, 691, 691, 691, 691, 691, 691, 691, 701, 701, 701, 701, 701,
    701, 701, 701, 701, 701, 709, 709, 709, 709, 709, 709, 709, 709, 719, 719,
    719, 719, 719, 719, 719, 719, 719, 719, 727, 727, 727, 727, 727, 727, 727,
    727, 733, 733, 733, 733, 733, 733, 739, 739, 739, 739, 739, 739, 743, 743,
    743, 743, 751, 751, 751, 751, 751, 751, 751, 751, 757, 757, 757, 757, 757,
    757, 761, 761, 761, 761, 769, 769, 769, 769, 769, 769, 769, 769, 773, 773,
    773, 773, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787,
    787, 797, 797, 797, 797, 797, 797, 797, 797, 797, 797, 809, 809, 809, 809 ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 30^2 ∧ Nat.gcd v (Nat.factorial 30) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 30 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 30 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (i : ℕ) : Bool :=
  let p := witnesses.getD i 0
  primeCheck p && decide (501+i < p ∧ p ≤ 501+i+22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 300).all valid = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a248835_R1_H2_R1_H2_R1.H1 := by
  intro n hn lo hi _
  have hs : {d : ℕ | d ∣ n ∧ n ≤ d ^ 2}.Nonempty :=
    ⟨n,dvd_refl _,by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have hd : n ≤ (A033677 n)^2 := (Nat.sInf_mem hs).2
  have lb : 22 < A033677 n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 300 ∧ n = 501+i :=
    ⟨n-501,by omega,by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨_,sound h.1,h.2.1,h.2.2.trans_lt (Nat.add_lt_add_left lb _)⟩
