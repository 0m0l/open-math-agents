import OMAReductions.R_oeis_a210642_R1_H1_R1

-- Step oeis-a210642.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a210642.R1.H1.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 7 ≤ n → n ≤ 1024 → Even n → ∃ m : ℕ, 1 < m ∧ m < 2*n ∧       ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])
--
-- For each even n from 8 to 1024 a table supplies a modulus m with n < m < 2n (found by a search
-- for the smallest working modulus). The kernel computes the residues k! mod m incrementally and
-- checks that none of them for 0 < k < n equals n! mod m.
-- The checks run in PLift blocks, a trick taken from @Genbox's proofs/OeisA111291.colton_conjecture.R1.H1.lean.

namespace OMA.A210642H1Table

/-- `factMod m k` is the residue of `k!` modulo `m`, computed one factor at a time. -/
def factMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k+1 => factMod m k * (k+1) % m

theorem factMod_eq (m k : ℕ) : factMod m k = k.factorial % m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [factMod, ih, Nat.factorial_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/-- `noHit m t r k fuel` checks, given `r = k! % m`, that `j! % m ≠ t` for `k ≤ j < k + fuel`. -/
def noHit (m t : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | r, k, fuel+1 => !(Nat.beq r t) && noHit m t (r * (k+1) % m) (k+1) fuel

theorem noHit_sound (m t : ℕ) : ∀ fuel r k, noHit m t r k fuel = true → r = k.factorial % m →
    ∀ j, k ≤ j → j < k + fuel → j.factorial % m ≠ t := by
  intro fuel
  induction fuel with
  | zero => intro r k _ _ j h1 h2; omega
  | succ fuel ih =>
    intro r k h hr j h1 h2
    simp only [noHit, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · intro e
      have := Nat.beq_eq_true_eq r t
      rw [hr, e] at h
      simp at h
    · refine ih _ _ h.2 ?_ j hlt (by omega)
      rw [hr, Nat.factorial_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/-- `good n m` checks that `m` is a valid modulus for the argument `n`. -/
def good (n m : ℕ) : Bool :=
  Nat.blt 1 m && Nat.blt m (2*n) && noHit m (factMod m n) (1 % m) 1 (n-1)

/-- The property demanded by `H1` for one argument `n`. -/
def Witnessed (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 < m ∧ m < 2*n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])

theorem good_sound (n m : ℕ) (h : good n m = true) : Witnessed n := by
  simp only [good, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨m, h1, h2, fun k k0 kn e => ?_⟩
  exact noHit_sound m _ (n-1) _ 1 h3 rfl k k0 (by omega) (by rw [factMod_eq]; exact e)

/-- `checkFrom n ms` checks that the `i`-th entry of `ms` is a valid modulus for `n + 2*i`. -/
def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: ms => good n m && checkFrom (n+2) ms

theorem checkFrom_sound : ∀ (ms : List ℕ) (n : ℕ), checkFrom n ms = true →
    ∀ i, i < ms.length → Witnessed (n + 2*i) := by
  intro ms
  induction ms with
  | nil => intro n _ i hi; simp at hi
  | cons m ms ih =>
    intro n h i hi
    simp only [checkFrom, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using good_sound n m h.1
    | succ i =>
      have := ih (n+2) h.2 i (by simpa using hi)
      rwa [show n + 2 + 2*i = n + 2*(i+1) by ring] at this

/-- Moduli for the even arguments 8, 10, ..., 134. -/
def table0 : List ℕ :=
  [13, 17, 13, 19, 17, 29, 23, 31, 41, 29, 37, 31, 37, 41, 37, 59, 41, 59, 67, 53, 53, 
  59, 53, 79, 59, 73, 67, 89, 71, 97, 71, 79, 73, 89, 101, 97, 83, 89, 101, 89, 89, 
  97, 103, 107, 97, 103, 101, 127, 109, 107, 131, 113, 113, 137, 131, 137, 139, 127, 
  137, 137, 163, 139, 157, 149]

/-- Kernel check of the moduli for the even arguments from 8 to 134. -/
def chunk0 : PLift (checkFrom 8 table0 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 136, 138, ..., 262. -/
def table1 : List ℕ :=
  [139, 167, 157, 163, 163, 167, 163, 151, 167, 179, 157, 163, 167, 173, 173, 167, 173, 
  179, 173, 181, 193, 193, 181, 193, 199, 191, 227, 223, 197, 211, 197, 223, 223, 211, 
  263, 263, 223, 211, 227, 223, 223, 233, 223, 223, 229, 251, 229, 233, 241, 251, 251, 
  251, 241, 251, 257, 257, 257, 263, 257, 257, 263, 263, 269, 269]

/-- Kernel check of the moduli for the even arguments from 136 to 262. -/
def chunk1 : PLift (checkFrom 136 table1 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 264, 266, ..., 390. -/
def table2 : List ℕ :=
  [271, 269, 281, 277, 277, 293, 281, 283, 281, 283, 307, 337, 313, 311, 307, 307, 307, 
  313, 313, 337, 331, 317, 359, 347, 313, 349, 347, 331, 349, 331, 331, 337, 337, 331, 
  367, 337, 337, 359, 347, 359, 379, 367, 349, 353, 353, 367, 383, 367, 373, 379, 373, 
  397, 373, 373, 373, 379, 409, 409, 389, 389, 389, 389, 401, 401]

/-- Kernel check of the moduli for the even arguments from 264 to 390. -/
def chunk2 : PLift (checkFrom 264 table2 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 392, 394, ..., 518. -/
def table3 : List ℕ :=
  [397, 397, 419, 401, 419, 419, 421, 457, 409, 419, 421, 449, 443, 431, 421, 433, 431, 
  431, 433, 443, 433, 439, 457, 439, 463, 449, 461, 457, 457, 457, 457, 499, 457, 467, 
  479, 479, 499, 491, 479, 491, 479, 479, 491, 499, 487, 487, 499, 487, 499, 509, 499, 
  521, 523, 509, 521, 521, 523, 563, 509, 521, 547, 547, 557, 521]

/-- Kernel check of the moduli for the even arguments from 392 to 518. -/
def chunk3 : PLift (checkFrom 392 table3 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 520, 522, ..., 646. -/
def table4 : List ℕ :=
  [541, 571, 557, 547, 541, 541, 547, 577, 563, 541, 541, 557, 577, 547, 569, 577, 569, 
  563, 577, 563, 569, 571, 571, 601, 593, 577, 593, 617, 593, 587, 587, 607, 587, 587, 
  593, 613, 599, 601, 601, 607, 607, 607, 613, 643, 613, 643, 641, 617, 617, 631, 659, 
  647, 641, 643, 647, 643, 641, 659, 641, 653, 643, 643, 647, 653]

/-- Kernel check of the moduli for the even arguments from 520 to 646. -/
def chunk4 : PLift (checkFrom 520 table4 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 648, 650, ..., 774. -/
def table5 : List ℕ :=
  [719, 659, 653, 673, 659, 659, 673, 673, 683, 673, 673, 673, 683, 677, 677, 701, 719, 
  727, 701, 691, 709, 751, 739, 709, 709, 719, 701, 719, 709, 719, 719, 733, 719, 727, 
  733, 739, 739, 727, 733, 733, 733, 761, 743, 743, 743, 751, 757, 761, 769, 787, 751, 
  751, 787, 761, 757, 761, 761, 787, 797, 773, 769, 773, 773, 787]

/-- Kernel check of the moduli for the even arguments from 648 to 774. -/
def chunk5 : PLift (checkFrom 648 table5 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 776, 778, ..., 902. -/
def table6 : List ℕ :=
  [829, 787, 797, 811, 797, 797, 823, 797, 797, 829, 809, 809, 821, 809, 811, 809, 821, 
  823, 823, 821, 823, 829, 821, 827, 827, 827, 853, 877, 839, 853, 853, 883, 853, 857, 
  853, 859, 863, 857, 859, 857, 887, 859, 883, 877, 881, 877, 877, 877, 881, 877, 877, 
  919, 883, 887, 911, 937, 907, 929, 907, 919, 919, 907, 919, 971]

/-- Kernel check of the moduli for the even arguments from 776 to 902. -/
def chunk6 : PLift (checkFrom 776 table6 = true) := ⟨by decide +kernel⟩

/-- Moduli for the even arguments 904, 906, ..., 1024. -/
def table7 : List ℕ :=
  [911, 911, 967, 911, 941, 937, 929, 929, 929, 941, 947, 953, 929, 967, 937, 953, 937, 
  953, 941, 947, 967, 983, 967, 953, 991, 967, 971, 977, 971, 967, 967, 977, 971, 971, 
  977, 1009, 977, 983, 991, 1031, 1009, 997, 1093, 997, 997, 997, 997, 1009, 1019, 
  1021, 1031, 1009, 1009, 1039, 1013, 1019, 1049, 1031, 1031, 1061, 1033]

/-- Kernel check of the moduli for the even arguments from 904 to 1024. -/
def chunk7 : PLift (checkFrom 904 table7 = true) := ⟨by decide +kernel⟩

/-- A checked table covers every even argument in its range. -/
theorem chunk_cover (n0 : ℕ) (ms : List ℕ) (h : checkFrom n0 ms = true) (h0 : Even n0) (n : ℕ)
    (he : Even n) (lo : n0 ≤ n) (hi : n < n0 + 2*ms.length) : Witnessed n := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h0
  have := checkFrom_sound ms n0 h ((n - n0)/2) (by omega)
  rwa [show n0 + 2*((n-n0)/2) = n by omega] at this

end OMA.A210642H1Table

open OMA.A210642H1Table in
theorem OMA.solution : OMA.R_oeis_a210642_R1_H1_R1.H1 := by
  intro n h7 h1024 he
  have lo : 8 ≤ n := by obtain ⟨a, ha⟩ := he; omega
  by_cases c0 : n < 136
  · exact chunk_cover 8 table0 chunk0.down ⟨4, rfl⟩ n he (by omega) (by rw [show table0.length = 64 from rfl]; omega)
  by_cases c1 : n < 264
  · exact chunk_cover 136 table1 chunk1.down ⟨68, rfl⟩ n he (by omega) (by rw [show table1.length = 64 from rfl]; omega)
  by_cases c2 : n < 392
  · exact chunk_cover 264 table2 chunk2.down ⟨132, rfl⟩ n he (by omega) (by rw [show table2.length = 64 from rfl]; omega)
  by_cases c3 : n < 520
  · exact chunk_cover 392 table3 chunk3.down ⟨196, rfl⟩ n he (by omega) (by rw [show table3.length = 64 from rfl]; omega)
  by_cases c4 : n < 648
  · exact chunk_cover 520 table4 chunk4.down ⟨260, rfl⟩ n he (by omega) (by rw [show table4.length = 64 from rfl]; omega)
  by_cases c5 : n < 776
  · exact chunk_cover 648 table5 chunk5.down ⟨324, rfl⟩ n he (by omega) (by rw [show table5.length = 64 from rfl]; omega)
  by_cases c6 : n < 904
  · exact chunk_cover 776 table6 chunk6.down ⟨388, rfl⟩ n he (by omega) (by rw [show table6.length = 64 from rfl]; omega)
  exact chunk_cover 904 table7 chunk7.down ⟨452, rfl⟩ n he (by omega) (by rw [show table7.length = 61 from rfl]; omega)
