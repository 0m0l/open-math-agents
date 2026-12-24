import OMAReductions.R_oeis_a364284_R1

-- Credit: @damred
namespace PrimeOffsets
open OMA.S_oeis_a364284

-- A common divisor test against b! rules out all divisors from 2 to b.
private def clearTo (x b : ℕ) : Bool :=
  x < (b+1)*(b+1) && x.gcd b.factorial == 1

private theorem clearTo_sound {x b : ℕ} (hx : 2 ≤ x) (h : clearTo x b) : x.Prime := by
  simp only [clearTo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨hx, ?_⟩
  intro m hm hs hd
  have hb := Nat.sqrt_lt.mpr h.1
  have dvd := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ b))
  rw [h.2, Nat.dvd_one] at dvd
  omega

private def primeTest (x : ℕ) : Bool :=
  if x < 12 then decide x.Prime
  else if x < 144 then clearTo x 11 else clearTo x 141

private theorem primeTest_sound {x : ℕ} (h : primeTest x) : x.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  split at h <;> exact clearTo_sound (by omega) h

private def good (n p : ℕ) : Bool :=
  p ≤ n && primeTest p && primeTest (n - (p * np n - 1)) &&
    primeTest (n + (p * np n - 1))

private theorem good_mem {n p : ℕ} (h : good n p) :
    p ∈ (Finset.range (n+1)).filter (fun t => t.Prime ∧ (n - (t * np n - 1)).Prime ∧
      (n + (t * np n - 1)).Prime) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1.1.1),
    primeTest_sound h.1.1.2, primeTest_sound h.1.2, primeTest_sound h.2⟩


-- Only a supply of candidates is needed. The check tests primality again
-- and demands two distinct successes, so neither the order nor the
-- completeness of this list enters the proof.
private def candidates : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103]

private def scan (n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | p :: ps, previous =>
    if good n p then
      if previous ≠ 0 && previous != p then true else scan n ps p
    else scan n ps previous

private theorem scan_sound (n : ℕ) (ps : List ℕ) (previous : ℕ)
    (hp : previous ≠ 0 → good n previous) (h : scan n ps previous) :
    1 < A261627 n := by
  induction ps generalizing previous with
  | nil => simp [scan] at h
  | cons p ps ih =>
    rw [scan] at h
    split at h
    · rename_i hg
      split at h
      · rename_i hn
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hn
        exact Finset.one_lt_card.mpr
          ⟨previous, good_mem (hp hn.1), p, good_mem hg, hn.2⟩
      · exact ih _ (fun _ => hg) h
    · exact ih _ hp h

-- Exhaust the defining filter for the listed inputs and the first six.
-- For every other input it suffices to find two witnesses.
private def check (n : ℕ) : Bool :=
  if n ≤ 142 ∧ (n ≤ 6 ∨ n ∈ known) then decide (A261627 n = 1 ↔ n ∈ known)
  else scan n candidates 0

private theorem check_sound {n : ℕ} (h : check n) : A261627 n = 1 ↔ n ∈ known := by
  unfold check at h
  split at h
  · exact of_decide_eq_true h
  · have hc := scan_sound n candidates 0 (by simp) h
    rename_i hn
    have he : n ∉ known := by
      intro he
      refine hn ⟨?_, .inr he⟩
      simp only [known, Finset.mem_insert, Finset.mem_singleton] at he
      omega
    exact iff_of_false (by omega) he

private def block (start : ℕ) := (List.range 100).all (fun i => check (start + i))

private theorem use_block {n start : ℕ} (h : block start) (lo : start ≤ n)
    (hi : n < start + 100) : check n := by
  have he := List.all_eq_true.mp h (n-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using he


-- Keep the kernel checks separate to bound memory use.
set_option maxHeartbeats 10000000 in
private theorem blocks (k : ℕ) (hk : k < 100) : block (100*k + 1) := by
  interval_cases k <;> decide +kernel

end PrimeOffsets

open PrimeOffsets

theorem OMA.solution : OMA.R_oeis_a364284_R1.H1 := by
  intro n lo hi
  apply check_sound
  exact use_block (blocks ((n-1)/100) (by omega)) (by omega) (by omega)
