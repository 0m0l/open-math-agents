import OMAReductions.R_oeis_a210642_R1_H1_R1

-- Step oeis-a210642.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a210642.R1.H1.R1
-- Credit: @walterreade

namespace OeisA210642R1H1R1H1

private def mTab : List ℕ := [0, 0, 0, 0, 13, 17, 13, 19, 17, 29, 23, 31, 41, 29, 37, 31, 37, 41, 37, 59, 41, 59, 67, 53, 53, 59, 53, 79, 59, 73, 67, 89, 71, 97, 71, 79, 73, 89, 101, 97, 83, 89, 101, 89, 89, 97, 103, 107, 97, 103, 101, 127, 109, 107, 131, 113, 113, 137, 131, 137, 139, 127, 137, 137, 163, 139, 157, 149, 139, 167, 157, 163, 163, 167, 163, 151, 167, 179, 157, 163, 167, 173, 173, 167, 173, 179, 173, 181, 193, 193, 181, 193, 199, 191, 227, 223, 197, 211, 197, 223, 223, 211, 263, 263, 223, 211, 227, 223, 223, 233, 223, 223, 229, 251, 229, 233, 241, 251, 251, 251, 241, 251, 257, 257, 257, 263, 257, 257, 263, 263, 269, 269, 271, 269, 281, 277, 277, 293, 281, 283, 281, 283, 307, 337, 313, 311, 307, 307, 307, 313, 313, 337, 331, 317, 359, 347, 313, 349, 347, 331, 349, 331, 331, 337, 337, 331, 367, 337, 337, 359, 347, 359, 379, 367, 349, 353, 353, 367, 383, 367, 373, 379, 373, 397, 373, 373, 373, 379, 409, 409, 389, 389, 389, 389, 401, 401, 397, 397, 419, 401, 419, 419, 421, 457, 409, 419, 421, 449, 443, 431, 421, 433, 431, 431, 433, 443, 433, 439, 457, 439, 463, 449, 461, 457, 457, 457, 457, 499, 457, 467, 479, 479, 499, 491, 479, 491, 479, 479, 491, 499, 487, 487, 499, 487, 499, 509, 499, 521, 523, 509, 521, 521, 523, 563, 509, 521, 547, 547, 557, 521, 541, 571, 557, 547, 541, 541, 547, 577, 563, 541, 541, 557, 577, 547, 569, 577, 569, 563, 577, 563, 569, 571, 571, 601, 593, 577, 593, 617, 593, 587, 587, 607, 587, 587, 593, 613, 599, 601, 601, 607, 607, 607, 613, 643, 613, 643, 641, 617, 617, 631, 659, 647, 641, 643, 647, 643, 641, 659, 641, 653, 643, 643, 647, 653, 719, 659, 653, 673, 659, 659, 673, 673, 683, 673, 673, 673, 683, 677, 677, 701, 719, 727, 701, 691, 709, 751, 739, 709, 709, 719, 701, 719, 709, 719, 719, 733, 719, 727, 733, 739, 739, 727, 733, 733, 733, 761, 743, 743, 743, 751, 757, 761, 769, 787, 751, 751, 787, 761, 757, 761, 761, 787, 797, 773, 769, 773, 773, 787, 829, 787, 797, 811, 797, 797, 823, 797, 797, 829, 809, 809, 821, 809, 811, 809, 821, 823, 823, 821, 823, 829, 821, 827, 827, 827, 853, 877, 839, 853, 853, 883, 853, 857, 853, 859, 863, 857, 859, 857, 887, 859, 883, 877, 881, 877, 877, 877, 881, 877, 877, 919, 883, 887, 911, 937, 907, 929, 907, 919, 919, 907, 919, 971, 911, 911, 967, 911, 941, 937, 929, 929, 929, 941, 947, 953, 929, 967, 937, 953, 937, 953, 941, 947, 967, 983, 967, 953, 991, 967, 971, 977, 971, 967, 967, 977, 971, 971, 977, 1009, 977, 983, 991, 1031, 1009, 997, 1093, 997, 997, 997, 997, 1009, 1019, 1021, 1031, 1009, 1009, 1039, 1013, 1019, 1049, 1031, 1031, 1061, 1033]

private def factMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => ((k + 1) * factMod m k) % m

private lemma factMod_eq (m : ℕ) : ∀ k, factMod m k = k.factorial % m
  | 0 => rfl
  | k + 1 => by
    rw [factMod, factMod_eq m k, Nat.factorial_succ, Nat.mul_mod_mod]

private def checkNoHit (m fn : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, cur, fuel + 1 =>
      let nxt := ((k + 1) * cur) % m
      (nxt != fn) && checkNoHit m fn (k + 1) nxt fuel

private lemma checkNoHit_spec (m fn : ℕ) :
    ∀ fuel k cur, cur = k.factorial % m → checkNoHit m fn k cur fuel = true →
      ∀ j, k < j → j ≤ k + fuel → j.factorial % m ≠ fn
  | 0, k, _, _, _, j, hj1, hj2 => by omega
  | fuel + 1, k, cur, hcur, h, j, hj1, hj2 => by
    simp only [checkNoHit, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hnxt : ((k + 1) * cur) % m = (k + 1).factorial % m := by
      rw [hcur, Nat.factorial_succ, Nat.mul_mod_mod]
    by_cases hj : j = k + 1
    · subst hj; rw [← hnxt]; exact h.1
    · exact checkNoHit_spec m fn fuel (k + 1) (((k + 1) * cur) % m) hnxt h.2 j (by omega) (by omega)

private def checkHalf (h : ℕ) : Bool :=
  if h < 4 then true else
  let n := 2 * h
  let m := mTab.getD h 0
  (1 < m) && (m < 2 * n) && checkNoHit m (factMod m n) 0 (1 % m) (n - 1)

private def checkSlice (lo len : ℕ) : Bool :=
  (List.range len).all fun i => checkHalf (lo + i)

private lemma c0 : checkSlice 0 110 = true := by decide +kernel
private lemma c1 : checkSlice 110 110 = true := by decide +kernel
private lemma c2 : checkSlice 220 110 = true := by decide +kernel
private lemma c3 : checkSlice 330 100 = true := by decide +kernel
private lemma c4 : checkSlice 430 83 = true := by decide +kernel

private lemma checkHalf_all (h : ℕ) (hle : h ≤ 512) : checkHalf h = true := by
  by_cases h0 : h < 110
  · have := List.all_eq_true.mp c0 h (List.mem_range.mpr h0); simpa using this
  · by_cases h1 : h < 220
    · have := List.all_eq_true.mp c1 (h - 110) (List.mem_range.mpr (by omega))
      rwa [show 110 + (h - 110) = h by omega] at this
    · by_cases h2 : h < 330
      · have := List.all_eq_true.mp c2 (h - 220) (List.mem_range.mpr (by omega))
        rwa [show 220 + (h - 220) = h by omega] at this
      · by_cases h3 : h < 430
        · have := List.all_eq_true.mp c3 (h - 330) (List.mem_range.mpr (by omega))
          rwa [show 330 + (h - 330) = h by omega] at this
        · have := List.all_eq_true.mp c4 (h - 430) (List.mem_range.mpr (by omega))
          rwa [show 430 + (h - 430) = h by omega] at this

end OeisA210642R1H1R1H1

theorem OMA.solution : OMA.R_oeis_a210642_R1_H1_R1.H1 := by
  intro n h7 hle heven
  rcases heven with ⟨h, rfl⟩
  have h1 := OeisA210642R1H1R1H1.checkHalf_all h (by omega)
  simp only [OeisA210642R1H1R1H1.checkHalf, show ¬ (h < 4) by omega, ite_false,
    Bool.and_eq_true, decide_eq_true_eq] at h1
  set m := OeisA210642R1H1R1H1.mTab.getD h 0
  have h2h : h + h = 2 * h := by omega
  rw [h2h]
  refine ⟨m, h1.1.1, h1.1.2, ?_⟩
  intro k hk0 hkn hmod
  have hneq := OeisA210642R1H1R1H1.checkNoHit_spec m
    (OeisA210642R1H1R1H1.factMod m (2 * h)) (2 * h - 1) 0 (1 % m) rfl h1.2 k hk0 (by omega)
  rw [OeisA210642R1H1R1H1.factMod_eq] at hneq
  exact hneq hmod
