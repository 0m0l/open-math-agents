import OMAReductions.R_oeis_a230140_R1

-- Step oeis-a230140.R1.H1: hypothesis H1 of reduction oeis-a230140.R1
-- Credit: @walterreade

open OMA.S_oeis_a230140

namespace OeisA230140H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrime10200 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 101, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime10200_sound (n : ℕ) (hn : n ≤ 10200) (h : isPrime10200 n = true) : n.Prime := by
  simp only [isPrime10200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt101 : n.minFac < 101 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt101 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private def inA230B (p : ℕ) : Bool :=
  p ≤ 10200 && p + 2 ≤ 10200 && 2 * p - 5 ≤ 10200 &&
  isPrime10200 p && isPrime10200 (p + 2) && isPrime10200 (2 * p - 5)

private lemma inA230B_sound (p : ℕ) (h : inA230B p = true) : InA230138 p := by
  simp only [inA230B, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hp1⟩, hp2⟩, hp3⟩
  exact ⟨isPrime10200_sound _ h1 hp1, isPrime10200_sound _ h2 hp2, isPrime10200_sound _ h3 hp3⟩

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 3), (1, 1, 5), (1, 2, 5), (1, 3, 5), (2, 3, 5), (1, 5, 5), (1, 1, 10), (1, 2, 10), (1, 1, 12), (1, 2, 12), (1, 3, 12), (2, 3, 12), (1, 5, 12), (1, 1, 17), (1, 2, 17), (1, 3, 17), (2, 3, 17), (1, 5, 17), (2, 5, 17), (1, 1, 23), (1, 2, 23), (1, 1, 25), (1, 2, 25), (1, 3, 25), (1, 12, 17), (1, 5, 25), (1, 1, 30), (1, 2, 30), (1, 3, 30), (1, 1, 33), (1, 2, 33), (1, 3, 33), (1, 12, 25), (1, 5, 33), (1, 1, 38), (1, 2, 38), (1, 3, 38), (1, 12, 30), (1, 5, 38), (2, 5, 38), (1, 12, 33), (1, 23, 23), (1, 17, 30), (1, 1, 47), (1, 2, 47), (1, 3, 47), (2, 3, 47), (1, 5, 47), (1, 1, 52), (1, 2, 52), (1, 3, 52), (1, 23, 33), (1, 5, 52), (1, 25, 33), (1, 12, 47), (1, 30, 30), (1, 23, 38), (1, 10, 52), (1, 25, 38), (1, 12, 52), (2, 12, 52), (1, 33, 33), (2, 33, 33), (1, 30, 38), (1, 17, 52), (1, 23, 47), (1, 33, 38), (1, 25, 47), (1, 1, 72), (1, 2, 72), (1, 3, 72), (1, 38, 38), (1, 5, 72), (2, 5, 72), (3, 5, 72), (1, 33, 47), (2, 33, 47), (1, 10, 72), (2, 10, 72), (1, 12, 72), (1, 33, 52), (2, 33, 52), (3, 33, 52), (5, 12, 72), (1, 17, 72), (1, 38, 52), (2, 38, 52), (3, 38, 52), (5, 17, 72), (1, 47, 47), (1, 23, 72), (2, 23, 72), (1, 25, 72), (2, 25, 72), (1, 47, 52), (2, 47, 52), (1, 1, 100), (1, 2, 100), (1, 3, 100), (1, 1, 103), (1, 2, 103), (1, 3, 103), (2, 3, 103), (1, 1, 107), (1, 2, 107), (1, 3, 107), (2, 3, 107), (1, 5, 107), (1, 10, 103), (2, 10, 103), (1, 12, 103), (2, 12, 103), (1, 10, 107), (2, 10, 107), (1, 12, 107), (1, 17, 103), (2, 17, 103), (3, 17, 103), (1, 23, 100), (1, 17, 107), (1, 25, 100), (1, 23, 103), (2, 23, 103), (1, 25, 103), (2, 25, 103), (1, 23, 107), (2, 23, 107), (1, 25, 107), (1, 30, 103), (2, 30, 103), (3, 30, 103), (1, 1, 135), (1, 2, 135), (1, 1, 137), (1, 2, 137), (1, 3, 137), (1, 38, 103), (1, 5, 137), (2, 5, 137), (1, 1, 143), (1, 2, 143), (1, 3, 143), (1, 10, 137), (1, 5, 143), (1, 12, 137), (1, 47, 103), (2, 47, 103), (1, 17, 135), (1, 10, 143), (1, 17, 137), (1, 12, 143), (2, 12, 143), (3, 12, 143), (1, 23, 135), (1, 52, 107), (1, 17, 143), (2, 17, 143), (1, 25, 137), (2, 25, 137), (3, 25, 137), (1, 30, 135), (1, 23, 143), (1, 30, 137), (1, 25, 143), (2, 25, 143), (1, 33, 137), (2, 33, 137), (1, 72, 100), (1, 30, 143), (2, 30, 143), (1, 38, 137), (1, 33, 143), (2, 33, 143), (3, 33, 143), (1, 72, 107), (2, 72, 107), (1, 38, 143), (1, 47, 135), (2, 47, 135), (1, 47, 137), (2, 47, 137), (3, 47, 137), (1, 52, 135), (2, 52, 135), (1, 52, 137), (1, 47, 143), (2, 47, 143), (3, 47, 143), (1, 1, 192), (1, 2, 192), (1, 3, 192), (2, 3, 192), (1, 5, 192), (2, 5, 192), (3, 5, 192)]

private def checkAll : Bool :=
  (List.range 198).all (fun i =>
    let n := i + 3
    let w := witnesses.getD i (0, 0, 0)
    0 < w.1 && w.1 ≤ w.2.1 && w.2.1 ≤ w.2.2 && w.1 + w.2.1 + w.2.2 == n &&
    inA230B (6 * w.1 - 1) && inA230B (6 * w.2.1 - 1) && inA230B (6 * w.2.2 - 1))

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA230140H1

theorem OMA.solution : OMA.R_oeis_a230140_R1.H1 := by
  intro n hle hgt
  have h := List.all_eq_true.mp OeisA230140H1.checkAll_ok (n - 3) (List.mem_range.mpr (by omega))
  have hneq : n - 3 + 3 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hx, hxy⟩, hyz⟩, hsum⟩, ha⟩, hb⟩, hc⟩
  set w := OeisA230140H1.witnesses.getD (n - 3) (0, 0, 0)
  exact ⟨w.1, w.2.1, w.2.2, hx, hxy, hyz, hsum,
    OeisA230140H1.inA230B_sound _ ha,
    OeisA230140H1.inA230B_sound _ hb,
    OeisA230140H1.inA230B_sound _ hc⟩
