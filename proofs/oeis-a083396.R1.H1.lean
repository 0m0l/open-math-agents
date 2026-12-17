import OMAReductions.R_oeis_a083396_R1

-- Step oeis-a083396.R1.H1: hypothesis H1 of reduction oeis-a083396.R1
-- Credit: @walterreade

open OMA.S_oeis_a083396

namespace OeisA083396H1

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


private def witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 2, 2, 3), (2, 3, 2, 5), (2, 2, 2, 5), (2, 3, 2, 7), (2, 2, 2, 7), (3, 3, 3, 7), (3, 7, 5, 7), (3, 3, 5, 5), (13, 13, 11, 17), (3, 5, 5, 7), (11, 11, 11, 13), (5, 5, 7, 7), (3, 3, 5, 7), (3, 7, 7, 7), (17, 17, 11, 29), (13, 17, 11, 23), (3, 5, 7, 7), (11, 23, 17, 17), (11, 19, 13, 19), (3, 3, 7, 7), (13, 19, 17, 17), (11, 13, 11, 17), (11, 23, 13, 23), (11, 11, 13, 13), (11, 31, 17, 23), (13, 13, 13, 17), (17, 19, 13, 29), (19, 23, 17, 29), (11, 29, 13, 29), (11, 17, 13, 19), (13, 23, 19, 19), (11, 59, 23, 31), (11, 11, 11, 17), (13, 17, 17, 17), (11, 23, 17, 19), (7, 7, 11, 11), (13, 29, 11, 41), (13, 19, 17, 19), (11, 13, 13, 17), (11, 19, 17, 17), (17, 23, 11, 43), (13, 13, 11, 23), (5, 7, 11, 11), (11, 11, 11, 19), (11, 19, 13, 23), (13, 23, 17, 23), (7, 7, 11, 13), (5, 5, 11, 11), (13, 17, 11, 29), (3, 7, 11, 11), (11, 17, 17, 17), (11, 13, 13, 19), (3, 5, 11, 11), (5, 7, 11, 13), (11, 13, 11, 23), (3, 3, 11, 11), (11, 19, 17, 19), (13, 29, 17, 29), (5, 5, 11, 13), (7, 7, 13, 13), (3, 7, 11, 13), (11, 23, 13, 29), (11, 11, 13, 19), (3, 5, 11, 13), (13, 13, 13, 23), (11, 11, 11, 23), (3, 3, 11, 13), (11, 17, 17, 19), (7, 7, 11, 17), (13, 17, 19, 19), (17, 23, 13, 41), (5, 5, 13, 13), (11, 13, 17, 17), (3, 7, 13, 13), (13, 13, 11, 29), (5, 7, 11, 17), (3, 5, 13, 13), (11, 13, 13, 23), (17, 19, 13, 37), (3, 3, 13, 13), (5, 5, 11, 17), (13, 41, 17, 41), (3, 7, 11, 17), (11, 11, 17, 17), (13, 17, 17, 23), (3, 5, 11, 17), (5, 7, 11, 19), (11, 13, 11, 29), (3, 3, 11, 17), (11, 13, 17, 19), (11, 19, 17, 23), (5, 5, 11, 19), (5, 7, 13, 17), (3, 7, 11, 19), (11, 17, 13, 29), (13, 13, 19, 19), (3, 5, 11, 19), (5, 5, 13, 17), (7, 7, 13, 19), (3, 3, 11, 19), (11, 11, 17, 19), (7, 7, 11, 23), (3, 5, 13, 17), (13, 13, 13, 29), (11, 29, 23, 23), (3, 3, 13, 17), (11, 29, 13, 41), (11, 17, 13, 31), (5, 7, 11, 23), (11, 11, 11, 31), (5, 5, 13, 19), (11, 43, 17, 41), (3, 7, 13, 19), (5, 5, 11, 23), (13, 17, 11, 41), (3, 5, 13, 19), (11, 13, 13, 29), (17, 19, 13, 43), (3, 3, 13, 19), (7, 7, 17, 17), (11, 19, 11, 41), (3, 3, 11, 23), (13, 19, 17, 29), (11, 13, 17, 23), (7, 7, 13, 23), (13, 17, 11, 43), (5, 7, 17, 17), (11, 11, 13, 29), (17, 23, 11, 59), (11, 13, 13, 31), (17, 17, 19, 29), (5, 5, 17, 17), (17, 19, 19, 31), (3, 7, 17, 17), (7, 7, 11, 29), (11, 19, 13, 37), (3, 5, 17, 17), (11, 23, 23, 23), (3, 7, 13, 23), (3, 3, 17, 17), (11, 11, 13, 31), (3, 5, 13, 23), (11, 11, 11, 37), (5, 7, 17, 19), (3, 3, 13, 23), (7, 7, 11, 31), (5, 5, 11, 29), (13, 17, 11, 47), (3, 7, 11, 29), (17, 17, 19, 31)]

private def checkAll : Bool :=
  (List.range 150).all (fun i =>
    let k := i + 1
    let w := witnesses.getD i (0, 0, 0, 0)
    let p1 := w.1
    let q1 := w.2.1
    let p2 := w.2.2.1
    let q2 := w.2.2.2
    p1 ≤ 10200 && q1 ≤ 10200 && p2 ≤ 10200 && q2 ≤ 10200 &&
    isPrime10200 p1 && isPrime10200 q1 && isPrime10200 p2 && isPrime10200 q2 &&
    (Nat.digits 10 p1).length == (Nat.digits 10 q1).length &&
    (Nat.digits 10 p2).length == (Nat.digits 10 q2).length &&
    p1 * q1 + 2 * k == p2 * q2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA083396H1

theorem OMA.solution : OMA.R_oeis_a083396_R1.H1 := by
  intro k hle h1
  have h := List.all_eq_true.mp OeisA083396H1.checkAll_ok (k - 1) (List.mem_range.mpr (by omega))
  have hkeq : k - 1 + 1 = k := by omega
  dsimp only at h
  rw [hkeq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hp1⟩, hq1⟩, hp2⟩, hq2⟩, hd1⟩, hd2⟩, heq⟩
  set w := OeisA083396H1.witnesses.getD (k - 1) (0, 0, 0, 0)
  refine ⟨w.1 * w.2.1,
    ⟨w.1, w.2.1, OeisA083396H1.isPrime10200_sound _ hb1 hp1, OeisA083396H1.isPrime10200_sound _ hb2 hq1, rfl, hd1⟩,
    ⟨w.2.2.1, w.2.2.2, OeisA083396H1.isPrime10200_sound _ hb3 hp2, OeisA083396H1.isPrime10200_sound _ hb4 hq2, heq, hd2⟩⟩
