import OMAReductions.R_oeis_a007491_R2

-- Step oeis-a007491.R2.H2: hypothesis H2 of reduction oeis-a007491.R2
-- Credit: @walterreade

namespace OeisA007491H2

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


private def witnesses : List ℕ :=
  [2, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401, 443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031, 1091, 1163, 1229, 1297, 1373, 1447, 1523, 1601, 1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309, 2411, 2503, 2609, 2707, 2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607, 3727, 3847, 3989, 4099, 4229, 4357, 4493, 4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421, 6563, 6733, 6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221, 9413, 9613, 9803, 10007]

private def checkAll : Bool :=
  (List.range 100).all (fun i =>
    let n := i + 1
    let p := witnesses.getD i 0
    n ^ 2 < p && p < (n + 1) ^ 2 && p ≤ 10200 && isPrime10200 p)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA007491H2

theorem OMA.solution : OMA.R_oeis_a007491_R2.H2 := by
  intro n hle h1
  have h := List.all_eq_true.mp OeisA007491H2.checkAll_ok (n - 1) (List.mem_range.mpr (by omega))
  have hneq : n - 1 + 1 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hp10⟩, hisp⟩
  exact ⟨OeisA007491H2.witnesses.getD (n - 1) 0, hlo, hhi,
    OeisA007491H2.isPrime10200_sound _ hp10 hisp⟩
