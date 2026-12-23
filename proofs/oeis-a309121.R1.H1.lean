import OMAReductions.R_oeis_a309121_R1

-- Step oeis-a309121.R1.H1
-- Credit: @walterreade

namespace OeisA309121H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

private def isPrime22000 (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 151, q.Prime → q ∈ smallPrimes := by decide +kernel

private lemma isPrime22000_sound (n : ℕ) (hn : n ≤ 22000) (h : isPrime22000 n = true) : n.Prime := by
  simp only [isPrime22000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt151 : n.minFac < 151 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt151 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def witnesses : List ℕ :=
  [2, 5, 11, 13, 19, 29, 37, 43, 53, 67, 79, 89, 103, 127, 137, 151, 173, 191, 211, 229, 251, 277, 307, 331, 349, 379, 409, 433, 463, 499, 541, 563, 593, 631, 673, 701, 739, 787, 821, 859, 907, 947, 991, 1033, 1087, 1129, 1181, 1223, 1277, 1327, 1381, 1429, 1483, 1543, 1597, 1657, 1709, 1777, 1831, 1889, 1951, 2017, 2081, 2143, 2213, 2281, 2347, 2417, 2503, 2557, 2633, 2699, 2777, 2851, 2927, 3001, 3079, 3163, 3251, 3319, 3407, 3491, 3571, 3659, 3739, 3833, 3917, 4003, 4093, 4201, 4283, 4373, 4463, 4561, 4657, 4751, 4861, 4951, 5051, 5153, 5261, 5381, 5471, 5563, 5669, 5779, 5897, 6007, 6113, 6217, 6329, 6449, 6553, 6673, 6791, 6907, 7019, 7151, 7283, 7393, 7507, 7639, 7753, 7873, 8009, 8147, 8263, 8387, 8513, 8647, 8779, 8923, 9043, 9181, 9319, 9461, 9601, 9733, 9871, 10009, 10151, 10301, 10453, 10589, 10729, 10883, 11027, 11173, 11329, 11483, 11633, 11779, 11933, 12097, 12251, 12401, 12569, 12721, 12889, 13043, 13217, 13367, 13537, 13693, 13859, 14029, 14197, 14369, 14533, 14713, 14879, 15053, 15227, 15401, 15581, 15761, 15937, 16111, 16301, 16477, 16651, 16843, 17021, 17203, 17389, 17579, 17783, 17957, 18143, 18341, 18539, 18719, 18913, 19121, 19309, 19501, 19699, 19913, 20101, 20323]

private def checkAll : Bool :=
  (List.range 200).all (fun i =>
    let j := i + 1
    let p := witnesses.getD i 0
    p ≤ 22000 && isPrime22000 p && (j ^ 2 + 3 * j - 2) / 2 ≤ p && p ≤ j * (j + 5) / 2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA309121H1

theorem OMA.solution : OMA.R_oeis_a309121_R1.H1 := by
  intro j h1 h200
  have h := List.all_eq_true.mp OeisA309121H1.checkAll_ok (j - 1) (List.mem_range.mpr (by omega))
  have hjeq : j - 1 + 1 = j := by omega
  dsimp only at h
  rw [hjeq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hb, hisp⟩, hlo⟩, hhi⟩
  exact ⟨OeisA309121H1.witnesses.getD (j - 1) 0,
    OeisA309121H1.isPrime22000_sound _ hb hisp, hlo, hhi⟩
