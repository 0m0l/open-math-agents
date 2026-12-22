import OMAReductions.R_oeis_a306513_R1

-- Step oeis-a306513.R1.H1
-- Credit: @walterreade

namespace OeisA306513H1

private def isPrime620 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13, 17, 19, 23].all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 29, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel

private lemma isPrime620_sound (n : ℕ) (hn : n ≤ 620) (h : isPrime620 n = true) : n.Prime := by
  simp only [isPrime620, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnp
  have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
  have hq_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt29 : n.minFac < 29 := by nlinarith
  rcases hall n.minFac (smallPrimes_cover _ hq_lt29 hq_prime) with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)


private def witnesses : List ℕ :=
  [3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3]

private def checkAll : Bool :=
  (List.range 298).all (fun i =>
    let n := i + 3
    let p := witnesses.getD i 0
    let q := 2 * n + 2 - p
    p < q && p ≤ 620 && q ≤ 620 && isPrime620 p && isPrime620 q)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA306513H1

theorem OMA.solution : OMA.R_oeis_a306513_R1.H1 := by
  intro n h1 h300
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨1, 2, by omega, by omega, by decide, by decide⟩
  by_cases hn2 : n = 2
  · subst hn2; exact ⟨3, 4, by omega, by omega, by decide, by decide⟩
  have h := List.all_eq_true.mp OeisA306513H1.checkAll_ok (n - 3) (List.mem_range.mpr (by omega))
  have hneq : n - 3 + 3 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hlt, hbp⟩, hbq⟩, hp⟩, hq⟩
  set p := OeisA306513H1.witnesses.getD (n - 3) 0
  set q := 2 * n + 2 - p
  have hp' : p.Prime := OeisA306513H1.isPrime620_sound p hbp hp
  have hq' : q.Prime := OeisA306513H1.isPrime620_sound q hbq hq
  refine ⟨p, q, hp'.pos, hq'.pos, (Nat.coprime_primes hp' hq').mpr (by omega), ?_⟩
  rw [Nat.totient_prime hp', Nat.totient_prime hq']
  have := hp'.two_le
  have := hq'.two_le
  omega
