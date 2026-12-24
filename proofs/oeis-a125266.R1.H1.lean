import OMAReductions.R_oeis_a125266_R1

-- Step oeis-a125266.R1.H1: hypothesis H1 of reduction oeis-a125266.R1
-- Credit: @PhantasticUniverse

namespace OeisA125266H1

open OMA.S_oeis_a125266

private lemma no_prime_between (k : ℕ) {q : ℕ} (hq : q.Prime)
    (hlo : Nat.nth Nat.Prime k < q) (hhi : q < Nat.nth Nat.Prime (k + 1)) : False := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have h1 : k < Nat.count Nat.Prime q := hmono.lt_iff_lt.mp (hq_eq.symm ▸ hlo)
  have h2 : Nat.count Nat.Prime q < k + 1 := hmono.lt_iff_lt.mp (hq_eq.symm ▸ hhi)
  omega

theorem gap_formula : OMA.R_oeis_a125266_R1.H1 := by
  intro n hn
  unfold a
  set p₁ := Nat.nth Nat.Prime (n - 2)
  set p₂ := Nat.nth Nat.Prime (n - 1)
  have hp₁ : p₁.Prime := Nat.prime_nth_prime (n - 2)
  have hp₂ : p₂.Prime := Nat.prime_nth_prime (n - 1)
  have hp₁₂ : p₁ < p₂ := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hset : (Finset.range (p₂ + 1)).filter (fun m => nextPrime m = p₂) = Finset.Ioc p₁ p₂ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hm_lt, hnp⟩
      refine ⟨?_, by omega⟩
      by_contra hle
      push_neg at hle
      have hle' : nextPrime m ≤ p₁ := Nat.sInf_le ⟨hp₁, hle⟩
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨by omega, ?_⟩
      apply le_antisymm
      · exact Nat.sInf_le ⟨hp₂, hhi⟩
      · have hne : ({p | p.Prime ∧ m ≤ p} : Set ℕ).Nonempty := ⟨p₂, hp₂, hhi⟩
        have hmem : nextPrime m ∈ {p | p.Prime ∧ m ≤ p} := Nat.sInf_mem hne
        have hm_le : m ≤ nextPrime m := hmem.2
        by_contra hlt
        have hlt' : nextPrime m < p₂ := Nat.lt_of_not_ge hlt
        have hsucc : n - 2 + 1 = n - 1 := by omega
        exact no_prime_between (n - 2) hmem.1 (by omega) (by simpa only [hsucc] using hlt')
  rw [hset, Nat.card_Ioc]

end OeisA125266H1

theorem OMA.solution : OMA.R_oeis_a125266_R1.H1 :=
  OeisA125266H1.gap_formula
