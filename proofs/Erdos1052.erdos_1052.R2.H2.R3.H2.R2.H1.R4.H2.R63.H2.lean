import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R4.H2.R63.H2: in u * prod (1 + s) = D * prod s over a set S of
-- primes, a prime t dividing both 1 + p and 1 + r for distinct p, r in S divides D.

/-!
`(1 + p) * (1 + r)` divides the product of the `1 + s`, so `t * t` divides `D * ∏ s`. A product of distinct
primes is divisible by `t` only if `t` is one of them, and then exactly once: if `t ∈ S`, cancel one `t` and note
that `t` does not divide the product over `S.erase t`; if `t ∉ S`, `t` does not divide the product at all. In
both cases `t ∣ D`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R4_H2_R63.H2 := by
  intro D u S hS heq p hp r hr hrp t ht htp htr
  have h1 : (1 + p) * (1 + r) ∣ ∏ s ∈ S, (1 + s) := by
    have e := Finset.mul_prod_erase S (fun s => 1 + s) hp
    rw [← e]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun s => 1 + s) (Finset.mem_erase.mpr ⟨hrp, hr⟩))
  have h2 : t * t ∣ D * ∏ s ∈ S, s := by
    rw [← heq]
    exact Dvd.dvd.mul_left ((mul_dvd_mul htp htr).trans h1) u
  have key : ∀ T : Finset ℕ, (∀ s ∈ T, s.Prime) → t ∉ T → ¬ t ∣ ∏ s ∈ T, s := by
    intro T hT htT hd
    obtain ⟨s, hs, hts⟩ := (Prime.dvd_finsetProd_iff ht.prime _).mp hd
    have e := (Nat.prime_dvd_prime_iff_eq ht (hT s hs)).mp hts
    exact htT (by rw [e]; exact hs)
  by_cases htS : t ∈ S
  · have e := Finset.mul_prod_erase S (fun s => s) htS
    have h3 : t * t ∣ t * (D * ∏ s ∈ S.erase t, s) := by
      have e2 : t * (D * ∏ s ∈ S.erase t, s) = D * ∏ s ∈ S, s := by
        rw [← e]
        ring
      rw [e2]
      exact h2
    have h4 : t ∣ D * ∏ s ∈ S.erase t, s := (Nat.mul_dvd_mul_iff_left ht.pos).mp h3
    rcases (Nat.Prime.dvd_mul ht).mp h4 with h | h
    · exact h
    · exact absurd h (key _ (fun s hs => hS s (Finset.mem_of_mem_erase hs)) (Finset.notMem_erase t S))
  · rcases (Nat.Prime.dvd_mul ht).mp ((dvd_mul_right t t).trans h2) with h | h
    · exact h
    · exact absurd h (key S hS htS)
