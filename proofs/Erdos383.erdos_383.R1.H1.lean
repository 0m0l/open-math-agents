import OMAReductions.R_Erdos383_erdos_383_R1
import Mathlib

open Finset

lemma key383 (p k : ℕ) (hp : p.Prime)
    (h : ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p) :
    Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p := by
  have hdvd : p ∣ ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) :=
    (dvd_pow_self p two_ne_zero : p ∣ p ^ 2).trans
      (Finset.dvd_prod_of_mem (fun i => p ^ 2 + i) (by simp : (0 : ℕ) ∈ Finset.Icc 0 k))
  have hpos : 0 < ∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i) :=
    Finset.prod_pos (fun i _ => by have := hp.pos; positivity)
  apply Nat.maxPrimeFac_eq_of_dvd_of_le _ p hpos hp hdvd
  have := Nat.prime_maxPrimeFac_of_one_lt _ (hp.one_lt.trans_le (Nat.le_of_dvd hpos hdvd))
  obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finset_prod_iff this.prime _).1 Nat.maxPrimeFac_dvd
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact Nat.le_of_dvd hp.pos (this.dvd_of_dvd_pow (by simpa using hqi))
  · exact h i (by simp only [Finset.mem_Icc] at hi ⊢; omega) _ this hqi

theorem OMA.solution : OMA.R_Erdos383_erdos_383_R1.H1 := by
  intro hyp k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.infinite_setOf_prime.mono fun p hp => ⟨hp, key383 p 0 hp (by simp)⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hNp, hp, hq⟩ := hyp k hk (N + 1)
    exact ⟨p, ⟨hp, key383 p k hp hq⟩, by omega⟩
