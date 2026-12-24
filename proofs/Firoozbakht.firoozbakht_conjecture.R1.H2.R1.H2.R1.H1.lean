import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R1
import Mathlib

namespace FirooAux

/-- A kernel-friendly primality test by trial division. -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || decide (n % d ≠ 0))

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt]
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hdvd => ?_⟩
    rcases h m hm with h1 | h1
    · interval_cases m
      · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h1
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases hm2 : m < 2
    · exact Or.inl hm2
    · refine Or.inr (fun hmod => ?_)
      have := h m hm (Nat.dvd_of_mod_eq_zero hmod)
      omega

lemma count_eq (n : ℕ) : Nat.count Nat.Prime n = Nat.count (fun k => isPrimeB k = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr (fun x _ => (isPrimeB_iff x).symm)

lemma nth50 : Nat.nth Nat.Prime 50 = 233 := by
  have hc : Nat.count Nat.Prime 233 = 50 := by
    rw [count_eq]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

lemma nth51 : Nat.nth Nat.Prime 51 = 239 := by
  have hc : Nat.count Nat.Prime 239 = 51 := by
    rw [count_eq]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

end FirooAux

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R1.H1
  intro n _ hn
  subst hn
  rw [show (50 : ℕ) + 1 = 51 from rfl, FirooAux.nth50, FirooAux.nth51]
  norm_num
