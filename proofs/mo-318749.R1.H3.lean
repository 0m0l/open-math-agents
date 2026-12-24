import OMAReductions.R_mo_318749_R1

open OMA.S_mo_318749 Finset
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_mo_318749_R1.H3 := by
  intro n hn ev hσ
  have two : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨ev,by omega⟩
  have self : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  let S := n.divisors.erase n
  have gap : (∑ d ∈ S, d.totient) < ∑ d ∈ S, d := by
    exact sum_lt_sum (fun d _ => Nat.totient_le d)
      ⟨2,mem_erase.mpr ⟨by omega,two⟩,Nat.totient_lt _ (by decide)⟩
  have tot : n.totient + (∑ d ∈ S, d.totient) = n :=
    (add_sum_erase _ Nat.totient self).trans (Nat.sum_totient n)
  have sig : n + (∑ d ∈ S, d) = σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact add_sum_erase _ (fun d => d) self
  unfold step
  exact ⟨by omega,Nat.dvd_sub (dvd_add (even_iff_two_dvd.mp (Nat.totient_even (by omega))) hσ) ev⟩