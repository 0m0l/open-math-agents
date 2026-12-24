import OMAReductions.R_oeis_a188342_R1

open Finset Nat ArithmeticFunction

private theorem facts (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p ∧ Odd p) :
    Squarefree (∏ p ∈ S, p) ∧ Odd (∏ p ∈ S, p) ∧
    sigma 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hs : ∀ q ∈ s, Nat.Prime q ∧ Odd q := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨hp,odd⟩ := h p (mem_insert_self _ _)
    obtain ⟨sq,od,eq⟩ := ih hs
    have cop : p.Coprime (∏ q ∈ s, q) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      apply hps
      rw [← Nat.primeFactors_prod (s:=s) (fun q hq => (hs q hq).1)]
      exact Nat.mem_primeFactors.mpr ⟨hp,hd,sq.ne_zero⟩
    rw [prod_insert hps,prod_insert hps,Nat.squarefree_mul cop,
      isMultiplicative_sigma.map_mul_of_coprime cop,eq]
    refine ⟨⟨hp.prime.squarefree,sq⟩,odd.mul od,?_⟩
    have e : sigma 1 p = p+1 := by
      rw [sigma_one_apply,hp.divisors]
      simp [hp.ne_one.symm,add_comm]
    rw [e]

theorem OMA.solution : OMA.R_oeis_a188342_R1.H1 := by
  intro S h
  obtain ⟨sq,od,eq⟩ := facts S h
  refine ⟨sq,od,?_⟩
  rw [Nat.abundant_iff_sum_divisors,← sigma_one_apply,eq]
