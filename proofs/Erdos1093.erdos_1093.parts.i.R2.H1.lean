import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

/-! A smooth factor of a descending product is coprime to the binomial
coefficient when that coefficient has no small prime divisor. It therefore
divides the factorial, giving a uniform bound for each fixed `k`. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R2.H1 := by
  intro k
  refine (Set.finite_le_nat (k.factorial + k)).subset ?_
  rintro n ⟨hkn, hdef, hchoose⟩
  change n ≤ k.factorial + k
  rw [Erdos1093.deficiency, card_eq_one] at hdef
  obtain ⟨i, hi⟩ := hdef
  have himem : i ∈ (range k).filter (fun j => n - j ∈ Nat.smoothNumbers (k + 1)) := by
    rw [hi]
    exact mem_singleton_self i
  have hik := mem_range.mp (mem_filter.mp himem).1
  have hiSmooth := Nat.mem_smoothNumbers'.mp (mem_filter.mp himem).2
  have hcop : (n - i).Coprime (n.choose k) := by
    refine Nat.coprime_of_dvd' fun p hp hpi hpc => ?_
    have hpSmall := hiSmooth p hp hpi
    have hpLarge := hchoose p hp hpc
    omega
  have hdvd : n - i ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (mem_range.mpr hik)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdvd
  have hle : n - i ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos _) (hcop.dvd_of_dvd_mul_right hdvd)
  omega
