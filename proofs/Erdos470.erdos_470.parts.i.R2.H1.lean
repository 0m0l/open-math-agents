import OMAReductions.R_Erdos470_erdos_470_parts_i_R2
open Nat Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2.H1 := by
  intro m t E hm ht hmt hE hs hp hgap
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hmt
  simp only [ArithmeticFunction.sigma_one_apply] at h
  rw [hs, mul_assoc, sum_divisors_eq_sum_properDivisors_add_self] at h
  refine ⟨⟨?_, ?_⟩, hm.mul ht⟩
  · show m * t < ∑ d ∈ (m * t).properDivisors, d
    omega
  · rintro ⟨_, s, hsub, hss⟩
    have := sum_sdiff (f := fun d : ℕ => d) hsub
    have hc : ∑ d ∈ (m * t).properDivisors \ s, d = E := by omega
    apply hgap _ _ hc
    intro d hd
    have hdvd := (mem_properDivisors.1 (mem_sdiff.1 hd).1).1
    refine mem_divisors.2 ⟨?_, hm.pos.ne'⟩
    suffices co : Nat.Coprime d t from co.dvd_of_dvd_mul_right hdvd
    apply coprime_of_dvd
    intro p hpp hpd hpt
    have := hp p (mem_primeFactors.2 ⟨hpp, hpt, ht.pos.ne'⟩)
    have := le_of_dvd (pos_of_dvd_of_pos hdvd (mul_pos hm.pos ht.pos)) hpd
    have := single_le_sum (f := fun d : ℕ => d) (fun _ _ => zero_le _) hd
    omega
