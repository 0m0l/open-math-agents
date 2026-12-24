import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2_H2_R1.H1 := by
  intro b u T hu hp bal
  let F := u.primeFactors.filter (fun p => ¬ p ∣ 5 * b)
  have sub : F ⊆ T := by
    intro p pf
    obtain ⟨mem, out⟩ := mem_filter.mp pf
    obtain ⟨pr, du, _⟩ := Nat.mem_primeFactors.mp mem
    have div := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right du 4) (∏ p ∈ T, (1+p))
    rw [bal] at div
    obtain ⟨q, hq, dq⟩ := (pr.prime.dvd_finsetProd_iff _).mp ((pr.dvd_mul.mp div).resolve_left out)
    exact (Nat.prime_dvd_prime_iff_eq pr (hp q hq).1).mp dq ▸ hq
  have rest : ∀ p ∈ T \ F, ¬ p ∣ u := by
    intro p hr du
    obtain ⟨pt, nf⟩ := mem_sdiff.mp hr
    exact nf (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hp p pt).1, du, hu.ne'⟩, (hp p pt).2⟩)
  have dv : (∏ p ∈ F, p) ∣ u :=
    (prod_dvd_prod_of_subset _ _ (fun n => n) (filter_subset _ u.primeFactors)).trans
      (Nat.prod_primeFactors_dvd u)
  obtain ⟨d, fac⟩ := dv
  rw [mul_comm] at fac
  have reduced : 4 * d * (∏ p ∈ F, (1+p)) * (∏ p ∈ T \ F, (1+p)) =
      5 * b * ∏ p ∈ T \ F, p := by
    have pos : 0 < ∏ p ∈ F, p := prod_pos fun p pf => (hp p (sub pf)).1.pos
    apply Nat.eq_of_mul_eq_mul_right pos
    calc
      _ = 4 * (d * ∏ p ∈ F, p) *
          ((∏ p ∈ T \ F, (1+p)) * ∏ p ∈ F, (1+p)) := by ring
      _ = 4 * u * (∏ p ∈ T, (1+p)) := by rw [← fac, prod_sdiff sub]
      _ = _ := by rw [bal, mul_assoc (5*b), prod_sdiff sub]
  refine ⟨sub, d, ?_, fac, rest, reduced⟩
  have cop : d.Coprime (∏ p ∈ T \ F, p) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hr => ?_
    apply Nat.Coprime.symm
    apply (hp p (mem_sdiff.mp hr).1).1.coprime_iff_not_dvd.mpr
    intro dp
    apply rest p hr
    rw [fac]
    exact dvd_mul_of_dvd_left dp _
  apply cop.dvd_of_dvd_mul_right
  rw [← reduced]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left d 4) _) _
