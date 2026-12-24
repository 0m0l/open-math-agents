import OMAReductions.R_oeis_a388020_R1_H2_R1

namespace A388020SigmaBound

open Finset OMA.S_oeis_a388020

private theorem sigma_mul_prime_le {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    sigma (p * d) ≤ (p + 1) * sigma d := by
  let A := d.divisors
  let B := A.image (fun i => p * i)
  have hsub : (p * d).divisors ⊆ A ∪ B := by
    intro x hx
    have hdiv := (Nat.mem_divisors.mp hx).1
    by_cases hx' : p ∣ x
    · obtain ⟨z, rfl⟩ := hx'
      have hzd : z ∣ d := Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨z, Nat.mem_divisors.mpr ⟨hzd, hd.ne'⟩, rfl⟩))
    · have hcop := (hp.coprime_iff_not_dvd.mpr hx').symm
      exact mem_union.mpr (Or.inl (Nat.mem_divisors.mpr
        ⟨hcop.dvd_of_dvd_mul_left hdiv, hd.ne'⟩))
  have hsum : (∑ i ∈ A, i) = sigma d := rfl
  have hb : (∑ i ∈ B, i) = p * sigma d := by
    unfold B
    rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    rw [← mul_sum, hsum]
  calc
    sigma (p * d) ≤ ∑ i ∈ A ∪ B, i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (∑ i ∈ A, i) + ∑ i ∈ B, i := by
      rw [← sum_union_inter]
      exact Nat.le_add_right _ _
    _ = (p + 1) * sigma d := by rw [hsum, hb]; ring

theorem primitive_sigma_bound : OMA.R_oeis_a388020_R1_H2_R1.H1 := by
  intro m hm
  have hmpos : 0 < m := by
    obtain ⟨k, hk⟩ := hm.1
    omega
  have hm1 : m ≠ 1 := by
    intro he
    subst m
    norm_num [inA006038, sigma] at hm
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨d, rfl⟩ := hpd
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hmpos
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat hm.1 (show p ∣ p * d from ⟨d, rfl⟩)
    omega
  have hdlt : d < p * d := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos
  have hdmem : d ∈ (p * d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨p, Nat.mul_comm p d⟩, hdlt⟩
  have hdσ := hm.2.2 d hdmem
  have hlt : (p + 1) * (2 * d) < 3 * (p * d) := by
    have hcoeff : 2 * (p + 1) < 3 * p := by omega
    convert Nat.mul_lt_mul_of_pos_right hcoeff hdpos using 1 <;> ring
  exact ((sigma_mul_prime_le hp hdpos).trans (Nat.mul_le_mul_left _ hdσ)).trans_lt hlt

end A388020SigmaBound

theorem OMA.solution : OMA.R_oeis_a388020_R1_H2_R1.H1 := A388020SigmaBound.primitive_sigma_bound
