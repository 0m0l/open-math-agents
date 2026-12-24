import OMAReductions.R_Erdos288_erdos_288_R6

namespace OMA.R_Erdos288_erdos_288_R6_H2_R2

open Finset Erdos288.NL5

-- A weak dyadic Chebyshev estimate, implied by the prime number theorem.
def H1 : Prop :=
  ∃ B : ℕ, ∀ b : ℕ, B < b →
    2 ^ (b / 4) ≤ ∏ p ∈ (Icc (b / 2 + 1) b).filter Nat.Prime, p

-- Can a short run of b-smooth numbers of large product meet every
-- residue class -p modulo p² for the primes in the top half?
def H2 : Prop :=
  ∃ K B : ℕ, ∀ b c d : ℕ, B < b → b < c → c < d → K * (d - c + 1) < b →
    (∀ y ∈ Icc c d, ∀ q : ℕ, q.Prime → q ∣ y → q ≤ b) →
    2 ^ (b / 4) ≤ (∏ y ∈ Icc c d, y) →
    ∃ p ∈ (Icc (b / 2 + 1) b).filter Nat.Prime, ∀ y ∈ Icc c d, ¬ p ^ 2 ∣ p + y

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R6.H2 := by
  rintro ⟨A, hA⟩ ⟨K, B, hB⟩
  refine ⟨K + 2, A + B, ?_⟩
  intro a b c d N ha hab hbc hcd hlen hs
  by_contra! hb
  rw [Nat.add_mul] at hlen
  have smooth : ∀ y ∈ Icc c d, ∀ q : ℕ, q.Prime → q ∣ y → q ≤ b := by
    intro y hy q hq hqy
    by_contra! hbig
    obtain ⟨x, hx, hqx, _⟩ := matching (a := a) (b := b) (c := c) (d := d)
      ⟨ha, by omega, hbc, hcd.le, hs⟩ hq hy hqy
      (fun z hz hqz => uniq_of_short hz hy (by omega) hqz hqy)
      (fun _ hu _ hv hqu hqv => uniq_of_short hu hv (by omega) hqu hqv)
    rw [mem_Icc] at hx
    have := Nat.le_of_dvd (by omega : 0 < x) hqx
    omega
  have cover : ∀ p ∈ (Icc (b / 2 + 1) b).filter Nat.Prime,
      ∃ y ∈ Icc c d, p ∣ y ∧ p ^ 2 ∣ p + y := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
    rw [mem_Icc] at hpI
    have hpa : p ∈ Icc a b := mem_Icc.mpr ⟨by omega, hpI.2⟩
    have unique : ∀ x ∈ Icc a b, p ∣ x → x = p := by
      intro x hx hd
      rw [mem_Icc] at hx
      have hpx := Nat.le_of_dvd (by omega : 0 < x) hd
      have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd (dvd_refl p)) (by omega)
      omega
    have hit : ∃ y ∈ Icc c d, p ∣ y := by
      by_contra! hmiss
      have hl := PI_sum hpr ((Icc a b).erase p) (by
        intro x hx hd
        exact (ne_of_mem_erase hx) (unique x (mem_of_mem_erase hx) hd))
      have hr := PI_sum hpr (Icc c d) hmiss
      have hi := PI_sub hpr (PI_nat hpr N) (PI_add hpr hl hr)
      rw [H_split hpa, add_assoc] at hs
      rw [← eq_sub_of_add_eq hs, Rat.inv_natCast_den] at hi
      simp [hpr.ne_zero] at hi
    obtain ⟨y, hy, hd⟩ := hit
    obtain ⟨x, hx, hpx, hsq⟩ := matching (a := a) (b := b) (c := c) (d := d)
      ⟨ha, by omega, hbc, hcd.le, hs⟩ hpr hy hd
      (fun z hz hz' => uniq_of_short hz hy (by omega) hz' hd)
      (fun u hu v hv du dv => (unique u hu du).trans (unique v hv dv).symm)
    rw [unique x hx hpx] at hsq
    exact ⟨y, hy, hd, hsq⟩
  let M := ∏ y ∈ Icc c d, y
  have hm : 0 < M := Finset.prod_pos fun y hy => by
    rw [mem_Icc] at hy
    omega
  have hsub : (Icc (b / 2 + 1) b).filter Nat.Prime ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨y, hy, hd, _⟩ := cover p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,
      hd.trans (Finset.dvd_prod_of_mem (fun z => z) hy), hm.ne'⟩
  have hsize : 2 ^ (b / 4) ≤ M := by
    apply le_trans (hA b (by omega))
    apply Nat.le_of_dvd hm
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hsub).trans
      (Nat.prod_primeFactors_dvd M)
  obtain ⟨p, hp, hmiss⟩ := hB b c d (by omega) hbc hcd (by omega) smooth hsize
  obtain ⟨y, hy, _, hsq⟩ := cover p hp
  exact hmiss y hy hsq

end OMA.R_Erdos288_erdos_288_R6_H2_R2
