import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q e : ℕ, Odd q → 3 ≤ q → 4 ≤ e → 4 ∣ e →
    ((1 + q ^ e) / 2).minFac % 8 = 1

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p % 8 = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q ∧
        ((1 + q ^ n.factorization q) / 2).minFac = p)).card ≤ D

def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 8 = 1 →
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q ∧
        p ∣ 1 + q ^ n.factorization q)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1.H2 := by
  rintro horder ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨D * M, fun n hn => ?_⟩
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / 2).minFac
  let T := n.primeFactors.filter (fun p => p % 8 = 1 ∧
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ 4 ∣ n.factorization q ∧ f q = p)
  set S := n.primeFactors.filter (fun q => q ≠ 2 ∧ q ≠ 5 ∧ 4 ≤ n.factorization q ∧
    4 ∣ n.factorization q ∧ 81 ≤ q ^ n.factorization q ∧
    (1 + q ^ n.factorization q) % 8 = 2 ∧ ¬ 3 ∣ 1 + q ^ n.factorization q ∧
    ¬ 5 ∣ 1 + q ^ n.factorization q)
  have hdvd {q : ℕ} (hq : q ∈ S) : f q ∣ 1 + q ^ n.factorization q := by
    obtain ⟨_, _, _, _, _, _, hmod, _⟩ := Finset.mem_filter.mp hq
    have heven : 2 ∣ 1 + q ^ n.factorization q := by omega
    exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd heven)
  have hmap : (S : Set ℕ).MapsTo f T := by
    intro q hq
    obtain ⟨hm, h2, h5, he, h4, _⟩ := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hm
    have h8 := horder q _ (hp.odd_of_ne_two h2) (by have := hp.two_le; omega) he h4
    have hlarge : 81 ≤ q ^ n.factorization q := (Finset.mem_filter.mp hq).2.2.2.2.2.1
    have hf : (f q).Prime := Nat.minFac_prime (by omega : (1 + q ^ n.factorization q) / 2 ≠ 1)
    have hprod := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hm
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hprod
    have hodd : ¬ f q ∣ 2 := by
      intro h
      have heq := (Nat.prime_dvd_prime_iff_eq hf Nat.prime_two).mp h
      change f q % 8 = 1 at h8
      omega
    have hfn := (hf.dvd_mul.mp ((hdvd hq).trans hprod)).resolve_left hodd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hf, hfn, hn.2.ne'⟩,
      h8, q, hm, h2, h5, h4, rfl⟩
  calc
    S.card = _ := Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _p ∈ T, M := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpn, hp8, _⟩ := Finset.mem_filter.mp hp
      refine le_trans ?_ (hM n hn p hpn hp8)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hq
      obtain ⟨hm, h2, h5, _, h4, _⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hm, h2, h5, h4, hdvd hs⟩
    _ = T.card * M := by simp
    _ ≤ D * M := Nat.mul_le_mul_right _ (hD n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1
