import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1
import Mathlib

/-! The extra hypotheses follow from the others. A nontrivial `2`-group has nontrivial centre, so
`|G|` has an odd prime factor `p`; with `2 ∣ |G|` this gives `2p ∣ |G|`, so `|G| ≥ 6`. A
nonidentity element lies outside the trivial centre, giving a noncommuting pair. Rationality with
`n = |G| - 1` (coprime to `|G|`) gives `x ~ x^(|G|-1) = x⁻¹`. -/

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  intro h G _ _ _ hD hR hZ hE
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    by_contra hno
    push_neg at hno
    have h2 : Nat.card G = 2 ^ (Nat.card G).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hpos.ne'
      intro d hd hdd
      rcases hd.eq_two_or_odd' with h2 | h2
      · exact h2
      · exact absurd hdd (hno d hd h2)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 G := IsPGroup.of_card h2
    have hnt := IsPGroup.center_nontrivial hP
    rw [hZ] at hnt
    obtain ⟨a, b, hab⟩ := hnt
    apply hab
    apply Subtype.ext
    rw [(Subgroup.mem_bot).mp a.2, (Subgroup.mem_bot).mp b.2]
  have h6 : 6 ≤ Nat.card G := by
    obtain ⟨p, hp, hpo, hpd⟩ := hodd
    have h2d : 2 ∣ Nat.card G := even_iff_two_dvd.mp hE
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr
      (fun e => by rw [← e] at hpo; exact (Nat.not_even_iff_odd.mpr hpo) even_two)
    have h2p := hcop.mul_dvd_of_dvd_of_dvd h2d hpd
    have := Nat.le_of_dvd hpos h2p
    have := hp.two_le
    have : p ≠ 2 := fun e => by rw [e] at hpo; exact (Nat.not_even_iff_odd.mpr hpo) even_two
    omega
  have hnc : ∃ g h : G, g * h ≠ h * g := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hgz : g ∉ Subgroup.center G := by
      rw [hZ, Subgroup.mem_bot]; exact hg
    rw [Subgroup.mem_center_iff] at hgz
    push_neg at hgz
    obtain ⟨k, hk⟩ := hgz
    exact ⟨k, g, hk⟩
  have hinv : ∀ x : G, IsConj x x⁻¹ := by
    intro x
    have hc : (Nat.card G).Coprime (Nat.card G - 1) :=
      (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _)
    have hx := hR x (Nat.card G - 1) hc
    have e : x ^ (Nat.card G - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_card_eq_one']
    rwa [e] at hx
  exact h G hD hR hZ hE h6 hodd hnc hinv
