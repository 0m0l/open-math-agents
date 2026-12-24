import OMAReductions.R_oeis_a389860_R1_H1_R1

/-!
A positive totient fibre has an odd member whenever its value is not divisible
by sixteen. For the parent step it remains to find a second and a third
preimage only when sixteen divides the totient.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H1_R1_H1_R1

private lemma excludes_factor {a p t : ℕ} (hk : ¬ 16 ∣ (a * t).totient)
    (h : 16 ∣ (a * p).totient) : ¬ p ∣ t :=
  fun hp => hk (h.trans (Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left a hp)))

private lemma swap_coprime {a b t : ℕ} (hb : Odd b) (ht : Odd t)
    (hat : a.Coprime t) (hbt : b.Coprime t) (he : b.totient = a.totient) :
    ∃ x : ℕ, Odd x ∧ x.totient = (a * t).totient :=
  ⟨b * t, hb.mul ht, by rw [Nat.totient_mul hbt, Nat.totient_mul hat, he]⟩

private lemma phi_four {t : ℕ} (ht : Odd t) : (4 * t).totient = 2 * t.totient := by
  rw [Nat.totient_mul (ht.coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]

/-- After the factor 252 has contributed three factors of two to the totient,
any new odd prime in the cofactor would contribute a fourth. -/
private lemma excludes_at_252 {p t : ℕ} (hk : ¬ 16 ∣ (252 * t).totient)
    (hcp : Nat.Coprime 252 p) (hp : 2 < p) : ¬ p ∣ t := by
  apply excludes_factor hk
  rw [Nat.totient_mul hcp]
  exact Nat.mul_dvd_mul (by decide : 8 ∣ Nat.totient 252) (Nat.totient_even hp).two_dvd

private lemma odd_from_252 {t : ℕ} (ht : Odd t) (hk : ¬ 16 ∣ (252 * t).totient) :
    ∃ x : ℕ, Odd x ∧ x.totient = (252 * t).totient := by
  have htot : (252 * t).totient = 2 * (63 * t).totient := by
    rw [show 252 * t = 4 * (63 * t) by omega, phi_four ((by decide : Odd 63).mul ht)]
  -- Remove two copies of 3 and replace their contribution together with 4 by 19.
  by_cases h3 : 3 ∣ t
  · have p : Nat.Prime 19 := by decide
    have h19 := p.not_dvd_mul (by decide : ¬ 19 ∣ 7)
      (excludes_at_252 hk (by decide : Nat.Coprime 252 19) (by decide))
    have h3t : 3 ∣ 7 * t := dvd_mul_of_dvd_right h3 7
    refine ⟨19 * (7 * t), (by decide : Odd 19).mul ((by decide : Odd 7).mul ht), ?_⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd p h19, htot,
      show 63 * t = 3 * (3 * (7 * t)) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_right 3 (7 * t)),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3t]
    omega
  -- One copy each of 3 and 7 supplies the factor 21 for the replacement by 43.
  by_cases h7 : 7 ∣ t
  · have p : Nat.Prime 43 := by decide
    have h43 := p.not_dvd_mul (by decide : ¬ 43 ∣ 3)
      (excludes_at_252 hk (by decide : Nat.Coprime 252 43) (by decide))
    have h7t : 7 ∣ 3 * t := dvd_mul_of_dvd_right h7 3
    refine ⟨43 * (3 * t), (by decide : Odd 43).mul ((by decide : Odd 3).mul ht), ?_⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd p h43, htot,
      show 63 * t = 3 * (7 * (3 * t)) by omega,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by omega : 3 ∣ 7 * (3 * t)),
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) h7t]
    omega
  -- The cofactor is coprime to 252 and 73, whose totients both equal 72.
  have h73 := excludes_at_252 hk (by decide : Nat.Coprime 252 73) (by decide)
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have c7 := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7
  exact swap_coprime (by decide : Odd 73) ht
    (((ht.coprime_two_left.pow_left 2).mul_left (c3.pow_left 2)).mul_left c7)
    ((by decide : Nat.Prime 73).coprime_iff_not_dvd.mpr h73) (by decide)

private lemma odd_from_four {m : ℕ} (hm : Odd m) (hk : ¬ 16 ∣ (4 * m).totient) :
    ∃ x : ℕ, Odd x ∧ x.totient = (4 * m).totient := by
  by_cases h3 : 3 ∣ m
  · obtain ⟨u, rfl⟩ := h3
    have hu : Odd u := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hm; omega)
    by_cases hu3 : 3 ∣ u
    · by_cases hu7 : 7 ∣ u
      · obtain ⟨t, rfl⟩ := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd hu3 hu7
        rw [show 4 * (3 * (3 * 7 * t)) = 252 * t by omega] at hk ⊢
        exact odd_from_252 (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hu; omega)) hk
      · refine ⟨7 * u, (by decide : Odd 7).mul hu, ?_⟩
        rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) hu7,
          phi_four hm, Nat.totient_mul_of_prime_of_dvd Nat.prime_three hu3]
        omega
    · rw [show 4 * (3 * u) = 12 * u by omega] at hk ⊢
      have h5 := excludes_factor (p := 5) hk (by decide)
      exact swap_coprime (by decide : Odd 5) hu
        ((hu.coprime_two_left.pow_left 2).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr hu3))
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5) (by decide)
  · exact swap_coprime (by decide : Odd 3) hm (hm.coprime_two_left.pow_left 2)
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3) (by decide)

/-- Every totient value not divisible by sixteen is attained at an odd integer. -/
theorem odd_preimage_of_not_sixteen_dvd (n : ℕ) (hk : ¬ 16 ∣ n.totient) :
    ∃ x : ℕ, Odd x ∧ x.totient = n.totient := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    by_cases h2 : 2 ∣ m
    · obtain ⟨u, rfl⟩ := h2
      rw [show 4 * (2 * u) = 8 * u by omega] at hk ⊢
      by_cases hu : 2 ∣ u
      · obtain ⟨v, rfl⟩ := hu
        rw [show 8 * (2 * v) = 16 * v by omega] at hk ⊢
        have h2v := excludes_factor (p := 2) hk (by decide)
        have h3v := excludes_factor (p := 3) hk (by decide)
        have h5v := excludes_factor (p := 5) hk (by decide)
        have hv : Odd v := Nat.odd_iff.mpr (by omega)
        exact swap_coprime (by decide : Odd 15) hv (hv.coprime_two_left.pow_left 4)
          ((Nat.prime_three.coprime_iff_not_dvd.mpr h3v).mul_left
            ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5v)) (by decide)
      · have ho : Odd u := Nat.odd_iff.mpr (by omega)
        have h5 := excludes_factor (p := 5) hk (by decide)
        exact swap_coprime (by decide : Odd 5) ho (ho.coprime_two_left.pow_left 3)
          ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5) (by decide)
    · exact odd_from_four (Nat.odd_iff.mpr (by omega)) hk
  · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : Odd m := Nat.odd_iff.mpr (by omega)
      exact ⟨m, hm, (Nat.totient_two_mul_of_odd hm).symm⟩
    · exact ⟨2 * m + 1, ⟨m, rfl⟩, rfl⟩

/-- Find a second preimage for a multiple of four at the remaining values. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → 4 ∣ a → 16 ∣ a.totient →
  ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ a ≠ b

/-- Find a third preimage given two distinct multiples of four. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 4 ∣ a → 4 ∣ b →
  16 ∣ a.totient → b.totient = a.totient → a ≠ b →
  ∃ c : ℕ, 0 < c ∧ c.totient = a.totient ∧ a ≠ c ∧ b ≠ c

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H1_R1.H1 := by
  intro second third k _ s hs hne hall
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ha_pos, hak⟩ := (hs a).mp ha
  have h16 : 16 ∣ a.totient := by
    by_contra h
    obtain ⟨x, hx, he⟩ := odd_preimage_of_not_sixteen_dvd a h
    have h4 := hall x ((hs x).mpr ⟨hx.pos, he.trans hak⟩)
    have := Nat.odd_iff.mp hx
    omega
  obtain ⟨b, hb_pos, hba, hab⟩ := second a ha_pos (hall a ha) h16
  have hb := (hs b).mpr ⟨hb_pos, hba.trans hak⟩
  obtain ⟨c, hc_pos, hca, hac, hbc⟩ :=
    third a b ha_pos hb_pos (hall a ha) (hall b hb) h16 hba hab
  exact Finset.two_lt_card_iff.mpr
    ⟨a, b, c, ha, hb, (hs c).mpr ⟨hc_pos, hca.trans hak⟩, hab, hac, hbc⟩

end OMA.R_oeis_a389860_R1_H1_R1_H1_R1
