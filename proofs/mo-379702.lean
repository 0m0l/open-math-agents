import OMAStatements.S_mo_379702
import Mathlib

namespace OMA.P379702
open NumberField

lemma cyclic_iff {G : Type*} [CommGroup G] [Finite G] :
    IsCyclic G ↔ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ g : G, g ^ (Nat.card G / p) ≠ 1 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  constructor
  · intro hc p hp hpd
    by_contra hall
    push Not at hall
    have he : Monoid.exponent G ∣ Nat.card G / p := Monoid.exponent_dvd_of_forall_pow_eq_one hall
    rw [IsCyclic.exponent_eq_card] at he
    have hlt : Nat.card G / p < Nat.card G := Nat.div_lt_self hpos hp.one_lt
    have hq : 0 < Nat.card G / p := Nat.div_pos (Nat.le_of_dvd hpos hpd) hp.pos
    exact absurd (Nat.le_of_dvd hq he) (not_le.mpr hlt)
  · intro h
    rw [IsCyclic.iff_exponent_eq_card]
    by_contra hne
    have hdvd : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
    obtain ⟨k, hk⟩ := hdvd
    have hepos : 0 < Monoid.exponent G := Monoid.exponent_pos_of_exists (Nat.card G) hpos
      (fun g => pow_card_eq_one')
    have hk1 : k ≠ 1 := by
      intro h1; rw [h1, mul_one] at hk; exact hne hk.symm
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk; omega
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨m, hm⟩ := hpk
    have hpd : p ∣ Nat.card G := ⟨Monoid.exponent G * m, by rw [hk, hm]; ring⟩
    obtain ⟨g, hg⟩ := h p hp hpd
    apply hg
    have : Nat.card G / p = Monoid.exponent G * m := by
      rw [hk, hm, show Monoid.exponent G * (p * m) = p * (Monoid.exponent G * m) by ring,
        Nat.mul_div_cancel_left _ hp.pos]
    rw [this, pow_mul, Monoid.pow_exponent_eq_one, one_pow]

end OMA.P379702

open scoped nonZeroDivisors in
open NumberField OMA.P379702 in
theorem OMA.solution : type_of% @OMA.S_mo_379702.main := by
  intro n _ K R h
  have hcard : Nat.card (ClassGroup R) = h := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [cyclic_iff, hcard]
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpd => ?_
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨I, hI, hnorm⟩ := NumberField.exists_ideal_in_class_of_norm_le g
    refine ⟨I, ?_, ?_⟩
    · simpa [OMA.S_mo_379702.bound] using hnorm
    · intro hprin
      apply hg
      rw [← hI, ← map_pow]
      have hmem : (I : Ideal R) ^ (h / p) ∈ (Ideal R)⁰ := (I ^ (h / p)).2
      have := (ClassGroup.mk0_eq_one_iff hmem).mpr hprin
      convert this using 2
      exact Subtype.ext (by simp)
  · rintro ⟨I, -, hI⟩
    refine ⟨ClassGroup.mk0 I, fun h1 => hI ?_⟩
    rw [← map_pow] at h1
    have hmem : (I : Ideal R) ^ (h / p) ∈ (Ideal R)⁰ := (I ^ (h / p)).2
    exact (ClassGroup.mk0_eq_one_iff hmem).mp (by convert h1 using 2; exact Subtype.ext (by simp))
