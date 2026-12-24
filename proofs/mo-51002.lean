import OMAStatements.S_mo_51002
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_51002

lemma iter_inv (R : Type) [CommRing R] (p : ℕ) (n : ℕ) :
    ∀ (x : tiltCarrier R p) (k : ℕ), ((tiltFrobInv R p)^[n] x).1 k = x.1 (k + n) := by
  induction n with
  | zero => intro x k; rfl
  | succ n ih =>
    intro x k
    rw [Function.iterate_succ_apply, ih]
    rfl

lemma coeff_frobU (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p) (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (frobU R p hp f) =
      if p ∣ m then PowerSeries.coeff (m / p) f else 0 := by
  simp [frobU, PowerSeries.coeff_mk]

lemma coeff_frobU_mul (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (p * n) (frobU R p hp f) = PowerSeries.coeff n f := by
  rw [coeff_frobU, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp]

lemma frobU_mul (R : Type) [CommRing R] (p : ℕ) (hp : 0 < p) (f g : PowerSeries R) :
    frobU R p hp (f * g) = frobU R p hp f * frobU R p hp g := by
  ext m
  by_cases hm : p ∣ m
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_frobU_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_of_injOn (fun q : ℕ × ℕ => (p * q.1, p * q.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h.1) (Nat.eq_of_mul_eq_mul_left hp h.2)
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      rw [← mul_add, h]
    · rintro ⟨a, b⟩ h hn
      replace h : a + b = p * k := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      by_cases ha : p ∣ a
      · exfalso
        have hb : p ∣ b := (Nat.dvd_add_right ha).1 (h ▸ dvd_mul_right p k)
        obtain ⟨c, rfl⟩ := ha
        obtain ⟨d, rfl⟩ := hb
        apply hn
        refine ⟨(c, d), ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
        rw [← mul_add] at h
        exact Nat.eq_of_mul_eq_mul_left hp h
      · simp only
        rw [coeff_frobU R p hp f a, if_neg ha, zero_mul]
    · rintro ⟨a, b⟩ _
      simp only
      rw [coeff_frobU_mul, coeff_frobU_mul]
  · rw [coeff_frobU, if_neg hm, PowerSeries.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ h
    replace h : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    simp only
    by_cases ha : p ∣ a
    · have hb : ¬ p ∣ b := fun hb => hm (h ▸ dvd_add ha hb)
      rw [coeff_frobU R p hp g b, if_neg hb, mul_zero]
    · rw [coeff_frobU R p hp f a, if_neg ha, zero_mul]

lemma sub_one_pow (R : Type) [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p]
    (x : R) (n : ℕ) : (x - 1) ^ (p ^ n) = x ^ (p ^ n) - 1 := by
  rw [sub_pow_char_pow, one_pow]

end OMA_Helpers

open OMA.S_mo_51002 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_51002.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ p
    have hl : Function.LeftInverse (tiltFrobInv R p) (tiltFrob R p) :=
      fun x => Subtype.ext (funext fun n => x.2 n)
    have hr : Function.RightInverse (tiltFrobInv R p) (tiltFrob R p) :=
      fun x => Subtype.ext (funext fun n => x.2 n)
    refine ⟨hl, hr, ⟨hl.injective, hr.surjective⟩, ?_, fun x n => x.2 n⟩
    intro x n
    rw [iter_inv, Nat.zero_add]
  · intro R _ p _ _
    refine ⟨fun x y => add_pow_char x y p, sub_one_pow R p, fun x n => ?_⟩
    rw [sub_one_pow, sub_eq_zero]
  · intro R _ p hp
    refine ⟨coeff_frobU_mul R p hp, ?_, ?_, frobU_mul R p hp, ?_, ?_⟩
    · intro f m hm
      rw [coeff_frobU, if_neg hm]
    · intro f g
      ext m
      rw [map_add, coeff_frobU, coeff_frobU, coeff_frobU]
      split_ifs <;> simp
    · ext m
      rw [coeff_frobU, PowerSeries.coeff_one, PowerSeries.coeff_one]
      by_cases hm : p ∣ m
      · obtain ⟨k, rfl⟩ := hm
        simp [hp.ne', Nat.mul_div_cancel_left k hp]
      · have : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
        simp [hm, this]
    · ext m
      rw [coeff_frobU, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      by_cases hm : p ∣ m
      · obtain ⟨k, rfl⟩ := hm
        simp [hp.ne', Nat.mul_div_cancel_left k hp]
      · have : m ≠ p := fun h => hm (h ▸ dvd_refl p)
        simp [hm, this]
  · intro R _ _ p hp ζ h0 hs
    have h1 : ∀ n : ℕ, ζ n ^ (p ^ n) = 1 := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [pow_succ', pow_mul, hs, ih]
    refine ⟨h1, fun n hn hne => ?_⟩
    have h2 : (ζ n ^ (p ^ (n - 1))) ^ p = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, h1]
    have h3 := geom_sum_mul (ζ n ^ (p ^ (n - 1))) p
    rw [h2, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
