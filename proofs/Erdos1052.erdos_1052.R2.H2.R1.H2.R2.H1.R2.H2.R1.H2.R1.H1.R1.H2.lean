import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H1.R1
-- Credit: @gbkr

namespace Erdos1052Aux

theorem sq_dvd_prod : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ), p.Prime → p^2 ∣ ∏ q ∈ S, f q →
    (∃ q ∈ S, p^2 ∣ f q) ∨
    ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧ p ∣ f q ∧ p ∣ f r := by
  intro S f p hp
  induction S using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty, Nat.dvd_one] at h
    have := hp.one_lt
    nlinarith
  | insert a S ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    by_cases h1 : p ∣ f a
    · obtain ⟨c, hc⟩ := h1
      have h2 : p ∣ c * ∏ q ∈ S, f q := by
        have : p * p ∣ p * (c * ∏ q ∈ S, f q) := by
          rw [← sq, ← mul_assoc, ← hc]; exact h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
      rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · left
        exact ⟨a, Finset.mem_insert_self a S, by rw [hc, sq]; exact mul_dvd_mul_left p h3⟩
      · right
        obtain ⟨q, hq, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime h3
        refine ⟨a, Finset.mem_insert_self a S, q, Finset.mem_insert_of_mem hq, ?_, ⟨c, hc⟩, hpq⟩
        rintro rfl
        exact ha hq
    · have h2 : p ^ 2 ∣ ∏ q ∈ S, f q :=
        (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1)).dvd_of_dvd_mul_left h
      rcases ih h2 with ⟨q, hq, hq2⟩ | ⟨q, hq, r, hr, hne, h3, h4⟩
      · exact Or.inl ⟨q, Finset.mem_insert_of_mem hq, hq2⟩
      · exact Or.inr ⟨q, Finset.mem_insert_of_mem hq, r, Finset.mem_insert_of_mem hr, hne, h3, h4⟩

theorem sq_not_dvd_prod_primes (d : ℕ) (hd : d.Prime) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ¬ d ^ 2 ∣ ∏ p ∈ S, p := by
  intro h
  rcases sq_dvd_prod S (fun p => p) d hd h with ⟨q, hq, hq2⟩ | ⟨q, hq, r, hr, hne, h1, h2⟩
  · have hdq : d ∣ q := dvd_trans (dvd_pow_self d two_ne_zero) hq2
    have e := (Nat.prime_dvd_prime_iff_eq hd (hS q hq)).mp hdq
    subst e
    have h1 := Nat.le_of_dvd hd.pos hq2
    have h2 := hd.one_lt
    nlinarith
  · have e1 := (Nat.prime_dvd_prime_iff_eq hd (hS q hq)).mp h1
    have e2 := (Nat.prime_dvd_prime_iff_eq hd (hS r hr)).mp h2
    exact hne (e1.symm.trans e2)

theorem val_bound (d : ℕ) (hd : d.Prime) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N k : ℕ)
    (hN : N ≠ 0) (h : d ^ k ∣ N * ∏ p ∈ S, p) : k ≤ padicValNat d N + 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have h1 := (padicValNat_dvd_iff_le (mul_ne_zero hN hP)).mp h
  rw [padicValNat.mul hN hP] at h1
  have h2 : padicValNat d (∏ p ∈ S, p) ≤ 1 := by
    by_contra hc
    exact sq_not_dvd_prod_primes d hd S hS ((padicValNat_dvd_iff_le hP).mpr (by omega))
  omega

theorem pow_card_dvd (d : ℕ) (S T : Finset ℕ) (f : ℕ → ℕ) (hT : T ⊆ S) (hd : ∀ q ∈ T, d ∣ f q) :
    d ^ T.card ∣ ∏ p ∈ S, f p := by
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ hd

theorem odd_prime_not_dvd_two_mul_pow (d a : ℕ) (hd : d.Prime) (hd2 : d ≠ 2) : ¬ d ∣ 2 * 2 ^ a := by
  intro h
  rw [← pow_succ'] at h
  exact hd2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h))

end Erdos1052Aux

open Erdos1052Aux in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro q e a hq he S hS hdiv d hd hd2
  have : Fact d.Prime := ⟨hd⟩
  have key : ∀ T : Finset ℕ, T ⊆ S → (∀ r ∈ T, d ∣ r + 1) → T.card ≤ e + 1 := by
    intro T hT hTd
    have h2 : d ^ T.card ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p :=
      dvd_trans (pow_card_dvd d S T (fun p => 1 + p) hT (fun r hr => by rw [add_comm]; exact hTd r hr)) hdiv
    have hb := val_bound d hd S hS _ _ (by have := hq.pos; positivity) h2
    have hv : padicValNat d (2 * (2 ^ a * q ^ e)) ≤ e := by
      rw [← mul_assoc, padicValNat.mul (by positivity) (pow_ne_zero _ hq.ne_zero),
        padicValNat.eq_zero_of_not_dvd (odd_prime_not_dvd_two_mul_pow d a hd hd2), zero_add,
        padicValNat.pow q e]
      have hq1 : padicValNat d q ≤ 1 := by
        by_cases hdq : d ∣ q
        · have e := (Nat.prime_dvd_prime_iff_eq hd hq).mp hdq
          subst e
          rw [padicValNat_self]
        · rw [padicValNat.eq_zero_of_not_dvd hdq]; omega
      nlinarith
    omega
  exact key _ (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
