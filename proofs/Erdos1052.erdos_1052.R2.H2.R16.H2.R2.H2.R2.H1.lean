import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R16.H2.R2.H2.R2.H1. The counting lemma support_card is copied
-- from the merged reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R2, reused with credit. This file adds
-- the two adapters: (1) a prime r of P divides p + 1 for at most one p of P, because otherwise
-- r * r divides the product of the q + 1, hence 2^b * 3^c * (product of P), and r is coprime to
-- 2 and 3 while P has distinct primes; (2) reversing a chain i => f (n - i) turns the chain
-- condition f (i+1) ∣ f i + 1 of this leaf into the condition f i ∣ f (i+1) + 1 of support_card.

namespace OMA.E1052SupportCardPort

lemma support_card {P : Finset ℕ} {L : ℕ} (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (unique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (length_bound : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f i ∣ f (i+1) + 1) → n ≤ L) :
    P.card ≤ (P.filter fun q => ∀ r ∈ P, ¬r ∣ q+1).card * (L+1) := by
  classical
  let R := P.filter fun q => ∀ r ∈ P, ¬ r ∣ q+1
  let step := fun r : ℕ => if h : ∃ q ∈ P, r ∣ q+1 then h.choose else r
  have stays {r} (hr : r ∈ P) : step r ∈ P := by
    dsimp only [step]
    split_ifs with h
    · exact h.choose_spec.1
    · exact hr
  have step_eq {r q} (hr : r ∈ P) (hq : q ∈ P) (d : r ∣ q+1) : step r = q := by
    have h : ∃ p ∈ P, r ∣ p+1 := ⟨q,hq,d⟩
    exact (dif_pos h).trans (unique r hr _ h.choose_spec.1 q hq h.choose_spec.2 d)
  have reach (q : ℕ) (hq : q ∈ P) : ∃ r ∈ R, ∃ n : ℕ, step^[n] r = q ∧
      ∀ i < n, step^[i] r ∣ step^[i+1] r + 1 := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases root : ∀ r ∈ P, ¬r ∣ q+1
      · exact ⟨q, Finset.mem_filter.mpr ⟨hq,root⟩, 0, rfl, by simp⟩
      push Not at root
      obtain ⟨p, hP, d⟩ := root
      have lt : p < q := by
        obtain ⟨j,hj⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
        have div : p ∣ 2*(j+1) := by
          convert d using 1
          omega
        have small := (hp p hP).1.dvd_mul.mp div
        have ne : ¬p ∣ 2 := fun u => (hp p hP).2 ((Nat.prime_dvd_prime_iff_eq (hp p hP).1 Nat.prime_two).mp u)
        have bound := Nat.le_of_dvd (Nat.succ_pos j) (small.resolve_left ne)
        have := (hp q hq).1.two_le
        omega
      obtain ⟨r,hr,n,last,edges⟩ := ih p lt hP
      have last' : step^[n+1] r = q := by rw [Function.iterate_succ_apply',last,step_eq hP hq d]
      refine ⟨r,hr,n+1,last',?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact edges i hi
      · simpa only [last,last'] using d
  let path := fun r : ℕ => (Finset.range (L+1)).image fun i => step^[i] r
  have cover : P ⊆ R.biUnion path := by
    intro q hq
    obtain ⟨r,hr,n,eq,edges⟩ := reach q hq
    have inside (i : ℕ) : step^[i] r ∈ P := by
      induction i with
      | zero => exact (Finset.mem_filter.mp hr).1
      | succ i ih => rw [Function.iterate_succ_apply']; exact stays ih
    have hn := length_bound n (fun i => step^[i] r) (fun i _ => inside i) edges
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),eq⟩⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul R path (L+1)
    (fun r _ => Finset.card_image_le.trans (Finset.card_range _).le))

theorem no_sq_dvd {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) {r : ℕ} (hr : r ∈ P) :
    ¬ r * r ∣ ∏ x ∈ P, x := by
  intro h
  rw [← Finset.mul_prod_erase P (fun x => x) hr] at h
  have h' : r ∣ ∏ x ∈ P.erase r, x := Nat.dvd_of_mul_dvd_mul_left (hp r hr).pos h
  obtain ⟨x, hx, hrx⟩ := ((hp r hr).prime.dvd_finset_prod_iff (fun x => x)).mp h'
  have hxP := Finset.mem_of_mem_erase hx
  have heq := (Nat.prime_dvd_prime_iff_eq (hp r hr) (hp x hxP)).mp hrx
  exact (Finset.ne_of_mem_erase hx) heq.symm

end OMA.E1052SupportCardPort

open OMA.E1052SupportCardPort in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2.H1 := by
  show ∀ (P : Finset ℕ) (b c L : ℕ), (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    (∏ q ∈ P, (q+1)) ∣ 2^b * 3^c * (∏ q ∈ P, q) →
    (∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f (i+1) ∣ f i + 1) → n ≤ L) →
    P.card ≤ (P.filter fun q => ∀ r ∈ P, ¬ r ∣ q + 1).card * (L+1)
  intro P b c L hp hdiv hlen
  classical
  refine support_card (fun q hq => ⟨(hp q hq).1, (hp q hq).2.1⟩) ?_ ?_
  · intro r hr p hpP q hqP hrp hrq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpP
      · rw [Finset.mem_singleton.mp hx]
        exact hqP
    have hpq : (p + 1) * (q + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have h := Finset.prod_dvd_prod_of_subset {p, q} P (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at h
    have hrr : r * r ∣ 2 ^ b * 3 ^ c * ∏ x ∈ P, x := ((mul_dvd_mul hrp hrq).trans hpq).trans hdiv
    have c2 : Nat.Coprime r 2 := (Nat.coprime_primes (hp r hr).1 Nat.prime_two).mpr (hp r hr).2.1
    have c3 : Nat.Coprime r 3 := (Nat.coprime_primes (hp r hr).1 Nat.prime_three).mpr (hp r hr).2.2
    have cr : Nat.Coprime r (2 ^ b * 3 ^ c) := Nat.Coprime.mul_right (c2.pow_right b) (c3.pow_right c)
    have crr : Nat.Coprime (r * r) (2 ^ b * 3 ^ c) := Nat.Coprime.mul cr cr
    exact no_sq_dvd (fun q hq => (hp q hq).1) hr (crr.dvd_of_dvd_mul_left hrr)
  · intro n f hmem hstep
    apply hlen n (fun i => f (n - i))
    · intro i hi
      exact hmem (n - i) (by omega)
    · intro i hi
      have h := hstep (n - (i + 1)) (by omega)
      have e : n - (i + 1) + 1 = n - i := by omega
      rw [e] at h
      exact h
