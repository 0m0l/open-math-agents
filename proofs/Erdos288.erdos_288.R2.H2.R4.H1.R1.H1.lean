import OMAReductions.R_Erdos288_erdos_288_R2_H2_R4_H1_R1
import Mathlib

-- Step Erdos288.erdos_288.R2.H2.R4.H1.R1.H1: hypothesis H1 of reduction Erdos288.erdos_288.R2.H2.R4.H1.R1
-- Credit: @survexman
-- H1 := ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →     c ∣ (Finset.Icc a b).lcm id →     (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) →     ∃ μ : ℕ, 0 < μ ∧       μ ∣ (Finset.Icc 1 b).lcm id / (∏ q ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, q) ∧       ∀ q : ℕ, q.Prime → b / 2 < q → q ≤ b →         q ∣ ((∏ p ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, p) / q) * μ + 1


open Finset

namespace E288

theorem sq_not_dvd_lcm {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (h0 : ∀ x ∈ s, x ≠ 0)
    (h : ∀ x ∈ s, ¬ q ^ 2 ∣ x) : ¬ q ^ 2 ∣ s.lcm id := by
  induction s using Finset.induction_on with
  | empty =>
    intro hd
    rw [Finset.lcm_empty] at hd
    have h1 := Nat.le_of_dvd one_pos hd
    have h2 := hq.two_le
    nlinarith
  | insert x s hx ih =>
    rw [Finset.lcm_insert]
    intro hd
    have hx0 : x ≠ 0 := h0 x (mem_insert_self x s)
    have hs0 : s.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      intro hm
      exact h0 0 (mem_insert_of_mem (by simpa using hm)) rfl
    have hl : lcm (id x) (s.lcm id) = Nat.lcm x (s.lcm id) := rfl
    rw [hl] at hd
    have hne : Nat.lcm x (s.lcm id) ≠ 0 := Nat.lcm_ne_zero hx0 hs0
    have hf := (hq.pow_dvd_iff_le_factorization hne).mp hd
    rw [Nat.factorization_lcm hx0 hs0, Finsupp.sup_apply, le_sup_iff] at hf
    rcases hf with hf | hf
    · exact h x (mem_insert_self x s) ((hq.pow_dvd_iff_le_factorization hx0).mpr hf)
    · exact ih (fun y hy => h0 y (mem_insert_of_mem hy)) (fun y hy => h y (mem_insert_of_mem hy))
        ((hq.pow_dvd_iff_le_factorization hs0).mpr hf)

theorem main : ∀ a b c n : ℕ, 1 ≤ a → a < b → 2 * a ≤ b → b < c →
    c ∣ (Finset.Icc a b).lcm id →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) + ((c : ℕ) : ℚ)⁻¹ = ((n : ℕ) : ℚ) →
    ∃ μ : ℕ, 0 < μ ∧
      μ ∣ (Finset.Icc 1 b).lcm id / (∏ q ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, q) ∧
      ∀ q : ℕ, q.Prime → b / 2 < q → q ≤ b →
        q ∣ ((∏ p ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, p) / q) * μ + 1 := by
  intro a b c n ha hab h2a hbc hcL hsum
  set L := (Finset.Icc 1 b).lcm id with hL
  set P := ∏ p ∈ (Finset.Icc (b / 2 + 1) b).filter Nat.Prime, p with hP
  have hdvdL : ∀ x ∈ Finset.Icc 1 b, x ∣ L := fun x hx => Finset.dvd_lcm (f := id) hx
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc ha le_rfl
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Finset.lcm_eq_zero_iff]
    simp
  have hcL' : c ∣ L := hcL.trans (Finset.lcm_mono hsub)
  have hc0 : 0 < c := by omega
  -- integer equation
  have hint : (∑ x ∈ Finset.Icc a b, L / x) + L / c = n * L := by
    have h1 : (((∑ x ∈ Finset.Icc a b, L / x) + L / c : ℕ) : ℚ) = ((n * L : ℕ) : ℚ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun x hx => Nat.cast_div (hdvdL x (hsub hx))
        (by have := (Finset.mem_Icc.mp hx).1; exact_mod_cast (show x ≠ 0 by omega)))]
      rw [Nat.cast_div hcL' (by exact_mod_cast hc0.ne')]
      rw [← hsum, add_mul, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro x _
        rw [div_eq_mul_inv, mul_comm]
      · rw [div_eq_mul_inv, mul_comm]
    exact_mod_cast h1
  -- band prime facts
  have hband_mem : ∀ q, b / 2 < q → q ≤ b → q ∈ Finset.Icc a b := by
    intro q h1 h2
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hq2 : ∀ q, q.Prime → b / 2 < q → ¬ q ^ 2 ∣ L := by
    intro q hq h1
    apply sq_not_dvd_lcm hq
    · intro x hx; have := (Finset.mem_Icc.mp hx).1; omega
    · intro x hx hd
      have hx1 := (Finset.mem_Icc.mp hx)
      have := Nat.le_of_dvd (by omega) hd
      have : 2 * q ≤ q ^ 2 := by nlinarith [hq.two_le]
      omega
  have hqx : ∀ q, q.Prime → b / 2 < q → q ≤ b → ∀ x ∈ Finset.Icc a b, x ≠ q → q ∣ L / x := by
    intro q hq h1 h2 x hx hxq
    have hx1 := Finset.mem_Icc.mp hx
    have hnd : ¬ q ∣ x := by
      rintro ⟨k, rfl⟩
      rcases k with _ | _ | k
      · omega
      · exact hxq (by ring)
      · have : q * (k + 1 + 1) ≥ 2 * q := by nlinarith
        omega
    have hcop : Nat.Coprime q x := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnd
    exact Nat.dvd_div_of_mul_dvd (hcop.symm.mul_dvd_of_dvd_of_dvd (hdvdL x (hsub hx))
      (hdvdL q (Finset.mem_Icc.mpr ⟨hq.one_lt.le, h2⟩)))
  have key : ∀ q, q.Prime → b / 2 < q → q ≤ b → q ∣ L / q + L / c := by
    intro q hq h1 h2
    have hqmem := hband_mem q h1 h2
    rw [← Finset.add_sum_erase _ _ hqmem] at hint
    have hS : q ∣ ∑ x ∈ (Finset.Icc a b).erase q, L / x :=
      Finset.dvd_sum (fun x hx => hqx q hq h1 h2 x (Finset.mem_of_mem_erase hx)
        (Finset.ne_of_mem_erase hx))
    have hnL : q ∣ n * L :=
      Dvd.dvd.mul_left (hdvdL q (Finset.mem_Icc.mpr ⟨hq.one_lt.le, h2⟩)) n
    have h3 : q ∣ (L / q + L / c) + ∑ x ∈ (Finset.Icc a b).erase q, L / x := by
      have : (L / q + L / c) + ∑ x ∈ (Finset.Icc a b).erase q, L / x
          = L / q + ∑ x ∈ (Finset.Icc a b).erase q, L / x + L / c := by ring
      rw [this, hint]
      exact hnL
    exact (Nat.dvd_add_left hS).mp h3
  have hqc : ∀ q, q.Prime → b / 2 < q → q ≤ b → q ∣ c := by
    intro q hq h1 h2
    by_contra hnc
    have hcop : Nat.Coprime q c := (Nat.Prime.coprime_iff_not_dvd hq).mpr hnc
    have h3 : q ∣ L / c := Nat.dvd_div_of_mul_dvd (hcop.symm.mul_dvd_of_dvd_of_dvd hcL'
      (hdvdL q (Finset.mem_Icc.mpr ⟨hq.one_lt.le, h2⟩)))
    have h4 : q ∣ L / q := (Nat.dvd_add_left h3).mp (key q hq h1 h2)
    apply hq2 q hq h1
    rw [pow_two]
    exact Nat.mul_dvd_of_dvd_div (hdvdL q (Finset.mem_Icc.mpr ⟨hq.one_lt.le, h2⟩)) h4
  have hPc : P ∣ c := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hm := Finset.mem_Icc.mp hp'.1
      exact hqc p hp'.2 (by omega) hm.2
  have hP0 : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  obtain ⟨μ, hμ⟩ := hPc
  obtain ⟨r, hr⟩ := hcL'
  have hμ0 : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h, mul_zero] at hμ; omega
    · exact h
  refine ⟨μ, hμ0, ?_, ?_⟩
  · have : L / P = μ * r := by
      rw [hr, hμ, mul_assoc]
      exact Nat.mul_div_cancel_left _ hP0
    rw [this]
    exact Dvd.intro r rfl
  · intro q hq h1 h2
    have hqP : q ∣ P := by
      apply Finset.dvd_prod_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hq⟩
    obtain ⟨s, hs⟩ := hqP
    have hPq : P / q = s := by rw [hs]; exact Nat.mul_div_cancel_left _ hq.pos
    have hLq : L / q = s * μ * r := by
      rw [hr, hμ, hs]
      rw [show q * s * μ * r = q * (s * μ * r) by ring]
      exact Nat.mul_div_cancel_left _ hq.pos
    have hLc : L / c = r := by
      rw [hr]; exact Nat.mul_div_cancel_left _ hc0
    have hk := key q hq h1 h2
    rw [hLq, hLc, show s * μ * r + r = r * (s * μ + 1) by ring] at hk
    rw [hPq]
    rcases (Nat.Prime.dvd_mul hq).mp hk with hqr | hgood
    · exfalso
      apply hq2 q hq h1
      obtain ⟨t, ht⟩ := hqr
      refine ⟨s * μ * t, ?_⟩
      rw [hr, hμ, hs, ht]
      ring
    · exact hgood

end E288

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2_H2_R4_H1_R1.H1 := by
  unfold OMA.R_Erdos288_erdos_288_R2_H2_R4_H1_R1.H1
  exact E288.main
