import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6


namespace OMA.CarmichaelSwitch

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1

private theorem base {x : ℕ} (hd : 1806 ^ 2 ∣ x) (h8 : 8 ∣ x)
    (hP : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ x → p ^ 2 ∣ x) (h5 : 5 ∣ x) : 1800 ∣ x := by
  have h9 : 9 ∣ x := dvd_trans (by norm_num : 9 ∣ 1806 ^ 2) hd
  have h25 : 25 ∣ x := by simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using hP 5 (by simp) h5
  have h72 : 72 ∣ x := (by decide : Nat.Coprime 8 9).mul_dvd_of_dvd_of_dvd h8 h9
  exact (by decide : Nat.Coprime 72 25).mul_dvd_of_dvd_of_dvd h72 h25

private theorem factors {x d : ℕ} (hx : 0 < x) (h : 1800 ∣ x) (hd : d = 30 ∨ d = 60) :
    d ∣ x ∧ d.primeFactors ⊆ (x / d).primeFactors := by
  obtain ⟨t, ht⟩ := h
  have hdvd : d ∣ x := by rcases hd with rfl | rfl <;> omega
  refine ⟨hdvd, ?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp60 : p ∣ 60 := dvd_trans (Nat.dvd_of_mem_primeFactors hp)
    (by rcases hd with rfl | rfl <;> decide)
  have hp60' : p ∣ 2 ^ 2 * 3 * 5 := by simpa only [show 2 ^ 2 * 3 * 5 = (60 : ℕ) by decide] using hp60
  have hp235 : p = 2 ∨ p = 3 ∨ p = 5 := by
    rcases hp'.dvd_mul.mp hp60' with hp23 | hp5
    · rcases hp'.dvd_mul.mp hp23 with hp2 | hp3
      · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
          (hp'.dvd_of_dvd_pow hp2) |>.resolve_left hp'.ne_one)
      · exact Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3 |>.resolve_left hp'.ne_one))
    · exact Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5 |>.resolve_left hp'.ne_one))
  rcases hp235 with rfl | rfl | rfl
  all_goals
    apply Nat.mem_primeFactors.mpr
    refine ⟨by decide, ?_, ?_⟩
    all_goals rcases hd with rfl | rfl <;> omega

private theorem switch {x q d : ℕ} (hx : 0 < x) (hq : q.Prime) (he : q = d + 1)
    (hd : d ∣ x) (hf : d.primeFactors ⊆ (x / d).primeFactors) (hs : ¬ q ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hd0 : 0 < d := by have := hq.two_le; omega
  by_cases hqx : q ∣ x
  · have hc : 0 < x / q := Nat.div_pos (Nat.le_of_dvd hx hqx) hq.pos
    have heq : q * (x / q) = x := Nat.mul_div_cancel' hqx
    have hn : ¬ q ∣ x / q := by
      intro h
      apply hs
      rw [pow_two, ← heq]
      exact Nat.mul_dvd_mul_left _ h
    have hf' : d.primeFactors ⊆ (x / q).primeFactors := by
      intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hco : p.Coprime q := by
        apply Nat.Coprime.symm
        apply hq.coprime_iff_not_dvd.mpr
        intro hqp
        have := Nat.le_of_dvd hp'.pos hqp
        have := Nat.le_of_dvd hd0 hpd
        omega
      apply Nat.mem_primeFactors.mpr
      refine ⟨hp', ?_, by omega⟩
      apply hco.dvd_of_dvd_mul_left
      rw [heq]
      exact dvd_trans hpd hd
    have ht : x.totient = d * (x / q).totient := by
      calc
        x.totient = (q * (x / q)).totient := by rw [heq]
        _ = d * (x / q).totient := by rw [Nat.totient_mul_of_prime_of_not_dvd hq hn]; congr 1; omega
    refine ⟨d * (x / q), Nat.mul_pos hd0 hc, ?_, ?_⟩
    · have : d * (x / q) < q * (x / q) := Nat.mul_lt_mul_of_pos_right (by omega) hc
      omega
    · rw [tot_mul_sub d _ (by omega) (by omega) hf', ← ht]
  · have hc : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx hd) hd0
    have heq : d * (x / d) = x := Nat.mul_div_cancel' hd
    have hn : ¬ q ∣ x / d := fun h => hqx (heq ▸ dvd_mul_of_dvd_right h d)
    have ht : x.totient = d * (x / d).totient := by
      calc
        x.totient = (d * (x / d)).totient := by rw [heq]
        _ = _ := tot_mul_sub d _ (by omega) (by omega) hf
    refine ⟨q * (x / d), Nat.mul_pos hq.pos hc, ?_, ?_⟩
    · have : d * (x / d) < q * (x / d) := Nat.mul_lt_mul_of_pos_right (by omega) hc
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hn, ht, he]
      simp

end OMA.CarmichaelSwitch

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro x hx hd h8 hP h5 h11 h31 h61
  obtain ⟨hd', hf⟩ := OMA.CarmichaelSwitch.factors hx (OMA.CarmichaelSwitch.base hd h8 hP h5)
    (Or.inr rfl : (60 : ℕ) = 30 ∨ 60 = 60)
  exact OMA.CarmichaelSwitch.switch hx (by norm_num : Nat.Prime 61)
    (by decide : 61 = 60 + 1) hd' hf h61
