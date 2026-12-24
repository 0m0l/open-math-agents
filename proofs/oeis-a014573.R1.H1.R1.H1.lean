import OMAReductions.R_oeis_a014573_R1_H1_R1
import Mathlib

/-! For `x = p m` with `p ∤ m` and every prime factor of `p - 1` dividing `m`, the partner
`y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.A014573.tot_mul_sub (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a.primeFactors ⊆ m.primeFactors) : Nat.totient (a * m) = a * Nat.totient m := by
  have h1 := Nat.totient_mul_prod_primeFactors (a * m)
  rw [Nat.primeFactors_mul ha hm, Finset.union_eq_right.2 h] at h1
  have h2 := Nat.totient_mul_prod_primeFactors m
  have hP : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc a (Nat.totient m), h2]
  ring

theorem OMA.A014573.table : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p.Prime ∧ (p - 1) ∣ 1806 ^ 10 ∧ 2 ≤ p := by
  intro p hp
  fin_cases hp <;> norm_num

theorem OMA.solution : OMA.R_oeis_a014573_R1_H1_R1.H1 := by
  intro x p hx hd _ hp hpx hp2
  obtain ⟨hpp, hdv, hp2le⟩ := OMA.A014573.table p hp
  obtain ⟨m, rfl⟩ := hpx
  have hm0 : m ≠ 0 := by rintro rfl; simp at hx
  have ha0 : p - 1 ≠ 0 := by omega
  have hsub : (p - 1).primeFactors ⊆ m.primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqx : q ∣ p * m :=
      (hqp.dvd_of_dvd_pow (hqd.trans hdv)).trans
        ((Dvd.intro_left _ (by norm_num : 1806 * 1806 = 1806 ^ 2)).trans hd)
    rcases (Nat.Prime.dvd_mul hqp).1 hqx with h | h
    · exfalso
      have : q ∣ p - (p - 1) := Nat.dvd_sub h hqd
      rw [show p - (p - 1) = 1 by omega] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.1 this)
    · exact Nat.mem_primeFactors.2 ⟨hqp, h, hm0⟩
  refine ⟨(p - 1) * m, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (Nat.mul_ne_zero ha0 hm0)
  · intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) h
    omega
  · rw [OMA.A014573.tot_mul_sub _ _ ha0 hm0 hsub,
      Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hpp).2
        (by intro h; apply hp2; rw [pow_two]; exact Nat.mul_dvd_mul_left p h)),
      Nat.totient_prime hpp]

