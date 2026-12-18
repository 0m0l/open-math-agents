import OMAReductions.R_oeis_a263977_R1
import Mathlib

/-!
# Multiples and prime-factor descent for OEIS A263977

Lam, Schindler and Xiao, *On prime values of binary quadratic forms with a
thin variable*, Corollary 1.2 (https://arxiv.org/abs/1809.10755), gives H1
on paper. For even d > 300 take F(x,y) = x² + (2d)² y² and G(x,y) = x.
The form is primitive and positive definite, and F(1,0)G(1,0) = 1. At a prime
pair y is nonzero since x² is composite. Hence k = 2d |y| is a represented
proper multiple of d. The remaining H2 asks for descent by one prime factor.
The witness at the smaller coordinate may differ from the one at the larger.
-/

-- Credit: @2894638479
namespace OMA.R_oeis_a263977_R1_H2_R1

/-- Each eligible coordinate divides a strictly larger represented coordinate. -/
def H1 : Prop :=
  ∀ d : ℕ, 300 < d → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

/-- A represented prime multiple supplies some witness at its even divisor. -/
def H2 : Prop :=
  ∀ d q : ℕ, 300 < d → Even d → q.Prime →
    (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

/-- A prime dividing the coordinate cannot itself supply the witness. -/
theorem excludes_prime_divisor {k p : ℕ} (hp : p.Prime) (hd : p ∣ k) :
    ¬ (k ^ 2 + p ^ 2).Prime := by
  intro hf
  have hd' : p ∣ k ^ 2 + p ^ 2 := by
    rw [sq, sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  have he := (Nat.dvd_prime_two_le hf hp.two_le).mp hd'
  nlinarith [hp.two_le, Nat.zero_le (k ^ 2)]

/-- Among represented multiples of any d > 0 there are arbitrarily large even
coordinates whose least possible witness exceeds any prescribed bound. -/
theorem large_witnesses_on_multiples (h : H1) (d b n : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, n < k ∧ Even k ∧ d ∣ k ∧ (∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime) ∧
      ∀ p : ℕ, p.Prime → (k ^ 2 + p ^ 2).Prime → b < p := by
  let s := d * (n + 301) * b.factorial
  have hd' : d ∣ s := dvd_mul_of_dvd_left (dvd_mul_right d _) _
  have hb' : b.factorial ∣ s := dvd_mul_left _ _
  have hs : n + 301 ≤ s := by
    have hbase : n + 301 ≤ d * (n + 301) := Nat.le_mul_of_pos_left _ hd
    exact hbase.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  obtain ⟨t, w, ht, hw, hsum⟩ := h (2 * s) (by omega) (even_two.mul_right s)
  have hmul : 2 * s ≤ 2 * s * t := Nat.le_mul_of_pos_right _ (by omega)
  have hdiv : s ∣ 2 * s * t := dvd_mul_of_dvd_left (dvd_mul_left s _) _
  refine ⟨_, by omega, (even_two.mul_right s).mul_right t, hd'.trans hdiv, ⟨w, hw, hsum⟩, ?_⟩
  intro p hp hprime
  by_contra! hle
  exact excludes_prime_divisor hp ((Nat.dvd_factorial hp.pos hle).trans (hb'.trans hdiv)) hprime

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1.H2 := by
  intro multiples descent d hd _ he
  let W (k : ℕ) := ∃ p : ℕ, p.Prime ∧ (k ^ 2 + p ^ 2).Prime
  obtain ⟨t, w, ht, hw, hsum⟩ := multiples d hd he
  suffices remove : ∀ m : ℕ, 0 < m → W (d * m) → W d by
    exact remove t (by omega) ⟨w, hw, hsum⟩
  apply induction_on_primes
  · omega
  · simp
  · intro q m hq ih hpos hrep
    have hm : 0 < m := Nat.pos_of_mul_pos_left hpos
    have hdm : 300 < d * m := hd.trans_le (Nat.le_mul_of_pos_right _ hm)
    apply ih hm
    apply descent (d * m) q hdm (he.mul_right m) hq
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrep

end OMA.R_oeis_a263977_R1_H2_R1
