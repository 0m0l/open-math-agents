import OMAReductions.R_oeis_a245688_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Factorization.Induction

-- Credit: @chaselario
-- Fibonacci period argument adapted from @Deathtr0yer's parent reduction.

private lemma p107_fib_shift : ∀ r : ℕ,
    Nat.fib (r + 12) % 8 = Nat.fib r % 8 ∧
      Nat.fib (r + 13) % 8 = Nat.fib (r + 1) % 8
  | 0 => by decide
  | r + 1 => by
    have ih := p107_fib_shift r
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih.2, ?_⟩
    have h1 := Nat.fib_add_two (n := r + 12)
    have h2 := Nat.fib_add_two (n := r)
    rw [show r + 1 + 13 = r + 12 + 2 by omega,
      show r + 1 + 1 = r + 2 by omega, h1, h2,
      show r + 12 + 1 = r + 13 by omega]
    omega

private lemma p107_fib_mod (i : ℕ) : Nat.fib i % 8 = Nat.fib (i % 12) % 8 := by
  have hadd : ∀ q r : ℕ, Nat.fib (r + 12 * q) % 8 = Nat.fib r % 8 := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      calc Nat.fib (r + 12 * (q + 1)) % 8
          = Nat.fib ((r + 12 * q) + 12) % 8 := by
              rw [show r + 12 * (q + 1) = r + 12 * q + 12 by omega]
        _ = Nat.fib (r + 12 * q) % 8 := (p107_fib_shift _).1
        _ = Nat.fib r % 8 := ih r
  conv_lhs => rw [show i = i % 12 + 12 * (i / 12) by omega]
  exact hadd (i / 12) (i % 12)

private lemma p107_prime_divisor (m : ℕ) : m % 4 = 3 →
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 4 = 3 := by
  induction m using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp =>
    intro h
    exact ⟨p, hp, dvd_rfl, h⟩
  | mul a b iha ihb =>
    intro h
    by_cases ha : a % 4 = 3
    · obtain ⟨p, hp, hd, hr⟩ := iha ha
      exact ⟨p, hp, hd.mul_right b, hr⟩
    by_cases hb : b % 4 = 3
    · obtain ⟨p, hp, hd, hr⟩ := ihb hb
      exact ⟨p, hp, hd.mul_left a, hr⟩
    rw [Nat.mul_mod] at h
    have ha' : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
    have hb' : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 := by omega
    rcases ha' with h1 | h1 | h1 <;>
      rcases hb' with h2 | h2 | h2 <;> rw [h1, h2] at h <;> norm_num at h

private lemma p107_no_dvd {p n : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (hd : p ∣ n ^ 2 + 1) : False := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨u, hu⟩ := hd
  have hz : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [hu, Nat.cast_mul]
    simp
  push_cast at hz
  have hsq : (n : ZMod p) ^ 2 = -1 := by
    linear_combination hz
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq) hr

theorem OMA.solution : OMA.R_oeis_a245688_R2_H2_R1_H1_R1.H2 := by
  intro n j k _hn _hj _hjk heq _h99 _h15075 _hexcl _h5 _hnj5 _hnk5 hj10 _hk10 _hn4
  exfalso
  have h8 := p107_fib_mod j
  rw [hj10] at h8
  have hconst : Nat.fib 10 % 8 = 7 := by decide
  rw [hconst] at h8
  have h4 : Nat.fib j % 4 = 3 := by omega
  obtain ⟨p, hp, hd, hr⟩ := p107_prime_divisor (Nat.fib j) h4
  have hd' : p ∣ n ^ 2 + 1 := by
    rw [heq]
    exact (hd.mul_left 5).mul_right (Nat.fib k)
  exact p107_no_dvd hp hr hd'
