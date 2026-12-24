import OMAReductions.R_OeisA233549_conjecture_2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

-- Reduction OeisA233549.conjecture_2.R1.H2.R1 of step OeisA233549.conjecture_2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA233549_conjecture_2_R1_H2_R1

private def root (n p : ℕ) : ℕ :=
  p.totient * (n - p).totient

private def obstructs (n p d : ℕ) : Prop :=
  d.Prime ∧ d ≤ root n p ∧ d ∣ (root n p) ^ 2 + 1

private def covers (n r : ℕ) : Prop :=
  ∀ p < n, p.Prime → ∃ d ≤ r, obstructs n p d

/-- Each row has a prime index that survives sieving by primes up to `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n →
    ∃ p < n, p.Prime ∧ ∀ d ≤ n, ¬ obstructs n p d

/-- A prime congruent to one modulo four above `n` cannot be the first
sieve cutoff that covers the entire row. -/
def H2 : Prop :=
  ∀ n r : ℕ, 10000 < n → n < r → r ≤ n ^ 2 → r.Prime → r % 4 = 1 →
    covers n r → covers n (r - 1)

private theorem obstruction_mod_four {n p d : ℕ}
    (hd : obstructs n p d) (hlarge : 2 < d) : d % 4 = 1 := by
  obtain ⟨hprime, _, hdvd⟩ := hd
  let : Fact d.Prime := ⟨hprime⟩
  have hz : (root n p : ZMod d) ^ 2 + 1 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hs : (root n p : ZMod d) ^ 2 = -1 :=
    eq_neg_of_add_eq_zero_left hz
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have hodd := hprime.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  omega

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_2_R1.H2 := by
  classical
  intro h1 h2 n hn _
  have noCover : ∀ r ≤ n ^ 2, ¬ covers n r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr hc
      by_cases hsmall : r ≤ n
      · obtain ⟨p, hpn, hp, hs⟩ := h1 n hn
        obtain ⟨d, hd, ho⟩ := hc p hpn hp
        exact hs d (hd.trans hsmall) ho
      · have hlt : r - 1 < r := by omega
        apply ih (r - 1) hlt ((Nat.le_of_lt hlt).trans hr)
        by_cases ho : ∃ p < n, p.Prime ∧ obstructs n p r
        · obtain ⟨p, _, _, hobs⟩ := ho
          exact h2 n r hn (by omega) hr hobs.1
            (obstruction_mod_four hobs (by omega)) hc
        · intro p hpn hp
          obtain ⟨d, hd, hobs⟩ := hc p hpn hp
          have hne : d ≠ r := fun he => ho ⟨p, hpn, hp, he ▸ hobs⟩
          exact ⟨d, by omega, hobs⟩
  by_contra h
  apply noCover (n ^ 2) le_rfl
  intro p hpn hp
  have hcomp : ¬ Nat.Prime ((root n p) ^ 2 + 1) :=
    fun hprime => h ⟨p, hpn, hp, hprime⟩
  let m := (root n p) ^ 2 + 1
  have hpos : 0 < root n p := by
    exact Nat.mul_pos (Nat.totient_pos.mpr hp.pos)
      (Nat.totient_pos.mpr (Nat.sub_pos_of_lt hpn))
  have hm : 1 < m := Nat.succ_lt_succ (pow_pos hpos 2)
  have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hcomp
  have hd : m.minFac ≤ root n p := by
    by_contra! hlt
    have hpow := Nat.pow_le_pow_left (show root n p + 1 ≤ m.minFac by omega) 2
    dsimp [m] at hsq
    nlinarith
  have hroot : root n p ≤ n ^ 2 := by
    unfold root
    calc
      p.totient * (n - p).totient ≤ n * n :=
        Nat.mul_le_mul ((Nat.totient_le p).trans hpn.le)
          ((Nat.totient_le (n - p)).trans (Nat.sub_le n p))
      _ = n ^ 2 := (pow_two n).symm
  exact ⟨m.minFac, hd.trans hroot, Nat.minFac_prime (by omega), hd, Nat.minFac_dvd m⟩

end OMA.R_OeisA233549_conjecture_2_R1_H2_R1
