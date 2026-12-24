import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R2

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2_H2_R1

open OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2

/-- A gap for square divisors of any number congruent to one modulo
four times a factorial. Every nonsquare cofactor is at least (n+1)². -/
def H1 : Prop :=
  ∀ n s b k : ℕ, 2 ≤ n → s ^ 2 * b = 4 * n.factorial * k + 1 →
    ¬ IsSquare b → (n + 1) ^ 2 ≤ b

/-- Large square divisors recur. The root need only exceed
sqrt(4 n! + 1) / (n+1), with no local tests on the remaining quotient. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n > N, ∃ s : ℕ, s ^ 2 ∣ 4 * n.factorial + 1 ∧
    4 * n.factorial + 1 < s ^ 2 * (n + 1) ^ 2

theorem cofactor_gap : H1 := by
  intro n s b k hn he hns
  by_contra! hsmall
  apply hns
  have h8 : s ^ 2 * b % 8 = 1 := by
    obtain ⟨a, ha⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
    rw [he, ha]
    have : 4 * (2 * a) * k = 8 * (a * k) := by ring
    rw [this]
    omega
  have ho : s % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0)) b)
    omega
  have hs : s ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases (show s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 by omega) with
      h|h|h|h <;> rw [h]
  rw [Nat.mul_mod, hs, one_mul, Nat.mod_mod] at h8
  apply bounded_local_test b h8
  intro p hp hpb _
  have hpn : p ≤ n := by
    by_contra! h
    exact (not_le_of_gt (hpb.trans_lt hsmall)) (Nat.pow_le_pow_left h 2)
  haveI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff n.factorial p).mpr (Nat.dvd_factorial hp.pos hpn)
  have hu : (s : ZMod p) ^ 2 * b = 1 := by
    exact_mod_cast (show ((s ^ 2 * b : ℕ) : ZMod p) = 1 by rw [he]; simp [hz])
  have hnd : ¬ p ∣ b := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero] at hu
    exact zero_ne_one hu
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, pow_one]
  refine ⟨(s : ZMod p) * b, ?_⟩
  calc
    (b : ZMod p) = ((s : ZMod p) ^ 2 * b) * b := by rw [hu, one_mul]
    _ = _ := by ring

theorem main : H1 → H2 →
    OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2.H2 := by
  intro gap large N
  obtain ⟨n, hn, s, ⟨b, hb⟩, hlt⟩ := large (N + 1)
  have hn2 : 2 ≤ n := by omega
  refine ⟨n, by omega, hn2, ?_⟩
  apply (sieve_iff bounded_local_test hn2).mp
  apply (span_one_iff n).mpr
  rw [hb] at hlt ⊢
  apply (show IsSquare (s ^ 2) from ⟨s, pow_two s⟩).mul
  by_contra h
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ (gap n s b 1 hn2 (by simpa using hb.symm) h))

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2_H2_R1
