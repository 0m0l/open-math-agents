import OMAReductions.R_oeis_a354072_R1

-- Credit: @kimihiro64
namespace OMA.R_oeis_a354072_R1_H2_R1

open ArithmeticFunction

private theorem two_power_sigma (r : Nat) :
    sigma 1 (2^r) = 2^(r+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : Nat) (r+1)]
    have hp : 0 < (2 : Nat)^(r+1) := by positivity
    omega

/-- Replace a coprime factor by a power of two that contributes half as much to sigma. -/
theorem replace_factor (n u s r : Nat) (hp : n.Perfect) (ho : Odd n)
    (hn : n = u*s) (hc : u.Coprime s) (hs : sigma 1 u = 2*(2^(r+1)-1)) :
    1 ≤ 2^r*s ∧ sigma 1 (2^r*s) = n := by
  have hnp := hp.2
  have hsp : 0 < s := by
    by_contra! h
    have h0 : s = 0 := by omega
    simp [hn,h0] at hnp
  have h2s : ¬ 2 ∣ s := by
    intro h
    have h2n : 2 ∣ n := hn.symm ▸ dvd_mul_of_dvd_right h u
    obtain ⟨k,hk⟩ := ho
    omega
  have hco : (2^r : Nat).Coprime s :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr h2s).pow_left r
  have hperf : sigma 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hnp).mp hp
  have hu : sigma 1 n = (2*(2^(r+1)-1))*sigma 1 s := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime hc, hs]
  have hm : sigma 1 (2^r*s) = (2^(r+1)-1)*sigma 1 s := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hco, two_power_sigma]
  refine ⟨Nat.succ_le_iff.mpr (Nat.mul_pos (by positivity) hsp), ?_⟩
  rw [mul_assoc] at hu
  omega

/-- In particular, a prime factor of this form can be replaced if it occurs exactly once. -/
theorem replace_prime (p s r : Nat) (hp : p.Prime) (hn : (p*s).Perfect)
    (ho : Odd (p*s)) (hc : p.Coprime s) (he : p+1 = 2*(2^(r+1)-1)) :
    1 ≤ 2^r*s ∧ sigma 1 (2^r*s) = p*s := by
  apply replace_factor (p*s) p s r hn ho rfl hc
  calc
    sigma 1 p = sigma 1 (p^1) := by simp
    _ = p+1 := by
      rw [sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ, add_comm]
    _ = _ := he

/-- Remaining odd perfect numbers divisible by three. -/
def H1 : Prop := ∀ n : Nat, n.Perfect → Odd n → 3 ∣ n →
  (∀ u s r : Nat, n = u*s → u.Coprime s → sigma 1 u ≠ 2*(2^(r+1)-1)) →
  ∃ m : Nat, 1 ≤ m ∧ sigma 1 m = n

/-- Remaining odd perfect numbers coprime to three. -/
def H2 : Prop := ∀ n : Nat, n.Perfect → Odd n → ¬ 3 ∣ n →
  (∀ u s r : Nat, n = u*s → u.Coprime s → sigma 1 u ≠ 2*(2^(r+1)-1)) →
  ∃ m : Nat, 1 ≤ m ∧ sigma 1 m = n

theorem main : H1 → H2 → OMA.R_oeis_a354072_R1.H2 := by
  intro h1 h2 n hp ho
  by_cases h : ∃ u s r : Nat, n = u*s ∧ u.Coprime s ∧ sigma 1 u = 2*(2^(r+1)-1)
  · obtain ⟨u,s,r,hns,hc,hv⟩ := h
    exact ⟨2^r*s, replace_factor n u s r hp ho hns hc hv⟩
  · have hh (u s r : Nat) (hns : n = u*s) (hc : u.Coprime s) :
        sigma 1 u ≠ 2*(2^(r+1)-1) := fun hr => h ⟨u,s,r,hns,hc,hr⟩
    by_cases h3 : 3 ∣ n
    · exact h1 n hp ho h3 hh
    · exact h2 n hp ho h3 hh

end OMA.R_oeis_a354072_R1_H2_R1
