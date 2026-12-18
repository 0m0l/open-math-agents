import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2

-- The single copies of 3 and 5 on the right are consumed by 6 and u.
def H1 : Prop :=
  ∀ (b u : ℕ) (S : Finset ℕ), ¬ 3 ∣ b → ¬ 5 ∣ b → 5 ∣ u →
    (∀ p ∈ S, p.Prime ∧ 3 ≤ p) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
    ∃ T : Finset ℕ, T ⊆ S ∧
      (∀ p ∈ T, 7 ≤ p ∧ p % 3 = 1 ∧ p % 5 ≠ 4) ∧
      4 * u * (∏ p ∈ T, (1 + p)) = 5 * b * ∏ p ∈ T, p

def H2 : Prop :=
  ∀ k h : ℕ, Even k → 4 ≤ k → Even h → 2 ≤ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 18 ≤ a ∧ ∃ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p ≤ u ∧ p % 3 = 1 ∧ p % 5 ≠ 4) ∧
        4 * u * (∏ p ∈ T, (1 + p)) = 5 * b * ∏ p ∈ T, p}.Finite

private lemma avoids_core {p : ℕ} (hp : p.Prime)
    (h2 : ¬ p ∣ 2) (h19 : ¬ p ∣ 19) (h181 : ¬ p ∣ 181) (a k h : ℕ) :
    ¬ p ∣ 2 ^ a * (19 ^ k * 181 ^ h) := by
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact h2 (hp.dvd_of_dvd_pow hd)
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact h19 (hp.dvd_of_dvd_pow hd)
  · exact h181 (hp.dvd_of_dvd_pow hd)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1.H2 := by
  intro extract finite k h hek hk heh hh
  apply (finite k h hek hk heh hh).subset
  rintro a ⟨ha, h18, S, _, hsub, hp, E⟩
  have h5 : 5 ∣ 2 ^ a + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ 5).mp
    push_cast
    rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul,
      show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
    decide
  have hc : Odd (19 ^ k * 181 ^ h) :=
    ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  obtain ⟨T, hTS, hres, hbal⟩ := extract _ _ S
    (avoids_core (by decide : Nat.Prime 3) (by decide) (by decide) (by decide) a k h)
    (avoids_core (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) a k h)
    (by
      rw [Core19181.sigma_power_two_times (by omega : 0 < a) hc (by positivity)]
      exact h5.mul_right _)
    (fun p hm => ⟨(hp p hm).1, (Finset.mem_Icc.mp (hsub hm)).1⟩) E
  refine ⟨ha, h18, T, ?_, hbal⟩
  intro p hm
  exact ⟨(hp p (hTS hm)).1, (hp p (hTS hm)).2, (hres p hm).1,
    (Finset.mem_Icc.mp (hsub (hTS hm))).2, (hres p hm).2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H2_R2
