import OMAReductions.R_oeis_a000043_R1_H2_R1

-- Reduction oeis-a000043.R1.H2.R1.H1.R2 of step oeis-a000043.R1.H2.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R2

-- The next two private lemmas are reused from the merged sibling reduction
-- oeis-a000043.R1.H2.R1.H1.R1. They extract the exponent filter modulo k².
private lemma one_sub_two_mul_pow {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) :
    ∀ t : ℕ, (1 - 2 * x) ^ t = 1 - 2 * (t : R) * x
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, one_sub_two_mul_pow x hx t]
    calc (1 - 2 * (t : R) * x) * (1 - 2 * x)
        = 1 - 2 * ((t : R) + 1) * x + 4 * (t : R) * x ^ 2 := by ring
      _ = 1 - 2 * ((t : R) + 1) * x := by rw [hx]; ring
      _ = 1 - 2 * ((↑(t + 1) : R)) * x := by push_cast; ring

private lemma k_dvd_two_pow_sub_two {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD k ^ 2]) : k ∣ 2 ^ k - 2 := by
  have hk0 : 0 < k := by omega
  have h2pow : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have heven : 2 ∣ 2 ^ k - 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ']
    omega
  obtain ⟨t, ht⟩ := heven
  have hz : ((k - 1 : ℕ) ^ (2 ^ k - 2) : ZMod (k ^ 2)) = 1 := by
    have hm := (ZMod.natCast_eq_natCast_iff ((k - 1) ^ (2 ^ k - 2)) 1 (k ^ 2)).mpr h
    simpa only [Nat.cast_pow, Nat.cast_one] using hm
  have hkx : ((k : ZMod (k ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hsub : ((k - 1 : ℕ) : ZMod (k ^ 2)) = (k : ZMod (k ^ 2)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hpow : (((k - 1 : ℕ) : ZMod (k ^ 2)) ^ (2 * t)) =
      1 - 2 * (t : ZMod (k ^ 2)) * (k : ZMod (k ^ 2)) := by
    rw [hsub, pow_mul, show ((k : ZMod (k ^ 2)) - 1) ^ 2 = 1 - 2 * (k : ZMod (k ^ 2)) + (k : ZMod (k ^ 2)) ^ 2 by ring,
      hkx, add_zero, one_sub_two_mul_pow _ hkx t]
  rw [ht] at hz
  change (((k - 1 : ℕ) : ZMod (k ^ 2)) ^ (2 * t)) = 1 at hz
  rw [hpow] at hz
  have hzero : (((2 * t * k : ℕ) : ZMod (k ^ 2))) = 0 := by
    push_cast
    linear_combination -hz
  rw [← ht] at hzero
  have hdvd2 : k ^ 2 ∣ (2 ^ k - 2) * k := (ZMod.natCast_eq_zero_iff ((2 ^ k - 2) * k) (k ^ 2)).mp hzero
  rw [sq] at hdvd2
  exact Nat.dvd_of_mul_dvd_mul_right hk0 hdvd2

private lemma split_square {M x : ℕ} (hx : 0 < x) (h : x ^ 2 ≡ 1 [MOD M]) :
    ∃ d e : ℕ, d ∣ x - 1 ∧ e ∣ x + 1 ∧ M = d * e := by
  have hd : M ∣ x ^ 2 - 1 := h.symm.dvd'
  have hf : x ^ 2 - 1 = (x - 1) * (x + 1) := by
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hp : (y + 1) ^ 2 = y * (y + 1 + 1) + 1 := by ring
    rw [hp, Nat.add_sub_cancel]
  rw [hf] at hd
  exact exists_dvd_and_dvd_of_dvd_mul hd

/-- A single sign modulo the entire Mersenne number. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ∣ 2 ^ k - 2 → (¬ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1) →
    ((2 ^ k - 1 ∣ (k - 1) ^ (2 ^ (k - 1) - 1) - 1) ∨
     (2 ^ k - 1 ∣ (k - 1) ^ (2 ^ (k - 1) - 1) + 1)) →
    (2 ^ k - 1).Prime

/-- Rule out opposite signs on complementary nontrivial factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → k ∣ 2 ^ k - 2 → (¬ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1) →
    ∀ d e : ℕ, 1 < d → 1 < e → 2 ^ k - 1 = d * e →
    d ∣ (k - 1) ^ (2 ^ (k - 1) - 1) - 1 →
    ¬ e ∣ (k - 1) ^ (2 ^ (k - 1) - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1.H1 := by
  intro uniform mixed k hk h
  by_cases hF : ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1
  · exact Or.inr hF
  left
  have filterK := k_dvd_two_pow_sub_two hk (h.of_dvd (dvd_mul_left _ _))
  have hm : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1] :=
    h.of_dvd (dvd_mul_right _ _)
  have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he : 2 ^ k - 2 = (2 ^ (k - 1) - 1) * 2 := by omega
  rw [he, pow_mul] at hm
  have hx : 0 < (k - 1) ^ (2 ^ (k - 1) - 1) := pow_pos (by omega) _
  obtain ⟨d, e, hd, he', fac⟩ := split_square hx hm
  have big : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have nz : d * e ≠ 0 := by omega
  have dn : d ≠ 0 := fun z => nz (by simp [z])
  have en : e ≠ 0 := fun z => nz (by simp [z])
  by_cases du : d = 1
  · apply uniform k hk filterK hF
    right
    rwa [fac, du, one_mul]
  by_cases eu : e = 1
  · apply uniform k hk filterK hF
    left
    rwa [fac, eu, mul_one]
  exact (mixed k hk filterK hF d e (by omega) (by omega) fac hd he').elim

end OMA.R_oeis_a000043_R1_H2_R1_H1_R2
