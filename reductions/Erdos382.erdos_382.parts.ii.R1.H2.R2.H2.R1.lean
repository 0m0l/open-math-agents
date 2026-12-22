import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2

/-!
Use the interval ending at p². In the progression p = 1 mod (k+1)!,
p² - t² splits as (p-t)(t+1)((p+t)/(t+1)) for positive t ≤ k.
For nonsquares it suffices to find two small factors whose product crosses p.
The remaining cofactor is then small by size.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1

private theorem square_shift {p k t : ℕ} (hk : k < p)
    (hd : (k + 1).factorial ∣ p - 1) (ht : t ^ 2 ≤ k) :
    ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - t ^ 2 := by
  have htk : t ≤ k := by nlinarith
  have hdiv : t + 1 ∣ p + t := by
    rw [show p + t = (p - 1) + (t + 1) by omega]
    exact dvd_add ((Nat.dvd_factorial (by omega : 0 < t + 1) (by omega)).trans hd)
      (dvd_refl _)
  refine ⟨p - t, t + 1, by omega, by omega, ?_, ?_⟩
  · have he : (p - t) * (t + 1) + t * (t + 1) = p * (t + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : t ≤ p)]
    nlinarith [Nat.mul_le_mul_right t (show t + 1 ≤ p by omega)]
  · rw [Nat.sq_sub_sq, Nat.mul_comm (p + t)]
    exact Nat.mul_dvd_mul_left _ hdiv

/-- Elementary cofactor bound for a product of two divisors taken together. -/
def H1 : Prop :=
  ∀ p m a b : ℕ, 0 < p → m ≤ p ^ 2 → a ≤ p → b ≤ p →
    p ≤ a * b → a * b ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → m ≠ 0 → q ≤ p

/-- Simultaneous divisor certificates only for nonsquare shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, 18 ≤ k → ∃ p : ℕ, p.Prime ∧ k < p ∧
    (k + 1).factorial ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (¬ ∃ t : ℕ, i = t ^ 2) →
      ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨p, hp, hkp, hd, hn⟩ := h2 k hk
  refine ⟨p, p ^ 2, hp, hkp, le_rfl, by omega, ?_⟩
  intro q hq hqc
  have hqd : q ∣ (p ^ 2).descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hqc _
  rw [Nat.descFactorial_eq_prod_range] at hqd
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqd
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have cert : ∃ a b : ℕ, a ≤ p ∧ b ≤ p ∧ p ≤ a * b ∧ a * b ∣ p ^ 2 - i := by
    by_cases hs : ∃ t : ℕ, i = t ^ 2
    · obtain ⟨t, rfl⟩ := hs
      exact square_shift hkp hd hik
    · exact hn i hik hs
  obtain ⟨a, b, ha, hb, hab, hdm⟩ := cert
  exact h1 p _ a b hp.pos (Nat.sub_le _ _) ha hb hab hdm q hq hqi
    (Nat.ne_of_gt (Nat.sub_pos_of_lt (by nlinarith)))

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1
