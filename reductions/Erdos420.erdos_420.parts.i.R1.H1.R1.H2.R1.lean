import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1

namespace OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1_H2_R1

open Filter

/-- Lower bound for the aggregate number of prime powers in the dilated
intervals (x/s, (x+w)/s]. Triples record multiplier, exponent and base. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ᶠ x : ℕ in atTop, ∃ w b : ℕ,
    w ≤ (Nat.log 3 x)^A ∧ w^2 < x ∧ b ≤ w ∧
    ∃ T : Finset (ℕ × ℕ × ℕ), b * Nat.log 2 (x+w) < T.card ∧
      ∀ t ∈ T, 0 < t.1 ∧ t.1 ≤ b ∧ 0 < t.2.1 ∧ t.2.2.Prime ∧
        x < t.1 * t.2.2 ^ t.2.1 ∧ t.1 * t.2.2 ^ t.2.1 ≤ x+w

/-- Spacing of scaled higher powers, uniformly in the multiplier. -/
def H2 : Prop :=
  ∀ s p q k w : ℕ, 0 < s → p < q → 2 ≤ k → w^2 < s*p^k →
    s*p^k + w < s*q^k

lemma spacing : H2 := by
  intro s p q k w hs hpq hk hw
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 2 n] at *
  have h : w < s*p^(n+1) := by
    by_contra! hle
    apply (not_le_of_gt hw)
    calc
      s*p^(n+2) = (s*p^(n+1))*p := by rw [pow_succ p (n+1), mul_assoc]
      _ ≤ w*w := by
        have hp : p ≤ s*p^(n+1) := by
          calc
            p = p^1 := by simp
            _ ≤ p^(n+1) := by
              by_cases hzero : p = 0
              · simp [hzero]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ _ := Nat.le_mul_of_pos_left _ hs
        exact Nat.mul_le_mul hle (hp.trans hle)
      _ = w^2 := by ring
  calc
    s*p^(n+2) + w < s*p^(n+2) + s*p^(n+1) := by omega
    _ = s*(p^(n+1)*(p+1)) := by ring
    _ ≤ s*(q^(n+1)*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left hpq.le _) hpq)
    _ = s*q^(n+2) := by rw [pow_succ q (n+1)]

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ gap
  refine ⟨A, ?_⟩
  filter_upwards [hA] with x hx
  obtain ⟨w, b, hw, hsq, hb, T, hcard, ht⟩ := hx
  let U := Finset.Icc 1 b ×ˢ Finset.Icc 1 (Nat.log 2 (x+w))
  have hU : U.card < T.card := by simpa [U, Finset.card_product, Nat.card_Icc] using hcard
  have hmap : ∀ t ∈ T, (t.1, t.2.1) ∈ U := by
    intro t h
    obtain ⟨hs, hsb, he, hp, _, hu⟩ := ht t h
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs, hsb⟩,
      Finset.mem_Icc.mpr ⟨he, Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_mul_of_pos_left _ hs).trans hu))⟩⟩
  obtain ⟨⟨s,k,p⟩, ha, ⟨r,l,q⟩, hc, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hU hmap
  change (s,k) = (r,l) at heq
  cases Prod.mk.inj heq with
  | intro h₁ h₂ =>
    subst r l
    obtain ⟨hs, hsb, hk, hp, hlo, hhi⟩ := ht _ ha
    obtain ⟨_, _, _, _, hqo, hqi⟩ := ht _ hc
    change x < s*p^k at hlo
    change s*p^k ≤ x+w at hhi
    change x < s*q^k at hqo
    change s*q^k ≤ x+w at hqi
    have hk1 : k = 1 := by
      change 0 < k at hk
      by_contra h
      rcases lt_trichotomy p q with hlt | he | hgt
      · have := gap s p q k w hs hlt (by omega) (hsq.trans hlo)
        omega
      · subst q
        exact hne rfl
      · have := gap s q p k w hs hgt (by omega) (hsq.trans hqo)
        omega
    rw [hk1, pow_one] at hlo hhi
    change s ≤ b at hsb
    refine ⟨s*p-x, s, by omega, by omega, hs, by omega, ?_⟩
    rw [Nat.add_sub_of_le hlo.le]
    exact ⟨dvd_mul_right _ _, (Nat.pow_le_pow_left (hsb.trans hb) 2).trans_lt
      (hsq.trans hlo), by rw [Nat.mul_div_cancel_left _ hs]; exact hp⟩

end OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1_H2_R1
