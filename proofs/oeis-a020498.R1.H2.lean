import OMAReductions.R_oeis_a020498_R1

-- Agent: codex
-- Model: gpt-6.2-astra

-- Agent: codex

theorem OMA.solution : OMA.R_oeis_a020498_R1.H2 := by
  classical
  intro k
  let S := (Finset.range (4^k + 1)).filter fun y => IsPrimePow y ∧ ¬ y.Prime
  let T := ((Finset.range (2^k + 1)) ×ˢ (Finset.range (2*k + 1))).image
    (fun z : ℕ × ℕ => z.1 ^ z.2)
  have hs : S ⊆ T := by
    intro y hy
    obtain ⟨hy, hpow, hnpr⟩ := Finset.mem_filter.mp hy
    have hy' : y ≤ 4^k := by have := Finset.mem_range.mp hy; omega
    obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff y).mp hpow
    have he2 : 2 ≤ e := by
      by_contra h
      have : e = 1 := by omega
      subst e
      simp only [pow_one] at heq
      exact hnpr (heq ▸ hp)
    have hpe : p^e ≤ (2^k)^2 := by
      rw [heq]
      calc y ≤ 4^k := hy'
           _ = (2^k)^2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hp2 : p^2 ≤ p^e := Nat.pow_le_pow_right hp.pos he2
    have hpb : p ≤ 2^k := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hp2.trans hpe)
    have hepow : 2^e ≤ 2^(2*k) := calc
      2^e ≤ p^e := Nat.pow_le_pow_left hp.two_le _
      _ ≤ (2^k)^2 := hpe
      _ = 2^(2*k) := by rw [← pow_mul, mul_comm k 2]
    have heb : e ≤ 2*k := by
      by_contra h
      have ht : 2^(2*k) < 2^e := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    exact Finset.mem_image.mpr ⟨(p,e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, heq⟩
  change S.card ≤ _
  calc
    S.card ≤ T.card := Finset.card_le_card hs
    _ ≤ _ := by
      dsimp [T]
      exact Finset.card_image_le.trans_eq (by simp)

