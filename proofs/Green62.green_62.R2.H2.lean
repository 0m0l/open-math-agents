import OMAReductions.R_Green62_green_62_R2

/-!
# Counting proper prime powers below `p`

Every proper prime power `a < p` that is not prime has the form `q ^ k` with
`q` prime and `k ≥ 2`. Then `q * q ≤ a < p`, so `2 ≤ q ≤ sqrt p`, and
`2 ^ k ≤ a < p`, so `2 ≤ k ≤ log 2 p`. Hence these numbers lie in the image of
the box `[2, sqrt p] × [2, log 2 p]` under `(q, k) ↦ q ^ k`, whose size is at
most `sqrt p * log 2 p`.
-/

namespace OMAGreen62H2

theorem cover (p : ℕ) :
    (((Finset.range p).filter IsPrimePow).filter fun a => ¬a.Prime) ⊆
      ((Finset.Icc 2 p.sqrt) ×ˢ (Finset.Icc 2 (Nat.log 2 p))).image
        (fun x : ℕ × ℕ => x.1 ^ x.2) := by
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  obtain ⟨⟨hap, hpow⟩, hnp⟩ := ha
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exfalso
      have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hq)
    · exact h
  have hq2 : 2 ≤ q := hq.two_le
  have hqq : q * q ≤ q ^ k := by
    calc q * q = q ^ 2 := by ring
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk2
  have h2k : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq2 k
  refine Finset.mem_image.mpr ⟨(q, k), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨hq2, Nat.le_sqrt.mpr (by omega)⟩, hk2, ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

end OMAGreen62H2

theorem OMA.solution : OMA.R_Green62_green_62_R2.H2 := by
  intro p
  refine (Finset.card_le_card (OMAGreen62H2.cover p)).trans ?_
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)
