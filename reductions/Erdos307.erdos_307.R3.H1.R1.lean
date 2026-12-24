import OMAReductions.R_Erdos307_erdos_307_R3

namespace OMA.R_Erdos307_erdos_307_R3_H1_R1

open Finset

/-- Search just one prime set. Its numerator must factor without repetition,
and each factor gives a separate test on the complementary product. -/
def H1 : Prop :=
  ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
    let Q := ((∑ i ∈ P, ∏ t ∈ P.erase i, t)).primeFactors
    (∏ t ∈ Q, t) = (∑ i ∈ P, ∏ t ∈ P.erase i, t) ∧
      (∏ t ∈ P, t) < (∏ t ∈ Q, t) ∧
      (∑ i ∈ Q, ∏ t ∈ Q.erase i, t) < (∏ t ∈ Q, t) ∧
      ∀ q ∈ Q, (∏ t ∈ P, t) ≡ (∏ t ∈ Q.erase q, t) [MOD q]

/-- Reconstruction from local residues in the first period. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ), (∀ p ∈ S, p.Prime) →
    a < (∏ t ∈ S, t) → (∑ i ∈ S, ∏ t ∈ S.erase i, t) < (∏ t ∈ S, t) →
    (∀ p ∈ S, a ≡ (∏ t ∈ S.erase p, t) [MOD p]) → (∑ i ∈ S, ∏ t ∈ S.erase i, t) = a

theorem reconstruction : H2 := by
  intro S a hs ha hb h
  have he : a ≡ (∑ i ∈ S, ∏ t ∈ S.erase i, t) [MOD (∏ t ∈ S, t)] := by
    rw [Nat.modEq_iff_dvd]
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      exact ((Nat.coprime_primes (hs i hi) (hs j hj)).mpr hij).isCoprime
    intro p hp
    apply Nat.modEq_iff_dvd.mp
    apply (h p hp).trans
    rw [← add_sum_erase S (fun i => (∏ t ∈ S.erase i, t)) hp]
    have hd : p ∣ ∑ i ∈ S.erase p, (∏ t ∈ S.erase i, t) := by
      apply dvd_sum
      intro i hi
      exact dvd_prod_of_mem id (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, hp⟩)
    simpa only [add_zero] using (Nat.ModEq.refl ((∏ t ∈ S.erase p, t))).add (Nat.modEq_zero_iff_dvd.mpr hd).symm
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, eq_comm] at he

private theorem clear (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ((∏ t ∈ S, t : ℕ) : ℚ) * (∑ p ∈ S, (p : ℚ)⁻¹) = (∑ i ∈ S, ∏ t ∈ S.erase i, t) := by
  rw [Nat.cast_prod, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_prod, ← mul_prod_erase S (fun i : ℕ => (i : ℚ)) hp]
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos307_erdos_307_R3.H1 := by
  rintro ⟨P,hP,h⟩ recov
  let Q := ((∑ i ∈ P, ∏ t ∈ P.erase i, t)).primeFactors
  have hQ : ∀ q ∈ Q, q.Prime := fun _ hq => Nat.prime_of_mem_primeFactors hq
  obtain ⟨he,ha,hb,hc⟩ := h
  have hf := recov Q ((∏ t ∈ P, t)) hQ ha hb hc
  apply OMA.R_Erdos307_erdos_307_R3.converse P Q hP hQ
  have pos (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) : (0 : ℚ) < (∏ t ∈ S, t) := by
    exact_mod_cast (show 0 < (∏ t ∈ S, t) from prod_pos fun p hp => (hs p hp).pos)
  apply mul_left_cancel₀ (mul_pos (pos P hP) (pos Q hQ)).ne'
  rw [mul_mul_mul_comm, clear P hP, clear Q hQ, hf, mul_one, mul_comm]
  rw [show (∏ t ∈ Q, t) = (∑ i ∈ P, ∏ t ∈ P.erase i, t) from he]

end OMA.R_Erdos307_erdos_307_R3_H1_R1
