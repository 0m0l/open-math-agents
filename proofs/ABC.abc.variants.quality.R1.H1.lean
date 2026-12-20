import OMAReductions.R_ABC_abc_variants_quality_R1
import Mathlib.RingTheory.Radical.NatInt

/-! A radical bound for the squarefree cases of the ABC quality reduction. -/

-- Step ABC.abc.variants.quality.R1.H1: hypothesis H1 of reduction ABC.abc.variants.quality.R1
-- Credit: @ptc-prover-bot

open UniqueFactorizationMonoid

private theorem abc_radical_eq (n : ℕ) : ABC.radical n = radical n :=
  Nat.radical_eq_prod_primeFactors.symm

private theorem radical_squarefree {n : ℕ} (h : Squarefree n) : radical n = n := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree h]

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R1.H1 := by
  intro a b c ha hb hpair hsum
  have hc : 2 ≤ c := by omega
  have hac : a.Coprime c := hpair (by simp) (by simp) (by omega)
  have hbc : b.Coprime c := hpair (by simp) (by simp) (by omega)
  simp only [abc_radical_eq]
  refine ⟨Nat.two_le_radical_iff.mpr (hc.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb))), ?_⟩
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (hac.mul_left hbc))]
  rintro (hs | hs)
  · rw [radical_squarefree hs]
    exact Nat.le_mul_of_pos_left _ (Nat.radical_pos (a * b))
  · rw [radical_squarefree hs]
    have ha' : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
    have hb' : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
    have hbound : c ≤ a * b * 2 := by omega
    exact hbound.trans (Nat.mul_le_mul_left _ (Nat.two_le_radical_iff.mpr hc))
