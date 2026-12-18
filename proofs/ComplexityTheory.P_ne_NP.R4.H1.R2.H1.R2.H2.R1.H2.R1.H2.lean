import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R1.H2`

Shows the RSA random-self-reducibility blinding inequality: for `0 < n`, `x < n`,
`Nat.Coprime x n`, and `g r = (f ((x^e % n * r^e % n) % n) * r⁻¹) % n`, the map
`r ↦ (x * r) % n` injects the set of failing coprime blinding factors `r < n` (`g r ≠ x`)
into the set of residues `u < n` where `f (u^e % n) ≠ u`.
-/

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro n x e f g hn hx hcopx hg
  apply Finset.card_le_card_of_injOn (fun r => (x * r) % n)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    rcases hr with ⟨hrlt, hcopr, hne⟩
    refine ⟨Nat.mod_lt _ hn, ?_⟩
    intro hf
    have hpow : ((x * r) % n) ^ e % n = (x ^ e % n * (r ^ e % n)) % n := by
      rw [← Nat.pow_mod, mul_pow, Nat.mul_mod]
    let inv : ℕ := (Nat.gcdA r n % (n : ℤ)).toNat
    have hnz : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have hinv_cast : (inv : ℤ) = Nat.gcdA r n % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hnz))
    have hbez : (r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n = 1 := by
      have h := Nat.gcd_eq_gcd_ab r n
      rw [hcopr.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    have hrinv : ((r : ℤ) * (inv : ℤ)) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
      rw [hinv_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hsub : (r : ℤ) * Nat.gcdA r n = 1 + (n : ℤ) * (-Nat.gcdB r n) := by linarith
      rw [hsub, Int.add_mul_emod_self_left]
    have hgz : (g r : ℤ) = (x : ℤ) := by
      rw [hg r hrlt hcopr, ← hpow, hf]
      have hstep : (((((x * r) % n) * inv) % n : ℕ) : ℤ) =
          ((x : ℤ) * ((r : ℤ) * (inv : ℤ))) % (n : ℤ) := by
        push_cast
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      rw [hstep, Int.mul_emod, hrinv, ← Int.mul_emod, mul_one,
        Int.emod_eq_of_lt (Int.natCast_nonneg x) (Int.ofNat_lt.mpr hx)]
    exact hne (Int.ofNat.inj hgz)
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hmod : Nat.ModEq n r₁ r₂ :=
      Nat.ModEq.cancel_left_of_coprime hcopx.symm heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmod
    exact hmod
