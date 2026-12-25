import OMAReductions.R_oeis_a268298_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

private def band (p U V m : ℕ) : ℤ :=
  ∑ i ∈ range (2*m+2), (-1:ℤ)^(V*p^i-1) *
    ((U*p^(2*m+1-i)).choose (V*p^i-1) : ℤ)

private theorem bandRes
    (signedLead : ∀ p j n b : ℕ, p.Prime → p^j ∣ n → 1 < b → b ≤ p^j → p ∣ b →
      (-1:ℤ)^(b-1) * (n.choose (b-1) : ℤ) ≡ (n:ℤ) [ZMOD (p:ℤ)^(j+1)])
    (p U V m : ℕ) (hp : p.Prime) (hU : 0 < U) (hV : 0 < V)
    (hu : U+1 < p) (hv : V+1 < p) (hm : 1 ≤ m) :
    band p U V m ≡ (if V = 1 then 1 else 0) + (U:ℤ)*p^(m+1) [ZMOD (p:ℤ)^(m+2)] := by
  -- For i = 0 the term is one if V = 1. Otherwise the denominator
  -- V - 1 is a unit modulo p, leaving the full power of p in the term.
  have edge (h : 1 < V) :
      p^(2*m+1) ∣ (U*p^(2*m+1)).choose (V-1) := by
    have hc : Nat.Coprime p (V-1) := Nat.coprime_of_lt_prime (by omega) (by omega) hp
    apply (hc.pow_left (2*m+1)).dvd_of_dvd_mul_right
    have he := Nat.add_one_mul_choose_eq (U*p^(2*m+1)-1) (V-2)
    have hn : 1 ≤ U*p^(2*m+1) := Nat.mul_pos hU (pow_pos hp.pos _)
    rw [Nat.sub_add_cancel hn, show V-2+1 = V-1 by omega] at he
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have low (i : ℕ) (h : 1 ≤ i) (hi : i ≤ m) :
      (-1:ℤ)^(V*p^i-1) * ((U*p^(2*m+1-i)).choose (V*p^i-1) : ℤ) ≡
        (U:ℤ)*p^(2*m+1-i) [ZMOD (p:ℤ)^(2*m+1-i+1)] := by
    rw [← Nat.cast_pow p (2*m+1-i), ← Nat.cast_mul]
    apply signedLead p (2*m+1-i) _ _ hp (dvd_mul_left _ _)
    · exact lt_of_lt_of_le (Nat.one_lt_pow (by omega : i ≠ 0) hp.one_lt)
        (Nat.le_mul_of_pos_left _ hV)
    · calc
        V*p^i ≤ p*p^i := Nat.mul_le_mul_right _ (by omega)
        _ = p^(i+1) := (pow_succ' p i).symm
        _ ≤ p^(2*m+1-i) := Nat.pow_le_pow_right hp.pos (by omega)
    · exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : i ≠ 0)) _
  unfold band
  rw [← add_sum_erase (a := 0) _ _ (by simp)]
  refine Int.ModEq.add ?_ ?_
  · rw [pow_zero, mul_one, Nat.sub_zero]
    split
    · next h => rw [h, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    · apply Int.modEq_zero_iff_dvd.mpr
      apply dvd_mul_of_dvd_right
      exact_mod_cast (pow_dvd_pow p (by omega : m+2 ≤ 2*m+1)).trans (edge (by omega))
  -- Below m the congruence is already zero at the required precision.
  -- Above m the bottom entry exceeds the top entry.
  have hmem : m ∈ (range (2*m+2)).erase 0 :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  refine (Int.sum_modEq_single (a := m) (fun h => (h hmem).elim) ?_).trans ?_
  · intro i hi hne
    obtain ⟨hi0, hi'⟩ := mem_erase.mp hi
    have hir := mem_range.mp hi'
    by_cases h : i < m
    · have hmod := (low i (by omega) h.le).of_dvd
        (pow_dvd_pow (p:ℤ) (by omega : m+2 ≤ 2*m+1-i+1))
      exact hmod.trans (Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (pow_dvd_pow (p:ℤ) (by omega : m+2 ≤ 2*m+1-i)) _))
    · have hpos := pow_pos hp.pos (2*m+1-i)
      have hbound : (U+2)*p^(2*m+1-i) ≤ V*p^i := calc
        _ ≤ p*p^(2*m+1-i) := Nat.mul_le_mul_right _ hu
        _ = p^(2*m+1-i+1) := (pow_succ' p _).symm
        _ ≤ p^i := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ V*p^i := Nat.le_mul_of_pos_left _ hV
      rw [add_mul] at hbound
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · have h := low m hm le_rfl
    rwa [show 2*m+1-m = m+1 by omega] at h ⊢

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H1 :=
  bandRes OMA.R_oeis_a268298_R1_H1_R1.signedLead
