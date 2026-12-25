import OMAReductions.R_oeis_a268298_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

-- At the last index the lower argument is strictly between zero and p.
private lemma neg_endpoint (p r B : ℕ) (hp : p.Prime) (hlo : 3 ≤ B) (hlt : B < p) :
    p^r ∣ (p^r).choose (B-1) := by
  have hc : Nat.Coprime p (B-1) := Nat.coprime_of_lt_prime (by omega) (by omega) hp
  apply (hc.pow_left r).dvd_of_dvd_mul_right
  have h := Nat.add_one_mul_choose_eq (p^r-1) (B-2)
  rw [Nat.sub_add_cancel (show 1 ≤ p^r from Nat.one_le_pow _ _ hp.pos),
    show B-2+1 = B-1 by omega] at h
  rw [← h]
  exact dvd_mul_right _ _

private theorem negsum
    (leading : ∀ p j n b : ℕ, p.Prime → p^j ∣ n → Odd b → 1 < b → b ≤ p^j → p ∣ b →
      n.choose (b-1) ≡ n [MOD p^(j+1)])
    (p B r m : ℕ) (hp : p.Prime) (hB : Odd B) (hlo : 3 ≤ B)
    (hlt : B < p) (hr : 2 ≤ r) (hm : m = (r+1)/2) :
    (∑ i ∈ Icc 1 r, (p^i).choose (B*p^(r-i)-1)) ≡
      (if r%2=1 then p^m else 0) [MOD p^(m+1)] := by
  have hpos (i : ℕ) : 0 < p^i := pow_pos hp.pos _
  have hlarge (i : ℕ) : 3 * p^(r-i) ≤ B*p^(r-i) :=
    Nat.mul_le_mul_right _ hlo
  have vanish (i : ℕ) (hi : i ≤ r-i) : (p^i).choose (B*p^(r-i)-1) = 0 := by
    apply Nat.choose_eq_zero_of_lt
    have := Nat.pow_le_pow_right hp.pos hi
    have := hlarge i
    have := hpos i
    omega
  have residue (i : ℕ) (hi : r-i < i) (hir : i < r) :
      (p^i).choose (B*p^(r-i)-1) ≡ p^i [MOD p^(i+1)] := by
    apply leading p i (p^i) (B*p^(r-i)) hp dvd_rfl
    · exact hB.mul ((hp.odd_of_ne_two (by omega)).pow)
    · have := hlarge i
      have := hpos (r-i)
      omega
    · calc
        B * p^(r-i) ≤ p * p^(r-i) := Nat.mul_le_mul_right _ hlt.le
        _ = p^(r-i+1) := (pow_succ' p _).symm
        _ ≤ p^i := Nat.pow_le_pow_right hp.pos hi
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : r-i ≠ 0)) _
  -- The middle index is the only possible contributor at order m.
  have hmid : m ∈ Icc 1 r := mem_Icc.mpr (by omega)
  refine (Nat.sum_modEq_single (a := m) (fun h => (h hmid).elim) ?_).trans ?_
  · intro i hi hne
    obtain ⟨_, hir⟩ := mem_Icc.mp hi
    by_cases h : i ≤ r-i
    · rw [vanish i h]
    have hgt : m+1 ≤ i := by omega
    rcases hir.eq_or_lt with he | hlt'
    · subst i
      rw [Nat.sub_self, pow_zero, mul_one]
      exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p hgt).trans (neg_endpoint p r B hp hlo hlt))
    · have hmod := (residue i (by omega) hlt').of_dvd
        (pow_dvd_pow p (show m+1 ≤ i+1 by omega))
      exact hmod.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p hgt))
  · split
    · exact residue m (by omega) (by omega)
    · rw [vanish m (by omega)]

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H3 :=
  negsum OMA.R_oeis_a268298_R1_H2_R1.leading
