import OMAReductions.R_oeis_a268298_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

/-- Of the positive terms, only the last index in the lower half
contributes to the leading residue. -/
private theorem possum
    (leading : ∀ p j n b : ℕ, p.Prime → p^j ∣ n → Odd b → 1 < b → b ≤ p^j →
      p ∣ b → n.choose (b-1) ≡ n [MOD p^(j+1)])
    (p B r m : ℕ) (hp : p.Prime) (hB : Odd B) (hlo : 3 ≤ B) (hlt : B < p)
    (hr : 2 ≤ r) (hm : m = (r+1)/2) :
    (∑ i ∈ Icc 1 r, (B*p^(r-i)).choose (p^i-1)) ≡ B*p^m [MOD p^(m+1)] := by
  have hop := hp.odd_of_ne_two (by omega)
  have low (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ r-i) :
      (B*p^(r-i)).choose (p^i-1) ≡ B*p^(r-i) [MOD p^(r-i+1)] :=
    leading p (r-i) _ _ hp (dvd_mul_left _ _) (hop.pow)
      (Nat.one_lt_pow (by omega) hp.one_lt) (Nat.pow_le_pow_right hp.pos hj)
      (dvd_pow_self p (by omega))
  have hmem : r-m ∈ Icc 1 r := mem_Icc.mpr (by omega)
  refine (Nat.sum_modEq_single (a := r-m) (fun h => (h hmem).elim) ?_).trans ?_
  · intro i hi hne
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    by_cases h : i < r-m
    · exact ((low i hi₁ (by omega)).of_dvd (pow_dvd_pow p (by omega))).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) B))
    · have hgap : B+2 ≤ p := by
        rw [Nat.odd_iff] at hop hB
        omega
      have hpow : 0 < p^(r-i) := pow_pos hp.pos _
      have hbound : (B+2)*p^(r-i) ≤ p^i := calc
        _ ≤ p*p^(r-i) := Nat.mul_le_mul_right _ hgap
        _ = p^(r-i+1) := (pow_succ' p (r-i)).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
      rw [add_mul] at hbound
      rw [Nat.choose_eq_zero_of_lt (by omega)]
  · have h := low (r-m) (by omega) (by omega)
    rwa [show r-(r-m) = m by omega] at h ⊢

theorem OMA.solution : OMA.R_oeis_a268298_R1_H2_R1.H1 :=
  possum OMA.R_oeis_a268298_R1_H2_R1.leading
