import OMAReductions.R_oeis_a302174_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a302174_R1_H2_R1_H3_R1.H2 := by
  intro p x y hp hx hy hxo hyo hxy
  obtain ⟨b, hb⟩ := hp.nat_add_dvd_pow_add_pow x y
  have hsum : (b : ℤ) = ∑ i ∈ Finset.range p, (x : ℤ)^i * (-(y : ℤ))^(p-1-i) := by
    apply mul_right_cancel₀ (show (x : ℤ) + y ≠ 0 by omega)
    rw [mul_comm (b : ℤ)]
    have hg := geom_sum₂_mul (x : ℤ) (-(y : ℤ)) p
    rw [hp.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at hg
    rw [hg]
    exact_mod_cast hb.symm
  have hm : b ≡ p*x^(p-1) [MOD x+y] := by
    have hz : -(y : ℤ) ≡ (x : ℤ) [ZMOD (x : ℤ) + y] := by
      rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [hsum]
    calc
      _ ≡ ∑ _i ∈ Finset.range p, (x : ℤ)^(p-1) [ZMOD (x : ℤ) + y] := by
        apply Int.ModEq.sum
        intro i hi
        have hit := Finset.mem_range.mp hi
        have h := (hz.pow (p-1-i)).mul_left ((x : ℤ)^i)
        rwa [← pow_add, Nat.add_sub_of_le (show i ≤ p-1 by omega)] at h
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨b, hb, ?_, ?_⟩
  · rw [Nat.odd_iff]
    exact Eq.trans (hm.of_dvd (hxo.add_odd hyo).two_dvd) (Nat.odd_iff.mp (hp.mul hxo.pow))
  · calc
      _ = Nat.gcd (x+y) (p*x^(p-1)) := by
        rw [Nat.gcd_rec (x+y) b, Nat.gcd_rec (x+y) (p*x^(p-1)),
          show b % (x+y) = p*x^(p-1) % (x+y) from hm]
      _ = _ := Nat.Coprime.gcd_mul_right_cancel_right _ ((Nat.coprime_self_add_right.mpr hxy).pow_left _)
