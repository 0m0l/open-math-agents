import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1_H2_R1.H1 := by
  intro S b
  simp only [Finset.eventually_all]
  intro j _ k _
  filter_upwards [eventually_gt_atTop (j-k).natAbs] with N hN
  have hn : 0 < N := by omega
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have e : Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) + (b:ℂ)) / N) *
      conj (Complex.exp (2 * Real.pi * Complex.I * ((k:ℂ) + (b:ℂ)) / N)) =
      Complex.exp (((j-k:ℤ):ℂ) * c / N) := by
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp only [map_ofNat,map_div₀,map_mul,map_add,map_natCast,map_intCast,Complex.conj_ofReal,
      Complex.conj_I,Int.cast_sub]
    unfold c
    congr 1
    ring
  rw [e]
  split_ifs with h
  · subst k
    simp
  let z := Complex.exp (((j-k:ℤ):ℂ) * c / N)
  have he : z ^ N = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0)]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hz : z ≠ 1 := by
    intro hz
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hz
    have d : ((j-k:ℤ):ℂ) = (m:ℂ) * N := by
      apply mul_right_cancel₀ hc
      rw [div_eq_iff (by exact_mod_cast hn.ne' : (N:ℂ) ≠ 0) |>.mp hm]
      unfold c
      ring
    have g : j-k = m * (N:ℤ) := by exact_mod_cast d
    have hm0 : m ≠ 0 := by intro h0; rw [h0,zero_mul] at g; omega
    rw [g,Int.natAbs_mul,Int.natAbs_natCast] at hN
    exact (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left N (Int.natAbs_pos.mpr hm0))) hN
  exact (mul_eq_zero.mp ((geom_sum_mul z N).trans (sub_eq_zero.mpr he))).resolve_right
    (sub_ne_zero.mpr hz)
