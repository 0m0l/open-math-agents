import OMAStatements.S_arxiv_2504_21204
import Mathlib

open OMA.S_arxiv_2504_21204 Finset

private def value (x : ℂ) := -8 - 16*x^2 - 8*x^4 - 8*x^5 - 16*x^6 - 8*x^7 - 8*x^8 - 16*x^9 - 8*x^10 - 8*x^11 - 16*x^13

private lemma four : root 4 = Complex.I := by
  unfold root
  convert Complex.exp_pi_div_two_mul_I using 2 <;> push_cast <;> ring

private lemma fourTerms (q : ℕ) (hq : 1 ≤ q) (hn : q < 15) :
    mixedTerm 2 7 2 0 q - mixedTerm 2 7 8 0 q = value ((root 15)^q) := by
  let z := root 15
  let x := z ^ q
  have hz : IsPrimitiveRoot z 15 := Complex.isPrimitiveRoot_exp 15 (by decide)
  have hx15 : x^15 = 1 := by
    dsimp [x]; rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hne : x ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) hn
  have hsum : (∑ i ∈ range 15, x^i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,hx15,sub_self]
  have hx : 1 + x + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 + x^13 + x^14 = 0 := by
    simpa [sum_range_succ] using hsum
  have xi : x⁻¹ = x^14 := inv_eq_of_mul_eq_one_right (by simpa [←pow_succ'] using hx15)
  have xi2 : (x^2)⁻¹ = x^13 := inv_eq_of_mul_eq_one_right (by simpa [←pow_add] using hx15)
  have xi8 : (x^8)⁻¹ = x^7 := inv_eq_of_mul_eq_one_right (by simpa [←pow_add] using hx15)
  have hi0 : (2 - (x+x^14))⁻¹ = (7 / 15) - (2 / 5)*x^2 - (11 / 15)*x^3 - x^4 - (6 / 5)*x^5 - (4 / 3)*x^6 - (7 / 5)*x^7 - (7 / 5)*x^8 - (4 / 3)*x^9 - (6 / 5)*x^10 - x^11 - (11 / 15)*x^12 - (2 / 5)*x^13 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-(1 / 15) - (2 / 5)*x - (1 / 3)*x^2 - (4 / 15)*x^3 - (1 / 5)*x^4 - (2 / 15)*x^5 - (1 / 15)*x^6 + (1 / 15)*x^8 + (2 / 15)*x^9 + (1 / 5)*x^10 + (4 / 15)*x^11 + (1 / 3)*x^12 + (2 / 5)*x^13) * hx
  have hi1 : (x+x^14)⁻¹ = -1 - x^3 - x^4 - x^7 - x^8 - x^11 - x^12 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-1 + x^2 - x^4 + x^6 - x^8 + x^10 - x^12) * hx
  have hi2 : (-2 - (x+x^14))⁻¹ = -7 - 6*x^2 - x^3 - 5*x^4 - 2*x^5 - 4*x^6 - 3*x^7 - 3*x^8 - 4*x^9 - 2*x^10 - 5*x^11 - x^12 - 6*x^13 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (13 - 6*x + 5*x^2 - 4*x^3 + 3*x^4 - 2*x^5 + x^6 - x^8 + 2*x^9 - 3*x^10 + 4*x^11 - 5*x^12 + 6*x^13) * hx
  have hq1 : pair (root 15) q = x + x^14 := by change x + x⁻¹ = _; rw [xi]
  have hq2 : pair (root 15) (2*q) = x^2 + x^13 := by
    unfold pair; rw [Nat.mul_comm 2 q, pow_mul]; change x^2+(x^2)⁻¹ = _; rw [xi2]
  have hq8 : pair (root 15) (8*q) = x^8 + x^7 := by
    unfold pair; rw [Nat.mul_comm 8 q, pow_mul]; change x^8+(x^8)⁻¹ = _; rw [xi8]
  unfold mixedTerm
  simp only [show (2:ℕ)^2=4 by decide, show (2:ℕ)*7+1=15 by decide, hq1,hq2,hq8,four]
  norm_num [sum_range_succ,pair,Complex.I_pow_three,Complex.I_sq]
  simp only [div_eq_mul_inv,hi0,hi1,hi2,value]
  change _ = -8 - 16*x^2 - 8*x^4 - 8*x^5 - 16*x^6 - 8*x^7 - 8*x^8 - 16*x^9 - 8*x^10 - 8*x^11 - 16*x^13
  linear_combination (8 - 8*x + (112 / 15)*x^2 - (112 / 15)*x^3 + (8 / 5)*x^4 + (8 / 3)*x^5 + (56 / 15)*x^6 + (16 / 3)*x^7 - (32 / 15)*x^8 + (24 / 5)*x^9 - (64 / 15)*x^10 + (8 / 3)*x^11 - (32 / 5)*x^12) * hx

private lemma certificate : (∑ q ∈ Ico 1 15, value ((root 15)^q)) = 0 := by
  let z := root 15
  have hz : IsPrimitiveRoot z 15 := Complex.isPrimitiveRoot_exp 15 (by decide)
  have hs (k : ℕ) (hk : 0 < k) (hlt : k < 15) : (∑ q ∈ Ico 1 15, (z^q)^k) = -1 := by
    have hr : z^k ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) hlt
    have hzero : (∑ q ∈ range 15, (z^k)^q) = 0 := by
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hr)
      rw [geom_sum_mul,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self]
    simp_rw [←pow_mul, Nat.mul_comm _ k, pow_mul]
    rw [sum_Ico_eq_sub _ (by decide : 1 ≤ 15), hzero]; simp
  change (∑ q ∈ Ico 1 15, value (z^q)) = 0
  simp only [value,sum_add_distrib,sum_sub_distrib,←mul_sum,←Finset.mul_sum]
  norm_num [hs, Nat.card_Ico]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro h
  have he := h 2 7 0 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs : (∑ q ∈ Ico 1 15, mixedTerm 2 7 2 0 q) = ∑ q ∈ Ico 1 15, mixedTerm 2 7 8 0 q := by
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib, ←certificate]
    exact sum_congr rfl fun q hq => fourTerms q (mem_Ico.mp hq).1 (mem_Ico.mp hq).2
  apply (by decide : (2:ℕ) ≠ 8) (he ?_)
  unfold apsInvariant
  simp only [show 2*7+1=15 by decide,hs,pow_mul,show (-1:ℂ)^2=1 by norm_num,show (-1:ℂ)^8=1 by norm_num,one_pow]

