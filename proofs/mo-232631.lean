import OMAStatements.S_mo_232631
import Mathlib

namespace R232631

open OMA.S_mo_232631

lemma degree_add (ρ ν : Part) : degree (ρ + ν) = degree ρ + degree ν := by
  unfold degree
  rw [Multiset.map_add, Multiset.sum_add]

lemma card_le_degree (ρ : Part) : Multiset.card ρ ≤ degree ρ := by
  induction ρ using Multiset.induction_on with
  | empty => simp [degree]
  | cons a s ih =>
    simp only [degree, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ih ⊢
    have := a.pos
    omega

lemma z_pos (ρ : Part) : 0 < z ρ := by
  unfold z
  apply Finset.prod_pos
  intro i _
  have hi : (0 : ℚ) < (i : ℚ) := by exact_mod_cast i.pos
  exact mul_pos (pow_pos hi _) (by exact_mod_cast Nat.factorial_pos _)

lemma scale_ne (ρ : Part) : scale ρ ≠ 0 := by
  unfold scale
  exact div_ne_zero (mul_ne_zero (by positivity) (by positivity)) (z_pos ρ).ne'

end R232631

open OMA.S_mo_232631 in
theorem OMA.solution : type_of% @OMA.S_mo_232631.main := by
  intro α hα m k A B hA hB inner outer skew hin hout hskew ν hν
  have hsupp : inner.support = A.support := by
    ext ρ
    simp only [Finsupp.mem_support_iff, hin]
    exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (R232631.scale_ne ρ) h⟩
  have hpsν : psNorm α ν ≠ 0 := mul_ne_zero (R232631.z_pos ν).ne' (pow_ne_zero _ hα)
  have hsk : skew ν =
      (∑ ρ ∈ A.support, inner ρ * (outer (ρ + ν) * psNorm α (ρ + ν))) / psNorm α ν := by
    rw [eq_div_iff hpsν, hskew ν, hsupp]
  rw [hsk, div_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  have hdρ := hA ρ hρ
  rw [hin, hout]
  have hc1 := R232631.card_le_degree ρ
  rw [hdρ] at hc1
  have hc2 := R232631.card_le_degree ν
  rw [hν] at hc2
  obtain ⟨e1, he1⟩ : ∃ e, m = e + Multiset.card ρ := ⟨m - Multiset.card ρ, by omega⟩
  obtain ⟨e2, he2⟩ : ∃ e, k = e + Multiset.card ν := ⟨k - Multiset.card ν, by omega⟩
  have hs' : scale (ρ + ν) = (m + k).factorial * 2 ^ (e1 + e2) / z (ρ + ν) := by
    unfold scale
    rw [R232631.degree_add, hdρ, hν, Multiset.card_add]
    rw [show m + k - (Multiset.card ρ + Multiset.card ν) = e1 + e2 by omega]
  have hsν : scale ν = k.factorial * 2 ^ e2 / z ν := by
    unfold scale
    rw [hν, show k - Multiset.card ν = e2 by omega]
  have h2m : (2 : ℚ) ^ m = 2 ^ e1 * 2 ^ Multiset.card ρ := by rw [he1, pow_add]
  have hzρν := (R232631.z_pos (ρ + ν)).ne'
  have hzν := (R232631.z_pos ν).ne'
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  unfold psNorm
  rw [Multiset.card_add, hsν, hs', h2m, div_pow]
  field_simp
  ring
