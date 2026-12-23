import OMAStatements.S_arxiv_2510_27142
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2510_27142

lemma sinhFactor_inv (z : ℂˣ) : sinhFactor z⁻¹ = - sinhFactor z := by
  unfold sinhFactor
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  classical
  intro N hN lam μ k u q κ
  unfold nekrasov
  have hk : -(-k - 1) - 1 = k := by ring
  rw [hk]
  have ha (w : ℂˣ) : sinhFactor (u * w) = - sinhFactor (u⁻¹ * w⁻¹) := by
    simpa [mul_comm] using (sinhFactor_inv (u⁻¹ * w⁻¹))
  have hb (w : ℂˣ) : sinhFactor (u * w⁻¹) = - sinhFactor (u⁻¹ * w) := by
    simpa using ha w⁻¹
  conv_lhs =>
    lhs
    simp only [hb, Finset.prod_neg]
  conv_lhs =>
    rhs
    simp only [ha, Finset.prod_neg]
  rw [pow_add]
  ring
