import OMAStatements.S_mo_136858
import Mathlib

open MvPolynomial
open scoped MonomialOrder

namespace OMA.S_mo_136858

theorem nf {σ k A : Type} [Field k] [CommRing A] [Algebra k A] (v : σ → A)
    (m : MonomialOrder σ) (h : MvPolynomial σ k) :
    ∃ r : MvPolynomial σ k, aeval v r = aeval v h ∧ Reduced v m r ∧
      ∀ c ∈ r.support, c ≼[m] m.degree h := by
  classical
  let B : Set (MvPolynomial σ k) := {p | p ≠ 0 ∧ aeval v p = 0}
  have hB : ∀ b ∈ B, IsUnit (m.leadingCoeff b) := fun b hb =>
    isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr hb.1)
  obtain ⟨g, r, hdiv, hdeg, hrem⟩ := m.div_set hB h
  set lin := Finsupp.linearCombination (MvPolynomial σ k) (fun (b : B) ↦ (b : MvPolynomial σ k)) g
  have hlin : aeval v lin = 0 := by
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, smul_eq_mul, map_mul]
    exact Finset.sum_eq_zero (fun b _ => by rw [b.2.2, mul_zero])
  have hr : r = h - lin := by rw [hdiv]; ring
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hr, map_sub, hlin, sub_zero]
  · intro d hd p hp hpz
    exact hrem d hd p ⟨hp, hpz⟩
  · intro c hc
    by_contra hlt
    rw [not_le] at hlt
    apply (MvPolynomial.mem_support_iff.mp hc)
    rw [hr, MvPolynomial.coeff_sub, m.coeff_eq_zero_of_lt hlt, zero_sub, neg_eq_zero]
    simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [mul_comm]
    exact m.coeff_eq_zero_of_lt (lt_of_le_of_lt (hdeg b) hlt)


end OMA.S_mo_136858

open OMA.S_mo_136858

theorem OMA.solution : type_of% @OMA.S_mo_136858.main := by
  intro σ k A _ _ _ v m s f helim
  classical
  have uniq : ∀ r1 r2 : MvPolynomial σ k, aeval v r1 = aeval v f → aeval v r2 = aeval v f →
      Reduced v m r1 → Reduced v m r2 → r1 = r2 := by
    intro r1 r2 h1 h2 hr1 hr2
    by_contra hne
    have hp : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
    have hpz : aeval v (r1 - r2) = 0 := by rw [map_sub, h1, h2, sub_self]
    have hmem := (m.degree_mem_support_iff _).mpr hp
    rcases Finset.mem_union.mp (MvPolynomial.support_sub σ r1 r2 hmem) with h | h
    · exact hr1 _ h _ hp hpz le_rfl
    · exact hr2 _ h _ hp hpz le_rfl
  have hadj : Algebra.adjoin k (v '' s) = (MvPolynomial.supported k s).map (aeval v) := by
    rw [MvPolynomial.supported_eq_adjoin_X, ← Algebra.adjoin_image, Set.image_image]
    simp [MvPolynomial.aeval_X]
  obtain ⟨r, hr1, hr2, -⟩ := nf v m f
  refine ⟨r, ⟨hr1, hr2, ?_⟩, fun r' ⟨h1, h2, _⟩ => uniq r' r h1 hr1 h2 hr2⟩
  constructor
  · intro hmem
    rw [hadj, Subalgebra.mem_map] at hmem
    obtain ⟨g, hg, hga⟩ := hmem
    obtain ⟨r', hr1', hr2', hbd⟩ := nf v m g
    have hrr : r' = r := uniq r' r (hr1'.trans hga) hr1 hr2' hr2
    rw [← hrr]
    intro i hi
    rw [Finset.mem_coe, MvPolynomial.mem_vars_iff_mem_support] at hi
    obtain ⟨d, hd, hid⟩ := hi
    have hgs : (↑(m.degree g).support : Set σ) ⊆ s := by
      by_cases hg0 : g = 0
      · rw [hg0, m.degree_zero]; simp
      · intro j hj
        have hgsup := (m.degree_mem_support_iff g).mpr hg0
        have : j ∈ g.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨_, hgsup, hj⟩
        exact (MvPolynomial.mem_supported.mp hg) this
    exact helim d _ (hbd d hd) hgs hid
  · intro hvars
    rw [hadj, Subalgebra.mem_map]
    exact ⟨r, MvPolynomial.mem_supported.mpr hvars, hr1⟩
