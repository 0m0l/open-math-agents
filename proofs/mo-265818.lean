import OMAStatements.S_mo_265818
import Mathlib
-- Credit: @pankajarm
namespace OMA.R265818
open OMA.S_mo_265818

lemma mem_range_iff {E : Type*} [Group E] (G : Subgroup E) (hG : G.Normal) (x : E) :
    ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) ↔ x ∈ G := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    have h : IsConj (a : E) x := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj]; exact hc
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    rw [← hc]; exact hG.conj_mem _ a.2 c
  · intro hx
    exact ⟨ConjClasses.mk ⟨x, hx⟩, rfl⟩

lemma odd_mem {E : Type*} [Group E] [Finite E] (G : Subgroup E) (h2 : G.index = 2) (x : E)
    (hx : Odd (orderOf x)) : x ∈ G := by
  obtain ⟨k, hk⟩ := hx
  have hsq : ∀ y : E, y ^ 2 ∈ G := fun y => Subgroup.sq_mem_of_index_two h2 y
  have : x = (x ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, show (k + 1) * 2 = orderOf x + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  rw [this]; exact hsq _

end OMA.R265818

theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G h2
  have hN : G.Normal := Subgroup.normal_of_index_eq_two h2
  have key : OMA.S_mo_265818.outerColumns G = (Set.range (ConjClasses.map G.subtype))ᶜ := by
    ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    simp only [OMA.S_mo_265818.outerColumns, Set.mem_image, Set.mem_compl_iff,
      OMA.R265818.mem_range_iff G hN]
    constructor
    · rintro ⟨y, hy, hyx⟩ hx
      have h : IsConj y x := by rw [← ConjClasses.mk_eq_mk_iff_isConj]; exact hyx
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      apply hy
      have := hN.conj_mem _ hx c⁻¹
      rw [← hc] at this; simpa [mul_assoc] using this
    · intro hx; exact ⟨x, hx, rfl⟩
  refine ⟨key, fun x hx => ?_⟩
  have hm := OMA.R265818.odd_mem G h2 x hx
  rw [key]
  exact ⟨(OMA.R265818.mem_range_iff G hN x).mpr hm, fun h => h ((OMA.R265818.mem_range_iff G hN x).mpr hm)⟩
