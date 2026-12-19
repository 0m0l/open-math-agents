import OMAStatements.S_mo_306788
import Mathlib

namespace OMA.P306788
open OMA.S_mo_306788

lemma rq_mk {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (r : R) :
    restrictQuotient h (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r := rfl

lemma gen {R : Type*} [CommRing R] (A B : Ideal R) :
    let diagonal := (restrictQuotient (inf_le_left : A ⊓ B ≤ A)).prod
      (restrictQuotient (inf_le_right : A ⊓ B ≤ B))
    let difference := (restrictQuotient (le_sup_left : A ≤ A ⊔ B)).coprod
      (-(restrictQuotient (le_sup_right : B ≤ A ⊔ B)))
    Function.Injective diagonal ∧ Function.Exact diagonal difference ∧
      Function.Surjective difference := by
  intro diagonal difference
  have hd : ∀ r, diagonal (Ideal.Quotient.mk _ r) =
      (Ideal.Quotient.mk A r, Ideal.Quotient.mk B r) := fun r => rfl
  have he : ∀ r s, difference (Ideal.Quotient.mk A r, Ideal.Quotient.mk B s) =
      Ideal.Quotient.mk (A ⊔ B) (r - s) := by
    intro r s
    simp only [difference, AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply, rq_mk,
      sub_eq_add_neg, map_add, map_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hd, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_inf.mpr hx
  · rintro ⟨a, b⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [he, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨α, hα, β, hβ, hab⟩ := Submodule.mem_sup.mp h
      refine ⟨Ideal.Quotient.mk _ (r - α), ?_⟩
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq]
      constructor
      · simpa using A.neg_mem hα
      · have : r - α - s = β := by linear_combination -hab
        rw [this]
        exact hβ
    · rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at hx
      have : r - s = -(t - r) + (t - s) := by ring
      rw [this]
      exact Submodule.add_mem_sup (A.neg_mem hx.1) hx.2
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(Ideal.Quotient.mk A r, Ideal.Quotient.mk B 0), by rw [he, sub_zero]⟩

end OMA.P306788

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U
  exact OMA.P306788.gen _ _
