import OMAStatements.S_mo_483541
import Mathlib

namespace OMA.W3010.mo483541

open OMA.S_mo_483541

/-- The one-component curve with all branch points distinct and finite. -/
def curveC (m : ℕ) : Gluing 1 (Option (Fin m)) :=
  fun a => (0, some ((Encodable.encode a : ℕ) : ℂ))

lemma curveC_inj (m : ℕ) : Function.Injective (curveC m) := by
  intro a b h
  simp only [curveC, Prod.mk.injEq, Option.some.injEq, Nat.cast_inj, true_and] at h
  exact Encodable.encode_injective h

lemma semistable_C (m : ℕ) : Semistable (curveC m) := by
  refine ⟨by norm_num, curveC_inj m, ?_, ?_⟩
  · intro i j
    have : i = j := Subsingleton.elim _ _
    subst this
    exact Relation.ReflTransGen.refl
  · intro i
    refine ⟨(none, false), (none, true), by simp, ?_, ?_⟩
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _

lemma insert_inj (m : ℕ) : Function.Injective (insertBridge (curveC m)) := by
  intro a b h
  rcases a with ⟨(_ | (_ | e)), (_ | _)⟩ <;> rcases b with ⟨(_ | (_ | f)), (_ | _)⟩ <;>
    simp_all [insertBridge, oldPoint, curveC, Fin.ext_iff]

lemma semistable_D (m : ℕ) : Semistable (insertBridge (curveC m)) := by
  refine ⟨by norm_num, insert_inj m, ?_, ?_⟩
  · have h01 : Adjacent (insertBridge (curveC m)) 0 1 :=
      ⟨some none, false, by simp [insertBridge, oldPoint, curveC], by rfl⟩
    have h10 : Adjacent (insertBridge (curveC m)) 1 0 :=
      ⟨some none, true, by rfl, by simp [insertBridge, oldPoint, curveC]⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h10
    · exact Relation.ReflTransGen.refl
  · intro i
    fin_cases i
    · exact ⟨(some none, false), (none, false), by simp,
        by simp [insertBridge, oldPoint, curveC], by simp [insertBridge, oldPoint, curveC]⟩
    · exact ⟨(some none, true), (none, true), by simp, by rfl, by rfl⟩

theorem aux : ∀ g : ℕ, 0 < g →
    ∃ (r m : ℕ) (C : Gluing r (Option (Fin m)))
      (D : Gluing (r + 1) (Option (Option (Fin m)))),
      Semistable C ∧ Semistable D ∧
      genus C = (g : ℤ) ∧ genus D = (g : ℤ) ∧
      ¬ Nonempty (Fin r ≃ Fin (r + 1)) ∧
      D = insertBridge C ∧ IsSmooth D (bridgeMark r) := by
  intro g hg
  refine ⟨1, g - 1, curveC (g - 1), insertBridge (curveC (g - 1)), semistable_C _,
    semistable_D _, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [genus, Fintype.card_option, Fintype.card_fin]
    push_cast
    omega
  · simp only [genus, Fintype.card_option, Fintype.card_fin]
    push_cast
    omega
  · rintro ⟨e⟩
    have := Fintype.card_congr e
    simp at this
  · intro a
    rcases a with ⟨(_ | (_ | e)), (_ | _)⟩ <;>
      simp [insertBridge, oldPoint, curveC, bridgeMark]

end OMA.W3010.mo483541

theorem OMA.solution : type_of% @OMA.S_mo_483541.main := OMA.W3010.mo483541.aux
