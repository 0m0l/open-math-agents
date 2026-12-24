import OMAStatements.S_mo_483541
import Mathlib

namespace OMA.P_mo_483541
open OMA.S_mo_483541

def code {m : ℕ} : Option (Fin m) → Bool → ℕ
  | none, b => b.toNat
  | some k, b => 2 * k.val + 2 + b.toNat

theorem code_inj {m : ℕ} (o o' : Option (Fin m)) (b b' : Bool) (h : code o b = code o' b') :
    o = o' ∧ b = b' := by
  rcases o with _ | k <;> rcases o' with _ | k' <;> cases b <;> cases b' <;>
    simp [code] at h ⊢ <;> omega

def C (m : ℕ) : Gluing 1 (Option (Fin m)) := fun a => (0, some (code a.1 a.2 : ℂ))

theorem C_inj (m : ℕ) : Function.Injective (C m) := by
  rintro ⟨o, b⟩ ⟨o', b'⟩ h
  simp only [C, Prod.mk.injEq, Option.some.injEq, Nat.cast_inj, true_and] at h
  obtain ⟨h1, h2⟩ := code_inj o o' b b' h
  subst h1 h2; rfl

theorem C_semistable (m : ℕ) : Semistable (C m) := by
  refine ⟨Nat.one_pos, C_inj m, fun i j => ?_, fun i => ?_⟩
  · rw [Subsingleton.elim i j]
  · exact ⟨(none, false), (none, true), by simp, by simp [C, Subsingleton.elim i 0],
      by simp [C, Subsingleton.elim i 0]⟩

theorem D_inj (m : ℕ) : Function.Injective (insertBridge (C m)) := by
  rintro ⟨_ | _ | e, b⟩ ⟨_ | _ | e', b'⟩ h <;> cases b <;> cases b' <;>
    simp [insertBridge, oldPoint, C, code] at h ⊢ <;>
    first | omega | exact Fin.ext (by omega) | (norm_cast at h <;> omega)

end OMA.P_mo_483541

/-- One rational component with g self-nodes (one chosen); inserting a bridge gives two components, same genus. -/
theorem OMA.solution : type_of% @OMA.S_mo_483541.main := by
  open OMA.S_mo_483541 OMA.P_mo_483541 in
  intro g hg
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  refine ⟨1, m, C m, insertBridge (C m), C_semistable m, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · have h01 : Adjacent (insertBridge (C m)) 0 1 := ⟨some none, false, rfl, rfl⟩
    have h10 : Adjacent (insertBridge (C m)) 1 0 := ⟨some none, true, rfl, rfl⟩
    refine ⟨by norm_num, D_inj m, fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
      · exact Relation.ReflTransGen.single h10
      · exact Relation.ReflTransGen.refl
    · fin_cases i
      · exact ⟨(some none, false), (none, false), by simp, rfl, rfl⟩
      · exact ⟨(some none, true), (none, true), by simp, rfl, rfl⟩
  · simp [genus]
  · simp [genus]; ring
  · rintro ⟨e⟩
    have := Fintype.card_congr e
    simp at this
  · rintro ⟨_ | _ | e, b⟩ <;> cases b <;> simp [insertBridge, oldPoint, bridgeMark, C]
