import OMAStatements.S_mo_335008
import Mathlib

namespace MyProof
open OMA.S_mo_335008

def D : Diagram where
  stage i := {b | b = false ∨ (ofLex i).1 = 1}
  pointed i := Or.inl rfl
  inclusion := by
    intro i j hij b hb
    rcases hb with hb | hb
    · exact Or.inl hb
    · right
      have hf : (ofLex i).1 ≤ (ofLex j).1 := by
        change Prod.Lex (· < ·) (· ≤ ·) (ofLex i) (ofLex j) at hij
        cases hij with
        | left a b h => exact le_of_lt h
        | right a h => exact le_rfl
      have hj := (ofLex j).1.isLt
      rw [hb] at hf
      apply Fin.ext
      simp only [Fin.le_iff_val_le_val] at hf
      omega
  factorsAtSuccessor := by
    intro i b hb
    exact hb

def color : Quot (Transition D) → Bool :=
  Quot.lift (fun x : Vertex D => x.2.val) (fun _ _ h => h.2)

end MyProof

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨MyProof.D, ?_⟩
  intro h
  let v : OMA.S_mo_335008.Vertex MyProof.D :=
    ⟨toLex (1, 0), ⟨true, Or.inr rfl⟩⟩
  obtain ⟨x, hx⟩ := h (Quot.mk _ v)
  have he := congrArg MyProof.color hx
  change x.val = true at he
  have hp := x.property
  change x.val = false ∨ (0 : Fin 2) = 1 at hp
  rcases hp with hp | hp
  · rw [hp] at he
    cases he
  · exact absurd hp (by decide)
