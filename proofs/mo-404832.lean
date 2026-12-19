import OMAStatements.S_mo_404832
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_mo_404832

namespace OMA.P_mo_404832

def chk (x : Computation) : Bool :=
  (x.2.1 == (decide (x.1 % 2 = 0) && decide ((x.1 / 2).unpair.1 < (x.1 / 2).unpair.2)))

theorem chk_primrec : Primrec chk := by
  have hm : Primrec (fun x : Computation => x.1 % 2) :=
    Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)
  have hd : Primrec (fun x : Computation => x.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have h1 : Primrec (fun x : Computation => decide (x.1 % 2 = 0)) :=
    Primrec.eq.decide.comp hm (Primrec.const 0)
  have h2 : Primrec (fun x : Computation =>
      decide ((x.1 / 2).unpair.1 < (x.1 / 2).unpair.2)) :=
    Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.unpair.comp hd))
      (Primrec.snd.comp (Primrec.unpair.comp hd))
  have h3 := Primrec.and.comp h1 h2
  exact Primrec.beq.comp (Primrec.fst.comp Primrec.snd) h3

theorem diag_iff (c : ℕ) :
    Diagram (@LT.lt ℕ _) (Fin.elim0 : Fin 0 → ℕ) c ↔
      (c % 2 = 0 ∧ (c / 2).unpair.1 < (c / 2).unpair.2) := by
  unfold Diagram
  by_cases h : c % 2 = 0
  · simp [h]
  · simp [h]

end OMA.P_mo_404832

open OMA.P_mo_404832 in
theorem OMA.solution : type_of% @OMA.S_mo_404832.main := by
  refine ⟨inferInstance, ?_, chk, chk_primrec.to_comp, ?_⟩
  · refine ⟨inferInstance, ?_⟩
    intro a b n named hab hinf
    exact absurd (Set.finite_Icc a b) hinf
  · intro input
    constructor
    · refine ⟨(decide (input % 2 = 0) && decide ((input / 2).unpair.1 < (input / 2).unpair.2)),
        [], ?_, by simp⟩
      simp [chk]
    · intro bit trace h _
      rw [diag_iff]
      simp only [chk, beq_iff_eq] at h
      rw [h]
      simp
