import OMAStatements.S_mo_186199
import Mathlib

open OMA.S_mo_186199

theorem OMA.solution : type_of% @OMA.S_mo_186199.main := by
  intro n d h0 hs ht
  classical
  let F : {v : Board d // Admissible d v} → Quotient (shiftSetoid d) :=
    fun v => Quotient.mk _ ⟨fun i => (v.1 i).val, v.2.1⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      obtain ⟨c, hc⟩ := Quotient.exact h
      obtain ⟨i0, hi0⟩ := hv.2
      obtain ⟨i1, hi1⟩ := hw.2
      have e0 := hc i0
      have e1 := hc i1
      simp only at e0 e1
      have hc0 : c = 0 := by omega
      apply Subtype.ext
      funext i
      apply Fin.ext
      have h3 : ((v i).val : ℤ) = ((w i).val : ℤ) + c := hc i
      show (v i).val = (w i).val
      omega
    · intro q
      induction q using Quotient.inductionOn with
      | h t =>
        obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ t.1 Finset.univ_nonempty
        have hle : ∀ i, t.1 i - t.1 j0 < bound d + 1 := by
          intro i
          have h1 := (t.2 i j0).1
          have h2 : d i j0 ≤ bound d :=
            Finset.le_sup (f := fun p : I n × I n => d p.1 p.2) (Finset.mem_univ (i, j0))
          omega
        let v : Board d := fun i => ⟨t.1 i - t.1 j0, hle i⟩
        have hadm : Admissible d v := by
          refine ⟨fun i j => ?_, ⟨j0, by simp [v]⟩⟩
          have h1 := t.2 i j
          have hi := hj0 i (Finset.mem_univ _)
          have hj := hj0 j (Finset.mem_univ _)
          simp only [v]
          omega
        refine ⟨⟨v, hadm⟩, Quotient.sound ⟨-(t.1 j0 : ℤ), fun i => ?_⟩⟩
        have hi := hj0 i (Finset.mem_univ _)
        simp only [v]
        omega
  rw [← Nat.card_eq_of_bijective F hbij, Nat.card_eq_fintype_card, Fintype.card_subtype, answer]
