import OMAStatements.S_mo_71789
import Mathlib

open CategoryTheory Limits Filter
open scoped ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT h
  let Z := AddCommGrpCat.of ℤ
  let F : ℕ ⥤ AddCommGrpCat :=
    { obj := fun _ => Z
      map := fun {i j} _ => if i = j then 𝟙 Z else 0
      map_id := by simp
      map_comp := by
        intro i j k f g
        have := leOfHom f
        have := leOfHom g
        split_ifs <;> simp_all <;> omega }
  let c : Cocone F := { pt := 0, ι := 0 }
  have hc : IsColimit c := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro s j
      have hw := s.w (homOfLE (Nat.le_succ j))
      simpa [F] using hw
    · intro s m _
      exact (isZero_zero AddCommGrpCat).eq_of_src _ _
  have ht := h F c hc
  have hn : Z ≠ c.pt := by
    intro he
    have hz : IsZero Z := he ▸ isZero_zero AddCommGrpCat
    have hh : 𝟙 Z = 0 := hz.eq_of_src _ _
    have hh' := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hh
    change (1 : ℤ) = 0 at hh'
    omega
  have hev : ∀ᶠ n : ℕ in atTop, F.obj n ∈ ({Z} : Set AddCommGrpCat)ᶜ := ht (isOpen_compl_singleton.mem_nhds (show c.pt ∈ ({Z} : Set AddCommGrpCat)ᶜ from fun e => hn e.symm))
  obtain ⟨n, hmem⟩ := Filter.Eventually.exists hev
  exact hmem rfl
