import OMAStatements.S_mo_346972
import Mathlib

namespace OMA.S_mo_346972.Aux

lemma cnt2 (c : ZMod 2) :
    (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ c)).card + 1 ≤ N 2 2 := by
  fin_cases c <;> decide +kernel

lemma cnt3 (c : ZMod 3) :
    (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ c)).card + 1 ≤ N 3 2 := by
  fin_cases c <;> decide +kernel

lemma gen {q : ℕ} [NeZero q] (hq : ∀ c : ZMod q,
    (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod q) => A.det ≠ c)).card + 1 ≤ N q 2)
    (h1 : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod q) => A.det ≠ 1)).card + 1 = N q 2) :
    IsLeast {m : ℕ | Covers (ZMod q) 2 m} (N q 2) := by
  constructor
  · intro Q hQ c
    by_contra h
    push Not at h
    have hsub : Q ⊆ Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod q) => A.det ≠ c) := by
      intro A hA; simpa using h A hA
    have := Finset.card_le_card hsub
    have := hq c
    omega
  · intro m hm
    by_contra hlt
    push Not at hlt
    have := hm (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod q) => A.det ≠ 1)) (by omega) 1
    obtain ⟨A, hA, h⟩ := this
    simp at hA
    exact hA h

lemma e2 : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) => A.det ≠ 1)).card + 1 = N 2 2 := by
  decide +kernel

lemma e3 : (Finset.univ.filter (fun A : Matrix (Fin 2) (Fin 2) (ZMod 3) => A.det ≠ 1)).card + 1 = N 3 2 := by
  decide +kernel

end OMA.S_mo_346972.Aux

theorem OMA.solution : type_of% @OMA.S_mo_346972.main :=
  ⟨OMA.S_mo_346972.Aux.gen OMA.S_mo_346972.Aux.cnt2 OMA.S_mo_346972.Aux.e2, OMA.S_mo_346972.Aux.gen OMA.S_mo_346972.Aux.cnt3 OMA.S_mo_346972.Aux.e3⟩
