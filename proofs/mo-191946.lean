import OMAStatements.S_mo_191946
import Mathlib

open OMA.S_mo_191946

def OMA.wP : Equiv.Perm (Fin 4) := ⟨![1,3,0,2], ![2,0,3,1], by decide, by decide⟩

def OMA.sa : FreeSlot OMA.wP := ⟨(0,0), by decide⟩
def OMA.sb : FreeSlot OMA.wP := ⟨(0,1), by decide⟩
def OMA.sc : FreeSlot OMA.wP := ⟨(2,1), by decide⟩

def OMA.Ym : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 2 then 1 else 0

open OMA

lemma OMA.ech_eq (x : FreeSlot wP → ℂ) : echelonMatrix wP x =
    !![x sa, x sb, 1, 0; 1, 0, 0, 0; 0, x sc, 0, 1; 0, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma OMA.fwd (x : FreeSlot wP → ℂ) (hx : x ∈ springerIntersection Ym wP) :
    x sa * x sc = 0 := by
  obtain ⟨U, hU, h⟩ := hx
  rw [ech_eq] at h
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  have u11 := hU 1 1 le_rfl
  have u21 := hU 2 1 (by decide)
  have u31 := hU 3 1 (by decide)
  simp [Matrix.mul_apply, Fin.sum_univ_four, Ym, u11, u21, u31] at h01 h11
  rw [h11]; rcases h01 with h | h <;> simp [h]

lemma OMA.mem (x : FreeSlot wP → ℂ) (hx : x sa * x sc = 0) :
    x ∈ springerIntersection Ym wP := by
  refine ⟨!![0, x sc, 0, 1; 0, 0, 0, 0; 0, 0, 0, -x sa; 0, 0, 0, 0], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · rw [ech_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Ym, hx]

def OMA.P1 : FreeSlot wP → ℂ := fun s => if s.1 = (0,0) then 1 else 0
def OMA.P2 : FreeSlot wP → ℂ := fun s => if s.1 = (2,1) then 1 else 0

lemma OMA.notaff : ¬ IsAffineSpace (springerIntersection Ym wP) := by
  rintro ⟨d, f, g, h1, h2⟩
  have hprod : g sa * g sc = 0 := by
    apply MvPolynomial.funext; intro y
    have := fwd _ (h2 y).1
    simpa using this
  rcases mul_eq_zero.mp hprod with h | h
  · have := congrFun (h1 P1 (mem P1 (by simp [P1, sa, sc]))) sa
    simp only [h, map_zero] at this
    simp [P1, sa] at this
  · have := congrFun (h1 P2 (mem P2 (by simp [P2, sa, sc]))) sc
    simp only [h, map_zero] at this
    simp [P2, sc] at this

theorem OMA.solution : type_of% @OMA.S_mo_191946.main := by
  refine ⟨4, Ym, wP, ?_, ⟨0, mem 0 (by simp)⟩, notaff⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [Ym] <;> revert hij <;> decide
