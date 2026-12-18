import OMAStatements.S_mo_204401
import Mathlib

-- Disproof: F = ZMod 3, n = 2, G = the invertible upper triangular matrices. The generated
-- algebra lies in the upper triangular matrices, while the double centralizer is all of M_2:
-- C(G) is the scalars (from diag(1,2) and the unipotent !![1,1;0,1]).

namespace P_mo_204401

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)

/-- The invertible upper triangular matrices. -/
def B : Subgroup (GL (Fin 2) (ZMod 3)) where
  carrier := {g | g.val 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]; ring
  one_mem' := by simp
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    have h := g.mul_inv
    have e10 := congrFun (congrFun h 1) 0
    have e11 := congrFun (congrFun h 1) 1
    simp only [mul_apply, Fin.sum_univ_two, hg, zero_mul, zero_add, one_apply] at e10 e11
    norm_num at e10 e11
    rcases e10 with h' | h'
    · rw [h', zero_mul] at e11; exact absurd e11 (by decide)
    · simpa using h'

/-- The upper triangular matrices as a subalgebra. -/
def UT : Subalgebra (ZMod 3) M where
  carrier := {m | m 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, mul_apply, Fin.sum_univ_two] at *
    rw [ha, hb]; ring
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b : M) 1 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  algebraMap_mem' := by
    intro c
    simp [Matrix.algebraMap_eq_diagonal]

lemma mem_B (g : GL (Fin 2) (ZMod 3)) : g ∈ B ↔ g.val 1 0 = 0 := by
  rfl

lemma mem_UT (m : M) : m ∈ UT ↔ m 1 0 = 0 := by
  rfl

def D : GL (Fin 2) (ZMod 3) :=
  ⟨!![1, 0; 0, 2], !![1, 0; 0, 2], by decide, by decide⟩

def U : GL (Fin 2) (ZMod 3) :=
  ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩

def E : M := !![0, 0; 1, 0]

lemma comm_E (Y : M) (hD : (D : M) * Y = Y * D) (hU : (U : M) * Y = Y * U) :
    Y * E = E * Y := by
  have d01 := congrFun (congrFun hD 0) 1
  have d10 := congrFun (congrFun hD 1) 0
  have u01 := congrFun (congrFun hU 0) 1
  simp [D, U, mul_apply, Fin.sum_univ_two] at d01 d10 u01
  have y01 : Y 0 1 = 0 := by
    have : (Y 0 1) * 1 = 0 := by linear_combination (-1 : ZMod 3) * d01 + (3 : ZMod 3) * Y 0 1
    simpa using this
  have y10 : Y 1 0 = 0 := by
    have : (Y 1 0) * 1 = 0 := by linear_combination d10 + (-3 : ZMod 3) * Y 1 0
    simpa using this
  have y : Y 0 0 = Y 1 1 := by linear_combination -u01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, mul_apply, Fin.sum_univ_two, y01, y10, y]

end P_mo_204401

open P_mo_204401 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204401.main) := by
  intro h
  have hh := h (ZMod 3) 2 B
  have hE : E ∈ Subalgebra.centralizer (ZMod 3) (Subalgebra.centralizer (ZMod 3)
      ((fun g : GL (Fin 2) (ZMod 3) => (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) '' (B : Set _)) :
        Set (Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro Y hY
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] at hY
    have hD := hY (D : M) ⟨D, (mem_B D).2 rfl, rfl⟩
    have hU := hY (U : M) ⟨U, (mem_B U).2 rfl, rfl⟩
    exact comm_E Y hD hU
  rw [← hh] at hE
  have hle : Algebra.adjoin (ZMod 3)
      ((fun g : GL (Fin 2) (ZMod 3) => (g : Matrix (Fin 2) (Fin 2) (ZMod 3))) '' (B : Set _)) ≤
        UT := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    exact (mem_UT _).2 ((mem_B g).1 hg)
  have := hle hE
  rw [mem_UT] at this
  exact absurd this (by decide)
