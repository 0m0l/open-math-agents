import OMAStatements.S_mo_337903
import Mathlib

namespace OMA.P337903

open OMA.S_mo_337903 CartanMatrix

noncomputable section

abbrev MM := Matrix (Fin 4) (Fin 4) (ZMod 2)

instance : LieRing MM := LieRing.ofAssociativeRing

instance : LieAlgebra ℤ MM := LieAlgebra.ofAssociativeAlgebra

def eM : Fin 3 → MM := ![!![0,0,0,0;0,0,0,0;1,0,0,0;0,0,0,0], !![0,0,0,1;0,0,1,0;0,0,0,0;0,0,0,0],
  !![0,0,0,0;0,0,0,0;0,0,0,0;0,1,0,0]]

def fM : Fin 3 → MM := ![!![0,0,1,0;0,0,0,0;0,0,0,0;0,0,0,0], !![0,0,0,0;0,0,0,0;0,1,0,0;0,0,0,0],
  !![0,0,0,0;0,0,0,1;0,0,0,0;0,0,0,0]]

def hM : Fin 3 → MM := ![!![1,0,0,0;0,0,0,0;0,0,1,0;0,0,0,0], !![0,0,0,0;0,1,0,0;0,0,1,0;0,0,0,0],
  !![0,0,0,0;0,1,0,0;0,0,0,0;0,0,0,1]]

def gen : Generators (Fin 3) → MM
  | .H i => hM i
  | .E i => eM i
  | .F i => fM i

/-- In any Lie ring, the Serre relations of type `A₃` force `2 [b,[a,[b,c]]] = 0`. -/
theorem two_torsion {L : Type*} [LieRing L] (a b c : L) (hac : ⁅a, c⁆ = 0)
    (hba : ⁅b, ⁅b, a⁆⁆ = 0) (hbc : ⁅b, ⁅b, c⁆⁆ = 0) :
    ⁅b, ⁅a, ⁅b, c⁆⁆⁆ + ⁅b, ⁅a, ⁅b, c⁆⁆⁆ = 0 := by
  have h1 := leibniz_lie a b ⁅b, c⁆
  rw [hbc, lie_zero] at h1
  have h2 := leibniz_lie a b c
  rw [hac, lie_zero, add_zero] at h2
  have h3 := leibniz_lie b ⁅a, b⁆ c
  have h4 : ⁅b, ⁅a, b⁆⁆ = 0 := by rw [← lie_skew a b, lie_neg, hba, neg_zero]
  rw [h4, zero_lie, zero_add, ← h2] at h3
  rw [← h3] at h1
  exact h1.symm

theorem sl_torsion_free (v : LieAlgebra.SpecialLinear.sl (Fin 4) ℤ) (h : v + v = 0) : v = 0 := by
  apply Subtype.ext
  ext i j
  have := congrArg (fun w : LieAlgebra.SpecialLinear.sl (Fin 4) ℤ => w.val i j) h
  simp at this
  simpa using this

abbrev FL := FreeLieAlgebra ℤ (Generators (Fin 3))

def g : FL →ₗ⁅ℤ⁆ MM := FreeLieAlgebra.lift ℤ gen

theorem g_of (x : Generators (Fin 3)) : g (FreeLieAlgebra.of ℤ x) = gen x :=
  FreeLieAlgebra.lift_of_apply gen x

theorem ideal_le : Relations.toIdeal ℤ A3 ≤ g.ker := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro x (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
    ⟨⟨i, j⟩, rfl⟩)
  all_goals
    show g _ = 0
    fin_cases i <;> fin_cases j <;>
    simp [Relations.HH, Relations.EF, Relations.HE, Relations.HF, Relations.adE, Relations.adF,
      Function.uncurry, A3, g_of, gen, Ring.lie_def] <;> decide

abbrev EE (i : Fin 3) : FL := FreeLieAlgebra.of ℤ (Generators.E i)

theorem adE_mem (i j : Fin 3) : Relations.adE ℤ A3 (i, j) ∈ Relations.toIdeal ℤ A3 :=
  LieSubmodule.subset_lieSpan (Or.inl (Or.inr ⟨_, rfl⟩))

theorem rel02 : ⁅EE 0, EE 2⁆ ∈ Relations.toIdeal ℤ A3 := by
  have h := adE_mem 0 2
  simpa [Relations.adE, Function.uncurry, A3] using h

theorem rel10 : ⁅EE 1, ⁅EE 1, EE 0⁆⁆ ∈ Relations.toIdeal ℤ A3 := by
  have h := adE_mem 1 0
  simpa [Relations.adE, Function.uncurry, A3] using h

theorem rel12 : ⁅EE 1, ⁅EE 1, EE 2⁆⁆ ∈ Relations.toIdeal ℤ A3 := by
  have h := adE_mem 1 2
  simpa [Relations.adE, Function.uncurry, A3] using h

def XX : FL := ⁅EE 1, ⁅EE 0, ⁅EE 1, EE 2⁆⁆⁆

theorem gXX : g XX ≠ 0 := by
  simp only [XX, EE, LieHom.map_lie, g_of, gen, Ring.lie_def]
  decide

abbrev QQ := FL ⧸ Relations.toIdeal ℤ A3

abbrev qm (x : FL) : QQ := LieSubmodule.Quotient.mk x

theorem qXX : qm XX + qm XX = 0 := by
  have h := two_torsion (qm (EE 0)) (qm (EE 1)) (qm (EE 2))
    (by rw [← LieSubmodule.Quotient.mk_bracket]; exact LieSubmodule.Quotient.mk_eq_zero'.mpr rel02)
    (by rw [← LieSubmodule.Quotient.mk_bracket, ← LieSubmodule.Quotient.mk_bracket]
        exact LieSubmodule.Quotient.mk_eq_zero'.mpr rel10)
    (by rw [← LieSubmodule.Quotient.mk_bracket, ← LieSubmodule.Quotient.mk_bracket]
        exact LieSubmodule.Quotient.mk_eq_zero'.mpr rel12)
  simpa only [XX, LieSubmodule.Quotient.mk_bracket] using h

end

end OMA.P337903

open OMA.S_mo_337903 CartanMatrix OMA.P337903 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337903.main) := by
  rintro ⟨φ⟩
  let q : Matrix.ToLieAlgebra ℤ A3 := qm XX
  have hq : q + q = 0 := qXX
  have h1 : φ q = 0 := sl_torsion_free _ (by rw [← map_add, hq, map_zero])
  have h2 : q = 0 := by simpa using h1
  have h3 : XX ∈ Relations.toIdeal ℤ A3 := LieSubmodule.Quotient.mk_eq_zero'.mp h2
  exact gXX (ideal_le h3)
