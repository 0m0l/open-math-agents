import OMAStatements.S_mo_402946
import Mathlib
open OMA.S_mo_402946
namespace Solution
noncomputable def e {n : ℕ} (h : 4 ≤ n) (i : Fin 4) : E n := Pi.single (Fin.castLE h i) 1
lemma eind {n : ℕ} (h : 4 ≤ n) : LinearIndependent ℝ (e h) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun f : E n => f (Fin.castLE h i)) hc
  have heq (j k : Fin 4) : Fin.castLE h j = Fin.castLE h k ↔ j = k := by
    simp only [Fin.ext_iff, Fin.coe_castLE]
  simpa [e, Pi.single_apply, heq] using he
lemma ve {n : ℕ} (h : 4 ≤ n) (A : J n) (i j : Fin 4) :
    vort A (e h) i j = A (e h i) (Fin.castLE h j) - A (e h j) (Fin.castLE h i) := by
  classical
  simp [vort, e, Finset.sum_sub_distrib, Pi.single_apply]
noncomputable def a {n : ℕ} (h : 4 ≤ n) : J n :=
  ContinuousLinearMap.pi (fun k => if k = Fin.castLE h 1 then ContinuousLinearMap.proj (Fin.castLE h 0)
    else if k = Fin.castLE h 3 then ContinuousLinearMap.proj (Fin.castLE h 2) else 0)
lemma pe {n : ℕ} (h : 4 ≤ n) : pf (a h) (e h) = 1 := by
  classical
  simp [pf, ve, a, e, Pi.single_apply, Fin.ext_iff]
end Solution

theorem OMA.solution : type_of% @OMA.S_mo_402946.main := by
  classical
  constructor
  · intro n hn F ⟨x, v, hv, hp⟩
    have hd := hv.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hd
    omega
  · intro n hn
    let v := Solution.e hn
    let A := Solution.a hn
    let U : Set (J n) := {B | pf B v ≠ 0}
    refine ⟨A, U, A.contDiff, ?_, ?_, ?_⟩
    · have hc : Continuous (fun B : J n => pf B v) := by
        unfold pf vort
        fun_prop
      exact isOpen_ne.preimage hc
    · change pf (fderiv ℝ A 0) v ≠ 0
      rw [A.fderiv]
      rw [Solution.pe]
      norm_num
    · intro G hG hU
      exact ⟨0, v, Solution.eind hn, hU⟩
