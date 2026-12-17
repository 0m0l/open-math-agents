import OMAStatements.S_mo_402946
import Mathlib

namespace OMA.H402946
open OMA.S_mo_402946

lemma vort_single {n : ℕ} (A : J n) (c : Fin 4 → Fin n) (i j : Fin 4) :
    vort A (fun l => Pi.single (c l) 1) i j = A (Pi.single (c i) 1) (c j) - A (Pi.single (c j) 1) (c i) := by
  simp [vort, Pi.single_apply, Finset.sum_sub_distrib]

theorem X : type_of% @OMA.S_mo_402946.main := by
  refine ⟨fun n hn F ⟨x, v, hv, _⟩ => ?_, fun n hn => ?_⟩
  · have := hv.fintype_card_le_finrank
    simp at this
    omega
  · let c : Fin 4 → Fin n := fun i => Fin.castLE hn i
    have hc : Function.Injective c := Fin.castLE_injective hn
    let M : Matrix (Fin n) (Fin n) ℝ := fun a b =>
      if a = c 1 ∧ b = c 0 then 1 else if a = c 3 ∧ b = c 2 then 1 else 0
    let A : J n := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
    let v : Fin 4 → E n := fun l => Pi.single (c l) 1
    have hA : ∀ a b, A (Pi.single b 1) a = M a b := by
      intro a b
      simp [A, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    have hpf : pf A v ≠ 0 := by
      have hne : ∀ i j : Fin 4, i ≠ j → c i ≠ c j := fun i j h e => h (hc e)
      simp only [pf, v, vort_single, hA, M]
      have h10 := hne 1 0 (by decide)
      have h01 := hne 0 1 (by decide)
      have h02 := hne 0 2 (by decide)
      have h20 := hne 2 0 (by decide)
      have h03 := hne 0 3 (by decide)
      have h30 := hne 3 0 (by decide)
      have h12 := hne 1 2 (by decide)
      have h21 := hne 2 1 (by decide)
      have h13 := hne 1 3 (by decide)
      have h31 := hne 3 1 (by decide)
      have h23 := hne 2 3 (by decide)
      have h32 := hne 3 2 (by decide)
      simp [h10, h01, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32]
    refine ⟨fun x => A x, {B | pf B v ≠ 0}, A.contDiff, ?_, ?_, ?_⟩
    · apply isOpen_ne_fun _ continuous_const
      unfold pf vort
      fun_prop
    · show pf (fderiv ℝ (fun x => A x) 0) v ≠ 0
      rw [show (fun x => A x) = ⇑A from rfl, A.fderiv]
      exact hpf
    · intro G _ hG
      refine ⟨0, v, ?_, hG⟩
      have := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp c hc
      convert this using 1
      funext l
      simp [v]
end OMA.H402946

theorem OMA.solution : type_of% @OMA.S_mo_402946.main := OMA.H402946.X
