import OMAStatements.S_mo_377728
import Mathlib

namespace OMA.P_mo_377728
open OMA.S_mo_377728

noncomputable def L : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

lemma L0 (u : E2) : L u 0 = u 0 := by simp [L]
lemma L1 (u : E2) : L u 1 = u 1 := by simp [L]
lemma L2 (u : E2) : L u 2 = 0 := by simp [L]

end OMA.P_mo_377728

open OMA.S_mo_377728 OMA.P_mo_377728 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro h
  let N : E2 → E3 := fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hsec : ∀ p u v, second L N p u v = 0 := by
    intro p u v
    simp [second, N]
  have hL : ∀ p, fderiv ℝ L p = L := fun p => L.fderiv
  obtain ⟨r, hr, hq⟩ := h L N L.contDiff contDiff_const
    (by
      intro u v huv
      ext i
      fin_cases i
      · have := congrArg (fun w : E3 => w 0) huv
        simpa [L0] using this
      · have := congrArg (fun w : E3 => w 1) huv
        simpa [L1] using this)
    (by
      intro p u v
      rw [hL]
      simp [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three, L0, L1, L2])
    (by intro p; simp [N])
    (by
      intro p u
      rw [hL]
      simp [N, PiLp.inner_apply, Fin.sum_univ_three, L2])
    (by intro p; simp [hsec])
    0 (hsec 0) 
  have key := hq (EuclideanSpace.single (0 : Fin 2) (r / 2)) (by
    rw [dist_zero_right, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith) (hsec _)
  have := congrArg (fun w : E2 => w 0) key
  simp at this
  linarith
