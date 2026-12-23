import OMAStatements.S_mo_377728
import Mathlib
open OMA.S_mo_377728 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377728.main) := by
  intro h
  let L : E2 →L[ℝ] E3 := (EuclideanSpace.proj (0:Fin 2)).smulRight (EuclideanSpace.single (0:Fin 3) (1:ℝ))
    + (EuclideanSpace.proj (1:Fin 2)).smulRight (EuclideanSpace.single (1:Fin 3) (1:ℝ))
  have hL : ∀ u, L u = !₂[u 0, u 1, 0] := by
    intro u; ext i; fin_cases i <;> simp [L]
  have key := h (fun p => L p) (fun _ => EuclideanSpace.single (2:Fin 3) (1:ℝ))
    L.contDiff contDiff_const ?_ ?_ ?_ ?_ ?_ 0 ?_
  · obtain ⟨r, hr, hq⟩ := key
    have := hq (EuclideanSpace.single 0 (r/2)) (by
      simp [dist_eq_norm, abs_of_pos hr]; linarith) (by
      intro u v; simp [second])
    have h0 := congrFun (congrArg (fun x : E2 => (x : Fin 2 → ℝ)) this) 0
    simp at h0; linarith
  · intro a b hab
    have := congrArg (fun x : E3 => x 0) hab
    have h1 := congrArg (fun x : E3 => x 1) hab
    simp only [hL] at this h1
    simp at this h1
    ext i; fin_cases i
    · exact this
    · exact h1
  · intro p u v
    have hd : fderiv ℝ (fun p => L p) p = L := L.fderiv
    rw [hd, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [L]
    try ring
  · intro p; simp [EuclideanSpace.norm_eq]
  · intro p u
    have hd : fderiv ℝ (fun p => L p) p = L := L.fderiv
    rw [hd, PiLp.inner_apply, Fin.sum_univ_three]
    simp [L]
  · intro p; simp [second]
  · intro u v; simp [second]
