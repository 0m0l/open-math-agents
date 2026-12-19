import OMAStatements.S_mo_353438
import Mathlib

/-!
Let `L z = (z.1 + dt * z.2, z.2)`, a continuous linear map, and `F z = L z + (a dt² / 2, a dt)`.
A direct computation shows that `F` advances every trajectory by `dt`; its column form is the
stated affine map, and its derivative at every point is `L`, whose matrix is the stated one.
Uniqueness: a trajectory passes through its initial state at time `0`, so the first condition
at `t = 0` determines the update at every state.
-/

open OMA.S_mo_353438 in
theorem OMA.solution : type_of% @OMA.S_mo_353438.main := by
  intro a dt
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ z, L z = (z.1 + dt * z.2, z.2) :=
    ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ) + dt • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ), fun z => rfl⟩
  have hcol : ∀ p q : ℝ, (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![p, q] =
      ![p + dt * q, q] := by
    intro p q
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp
  refine ⟨fun z => L z + (a * dt ^ 2 / 2, a * dt), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z₀ t
    show L (trajectory a z₀ t) + (a * dt ^ 2 / 2, a * dt) = trajectory a z₀ (t + dt)
    rw [hL]
    refine Prod.ext ?_ ?_
    · show z₀.1 + z₀.2 * t + a * t ^ 2 / 2 + dt * (z₀.2 + a * t) + a * dt ^ 2 / 2 =
        z₀.1 + z₀.2 * (t + dt) + a * (t + dt) ^ 2 / 2
      ring
    · show z₀.2 + a * t + a * dt = z₀.2 + a * (t + dt)
      ring
  · intro z
    show column (L z + (a * dt ^ 2 / 2, a * dt)) =
      (!![1, dt; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![z.1, z.2] +
        ![a * dt ^ 2 / 2, a * dt]
    rw [hL, hcol]
    funext i
    fin_cases i <;> rfl
  · intro z
    have hd : HasFDerivAt (fun z => L z + (a * dt ^ 2 / 2, a * dt)) L z :=
      L.hasFDerivAt.add_const _
    refine ⟨hd.differentiableAt, fun δ => ?_⟩
    rw [hd.fderiv, hL]
    exact (hcol δ.1 δ.2).symm
  · rintro G ⟨hG, -, -⟩
    funext z
    show G z = L z + (a * dt ^ 2 / 2, a * dt)
    have h := hG z 0
    have e1 : trajectory a z 0 = z := by
      refine Prod.ext ?_ ?_
      · show z.1 + z.2 * 0 + a * 0 ^ 2 / 2 = z.1
        ring
      · show z.2 + a * 0 = z.2
        ring
    rw [e1, zero_add] at h
    rw [h, hL]
    refine Prod.ext ?_ ?_
    · show z.1 + z.2 * dt + a * dt ^ 2 / 2 = z.1 + dt * z.2 + a * dt ^ 2 / 2
      ring
    · rfl
