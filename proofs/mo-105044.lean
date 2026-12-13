import OMAStatements.S_mo_105044
import Mathlib

theorem Yanti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : E)
    (η : OMA.S_mo_105044.Form (E × ℝ) (n + 2)) :
    OMA.S_mo_105044.contract v (OMA.S_mo_105044.timePart η) =
      -OMA.S_mo_105044.timePart (OMA.S_mo_105044.contract (v, 0) η) := by
  ext m
  simp [OMA.S_mo_105044.contract, OMA.S_mo_105044.timePart]
  have hs : ∀ w : Fin (n + 2) → E × ℝ, η (w ∘ Equiv.swap 0 1) = -η w :=
    fun w => η.toAlternatingMap.map_swap w (Fin.zero_ne_one)
  rw [← hs]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · simp
  · simp
  · have h0 : (k.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := by
      intro h; exact Fin.succ_ne_zero k (Fin.succ_injective _ (by simpa using h))
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E _ _ _ M _ _ _ n ω X hω x
  unfold OMA.S_mo_105044.homotopy
  have hi : IntervalIntegrable (fun t => OMA.S_mo_105044.timePart (ω x t)) MeasureTheory.volume 0 1 :=
    (OMA.S_mo_105044.timePart.continuous.comp (hω x)).intervalIntegrable 0 1
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext t
  exact Yanti (show E from X x) (ω x t)
