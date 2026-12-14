import OMAStatements.S_mo_59634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59634.main) := by
  intro h
  have hbal : ∀ x : Fin 3 → ℝ, OMA.S_mo_59634.balanced (id : Fin 3 → Fin 3) x ↔
      (x 2 = x 0 ∧ x 0 = x 1) := by
    intro x
    unfold OMA.S_mo_59634.balanced
    constructor
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ t
      fin_cases t <;> simp [show (-1 : Fin 3) = 2 from rfl] <;> linarith
  have hfree : OMA.S_mo_59634.freeCoordinates (id : Fin 3 → Fin 3)
      (fun _ : Fin (3 + 1 - 3) => (0 : Fin 3)) := by
    refine ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun y => ?_⟩
    refine ⟨fun _ => y 0, ⟨(hbal _).2 ⟨rfl, rfl⟩, fun i => ?_⟩, ?_⟩
    · exact congrArg y (Subsingleton.elim (α := Fin 1) 0 i)
    · rintro x ⟨hx, hc⟩
      obtain ⟨h0, h1⟩ := (hbal x).1 hx
      have := hc 0
      funext j
      fin_cases j <;> simp <;> linarith
  have key := h 3 3 id Function.surjective_id _ hfree
  have hsub : OMA.S_mo_59634.region (id : Fin 3 → Fin 3)
      (fun _ : Fin (3 + 1 - 3) => (0 : Fin 3)) ⊆ Set.Icc 0 1 := by
    rintro y ⟨x, hx, -, hc⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hc i]; exact hx.1 0
    · rw [← hc i]; exact hx.2 0
  have hvol : MeasureTheory.volume.real (OMA.S_mo_59634.region (id : Fin 3 → Fin 3)
      (fun _ : Fin (3 + 1 - 3) => (0 : Fin 3))) ≤ 1 := by
    calc _ ≤ MeasureTheory.volume.real (Set.Icc (0 : Fin (3 + 1 - 3) → ℝ) 1) :=
          MeasureTheory.measureReal_mono hsub (by
            rw [Real.volume_Icc_pi]; simp)
      _ = 1 := by
          rw [MeasureTheory.measureReal_def, Real.volume_Icc_pi]; simp
  have hpi := Real.pi_lt_four
  have hpos := Real.pi_pos
  have hl : (1 : ℝ) < (6 * (((3 : ℕ) : ℝ) - 1) / (Real.pi * ((3 : ℕ) : ℝ))) ^
      ((((3 : ℕ) : ℝ) - 1) / 2) := by
    norm_num
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith
