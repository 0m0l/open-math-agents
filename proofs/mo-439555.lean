import OMAStatements.S_mo_439555
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_439555

theorem OMA.solution : type_of% @OMA.S_mo_439555.main := by
  intro n hn t ht
  dsimp only
  let μ := gaussianReal 0 1
  let P := Measure.pi (fun _ : Fin (n+1) => μ)
  let E (i : Fin (n+1)) : Set (Fin (n+1) → ℝ) := {x | ∀ j, j ≠ i → t < x i - x j}
  have hu : gapTail n t = ⋃ i, E i := by ext x; simp [gapTail,E]
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁ := hx j (Ne.symm hij)
    have h₂ := hy i hij
    linarith
  have hm (i : Fin (n+1)) : MeasurableSet (E i) := by
    simp only [E, setOf_forall]; measurability
  have hv (i : Fin (n+1)) : P (E i) = ∫⁻ z, (μ (Iio (z-t)))^n ∂μ := by
    let S : Set (ℝ × (Fin n → ℝ)) := {p | ∀ j, p.2 j < p.1-t}
    have hs : MeasurableSet S := by simp only [S,setOf_forall]; measurability
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    have he : E i = e ⁻¹' S := by
      ext x
      change (∀ j, j ≠ i → t < x i - x j) ↔ ∀ j : Fin n, x (i.succAbove j) < x i-t
      constructor
      · intro h j; have := h _ (i.succAbove_ne j); linarith
      · intro h j hj
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        have := h k; linarith
    rw [he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measure_preimage hs.nullMeasurableSet, Measure.prod_apply hs]
    apply lintegral_congr
    intro z
    have hset : Prod.mk z ⁻¹' S = Set.univ.pi (fun _ : Fin n => Iio (z-t)) := by ext y; simp [S,Set.mem_pi]
    rw [hset, Measure.pi_pi]; simp
  change P (gapTail n t) = _
  rw [hu, measure_iUnion hd hm, tsum_fintype]
  simp [hv, μ, nsmul_eq_mul]
