import OMAStatements.S_mo_433232
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

open OMA.S_mo_433232
open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433232.main) := by
  intro h
  let e : ULift E ≃ₜ E := Homeomorph.ulift
  letI : ChartedSpace E (ULift E) := e.symm.chartedSpace
  let F : Set (ULift E) := {x | x.down 0 = 0 ∧ -1 < x.down 1}
  let G : Set (ULift E) := {x | x.down 1 = 0}
  have hU : IsOpen {x : ULift E | -1 < x.down 1} := isOpen_lt (by fun_prop) (by fun_prop)
  let c := e.toOpenPartialHomeomorph.restrOpen _ hU
  have hF : InCoordinatePlane c F 0 := fun y hy => and_iff_left hy.2
  have hG : InCoordinatePlane c G 1 := fun _ _ => Iff.rfl
  have hc : ∀ x ∈ F, x ∈ c.source := fun x hx => ⟨trivial, hx.2⟩
  let v : ULift E := ⟨PiLp.single 2 1 2⟩
  have hempty : ((· + (1 : ℝ) • v) '' F) ∩ G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨y, hy, rfl⟩, hx⟩
    have := hy.2
    simp [G, v] at hx
    linarith
  obtain ⟨b, hb, -, hbF, hbG⟩ := h _ F G (fun x hx => ⟨c, hc x hx, hF⟩)
    (fun x _ => ⟨(e.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 3) 1)).toHomeomorph).toOpenPartialHomeomorph, trivial, fun _ _ => Iff.rfl⟩)
    (fun x hx => ⟨c, hc x hx.1, hF, hG⟩)
    ⟨fun t => Homeomorph.addRight ((t : ℝ) • v), by ext x; simp,
      show Continuous (fun p : unitInterval × ULift E => p.2 + (p.1 : ℝ) • v) by fun_prop,
      show Continuous (fun p : unitInterval × ULift E => p.2 + -((p.1 : ℝ) • v)) by fun_prop,
      fun x hx => (hempty.subset hx).elim, by
        have : Nonempty ↥(F ∩ G) := ⟨⟨0, by simp [F, G]⟩⟩
        change ENat.card (ConnectedComponents ↥(((· + (1 : ℝ) • v) '' F) ∩ G)) < ENat.card _
        rw [hempty, (ENat.card_eq_zero_iff_empty _).2
          (ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance)]
        exact ENat.card_pos⟩
  let q (t : ℝ) : E := !₂[0, Real.cos t, Real.sin t]
  have hq t : ‖q t‖ = 1 := by simp [q, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  let a (t : ℝ) : Ball := ⟨q t, by simp [hq]⟩
  have hmem (t : ℝ) : b (a t) ∈ F ∩ G := by
    have hs : (a t : E) ∈ Metric.sphere 0 1 := by simp [a, hq]
    exact ⟨hbF ⟨a t, ⟨hs, le_rfl⟩, rfl⟩, hbG ⟨a t, ⟨hs, le_rfl⟩, rfl⟩⟩
  let f (t : ℝ) := (b (a t)).down 2 - (b (a (t + Real.pi))).down 2
  have hf : Continuous f := by
    have := hb.continuous
    fun_prop
  have hp : f Real.pi = -f 0 := by
    have : a (Real.pi + Real.pi) = a 0 := by simp [a, q, ← two_mul]
    simp only [f, this, zero_add, neg_sub]
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hf.continuousOn
    (show (0 : ℝ) ∈ uIcc (f 0) (f Real.pi) by simpa [hp, mem_uIcc] using le_total (f 0) 0)
  have he : q t = q (t + Real.pi) := by
    refine congrArg Subtype.val (hb.injective (e.injective (PiLp.ext fun i => ?_)) : a t = a _)
    fin_cases i
    · exact (hmem t).1.1.trans (hmem _).1.1.symm
    · exact (hmem t).2.trans (hmem _).2.symm
    · exact sub_eq_zero.mp ht
  have hc := congrArg (· 1) he
  have hs := congrArg (· 2) he
  simp [q] at hc hs
  nlinarith [Real.sin_sq_add_cos_sq t]
