import OMAStatements.S_mo_435770
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open OMA.S_mo_435770
open Set
open scoped ContinuousMap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435770.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 3)
  let e : E ≃ₜ ℂ × ℝ := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [E])).toHomeomorph
  let D : Set E := e ⁻¹' (Metric.ball (0 : ℂ) 1 ×ˢ univ)
  have hD : IsOpen D := (Metric.isOpen_ball.prod isOpen_univ).preimage e.continuous
  have m (x) : x ∈ Dᶜ ↔ 1 ≤ ‖(e x).1‖ := by simp [D]
  let u : D ≃ₜ Metric.ball (0 : E) 1 :=
    (e.sets rfl).trans ((Homeomorph.Set.prod _ _).trans
      (((Homeomorph.unitBall (E := ℂ)).symm.prodCongr (Homeomorph.Set.univ ℝ)).trans
        (e.symm.trans (Homeomorph.unitBall (E := E)))))
  have hc : IsPathConnected Dᶜ := by
    have : Dᶜ = (fun p : ℝ × ℝ × ℝ => e.symm (p.1 * Circle.exp p.2.1, p.2.2)) '' (Ici 1 ×ˢ univ) := by
      ext x
      rw [m]
      constructor
      · intro hx
        refine ⟨(‖(e x).1‖, (e x).1.arg, (e x).2), ⟨hx, trivial⟩, ?_⟩
        simp [Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        rw [e.apply_symm_apply]
        simpa [abs_of_nonneg (zero_le_one.trans (mem_Ici.mp hp))]
    rw [this]
    exact (((convex_Ici 1).prod convex_univ).isPathConnected ⟨(1, 0), by simp⟩).image (by fun_prop)
  have hh := h 3 le_rfl D hD ⟨u⟩ hc
  have := isPathConnected_iff_pathConnectedSpace.mp hc
  have : SimplyConnectedSpace ↥(Dᶜ : Set E) :=
    simply_connected_iff_loops_nullhomotopic.mpr ⟨this, fun x p => by
      have := hh x
      exact Quotient.eq.mp (Subsingleton.elim (α := FundamentalGroup _ x) ⟦p⟧ ⟦Path.refl x⟧)⟩
  have n (x : ↥(Dᶜ : Set E)) : (e x).1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ((m x).mp x.2))
  let r : C(↥(Dᶜ : Set E), Circle) :=
    ⟨fun x => ⟨(e x).1 / ‖(e x).1‖, by simp [Submonoid.unitSphere, n x]⟩,
      continuous_induced_rng.mpr (Continuous.div (by fun_prop) (by fun_prop) (by simpa using n))⟩
  let i : C(Circle, ↥(Dᶜ : Set E)) :=
    ⟨fun z => ⟨e.symm (z, 0), (m _).mpr (by rw [e.apply_symm_apply]; exact (Circle.norm_coe z).ge)⟩, by fun_prop⟩
  have ri (z : Circle) : r (i z) = z := by
    apply Circle.ext
    change (e (e.symm (z, 0))).1 / (‖(e (e.symm (z, 0))).1‖ : ℂ) = z
    rw [e.apply_symm_apply, Circle.norm_coe, Complex.ofReal_one, div_one]
  let g : C(unitInterval, ℝ) := ⟨fun s => 2 * Real.pi * s, by fun_prop⟩
  let c : Path (1 : Circle) 1 :=
    ⟨⟨fun s => Circle.exp (g s), by fun_prop⟩, by simp [g], by simp [g]⟩
  have H := ((SimplyConnectedSpace.paths_homotopic (c.map i.continuous) (Path.refl _)).map r)
  have k : ((c.map i.continuous).map r.continuous).toContinuousMap = c.toContinuousMap := by
    ext1; exact ri _
  have k' : ((Path.refl (i 1)).map r.continuous).toContinuousMap = .const _ 1 := by
    ext1; exact ri _
  have H' : c.toContinuousMap.HomotopicRel (.const _ 1) {0, 1} := by
    rw [← k, ← k']; exact H
  have cov := Circle.isAddQuotientCoveringMap_exp.isCoveringMap
  have a : g = cov.liftPath c 0 (by simp) :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, by simp [g]⟩
  have b : .const _ 0 = cov.liftPath (.const _ 1) 0 (by simp) :=
    (cov.eq_liftPath_iff' _).mpr ⟨by ext; simp, rfl⟩
  have := cov.liftPath_apply_one_eq_of_homotopicRel H' 0 (by simp) (by simp)
  simpa [g, Real.pi_ne_zero] using
    (DFunLike.congr_fun a 1).trans (this.trans (DFunLike.congr_fun b 1).symm)
