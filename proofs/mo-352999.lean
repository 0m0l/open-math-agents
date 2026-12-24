import OMAStatements.S_mo_352999
import Mathlib
namespace OMA.S_mo_352999
open scoped Manifold ContDiff

theorem lie : LieAddGroup 𝓘(ℝ, ZeroModel) ∞ ℤ :=
  { toIsManifold := IsManifold.of_discreteTopology _
    contMDiff_add := contMDiff_of_discreteTopology
    contMDiff_neg := contMDiff_of_discreteTopology }

theorem all_sol (f : ℤ → ℤ) : IsSolution intExp f :=
  ⟨contMDiff_of_discreteTopology, rfl⟩

theorem not_open_single (f0 : Solutions intExp) : ¬ IsOpen ({f0} : Set (Solutions intExp)) := by
  intro h
  rw [isOpen_induced_iff] at h
  obtain ⟨t, ht, hte⟩ := h
  have hf0 : f0.val ∈ t := by
    have : f0 ∈ Subtype.val ⁻¹' t := by rw [hte]; rfl
    exact this
  rw [isOpen_pi_iff] at ht
  obtain ⟨I, u, hu, hsub⟩ := ht f0.val hf0
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset I
  let g : ℤ → ℤ := Function.update f0.val k (f0.val k + 1)
  have hg : g ∈ t := by
    apply hsub
    intro a ha
    have hak : a ≠ k := fun e => hk (e ▸ ha)
    simp only [g, Function.update_of_ne hak]
    exact (hu a ha).2
  have : (⟨g, all_sol g⟩ : Solutions intExp) ∈ Subtype.val ⁻¹' t := hg
  rw [hte, Set.mem_singleton_iff] at this
  have := congrFun (congrArg Subtype.val this) k
  simp [g] at this

theorem no_chart (n : ℕ) : ¬ Nonempty (ChartedSpace (Fin n → ℝ) (Solutions intExp)) := by
  rintro ⟨cs⟩
  let f0 : Solutions intExp := ⟨id, all_sol id⟩
  let e := chartAt (Fin n → ℝ) f0
  have hf0 : f0 ∈ e.source := mem_chart_source _ _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    apply not_open_single f0
    have : e.source = {f0} := by
      apply Set.Subsingleton.eq_singleton_of_mem _ hf0
      intro x hx y hy
      apply e.injOn hx hy
      exact Subsingleton.elim _ _
    rw [← this]
    exact e.open_source
  · have hopen : IsOpen e.target := e.open_target
    have hc : e f0 ∈ e.target := e.map_source hf0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hc
    let c := e f0
    let v : Fin n → ℝ := fun _ => r / 2
    have hv : c + v ∈ Metric.ball c r := by
      rw [Metric.mem_ball]
      have : dist (c + v) c ≤ r / 2 := by
        rw [dist_pi_le_iff (by positivity)]
        intro i
        simp only [Pi.add_apply, v, Real.dist_eq, add_sub_cancel_left]
        rw [abs_of_pos (by positivity)]
      linarith
    have hcb : c ∈ Metric.ball c r := Metric.mem_ball_self hr
    have hpre : IsPreconnected (e.symm '' Metric.ball c r) :=
      (convex_ball c r).isPreconnected.image _ (e.continuousOn_symm.mono hball)
    have hss := hpre.subsingleton
    have heq : e.symm c = e.symm (c + v) := hss ⟨c, hcb, rfl⟩ ⟨c + v, hv, rfl⟩
    have := e.symm.injOn (hball hcb) (hball hv) heq
    have h0 := congrFun this ⟨0, hn⟩
    simp only [Pi.add_apply, v, left_eq_add] at h0
    linarith

end OMA.S_mo_352999

open OMA.S_mo_352999 in
open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_352999.main := by
  refine ⟨⟨lie, all_sol, no_chart⟩, ?_, ?_⟩
  · intro E M _ _ _ _ _ exponential hexp hall
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have hsol : IsSolution exponential (fun _ : M => x) := by
      refine ⟨contMDiff_const, ?_⟩
      funext v
      simp only [Function.comp_apply]
      have : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (fun _ : M => x) v = ⟨x, 0⟩ := by
        simp only [tangentMap, mfderiv_const]
        rfl
      rw [this, hexp]
    obtain ⟨g, -, hg⟩ := hall ⟨_, hsol⟩
    have := congrFun hg y
    exact hxy this
  · refine ⟨{ toFun := fun p => ⟨fun x => p.1 * x + p.2, by fun_prop, fun x v => by
                  have : deriv (fun x => p.1 * x + p.2) x = p.1 := by
                    rw [deriv_add_const, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
                  rw [this]; ring⟩
              invFun := fun f => (f.val 1 - f.val 0, f.val 0)
              left_inv := fun p => by ext <;> simp
              right_inv := fun f => by
                apply Subtype.ext
                funext x
                have h1 := f.2.2 0 x
                have h2 := f.2.2 0 1
                simp only [zero_add, mul_one] at h1 h2
                show (f.val 1 - f.val 0) * x + f.val 0 = f.val x
                rw [h1, h2]; ring
              continuous_toFun := by
                apply Continuous.subtype_mk
                apply continuous_pi
                intro x
                fun_prop
              continuous_invFun := by
                have h1 : Continuous fun f : RealSolutions => f.val 1 :=
                  (continuous_apply 1).comp continuous_subtype_val
                have h0 : Continuous fun f : RealSolutions => f.val 0 :=
                  (continuous_apply 0).comp continuous_subtype_val
                exact (h1.sub h0).prodMk h0 }, fun p x => rfl⟩
