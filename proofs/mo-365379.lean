import OMAStatements.S_mo_365379
import Mathlib

-- Problem: mo-365379
-- Upstream: https://mathoverflow.net/questions/365379
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.glJoined {n : ℕ} (x : OMA.S_mo_365379.MatUnit ℂ n) :
    Nonempty (Path x (⟨1, isUnit_one⟩ : OMA.S_mo_365379.MatUnit ℂ n)) := by
  classical
  let g : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => 1 + z • (x.1 - 1)
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    1 + (Polynomial.X : Polynomial ℂ) • (x.1 - 1).map Polynomial.C
  have hev : ∀ z, M.det.eval z = (g z).det := by
    intro z
    have h := RingHom.map_det (Polynomial.evalRingHom z) M
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    ext i j
    by_cases hij : i = j
    · simp [M, g, hij]
    · simp [M, g, hij]
      exact mul_comm _ _
  have hM : M.det ≠ 0 := by
    intro h
    have h0 := hev 0
    simp [h, g] at h0
  let S : Set ℂ := {z | M.det.eval z = 0}
  have hS : S.Countable := by
    refine (Set.Finite.subset (M.det.roots.toFinset.finite_toSet) ?_).countable
    intro z hz
    have hz' : M.det.eval z = 0 := hz
    simpa [hM] using hz'
  have hP : IsPathConnected Sᶜ :=
    hS.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hu : ∀ z : (Sᶜ : Set ℂ), IsUnit (g z.1) := by
    intro z
    rw [Matrix.isUnit_iff_isUnit_det, ← hev, isUnit_iff_ne_zero]
    exact z.2
  have h1 : (1 : ℂ) ∈ Sᶜ := by
    change ¬ (M.det.eval 1 = 0)
    rw [hev]
    have := (Matrix.isUnit_iff_isUnit_det _).1 x.2
    simpa [g] using this.ne_zero
  have h0 : (0 : ℂ) ∈ Sᶜ := by
    change ¬ (M.det.eval 0 = 0)
    rw [hev]
    simp [g]
  let f : (Sᶜ : Set ℂ) → OMA.S_mo_365379.MatUnit ℂ n := fun z => ⟨g z.1, hu z⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  obtain ⟨p⟩ := (hP.joinedIn 1 h1 0 h0).joined_subtype
  exact ⟨(p.map hf).cast (Subtype.ext (by simp [f, g])) (Subtype.ext (by simp [f, g]))⟩

theorem OMA.classZero (x : OMA.S_mo_365379.Generator ℂ) :
    OMA.S_mo_365379.classOf x = 0 := by
  obtain ⟨n, x⟩ := x
  obtain ⟨p⟩ := OMA.glJoined x
  refine (QuotientAddGroup.eq_zero_iff _).2 ?_
  have a := AddSubgroup.subset_closure (OMA.S_mo_365379.K11Relation.homotopy x _ p)
  have b := AddSubgroup.subset_closure (OMA.S_mo_365379.K11Relation.identity (R := ℂ) n)
  have c := AddSubgroup.add_mem _ a b
  rw [sub_add_cancel] at c
  exact c

theorem OMA.solution : type_of% @OMA.S_mo_365379.main := by
  intro A _
  refine ⟨0, fun x => ?_, ?_⟩
  · rw [OMA.classZero]; rfl
  · ext x; simp
