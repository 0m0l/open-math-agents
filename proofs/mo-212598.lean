import OMAStatements.S_mo_212598
import Mathlib

-- Problem: mo-212598
-- Upstream: https://mathoverflow.net/questions/212598
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Topology Bundle OMA.S_mo_212598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212598.main) := by
  intro h
  let u : Euc 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  let A : Set (Euc 1) := {-u, u}
  have hA : A.Finite := by simp [A]
  have hm : ManifoldPair A := by
    refine ⟨inferInstance, inferInstance, 1, 0, ⟨inferInstance⟩, ?_⟩
    intro x hx
    refine ⟨OpenPartialHomeomorph.ofSet (A \ {x})ᶜ
      (hA.sdiff.isClosed.isOpen_compl), AffineSubspace.mk' x ⊥, ?_, ?_, ?_⟩
    · change x ∉ A \ {x}
      simp
    · simp
    · intro y hy
      change y ∉ A \ {x} at hy
      change y ∈ A ↔ y ∈ AffineSubspace.mk' x (⊥ : Submodule ℝ (Euc 1))
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
      exact ⟨fun ha => by_contra fun hn => hy ⟨ha, hn⟩, fun he => he.symm ▸ hx⟩
  let z : Sphere 0 := ⟨u, by simpa [Metric.mem_sphere] using hu⟩
  let a : C(A, Euc 1 × Sphere 0) :=
    ⟨fun x => (x.val, ⟨x.val, by
      have hx := x.property
      change x.val ∈ ({-u, u} : Set (Euc 1)) at hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hx | hx <;> simp [hx, hu]⟩),
      by fun_prop⟩
  let t : Trivialization (Sphere 0) (@Prod.fst (Euc 1) (Sphere 0)) :=
    ⟨OpenPartialHomeomorph.refl _, univ, isOpen_univ, rfl, by simp, fun _ _ => rfl⟩
  obtain ⟨e⟩ := h 0 (Euc 1) (Euc 1 × Sphere 0) A Prod.fst a z
    (.inl hm) (fun b => ⟨t, mem_univ b⟩) (fun _ => rfl)
  let s := e.symm ⟨ContinuousMap.const _ z, rfl⟩
  let f : Euc 1 → ℝ := fun x => (s.val x).2.val 0
  have hf : Continuous f :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp s.val.continuous.snd)
  have he (x : Euc 1) (hx : x ∈ A) : f x = x 0 :=
    congrArg (fun p : Euc 1 × Sphere 0 => p.2.val 0) (s.property.2 ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := intermediate_value_univ (-u) u hf (show (0 : ℝ) ∈ Icc (f (-u)) (f u) by
    rw [he _ (by simp [A]), he _ (by simp [A])]
    simp [u])
  have hz : (s.val x).2.val = 0 := by
    ext i
    fin_cases i
    exact hx
  have hn := (s.val x).2.property
  simp [hz] at hn
