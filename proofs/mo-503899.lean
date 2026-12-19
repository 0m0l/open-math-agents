import OMAStatements.S_mo_503899
import Mathlib
theorem gen_503899 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (θ : A →ₗ[ℝ] A)
    (L : Subalgebra ℝ A) (c : ℝ) (hc : 0 ≤ c) (u : A) (hu : u ∈ L) :
    c • (θ u * u) ∈ {x : A | ∃ z ∈ L, x = θ z * z} := by
  refine ⟨Real.sqrt c • u, L.smul_mem hu _, ?_⟩
  rw [map_smul, smul_mul_smul_comm, ← sq, Real.sq_sqrt hc]

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hK hKL hKθ hw _ x hx
  set G : Set A := {x : A | ∃ z ∈ L, x = θ z * z} with hG
  set M := AddSubmonoid.closure G with hM
  have hcone : OMA.S_mo_503899.reflectionCone θ L = (M.topologicalClosure : Set A) := by
    rw [AddSubmonoid.coe_topologicalClosure]
    rfl
  rw [hcone] at hx ⊢
  apply AddSubmonoid.sum_mem
  intro i _
  let Φ : A →+ A :=
    { toFun := fun y => w i • K i y
      map_zero' := by simp
      map_add' := by intro a b; simp [smul_add] }
  have hΦc : Continuous Φ := (hK i).const_smul (w i)
  have hMM : M ≤ M.comap Φ := by
    rw [hM, AddSubmonoid.closure_le]
    rintro y ⟨z, hz, rfl⟩
    apply AddSubmonoid.subset_closure
    show w i • K i (θ z * z) ∈ G
    rw [map_mul, hKθ i z hz]
    exact gen_503899 θ L (w i) (hw i) (K i z) (hKL i z hz)
  have hx' : x ∈ closure (M : Set A) := by
    rwa [← AddSubmonoid.coe_topologicalClosure]
  have := map_mem_closure hΦc hx' (fun y hy => AddSubmonoid.mem_comap.1 (hMM hy))
  rw [← SetLike.mem_coe, AddSubmonoid.coe_topologicalClosure]
  exact this
