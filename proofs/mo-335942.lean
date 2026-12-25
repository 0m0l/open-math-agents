import OMAStatements.S_mo_335942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335942.main := by
  intro k _ _
  classical
  let f : ℤ →+ ℤ := AddMonoidHom.mulLeft 2
  let gr : ℤ → Submodule k (AddMonoidAlgebra k ℤ) := AddMonoidAlgebra.gradeBy k f
  letI : GradedAlgebra gr := AddMonoidAlgebra.gradeBy.gradedAlgebra f
  have hx : (AddMonoidAlgebra.single (1:ℤ) (1:k)) ∈ gr 2 := by
    have := AddMonoidAlgebra.single_mem_gradeBy (R := k) f (1:ℤ) 1
    rwa [show f 1 = 2 from rfl] at this
  have hy : (AddMonoidAlgebra.single (-1:ℤ) (1:k)) ∈ gr (-2) := by
    have := AddMonoidAlgebra.single_mem_gradeBy (R := k) f (-1:ℤ) 1
    rwa [show f (-1) = -2 from rfl] at this
  have hxy : (AddMonoidAlgebra.single (1:ℤ) (1:k)) * AddMonoidAlgebra.single (-1) 1 = 1 := by
    rw [AddMonoidAlgebra.single_mul_single]; rw [show (1:ℤ) + -1 = 0 by norm_num, one_mul]; exact AddMonoidAlgebra.one_def.symm
  have hodd : ∀ p, ¬ Even p → ∀ a ∈ gr p, a = 0 := by
    intro p hp a ha
    rw [AddMonoidAlgebra.mem_gradeBy_iff] at ha
    have : a.coeff.support = ∅ := Finset.eq_empty_of_forall_notMem fun m hm => hp ⟨m, by
      have := ha hm
      simp [f] at this
      omega⟩
    simpa using this
  refine ⟨AddMonoidAlgebra k ℤ, inferInstance, inferInstance, gr, 0, SetLike.one_mem_graded gr,
    fun p q a b ha hb => SetLike.mul_mem_graded ha hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hI : DirectSum.IsInternal gr := DirectSum.Decomposition.isInternal gr
    have key : ∀ c : ℤ →₀ AddMonoidAlgebra k ℤ, (∀ p, c p ∈ gr p) → c.sum (fun _ x => x) = r →
        ∀ p, (DirectSum.decompose gr r p : AddMonoidAlgebra k ℤ) = c p := by
      intro c hc hs p
      rw [← hs, Finsupp.sum, DirectSum.decompose_sum, DFinsupp.finset_sum_apply,
        AddSubmonoidClass.coe_finset_sum,
        Finset.sum_eq_single p (fun q _ h => DirectSum.decompose_of_mem_ne gr (hc q) h)
          (fun h => by simp [Finsupp.notMem_support_iff.1 h])]
      exact DirectSum.decompose_of_mem_same gr (hc p)
    obtain ⟨c, hc, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp gr r).1
      (by rw [hI.submodule_iSup_eq_top]; trivial)
    refine ⟨c, ⟨hc, hs⟩, fun c' h' => ?_⟩
    ext1 p
    rw [← key c hc hs p, ← key c' h'.1 h'.2 p]
  · intro p q a b ha hb
    split_ifs with h
    · exact mul_comm a b
    · rw [hodd p (fun e => h (Or.inl e)) a ha]; simp
  · intro p a _; simp
  · simp
  · intro p a b _; simp
  · exact ⟨_, _, hx, hy, hxy, by rw [mul_comm]; exact hxy⟩
  · intro Z0 B0
    have hB : B0 = ⊥ := by simp [B0, Submodule.map_zero]
    have h1 : ∀ c : k, algebraMap k (AddMonoidAlgebra k ℤ) c ∈ Z0 := fun c =>
      ⟨by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (SetLike.one_mem_graded gr), by simp⟩
    let g : k →ₗ[k] Z0 := LinearMap.codRestrict Z0 (Algebra.linearMap k _) h1
    have hg : Function.Bijective g := by
      constructor
      · intro a b h
        have h' := congrArg Subtype.val h
        change algebraMap k (AddMonoidAlgebra k ℤ) a = algebraMap k (AddMonoidAlgebra k ℤ) b at h'
        exact (FaithfulSMul.algebraMap_injective k (AddMonoidAlgebra k ℤ)) h'
      · rintro ⟨a, ha, _⟩
        change a ∈ AddMonoidAlgebra.gradeBy k f 0 at ha
        rw [AddMonoidAlgebra.mem_gradeBy_iff] at ha
        have hs : a.coeff.support ⊆ {0} := fun m hm => by
          have := ha hm
          simp [f] at this
          simpa using this
        refine ⟨a.coeff 0, Subtype.ext ?_⟩
        apply AddMonoidAlgebra.coeff_injective
        rw [Finsupp.support_subset_singleton] at hs
        conv_rhs => rw [hs]
        rfl
    let e : (Z0 ⧸ B0) ≃ₗ[k] k :=
      (Submodule.quotEquivOfEqBot B0 hB).trans (LinearEquiv.ofBijective g hg).symm
    exact ⟨⟨e⟩, e.toEquiv.nontrivial⟩
  · intro A _ _ grA dA _ _ _ _ _ _ _ hcon φ hφ _
    have h0 : φ (AddMonoidAlgebra.single (1:ℤ) (1:k)) = 0 := by
      have := hφ 2 hx
      rw [hcon 2 (by norm_num)] at this
      simpa using this
    have : Subsingleton A := by
      apply subsingleton_of_zero_eq_one
      rw [← map_one φ, ← hxy, map_mul, h0, zero_mul]
    refine ⟨this, fun N _ _ dN => ?_⟩
    have hN : ∀ n, Subsingleton (N n) := fun n => Module.subsingleton A (N n)
    refine ⟨hN, fun n => ?_⟩
    have := hN (n+1)
    infer_instance
