import OMAStatements.S_mo_18190

-- Problem: Role of nontrivial component groups in Springer Correspondence?
-- Upstream: statements/mo-18190.lean (declaration OMA.S_mo_18190.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_18190

theorem OMA.solution : type_of% @OMA.S_mo_18190.main := by
  intro A Ω _ _ _ _
  classical
  constructor
  · intro a i
    exact Finsupp.mapDomain_single
  · haveI : Fintype Ω := Fintype.ofFinite Ω
    refine ⟨∑ i : Ω, Finsupp.single i (1 : ℚ), ?_, ?_⟩
    · intro hv
      obtain ⟨i0⟩ := ‹Nonempty Ω›
      have h1 := congrFun (congrArg DFunLike.coe hv) i0
      simp only [Finsupp.coe_finset_sum, Finsupp.finset_sum_apply, Finsupp.coe_zero,
        Pi.zero_apply] at h1
      rw [Finset.sum_eq_single i0] at h1
      · simp at h1
      · intro j _ hji
        simp [Finsupp.single_apply, hji]
      · simp
    · intro a
      calc Finsupp.mapDomain (fun j => a • j) (∑ i : Ω, Finsupp.single i (1 : ℚ))
          = ∑ i : Ω, Finsupp.mapDomain (fun j => a • j) (Finsupp.single i (1 : ℚ)) :=
            map_sum (Finsupp.mapDomain.addMonoidHom _) _ _
        _ = ∑ i : Ω, Finsupp.single (a • i) (1 : ℚ) :=
            Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_single
        _ = ∑ i : Ω, Finsupp.single i (1 : ℚ) :=
            Fintype.sum_equiv (MulAction.toPerm a) (fun i => Finsupp.single (a • i) (1 : ℚ))
              (fun i => Finsupp.single i (1 : ℚ)) (fun i => by simp [MulAction.toPerm_apply])
