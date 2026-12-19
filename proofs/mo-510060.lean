import OMAStatements.S_mo_510060
open scoped Pointwise

-- C is the K-orbit of x; the topological closure of its stabilizer is a closed subset of the
-- compact set of g with g C meeting C (proper action), so maximality gives closure = K.
theorem OMA.solution : type_of% @OMA.S_mo_510060.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ K hK m x
  let C := (· • x) '' (K : Set G)
  have c : IsCompact C := hK.image (continuous_id.smul continuous_const)
  have h : x ∈ C := ⟨1, K.one_mem, one_smul G x⟩
  let L := MulAction.stabilizer G C
  have s : K ≤ L := (MulAction.le_stabilizer_iff_smul_le _ _).2 fun g k => by
    rintro _ ⟨_, ⟨y, l, rfl⟩, rfl⟩; exact ⟨g*y, K.mul_mem k l, mul_smul ..⟩
  have Q := ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) c c
  have := m _ (s.trans L.le_topologicalClosure) (Q.of_isClosed_subset L.isClosed_topologicalClosure (closure_minimal (fun g (e : _ = _) => ⟨x, e.symm ▸ h, h⟩) Q.isClosed))
  exact ⟨C, c, h, rfl, fun g => ⟨(s ·), fun h => this ▸ L.le_topologicalClosure h⟩⟩
