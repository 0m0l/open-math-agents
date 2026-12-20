import OMAStatements.S_mo_36480

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_36480

private theorem rank_test {n d : ℕ} (S : Set (Fin n → K)) (f : Fin n → K) :
    jetRank d S < jetRank d (insert f S) ↔ jet d f ∉ Submodule.span K (jet d '' S) := by
  unfold jetRank
  rw [Set.image_insert_eq]
  constructor
  · intro h hmem
    have he : Submodule.span K (insert (jet d f) (jet d '' S)) = Submodule.span K (jet d '' S) :=
      Submodule.span_insert_eq_span hmem
    rw [he] at h
    exact (lt_irrefl _ h)
  · intro h
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert ..)) ?_
    intro he
    apply h
    rw [he]
    exact Submodule.subset_span (Set.mem_insert ..)

private theorem coordinate_sum {n d : ℕ} (l : J n d →ₗ[K] K) (v : J n d) :
    ∑ p, l (Pi.basisFun K _ p) * v p = l v := by
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr v]
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_36480.main := by
  classical
  intro n V
  constructor
  · rintro ⟨m, d, a, ha⟩
    refine ⟨d, fun f hf => (rank_test _ _).2 ?_⟩
    intro hmem
    apply hf
    apply (ha f).2
    intro i
    let l : J n d →ₗ[K] K := (Pi.basisFun K _).constr K (a i)
    have eval (v : J n d) : (∑ p, a i p * v p) = l v := by
      change (∑ p, a i p * v p) = (Pi.basisFun K _).constr K (a i) v
      simp only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply,
        Pi.basisFun_repr, smul_eq_mul, mul_comm]
    rw [eval]
    apply (show Submodule.span K (jet d '' (V : Set _)) ≤ LinearMap.ker l from ?_) hmem
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    exact (eval _).symm.trans ((ha g).1 hg i)
  · rintro ⟨d, hd⟩
    let W := Submodule.span K (jet d '' (V : Set (Fin n → K)))
    let b := Module.finBasis K (J n d ⧸ W)
    let l := fun i => (b.coord i).comp W.mkQ
    refine ⟨_, d, fun i p => l i (Pi.basisFun K _ p), fun f => ?_⟩
    simp only [coordinate_sum]
    have mem : f ∈ V ↔ jet d f ∈ W := by
      constructor
      · exact fun hf => Submodule.subset_span ⟨f, hf, rfl⟩
      · exact fun h => by_contra fun hf => (rank_test _ _).1 (hd f hf) h
    rw [mem, ← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h i
      change b.coord i (W.mkQ (jet d f)) = 0
      rw [Submodule.mkQ_apply, h, map_zero]
    · intro h
      apply b.repr.injective
      ext i
      simpa [l, Module.Basis.coord, W.mkQ_apply] using h i
