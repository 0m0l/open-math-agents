import FormalConjectures.Wikipedia.AlonSaksSeymourConjecture

/-! Graham–Pollak theorem via Tverberg's linear-algebraic lower bound and star decomposition. -/

open AlonSaksSeymourConjecture Finset SimpleGraph

theorem OMA.solution :
    type_of% @AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak := by
  intro n
  have hU : ∃ A B : Fin (n - 1) → Finset (Fin n),
      IsBicliquePartition (completeGraph (Fin n)) (n - 1) A B :=
    ⟨fun i => {⟨i, by omega⟩}, fun i => univ.filter (i.1 < ·.1), by simp,
      fun u v => ⟨fun h => (lt_or_gt_of_ne h).elim
        (fun h => ⟨⟨u, by omega⟩, Or.inl (by simp [h])⟩)
        (fun h => ⟨⟨v, by omega⟩, Or.inr (by simp [h])⟩),
        fun ⟨_, hi⟩ => by simp [InBiclique, Fin.ext_iff] at hi; rintro rfl; omega⟩,
      fun _ _ _ _ hi hj => Fin.ext (by simp [InBiclique, Fin.ext_iff] at hi hj; omega)⟩
  refine le_antisymm (Nat.sInf_le hU) (le_csInf ⟨_, hU⟩ ?_)
  rintro k ⟨A, B, h⟩
  let L : (Fin n → ℝ) →ₗ[ℝ] Option (Fin k) → ℝ :=
    { toFun x o := ∑ v ∈ o.elim univ A, x v
      map_add' _ _ := by ext; simp [sum_add_distrib]
      map_smul' _ _ := by ext; simp [mul_sum] }
  have hd := LinearMap.finrank_le_finrank_of_injective <|
    (injective_iff_map_eq_zero L).2 fun x hx => by
      simp [L, funext_iff, Option.forall] at hx
      have hoff : ∑ p ∈ univ.offDiag, x p.1 * x p.2 = 0 := by
        rw [show univ.offDiag = univ.biUnion fun i => A i ×ˢ B i ∪ B i ×ˢ A i from by
            ext ⟨u, v⟩; simpa [InBiclique] using h.adj_iff u v,
          sum_biUnion fun i _ j _ hij => disjoint_left.2 fun ⟨u, v⟩ hi hj =>
            hij (h.unique u v i j (by simpa [InBiclique] using hi) (by simpa [InBiclique] using hj))]
        refine sum_eq_zero fun i _ => ?_
        simp [sum_union (disjoint_left.2 fun _ h1 h2 =>
          disjoint_left.1 (h.disjoint i) (mem_product.1 h1).1 (mem_product.1 h2).1),
          sum_product, ← mul_sum, ← sum_mul, hx.2]
      have hall := sum_union (f := fun p : Fin n × Fin n => x p.1 * x p.2)
        (disjoint_diag_offDiag (s := univ))
      rw [diag_union_offDiag, sum_product, sum_diag, hoff] at hall
      simpa [sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _, funext_iff, ← mul_sum, ← sum_mul, hx.1] using hall.symm
  simp at hd
  omega
