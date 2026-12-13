import OMAStatements.S_mo_430389

open OMA.S_mo_430389 hiding main
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  classical
  intro u f hu hf
  let P (z : I × I) (n : ℕ) : Prop := z.2.val = 0 ∨
    ∀ i j : ℕ, n ≤ i → n ≤ j → dist (u i z.1) (u j z.1) ≤ z.2.val / 2
  have ex (z : I × I) : ∃ n, P z n := by
    by_cases h : z.2.val = 0
    · exact ⟨0, Or.inl h⟩
    have hz : 0 < z.2.val := lt_of_le_of_ne z.2.property.1 (Ne.symm h)
    obtain ⟨n,hn⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (hf z.1)) (z.2.val / 4) (by positivity))
    refine ⟨n, Or.inr (fun i j hi hj => ?_)⟩
    have a := hn i hi; have b := hn j hj
    linarith [dist_triangle_right (u i z.1) (u j z.1) (f z.1)]
  let Ψ := fun z => Nat.find (ex z)
  refine ⟨Ψ, ?_, ?_⟩
  · apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro n
    have heq : {z | Ψ z ≤ n} = {z : I × I | z.2.val = 0} ∪
        ⋂ (i : ℕ) (_ : n ≤ i) (j : ℕ) (_ : n ≤ j), {z : I × I | dist (u i z.1) (u j z.1) ≤ z.2.val / 2} := by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_iInter]
      constructor
      · intro hn; rcases Nat.find_spec (ex z) with h|h
        · exact Or.inl h
        · exact Or.inr fun i hi j hj => h i j (hn.trans hi) (hn.trans hj)
      · intro h; apply Nat.find_min' (ex z); rcases h with h|h
        · exact Or.inl h
        · exact Or.inr fun i j hi hj => h i hi j hj
    change IsClosed {z | Ψ z ≤ n}
    rw [heq]
    apply IsClosed.union
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_iInter; intro i; apply isClosed_iInter; intro _; apply isClosed_iInter; intro j; apply isClosed_iInter; intro _
      apply isClosed_le
      · exact ((hu i).comp continuous_fst).dist ((hu j).comp continuous_fst)
      · fun_prop
  · intro x ε hε m hm
    rcases Nat.find_spec (ex (x,ε)) with h|h
    · exact (hε.ne' h).elim
    · have ht : Tendsto (fun j => dist (u m x) (u j x)) atTop (nhds (dist (u m x) (f x))) := tendsto_const_nhds.dist (hf x)
      have hle : dist (u m x) (f x) ≤ ε.val / 2 := le_of_tendsto ht (eventually_atTop.mpr ⟨Ψ (x,ε),fun j hj => h m j hm hj⟩)
      linarith
