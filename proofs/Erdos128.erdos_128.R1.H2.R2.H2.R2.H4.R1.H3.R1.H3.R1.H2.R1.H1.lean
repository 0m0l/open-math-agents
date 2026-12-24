import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1

/-! A minimum-sum coloring has a neighbor of every lower color at each vertex. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  classical
  intro V _ G hc
  let cost (c : G.Coloring (Fin 4)) : ℕ := ∑ x, (c x).val
  let P (k : ℕ) : Prop := ∃ c : G.Coloring (Fin 4), cost c = k
  obtain ⟨c₀⟩ := hc
  have hex : ∃ k, P k := ⟨cost c₀, c₀, rfl⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  refine ⟨c, ?_⟩
  intro x i hi
  by_contra! h
  let f (y : V) : Fin 4 := if y = x then i else c y
  have valid {a b : V} (hab : G.Adj a b) : f a ≠ f b := by
    by_cases ha : a = x
    · subst a
      simpa [f, hab.ne.symm] using (h b hab).symm
    · by_cases hb : b = x
      · subst b
        simpa [f, ha] using h a hab.symm
      · simpa [f, ha, hb] using c.valid hab
  let c' := SimpleGraph.Coloring.mk f valid
  have hlt : cost c' < cost c := by
    unfold cost
    apply Finset.sum_lt_sum
    · intro y _
      change (f y).val ≤ (c y).val
      by_cases hy : y = x
      · subst y
        simpa [f] using (le_of_lt hi : i.val ≤ (c x).val)
      · simp [f, hy]
    · refine ⟨x, Finset.mem_univ x, ?_⟩
      change (f x).val < (c x).val
      simpa [f] using hi
  have hle := Nat.find_min' hex (show P (cost c') from ⟨c', rfl⟩)
  omega
