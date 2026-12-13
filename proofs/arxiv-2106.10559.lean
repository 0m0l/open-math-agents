import OMAStatements.S_arxiv_2106_10559

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

/-!
On the path `0-1-2-3` with nest `0` and food `2`, the edge from `2` to `3`
is never traversed because the walk stops at vertex `2`.
Its normalized weight therefore tends to zero.
-/

open Filter MeasureTheory
open scoped Topology unitInterval
open OMA.S_arxiv_2106_10559

namespace OMA.P_arxiv_2106_10559

private def path : Graph 4 3 where
  left := Fin.castSucc
  right := Fin.succ
  loopless := by decide

private theorem path_connected : ∀ v v', Relation.ReflTransGen path.adjacent v v' := by
  have : Std.Symm path.adjacent := ⟨by
    rintro a b ⟨e, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨e, Or.inr ⟨hb, ha⟩⟩
    · exact ⟨e, Or.inl ⟨hb, ha⟩⟩⟩
  have adj01 : path.adjacent 0 1 := ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have adj12 : path.adjacent 1 2 := ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  have adj32 : path.adjacent 3 2 := ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  have toFood (v : Fin 4) : Relation.ReflTransGen path.adjacent v 2 := by
    fin_cases v
    · exact Relation.ReflTransGen.head adj01 (.single adj12)
    · exact .single adj12
    · exact .refl
    · exact .single adj32
  intro v v'
  exact (toFood v).trans (symm (toFood v'))

private theorem path_food_simple : path.intoFoodSimple 2 := by
  unfold Graph.intoFoodSimple
  simp only [Graph.incident, Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

private theorem path_not_adjacent : ¬ path.adjacent 0 2 := by
  unfold Graph.adjacent
  decide

private theorem pick_some {n k : ℕ} (G : Graph n k) {f v : Fin n} {w : Fin k → ℕ}
    {u : I} {e : Fin k} (h : G.pick f v w u = some e) :
    v ≠ f ∧ G.incident v e := by
  unfold Graph.pick at h
  split at h
  · contradiction
  · rename_i hne
    refine ⟨hne, ?_⟩
    dsimp only at h
    split at h
    · rename_i hbelow
      simp only [Option.some.injEq] at h
      subst e
      have hm := Finset.min'_mem _ hbelow
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.1
    · split at h
      · rename_i hedges
        simp only [Option.some.injEq] at h
        subst e
        have hm := Finset.min'_mem _ hedges
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hm
      · contradiction

private theorem pick_not_last {v : Fin 4} (hv : v ≠ 3) (w : Fin 3 → ℕ) (u : I) :
    path.pick 2 v w u ≠ some 2 := by
  intro h
  obtain ⟨hfood, hinc⟩ := pick_some path h
  change (2 : Fin 4) = v ∨ 3 = v at hinc
  exact hinc.elim (fun h => hfood h.symm) (fun h => hv h.symm)

private theorem walk_avoids_last (w : Fin 3 → ℕ) (u : ℕ → I) (t : ℕ) :
    path.walk 0 2 w u t ≠ 3 := by
  induction t with
  | zero => change (0 : Fin 4) ≠ 3; decide
  | succ t ih =>
    rw [Graph.walk]
    split
    · exact ih
    · rename_i e hpick
      fin_cases e
      · unfold Graph.opposite
        split <;> decide
      · unfold Graph.opposite
        split <;> decide
      · exact False.elim (pick_not_last ih w (u t) hpick)

private theorem last_weight (u : ℕ × ℕ → I) (a : ℕ) : path.reinforced 0 2 u a 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : ¬ ∃ t, path.pick 2 (path.walk 0 2 (path.reinforced 0 2 u a)
        (fun j => u (a, j)) t) (path.reinforced 0 2 u a) (u (a, t)) = some 2 := by
      rintro ⟨t, ht⟩
      exact pick_not_last (walk_avoids_last _ _ t) _ _ ht
    rw [Graph.reinforced]
    simp [h, ih]

end OMA.P_arxiv_2106_10559

open OMA.P_arxiv_2106_10559 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_10559.main) := by
  intro h
  obtain ⟨χ, hlim, hpos⟩ := h 4 3 path 0 2 (by decide) path_connected path_food_simple
  have : IsProbabilityMeasure samples := by
    unfold samples
    infer_instance
  obtain ⟨u, hu⟩ := hlim.exists
  have hzero : Tendsto (fun a : ℕ => (path.reinforced 0 2 u a 2 : ℝ) / a) atTop (𝓝 0) := by
    simpa only [last_weight, Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun a : ℕ => (1 : ℝ) / a) atTop (𝓝 0))
  have heq : χ 2 = 0 := tendsto_nhds_unique (hu 2) hzero
  exact (ne_of_gt (hpos path_not_adjacent 2)) heq
