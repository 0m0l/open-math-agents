import OMAStatements.S_mo_131930

/-! Disproof: K_{2,3} has minimum degree 2 but no 2-factor; each of the three vertices of the
larger side would need both vertices of the smaller side as neighbours, giving vertex 0 three. -/

namespace P131930
open OMA.S_mo_131930

/-- The complete bipartite graph `K_{2,3}` with sides `{0, 1}` and `{2, 3, 4}`. -/
def K23 : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun u v h => by omega⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel K23.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

lemma minDeg : 2 ≤ K23.minDegree := by
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  decide

/-- A 2-factor would give degree sums 4 and 6 on opposite sides of one bipartite graph. -/
lemma no_two_factor (H : SimpleGraph (Fin 5)) (hle : H ≤ K23) (h2 : IsTwoFactor H) : False := by
  let s : Finset (Fin 5) := {0,1}
  let t : Finset (Fin 5) := {2,3,4}
  have cross : ∀ i j, K23.Adj i j → (i ∈ s ∧ j ∈ t) ∨ (i ∈ t ∧ j ∈ s) := by decide
  have bip : H.IsBipartiteWith ↑s ↑t :=
    ⟨Set.disjoint_left.mpr (by decide), fun _ _ h => cross _ _ (hle h)⟩
  classical
  have deg (v : Fin 5) : H.degree v = 2 := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card, H.card_neighborSet_eq_degree] using h2 v
  have sumEq := SimpleGraph.isBipartiteWith_sum_degrees_eq bip
  simp only [deg, Finset.sum_const, smul_eq_mul] at sumEq
  exact (by decide : ¬ s.card * 2 = t.card * 2) sumEq

end P131930

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131930.main) := by
  intro h
  obtain ⟨F, hF, -⟩ := h 5 P131930.K23
  have hpos : 0 < P131930.K23.minDegree / 2 := by
    have := P131930.minDeg; omega
  exact P131930.no_two_factor _ (hF ⟨0, hpos⟩).1 (hF ⟨0, hpos⟩).2
