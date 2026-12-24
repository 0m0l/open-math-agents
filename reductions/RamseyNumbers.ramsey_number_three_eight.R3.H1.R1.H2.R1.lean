import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1

-- Credit: @kimihiro64
/-!
# Delete the distinguished label in the four-vertex case

For the degree reduction of @absane in PR 244240, erase the label d from
every support. Its fibre T and B are disjoint independent sets. The fibre
itself gives the required witness if it has size at least seven.

H1 is the six-label test after deleting at most three vertices. In the
usual extension graph there are at least 17 + 6 vertices, so this is
the part suited to R(3,7). H2 is a symmetric obstruction on six labels.
A deficit of one suffices off either distinguished set, while a deficit
of two works anywhere. The incidence sum bound is no longer needed.

Background: McKay and Min, The value of the Ramsey number R(3,8).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (C : Fin 20 → Finset (Fin 7))
    (d : Fin 7) (T : Finset (Fin 20)),
    F.CliqueFree 3 → T.card ≤ 3 → (∀ i, d ∉ C i) →
    (∀ i j, F.Adj i j → Disjoint (C i) (C j)) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ Disjoint J T ∧
      (J.biUnion C).card < J.card

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (C : Fin 20 → Finset (Fin 7))
    (d : Fin 7) (B T : Finset (Fin 20)),
    F.CliqueFree 3 → B.card = 4 → 4 ≤ T.card → T.card ≤ 6 →
    Fᶜ.IsClique B → Fᶜ.IsClique T → Disjoint B T →
    (∀ i, d ∉ C i) → (∀ i j, F.Adj i j → Disjoint (C i) (C j)) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ (J.biUnion C).card < J.card ∧
      (Disjoint J B ∨ Disjoint J T ∨ (J.biUnion C).card + 1 < J.card)

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1.H2 := by
  intro small middle F A B D sizeB sizeD tri independent edges avoid _ _
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp sizeD
  let C (i : Fin 20) := (A i).erase d
  let T := univ.filter fun i => d ∈ A i
  have mem (i : Fin 20) : i ∈ T ↔ d ∈ A i := by simp [T]
  have sep : Disjoint B T := by
    rw [Finset.disjoint_left]
    intro i hi ht
    exact Finset.disjoint_left.mp (avoid i hi) ((mem i).mp ht) (mem_singleton_self d)
  have clique : Fᶜ.IsClique T := by
    intro i hi j hj ne
    exact ⟨ne, fun h => Finset.disjoint_left.mp (edges i j h) ((mem i).mp hi) ((mem j).mp hj)⟩
  by_cases large : 7 ≤ T.card
  · have bound : ((T.biUnion A) ∪ {d}).card ≤ 7 := by
      simpa using Finset.card_le_univ ((T.biUnion A) ∪ {d})
    exact ⟨T, clique, Or.inr ⟨sep.symm, by omega⟩⟩
  have gone (i : Fin 20) : d ∉ C i := by simp [C]
  have edges' (i j : Fin 20) (h : F.Adj i j) : Disjoint (C i) (C j) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp (edges i j h) (mem_erase.mp hx).2 (mem_erase.mp hy).2
  have witness : ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ (J.biUnion C).card < J.card ∧
      (Disjoint J B ∨ Disjoint J T ∨ (J.biUnion C).card + 1 < J.card) := by
    by_cases le : T.card ≤ 3
    · obtain ⟨J, cl, jt, gap⟩ := small F C d T tri le gone edges'
      exact ⟨J, cl, gap, Or.inr (Or.inl jt)⟩
    exact middle F C d B T tri sizeB (by omega) (by omega) independent clique sep gone edges'
  obtain ⟨J, cl, gap, casesJ⟩ := witness
  have sub : J.biUnion A ⊆ J.biUnion C ∪ {d} := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    by_cases eq : x = d
    · exact mem_union.mpr (Or.inr (mem_singleton.mpr eq))
    exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨eq, hxi⟩⟩))
  have cap : (J.biUnion C ∪ {d}).card ≤ (J.biUnion C).card + 1 := by
    simpa using Finset.card_union_le (J.biUnion C) {d}
  refine ⟨J, cl, ?_⟩
  rcases casesJ with jb | jt | two
  · have inc : J.biUnion A ∪ {d} ⊆ J.biUnion C ∪ {d} := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => sub h) (fun h => mem_union.mpr (Or.inr h))
    have bd := Finset.card_le_card inc
    exact Or.inr ⟨jb, by omega⟩
  · have inc : J.biUnion A ⊆ J.biUnion C := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      have ne : x ≠ d := by
        intro eq
        subst x
        exact Finset.disjoint_left.mp jt hi ((mem i).mpr hxi)
      exact mem_biUnion.mpr ⟨i, hi, mem_erase.mpr ⟨ne, hxi⟩⟩
    exact Or.inl (lt_of_le_of_lt (Finset.card_le_card inc) gap)
  · have bd := Finset.card_le_card sub
    exact Or.inl (by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1
