import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1

-- Credit: @kimihiro64
/-!
# Expansion into an independent six-set

For the six-vertex case of @absane's PR 244240, let J be any independent
set outside B and let U be the part of B missed by all its edges.
Unless there is already a witness, J has at least |J| - 1 neighbours
in B. If J does not carry the distinguished label it has at least |J|.
Thus any vertex missed by B must carry the label. Two such vertices
would be nonadjacent and violate the first bound together.

H1 is the dominating case. H2 has exactly one exceptional vertex. Both
retain the expansion cuts for every independent set on the 14 outside
vertices. These cuts precede any enumeration of the label assignments.

Reference: McKay and Min, The value of the Ramsey number R(3,8).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H4_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (d : Fin 7),
    B.card = 6 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ b ∈ B, d ∉ A b) → (∀ i, 1 ≤ (A i).card) →
    1 + (∑ i, (A i).card) ≤ 49 →
    (∀ J U : Finset (Fin 20), Fᶜ.IsClique J → Disjoint J B → U ⊆ B →
      (∀ i ∈ J, ∀ b ∈ U, ¬ F.Adj i b) →
      J.card + U.card ≤ 7 ∧
        ((∀ i ∈ J, d ∉ A i) → J.card + U.card ≤ 6)) →
    (∀ i, i ∉ B → ∃ b ∈ B, F.Adj i b) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨
       (Disjoint J B ∧ (J.biUnion A ∪ {d}).card < J.card + 1))

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (d : Fin 7),
    B.card = 6 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ b ∈ B, d ∉ A b) → (∀ i, 1 ≤ (A i).card) →
    1 + (∑ i, (A i).card) ≤ 49 →
    (∀ J U : Finset (Fin 20), Fᶜ.IsClique J → Disjoint J B → U ⊆ B →
      (∀ i ∈ J, ∀ b ∈ U, ¬ F.Adj i b) →
      J.card + U.card ≤ 7 ∧
        ((∀ i ∈ J, d ∉ A i) → J.card + U.card ≤ 6)) →
    ∀ x, x ∉ B → (∀ b ∈ B, ¬ F.Adj x b) → d ∈ A x →
    (∀ i, i ∉ B → i ≠ x → ∃ b ∈ B, F.Adj i b) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨
       (Disjoint J B ∧ (J.biUnion A ∪ {d}).card < J.card + 1))

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1.H4 := by
  intro dom exc F A B D sizeB sizeD tri indep edges avoid pos sum
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp sizeD
  rw [Finset.card_singleton] at sum
  have missingD (b) (hb : b ∈ B) : d ∉ A b := fun hd =>
    Finset.disjoint_left.mp (avoid b hb) hd (mem_singleton_self d)
  by_contra bad
  have expand (J U : Finset (Fin 20)) (cl : Fᶜ.IsClique J) (off : Disjoint J B)
      (ub : U ⊆ B) (miss : ∀ i ∈ J, ∀ b ∈ U, ¬ F.Adj i b) :
      J.card + U.card ≤ 7 ∧
        ((∀ i ∈ J, d ∉ A i) → J.card + U.card ≤ 6) := by
    have both : Fᶜ.IsClique (J ∪ U : Finset (Fin 20)) := by
      intro a ha b hb ne
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact cl ha hb ne
      · exact ⟨ne, miss a ha b hb⟩
      · exact ⟨ne, fun h => miss b hb a ha h.symm⟩
      · exact indep (ub ha) (ub hb) ne
    have dis : Disjoint J U := off.mono_right ub
    have lower : (J ∪ U).card ≤ ((J ∪ U).biUnion A).card := by
      exact Nat.le_of_not_gt fun h => bad ⟨J ∪ U, both, Or.inl h⟩
    rw [Finset.card_union_of_disjoint dis] at lower
    constructor
    · exact lower.trans (by simpa using Finset.card_le_univ ((J ∪ U).biUnion A))
    intro absent
    have sub : (J ∪ U).biUnion A ⊆ univ \ {d} := by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
      refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
      intro eq
      have zd := mem_singleton.mp eq
      subst z
      rcases mem_union.mp hi with hj | hu
      · exact absent i hj hzi
      · exact missingD i (ub hu) hzi
    have bound := lower.trans (card_le_card sub)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton] at bound
    exact bound
  have forced (x) (hx : x ∉ B) (miss : ∀ b ∈ B, ¬ F.Adj x b) : d ∈ A x := by
    by_contra absent
    have cl : Fᶜ.IsClique ({x} : Finset (Fin 20)) := by
      intro i hi j hj ne
      exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
    have small := (expand {x} B cl (by simpa using hx) (by exact Subset.rfl)
      (by simpa using miss)).2 (by simpa using absent)
    simp [sizeB] at small
  by_cases dense : ∀ i, i ∉ B → ∃ b ∈ B, F.Adj i b
  · exact bad (dom F A B d sizeB tri indep edges missingD pos sum expand dense)
  obtain ⟨x, fail⟩ := not_forall.mp dense
  have hx : x ∉ B := fun yes => fail fun no => (no yes).elim
  have miss : ∀ b ∈ B, ¬ F.Adj x b := fun b hb h => fail fun _ => ⟨b, hb, h⟩
  have dx := forced x hx miss
  apply bad
  apply exc F A B d sizeB tri indep edges missingD pos sum expand x hx miss dx
  intro y hy ne
  by_contra noNeighbour
  have vacant : ∀ b ∈ B, ¬ F.Adj y b := fun b hb h => noNeighbour ⟨b, hb, h⟩
  have dy := forced y hy vacant
  have noedge : ¬ F.Adj y x := fun h => Finset.disjoint_left.mp (edges y x h) dy dx
  have pair : Fᶜ.IsClique ({y, x} : Finset (Fin 20)) := by
    intro a ha b hb diff
    change a ∈ ({y, x} : Finset (Fin 20)) at ha
    change b ∈ ({y, x} : Finset (Fin 20)) at hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (diff rfl).elim
    · exact ⟨diff, noedge⟩
    · exact ⟨diff, fun h => noedge h.symm⟩
    · exact (diff rfl).elim
  have off : Disjoint ({y, x} : Finset (Fin 20)) B := by
    rw [Finset.disjoint_left]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hy
    · exact hx
  have big := (expand {y, x} B pair off (by exact Subset.rfl) (by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact vacant
    · exact miss)).1
  simp [sizeB, ne] at big

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H4_R1
