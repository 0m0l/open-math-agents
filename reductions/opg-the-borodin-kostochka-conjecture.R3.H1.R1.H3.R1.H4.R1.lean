import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H4_R1
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

/-- Claim 41 and the duplicate-vertex argument shared with Claim 43. -/
def H1 : Prop :=
  Classical.choose densitySpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Classical.choose minimalSpec G → Classical.choose basicSpec G →
    Classical.choose strongPotentialSpec G →
    let D := fun x => Classical.choose degreeSpec G x
    let C := fun x => Classical.choose clusterSpec G x
    ∀ x, D x = 4 → 2 ≤ (C x).ncard → ∀ v ∈ G.neighborSet x \ C x,
      5 ≤ D v →
      (¬ Classical.choose inFourSpec G x ∨
        ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ x ∈ Q ∧ v ∈ Q) →
      4 + (C x).ncard ≤ D v

/-- Claim 42, including the equal-order and equal-size comparison. -/
def H2 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  Classical.choose splitsSpec → Classical.choose oreCliqueSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Classical.choose minimalSpec G → Classical.choose basicSpec G →
    Classical.choose strongPotentialSpec G →
    (∀ x, Classical.choose degreeSpec G x = 4 →
      2 ≤ (Classical.choose clusterSpec G x).ncard →
      ∀ v ∈ G.neighborSet x \ Classical.choose clusterSpec G x,
        (∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ x ∈ Q ∧ v ∈ Q) →
        4 + (Classical.choose clusterSpec G x).ncard ≤ Classical.choose degreeSpec G v) →
    Classical.choose adjacentClustersSpec G

/-- Claim 46. Apply the previous results, including the degree bound of Claim 43. -/
def H3 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  Classical.choose splitsSpec → Classical.choose oreCliqueSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Classical.choose minimalSpec G → Classical.choose basicSpec G →
    Classical.choose strongPotentialSpec G →
    Classical.choose clusterDegreesSpec G → Classical.choose singletonClustersSpec G

theorem main : H1 → H2 → H3 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1.H4 := by
  classical
  intro duplicate substitute merge density bounds splits clique V _ G minimum basic strong
  have facts := basic
  rw [Classical.choose_spec basicSpec] at facts
  have cliqueCluster := facts.2.2.2.2.2.2.1
  have together :
      ∀ x, Classical.choose degreeSpec G x = 4 →
        2 ≤ (Classical.choose clusterSpec G x).ncard →
        ∀ v ∈ G.neighborSet x \ Classical.choose clusterSpec G x,
          (∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ x ∈ Q ∧ v ∈ Q) →
          4 + (Classical.choose clusterSpec G x).ncard ≤ Classical.choose degreeSpec G v := by
    intro x hx hc v hv hQ
    obtain ⟨Q, hClique, hCard, hxQ, hvQ⟩ := hQ
    apply duplicate density V G minimum basic strong x hx hc v hv _ (Or.inr ⟨Q,hClique,hCard,hxQ,hvQ⟩)
    have hmin := facts.1 v
    by_contra! hd
    exact hv.2 (cliqueCluster Q hClique hCard x hxQ hx ▸ ⟨hvQ, by omega⟩)
  have adjacent := substitute density bounds splits clique V G minimum basic strong together
  have adjacent' := adjacent
  rw [Classical.choose_spec adjacentClustersSpec] at adjacent'
  have degrees : Classical.choose clusterDegreesSpec G := by
    rw [Classical.choose_spec clusterDegreesSpec]
    intro x hx hc v hv hCase
    rcases hCase with hNo | hQ
    · apply duplicate density V G minimum basic strong x hx hc v hv _ (Or.inl hNo)
      have hmin := facts.1 v
      by_contra! hd
      have hv4 : Classical.choose degreeSpec G v = 4 := by omega
      have hNe : ¬ Classical.choose twinsSpec G x v := by
        intro ht
        apply hv.2
        rw [Classical.choose_spec clusterSpec]
        exact ⟨hv4, ht⟩
      rcases le_total (Classical.choose clusterSpec G v).ncard
          (Classical.choose clusterSpec G x).ncard with hLe | hLe
      · exact hNo (adjacent' x v hv.1 hx hv4 hNe hLe).1
      · have hNe' : ¬ Classical.choose twinsSpec G v x := by
          rw [Classical.choose_spec twinsSpec] at hNe ⊢
          exact fun h => hNe h.symm
        have hOne := (adjacent' v x (G.adj_symm hv.1) hv4 hx hNe' hLe).2
        omega
    · exact together x hx hc v hv hQ
  have single := merge density bounds splits clique V G minimum basic strong degrees
  have single' := single
  rw [Classical.choose_spec singletonClustersSpec] at single'
  refine ⟨degrees, adjacent, single, ?_, ?_⟩
  · intro Q hClique hCard
    by_cases hSome : ({v ∈ Q | Classical.choose degreeSpec G v = 4} : Set V).Nonempty
    · obtain ⟨x, hxQ, hx4⟩ := hSome
      calc
        _ = (Classical.choose clusterSpec G x).ncard :=
          congrArg Set.ncard (cliqueCluster Q hClique hCard x hxQ hx4).symm
        _ ≤ 1 := (single' x hx4).le
    · have hZero : ({v ∈ Q | Classical.choose degreeSpec G v = 4} : Set V) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hSome
      rw [hZero, Set.ncard_empty]
      decide
  · intro a b hab ha hb v hv
    have hNe : ¬ Classical.choose twinsSpec G a b := by
      intro ht
      have hs := single' a ha
      rw [Classical.choose_spec clusterSpec] at hs
      have hSelf : Classical.choose twinsSpec G a a := by
        rw [Classical.choose_spec twinsSpec]
      have hSub : ({a,b} : Set V) ⊆ {y | Classical.choose degreeSpec G y = 4 ∧
          Classical.choose twinsSpec G a y} := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with hya | hyb
        · subst y
          exact ⟨ha, hSelf⟩
        · have h : y = b := Set.mem_singleton_iff.mp hyb
          subst y
          exact ⟨hb, ht⟩
      have hCard := Set.ncard_le_ncard hSub
      rw [Set.ncard_pair hab.ne, hs] at hCard
      omega
    have hNe' : ¬ Classical.choose twinsSpec G b a := by
      rw [Classical.choose_spec twinsSpec] at hNe ⊢
      exact fun h => hNe h.symm
    have hEq : (Classical.choose clusterSpec G a).ncard =
        (Classical.choose clusterSpec G b).ncard := (single' a ha).trans (single' b hb).symm
    rcases Set.mem_insert_iff.mp hv with hva | hv
    · rw [hva]
      exact (adjacent' a b hab ha hb hNe hEq.ge).1
    · have : v = b := Set.mem_singleton_iff.mp hv
      subst v
      exact (adjacent' b a hab.symm hb ha hNe' hEq.le).1

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H4_R1
