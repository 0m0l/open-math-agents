import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1

/-!
# A finite sampling bound for clique transversals

Credit: @ordinarybob. Sample exactly s vertices and remove one vertex from
each contained forbidden set. Two intersecting forbidden sets can share a
single deletion. Counting their simultaneous occurrence gives a binomial
correction for every pair. Maximality always refers to the original graph.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3

open Finset SimpleGraph
open scoped Classical

/-- The outside of the sample together with one common vertex from each
active pair meets every nontrivial maximal clique. -/
theorem sample_transversal {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Finset (Finset (Fin n) × Finset (Fin n)))
    (meet : ∀ p ∈ P, (p.1 ∩ p.2).Nonempty)
    (cover : ∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q)
    (S : Finset (Fin n)) :
    cliqueTransversalNumber G ≤ n-S.card + (P.filter (fun p => p.1 ⊆ S ∨ p.2 ⊆ S)).card := by
  classical
  let A := P.filter (fun p => p.1 ⊆ S ∨ p.2 ⊆ S)
  let pick (p : A) : Fin n := (meet p.val (mem_filter.mp p.property).1).choose
  have chosen (p : A) : pick p ∈ p.val.1 ∩ p.val.2 :=
    (meet p.val (mem_filter.mp p.property).1).choose_spec
  let T := Sᶜ ∪ A.attach.image pick
  have hit : G.IsCliqueTransversal T := by
    intro Q hQ
    by_cases sub : Q ⊆ S
    · obtain ⟨p,hp,hside⟩ := cover Q hQ
      have ha : p ∈ A := mem_filter.mpr ⟨hp,hside.imp (fun h => h.trans sub) (fun h => h.trans sub)⟩
      let z : A := ⟨p,ha⟩
      have hin := mem_inter.mp (chosen z)
      refine ⟨pick z,hside.elim (fun h => h hin.1) (fun h => h hin.2),?_⟩
      exact mem_union_right _ (mem_image.mpr ⟨z,mem_attach _ _,rfl⟩)
    · obtain ⟨v,hv,out⟩ := Finset.not_subset.mp sub
      exact ⟨v,hv,mem_union_left _ (mem_compl.mpr out)⟩
  have minimum : cliqueTransversalNumber G ≤ T.card := csInf_le' ⟨T,hit,rfl⟩
  calc
    cliqueTransversalNumber G ≤ T.card := minimum
    _ ≤ Sᶜ.card + (A.attach.image pick).card := card_union_le ..
    _ ≤ Sᶜ.card + A.attach.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [A,card_compl]

/-- Necessary binomial inequalities for any failure of the target at k.
The same set in both positions counts a single unpaired obstruction. -/
theorem sampling_obstruction {n : ℕ} (G : SimpleGraph (Fin n)) {k s : ℕ}
    (hks : k ≤ s) (hsn : s ≤ n) (bad : n-k < cliqueTransversalNumber G)
    (P : Finset (Finset (Fin n) × Finset (Fin n)))
    (meet : ∀ p ∈ P, (p.1 ∩ p.2).Nonempty) (small : ∀ p ∈ P, (p.1 ∪ p.2).card ≤ s)
    (cover : ∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q) :
    n.choose s * (s+1-k) +
      (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) ≤
      ∑ p ∈ P, ((n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card)) := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard s
  let containing (T : Finset (Fin n)) := U.filter (T ⊆ ·)
  have contains_card (T : Finset (Fin n)) (ht : T.card ≤ s) :
      (containing T).card = (n-T.card).choose (s-T.card) := by
    simpa [containing,U] using card_filter_powersetCard_subset T univ s (subset_univ _) ht
  have lower (S) (hS : S ∈ U) : s+1-k ≤ (P.filter fun p => p.1 ⊆ S ∨ p.2 ⊆ S).card := by
    have hs : S.card = s := (mem_powersetCard.mp hS).2
    have h := sample_transversal G P meet cover S
    omega
  have exchange :
      (∑ S ∈ U, (P.filter fun p => p.1 ⊆ S ∨ p.2 ⊆ S).card) =
      ∑ p ∈ P, (U.filter fun S => p.1 ⊆ S ∨ p.2 ⊆ S).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have total : n.choose s * (s+1-k) ≤ ∑ p ∈ P, (U.filter fun S => p.1 ⊆ S ∨ p.2 ⊆ S).card := by
    rw [← exchange]
    simpa [U] using (sum_le_sum lower : (∑ _S ∈ U, (s+1-k)) ≤ _)
  have pair (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ P) :
      (U.filter fun S => p.1 ⊆ S ∨ p.2 ⊆ S).card +
        (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card) =
        (n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card) := by
    have hA : p.1.card ≤ s := (card_le_card subset_union_left).trans (small p hp)
    have hB : p.2.card ≤ s := (card_le_card subset_union_right).trans (small p hp)
    have unionEq : containing p.1 ∪ containing p.2 =
        U.filter (fun S => p.1 ⊆ S ∨ p.2 ⊆ S) := by
      ext S; simp [containing, and_or_left]
    have interEq : containing p.1 ∩ containing p.2 = containing (p.1 ∪ p.2) := by
      ext S; simp [containing,union_subset_iff]; tauto
    have eq := card_union_add_card_inter (containing p.1) (containing p.2)
    rwa [unionEq,interEq,contains_card _ (small p hp),contains_card _ hA,contains_card _ hB] at eq
  calc
    _ ≤ (∑ p ∈ P, (U.filter fun S => p.1 ⊆ S ∨ p.2 ⊆ S).card) +
        (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) :=
      Nat.add_le_add_right total _
    _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl pair

/-- The purely triangular case after every sampling test fails. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (∀ Q, G.IsBigMaximalClique Q → Q.card ≠ 2) →
    (∀ s, Erdos151.H n ≤ s → s ≤ n → ∀ P : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ P, G.IsBigMaximalClique p.1 ∧ G.IsBigMaximalClique p.2) →
      (∀ p ∈ P, (p.1 ∩ p.2).Nonempty) →
      (∀ p ∈ P, (p.1 ∪ p.2).card ≤ s) →
      (∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q) →
      n.choose s * (s+1-Erdos151.H n) +
        (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) ≤
        ∑ p ∈ P, ((n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- The mixed case also has a maximal edge, so a sample may have to avoid
both pairs and triples of vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (∃ Q, G.IsBigMaximalClique Q ∧ Q.card = 2) →
    (∀ s, Erdos151.H n ≤ s → s ≤ n → ∀ P : Finset (Finset (Fin n) × Finset (Fin n)),
      (∀ p ∈ P, G.IsBigMaximalClique p.1 ∧ G.IsBigMaximalClique p.2) →
      (∀ p ∈ P, (p.1 ∩ p.2).Nonempty) →
      (∀ p ∈ P, (p.1 ∪ p.2).card ≤ s) →
      (∀ Q, G.IsBigMaximalClique Q → ∃ p ∈ P, p.1 ⊆ Q ∨ p.2 ⊆ Q) →
      n.choose s * (s+1-Erdos151.H n) +
        (∑ p ∈ P, (n-(p.1 ∪ p.2).card).choose (s-(p.1 ∪ p.2).card)) ≤
        ∑ p ∈ P, ((n-p.1.card).choose (s-p.1.card) + (n-p.2.card).choose (s-p.2.card))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1.H1 := by
  intro triangle mixed n G four cap core
  classical
  by_contra! bad
  have obstruct := fun (s : ℕ) (lo : Erdos151.H n ≤ s) (hi : s ≤ n)
      (P : Finset (Finset (Fin n) × Finset (Fin n)))
      (_ : ∀ p ∈ P, G.IsBigMaximalClique p.1 ∧ G.IsBigMaximalClique p.2) =>
    sampling_obstruction G lo hi bad P
  by_cases edge : ∃ Q, G.IsBigMaximalClique Q ∧ Q.card = 2
  · exact bad.not_ge (mixed n G four cap core edge obstruct)
  · push Not at edge
    exact bad.not_ge (triangle n G four cap core edge obstruct)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R3
