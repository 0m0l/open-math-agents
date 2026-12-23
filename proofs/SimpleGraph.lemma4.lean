import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# Extending a triangle-free graph by one bridge

The bipartite degree gadget and the bridge construction are from the previous proofs on
upstream main; the first solution is credited to @DarkWingMcQuack.
This shortening merges the degree lemmas and works with the induced copy of the gadget directly.
-/

open SimpleGraph Finset Fintype

namespace OMA

def blockGraph (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v | .inr v, .inl u => (u.1 = v.1 ∧ u.2.rev ≤ v.2) ∨ (u.1 = 2 ∧ v.1 ≠ 2) ∨ (u.1 = 3 ∧ v.1 ≠ 3) ∨ (u.1 < 2 ∧ v.1 = 3)
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u => by cases u <;> exact id⟩

def lB (b : Fin 4) : ℕ := if b < 2 then 1 else 3
def rB (b : Fin 4) : ℕ := if b < 2 then 2 else if b = 2 then 1 else 3

lemma sdeg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) [Fintype (G.neighborSet x)] :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [← card_filter, ← card_neighborFinset_eq_degree]; congr 1; ext; simp

lemma deg (n : ℕ) [DecidableRel (blockGraph n).Adj] (x) [Fintype ((blockGraph n).neighborSet x)] : (blockGraph n).degree x =
    Sum.elim (fun p => lB p.1 * n + p.2 + 1) (fun p => rB p.1 * n + p.2 + 1) x := by
  rw [sdeg, sum_sum_type]
  rcases x with ⟨b, i⟩ | ⟨b, i⟩ <;> simp only [sum_prod_type] <;>
    have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff <;>
    fin_cases b <;> simp [Fin.sum_univ_four, blockGraph, lB, rB, h, filter_le_eq_Ici, Fin.card_Ici, Fin.val_rev] <;> omega

lemma cnt (n d : ℕ) [DecidableRel (blockGraph n).Adj] : countDegreeK (blockGraph n) d =
    (if n < d ∧ d ≤ n + n then 3 else 0) + (if 2 * n < d ∧ d ≤ 2 * n + n then 2 else 0) +
    (if 3 * n < d ∧ d ≤ 3 * n + n then 3 else 0) := by
  have h (c : ℕ) : (∑ i : Fin n, if c + (i : ℕ) + 1 = d then 1 else 0) =
      if c < d ∧ d ≤ c + n then 1 else 0 := by
    rw [sum_ite_eq_ite_exists _ fun i j hi hj => Fin.ext (by omega)]
    congr 1; exact propext ⟨fun ⟨i, hi⟩ => by have := i.isLt; omega,
      fun h => ⟨⟨d - c - 1, by omega⟩, by dsimp; omega⟩⟩
  rw [countDegreeK, card_filter, sum_sum_type]
  simp only [sum_prod_type, deg, Sum.elim_inl, Sum.elim_inr, h]
  simp only [Fin.sum_univ_four, lB, rB]
  norm_num; split_ifs <;> omega

lemma mult3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : countDegreeK G d = 3) (hb : ∀ e, countDegreeK G e ≤ 3) : degreeSequenceMultiplicity G = 3 := by
  let ds := degreeSequence G
  have hc (x : ℕ) : ds.count x = countDegreeK G x := by
    simp [ds, degreeSequence, ← Multiset.coe_count, Multiset.count_map, countDegreeK, ← filter_val, card_val, eq_comm]
  have hM : (ds.map fun x => ds.count x).max? = some 3 := List.max?_eq_some_iff.mpr
    ⟨List.mem_map.mpr ⟨d, List.count_pos_iff.mp (by rw [hc, hd]; decide), (hc _).trans hd⟩,
      fun _ h => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; simpa [hc] using hb a⟩
  change ((ds.map fun x => ds.count x).max?).getD 0 = 3; simp [hM]

end OMA

open OMA

theorem OMA.solution : type_of% @SimpleGraph.lemma4 := by
  intro A _ _ G _ _ hG a
  classical
  let n := 2 * card A
  have hn : 0 < n := Nat.mul_pos two_pos (card_pos_iff.2 ⟨a⟩)
  let l : A ≃ ULift (Fin (card A)) := (equivFin A).trans Equiv.ulift.symm
  let w : (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n) := .inl (0, ⟨0, hn⟩)
  let H := (G.comap l.symm).sum (blockGraph n) ⊔ edge (.inl (l a)) (.inr w)
  let i : G ↪g H := ⟨l.toEmbedding.trans .inl, by simp [H, edge_adj]⟩
  have hdeg (b) : H.degree (i b) = G.degree b + if b = a then 1 else 0 := by
    have h : (G.comap l.symm).degree (l b) = G.degree b := by
      convert ((Iso.comap l.symm G).degree_eq (l b)).symm
      exact (l.symm_apply_apply b).symm
    change H.degree (.inl (l b)) = _
    rw [← h, sdeg, sdeg, sum_sum_type]
    by_cases hb : b = a <;> simp [H, edge_adj, hb]
  refine ⟨_, inferInstance, H, inferInstance, i, ?_, by simp [hdeg], fun b hb => by simp [hdeg, hb], ?_⟩
  · intro s hs
    obtain ⟨x, y, z, h1, h2, h3, -⟩ := is3Clique_iff.mp hs
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
      simp [H, edge_adj] at h1 h2 h3
    · exact hG _ (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
    all_goals first
      | (rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ <;> rcases z with ⟨⟩ | ⟨⟩ <;> simp [blockGraph] at h1 h2 h3)
      | grind [SimpleGraph.irrefl]
  · intro K
    let e : _ ≃ ↥(Set.compl (Set.range i)) := Equiv.ofBijective
      (fun b => ⟨.inr b, fun ⟨_, h⟩ => nomatch h⟩)
      ⟨fun _ _ h => Sum.inr_injective (Subtype.ext_iff.1 h), fun
        | ⟨.inl x, h⟩ => (h ⟨l.symm x, congrArg Sum.inl (l.apply_symm_apply x)⟩).elim
        | ⟨.inr y, _⟩ => ⟨y, rfl⟩⟩
    let f : blockGraph n ≃g K := ⟨e, by
      intro x y
      change H.Adj (.inr x) (.inr y) ↔ _
      simp [H, edge_adj]⟩
    have hc (d) : countDegreeK K d = countDegreeK (blockGraph n) d := by
      simp only [countDegreeK, card_filter]
      exact (Fintype.sum_equiv f.toEquiv _ _ fun x => by rw [← f.degree_eq x]; congr).symm
    refine ⟨mult3 K (d := n + 1) ?_ fun d => ?_, ?_⟩
    iterate 2 rw [hc, cnt]; split_ifs <;> omega
    have : Nonempty ↥(Set.compl (Set.range i)) := ⟨e w⟩
    refine K.le_minDegree_of_forall_le_degree _ fun u => ?_
    obtain ⟨b, rfl⟩ := f.surjective u
    rw [f.degree_eq, deg]
    change n ≤ _
    rcases b with ⟨j, k⟩ | ⟨j, k⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, lB, rB] <;> split_ifs <;> omega
