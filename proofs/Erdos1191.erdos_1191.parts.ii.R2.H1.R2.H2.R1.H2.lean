import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1

-- Step Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2.R1
-- Credit: @poyih
-- H2 := ∀ (S F : Finset ℕ) (k : ℕ),     (∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S,       a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) →     F.card ≤ S.card * k →     ∃ T ⊆ S, S.card ≤ T.card * (2*k+1) ∧       ∀ a ∈ T, ∀ b ∈ T, b < a → a - b ∉ F

/-! DRAFT v4 (Claude Code, round 24) = v3 + the fixes for the three errors of its first compile:
edge membership unfolded through the adjacency iff with `rw` (structured `Sym2.ind`), and
`isNClique_compl` called with its explicit graph argument.
Proof (Turán via Mathlib `SimpleGraph.Extremal.Turan`): on `S` let two elements conflict when their positive
difference lies in `F`. By the Sidon property a positive difference is realised by at most one pair, so this
conflict graph `G` has at most `|F| ≤ k |S|` edges. Let `α` be its independence number; `Gᶜ` has no
`(α + 1)`-clique, so Turán gives `2 α e(Gᶜ) ≤ (α - 1) n²`, while `2 e(G) + 2 e(Gᶜ) = n (n - 1)`. Hence
`n² ≤ α n + 2 α e(G) ≤ α n (2 k + 1)`, i.e. `n ≤ α (2 k + 1)`; a maximum independent set is `T`. -/

namespace Erdos1191Step

open Finset SimpleGraph

/-- Turán's theorem (Mathlib) in the form `2 r e ≤ (r - 1) n²` for an `(r + 1)`-clique-free graph. -/
lemma turan_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 0 < r) (cf : G.CliqueFree (r + 1)) :
    2 * r * #G.edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 := by
  obtain ⟨H, _, maxH⟩ := exists_isTuranMaximal (V := V) hr
  have h1 : #G.edgeFinset ≤ #H.edgeFinset := maxH.2 cf
  have h2 : #H.edgeFinset = #(turanGraph (Fintype.card V) r).edgeFinset :=
    ((isTuranMaximal_iff_nonempty_iso_turanGraph hr).mp maxH).some.card_edgeFinset_eq
  have h3 : 2 * r * #(turanGraph (Fintype.card V) r).edgeFinset ≤ (r - 1) * Fintype.card V ^ 2 :=
    mul_card_edgeFinset_turanGraph_le
  calc 2 * r * #G.edgeFinset ≤ 2 * r * #H.edgeFinset := Nat.mul_le_mul_left _ h1
    _ = 2 * r * #(turanGraph (Fintype.card V) r).edgeFinset := by rw [h2]
    _ ≤ (r - 1) * Fintype.card V ^ 2 := h3

/-- `2 e(G) + 2 e(Gᶜ) = n (n - 1)`, from the degree sums. -/
lemma two_mul_edges_add_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset = Fintype.card V * (Fintype.card V - 1) := by
  rw [← sum_degrees_eq_twice_card_edges, ← sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
  have h : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
    intro v
    have h1 := degree_lt_card_verts (G := G) v
    rw [degree_compl]
    omega
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The conflict graph on `S`: distinct elements whose positive difference lies in `F`. -/
def conflictGraph (S F : Finset ℕ) : SimpleGraph S :=
  SimpleGraph.fromRel fun x y : S => y.1 < x.1 ∧ x.1 - y.1 ∈ F

/-- In a Sidon set a positive difference is realised by at most one pair. -/
lemma sidon_diff {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : b < a) (hcd : d < c) (h : a - b = c - d) : a = c ∧ b = d := by
  rcases hS a ha d hd c hc b hb (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · exfalso
    omega

/-- The conflict graph of a Sidon set has at most `|F|` edges (edge ↦ its positive difference is injective). -/
lemma card_edgeFinset_conflict_le {S F : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ u ∈ S, ∀ v ∈ S, a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    [DecidableRel (conflictGraph S F).Adj] :
    #(conflictGraph S F).edgeFinset ≤ #F := by
  let f : Sym2 S → ℕ := Sym2.lift ⟨fun x y => Nat.dist x.1 y.1, fun x y => Nat.dist_comm _ _⟩
  have hf : ∀ x y : S, f s(x, y) = Nat.dist x.1 y.1 := fun x y => rfl
  have hadj : ∀ x y : S, (conflictGraph S F).Adj x y ↔
      x ≠ y ∧ ((y.1 < x.1 ∧ x.1 - y.1 ∈ F) ∨ (x.1 < y.1 ∧ y.1 - x.1 ∈ F)) := fun x y => by
    simp only [conflictGraph, fromRel_adj]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, hadj] at he
      rw [Finset.mem_coe, hf]
      rcases he with ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [show Nat.dist x.1 y.1 = x.1 - y.1 by unfold Nat.dist; omega]
        exact h2
      · rw [show Nat.dist x.1 y.1 = y.1 - x.1 by unfold Nat.dist; omega]
        exact h2
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | h x y =>
      induction e₂ using Sym2.ind with
      | h u v =>
        rw [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, hadj] at he₁ he₂
        rw [hf, hf] at heq
        unfold Nat.dist at heq
        rw [Sym2.eq_iff]
        rcases he₁ with ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> rcases he₂ with ⟨-, ⟨h3, -⟩ | ⟨h3, -⟩⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS x.2 y.2 u.2 v.2 h1 h3 (by omega)
          exact Or.inl ⟨Subtype.ext e1, Subtype.ext e2⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS x.2 y.2 v.2 u.2 h1 h3 (by omega)
          exact Or.inr ⟨Subtype.ext e1, Subtype.ext e2⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS y.2 x.2 u.2 v.2 h1 h3 (by omega)
          exact Or.inr ⟨Subtype.ext e2, Subtype.ext e1⟩
        · obtain ⟨e1, e2⟩ := sidon_diff hS y.2 x.2 v.2 u.2 h1 h3 (by omega)
          exact Or.inl ⟨Subtype.ext e2, Subtype.ext e1⟩

/-- The arithmetic at the end: `n ≤ α (2 k + 1)`. -/
lemma final_arith {n α e e' k f : ℕ} (hα : 0 < α) (hn : 0 < n)
    (hT : 2 * α * e' ≤ (α - 1) * n ^ 2) (hC : 2 * e + 2 * e' = n * (n - 1))
    (hE : e ≤ f) (hF : f ≤ n * k) : n ≤ α * (2 * k + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, α = a + 1 := ⟨α - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hT hC
  -- hT : 2 (a+1) e' ≤ a (m+1)², hC : 2 e + 2 e' = (m+1) m
  have hEk : e ≤ (m + 1) * k := le_trans hE hF
  have hC2 : (a + 1) * (2 * e + 2 * e') = (a + 1) * ((m + 1) * m) := by rw [hC]
  have hEk2 : (a + 1) * e ≤ (a + 1) * ((m + 1) * k) := Nat.mul_le_mul_left (a + 1) hEk
  -- linear in the monomials: (hC2 - hT) gives m² + m ≤ a m + a + 2 (a + 1) e, then 2 * hEk2
  have key : (m + 1) * (m + 1) ≤ (m + 1) * ((a + 1) * (2 * k + 1)) := by
    nlinarith [hT, hC2, hEk2]
  exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos m)

end Erdos1191Step

open Finset SimpleGraph Erdos1191Step in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1.H2 := by
  classical
  intro S F k hS hF
  obtain ⟨t, ht⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := conflictGraph S F)
  have hsub : t.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
    intro a ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp ha
    exact y.2
  refine ⟨t.map (Function.Embedding.subtype (· ∈ S)), hsub, ?_, ?_⟩
  · rw [Finset.card_map, ht.card_eq]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · have hn : Fintype.card S = S.card := Fintype.card_coe S
      have hα : 0 < (conflictGraph S F).indepNum := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
        have hI : (conflictGraph S F).IsIndepSet (({⟨x0, hx0⟩} : Finset S) : Set S) := by
          rw [Finset.coe_singleton]
          exact Set.pairwise_singleton _ _
        have h1 := hI.card_le_indepNum
        rw [Finset.card_singleton] at h1
        omega
      have cf : (conflictGraph S F)ᶜ.CliqueFree ((conflictGraph S F).indepNum + 1) := by
        intro s hs
        have h1 : (conflictGraph S F).IsNIndepSet ((conflictGraph S F).indepNum + 1) s :=
          (isNClique_compl (G := conflictGraph S F)).mp hs
        have h2 := h1.isIndepSet.card_le_indepNum
        rw [h1.card_eq] at h2
        omega
      have hT := turan_mul_le (conflictGraph S F)ᶜ hα cf
      have hC := two_mul_edges_add_compl (conflictGraph S F)
      have hE := card_edgeFinset_conflict_le (S := S) (F := F) hS
      rw [hn] at hT hC
      exact final_arith hα hpos hT hC hE hF
  · intro a ha b hb hba hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    have hxy : x ≠ y := by
      intro h
      subst h
      exact lt_irrefl _ hba
    have hadj : (conflictGraph S F).Adj x y := by
      simp only [conflictGraph, fromRel_adj]
      exact ⟨hxy, Or.inl ⟨hba, hab⟩⟩
    exact ht.isIndepSet hx hy hxy hadj
