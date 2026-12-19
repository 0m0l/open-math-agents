import OMAStatements.S_arxiv_2303_12046

open OMA.S_arxiv_2303_12046 Filter
namespace OMA.R_arxiv_2303_12046_R1

/-- The overlapping-clique family has sparse random-host certificates. Outside the budget graph,
adding a host edge to the seed creates a copy of the forbidden graph. -/
def H1 : Prop := ∀ (k m : ℕ) (F : SimpleGraph (Fin k)), Nonempty (F ≃g SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | ∃ (S B : SimpleGraph (Fin n)), S ≤ G ∧ ¬ SimpleGraph.IsContained F S ∧
          B.edgeSet.ncard ≤ C*n ∧ ∀ x y, G.Adj x y → ¬ B.Adj x y →
            let T := S ⊔ SimpleGraph.edge x y
          ∃ f : Fin (m+7) ↪ Fin n,
            (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → T.Adj (f i) (f j)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 0) (f i)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 1) (f i)) ∧
            T.Adj (f 0) (f 2) ∧ T.Adj (f 1) (f 2) ∧
            T.Adj (f 0) (f 3) ∧ T.Adj (f 2) (f 3)}) atTop (nhds 1)

/-- The random saturation conjecture for all other forbidden graphs. -/
def H2 : Prop := ∀ (k : ℕ) (F : SimpleGraph (Fin k)), ¬ (∃ m : ℕ, Nonempty (F ≃g SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2)))))) →
    (∃ x y, F.Adj x y ∧ ∀ z, ¬ (F.Adj x z ∧ F.Adj y z)) →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℕ, Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C*n}) atTop (nhds 1)

/-- A certificate allows only budgeted edges in any maximal free extension of its seed.
Conversely, a smallest saturated graph certifies its own size. -/
theorem certified_saturation {n k : ℕ} (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n))
    (he : ∃ x y, F.Adj x y) (b : ℕ) :
    sat F G ≤ b ↔ (∃ (S B : SimpleGraph (Fin n)), S ≤ G ∧ ¬ SimpleGraph.IsContained F S ∧
          B.edgeSet.ncard ≤ b ∧ ∀ x y, G.Adj x y → ¬ B.Adj x y →
            SimpleGraph.IsContained F (S ⊔ SimpleGraph.edge x y)) := by
  classical
  let P (W : SimpleGraph (Fin n)) := W ≤ G ∧ ¬ SimpleGraph.IsContained F W
  have grow (S : SimpleGraph (Fin n)) (hs : P S) :
      ∃ W : SimpleGraph (Fin n), S ≤ W ∧ P W ∧
        ∀ W' : SimpleGraph (Fin n), W' ≤ G → W ≤ W' → ¬ SimpleGraph.IsContained F W' → W' = W := by
    obtain ⟨W, hSW, hW⟩ := Finite.exists_le_maximal (p := P) hs
    exact ⟨W, hSW, hW.1, fun W' hG hle hfree => le_antisymm (hW.2 ⟨hG, hfree⟩ hle) hle⟩
  have bottomFree : P ⊥ := by
    refine ⟨bot_le, ?_⟩
    rintro ⟨f⟩
    obtain ⟨x,y,h⟩ := he
    exact f.toHom.map_rel h
  let sizes : Set ℕ := {a | ∃ W : SimpleGraph (Fin n), W ≤ G ∧ ¬ SimpleGraph.IsContained F W ∧
    (∀ W' : SimpleGraph (Fin n), W' ≤ G → W ≤ W' → ¬ SimpleGraph.IsContained F W' → W' = W) ∧
    W.edgeSet.ncard = a}
  have nonempty : sizes.Nonempty := by
    obtain ⟨W, _, hW, hm⟩ := grow ⊥ bottomFree
    exact ⟨_,W,hW.1,hW.2,hm,rfl⟩
  change sInf sizes ≤ b ↔ _
  constructor
  · intro hb
    obtain ⟨W,hG,hfree,hm,hsize⟩ := Nat.sInf_mem nonempty
    refine ⟨W,W,hG,hfree,hsize.trans_le hb,?_⟩
    intro x y hxy hmissing
    by_contra h
    have hWG := hm (W ⊔ SimpleGraph.edge x y)
      (sup_le hG ((SimpleGraph.edge_le_iff _).mpr (Or.inr hxy))) le_sup_left h
    have hlink : (W ⊔ SimpleGraph.edge x y).Adj x y :=
      Or.inr ((SimpleGraph.edge_adj x y x y).2 ⟨Or.inl ⟨rfl,rfl⟩, hxy.ne⟩)
    exact hmissing (hWG ▸ hlink)
  · rintro ⟨S,B,hSG,hSF,hcount,hprotect⟩
    obtain ⟨W,hSW,hW,hm⟩ := grow S ⟨hSG,hSF⟩
    have hWB : W ≤ B := by
      intro x y hxy
      by_contra hB
      exact hW.2 ((hprotect x y (hW.1 hxy) hB).mono_right
        (sup_le hSW ((SimpleGraph.edge_le_iff _).mpr (Or.inr hxy))))
    have hh : W.edgeSet.ncard ∈ sizes := ⟨W,hW.1,hW.2,hm,rfl⟩
    exact (Nat.sInf_le hh).trans ((Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hWB)).trans hcount)

theorem pattern_copy_iff (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    SimpleGraph.IsContained (SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))) G ↔
    ∃ f : Fin (m+7) ↪ V,
      (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → G.Adj (f i) (f j)) ∧
      (∀ i, 4 ≤ i.val → G.Adj (f 0) (f i)) ∧
      (∀ i, 4 ≤ i.val → G.Adj (f 1) (f i)) ∧
      G.Adj (f 0) (f 2) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 0) (f 3) ∧ G.Adj (f 2) (f 3) := by
  let rel := fun i j : Fin (m+7) =>
    i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
      (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2)))
  change SimpleGraph.IsContained (SimpleGraph.fromRel rel) G ↔ _
  have n0 : (0 : Fin (m+7)).val = 0 := rfl
  have n1 : (1 : Fin (m+7)).val = 1 := by
    change 1 % (m+7) = 1; exact Nat.mod_eq_of_lt (by omega)
  have n2 : (2 : Fin (m+7)).val = 2 := by
    change 2 % (m+7) = 2; exact Nat.mod_eq_of_lt (by omega)
  have n3 : (3 : Fin (m+7)).val = 3 := by
    change 3 % (m+7) = 3; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨copy⟩
    let f : Fin (m+7) ↪ V := ⟨copy, copy.injective⟩
    have localEdge (i j : Fin (m+7)) (h : (SimpleGraph.fromRel rel).Adj i j) :
        G.Adj (f i) (f j) := copy.toHom.map_rel h
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij
      apply localEdge
      simp only [SimpleGraph.fromRel_adj, rel, ne_eq, Fin.ext_iff] at *
      omega
    · intro i hi
      apply localEdge
      simp only [SimpleGraph.fromRel_adj, rel, ne_eq, Fin.ext_iff, n0]
      omega
    · intro i hi
      apply localEdge
      simp only [SimpleGraph.fromRel_adj, rel, ne_eq, Fin.ext_iff, n1]
      omega
    all_goals
      apply localEdge
      apply (SimpleGraph.fromRel_adj _ _ _).2
      constructor
      · intro heq
        have hval := congrArg Fin.val heq
        simp only [n0,n1,n2,n3] at hval
        omega
      · left
        dsimp only [rel]
        simp only [n0,n1,n2,n3]
        decide
  · rintro ⟨f, hD, h0, h1, h02, h12, h03, h23⟩
    have forward (i j : Fin (m+7)) (h : rel i j) : G.Adj (f i) (f j) := by
      rcases h with ⟨hlt, ⟨hj, hi | hi⟩ | ⟨hj, hi⟩ | ⟨hj, hi | hi⟩⟩
      · have hh : i = 0 ∨ i = 1 := by simp only [Fin.ext_iff, n0, n1]; omega
        rcases hh with rfl | rfl
        · exact h0 j hj
        · exact h1 j hj
      · exact hD i j hi hj (fun e => (Nat.ne_of_lt hlt) (congrArg Fin.val e))
      · have jj : j = 2 := Fin.ext (hj.trans n2.symm)
        have ii : i = 0 ∨ i = 1 := by simp only [Fin.ext_iff, n0, n1]; omega
        rcases ii with rfl | rfl <;> subst j
        · exact h02
        · exact h12
      · have ii : i = 0 := Fin.ext (hi.trans n0.symm)
        have jj : j = 3 := Fin.ext (hj.trans n3.symm)
        simpa only [ii,jj] using h03
      · have ii : i = 2 := Fin.ext (hi.trans n2.symm)
        have jj : j = 3 := Fin.ext (hj.trans n3.symm)
        simpa only [ii,jj] using h23
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro i j hij
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hij with ⟨_, h | h⟩
    · exact forward i j h
    · exact (forward j i h).symm


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_12046.main := by
  intro family rest k F edge p hp hp1
  by_cases h : (∃ m : ℕ, Nonempty (F ≃g SimpleGraph.fromRel (fun i j : Fin (m+7) =>
        i.val < j.val ∧ ((4 ≤ j.val ∧ (i.val < 2 ∨ 4 ≤ i.val)) ∨
          (j.val = 2 ∧ i.val ≤ 1) ∨ (j.val = 3 ∧ (i.val = 0 ∨ i.val = 2))))))
  · obtain ⟨m, iso⟩ := h
    obtain ⟨C,hC⟩ := family k m F iso p hp hp1
    obtain ⟨iso⟩ := iso
    refine ⟨C, ?_⟩
    have e : ∃ x y, F.Adj x y := by
      obtain ⟨x,y,h,_⟩ := edge
      exact ⟨x,y,h⟩
    have copies {n : ℕ} (T : SimpleGraph (Fin n)) :
        SimpleGraph.IsContained F T ↔ (∃ f : Fin (m+7) ↪ Fin n,
            (∀ i j, 4 ≤ i.val → 4 ≤ j.val → i ≠ j → T.Adj (f i) (f j)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 0) (f i)) ∧
            (∀ i, 4 ≤ i.val → T.Adj (f 1) (f i)) ∧
            T.Adj (f 0) (f 2) ∧ T.Adj (f 1) (f 2) ∧
            T.Adj (f 0) (f 3) ∧ T.Adj (f 2) (f 3)) :=
      (Iff.intro (fun h => iso.symm.isContained.trans h) (fun h => iso.isContained.trans h)).trans
        (pattern_copy_iff m T)
    simpa only [certified_saturation F _ e, copies] using hC
  · exact rest k F h edge p hp hp1

end OMA.R_arxiv_2303_12046_R1
