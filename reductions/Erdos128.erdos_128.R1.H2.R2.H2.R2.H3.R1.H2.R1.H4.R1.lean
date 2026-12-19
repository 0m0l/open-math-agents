import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1 hiding H1 H2 H3 H4 main

/- The two directions of the neighborhood cut retain the actual edge count.
   The three leaves distinguish a shared endpoint with adjacent or nonadjacent
   other endpoints, and the case where the two kinds of witness never meet. -/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {x | c x = i}
    let p := fun i => (P i).ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let e := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
    G.CliqueFree 3 → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    12 ≤ n → 3 * n ^ 2 < 25 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ x, c x = 2 → (∃ y, c y = 0 ∧ G.Adj y x) ∧ (∃ y, c y = 1 ∧ G.Adj y x)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * e (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * G.edgeSet.ncard →
    (∃ w : Fin 6 → V, (∀ i, (c (w i)).val = i.val % 3) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧
      (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) ∧
      (∀ x, {i : Fin 6 | G.Adj x (w i)}.ncard ≤ 2) ∧ ∑ i, d (w i) ≤ 2 * n) →
    (∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 < 25 * (n - 2 * d x) * e (N x ∪ N y)) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * e S) →
    (∃ x y, A x y ∧ c x = c y) → (∃ x z, A x z ∧ c x ≠ c z) →
    (∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ G.Adj y z) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * e S ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {x | c x = i}
    let p := fun i => (P i).ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let e := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
    G.CliqueFree 3 → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    12 ≤ n → 3 * n ^ 2 < 25 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ x, c x = 2 → (∃ y, c y = 0 ∧ G.Adj y x) ∧ (∃ y, c y = 1 ∧ G.Adj y x)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * e (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * G.edgeSet.ncard →
    (∃ w : Fin 6 → V, (∀ i, (c (w i)).val = i.val % 3) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧
      (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) ∧
      (∀ x, {i : Fin 6 | G.Adj x (w i)}.ncard ≤ 2) ∧ ∑ i, d (w i) ≤ 2 * n) →
    (∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 < 25 * (n - 2 * d x) * e (N x ∪ N y)) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * e S) →
    (∃ x y, A x y ∧ c x = c y) → (∃ x z, A x z ∧ c x ≠ c z) →
    (∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ ¬ G.Adj y z) →
    (∀ x y z, A x y → A x z → c x = c y → c x ≠ c z → ¬ G.Adj y z) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * e S ≤ n ^ 2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3),
    let n := Fintype.card V
    let P : Fin 3 → Set V := fun i => {x | c x = i}
    let p := fun i => (P i).ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let e := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
    G.CliqueFree 3 → (∀ x y, G.Adj x y → c x ≠ c y) →
    (∀ x y, c x ≠ c y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    12 ≤ n → 3 * n ^ 2 < 25 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ S, (G.induce S).Colorable 2 → 5 * S.ncard < 4 * n) →
    p 2 ≤ p 1 → p 1 ≤ p 0 → n < 5 * p 2 →
    (∀ x, c x = 2 → (∃ y, c y = 0 ∧ G.Adj y x) ∧ (∃ y, c y = 1 ∧ G.Adj y x)) →
    (∀ i j, i ≠ j → p j * n ^ 2 < 25 * (n - 2 * p i) * e (P i ∪ P j)) →
    n * p 2 < 5 * (n - 2 * p 0) * (n - 2 * p 1) →
    n ^ 3 * (n - p 0) < 50 * p 0 * (n - 2 * p 0) * G.edgeSet.ncard →
    (∃ w : Fin 6 → V, (∀ i, (c (w i)).val = i.val % 3) ∧
      (∀ i, G.Adj (w i) (w (i+1))) ∧
      (∀ i j, G.Adj (w i) (w j) → j = i+1 ∨ i = j+1) ∧
      (∀ x, {i : Fin 6 | G.Adj x (w i)}.ncard ≤ 2) ∧ ∑ i, d (w i) ≤ 2 * n) →
    (∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 < 25 * (n - 2 * d x) * e (N x ∪ N y)) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * e S) →
    (∃ x y, A x y ∧ c x = c y) → (∃ x z, A x z ∧ c x ≠ c z) →
    (∀ x y z, A x y → A x z → c x = c y → c x ≠ c z → False) →
    ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * e S ≤ n ^ 2

/-- Keep one independent part in full and fractionally sample the other. -/
lemma two_part_cut {V : Type} [Fintype V] (H : SimpleGraph V)
    (hHH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (H.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (I U : Set V) (hIi_sub_U : I ⊆ U)
    (hIi_indep : H.IsIndepSet I) (hJ_indep : H.IsIndepSet (U \ I))
    (hIi : 2 * I.ncard < Fintype.card V) (hcov : Fintype.card V ≤ 2 * U.ncard) :
    (U \ I).ncard * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * I.ncard) * (H.induce U).edgeSet.ncard := by
  classical
  set n := Fintype.card V
  let If : Finset V := I.toFinset
  let Uf : Finset V := U.toFinset
  let Jf : Finset V := Uf \ If
  have hIf_eq : I = (If : Set V) := by ext z; simp [If]
  have hUf_eq : U = (Uf : Set V) := by ext z; simp [Uf]
  have hJf_eq : U \ I = (Jf : Set V) := by ext z; simp [Jf, Uf, If]
  have hIi_card : I.ncard = #If := by rw [hIf_eq, Set.ncard_coe_finset]
  have hU_card : U.ncard = #Uf := by rw [hUf_eq, Set.ncard_coe_finset]
  have hJ_card : (U \ I).ncard = #Jf := by rw [hJf_eq, Set.ncard_coe_finset]
  have hIf_sub_Uf : If ⊆ Uf := by
    intro z hz
    exact Set.mem_toFinset.mpr (hIi_sub_U (Set.mem_toFinset.mp hz))
  have hcard_add : #If + #Jf = #Uf := by
    have := Finset.card_sdiff_add_card_eq_card hIf_sub_Uf
    change #Jf + #If = #Uf at this
    omega
  have hcov' : n ≤ 2 * #Uf := hU_card ▸ hcov
  have h2Ii_lt : 2 * #If < n := hIi_card ▸ hIi
  have hJf_pos : 0 < #Jf := by omega
  have hJf_indep : ∀ x ∈ Jf, ∀ y ∈ Jf, ¬ H.Adj x y := by
    intro x hx y hy hAdj
    rw [hJf_eq] at hJ_indep
    exact hJ_indep hx hy hAdj.ne hAdj
  have hJf_pos_q : (0 : ℚ) < (#Jf : ℚ) := by exact_mod_cast hJf_pos
  have h2Jf_pos : (0 : ℚ) < 2 * (#Jf : ℚ) := by linarith
  let t : ℚ := ((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ))
  have ht_pos : 0 < t := by
    have hnum : (0 : ℚ) < (n : ℚ) - 2 * (#If : ℚ) := by
      have : (2 * (#If : ℚ)) < (n : ℚ) := by exact_mod_cast h2Ii_lt
      linarith
    exact div_pos hnum h2Jf_pos
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one h2Jf_pos]
    have : (n : ℚ) ≤ 2 * ((#If : ℚ) + (#Jf : ℚ)) := by
      have hle : n ≤ 2 * (#If + #Jf) := by omega
      exact_mod_cast hle
    linarith
  let x : V → ℚ := fun z => if z ∈ If then 1 else if z ∈ Jf then t else 0
  have hbox : ∀ z : V, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp [x]; split_ifs
    · exact ⟨by norm_num, le_refl 1⟩
    · exact ⟨ht_pos.le, ht_le1⟩
    · exact ⟨le_refl 0, by norm_num⟩
  have hdisj : Disjoint If Jf := disjoint_sdiff_self_right
  have hunion_IJ : If ∪ Jf = Uf := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hIf_sub_Uf
  have hsum_x : (n : ℚ) / 2 ≤ ∑ z : V, x z := by
    have hsp : ∑ z : V, x z = (#If : ℚ) * 1 + (#Jf : ℚ) * t := by
      rw [← Finset.sum_subset (Finset.subset_univ Uf)]
      · rw [← hunion_IJ, Finset.sum_union hdisj]
        have hs1 : ∑ z ∈ If, x z = (#If : ℚ) * 1 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro z hz; simp [x, hz]
        have hs2 : ∑ z ∈ Jf, x z = (#Jf : ℚ) * t := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_congr rfl; intro z hz
          have hzni : z ∉ If := Finset.disjoint_right.mp hdisj hz
          simp [x, hz, hzni]
        rw [hs1, hs2]
      · intro z _ hzn
        have hz1 : z ∉ If := fun h => hzn (hIf_sub_Uf h)
        have hz2 : z ∉ Jf := fun h => hzn (Finset.sdiff_subset h)
        simp [x, hz1, hz2]
    rw [hsp]; dsimp [t]
    have hJf_ne : (#Jf : ℚ) ≠ 0 := by exact_mod_cast hJf_pos.ne'
    field_simp [hJf_ne]; linarith
  have hedge_eq : (∑ a : V, ∑ b : V, if H.Adj a b then x a * x b else 0) =
      2 * ((H.induce U).edgeSet.ncard : ℚ) * t := by
    rw [hUf_eq]
    have h2U := two_mul_induce_edgeSet_ncard H Uf
    have hq2U : (2 : ℚ) * ((H.induce (Uf : Set V)).edgeSet.ncard : ℚ) =
        ∑ a ∈ Uf, ∑ b ∈ Uf, if H.Adj a b then (1 : ℚ) else 0 := by
      have hcast : (2 : ℚ) * ((H.induce (Uf : Set V)).edgeSet.ncard : ℚ) =
          ∑ a ∈ Uf, (#(Uf.filter (H.Adj a)) : ℚ) := by
        exact_mod_cast h2U
      rw [hcast]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
    have hzero_out : ∀ a : V, a ∉ Uf → (∑ b : V, if H.Adj a b then x a * x b else 0) = 0 := by
      intro a ha
      have ha1 : a ∉ If := fun h => ha (hIf_sub_Uf h)
      have ha2 : a ∉ Jf := fun h => ha (Finset.sdiff_subset h)
      apply Finset.sum_eq_zero; intro b _; simp [x, ha1, ha2]
    rw [← Finset.sum_subset (Finset.subset_univ Uf) (fun a _ ha => hzero_out a ha)]
    have hinner : ∀ a ∈ Uf,
        (∑ b : V, if H.Adj a b then x a * x b else 0) =
        (∑ b ∈ Uf, if H.Adj a b then (1 : ℚ) else 0) * t := by
      intro a ha
      rw [← Finset.sum_subset (Finset.subset_univ Uf)]
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b hb
        by_cases hadj : H.Adj a b
        · simp only [hadj, ↓reduceIte, one_mul]
          rw [← hunion_IJ] at ha hb
          rcases Finset.mem_union.mp ha with haI | haJ <;> rcases Finset.mem_union.mp hb with hbI | hbJ
          · exact (hIi_indep (Set.mem_toFinset.mp haI) (Set.mem_toFinset.mp hbI) hadj.ne hadj).elim
          · have hbni : b ∉ If := Finset.disjoint_right.mp hdisj hbJ
            simp [x, haI, hbJ, hbni]
          · have hani : a ∉ If := Finset.disjoint_right.mp hdisj haJ
            simp [x, haJ, hani, hbI]
          · exact (hJf_indep a haJ b hbJ hadj).elim
        · simp [hadj]
      · intro b _ hb
        have hb1 : b ∉ If := fun h => hb (hIf_sub_Uf h)
        have hb2 : b ∉ Jf := fun h => hb (Finset.sdiff_subset h)
        simp [x, hb1, hb2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← hq2U]
  by_contra hle; push Not at hle
  rw [hIi_card, hJ_card] at hle
  have hle_q : 25 * ((n - 2 * #If : ℕ) : ℚ) * ((H.induce U).edgeSet.ncard : ℚ) ≤
      (#Jf : ℚ) * (n : ℚ) ^ 2 := by exact_mod_cast hle
  have hsub_cast : ((n - 2 * #If : ℕ) : ℚ) = (n : ℚ) - 2 * (#If : ℚ) := by
    rw [Nat.cast_sub h2Ii_lt.le]; push_cast; rfl
  rw [hsub_cast] at hle_q
  have hquad_le : 25 * (∑ a : V, ∑ b : V, if H.Adj a b then x a * x b else 0) ≤ (n : ℚ) ^ 2 := by
    rw [hedge_eq]; dsimp only [t]
    have h1 : 25 * (2 * ((H.induce U).edgeSet.ncard : ℚ) *
        (((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ)))) =
        (25 * ((n : ℚ) - 2 * (#If : ℚ)) * ((H.induce U).edgeSet.ncard : ℚ)) / (#Jf : ℚ) := by
      rw [eq_div_iff hJf_pos_q.ne']
      calc 25 * (2 * ((H.induce U).edgeSet.ncard : ℚ) *
            (((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ)))) * (#Jf : ℚ)
          = 25 * ((H.induce U).edgeSet.ncard : ℚ) *
            ((((n : ℚ) - 2 * (#If : ℚ)) / (2 * (#Jf : ℚ))) * (2 * (#Jf : ℚ))) := by ring
        _ = 25 * ((H.induce U).edgeSet.ncard : ℚ) *
            ((n : ℚ) - 2 * (#If : ℚ)) := by rw [div_mul_cancel₀ _ h2Jf_pos.ne']
        _ = 25 * ((n : ℚ) - 2 * (#If : ℚ)) * ((H.induce U).edgeSet.ncard : ℚ) := by ring
    rw [h1, div_le_iff₀ hJf_pos_q]; linarith
  obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half H x hbox hsum_x hquad_le
  exact absurd hV2 (not_le.mpr (hHH V' hV1))


/-- A Case A pair in a counterexample satisfies the sharper common-neighbor ceiling. -/
lemma common_ceiling {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (hHH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (x y : V) (hcov : Fintype.card V ≤ 2 * (G.neighborSet x ∪ G.neighborSet y).ncard) :
    500 * (G.neighborSet x ∩ G.neighborSet y).ncard < 109 * Fintype.card V := by
  classical
  let n := Fintype.card V
  let c := (G.neighborSet x ∩ G.neighborSet y).ncard
  let a := (G.neighborSet x \ G.neighborSet y).ncard
  let d := (G.neighborSet x).ncard
  have had : a + c = d := by
    rw [add_comm]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
  have hd : 5 * d < 2 * n := deg_lt_two_fifths_of_alpha G hTF hα x
  have hcut : n ^ 2 < 50 * a * (n / 2 - d) := by
    by_contra! h
    obtain ⟨S, hS, he⟩ := caseA_cut_sparse_half G hTF hα x y hcov h
    exact (not_le_of_gt (hHH S hS)) he
  have hk : d ≤ n / 2 := by omega
  have hq : (n : ℤ) ^ 2 < 50 * (a : ℤ) * (((n / 2 : ℕ) : ℤ) - (d : ℤ)) := by
    have hcast : ((n ^ 2 : ℕ) : ℤ) < ((50 * a * (n / 2 - d) : ℕ) : ℤ) := by
      exact_mod_cast hcut
    push_cast [Nat.cast_sub hk] at hcast
    exact hcast
  have hr : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) - (d : ℤ) := by exact sub_nonneg.mpr (by exact_mod_cast hk)
  have ha : (0 : ℤ) ≤ a := by positivity
  have htwice : 2 * ((a : ℤ) + (((n / 2 : ℕ) : ℤ) - (d : ℤ))) ≤ (n : ℤ) - 2 * c := by
    have h2k : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    omega
  by_contra! h
  have hcn : 500 * (c : ℤ) ≥ 109 * (n : ℤ) := by exact_mod_cast h
  have hle : 500 * ((a : ℤ) + (((n / 2 : ℕ) : ℤ) - (d : ℤ))) ≤ 141 * (n : ℤ) := by omega
  have hnonneg : 0 ≤ 500 * ((a : ℤ) + (((n / 2 : ℕ) : ℤ) - (d : ℤ))) := by
    linarith only [ha, hr]
  have hsq := mul_le_mul hle hle hnonneg (by positivity : (0 : ℤ) ≤ 141 * n)
  have hamgm := sq_nonneg ((a : ℤ) - (((n / 2 : ℕ) : ℤ) - (d : ℤ)))
  nlinarith only [hq, hsq, hamgm, sq_nonneg (n : ℤ)]

lemma subset_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V)
    (hHH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (S : Set V) (hS : Fintype.card V ≤ 2 * S.ncard) :
    2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard := by
  classical
  have hcard := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at hcard
  have hcut := complement_edge_lower_bound G hn hHH Sᶜ (by omega)
  have hsub : Fintype.card V - (Sᶜ).ncard = S.ncard := by omega
  rwa [hsub, ← Set.compl_eq_univ_sdiff, compl_compl] at hcut

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 V inst G c
  dsimp only
  intro hTF hcol hmax hn hlo hhi hα hbip hp21 hp10 hp2
    hP2neighbors hpairs hhyper hpet hC6 hmono hbi _hcommon
  classical
  by_contra! hHH
  let n := Fintype.card V
  let N := G.neighborSet
  let A := fun x y => x ≠ y ∧ ¬ G.Adj x y ∧ n ≤ 2 * (N x ∪ N y).ncard
  have hcuts : ∀ x y, A x y →
      500 * (N x ∩ N y).ncard < 109 * n ∧
      (N y \ N x).ncard * n ^ 2 <
        25 * (n - 2 * (N x).ncard) * (G.induce (N x ∪ N y)).edgeSet.ncard := by
    intro x y ⟨_, _, hcov⟩
    refine ⟨common_ceiling G hTF hα hHH x y hcov, ?_⟩
    have hI : G.IsIndepSet (N x) := by
      intro a ha b hb _ hab
      exact not_adj_of_cliqueFree_three hTF ha hab hb
    have hJ : G.IsIndepSet ((N x ∪ N y) \ N x) := by
      intro a ha b hb _ hab
      exact not_adj_of_cliqueFree_three hTF (ha.1.resolve_left ha.2) hab
        (hb.1.resolve_left hb.2)
    have hd := deg_lt_two_fifths_of_alpha G hTF hα x
    have hcut := two_part_cut G hHH (N x) (N x ∪ N y) Set.subset_union_left hI hJ
      (by dsimp [N]; omega) hcov
    have hdiff : (N x ∪ N y) \ N x = N y \ N x := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    simpa only [hdiff] using hcut
  have hfloors : ∀ S : Set V, n ≤ 2 * S.ncard →
      2 * S.ncard ^ 2 < 25 * (G.induce S).edgeSet.ncard :=
    subset_floor G (by omega) hHH
  have hm : ∃ x y, A x y ∧ c x = c y := by
    obtain ⟨x, y, hxy, hc, hu⟩ := hmono
    exact ⟨x, y, ⟨hxy, fun ha => hcol x y ha hc, hu⟩, hc⟩
  have hb : ∃ x y, A x y ∧ c x ≠ c y := by
    obtain ⟨x, y, hc, ha, hu⟩ := hbi
    exact ⟨x, y, ⟨fun h => hc (congrArg c h), ha, hu⟩, hc⟩
  have solution : ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧
      50 * (G.induce S).edgeSet.ncard ≤ n ^ 2 := by
    by_cases hadj : ∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ G.Adj y z
    · exact h1 V G c hTF hcol hmax hn hlo hhi hα hbip hp21 hp10 hp2
        hP2neighbors hpairs hhyper hpet hC6 hcuts hfloors hm hb hadj
    have hnoadj : ∀ x y z, A x y → A x z → c x = c y → c x ≠ c z → ¬ G.Adj y z :=
      fun x y z hxy hxz hcy hcz h => hadj ⟨x, y, z, hxy, hxz, hcy, hcz, h⟩
    by_cases hshared : ∃ x y z, A x y ∧ A x z ∧ c x = c y ∧ c x ≠ c z ∧ ¬ G.Adj y z
    · exact h2 V G c hTF hcol hmax hn hlo hhi hα hbip hp21 hp10 hp2
        hP2neighbors hpairs hhyper hpet hC6 hcuts hfloors hm hb
        hshared hnoadj
    · exact h3 V G c hTF hcol hmax hn hlo hhi hα hbip hp21 hp10 hp2
        hP2neighbors hpairs hhyper hpet hC6 hcuts hfloors hm hb
        (fun x y z hxy hxz hcy hcz => hshared ⟨x, y, z, hxy, hxz, hcy, hcz,
          hnoadj x y z hxy hxz hcy hcz⟩)
  obtain ⟨S, hS, he⟩ := solution
  exact (not_le_of_gt (hHH S hS)) he

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H2_R1_H4_R1
