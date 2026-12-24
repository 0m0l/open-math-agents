-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private abbrev Fits (C : SimpleGraph (Fin 21)) :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
    (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      ¬ C.Adj (f i) (f j)

private def tag : Fin 11 → Fin 3 := ![1, 0, 1, 0, 1, 2, 2, 1, 2, 2, 2]

private lemma pack (C : SimpleGraph (Fin 21)) (U V W : Finset (Fin 21))
    (hU : U.card = 2) (hV : V.card = 4) (hW : W.card = 5)
    (huv : Disjoint U V) (huw : Disjoint U W) (hvw : Disjoint V W)
    (hu : ∀ x ∈ U, ∀ y ∈ U, ¬ C.Adj x y)
    (hvwInd : ∀ x ∈ V ∪ W, ∀ y ∈ V ∪ W, ¬ C.Adj x y)
    (huwInd : ∀ x ∈ U, ∀ y ∈ W, ¬ C.Adj x y) : Fits C := by
  let T : Fin 3 → Finset (Fin 21) := ![U, V, W]
  have card (k : Fin 3) : Fintype.card {i : Fin 11 // tag i = k} = (T k).card := by
    fin_cases k
    · change _ = U.card; rw [hU]; decide
    · change _ = V.card; rw [hV]; decide
    · change _ = W.card; rw [hW]; decide
  let e (k : Fin 3) : {i : Fin 11 // tag i = k} ≃ T k :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, card])
  let f (i : Fin 11) := (e (tag i) ⟨i, rfl⟩).1
  have hf (i : Fin 11) : f i ∈ T (tag i) := (e _ _).2
  have dis (k l : Fin 3) (hk : k ≠ l) : Disjoint (T k) (T l) := by
    fin_cases k <;> fin_cases l <;> first
      | exact (hk rfl).elim
      | exact huv | exact huv.symm | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  have inj : Function.Injective f := by
    intro i j hij
    by_cases h : tag i = tag j
    · let a : {x : Fin 11 // tag x = tag i} := ⟨i, rfl⟩
      let b : {x : Fin 11 // tag x = tag i} := ⟨j, h.symm⟩
      have hb : (e (tag i) b).1 = f j := by
        dsimp only [b, f]; generalize tag i = k at h ⊢; subst k; rfl
      exact congrArg Subtype.val ((e _).injective
        (show e (tag i) a = e (tag i) b from Subtype.ext (hij.trans hb.symm)))
    · exact (Finset.disjoint_left.mp (dis _ _ h) (hf i) (hij ▸ hf j)).elim
  refine ⟨⟨f, inj⟩, ?_⟩
  have bits : ∀ i j : Fin 11, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      (tag i).val + (tag j).val ≠ 1 := by decide
  have check (k l : Fin 3) (x y : Fin 21) (hx : x ∈ T k) (hy : y ∈ T l)
      (hh : k.val + l.val ≠ 1) : ¬ C.Adj x y := by
    fin_cases k <;> fin_cases l <;> first
      | exact (hh rfl).elim
      | exact hu x hx y hy
      | exact huwInd x hx y hy
      | exact fun h => huwInd y hy x hx h.symm
      | apply hvwInd x _ y _ <;> first
          | exact Finset.mem_union_left _ hx | exact Finset.mem_union_right _ hx
          | exact Finset.mem_union_left _ hy | exact Finset.mem_union_right _ hy
  exact fun i j hij hb => check _ _ _ _ (hf i) (hf j) (bits i j hij hb)

private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x; simp only [W, Finset.mem_union, Finset.mem_filter]; tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := fun huJ => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx; exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v)
        ((G.mem_neighborFinset v a).mp (hJn ha)) ((G.mem_neighborFinset v b).mp (hJn hb)) hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by have := hdeg4 v; omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]; omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK)) (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK)) (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx; exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

private lemma relabel_found {C : SimpleGraph (Fin 21)} (σ : Equiv.Perm (Fin 21))
    (h : Fits (C.comap σ)) : Fits C := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 21)
    (A B : Finset (Fin 21)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 21),
      (∀ i : Fin 21, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 21, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 21) := Finset.univ.filter fun i : Fin 21 => i.val < a
  let P2 : Finset (Fin 21) := Finset.univ.filter fun i : Fin 21 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 21 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x; simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 21 :=
      ⟨fun k => ⟨a + k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P2 = Finset.map emb2 Finset.univ := by
      ext x; simp only [P2, emb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨⟨x.val - a, by omega⟩, ?_⟩, ?_⟩
      · apply Fin.ext; change a + (x.val - a) = x.val; omega
      · rintro ⟨k, rfl⟩; exact ⟨by change a ≤ a + k.val; omega, by change a + k.val < a + b; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPdis : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2; omega
  let Rsrc : Finset (Fin 21) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 21) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 21 → Fin 21 := fun x =>
    if hx1 : x ∈ P1 then (e1 ⟨x, hx1⟩).1
    else if hx2 : x ∈ P2 then (e2 ⟨x, hx2⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx1, hx2])⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hx1 : x ∈ P1 <;> by_cases hy1 : y ∈ P1
    · simp only [toF, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ P2
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.disjoint_left.mp hdis (hxy ▸ (e1 _).2) (e2 _).2).elim
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact (Finset.disjoint_left.mp hdis (e1 _).2 (hxy ▸ (e2 _).2)).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy.symm ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2 <;> by_cases hy2 : y ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toF ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change toF i ∈ A; simp only [toF, dif_pos hmem]; exact (e1 _).2
  · intro i hlo hhi
    have hn1 : i ∉ P1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hmem2 : i ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
    change toF i ∈ B; simp only [toF, dif_neg hn1, dif_pos hmem2]; exact (e2 _).2

private lemma comap_cliqueFree {C : SimpleGraph (Fin 21)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 21)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_degree {C : SimpleGraph (Fin 21)} (σ : Equiv.Perm (Fin 21)) (v : Fin 21) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

private lemma comap_no_indep {k : ℕ} {C : SimpleGraph (Fin 21)}
    (hno : ∀ I : Finset (Fin 21), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 21)))
    (σ : Equiv.Perm (Fin 21)) :
    ∀ I : Finset (Fin 21), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 21)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

private lemma bound_deg_of_no_indep {k : ℕ} {C : SimpleGraph (Fin 21)} (ht : C.CliqueFree 3)
    (hno : ∀ I : Finset (Fin 21), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin 21))) :
    ∀ v : Fin 21, C.degree v ≤ k := by
  intro v
  by_contra hgt
  have hle : k + 1 ≤ (C.neighborFinset v).card := by rw [C.card_neighborFinset_eq_degree v]; omega
  obtain ⟨I, hIn, hIk⟩ := Finset.exists_subset_card_eq hle
  refine hno I hIk fun x hx y hy hne hadj =>
    C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp (hIn hx)) ((C.mem_neighborFinset v y).mp (hIn hy)) hne hadj

private lemma pack_obstruction (C : SimpleGraph (Fin 21))
    (hS9 : ∀ i j : Fin 21, i.val < 9 → j.val < 9 → ¬ C.Adj i j)
    (hno : ¬ Fits C) :
    ∀ u v : Fin 21, 9 ≤ u.val → 9 ≤ v.val → u ≠ v → ¬ C.Adj u v →
      5 ≤ ((Finset.univ.filter fun s : Fin 21 => s.val < 9).filter fun s => C.Adj u s ∨ C.Adj v s).card := by
  intro u v hu hv hne hnuv
  by_contra hlt
  let S : Finset (Fin 21) := Finset.univ.filter fun s : Fin 21 => s.val < 9
  have hScard : S.card = 9 := by decide
  let N := S.filter fun s => C.Adj u s ∨ C.Adj v s
  let W0 := S.filter fun s => ¬ (C.Adj u s ∨ C.Adj v s)
  have hsum : N.card + W0.card = S.card := Finset.card_filter_add_card_filter_not _
  have hNlt5 : N.card < 5 := by change ¬ 5 ≤ N.card at hlt; omega
  have hW0ge5 : 5 ≤ W0.card := by omega
  obtain ⟨W, hWW0, hW5⟩ := Finset.exists_subset_card_eq hW0ge5
  have hWS : W ⊆ S := hWW0.trans (Finset.filter_subset _ _)
  let V := S \ W
  have hV4 : V.card = 4 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWS, hScard, hW5]
  let U : Finset (Fin 21) := {u, v}
  have hU2 : U.card = 2 := Finset.card_pair hne
  have huS : u ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hvS : v ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hUS : Disjoint U S := Finset.disjoint_left.mpr fun x hx hxS => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact huS hxS
    · rw [Finset.mem_singleton] at hx; subst hx; exact hvS hxS
  have hUV : Disjoint U V := hUS.mono_right Finset.sdiff_subset
  have hUW : Disjoint U W := hUS.mono_right hWS
  have hVW : Disjoint V W := Finset.sdiff_disjoint
  have hUind : ∀ x ∈ U, ∀ y ∈ U, ¬ C.Adj x y := fun x hx y hy hadj => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact C.loopless.irrefl _ hadj
    · exact hnuv hadj
    · exact hnuv hadj.symm
    · exact C.loopless.irrefl _ hadj
  have hVWind : ∀ x ∈ V ∪ W, ∀ y ∈ V ∪ W, ¬ C.Adj x y := fun x hx y hy => by
    have hxS : x ∈ S := (Finset.union_subset Finset.sdiff_subset hWS) hx
    have hyS : y ∈ S := (Finset.union_subset Finset.sdiff_subset hWS) hy
    exact hS9 x y (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hyS).2
  have hUWind : ∀ x ∈ U, ∀ y ∈ W, ¬ C.Adj x y := fun x hx y hy hadj => by
    have hno_adj := (Finset.mem_filter.mp (hWW0 hy)).2
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hno_adj (Or.inl hadj)
    · exact hno_adj (Or.inr hadj)
  exact hno (pack C U V W hU2 hV4 hW5 hUV hUW hVW hUind hVWind hUWind)

/-- Order 11 (Fin 21), independence number 9: {0..8} is an independent 9-set, {9..12} is a
disjoint independent 4-set, and every non-adjacent pair outside {0..8} covers at least 5 vertices
of {0..8}. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 9) →
    (∀ I : Finset (Fin 21), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ i j : Fin 21, i.val < 9 → j.val < 9 → ¬ C.Adj i j) →
    (∀ i j : Fin 21, 9 ≤ i.val → i.val < 13 → 9 ≤ j.val → j.val < 13 → ¬ C.Adj i j) →
    (∀ u v : Fin 21, 9 ≤ u.val → 9 ≤ v.val → u ≠ v → ¬ C.Adj u v →
      5 ≤ ((Finset.univ.filter fun s : Fin 21 => s.val < 9).filter fun s => C.Adj u s ∨ C.Adj v s).card) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order 11 (Fin 21), independence number 8: deg <= 8, no independent 9-set, {0..7} is an
independent 8-set, and {8..11} is a disjoint independent 4-set. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 8) →
    (∀ I : Finset (Fin 21), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ i j : Fin 21, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 21, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order 11 (Fin 21), independence number at most 7: deg <= 7, no independent 8-set, {0..5}
is an independent 6-set, and {6..10} is a disjoint independent 5-set. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ i j : Fin 21, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 21, 6 ≤ i.val → i.val < 11 → 6 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 C ht hdeg9 hno10 hA6 hB5
  by_cases hind9 : ∃ I : Finset (Fin 21), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 21))
  · obtain ⟨A, hAcard, hAind⟩ := hind9
    have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 21)).card := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]; decide
    obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
    have hdis : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
    obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 9 + 4 ≤ 21) A B hAcard hBcard hdis
    apply relabel_found σ
    let C' := C.comap σ
    by_cases hFits : Fits C'
    · exact hFits
    have hS9 : ∀ i j : Fin 21, i.val < 9 → j.val < 9 → ¬ C'.Adj i j := fun i j hi hj hadj =>
      hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
    exact h1 C' (comap_cliqueFree ht σ)
      (fun v => (comap_degree (C := C) σ v).le.trans (hdeg9 (σ v)))
      (comap_no_indep hno10 σ) hS9
      (fun i j hi1 hi2 hj1 hj2 hadj =>
        hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj)
      (pack_obstruction C' hS9 hFits)
  · push Not at hind9
    have hdeg8 : ∀ v : Fin 21, C.degree v ≤ 8 := bound_deg_of_no_indep ht hind9
    by_cases hind8 : ∃ I : Finset (Fin 21), I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 21))
    · obtain ⟨A, hAcard, hAind⟩ := hind8
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 21)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]; decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 8 + 4 ≤ 21) A B hAcard hBcard hdis
      apply relabel_found σ
      exact h2 (C.comap σ) (comap_cliqueFree ht σ)
        (fun v => (comap_degree (C := C) σ v).le.trans (hdeg8 (σ v)))
        (comap_no_indep hind9 σ)
        (fun i j hi hj hadj => hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj)
        (fun i j hi1 hi2 hj1 hj2 hadj =>
          hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj)
    · push Not at hind8
      have hdeg7 : ∀ v : Fin 21, C.degree v ≤ 7 := bound_deg_of_no_indep ht hind8
      exact h3 C ht hdeg7 hind8 hA6 hB5

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1
