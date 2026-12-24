import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H3_R1

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H3.R1.H1
-- Credit: @zhongyuhaole

namespace OMA.R1H3R1H1Proof

open SimpleGraph Finset OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section Helpers

private lemma isTree_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTree ↔ H.IsTree := by
  constructor
  · intro h
    haveI : Nonempty W := h.connected.nonempty.map e
    refine ⟨?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := h.connected (e.symm a) (e.symm b)
      have hw : H.Reachable (e (e.symm a)) (e (e.symm b)) := w.map e.toHom |>.reachable
      simpa using hw
    · intro a c hc
      let c' := c.map e.symm.toHom
      have hc' : c'.IsCycle := hc.map e.symm.injective
      exact h.isAcyclic c' hc'
  · intro h
    haveI : Nonempty V := h.connected.nonempty.map e.symm
    refine ⟨?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := h.connected (e a) (e b)
      have hw : G.Reachable (e.symm (e a)) (e.symm (e b)) := w.map e.symm.toHom |>.reachable
      simpa using hw
    · intro a c hc
      let c' := c.map e.toHom
      have hc' : c'.IsCycle := hc.map e.injective
      exact h.isAcyclic c' hc'

private lemma edgeSet_fromEdgeSet_of_not_isDiag {V : Type*} {S : Set (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, hS e h⟩⟩

private lemma walk_preserves_set {V : Type*} {T : Set (Sym2 V)} {A : Set V}
    (hclosed : ∀ a b : V, s(a, b) ∈ T → (a ∈ A ↔ b ∈ A))
    {x y : V} (w : (SimpleGraph.fromEdgeSet T).Walk x y) : x ∈ A → y ∈ A := by
  induction w with
  | nil => exact id
  | @cons a b c hab w' ih =>
    intro ha
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    exact ih ((hclosed a b hab.1).mp ha)

private lemma walk_map_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {x y : V} (w : G.Walk x y) : H.Reachable (f x) (f y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w' ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma numSpanningTrees_transfer {V : Type*} [Fintype V] (C : SimpleGraph V) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)),
      numSpanningTrees G' =
        {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := C.comap e.symm
  refine ⟨G', ?_⟩
  unfold numSpanningTrees
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hmem_map : ∀ T : Set (Sym2 V), T ⊆ C.edgeSet →
      Sym2.map e '' T ⊆ G'.edgeSet := by
    intro T hT x hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with
    | _ a b =>
      have hab : C.Adj a b := hT hy
      show C.Adj (e.symm (e a)) (e.symm (e b))
      simpa using hab
  have hiso : ∀ T : Set (Sym2 V),
      SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' T) := by
    intro T
    refine
      { toEquiv := e
        map_rel_iff' := ?_ }
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy, hy_eq⟩, hne⟩
      have hye : y = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hy_eq)
      subst hye
      exact ⟨hy, fun h => hne (congrArg e h)⟩
    · rintro ⟨hab, hne⟩
      exact ⟨⟨s(a, b), hab, by simp⟩, fun h => hne (e.injective h)⟩
  let toFun : {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} →
      {T : Set (Sym2 (Fin (Fintype.card V))) | T ⊆ G'.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} :=
    fun ⟨T, hT, hTr⟩ => ⟨Sym2.map e '' T, hmem_map T hT, (isTree_iso (hiso T)).mp hTr⟩
  refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
  · rintro ⟨T1, _, _⟩ ⟨T2, _, _⟩ h
    apply Subtype.ext
    have himg : Sym2.map e '' T1 = Sym2.map e '' T2 := congrArg Subtype.val h
    exact (Set.image_injective.mpr (Sym2.map.injective e.injective)) himg
  · rintro ⟨T', hT', hTr'⟩
    let T : Set (Sym2 V) := Sym2.map e.symm '' T'
    have hmap : Sym2.map e '' T = T' := by
      ext x
      simp only [T, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hy
      · intro hx
        exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
    have hT_sub : T ⊆ C.edgeSet := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      induction y using Sym2.ind with
      | _ a b => exact hT' hy
    have hT_tree : (SimpleGraph.fromEdgeSet T).IsTree := by
      rw [isTree_iso (hiso T), hmap]
      exact hTr'
    exact ⟨⟨T, hT_sub, hT_tree⟩, Subtype.ext hmap⟩

end Helpers

section ParallelPath

private def pathV {k m : ℕ} (u v : Fin k) (i : Fin (m + 2)) : Fin k ⊕ Fin m :=
  if h0 : i.val = 0 then Sum.inl u
  else if hl : i.val = m + 1 then Sum.inl v
  else Sum.inr ⟨i.val - 1, by omega⟩

private lemma pathV_zero {k m : ℕ} (u v : Fin k) :
    pathV (m := m) u v ⟨0, by omega⟩ = Sum.inl u := by
  simp [pathV]

private lemma pathV_last {k m : ℕ} (u v : Fin k) :
    pathV (m := m) u v ⟨m + 1, by omega⟩ = Sum.inl v := by
  simp [pathV]

private lemma pathV_mid {k m : ℕ} (u v : Fin k) (i : Fin m) :
    pathV (m := m) u v ⟨i.val + 1, by omega⟩ = Sum.inr i := by
  unfold pathV
  rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
  simp

private lemma pathV_inj {k m : ℕ} {u v : Fin k} (huv : u ≠ v) :
    Function.Injective (pathV (m := m) u v) := by
  intro a b h
  unfold pathV at h
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · exact Fin.ext (by omega)
  · simp only [ha0, hb0, ↓reduceDIte] at h
    by_cases hbl : b.val = m + 1
    · simp only [hbl, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv h).elim
    · simp only [hbl, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
  · simp only [ha0, hb0, ↓reduceDIte] at h
    by_cases hal : a.val = m + 1
    · simp only [hal, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv h.symm).elim
    · simp only [hal, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
  · simp only [ha0, hb0, ↓reduceDIte] at h
    by_cases hal : a.val = m + 1 <;> by_cases hbl : b.val = m + 1
    · exact Fin.ext (by omega)
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
    · simp only [hal, hbl, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
      exact Fin.ext (by omega)

private def pathEdge {k m : ℕ} (u v : Fin k) (j : Fin (m + 1)) : Sym2 (Fin k ⊕ Fin m) :=
  s(pathV u v j.castSucc, pathV u v j.succ)

private lemma pathEdge_not_isDiag {k m : ℕ} {u v : Fin k} (huv : u ≠ v) (j : Fin (m + 1)) :
    ¬ (pathEdge u v j).IsDiag := by
  unfold pathEdge
  rw [Sym2.mk_isDiag_iff]
  intro h
  have hj := pathV_inj huv h
  have hv := congrArg Fin.val hj
  simp at hv

private lemma pathEdge_inj {k m : ℕ} {u v : Fin k} (huv : u ≠ v) :
    Function.Injective (pathEdge (m := m) u v) := by
  intro j₁ j₂ h
  unfold pathEdge at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have h1' := congrArg Fin.val (pathV_inj huv h1)
    simp at h1'
    exact Fin.ext h1'
  · have h1' := congrArg Fin.val (pathV_inj huv h1)
    have h2' := congrArg Fin.val (pathV_inj huv h2)
    simp at h1' h2'
    omega

private lemma pathEdge_ne_map_inl {k m : ℕ} (hm : 1 ≤ m) (u v : Fin k)
    (j : Fin (m + 1)) (e : Sym2 (Fin k)) :
    pathEdge (m := m) u v j ≠ Sym2.map Sum.inl e := by
  induction e using Sym2.ind with
  | _ a b =>
    intro h
    unfold pathEdge at h
    rw [Sym2.map_pair_eq, Sym2.eq_iff] at h
    by_cases hj0 : j.val = 0
    · have hs : pathV (m := m) u v j.succ = Sum.inr ⟨0, by omega⟩ := by
        have : j.succ = ⟨0 + 1, by omega⟩ := Fin.ext (by simp [hj0])
        rw [this]
        exact pathV_mid u v ⟨0, by omega⟩
      rw [hs] at h
      rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Sum.inr_ne_inl h2
      · exact Sum.inr_ne_inl h2
    · have hc : pathV (m := m) u v j.castSucc = Sum.inr ⟨j.val - 1, by omega⟩ := by
        have : j.castSucc = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]
        exact pathV_mid u v ⟨j.val - 1, by omega⟩
      rw [hc] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Sum.inr_ne_inl h1
      · exact Sum.inr_ne_inl h1

private def parEdgeSet {k m : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) :
    Set (Sym2 (Fin k ⊕ Fin m)) :=
  (Sym2.map Sum.inl '' G.edgeSet) ∪ Set.range (pathEdge (m := m) u v)

private def parGraph {k m : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) :
    SimpleGraph (Fin k ⊕ Fin m) :=
  SimpleGraph.fromEdgeSet (parEdgeSet G u v)

private lemma parEdgeSet_not_isDiag {k m : ℕ} {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) :
    ∀ e ∈ parEdgeSet (m := m) G u v, ¬ e.IsDiag := by
  intro e he
  rcases he with ⟨e₀, he₀, rfl⟩ | ⟨j, rfl⟩
  · induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj he₀
      simpa [Sym2.map_pair_eq, Sym2.mk_isDiag_iff] using hab
  · exact pathEdge_not_isDiag huv j

private lemma parGraph_edgeSet {k m : ℕ} {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) :
    (parGraph (m := m) G u v).edgeSet = parEdgeSet G u v :=
  edgeSet_fromEdgeSet_of_not_isDiag (parEdgeSet_not_isDiag huv)

private lemma edgeSet_fromEdgeSet_sub_par {k m : ℕ} {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) {T : Set (Sym2 (Fin k ⊕ Fin m))} (hT : T ⊆ (parGraph G u v).edgeSet) :
    (SimpleGraph.fromEdgeSet T).edgeSet = T := by
  rw [parGraph_edgeSet huv] at hT
  exact edgeSet_fromEdgeSet_of_not_isDiag (fun e he => parEdgeSet_not_isDiag huv e (hT he))

private def leftEdges {k m : ℕ} (G : SimpleGraph (Fin k))
    (T : Set (Sym2 (Fin k ⊕ Fin m))) : Set (Sym2 (Fin k)) :=
  {e ∈ G.edgeSet | Sym2.map Sum.inl e ∈ T}

private def usedPath {k m : ℕ} (u v : Fin k)
    (T : Set (Sym2 (Fin k ⊕ Fin m))) : Set (Fin (m + 1)) :=
  {j : Fin (m + 1) | pathEdge u v j ∈ T}

private lemma decomp_sub_par {k m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) {T : Set (Sym2 (Fin k ⊕ Fin m))} (hT : T ⊆ (parGraph G u v).edgeSet) :
    T = (Sym2.map Sum.inl '' leftEdges G T) ∪ (pathEdge u v '' usedPath u v T) := by
  rw [parGraph_edgeSet huv] at hT
  ext x
  simp only [Set.mem_union, Set.mem_image, leftEdges, usedPath, Set.mem_setOf_eq]
  constructor
  · intro hx
    rcases hT hx with ⟨e, he, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨e, ⟨he, hx⟩, rfl⟩
    · exact Or.inr ⟨j, hx, rfl⟩
  · rintro (⟨e, ⟨_, hx⟩, rfl⟩ | ⟨j, hx, rfl⟩)
    · exact hx
    · exact hx

private lemma disjoint_left_path {k m : ℕ} (hm : 1 ≤ m) (u v : Fin k)
    (S : Set (Sym2 (Fin k))) (J : Set (Fin (m + 1))) :
    Disjoint (Sym2.map Sum.inl '' S) (pathEdge (m := m) u v '' J) := by
  rw [Set.disjoint_left]
  rintro x ⟨e, _, rfl⟩ ⟨j, _, hj⟩
  exact pathEdge_ne_map_inl hm u v j e hj

private lemma ncard_decomp {k m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) {T : Set (Sym2 (Fin k ⊕ Fin m))} (hT : T ⊆ (parGraph G u v).edgeSet) :
    T.ncard = (leftEdges G T).ncard + (usedPath u v T).ncard := by
  conv_lhs => rw [decomp_sub_par hm huv hT]
  rw [Set.ncard_union_eq (disjoint_left_path hm u v _ _) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (pathEdge_inj huv)]

private lemma at_most_one_missing {k m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin k)} {u v : Fin k}
    (huv : u ≠ v) {T : Set (Sym2 (Fin k ⊕ Fin m))} (hT : T ⊆ (parGraph G u v).edgeSet)
    (hTr : (SimpleGraph.fromEdgeSet T).IsTree) {j₁ j₂ : Fin (m + 1)}
    (h1 : j₁ ∉ usedPath u v T) (h2 : j₂ ∉ usedPath u v T) : j₁ = j₂ := by
  by_contra hne
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  let A : Set (Fin k ⊕ Fin m) :=
    {x | ∃ i : Fin m, x = Sum.inr i ∧ j₁.val ≤ i.val ∧ i.val < j₂.val}
  have hclosed : ∀ a b : Fin k ⊕ Fin m, s(a, b) ∈ T → (a ∈ A ↔ b ∈ A) := by
    intro a b hab
    have hab' := hab
    rw [decomp_sub_par hm huv hT] at hab'
    rcases hab' with ⟨e, _, heq⟩ | ⟨j, hj, heq⟩
    · induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor <;> (rintro ⟨i, hi, _⟩; exact (Sum.inl_ne_inr hi).elim)
        · constructor <;> (rintro ⟨i, hi, _⟩; exact (Sum.inl_ne_inr hi).elim)
    · have hj1 : j ≠ j₁ := fun he => h1 (he ▸ hj)
      have hj2 : j ≠ j₂ := fun he => h2 (he ▸ hj)
      have hne1 : j.val ≠ j₁.val := fun he => hj1 (Fin.ext he)
      have hne2 : j.val ≠ j₂.val := fun he => hj2 (Fin.ext he)
      have hmem_pathV : ∀ r : Fin (m + 2),
          pathV (m := m) u v r ∈ A ↔ j₁.val + 1 ≤ r.val ∧ r.val ≤ j₂.val := by
        intro r
        unfold pathV
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceDIte]
          constructor
          · rintro ⟨i, hi, _⟩; exact (Sum.inl_ne_inr hi).elim
          · omega
        · simp only [hr0, ↓reduceDIte]
          by_cases hrl : r.val = m + 1
          · simp only [hrl, ↓reduceDIte]
            constructor
            · rintro ⟨i, hi, _⟩; exact (Sum.inl_ne_inr hi).elim
            · omega
          · simp only [hrl, ↓reduceDIte, A, Set.mem_setOf_eq, Sum.inr.injEq]
            constructor
            · rintro ⟨i, hi, hle1, hlt2⟩
              have hiv : i.val = r.val - 1 := congrArg Fin.val hi.symm
              omega
            · intro hr
              refine ⟨⟨r.val - 1, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
      unfold pathEdge at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hmem_pathV, hmem_pathV]
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · rw [hmem_pathV, hmem_pathV]
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
  have hxA : (Sum.inr ⟨j₁.val, by omega⟩ : Fin k ⊕ Fin m) ∈ A :=
    ⟨⟨j₁.val, by omega⟩, rfl, le_rfl, hlt⟩
  obtain ⟨w⟩ := hTr.connected (Sum.inr ⟨j₁.val, by omega⟩) (Sum.inl u)
  have huA : (Sum.inl u : Fin k ⊕ Fin m) ∈ A := walk_preserves_set hclosed w hxA
  rcases huA with ⟨i, hi, _⟩
  exact Sum.inl_ne_inr hi

private lemma path_reachable_le {k m : ℕ} {u v : Fin k} (huv : u ≠ v)
    {T : Set (Sym2 (Fin k ⊕ Fin m))} {r : ℕ} (hr : r ≤ m + 1)
    (hall : ∀ j : Fin (m + 1), j.val < r → pathEdge u v j ∈ T) :
    (SimpleGraph.fromEdgeSet T).Reachable (pathV (m := m) u v ⟨0, by omega⟩)
      (pathV (m := m) u v ⟨r, by omega⟩) := by
  induction r with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ r ih =>
    have hprev := ih (by omega) (fun j hj => hall j (by omega))
    have hadj : (SimpleGraph.fromEdgeSet T).Adj
        (pathV (m := m) u v ⟨r, by omega⟩) (pathV (m := m) u v ⟨r + 1, by omega⟩) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨hall ⟨r, by omega⟩ (by simp), ?_⟩
      intro h
      have hv := congrArg Fin.val (pathV_inj huv h)
      simp at hv
    exact hprev.trans hadj.reachable

private lemma path_reachable_ge {k m : ℕ} {u v : Fin k} (huv : u ≠ v)
    {T : Set (Sym2 (Fin k ⊕ Fin m))} {r : ℕ} (hr : r ≤ m + 1)
    (hall : ∀ j : Fin (m + 1), r ≤ j.val → pathEdge u v j ∈ T) :
    (SimpleGraph.fromEdgeSet T).Reachable (pathV (m := m) u v ⟨r, by omega⟩)
      (pathV (m := m) u v ⟨m + 1, by omega⟩) := by
  have haux : ∀ d : ℕ, r + d ≤ m + 1 →
      (SimpleGraph.fromEdgeSet T).Reachable (pathV (m := m) u v ⟨m + 1 - d, by omega⟩)
        (pathV (m := m) u v ⟨m + 1, by omega⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      have hadj : (SimpleGraph.fromEdgeSet T).Adj
          (pathV (m := m) u v ⟨m + 1 - (d + 1), by omega⟩)
          (pathV (m := m) u v ⟨m + 1 - d, by omega⟩) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        have hmem : pathEdge (m := m) u v ⟨m - d, by omega⟩ ∈ T :=
          hall ⟨m - d, by omega⟩ (by simp; omega)
        have heq : s(pathV (m := m) u v ⟨m + 1 - (d + 1), by omega⟩,
            pathV (m := m) u v ⟨m + 1 - d, by omega⟩) =
            pathEdge (m := m) u v ⟨m - d, by omega⟩ := by
          unfold pathEdge
          congr 1 <;> apply congrArg (pathV u v) <;> apply Fin.ext <;> simp <;> omega
        refine ⟨heq.symm ▸ hmem, ?_⟩
        intro h
        have hv := congrArg Fin.val (pathV_inj huv h)
        simp at hv
        omega
      exact hadj.reachable.trans hnext
  have h := haux (m + 1 - r) (by omega)
  have hidx : (⟨m + 1 - (m + 1 - r), by omega⟩ : Fin (m + 2)) = ⟨r, by omega⟩ :=
    Fin.ext (by simp; omega)
  rwa [hidx] at h

private def pathWalkAux {k m : ℕ} {u v : Fin k} (huv : u ≠ v)
    {T : Set (Sym2 (Fin k ⊕ Fin m))} (hall : ∀ j : Fin (m + 1), pathEdge u v j ∈ T) :
    ∀ (r : ℕ) (hr : r ≤ m + 1),
      (SimpleGraph.fromEdgeSet T).Walk (pathV (m := m) u v ⟨0, by omega⟩)
        (pathV (m := m) u v ⟨r, by omega⟩)
  | 0, _ => .nil
  | r + 1, hr =>
    have hadj : (SimpleGraph.fromEdgeSet T).Adj
        (pathV (m := m) u v ⟨r, by omega⟩) (pathV (m := m) u v ⟨r + 1, by omega⟩) := by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨hall ⟨r, by omega⟩, ?_⟩
      intro h
      have hv := congrArg Fin.val (pathV_inj huv h)
      simp at hv
    (pathWalkAux huv hall r (by omega)).append (.cons hadj .nil)

private lemma pathWalkAux_edges_subset {k m : ℕ} {u v : Fin k} (huv : u ≠ v)
    {T : Set (Sym2 (Fin k ⊕ Fin m))} (hall : ∀ j : Fin (m + 1), pathEdge u v j ∈ T)
    (r : ℕ) (hr : r ≤ m + 1) :
    ∀ e ∈ (pathWalkAux huv hall r hr).edges, e ∈ Set.range (pathEdge (m := m) u v) := by
  induction r with
  | zero =>
    intro e he
    simp [pathWalkAux] at he
  | succ r ih =>
    intro e he
    simp only [pathWalkAux, SimpleGraph.Walk.edges_append, List.mem_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih (by omega) e he
    · exact ⟨⟨r, by omega⟩, rfl⟩

private lemma all_path_iff_twoForest {k m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin k)}
    {u v : Fin k} (huv : u ≠ v) (F : Set (Sym2 (Fin k))) (hF : F ⊆ G.edgeSet) :
    let T := (Sym2.map Sum.inl '' F) ∪ Set.range (pathEdge (m := m) u v)
    (SimpleGraph.fromEdgeSet T).IsTree ↔
      (s(u, v) ∉ F ∧ (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree) := by
  classical
  intro T
  have hT_sub : T ⊆ (parGraph G u v).edgeSet := by
    rw [parGraph_edgeSet huv]
    intro x hx
    rcases hx with ⟨e, he, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨e, hF he, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have hT_edge : (SimpleGraph.fromEdgeSet T).edgeSet = T :=
    edgeSet_fromEdgeSet_sub_par huv hT_sub
  have hT_ncard : T.ncard = F.ncard + (m + 1) := by
    have hdisj : Disjoint (Sym2.map Sum.inl '' F) (Set.range (pathEdge (m := m) u v)) := by
      rw [← Set.image_univ]
      exact disjoint_left_path hm u v F Set.univ
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      ← Set.image_univ, Set.ncard_image_of_injective _ (pathEdge_inj huv),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hF_ins_edge : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).edgeSet = insert s(u, v) F := by
    refine edgeSet_fromEdgeSet_of_not_isDiag ?_
    intro e he
    rcases he with rfl | he
    · simpa [Sym2.mk_isDiag_iff] using huv
    · simpa using G.not_isDiag_of_mem_edgeSet (hF he)
  have hall : ∀ j : Fin (m + 1), pathEdge (m := m) u v j ∈ T := fun j => Or.inr ⟨j, rfl⟩
  constructor
  · intro hTr
    have hnot : s(u, v) ∉ F := by
      intro hmem
      let w0 := pathWalkAux huv hall (m + 1) le_rfl
      have h0 : pathV (m := m) u v ⟨0, by omega⟩ = Sum.inl u := pathV_zero u v
      have hl : pathV (m := m) u v ⟨m + 1, by omega⟩ = Sum.inl v := pathV_last u v
      let w1 : (SimpleGraph.fromEdgeSet T).Walk (Sum.inl u) (Sum.inl v) :=
        w0.copy h0 hl
      let p := w1.toPath
      have hp_sub : ∀ e ∈ p.1.edges, e ∈ Set.range (pathEdge (m := m) u v) := by
        intro e he
        have he1 : e ∈ w1.edges := SimpleGraph.Walk.edges_toPath_subset_edges w1 he
        have hcopy : ∀ {a b a' b' : Fin k ⊕ Fin m}
            (w : (SimpleGraph.fromEdgeSet T).Walk a b) (ha : a = a') (hb : b = b'),
            (w.copy ha hb).edges = w.edges := by
          rintro _ _ _ _ w rfl rfl; rfl
        have he0 : e ∈ w0.edges := by rwa [hcopy] at he1
        exact pathWalkAux_edges_subset huv hall (m + 1) le_rfl e he0
      have hadj : (SimpleGraph.fromEdgeSet T).Adj (Sum.inl u) (Sum.inl v) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨Or.inl ⟨s(u, v), hmem, rfl⟩, fun h => huv (Sum.inl.inj h)⟩
      let q : (SimpleGraph.fromEdgeSet T).Walk (Sum.inl u) (Sum.inl v) := .cons hadj .nil
      have hq : q.IsPath := SimpleGraph.Walk.IsPath.cons .nil (by simp [huv])
      have hpq : p.1 = q := (hTr.existsUnique_path (Sum.inl u) (Sum.inl v)).unique p.2 hq
      have hmem_e : s(Sum.inl u, Sum.inl v) ∈ p.1.edges := by rw [hpq]; simp [q]
      obtain ⟨j, hj⟩ := hp_sub _ hmem_e
      exact pathEdge_ne_map_inl hm u v j s(u, v) (by simpa [Sym2.map_pair_eq] using hj)
    refine ⟨hnot, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin k) := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hTr.connected (Sum.inl a) (Sum.inl b)
      let φ : Fin k ⊕ Fin m → Fin k := Sum.elim id (fun _ => u)
      have hφ : ∀ x y : Fin k ⊕ Fin m, (SimpleGraph.fromEdgeSet T).Adj x y →
          φ x = φ y ∨ (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Adj (φ x) (φ y) := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rcases hxy.1 with ⟨e, he, heq⟩ | ⟨j, heq⟩
        · induction e using Sym2.ind with
          | _ a' b' =>
            rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right
              simp only [φ, Sum.elim_inl, id_eq]
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr he, G.ne_of_adj (hF he)⟩
            · right
              simp only [φ, Sum.elim_inl, id_eq]
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr (by simpa [Sym2.eq_swap] using he), (G.ne_of_adj (hF he)).symm⟩
        · unfold pathEdge at heq
          have hφ_pathV : ∀ r : Fin (m + 2),
              φ (pathV (m := m) u v r) = if r.val = m + 1 then v else u := by
            intro r
            unfold pathV
            by_cases hr0 : r.val = 0
            · simp [hr0, φ]
            · by_cases hrl : r.val = m + 1
              · simp [hrl, φ]
              · simp [hr0, hrl, φ]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφ_pathV, hφ_pathV]
            by_cases hjl : j.val = m
            · have hc : j.castSucc.val ≠ m + 1 := by simp; omega
              have hs : j.succ.val = m + 1 := by simp; omega
              rw [if_neg hc, if_pos hs]
              right
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Set.mem_insert _ _, huv⟩
            · have hc : j.castSucc.val ≠ m + 1 := by simp; omega
              have hs : j.succ.val ≠ m + 1 := by simp; omega
              rw [if_neg hc, if_neg hs]
              exact Or.inl rfl
          · rw [hφ_pathV, hφ_pathV]
            by_cases hjl : j.val = m
            · have hc : j.castSucc.val ≠ m + 1 := by simp; omega
              have hs : j.succ.val = m + 1 := by simp; omega
              rw [if_neg hc, if_pos hs]
              right
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv.symm⟩
            · have hc : j.castSucc.val ≠ m + 1 := by simp; omega
              have hs : j.succ.val ≠ m + 1 := by simp; omega
              rw [if_neg hc, if_neg hs]
              exact Or.inl rfl
      simpa [φ] using walk_map_reachable φ hφ w
    · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTr).2
      rw [hT_edge, Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
      rw [hF_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite F),
        Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  · rintro ⟨hnot, hTrF⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin k ⊕ Fin m) := ⟨Sum.inl u⟩
      have huv_reach : (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl u) (Sum.inl v) := by
        have h := path_reachable_le huv (T := T) (r := m + 1) le_rfl (fun j _ => hall j)
        rwa [pathV_zero, pathV_last] at h
      have hinl_reach : ∀ a b : Fin k,
          (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl a) (Sum.inl b) := by
        intro a b
        obtain ⟨w⟩ := hTrF.connected a b
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy w' ih =>
          rw [SimpleGraph.fromEdgeSet_adj] at hxy
          have hstep : (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl x) (Sum.inl y) := by
            rcases hxy.1 with heq | hmem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact huv_reach
              · exact huv_reach.symm
            · have hadj : (SimpleGraph.fromEdgeSet T).Adj (Sum.inl x) (Sum.inl y) := by
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Or.inl ⟨s(x, y), hmem, rfl⟩, fun h => hxy.2 (Sum.inl.inj h)⟩
              exact hadj.reachable
          exact hstep.trans ih
      have hto_u : ∀ z : Fin k ⊕ Fin m,
          (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl u) z := by
        intro z
        cases z with
        | inl a => exact hinl_reach u a
        | inr i =>
          have h := path_reachable_le huv (T := T) (r := i.val + 1) (by omega) (fun j _ => hall j)
          rw [pathV_zero, pathV_mid] at h
          exact h
      refine ⟨fun x y => (hto_u x).symm.trans (hto_u y)⟩
    · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTrF).2
      rw [hF_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot (Set.toFinite F),
        Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      rw [hT_edge, Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega

private lemma erase_one_path_iff_tree {k m : ℕ} (hm : 1 ≤ m) {G : SimpleGraph (Fin k)}
    {u v : Fin k} (huv : u ≠ v) (j₀ : Fin (m + 1))
    (F : Set (Sym2 (Fin k))) (hF : F ⊆ G.edgeSet) :
    let T := (Sym2.map Sum.inl '' F) ∪ (pathEdge (m := m) u v '' (Set.univ \ {j₀}))
    (SimpleGraph.fromEdgeSet T).IsTree ↔ (SimpleGraph.fromEdgeSet F).IsTree := by
  classical
  intro T
  have hT_sub : T ⊆ (parGraph G u v).edgeSet := by
    rw [parGraph_edgeSet huv]
    intro x hx
    rcases hx with ⟨e, he, rfl⟩ | ⟨j, _, rfl⟩
    · exact Or.inl ⟨e, hF he, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have hT_edge : (SimpleGraph.fromEdgeSet T).edgeSet = T :=
    edgeSet_fromEdgeSet_sub_par huv hT_sub
  have hJ_ncard : (Set.univ \ ({j₀} : Set (Fin (m + 1)))).ncard = m := by
    rw [Set.ncard_diff (Set.singleton_subset_iff.mpr (Set.mem_univ j₀)) (Set.toFinite _),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton]
    omega
  have hT_ncard : T.ncard = F.ncard + m := by
    rw [Set.ncard_union_eq (disjoint_left_path hm u v _ _) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Set.ncard_image_of_injective _ (pathEdge_inj huv), hJ_ncard]
  have hF_edge : (SimpleGraph.fromEdgeSet F).edgeSet = F :=
    edgeSet_fromEdgeSet_of_not_isDiag (fun e he => by simpa using G.not_isDiag_of_mem_edgeSet (hF he))
  constructor
  · intro hTr
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin k) := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hTr.connected (Sum.inl a) (Sum.inl b)
      let ψ : Fin k ⊕ Fin m → Fin k :=
        Sum.elim id (fun i => if i.val < j₀.val then u else v)
      have hψ_pathV : ∀ r : Fin (m + 2),
          ψ (pathV (m := m) u v r) = if r.val ≤ j₀.val then u else v := by
        intro r
        unfold pathV
        by_cases hr0 : r.val = 0
        · simp [hr0, ψ]
        · by_cases hrl : r.val = m + 1
          · rw [dif_neg hr0, dif_pos hrl, if_neg (by omega)]
            rfl
          · simp only [hr0, hrl, ↓reduceDIte, ψ, Sum.elim_inr]
            by_cases hlt : r.val - 1 < j₀.val
            · have hle : r.val ≤ j₀.val := by omega
              simp [hlt, hle]
            · have hle : ¬ (r.val ≤ j₀.val) := by omega
              simp [hlt, hle]
      have hψ : ∀ x y : Fin k ⊕ Fin m, (SimpleGraph.fromEdgeSet T).Adj x y →
          ψ x = ψ y ∨ (SimpleGraph.fromEdgeSet F).Adj (ψ x) (ψ y) := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rcases hxy.1 with ⟨e, he, heq⟩ | ⟨j, hj, heq⟩
        · induction e using Sym2.ind with
          | _ a' b' =>
            rw [Sym2.map_pair_eq, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right
              simp only [ψ, Sum.elim_inl, id_eq]
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨he, G.ne_of_adj (hF he)⟩
            · right
              simp only [ψ, Sum.elim_inl, id_eq]
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨by simpa [Sym2.eq_swap] using he, (G.ne_of_adj (hF he)).symm⟩
        · have hjne : j.val ≠ j₀.val := by
            intro h
            exact hj.2 (Set.mem_singleton_iff.mpr (Fin.ext h))
          unfold pathEdge at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left
            rw [hψ_pathV, hψ_pathV]
            simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases hlt : j.val < j₀.val
            · have h1 : j.val ≤ j₀.val := by omega
              have h2 : j.val + 1 ≤ j₀.val := by omega
              simp [h1, h2]
            · have h1 : ¬ (j.val ≤ j₀.val) := by omega
              have h2 : ¬ (j.val + 1 ≤ j₀.val) := by omega
              simp [h1, h2]
          · left
            rw [hψ_pathV, hψ_pathV]
            simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases hlt : j.val < j₀.val
            · have h1 : j.val ≤ j₀.val := by omega
              have h2 : j.val + 1 ≤ j₀.val := by omega
              simp [h1, h2]
            · have h1 : ¬ (j.val ≤ j₀.val) := by omega
              have h2 : ¬ (j.val + 1 ≤ j₀.val) := by omega
              simp [h1, h2]
      simpa [ψ] using walk_map_reachable ψ hψ w
    · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTr).2
      rw [hT_edge, Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
      rw [hF_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  · intro hTrF
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin k ⊕ Fin m) := ⟨Sum.inl u⟩
      have hinl_reach : ∀ a b : Fin k,
          (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl a) (Sum.inl b) := by
        intro a b
        obtain ⟨w⟩ := hTrF.connected a b
        refine walk_map_reachable Sum.inl (fun x y hxy => Or.inr ?_) w
        rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
        exact ⟨Or.inl ⟨s(x, y), hxy.1, rfl⟩, fun h => hxy.2 (Sum.inl.inj h)⟩
      have hto_u : ∀ z : Fin k ⊕ Fin m,
          (SimpleGraph.fromEdgeSet T).Reachable (Sum.inl u) z := by
        intro z
        cases z with
        | inl a => exact hinl_reach u a
        | inr i =>
          by_cases hlt : i.val < j₀.val
          · have h := path_reachable_le huv (T := T) (r := i.val + 1) (by omega)
              (fun j hj => Or.inr ⟨j, ⟨Set.mem_univ _, fun he => by
                have hv := congrArg Fin.val (Set.mem_singleton_iff.mp he); omega⟩, rfl⟩)
            rw [pathV_zero, pathV_mid] at h
            exact h
          · have h := path_reachable_ge huv (T := T) (r := i.val + 1) (by omega)
              (fun j hj => Or.inr ⟨j, ⟨Set.mem_univ _, fun he => by
                have hv := congrArg Fin.val (Set.mem_singleton_iff.mp he); omega⟩, rfl⟩)
            rw [pathV_mid, pathV_last] at h
            exact (hinl_reach u v).trans h.symm
      refine ⟨fun x y => (hto_u x).symm.trans (hto_u y)⟩
    · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hTrF).2
      rw [hF_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      rw [hT_edge, Nat.card_coe_set_eq, hT_ncard, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega

private lemma parGraph_spanning_trees_ncard {k m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph (Fin k)) (u v : Fin k) (huv : u ≠ v) :
    {T : Set (Sym2 (Fin k ⊕ Fin m)) |
      T ⊆ (parGraph G u v).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
      (m + 1) * numSpanningTrees G +
        {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard := by
  classical
  let AllT := {T : Set (Sym2 (Fin k ⊕ Fin m)) |
    T ⊆ (parGraph G u v).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TreesG := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsTree}
  let TwoFG := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}
  have h1 : AllT.ncard = Fintype.card AllT := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : numSpanningTrees G = Fintype.card TreesG := by
    unfold numSpanningTrees
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h3 : TwoFG.ncard = Fintype.card TwoFG := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [h1, h2, h3]
  let fromFun : (Fin (m + 1) × TreesG) ⊕ TwoFG → AllT := fun s =>
    match s with
    | Sum.inl (j₀, ⟨F, hF, hTr⟩) =>
      ⟨(Sym2.map Sum.inl '' F) ∪ (pathEdge (m := m) u v '' (Set.univ \ {j₀})),
        by
          rw [parGraph_edgeSet huv]
          intro x hx
          rcases hx with ⟨e, he, rfl⟩ | ⟨j, _, rfl⟩
          · exact Or.inl ⟨e, hF he, rfl⟩
          · exact Or.inr ⟨j, rfl⟩,
        (erase_one_path_iff_tree hm huv j₀ F hF).mpr hTr⟩
    | Sum.inr ⟨F, hF, hnot, hTr⟩ =>
      ⟨(Sym2.map Sum.inl '' F) ∪ Set.range (pathEdge (m := m) u v),
        by
          rw [parGraph_edgeSet huv]
          intro x hx
          rcases hx with ⟨e, he, rfl⟩ | ⟨j, rfl⟩
          · exact Or.inl ⟨e, hF he, rfl⟩
          · exact Or.inr ⟨j, rfl⟩,
        (all_path_iff_twoForest hm huv F hF).mpr ⟨hnot, hTr⟩⟩
  have hbij : Function.Bijective fromFun := by
    constructor
    · intro s₁ s₂ h
      have hval : (fromFun s₁).1 = (fromFun s₂).1 := congrArg Subtype.val h
      have hleft_eq : ∀ (F : Set (Sym2 (Fin k))) (J : Set (Fin (m + 1))),
          F ⊆ G.edgeSet →
          leftEdges G ((Sym2.map Sum.inl '' F) ∪ (pathEdge (m := m) u v '' J)) = F := by
        intro F J hF
        ext e
        simp only [leftEdges, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨e', he', heq⟩ | ⟨j, _, heq⟩⟩
          · exact (Sym2.map.injective Sum.inl_injective heq) ▸ he'
          · exact (pathEdge_ne_map_inl hm u v j e heq).elim
        · intro he
          exact ⟨hF he, Or.inl ⟨e, he, rfl⟩⟩
      have hpath_eq : ∀ (F : Set (Sym2 (Fin k))) (J : Set (Fin (m + 1))),
          usedPath u v ((Sym2.map Sum.inl '' F) ∪ (pathEdge (m := m) u v '' J)) = J := by
        intro F J
        ext j
        simp only [usedPath, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
        constructor
        · rintro (⟨e, _, heq⟩ | ⟨j', hj', heq⟩)
          · exact (pathEdge_ne_map_inl hm u v j e heq.symm).elim
          · exact (pathEdge_inj huv heq) ▸ hj'
        · intro hj
          exact Or.inr ⟨j, hj, rfl⟩
      cases s₁ with
      | inl p₁ =>
        rcases p₁ with ⟨j₁, ⟨F₁, hF₁, _⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨j₂, ⟨F₂, hF₂, _⟩⟩
          have hF : F₁ = F₂ := by
            have := congrArg (leftEdges G) hval
            simpa [fromFun, hleft_eq _ _ hF₁, hleft_eq _ _ hF₂] using this
          have hJ : (Set.univ \ ({j₁} : Set (Fin (m + 1)))) = Set.univ \ {j₂} := by
            have := congrArg (usedPath u v) hval
            simpa [fromFun, hpath_eq] using this
          have hj : j₁ = j₂ := by
            by_contra hne
            have hmem : j₁ ∈ Set.univ \ ({j₂} : Set (Fin (m + 1))) :=
              ⟨Set.mem_univ _, fun he => hne (Set.mem_singleton_iff.mp he)⟩
            rw [← hJ] at hmem
            exact hmem.2 rfl
          subst hj; subst hF; rfl
        | inr q₂ =>
          rcases q₂ with ⟨F₂, _, _, _⟩
          have hJ : (Set.univ \ ({j₁} : Set (Fin (m + 1)))) = Set.univ := by
            have := congrArg (usedPath u v) hval
            simpa [fromFun, ← Set.image_univ, hpath_eq] using this
          have hmem : j₁ ∈ Set.univ \ ({j₁} : Set (Fin (m + 1))) := by
            rw [hJ]; exact Set.mem_univ j₁
          exact (hmem.2 rfl).elim
      | inr q₁ =>
        rcases q₁ with ⟨F₁, hF₁, _, _⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨j₂, ⟨F₂, _, _⟩⟩
          have hJ : (Set.univ : Set (Fin (m + 1))) = Set.univ \ {j₂} := by
            have := congrArg (usedPath u v) hval
            simpa [fromFun, ← Set.image_univ, hpath_eq] using this
          have hmem : j₂ ∈ Set.univ \ ({j₂} : Set (Fin (m + 1))) := by
            rw [← hJ]; exact Set.mem_univ j₂
          exact (hmem.2 rfl).elim
        | inr q₂ =>
          rcases q₂ with ⟨F₂, hF₂, _, _⟩
          have hF : F₁ = F₂ := by
            have := congrArg (leftEdges G) hval
            simpa [fromFun, ← Set.image_univ, hleft_eq _ _ hF₁, hleft_eq _ _ hF₂] using this
          subst hF; rfl
    · rintro ⟨T, hT, hTr⟩
      have hF_sub : leftEdges G T ⊆ G.edgeSet := fun _ h => h.1
      by_cases hall : ∀ j : Fin (m + 1), j ∈ usedPath u v T
      · have hJ : usedPath u v T = Set.univ := Set.eq_univ_iff_forall.mpr hall
        have hTeq : T = (Sym2.map Sum.inl '' leftEdges G T) ∪ Set.range (pathEdge (m := m) u v) := by
          conv_lhs => rw [decomp_sub_par hm huv hT]
          rw [hJ, Set.image_univ]
        have h2f := (all_path_iff_twoForest hm huv (leftEdges G T) hF_sub).mp (hTeq ▸ hTr)
        refine ⟨Sum.inr ⟨leftEdges G T, hF_sub, h2f.1, h2f.2⟩, Subtype.ext hTeq.symm⟩
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hJ : usedPath u v T = Set.univ \ {j₀} := by
          ext j
          simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
          constructor
          · intro hj he; exact hj₀ (he ▸ hj)
          · intro hne
            by_contra hnot
            exact hne (at_most_one_missing hm huv hT hTr hnot hj₀)
        have hTeq : T = (Sym2.map Sum.inl '' leftEdges G T) ∪
            (pathEdge (m := m) u v '' (Set.univ \ {j₀})) := by
          conv_lhs => rw [decomp_sub_par hm huv hT]
          rw [hJ]
        have htrG := (erase_one_path_iff_tree hm huv j₀ (leftEdges G T) hF_sub).mp (hTeq ▸ hTr)
        refine ⟨Sum.inl (j₀, ⟨leftEdges G T, hF_sub, htrG⟩), Subtype.ext hTeq.symm⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  exact hcard.symm

end ParallelPath

end OMA.R1H3R1H1Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H3_R1.H1 := by
  classical
  intro k t G u v huv ht
  let m : ℕ := t - 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmt : m + 1 = t := by dsimp [m]; omega
  obtain ⟨G', hG'⟩ := OMA.R1H3R1H1Proof.numSpanningTrees_transfer (OMA.R1H3R1H1Proof.parGraph (m := m) G u v)
  have hcount := OMA.R1H3R1H1Proof.parGraph_spanning_trees_ncard hm G u v huv
  rw [hcount, hmt] at hG'
  have hle : OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.α
      (t * OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees G +
        {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard) ≤
      Fintype.card (Fin k ⊕ Fin m) :=
    Nat.sInf_le ⟨G', hG'⟩
  have hcard : Fintype.card (Fin k ⊕ Fin m) ≤ k + t := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact le_trans hle hcard
