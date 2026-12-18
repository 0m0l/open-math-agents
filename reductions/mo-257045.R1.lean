import OMAStatements.S_mo_257045

/-!
Reduction: exact minimum-order argument proves connectivity by retaining a component
containing a shortest cycle. Girth three forces a complete graph, girth four forces
complete balanced bipartite graph. Explicit Hamilton cycles are transported from cycle graphs.
The remaining cases separate cubic cages, odd and even high-girth higher-degree cages.
Prior board notes 687018 and 690050 by @thejaytang give the same small-girth classification
and the cubic girth-five strategy; the code here is an independent proof of connectivity
and the girth-three and girth-four cases.
-/
namespace OMA.R_mo_257045_R1
open OMA.S_mo_257045
open SimpleGraph

private theorem cage_connected {ν g n : ℕ} {G : SimpleGraph (Fin n)} (hg : 3 ≤ g)
    (hG : IsCage ν g n G) : G.Connected := by
  classical
  obtain ⟨⟨dG, hreg, hgi⟩,hmin⟩ := hG
  let : DecidableRel G.Adj := dG
  have hna : ¬G.IsAcyclic := by
    intro h
    have := h.girth_eq_zero
    omega
  obtain ⟨a,w,hw,hlen⟩ := G.exists_girth_eq_length.mpr hna
  let C := G.connectedComponentMk a
  let : Fintype C := Fintype.ofFinite C
  have hs (v : Fin n) (hv : v ∈ w.support) : v ∈ C.supp := by
    exact ConnectedComponent.sound (w.takeUntil v hv).reachable.symm
  let H : SimpleGraph C := C.toSimpleGraph
  let w' := w.induce C.supp hs
  have hmap : w'.map (Embedding.induce (G:=G) C.supp).toHom = w := w.map_induce hs
  have hcyc : w'.IsCycle := (Walk.isCycle_map_iff_of_injective (Embedding.induce (G:=G) C.supp).injective).mp (by rw [hmap]; exact hw)
  have hl : w'.length = w.length := by rw [← w'.length_map (Embedding.induce (G:=G) C.supp).toHom,hmap]; rfl
  have hHgi : H.girth = g := by
    apply le_antisymm
    · calc
        H.girth ≤ w'.length := girth_le_length hcyc
        _ = g := by omega
    · have hc : H ⊑ G := ⟨(Embedding.induce (G:=G) C.supp).toCopy⟩
      have hn : ¬H.IsAcyclic := fun h => h _ hcyc
      simpa [hgi] using hc.girth_le hn
  have hdeg (v : C) : H.degree v = G.degree v.val := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    apply Fintype.card_congr
    refine { toFun := fun z => ⟨z.val.val, z.property⟩,
             invFun := fun z => ⟨⟨z.val,C.mem_supp_of_adj_mem_supp v.property z.property⟩, z.property⟩,
             left_inv := ?_, right_inv := ?_ }
    · intro z; rfl
    · intro z; rfl
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let K : SimpleGraph (Fin (Fintype.card C)) := H.map e.toEmbedding
  let iso : H ≃g K := Iso.map e H
  have hK : IsRegGirth ν g (Fintype.card C) K := by
    refine ⟨Classical.decRel _, ?_, iso.girth_eq.symm.trans hHgi⟩
    intro v
    have hd : K.degree v = H.degree (e.symm v) := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      apply Fintype.card_congr
      have heq := neighborSet_map_equiv H e v
      refine { toFun := fun z => ⟨e.symm z.val, ?_⟩, invFun := fun z => ⟨e z.val, ?_⟩, left_inv := ?_, right_inv := ?_ }
      · have hz := z.property
        change z.val ∈ (H.map e).neighborSet v at hz
        rw [heq] at hz
        exact hz
      · change e z.val ∈ (H.map e).neighborSet v
        rw [heq]
        simpa using z.property
      · intro z; ext; simp
      · intro z; ext; simp
    convert hd.trans ((hdeg _).trans (hreg _)) using 1 <;> congr 1 <;> apply Subsingleton.elim
  have hcard : n ≤ Fintype.card C := by
    by_contra! h
    exact hmin _ h K hK
  have hsurj : Function.Surjective (fun x : C => x.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by
      have := Fintype.card_le_of_injective (fun x : C => x.val) Subtype.val_injective
      simpa using le_antisymm (by simpa using this) hcard⟩ |>.2
  refine { preconnected := ?_, nonempty := ⟨a⟩ }
  intro u v
  obtain ⟨u',rfl⟩ := hsurj u
  obtain ⟨v',rfl⟩ := hsurj v
  exact (C.connected_toSimpleGraph.preconnected u' v').map C.toSimpleGraph_hom

private theorem cage_girth_three {ν n : ℕ} {G : SimpleGraph (Fin n)} (hν : 3 ≤ ν)
    (hG : IsCage ν 3 n G) : G.IsHamiltonian := by
  classical
  have hc := cage_connected (by decide : 3 ≤ 3) hG
  obtain ⟨⟨dG, hreg, hgi⟩,hmin⟩ := hG
  let : DecidableRel G.Adj := dG
  obtain ⟨a⟩ := hc.nonempty
  have hn : ν < n := by simpa [hreg a] using G.degree_lt_card_verts a
  have htop : IsRegGirth ν 3 (ν+1) (⊤ : SimpleGraph (Fin (ν+1))) := by
    refine ⟨Classical.decRel _, ?_, ?_⟩
    · intro v
      have ht := IsRegularOfDegree.top (V:=Fin (ν+1)) v
      have ht' : (⊤ : SimpleGraph (Fin (ν+1))).degree v = ν := by
        simpa only [Fintype.card_fin, Nat.add_sub_cancel] using ht
      convert ht' using 1 <;> congr 1 <;> apply Subsingleton.elim
    · apply girth_top
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show 3 ≤ ν+1 by omega)
  have hn' : n = ν+1 := by
    by_contra! h
    exact hmin _ (by omega) _ htop
  have hg : G = ⊤ := by
    ext v w
    constructor
    · intro h; exact h.ne
    · intro hvw
      have hv : G.degree v = Fintype.card (Fin n)-1 := by simp [hreg v,hn']
      exact (G.degree_eq_card_sub_one v).mp hv hvw
  rw [hg]
  have hn3 : 2 < n := by omega
  obtain ⟨v,p,hp,hplen⟩ := (cycleGraph_isContained_iff hn3).mp (show cycleGraph n ⊑ (⊤ : SimpleGraph (Fin n)) from ⟨Copy.ofLE _ _ le_top⟩)
  intro _
  exact ⟨v,p,(Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hp, by simpa using hplen⟩⟩
private theorem cage_girth_four {ν n : ℕ} {G : SimpleGraph (Fin n)} (hν : 3 ≤ ν)
    (hG : IsCage ν 4 n G) : G.IsHamiltonian := by
  classical
  have hc := cage_connected (by decide : 3 ≤ 4) hG
  obtain ⟨⟨dG, hreg, hgi⟩,hmin⟩ := hG
  let : DecidableRel G.Adj := dG
  let B : SimpleGraph (Fin (ν+ν)) :=
    { Adj := fun a b => a.val % 2 ≠ b.val % 2,
      symm := ⟨fun _ _ h => Ne.symm h⟩,
      loopless := ⟨fun _ h => h rfl⟩ }
  have hBreg : IsRegGirth ν 4 (ν+ν) B := by
    refine ⟨Classical.decRel _, ?_, ?_⟩
    · intro v
      rw [← card_neighborSet_eq_degree]
      have hcc : Fintype.card (Fin ν) = ν := Fintype.card_fin ν
      let e : B.neighborSet v ≃ Fin ν :=
        { toFun := fun z => ⟨z.val.val / 2, by
            have hz := z.val.isLt
            omega⟩
          invFun := fun z => ⟨⟨2 * z.val + (1 - v.val % 2), by
            have hz := z.isLt
            omega⟩, by
            change v.val % 2 ≠ (2 * z.val + (1 - v.val % 2)) % 2
            omega⟩
          left_inv := by
            intro z
            have hz := z.property
            change v.val%2 ≠ z.val.val%2 at hz
            apply Subtype.ext
            apply Fin.ext
            simp
            omega
          right_inv := by
            intro z
            apply Fin.ext
            simp
            omega }
      have hc' := Fintype.card_congr e
      convert hc'.trans hcc using 1 <;> congr 1 <;> apply Subsingleton.elim
    · have hcycle : cycleGraph 4 ⊑ B := by
        let f : Fin 4 → Fin (ν+ν) := fun i => ⟨i.val, by
          have hi := i.isLt
          omega⟩
        refine ⟨{toHom := {toFun := f, map_rel' := ?_}, injective' := ?_}⟩
        · intro a b hab
          change (f a).val%2 ≠ (f b).val%2
          have hh : ∀ a b : Fin 4, ((a-b).val=1 ∨ (b-a).val=1) → a.val%2 ≠ b.val%2 := by decide
          exact hh a b (cycleGraph_adj'.mp hab)
        · intro a b h
          apply Fin.ext
          exact congrArg (fun x : Fin (ν+ν) => x.val) h
      obtain ⟨v,p,hp,hplen⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).mp hcycle
      have hle := girth_le_length hp
      have hna : ¬B.IsAcyclic := fun h => h _ hp
      have h3 := three_le_girth hna
      by_contra! hh
      have heq : B.girth = 3 := by omega
      obtain ⟨a,w,hw,hlen⟩ := B.exists_girth_eq_length.mpr hna
      have hex : ∃ a, ∃ w : B.Walk a a, w.IsCycle ∧ w.length = 3 := ⟨a,w,hw,by omega⟩
      obtain ⟨s,hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr hex
      obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
      change x.val%2 ≠ y.val%2 at hxy
      change x.val%2 ≠ z.val%2 at hxz
      change y.val%2 ≠ z.val%2 at hyz
      omega
  have hn : n ≤ ν+ν := by
    by_contra! h
    exact hmin _ h B hBreg
  have htri (a b c : Fin n) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
    have hx : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
    obtain ⟨a,w,hw,hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨_,hx⟩
    have := girth_le_length hw
    omega
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b,hab⟩ : ∃ b, G.Adj a b := by
    have hpos : 0 < (G.neighborFinset a).card := by rw [card_neighborFinset_eq_degree,hreg]; omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b,(G.mem_neighborFinset _ _).mp hb⟩
  let A := G.neighborFinset a
  let D := G.neighborFinset b
  have hA : A.card = ν := hreg a
  have hD : D.card = ν := hreg b
  have hdis : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro c hca hcb
    exact htri a b c hab ((G.mem_neighborFinset _ _).mp hca) ((G.mem_neighborFinset _ _).mp hcb)
  have huni : A ∪ D = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdis,hA,hD,Finset.card_univ,Fintype.card_fin]
    exact hn
  have hn' : n = ν+ν := by
    have h := congrArg Finset.card huni
    rw [Finset.card_union_of_disjoint hdis,hA,hD,Finset.card_univ,Fintype.card_fin] at h
    omega
  have hAne (x y : Fin n) (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y :=
    fun hxy => htri a x y ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy) hxy
  have hDne (x y : Fin n) (hx : x ∈ D) (hy : y ∈ D) : ¬ G.Adj x y :=
    fun hxy => htri b x y ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy) hxy
  have hcross (x y : Fin n) (hx : x ∈ A) (hy : y ∈ D) : G.Adj x y := by
    have hsub : G.neighborFinset x ⊆ D := by
      intro z hz
      have hz' : z ∈ A ∪ D := huni ▸ Finset.mem_univ z
      exact (Finset.mem_union.mp hz').resolve_left (fun h => hAne x z hx h ((G.mem_neighborFinset _ _).mp hz))
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hD,card_neighborFinset_eq_degree,hreg])
    exact (G.mem_neighborFinset _ _).mp (heq ▸ hy)
  let eA : Fin ν ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let eD : Fin ν ≃ D := (Fintype.equivFinOfCardEq (by simpa using hD)).symm
  have hbound (i : Fin n) : i.val / 2 < ν := by
    have hi := i.isLt
    omega
  let f : Fin n → Fin n := fun i => if i.val%2=0 then (eA ⟨i.val/2,hbound i⟩).val else (eD ⟨i.val/2,hbound i⟩).val
  have hf : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val%2=0 <;> by_cases hj : j.val%2=0
    · simp only [f,if_pos hi,if_pos hj] at hij
      have he := eA.injective (Subtype.ext hij)
      have hv := congrArg Fin.val he
      change i.val/2 = j.val/2 at hv
      apply Fin.ext
      omega
    · simp only [f,if_pos hi,if_neg hj] at hij
      exact (Finset.disjoint_left.mp hdis (eA _).property (hij.symm ▸ (eD _).property)).elim
    · simp only [f,if_neg hi,if_pos hj] at hij
      exact (Finset.disjoint_left.mp hdis (eA _).property (hij ▸ (eD _).property)).elim
    · simp only [f,if_neg hi,if_neg hj] at hij
      have he := eD.injective (Subtype.ext hij)
      have hv := congrArg Fin.val he
      change i.val/2 = j.val/2 at hv
      apply Fin.ext
      omega
  have hpar (i j : Fin n) (h : (i-j).val=1) : i.val%2 ≠ j.val%2 := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases hh : j ≤ i
    · rw [Fin.sub_val_of_le hh] at h
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hh)] at h
      omega
  have hcyc : cycleGraph n ⊑ G := by
    refine ⟨{toHom := {toFun := f, map_rel' := ?_}, injective' := hf}⟩
    intro i j hij
    have h := cycleGraph_adj'.mp hij
    have hp : i.val%2 ≠ j.val%2 := h.elim (hpar i j) (fun h => (hpar j i h).symm)
    by_cases hi : i.val%2=0
    · have hj : j.val%2≠0 := by omega
      exact hcross _ _ (by simp only [f,if_pos hi]; exact (eA _).property) (by simp only [f,if_neg hj]; exact (eD _).property)
    · have hj : j.val%2=0 := by omega
      exact (hcross _ _ (by simp only [f,if_pos hj]; exact (eA _).property) (by simp only [f,if_neg hi]; exact (eD _).property)).symm
  obtain ⟨v,p,hp,hplen⟩ := (cycleGraph_isContained_iff (by omega : 2 < n)).mp hcyc
  intro _
  exact ⟨v,p,(Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).mpr ⟨hp, by simpa using hplen⟩⟩

/-- The unique cubic girth-five cage classification. -/
def H1 : Prop := ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsCage 3 5 n G → G.Connected → Nonempty (G ≃g petersen)

/-- The remaining cubic cages, of girth at least six. -/
def H2 : Prop := ∀ g n : ℕ, 6 ≤ g → ∀ G : SimpleGraph (Fin n), IsCage 3 g n G → G.Connected → G.IsHamiltonian

/-- Higher-degree cages of odd girth. -/
def H3 : Prop := ∀ ν g n : ℕ, 4 ≤ ν → 5 ≤ g → g % 2 = 1 → ∀ G : SimpleGraph (Fin n), IsCage ν g n G → G.Connected → G.IsHamiltonian

/-- Higher-degree cages of even girth. -/
def H4 : Prop := ∀ ν g n : ℕ, 4 ≤ ν → 6 ≤ g → g % 2 = 0 → ∀ G : SimpleGraph (Fin n), IsCage ν g n G → G.Connected → G.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_257045.main := by
  intro h1 h2 h3 h4 ν g n hν hg G hG
  have hc := cage_connected hg hG
  by_cases hg3 : g = 3
  · subst g
    exact Or.inl (cage_girth_three hν hG)
  by_cases hg4 : g = 4
  · subst g
    exact Or.inl (cage_girth_four hν hG)
  by_cases hν3 : ν = 3
  · subst ν
    by_cases hg5 : g = 5
    · subst g
      exact Or.inr (h1 n G hG hc)
    · exact Or.inl (h2 g n (by omega) G hG hc)
  · by_cases he : g % 2 = 0
    · exact Or.inl (h4 ν g n (by omega) (by omega) he G hG hc)
    · exact Or.inl (h3 ν g n (by omega) (by omega) (by omega) G hG hc)
end OMA.R_mo_257045_R1
