import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1

/-!
# Sparse halves of the tight three-colorable graphs

At order 12, the two smallest cross-degrees of a color class have sum at most two.
At order 24, the absence of a sparse cut using one class and four vertices of
another forces every cross-degree to equal three. Then a neighborhood and six
vertices from its center's class give a sparse half.
-/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open scoped BigOperators

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  simp only [crossEdges, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B := by
  simp only [crossEdges, Finset.sum_union hd]

private lemma crossEdges_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G B₁ B₂ A hd, crossEdges_comm, crossEdges_comm G B₂ A]

private lemma crossEdges_indep_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hI : G.IsIndepSet ((A ∪ B : Finset V) : Set V)) : crossEdges G A B = 0 := by
  dsimp only [crossEdges]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hadj
  exact hI (by simp [ha]) (by simp [hb]) (G.ne_of_adj hadj) hadj

private lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = crossEdges G S S := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  dsimp only [crossEdges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩; exact ⟨v, hv, hadj, rfl⟩

private lemma induce_union_indep_right_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U : Finset V) (hdisj : Disjoint S U) (hU : G.IsIndepSet (U : Set V)) :
    (G.induce ((S ∪ U : Finset V) : Set V)).edgeSet.ncard =
      (G.induce (S : Set V)).edgeSet.ncard + crossEdges G S U := by
  have h1 := two_mul_induce_edgeSet_ncard G (S ∪ U)
  have h2 := two_mul_induce_edgeSet_ncard G S
  have hU0 : crossEdges G U U = 0 := crossEdges_indep_eq_zero G U U (by simpa using hU)
  rw [crossEdges_union_left G S U (S ∪ U) hdisj, crossEdges_union_right G S S U hdisj,
    crossEdges_union_right G U S U hdisj, hU0, crossEdges_comm G U S] at h1
  omega

private lemma induce_union_indep_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard = crossEdges G A B := by
  rw [induce_union_indep_right_edge_ncard G A B hdisj hB]
  have hA0 : crossEdges G A A = 0 := crossEdges_indep_eq_zero G A A (by simpa using hA)
  have h2 := two_mul_induce_edgeSet_ncard G A
  omega

private lemma smallPair {V : Type*} [DecidableEq V] (A : Finset V) (w : V → ℕ)
    (hA : #A = 4) (hsum : ∑ x ∈ A, w x = 6) :
    ∃ U ⊆ A, #U = 2 ∧ ∑ x ∈ U, w x ≤ 2 := by
  by_contra! hno
  have hlow : ∃ x ∈ A, w x ≤ 1 := by
    by_contra! h
    have hbound := Finset.sum_le_sum (s := A) (f := fun _ => 2)
      (g := w) (fun x hx => show 2 ≤ w x from h x hx)
    simp [hA, hsum] at hbound
  obtain ⟨x, hx, hwx⟩ := hlow
  have hcard : #(A.erase x) = 3 := by rw [Finset.card_erase_of_mem hx, hA]
  have hsum' := Finset.sum_erase_add A w hx
  rw [hsum] at hsum'
  have hbound := Finset.sum_le_sum (s := A.erase x) (f := fun _ => 3 - w x)
    (g := w) (fun y hy => ?_)
  · simp only [Finset.sum_const, hcard, smul_eq_mul] at hbound
    omega
  · obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
    have hpair := hno {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hyA)) (by simp [Ne.symm hyx])
    rw [Finset.sum_insert (by simpa using Ne.symm hyx), Finset.sum_singleton] at hpair
    omega

private lemma constantCrossDegrees {V : Type*} [DecidableEq V]
    (A : Finset V) (w : V → ℕ) (hA : #A = 8) (hsum : ∑ x ∈ A, w x = 24)
    (hfour : ∀ U ⊆ A, #U = 4 → 12 ≤ ∑ x ∈ U, w x) :
    ∀ x ∈ A, w x = 3 := by
  have hexact (U : Finset V) (hU : U ⊆ A) (hcard : #U = 4) :
      ∑ x ∈ U, w x = 12 := by
    have hrest : #(A \ U) = 4 := by rw [Finset.card_sdiff_of_subset hU, hA, hcard]
    have h := hfour (A \ U) Finset.sdiff_subset hrest
    have h' := hfour U hU hcard
    have he := Finset.sum_sdiff (f := w) hU
    omega
  have heq (x y : V) (hx : x ∈ A) (hy : y ∈ A) : w x = w y := by
    by_cases hxy : x = y
    · rw [hxy]
    have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    have hrest : #((A.erase x).erase y) = 6 := by
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hA]
    obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq
      (s := (A.erase x).erase y) (n := 3) (by rw [hrest]; decide)
    have hxU : x ∉ U := fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp (hU hm)).2).1 rfl
    have hyU : y ∉ U := fun hm => (Finset.mem_erase.mp (hU hm)).1 rfl
    have hUA : U ⊆ A := hU.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hX := hexact (insert x U) (Finset.insert_subset hx hUA)
      (by rw [Finset.card_insert_of_notMem hxU, hcard])
    have hY := hexact (insert y U) (Finset.insert_subset hy hUA)
      (by rw [Finset.card_insert_of_notMem hyU, hcard])
    rw [Finset.sum_insert hxU] at hX
    rw [Finset.sum_insert hyU] at hY
    omega
  intro x hx
  have h := Finset.sum_congr (f := w) (g := fun _ => w x) rfl (fun y hy => heq y x hy hx)
  simp only [hsum, Finset.sum_const, hA, smul_eq_mul] at h
  omega

private lemma regularCut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hA : #A = 8) (hind : G.IsIndepSet (A : Set V))
    (hTF : G.CliqueFree 3) (hdeg : ∀ v ∈ A, #(Finset.univ.filter (G.Adj v)) = 6)
    (hcross : ∀ v ∉ A, #(A.filter (G.Adj v)) = 3) :
    ∃ S : Finset V, #S = 12 ∧ (G.induce (S : Set V)).edgeSet.ncard ≤ 11 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #A by omega)
  let B := Finset.univ.filter (G.Adj x)
  have hB : #B = 6 := hdeg x hx
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
    have hxz := (Finset.mem_filter.mp hzB).2
    exact hind hx hzA (G.ne_of_adj hxz) hxz
  have hBind : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ huv
    exact not_adj_of_cliqueFree_three hTF ((Finset.mem_filter.mp hu).2) huv
      ((Finset.mem_filter.mp hv).2)
  have htotal : crossEdges G A B = 18 := by
    rw [crossEdges_comm]
    change (∑ v ∈ B, #(A.filter (G.Adj v))) = 18
    rw [Finset.sum_congr rfl (g := fun _ => 3) (fun v hv =>
      hcross v (fun hvA => Finset.disjoint_left.mp hdis hvA hv))]
    simp [hB]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < #B by omega)
  have hzA : z ∉ A := fun h => Finset.disjoint_left.mp hdis h hz
  have hmore : #((A.filter (G.Adj z)).erase x) = 2 := by
    rw [Finset.card_erase_of_mem, hcross z hzA]
    exact Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hz).2.symm⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < #((A.filter (G.Adj z)).erase x) by omega)
  obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyA, hzy⟩ := Finset.mem_filter.mp hy'
  let R := (A.erase x).erase y
  have hyA' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨hyx, hyA⟩
  have hR : #R = 6 := by rw [Finset.card_erase_of_mem hyA', Finset.card_erase_of_mem hx, hA]
  have hRA : R ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hRB : Disjoint R B := Disjoint.mono_left hRA hdis
  have hsumX := Finset.sum_erase_add A (fun v => #(B.filter (G.Adj v))) hx
  have hsumY := Finset.sum_erase_add (A.erase x) (fun v => #(B.filter (G.Adj v))) hyA'
  have hdx : B.filter (G.Adj x) = B := Finset.filter_eq_self.mpr
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have hdy : 0 < #(B.filter (G.Adj y)) := Finset.card_pos.mpr
    ⟨z, Finset.mem_filter.mpr ⟨hz, hzy.symm⟩⟩
  rw [hdx, hB] at hsumX
  change _ + 6 = crossEdges G A B at hsumX
  change crossEdges G R B + _ = _ at hsumY
  refine ⟨R ∪ B, by rw [Finset.card_union_of_disjoint hRB, hR, hB], ?_⟩
  rw [induce_union_indep_edge_ncard G R B hRB (fun _ hu _ hv hne hadj => hind (hRA hu) (hRA hv) hne hadj) hBind]
  dsimp only [crossEdges] at htotal hsumX hsumY ⊢
  omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro V _ G c n e N d E C hTF hn he hSize hEdges _hPair _hDegree
  classical
  let A (i : Fin 3) : Finset V := Finset.univ.filter fun v => c v = i
  have hA (i : Fin 3) : (A i : Set V) = C i := by
    ext v
    simp [A, C]
  have hmem (v : V) (i : Fin 3) : v ∈ A i ↔ c v = i := by simp [A]
  have hAi (i : Fin 3) : G.IsIndepSet (A i : Set V) := by
    intro u hu v hv _ huv
    exact c.valid huv ((hmem u i).mp hu |>.trans ((hmem v i).mp hv).symm)
  have hdis (i j : Fin 3) (hij : i ≠ j) : Disjoint (A i) (A j) := by
    refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
    exact hij (((hmem v i).mp hvi).symm.trans ((hmem v j).mp hvj))
  have hAsize (i : Fin 3) : 3 * #(A i) = n := by
    simpa only [← hA i, Set.ncard_coe_finset] using hSize i
  have hAsum (i j : Fin 3) (hij : i ≠ j) :
      3 * (∑ v ∈ A j, #((A i).filter (G.Adj v))) = e := by
    have h := hEdges j i hij.symm
    dsimp only [E] at h
    rw [← hA j, ← hA i, ← Finset.coe_union,
      induce_union_indep_edge_ncard G (A j) (A i) (hdis j i hij.symm) (hAi j) (hAi i)] at h
    exact h
  have hcut (i j : Fin 3) (hij : i ≠ j) (U : Finset V) (hU : U ⊆ A j) :
      let S := U ∪ A i
      S.card = #U + #(A i) ∧ E (S : Set V) = ∑ v ∈ U, #((A i).filter (G.Adj v)) := by
    have hd : Disjoint U (A i) := Disjoint.mono_left hU (hdis j i hij.symm)
    exact ⟨Finset.card_union_of_disjoint hd,
      induce_union_indep_edge_ncard G U (A i) hd (fun _ hu _ hv hne hadj => hAi j (hU hu) (hU hv) hne hadj) (hAi i)⟩
  rcases hn with hn | hn
  · have he12 : e = 18 := by rw [hn] at he; norm_num at he; omega
    have hsize (i : Fin 3) : #(A i) = 4 := by have := hAsize i; omega
    have hsum := hAsum 0 1 (by decide)
    obtain ⟨U, hU, hcard, hbound⟩ := smallPair (A 1) (fun v => #((A 0).filter (G.Adj v)))
      (hsize 1) (by omega)
    obtain ⟨hs, hsE⟩ := hcut 0 1 (by decide) U hU
    refine ⟨(↑(U ∪ A 0) : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hs, hcard, hsize, hn]
      decide
    · rw [hsE, hn]
      norm_num
      omega
  · by_contra hno
    have he24 : e = 72 := by rw [hn] at he; norm_num at he; omega
    have hsize (i : Fin 3) : #(A i) = 8 := by have := hAsize i; omega
    have hreg (i j : Fin 3) (hij : i ≠ j) (v : V) (hv : v ∈ A j) :
        #((A i).filter (G.Adj v)) = 3 := by
      have hsum := hAsum i j hij
      refine constantCrossDegrees (A j) (fun v => #((A i).filter (G.Adj v)))
        (hsize j) (by omega) ?_ v hv
      intro U hU hcard
      obtain ⟨hs, hsE⟩ := hcut i j hij U hU
      by_contra! hlt
      apply hno
      refine ⟨(↑(U ∪ A i) : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hs, hsize, hcard, hn]
        decide
      · rw [hsE, hn]
        norm_num
        omega
    have hdeg0 (v : V) (hv : v ∈ A 0) : #(Finset.univ.filter (G.Adj v)) = 6 := by
      let B (i : Fin 3) := (A i).filter (G.Adj v)
      have hB : Finset.univ.filter (G.Adj v) = B 1 ∪ B 2 := by
        ext z
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem]
        constructor
        · intro hvz
          have hz : c z ≠ 0 := fun h => c.valid hvz (((hmem v 0).mp hv).trans h.symm)
          have hz12 : c z = 1 ∨ c z = 2 := by omega
          rcases hz12 with h | h
          · exact Or.inl ⟨h, hvz⟩
          · exact Or.inr ⟨h, hvz⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hBd : Disjoint (B 1) (B 2) :=
        (hdis 1 2 (by decide)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hB, Finset.card_union_of_disjoint hBd]
      change #((A 1).filter (G.Adj v)) + #((A 2).filter (G.Adj v)) = 6
      rw [hreg 1 0 (by decide) v hv, hreg 2 0 (by decide) v hv]
    have hcross (v : V) (hv : v ∉ A 0) : #((A 0).filter (G.Adj v)) = 3 :=
      hreg 0 (c v) (fun h => hv ((hmem v 0).mpr h.symm)) v ((hmem v (c v)).mpr rfl)
    obtain ⟨S, hS, hE⟩ := regularCut G (A 0) (hsize 0) (hAi 0) hTF hdeg0 hcross
    apply hno
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hS, hn]
      decide
    · change 50 * (G.induce (S : Set V)).edgeSet.ncard ≤ n ^ 2
      rw [hn]
      norm_num
      omega
