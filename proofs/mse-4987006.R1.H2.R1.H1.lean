import OMAReductions.R_mse_4987006_R1_H2_R1

open SimpleGraph OMA.S_mse_4987006

namespace MSE4987006H1

/-- Complete bipartite graph `K_{r,r}` on `Fin (2 * r)` partitioned by parity. -/
def krr (r : ℕ) : SimpleGraph (Fin (2 * r)) where
  Adj i j := i.val % 2 ≠ j.val % 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

open Classical in
private lemma krr_regular (r : ℕ) : (krr r).IsRegularOfDegree r := by
  intro i
  change ((krr r).neighborFinset i).card = r
  let f : Fin r ↪ Fin (2 * r) :=
    ⟨fun k => ⟨2 * k.val + (1 - i.val % 2), by omega⟩, by
      intro a b hab
      simp only [Fin.mk.injEq] at hab
      exact Fin.ext (by omega)⟩
  have hmap : (krr r).neighborFinset i = Finset.univ.map f := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hne
      have hne' : i.val % 2 ≠ j.val % 2 := hne
      refine ⟨⟨j.val / 2, by omega⟩, Fin.ext ?_⟩
      change 2 * (j.val / 2) + (1 - i.val % 2) = j.val
      omega
    · rintro ⟨k, rfl⟩
      change i.val % 2 ≠ (2 * k.val + (1 - i.val % 2)) % 2
      omega
  rw [hmap, Finset.card_map, Finset.card_fin]

private lemma krr_adj_mod {r : ℕ} {i j : Fin (2 * r)} (h : (krr r).Adj i j) :
    j.val % 2 = 1 - i.val % 2 := by
  change i.val % 2 ≠ j.val % 2 at h
  omega

private lemma krr_walk_parity {r : ℕ} {u v : Fin (2 * r)} (p : (krr r).Walk u v) :
    (v.val % 2 = u.val % 2 ∧ p.length % 2 = 0) ∨
    (v.val % 2 ≠ u.val % 2 ∧ p.length % 2 = 1) := by
  induction p with
  | nil => left; exact ⟨rfl, rfl⟩
  | @cons a b c hab p ih =>
    have h1 := krr_adj_mod hab
    rcases ih with ⟨hbc, hlen⟩ | ⟨hbc, hlen⟩
    · right
      refine ⟨by omega, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · left
      refine ⟨by omega, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma krr_egirth (r : ℕ) (hr : 2 ≤ r) : (krr r).egirth = (4 : ℕ) := by
  apply le_antisymm
  · let v0 : Fin (2 * r) := ⟨0, by omega⟩
    let v1 : Fin (2 * r) := ⟨1, by omega⟩
    let v2 : Fin (2 * r) := ⟨2, by omega⟩
    let v3 : Fin (2 * r) := ⟨3, by omega⟩
    have h01 : (krr r).Adj v0 v1 := by change 0 % 2 ≠ 1 % 2; decide
    have h12 : (krr r).Adj v1 v2 := by change 1 % 2 ≠ 2 % 2; decide
    have h23 : (krr r).Adj v2 v3 := by change 2 % 2 ≠ 3 % 2; decide
    have h30 : (krr r).Adj v3 v0 := by change 3 % 2 ≠ 0 % 2; decide
    let p : (krr r).Walk v0 v0 :=
      .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
    have hp : p.IsCycle :=
      { edges_nodup := by
          simp [p, SimpleGraph.Walk.edges, Sym2.eq_iff, v0, v1, v2, v3, Fin.ext_iff]
        ne_nil := by simp [p]
        support_nodup := by
          simp [p, SimpleGraph.Walk.support, v0, v1, v2, v3, Fin.ext_iff] }
    exact (SimpleGraph.egirth_le_length hp).trans (by simp [p])
  · rw [SimpleGraph.le_egirth]
    intro v p hp
    have hge3 : 3 ≤ p.length := hp.three_le_length
    have hpar := krr_walk_parity p
    rcases hpar with ⟨_, heven⟩ | ⟨hne, _⟩
    · exact_mod_cast (show 4 ≤ p.length by omega)
    · exact absurd rfl hne

private lemma not_triangle_of_egirth_four {V : Type*} {G : SimpleGraph V}
    (hg : G.egirth = (4 : ℕ)) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    False := by
  let p : G.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  have hne_uv : u ≠ v := huv.ne
  have hne_vw : v ≠ w := hvw.ne
  have hne_wu : w ≠ u := hwu.ne
  have hp : p.IsCycle :=
    { edges_nodup := by
        simp [p, SimpleGraph.Walk.edges, Sym2.eq_iff, hne_uv, hne_vw, hne_wu,
          hne_uv.symm, hne_vw.symm, hne_wu.symm]
      ne_nil := by simp [p]
      support_nodup := by
        simp [p, SimpleGraph.Walk.support, hne_vw, hne_uv.symm, hne_wu] }
  have hle : G.egirth ≤ (3 : ℕ) := (SimpleGraph.egirth_le_length hp).trans (by simp [p])
  rw [hg] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

/-- Walk along `0 → 1 → ... → m` in `krr r`. -/
private def krrChain (r : ℕ) : ∀ (m : ℕ) (hm : m < 2 * r),
    (krr r).Walk ⟨0, by omega⟩ ⟨m, hm⟩
  | 0, _ => .nil
  | m + 1, hm =>
    (krrChain r m (by omega)).append
      (.cons (show (krr r).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ by change m % 2 ≠ (m + 1) % 2; omega) .nil)

private lemma krrChain_length (r : ℕ) : ∀ (m : ℕ) (hm : m < 2 * r),
    (krrChain r m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    simp [krrChain, krrChain_length r m (by omega)]

private lemma krrChain_mem_support_le (r : ℕ) : ∀ (m : ℕ) (hm : m < 2 * r) (x : Fin (2 * r)),
    x ∈ (krrChain r m hm).support → x.val ≤ m
  | 0, _, x, hx => by
    simp only [krrChain, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact Nat.zero_le _
  | m + 1, hm, x, hx => by
    simp only [krrChain, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.le_succ_of_le (krrChain_mem_support_le r m (by omega) x hx)
    · exact le_rfl

private lemma krrChain_support_nodup (r : ℕ) : ∀ (m : ℕ) (hm : m < 2 * r),
    (krrChain r m hm).support.Nodup
  | 0, _ => by simp [krrChain]
  | m + 1, hm => by
    simp only [krrChain, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨krrChain_support_nodup r m (by omega), List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    have hle := krrChain_mem_support_le r m (by omega) ⟨m + 1, hm⟩ hx
    exact absurd hle (by change ¬ m + 1 ≤ m; omega)

private lemma krr_isHamiltonian (r : ℕ) (hr : 2 ≤ r) : (krr r).IsHamiltonian := by
  intro _
  let v0 : Fin (2 * r) := ⟨0, by omega⟩
  let vlast : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hlast0 : (krr r).Adj vlast v0 := by
    change (2 * r - 1) % 2 ≠ 0 % 2
    omega
  let p : (krr r).Walk v0 v0 :=
    (krrChain r (2 * r - 1) (by omega)).append (.cons hlast0 .nil)
  refine ⟨v0, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  have hlen : p.length = 2 * r := by
    simp only [p, SimpleGraph.Walk.length_append, krrChain_length, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]
    omega
  have hpath : (krrChain r (2 * r - 1) (by omega)).IsPath :=
    SimpleGraph.Walk.IsPath.mk' (krrChain_support_nodup r (2 * r - 1) (by omega))
  have hcyc : p.IsCycle := by
    have htail : p.support.tail.Nodup := by
      have hsup : p.support = (krrChain r (2 * r - 1) (by omega)).support ++ [v0] := by
        simp [p, SimpleGraph.Walk.support_append]
      have hnotnil : (krrChain r (2 * r - 1) (by omega)).support ≠ [] :=
        SimpleGraph.Walk.support_ne_nil _
      have hhead : (krrChain r (2 * r - 1) (by omega)).support.head hnotnil = v0 := by
        simp [SimpleGraph.Walk.head_support, v0]
      have hnd := krrChain_support_nodup r (2 * r - 1) (by omega)
      cases hs : (krrChain r (2 * r - 1) (by omega)).support with
      | nil => exact absurd hs hnotnil
      | cons a l =>
        have ha : a = v0 := Option.some.inj (by
          have h1 : (a :: l).head? = some a := rfl
          have h2 : (krrChain r (2 * r - 1) (by omega)).support.head? = some v0 := by
            rw [List.head?_eq_some_head hnotnil, hhead]
          rw [← hs, h2] at h1
          exact h1.symm)
        subst ha
        rw [hs] at hnd hsup
        rw [hsup, List.cons_append, List.tail_cons, List.nodup_append]
        rw [List.nodup_cons] at hnd
        refine ⟨hnd.2, List.nodup_singleton _, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnd.1 hx
    have hnot_nil : p ≠ SimpleGraph.Walk.nil := by
      intro hn
      have : p.length = 0 := by rw [hn]; rfl
      omega
    have hedges : p.edges.Nodup := by
      have hnd := hpath.isTrail.edges_nodup
      simp only [p, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil]
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro e he1 e2 he2 hEq
      simp only [List.mem_singleton] at he2
      subst he2; subst hEq
      have hmem : ∀ (m : ℕ) (hm : m < 2 * r),
          s(vlast, v0) ∉ (krrChain r m hm).edges := by
        intro m hm
        induction m with
        | zero => simp [krrChain]
        | succ m ih =>
          simp only [krrChain, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
            SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton, not_or]
          refine ⟨ih (by omega), ?_⟩
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : m = 2 * r - 1 := congrArg Fin.val h1.symm
            omega
          · have h1' : m = 0 := congrArg Fin.val h2.symm
            have h2' : m + 1 = 2 * r - 1 := congrArg Fin.val h1.symm
            omega
      exact hmem (2 * r - 1) (by omega) he1
    exact { edges_nodup := hedges, ne_nil := hnot_nil, support_nodup := htail }
  exact ⟨hcyc, by simpa [Fintype.card_fin] using hlen⟩

end MSE4987006H1

theorem OMA.solution : OMA.R_mse_4987006_R1_H2_R1.H1 := by
  classical
  intro r n hr G hG
  obtain ⟨hreg, hgirth, hmin⟩ := hG
  have hn_le : n ≤ 2 * r := by
    by_contra hlt
    push Not at hlt
    exact hmin (2 * r) hlt (MSE4987006H1.krr r)
      ⟨MSE4987006H1.krr_regular r, MSE4987006H1.krr_egirth r (by omega)⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hacyc : G.IsAcyclic := fun v p hp => Fin.elim0 v
    have htop : G.egirth = ⊤ := hacyc.egirth_eq_top
    rw [htop] at hgirth
    exact ENat.top_ne_natCast _ hgirth
  let u : Fin n := ⟨0, hn_pos⟩
  have hdeg_u : (G.neighborFinset u).card = r := hreg u
  have hne_u : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne_u
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
  let A : Finset (Fin n) := G.neighborFinset v
  let B : Finset (Fin n) := G.neighborFinset u
  have hAcard : A.card = r := hreg v
  have hBcard : B.card = r := hreg u
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hwA
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hwB
    exact MSE4987006H1.not_triangle_of_egirth_four hgirth huv hvw huw.symm
  have hunion_card : (A ∪ B).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    omega
  have hn_ge : 2 * r ≤ n := by
    have hle := Finset.card_le_univ (A ∪ B)
    rw [hunion_card, Fintype.card_fin] at hle
    exact hle
  have hn_eq : n = 2 * r := le_antisymm hn_le hn_ge
  have hunion_univ : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hunion_card, Fintype.card_fin, hn_eq]
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G v x).mp hx
    have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hy
    exact MSE4987006H1.not_triangle_of_egirth_four hgirth hvx hxy hvy.symm
  have hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := by
    intro x hx y hy
    have hsub : G.neighborFinset x ⊆ B := by
      intro z hz
      have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz
      have hmem : z ∈ A ∪ B := by rw [hunion_univ]; exact Finset.mem_univ z
      rcases Finset.mem_union.mp hmem with hzA | hzB
      · exact absurd hxz (hA_indep x hx z hzA)
      · exact hzB
    have hdx : (G.neighborFinset x).card = r := hreg x
    have heq : G.neighborFinset x = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hBcard, hdx])
    rw [← SimpleGraph.mem_neighborFinset, heq]
    exact hy
  have eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hAcard)).symm
  have eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hBcard)).symm
  let toV : Fin (2 * r) → Fin n := fun i =>
    if i.val % 2 = 0 then (eA ⟨i.val / 2, by omega⟩).val
    else (eB ⟨i.val / 2, by omega⟩).val
  have htoV_memA : ∀ (i : Fin (2 * r)), i.val % 2 = 0 → toV i ∈ A := by
    intro i hi
    simp only [toV, if_pos hi]
    exact (eA ⟨i.val / 2, by omega⟩).property
  have htoV_memB : ∀ (i : Fin (2 * r)), i.val % 2 ≠ 0 → toV i ∈ B := by
    intro i hi
    simp only [toV, if_neg hi]
    exact (eB ⟨i.val / 2, by omega⟩).property
  have htoV_inj : Function.Injective toV := by
    intro i j hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp only [toV, if_pos hi, if_pos hj] at hij
      have hsub := eA.injective (Subtype.ext hij)
      have hval : i.val / 2 = j.val / 2 := congrArg Fin.val hsub
      exact Fin.ext (by omega)
    · exact absurd (hij ▸ htoV_memA i hi) (Finset.disjoint_left.mp hdisj.symm (htoV_memB j hj))
    · exact absurd (hij ▸ htoV_memB i hi) (Finset.disjoint_left.mp hdisj (htoV_memA j hj))
    · simp only [toV, if_neg hi, if_neg hj] at hij
      have hsub := eB.injective (Subtype.ext hij)
      have hval : i.val / 2 = j.val / 2 := congrArg Fin.val hsub
      exact Fin.ext (by omega)
  have htoV_bij : Function.Bijective toV :=
    (Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, by simp [hn_eq]⟩
  let hom : MSE4987006H1.krr r →g G :=
    ⟨toV, by
      intro i j hij
      have hij' : i.val % 2 ≠ j.val % 2 := hij
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 ≠ 0 := by omega
        exact hAB (toV i) (htoV_memA i hi) (toV j) (htoV_memB j hj)
      · have hj : j.val % 2 = 0 := by omega
        exact (hAB (toV j) (htoV_memA j hj) (toV i) (htoV_memB i hi)).symm⟩
  intro _
  obtain ⟨v0, p, hp⟩ := MSE4987006H1.krr_isHamiltonian r (by omega) (by simp)
  exact ⟨hom v0, p.map hom, hp.map htoV_bij⟩
