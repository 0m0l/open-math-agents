import OMAReductions.R_graham_haggkvist_conjecture_R1_H2_R1

/-!
# Proof of graham-haggkvist-conjecture.R1.H2.R1.H1: P_3-decomposition of 6-regular graphs

Proves `OMA.R_graham_haggkvist_conjecture_R1_H2_R1.H1` unconditionally: every finite `6`-regular
simple graph decomposes into edge-disjoint copies of the 3-edge path `P_3`.

Method:
1. Give `G` an Eulerian orientation `D` with out-degree and in-degree both equal to `3`
   (`eulerian_regular_orientation`), and decompose `D` into `3` edge-disjoint permutations
   `σ : Fin 3 → (V ≃ V)` via König/Hall 1-factorization (`one_factorization`). Both lemmas are
   taken from the imported reduction `graham-haggkvist-conjecture.R1.H2.R1` (opened with
   `open private`).
2. Because `G` is loopless and `D` is asymmetric, `σ c v ≠ v` and `σ 0 (σ 0 v) ≠ v`.
3. For each `v : V`, form the 4-vertex path `(σ (ca v) v, v, σ 0 v, σ (cb (σ 0 v)) (σ 0 v))`, where
   `(ca w, cb w) = (2, 1)` if `σ 1 w = σ 2 (σ 0 w)` and `(1, 2)` otherwise. A short case check shows
   that the two end vertices differ, so no orbit-switching argument is needed.
   Each arc `(u, σ k u)` is covered exactly once: by the middle edge of the path of `u` (`k = 0`),
   by the first edge of the path of `u` (`k = ca u`), or by the last edge of the path of
   `(σ 0).symm u` (`k = cb u`).
4. Transport along the isomorphism `pathSimpleGraph 4 ≃g T`.
-/

namespace OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1

open OMA.S_graham_haggkvist_conjecture
open private eulerian_regular_orientation one_factorization
  from OMAReductions.R_graham_haggkvist_conjecture_R1_H2_R1

/-! ### Section 1: Path graph and isomorphism transport -/

private def pathSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma pathSimpleGraph_edgeFinset_card (m : ℕ)
    [Fintype (pathSimpleGraph (m + 1)).edgeSet] :
    (pathSimpleGraph (m + 1)).edgeFinset.card = m := by
  classical
  let f : Fin m → Sym2 (Fin (m + 1)) := fun i =>
    s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have hv1 : i.1 = j.1 + 1 := congrArg Fin.val h1
      have hv2 : i.1 + 1 = j.1 := congrArg Fin.val h2
      omega
  have heq : (pathSimpleGraph (m + 1)).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
      change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔
        ∃ k : Fin m, f k = s(i, j)
      constructor
      · rintro (h | h)
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          left
          exact ⟨Fin.ext rfl, Fin.ext h⟩
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          right
          exact ⟨Fin.ext rfl, Fin.ext h⟩
      · rintro ⟨k, hk⟩
        rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hv1 : k.1 = i.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = j.1 := congrArg Fin.val h2
          omega
        · right
          have hv1 : k.1 = j.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = i.1 := congrArg Fin.val h2
          omega
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma tree_iso_pathSimpleGraph {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree) (hdiam : ∃ x y : Fin (m + 1), T.dist x y = m) :
    Nonempty (pathSimpleGraph (m + 1) ≃g T) := by
  classical
  obtain ⟨x, y, hxy⟩ := hdiam
  obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist x y
  let p : T.Walk x y := p0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  have hplen_le : p.length ≤ m := by
    calc p.length ≤ p0.length := p0.length_bypass_le_length
      _ = T.dist x y := hp0len
      _ = m := hxy
  have hplen_ge : m ≤ p.length := hxy.symm.trans_le (SimpleGraph.dist_le p)
  have hplen : p.length = m := Nat.le_antisymm hplen_le hplen_ge
  let f : Fin (m + 1) → Fin (m + 1) := fun i => p.getVert i.1
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hnd := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have hval : (⟨i.1, hi⟩ : Fin p.support.length) = ⟨j.1, hj⟩ :=
      hnd (hgi.trans (hij.trans hgj.symm))
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hmap_adj : ∀ {i j : Fin (m + 1)}, (pathSimpleGraph (m + 1)).Adj i j → T.Adj (e i) (e j) := by
    rintro i j (h | h)
    · have hi : i.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hi
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1
    · have hj : j.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hj
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1.symm
  have hedge_sub : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) ⊆ T.edgeFinset := by
    intro ed hed
    rcases Finset.mem_image.mp hed with ⟨ed0, hed0, rfl⟩
    induction ed0 using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at hed0 ⊢
      exact hmap_adj hed0
  have hcard_eq : ((pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e)).card =
      T.edgeFinset.card := by
    have hTc := hT.card_edgeFinset
    rw [Fintype.card_fin] at hTc
    rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective),
      pathSimpleGraph_edgeFinset_card]
    omega
  have hedge_eq : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedge_sub hcard_eq.ge
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  constructor
  · intro hadj
    have hmem : s(e i, e j) ∈ (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) := by
      rw [hedge_eq, SimpleGraph.mem_edgeFinset]
      exact hadj
    rcases Finset.mem_image.mp hmem with ⟨ed0, hed0, hed_eq⟩
    have hsym : Sym2.map e s(i, j) = Sym2.map e ed0 := hed_eq.symm
    have h0 : s(i, j) = ed0 := Sym2.map.injective e.injective hsym
    rw [← h0, SimpleGraph.mem_edgeFinset] at hed0
    exact hed0
  · exact hmap_adj

private lemma hasTDecomposition_of_iso {m : ℕ} {T₁ T₂ : SimpleGraph (Fin (m + 1))}
    (iso : T₁ ≃g T₂) {V : Type} {G : SimpleGraph V}
    (h : HasTDecomposition T₁ G) : HasTDecomposition T₂ G := by
  obtain ⟨k, φ, hinj, hcov⟩ := h
  refine ⟨k, fun i => (φ i).comp iso.symm.toHom, ?_, ?_⟩
  · intro i
    exact (hinj i).comp iso.symm.injective
  · intro e he
    obtain ⟨⟨i₀, e₀⟩, ⟨he₀, hmap₀⟩, huniq₀⟩ := hcov e he
    refine ⟨(i₀, Sym2.map iso e₀), ⟨?_, ?_⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b => exact iso.map_rel_iff.mpr he₀
    · dsimp only
      rw [Sym2.map_map]
      have hfun : (⇑((φ i₀).comp iso.symm.toHom) ∘ ⇑iso) = ⇑(φ i₀) := by
        funext x
        change φ i₀ (iso.symm (iso x)) = φ i₀ x
        rw [iso.symm_apply_apply]
      rw [hfun]
      exact hmap₀
    · rintro ⟨i', e'⟩ ⟨he', hmap'⟩
      have he1 : Sym2.map iso.symm e' ∈ T₁.edgeSet := by
        induction e' using Sym2.ind with
        | _ a b => exact iso.symm.map_rel_iff.mpr he'
      have hmap1 : Sym2.map ⇑(φ i') (Sym2.map iso.symm e') = e := by
        rw [Sym2.map_map]
        exact hmap'
      have heq := huniq₀ (i', Sym2.map iso.symm e') ⟨he1, hmap1⟩
      have hi : i' = i₀ := congrArg Prod.fst heq
      have he_eq : Sym2.map iso.symm e' = e₀ := congrArg Prod.snd heq
      refine Prod.ext hi ?_
      have := congrArg (Sym2.map iso) he_eq
      rw [Sym2.map_map] at this
      have hid : (⇑iso ∘ ⇑iso.symm) = id := by
        funext x
        exact iso.apply_symm_apply x
      rw [hid, Sym2.map_id, id_eq] at this
      exact this

/-! ### Section 2: P_3-decomposition of any 6-regular finite simple graph -/

private lemma six_regular_p3_decomp {V : Type} [Finite V] (G : SimpleGraph V)
    (hreg : ∀ v, (G.neighborSet v).ncard = 6) :
    HasTDecomposition (pathSimpleGraph 4) G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D, hD, hA, hO, hI⟩ := eulerian_regular_orientation G 3 hreg
  obtain ⟨σ, hm, hi, hc⟩ := one_factorization 3 (fun u v : V => (u, v) ∈ D) hO hI
  have ha : ∀ c v, G.Adj v (σ c v) := fun c v => (hD _ _).2 (.inl (hm c v))
  have hne : ∀ c v, σ c v ≠ v := fun c v h => (ha c v).ne h.symm
  -- two arcs `(u, σ c u)` and `(w, σ d w)` give the same edge only if they are equal
  have hS : ∀ c d u w, s(u, σ c u) = s(w, σ d w) → c = d ∧ u = w := by
    intro c d u w h
    rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨h1, h2⟩
    · exact ⟨hi c d u h, rfl⟩
    · exact (hA u w ⟨h2 ▸ hm c u, h1 ▸ hm d w⟩).elim
  have hf2 : ∀ v, σ 0 (σ 0 v) ≠ v := fun v h =>
    hA v (σ 0 v) ⟨hm 0 v, by have := hm 0 (σ 0 v); rwa [h] at this⟩
  -- the path of `v` is `σ (ca v) v, v, σ 0 v, σ (cb (σ 0 v)) (σ 0 v)`
  let ca : V → Fin 3 := fun v => if σ 1 v = σ 2 (σ 0 v) then 2 else 1
  let cb : V → Fin 3 := fun v => if σ 1 v = σ 2 (σ 0 v) then 1 else 2
  have hab : ∀ v, ca v ≠ 0 ∧ cb v ≠ 0 ∧ cb v ≠ ca v ∧ ∀ k, k ≠ 0 → k ≠ ca v → k = cb v := by
    intro v
    simp only [ca, cb]
    split_ifs <;> decide
  have hs : ∀ v, σ (ca v) v ≠ σ (cb (σ 0 v)) (σ 0 v) := by
    intro v h
    simp only [ca, cb] at h
    split_ifs at h <;>
      first
      | exact ‹¬σ 1 v = σ 2 (σ 0 v)› h
      | exact hne 0 v ((σ 1).injective h).symm
      | exact hne 0 v ((σ 2).injective h).symm
      | exact hf2 v ((σ 2).injective (h.trans ‹σ 1 (σ 0 v) = σ 2 (σ 0 (σ 0 v))›)).symm
  let ψ : V → (pathSimpleGraph 4 →g G) := fun v =>
    { toFun := ![σ (ca v) v, v, σ 0 v, σ (cb (σ 0 v)) (σ 0 v)]
      map_rel' := fun {i j} h => by
        fin_cases i <;> fin_cases j <;> simp [pathSimpleGraph] at h ⊢ <;>
          first | exact ha _ _ | exact (ha _ _).symm }
  have hinj : ∀ v, Function.Injective (ψ v) := by
    intro v i j h
    have := hs v
    have := hne (ca v) v
    have := hne 0 v
    have := hne (cb (σ 0 v)) (σ 0 v)
    have : σ (ca v) v ≠ σ 0 v := fun h => (hab v).1 (hi _ _ _ h)
    have : v ≠ σ (cb (σ 0 v)) (σ 0 v) := fun h =>
      hA v (σ 0 v) ⟨hm 0 v, by have := hm (cb (σ 0 v)) (σ 0 v); rwa [← h] at this⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have hedge_cases : ∀ eP : Sym2 (Fin 4), eP ∈ (pathSimpleGraph 4).edgeSet →
      eP = s(0, 1) ∨ eP = s(1, 2) ∨ eP = s(2, 3) := by
    intro eP heP
    induction eP using Sym2.ind with
    | _ i j =>
      have hadj : (pathSimpleGraph 4).Adj i j := heP
      fin_cases i <;> fin_cases j <;> simp [pathSimpleGraph] at hadj ⊢
  -- the copy and edge of the path that cover the arc `(u, σ k u)`
  let M : V → Fin 3 → V × Sym2 (Fin 4) := fun u k =>
    if k = 0 then (u, s(1, 2)) else if k = ca u then (u, s(0, 1)) else ((σ 0).symm u, s(2, 3))
  have hdec : ∀ v eP, eP ∈ (pathSimpleGraph 4).edgeSet →
      ∃ u k, Sym2.map (ψ v) eP = s(u, σ k u) ∧ (v, eP) = M u k := by
    intro v eP h
    rcases hedge_cases eP h with rfl | rfl | rfl
    · exact ⟨v, ca v, by rw [Sym2.map_mk, Sym2.eq_swap]; rfl, by simp [M, (hab v).1]⟩
    · exact ⟨v, 0, rfl, by simp [M]⟩
    · exact ⟨σ 0 v, cb (σ 0 v), rfl, by simp [M, (hab (σ 0 v)).2.1, (hab (σ 0 v)).2.2.1]⟩
  have hex : ∀ u k, (M u k).2 ∈ (pathSimpleGraph 4).edgeSet ∧
      Sym2.map (ψ (M u k).1) (M u k).2 = s(u, σ k u) := by
    intro u k
    simp only [M]
    split_ifs with h0 h1
    · subst h0; exact ⟨Or.inl rfl, rfl⟩
    · subst h1; exact ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; rfl⟩
    · refine ⟨Or.inl rfl, ?_⟩
      rw [(hab u).2.2.2 k h0 h1]
      show s(σ 0 ((σ 0).symm u), σ (cb (σ 0 ((σ 0).symm u))) (σ 0 ((σ 0).symm u))) = _
      rw [Equiv.apply_symm_apply]
  let eIdx := Fintype.equivFin V
  refine ⟨_, fun i => ψ (eIdx.symm i), fun i => hinj _, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨u, k, h⟩ : ∃ u k, s(x, y) = s(u, σ k u) := by
      rcases (hD x y).1 he with h | h <;> obtain ⟨k, rfl⟩ := hc _ _ h
      exacts [⟨x, k, rfl⟩, ⟨y, k, Sym2.eq_swap⟩]
    rw [h]
    refine ⟨(eIdx (M u k).1, (M u k).2), by simpa using hex u k, ?_⟩
    rintro ⟨i, eP⟩ ⟨h1, h2⟩
    obtain ⟨u', k', h3, h4⟩ := hdec _ _ h1
    obtain ⟨rfl, rfl⟩ := hS _ _ _ _ (h3.symm.trans h2)
    rw [← h4]
    simp

end OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H2_R1.H1 := by
  intro T hT hdiam V _ G _hconn _hnonbip hreg _htri
  obtain ⟨iso⟩ := OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.tree_iso_pathSimpleGraph T hT hdiam
  apply OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.hasTDecomposition_of_iso iso
  exact OMA.P_graham_haggkvist_conjecture_R1_H2_R1_H1.six_regular_p3_decomp G hreg
