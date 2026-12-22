import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1

/-! Split the lower conjecture by whether a triangle-free host has a homomorphism to a five-cycle. -/
namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1
open SimpleGraph Filter

def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  Nonempty (C →g cycleGraph 5) → G.IsContained Cᶜ

def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) → (∀ v, (C.neighborSet v).ncard < n) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D+2)^2) → G.IsContained Cᶜ

/-- The red neighbors of a vertex form a blue clique in a triangle-free host. -/
lemma embed_large_neighborhood {n m : ℕ} (G : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin m)) (hc : C.CliqueFree 3) (v : Fin m)
    (hv : n ≤ (C.neighborSet v).ncard) : G.IsContained Cᶜ := by
  classical
  have hn : n ≤ (C.neighborFinset v).card := by simpa [← Set.ncard_coe_finset] using hv
  let f := (C.neighborFinset v).orderEmbOfCardLe hn
  refine isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding, ?_⟩
  intro x y hxy
  change Cᶜ.Adj (f x) (f y)
  rw [compl_adj]
  refine ⟨f.injective.ne (G.ne_of_adj hxy), fun had => ?_⟩
  have hmem (z : Fin n) : C.Adj v (f z) := (mem_neighborFinset C v _).mp
    ((C.neighborFinset v).orderEmbOfCardLe_mem hn z)
  exact hc _ (is3Clique_triple_iff.mpr ⟨hmem _, hmem _, had⟩)

/- The one-vertex extension below adapts the registry's BEFRS embedding lemma. -/
lemma room {d D l n : ℕ} (hD : (D+2)^2 ≤ n) (hl : l ≤ n)
    (hd : d < l) (he : d*l ≤ 4*n+2) : l+d*D < 2*n := by
  zify at *
  by_cases hs : (l : ℤ) ≤ 2*D+2
  · have hm := mul_le_mul_of_nonneg_right (show (d : ℤ) ≤ 2*D+1 by omega)
      (show (0:ℤ) ≤ D by positivity)
    nlinarith
  · by_contra! h
    have hb := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ l by positivity)
    have hc := mul_le_mul_of_nonneg_right he (show (0:ℤ) ≤ D by positivity)
    have hz := mul_nonneg (show (0:ℤ) ≤ l-(2*D+2) by omega)
      (show (0:ℤ) ≤ 2*n-l-(2*D+2) by omega)
    nlinarith

lemma embed {n D : ℕ} (hD : (D+2)^2 ≤ n) (C : SimpleGraph (Fin (2*n-1)))
    (hsmall : ∀ v, (C.neighborSet v).ncard ≤ D) (J : SimpleGraph (Fin n))
    (hJ : J.edgeSet.ncard ≤ 2*n+1) : J.IsContained Cᶜ := by
  classical
  replace hsmall (v : Fin (2*n-1)) : (C.neighborFinset v).card ≤ D := by
    simpa [← Set.ncard_coe_finset] using hsmall v
  have embeds : ∀ l (W : Type) [Fintype W] (G : SimpleGraph W),
      Fintype.card W = l → l ≤ n → G.edgeSet.ncard ≤ 2*n+1 → G.IsContained Cᶜ := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro W _ G hcard hl hsize
      by_cases h0 : l = 0
      · have : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.trans h0)
        exact IsContained.of_isEmpty
      have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Nat.pos_of_ne_zero h0)
      obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
      have he : G.edgeFinset.card = G.edgeSet.ncard := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
      have hd : G.degree x * l ≤ 2 * G.edgeSet.ncard := calc
        _ = ∑ _ : W, G.degree x := by simp [hcard, Nat.mul_comm]
        _ ≤ ∑ u : W, G.degree u := Finset.sum_le_sum fun u _ => hx ▸ G.minDegree_le_degree u
        _ = _ := G.sum_degrees_eq_twice_card_edges.trans (by rw [he])
      have hdeg : G.degree x < l := hcard ▸ G.degree_lt_card_verts x
      have hroom := room hD hl hdeg (show G.degree x * l ≤ 4*n+2 by omega)
      let U : Finset W := Finset.univ.erase x
      have hU : Fintype.card ↥U = l - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have hG' : (G.induce (↑U : Set W)).edgeSet.ncard ≤ G.edgeSet.ncard := by
        rw [← coe_edgeFinset, ← coe_edgeFinset (G := G), Set.ncard_coe_finset, Set.ncard_coe_finset]
        rw [← card_filter_edgeFinset_toFinset_subset]
        exact Finset.card_filter_le _ _
      obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp
        (ih (l - 1) (by omega) ↥U (G.induce (↑U : Set W)) hU (by omega) (hG'.trans hsize))
      let near : Finset U := Finset.univ.filter (fun u : U => G.Adj x u)
      have hnear : near.card ≤ G.degree x := by
        rw [← card_neighborFinset_eq_degree]
        let incl : U ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
        rw [← Finset.card_map incl]
        apply Finset.card_le_card
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
        exact (mem_neighborFinset G x _).mpr (Finset.mem_filter.mp hw).2
      let used : Finset (Fin (2*n-1)) := Finset.univ.map f
      let blocked := near.biUnion (fun u => C.neighborFinset (f u))
      have hused : used.card = l - 1 := by
        simp only [used, Finset.card_map, Finset.card_univ, hU]
      have hb : blocked.card ≤ G.degree x * D :=
        (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hsmall (f u))).trans
          (Nat.mul_le_mul_right _ hnear)
      have hunion : (used ∪ blocked).card < (Finset.univ : Finset (Fin (2*n-1))).card := by
        have ht := Finset.card_union_le used blocked
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
      have hvne (u : U) : v ≠ f u := fun h => hv (Finset.mem_union_left _ (by
        rw [h]
        exact Finset.mem_map_of_mem f (Finset.mem_univ u)))
      have hvadj (u : U) (hu : G.Adj x u) : Cᶜ.Adj v (f u) := by
        rw [compl_adj]
        refine ⟨hvne u, fun had => hv (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
          (mem_neighborFinset C (f u) v).mpr had.symm⟩
      have hmem (u : W) (hu : u ≠ x) : u ∈ U := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
      let g (u : W) : Fin (2*n-1) := if hu : u ≠ x then f ⟨u, hmem u hu⟩ else v
      have hgx : g x = v := dif_neg (not_not.mpr rfl)
      have hg (u : W) (hu : u ≠ x) : g u = f ⟨u, hmem u hu⟩ := dif_pos hu
      refine isContained_iff_exists_le_comap.mpr ⟨⟨g, ?_⟩, ?_⟩
      · intro u w huw
        by_cases hu : u = x
        · subst u
          by_contra hw
          have hwx : w ≠ x := fun he => hw he.symm
          exact hvne ⟨w, hmem w hwx⟩ (hgx.symm.trans (huw.trans (hg w hwx)))
        · by_cases hw : w = x
          · subst w
            exact (hvne ⟨u, hmem u hu⟩ (hgx.symm.trans (huw.symm.trans (hg u hu)))).elim
          · rw [hg u hu, hg w hw] at huw
            exact congrArg Subtype.val (f.injective huw)
      · intro u w huw
        change Cᶜ.Adj (g u) (g w)
        by_cases hu : u = x
        · subst u
          have hw := (G.ne_of_adj huw).symm
          rw [hgx, hg w hw]
          exact hvadj ⟨w, hmem w hw⟩ huw
        · by_cases hw : w = x
          · subst w
            rw [hg u hu, hgx]
            exact (hvadj ⟨u, hmem u hu⟩ huw.symm).symm
          · rw [hg u hu, hg w hw]
            exact hf (show (G.induce (↑U : Set W)).Adj ⟨u, hmem u hu⟩ ⟨w, hmem w hw⟩ from huw)
  exact embeds n (Fin n) J (Fintype.card_fin n) le_rfl hJ


/-- The standard complete bipartite obstruction. This argument adapts the
project proof of the Ramsey lower bound by @ldy985. -/
lemma bipartite_obstruction {n b : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hlt : b < 2 * n - 1)
    (hb : ∀ C : SimpleGraph (Fin b), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨
      G.IsContained Cᶜ) : False := by
  classical
  obtain ⟨v0⟩ := hG.nonempty
  have hn : 1 ≤ n := by have := v0.isLt; omega
  let bip : SimpleGraph (Fin b) := {
    Adj := fun i j => ¬ (i.1 < n - 1 ↔ j.1 < n - 1)
    symm := ⟨fun _ _ h h' => h h'.symm⟩
    loopless := ⟨fun _ h => h Iff.rfl⟩ }
  have bip_adj (i j : Fin b) : bip.Adj i j ↔ ¬ (i.1 < n - 1 ↔ j.1 < n - 1) := Iff.rfl
  rcases hb bip with h | h
  · obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    have h01 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
    have h12 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
    have h02 := hf (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by simp)
    rw [comap_adj, bip_adj] at h01 h12 h02
    tauto
  · obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp h
    have key : ∀ u v : Fin n, G.Walk u v → ((f u).1 < n - 1 ↔ (f v).1 < n - 1) := by
      intro u v p
      induction p with
      | nil => exact Iff.rfl
      | cons hadj p ih =>
        have h1 := hf hadj
        rw [comap_adj, compl_adj, bip_adj] at h1
        exact (not_not.mp h1.2).trans ih
    have side : ∀ v : Fin n, ((f v0).1 < n - 1 ↔ (f v).1 < n - 1) := by
      intro v
      obtain ⟨p⟩ := hG.preconnected v0 v
      exact key v0 v p
    by_cases h0 : (f v0).1 < n - 1
    · let g : Fin n → Fin (n - 1) := fun v => ⟨(f v).1, (side v).mp h0⟩
      have hg : Function.Injective g := by
        intro x y hxy
        apply f.injective
        exact Fin.ext (by simpa [g] using hxy)
      have := Fintype.card_le_of_injective g hg
      simp at this
      omega
    · let g : Fin n → Fin (n - 1) := fun v =>
        ⟨(f v).1 - (n - 1), by
          have h1 := (f v).2
          have h2 : ¬ (f v).1 < n - 1 := fun h => h0 ((side v).mpr h)
          omega⟩
      have hg : Function.Injective g := by
        intro x y hxy
        have hx : ¬ (f x).1 < n - 1 := fun h => h0 ((side x).mpr h)
        have hy : ¬ (f y).1 < n - 1 := fun h => h0 ((side y).mpr h)
        have hxy' : (f x).1 - (n - 1) = (f y).1 - (n - 1) := by
          simpa [g] using hxy
        apply f.injective
        exact Fin.ext (by omega)
      have := Fintype.card_le_of_injective g hg
      simp at this
      omega


theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1.H1 := by
  intro h₁ h₂
  filter_upwards [h₁, h₂, eventually_ge_atTop 6] with n hyes hno hn
  change 2*n+1 ≤ Erdos1182.F n
  apply Erdos1182.le_F
  · rw [Nat.choose_two_right]
    have hp := Nat.mul_le_mul_left n (show 5 ≤ n-1 by omega)
    omega
  intro G hG he
  have hall : ∀ C : SimpleGraph (Fin (2*n-1)),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by
    intro C
    by_cases h : C.CliqueFree 3
    · right
      by_cases hc : Nonempty (C →g cycleGraph 5)
      · exact hyes G hG he C h hc
      · by_cases hdeg : ∃ D : ℕ, (D+2)^2 ≤ n ∧ ∀ v, (C.neighborSet v).ncard ≤ D
        · obtain ⟨D, hD, hbound⟩ := hdeg
          exact embed hD C hbound G he
        · by_cases hlarge : ∃ v, n ≤ (C.neighborSet v).ncard
          · obtain ⟨v, hv⟩ := hlarge
            exact embed_large_neighborhood G C h v hv
          push Not at hlarge
          apply hno G hG he C h hc hlarge
          intro D hbound
          exact lt_of_not_ge (fun hD => hdeg ⟨D, hD, hbound⟩)
    · exact Or.inl ((not_cliqueFree_iff_top_isContained 3).mp h)
  unfold Erdos1182.IsTriangleGood SimpleGraph.graphRamsey
  exact le_antisymm (Nat.sInf_le hall) (le_csInf ⟨_, hall⟩ (fun b hb => by
    by_contra! hlt
    exact bipartite_obstruction G hG hlt hb))

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1
