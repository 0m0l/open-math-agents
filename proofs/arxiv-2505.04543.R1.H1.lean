import OMAReductions.R_arxiv_2505_04543_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for proper h-conflict-free colourings (`arxiv-2505.04543.R1.H1`)

We completely prove `OMA.R_arxiv_2505_04543_R1.H1`: every finite graph `G`
admitting an `h`-bounded simplicial elimination ordering `e : Fin n ≃ V`
(for `0 < h`) admits a distance-2 proper — and hence proper `h`-conflict-free —
colouring in `Fin (h * G.maxDegree + 1)`.

Proof outline:
1. Build colourings `f : Fin n → Fin (h * G.maxDegree + 1)` by induction on
   `m ≤ n`, maintaining properness and distance-2 properness (with respect to
   ALL vertices `e p` of `G`, not just `< m`) on the initial segment `{0, …, m - 1}`.
2. At step `a = ⟨m, _⟩`, let `backA = {p < a | G.Adj (e p) (e a)}`, so
   `backA.card ≤ h`. For each `p ∈ backA`, the set
   `insert (e p) ((G.neighborFinset (e p)).erase (e a))` has size at most
   `G.degree (e p) ≤ G.maxDegree`, so their union has size at most
   `h * G.maxDegree < h * G.maxDegree + 1`, leaving a free colour `col` for `a`.
3. Properness at `a` holds because every earlier neighbour `j < a` of `a` lies
   in `backA`. Distance-2 properness between `a` and any `j < a` across any
   common neighbour `e p` holds by trichotomy on `p` vs `a`:
   - `p < a`: `p ∈ backA` and `e j ∈ (G.neighborFinset (e p)).erase (e a)`;
   - `p = a`: impossible by irreflexivity of `G`;
   - `a < p`: both `j < p` and `a < p` are earlier neighbours of `e p`, so by
     the simplicial property of `e` at `p`, `G.Adj (e j) (e a)`, whence `j ∈ backA`.
4. At `m = n`, we obtain a distance-2 proper colouring in `Fin (h * G.maxDegree + 1)`,
   and `OMA.R_arxiv_2505_04543_R1.dist2Proper_implies_hcf` yields proper
   `h`-conflict-free colourability.

We also prove `forest_hasSimplicialOrder` (and `exists_hcf_of_isAcyclic`):
every finite acyclic graph (`G.IsAcyclic`) admits an `h`-bounded simplicial
elimination ordering for every `0 < h`, so `H1` covers all forests as well as
all chordal graphs of clique number at most `h + 1`.
-/

namespace OMA.Proof_arxiv_2505_04543_R1_H1

open OMA.R_arxiv_2505_04543_R1

/-! ### Part 1: Greedy distance-2 colouring along a simplicial ordering -/

/-- Every finite graph `G` with an `h`-bounded simplicial elimination ordering
admits a distance-2 proper colouring with `h * G.maxDegree + 1` colours. -/
theorem exists_dist2Proper_of_simplicialOrder
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ)
    (hsimp : ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
        ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
          G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) :
    ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)),
      ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c u ≠ c w := by
  set n : ℕ := Fintype.card V
  set k : ℕ := h * G.maxDegree + 1
  rcases hsimp with ⟨e, he⟩
  have hk_pos : 0 < k := Nat.succ_pos _
  have hpart : ∀ m : ℕ, m ≤ n →
      ∃ f : Fin n → Fin k,
        (∀ i j : Fin n, i.val < m → j.val < m → G.Adj (e i) (e j) → f i ≠ f j) ∧
        (∀ p i j : Fin n, i.val < m → j.val < m →
          G.Adj (e p) (e i) → G.Adj (e p) (e j) → i ≠ j → f i ≠ f j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨0, hk_pos⟩, ?_, ?_⟩
      · intro i _ hi
        exact absurd hi (Nat.not_lt_zero _)
      · intro _ i _ hi
        exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨f, hprop, hd2⟩
      let a : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      let backA : Finset (Fin n) :=
        Finset.univ.filter (fun p : Fin n => p < a ∧ G.Adj (e p) (e a))
      have hback_card : backA.card ≤ h := by
        have hset : (backA : Set (Fin n)) = {j : Fin n | j < a ∧ G.Adj (e j) (e a)} := by
          ext j
          simp [backA]
        rw [← Set.ncard_coe_finset backA, hset]
        exact (he a).1
      let forbFrom : Fin n → Finset V :=
        fun p => insert (e p) ((G.neighborFinset (e p)).erase (e a))
      have hstep : ∀ p ∈ backA, (forbFrom p).card ≤ G.maxDegree := by
        intro p hp
        have hadj : G.Adj (e p) (e a) := (Finset.mem_filter.mp hp).2.2
        have ha_mem : e a ∈ G.neighborFinset (e p) := (G.mem_neighborFinset (e p) (e a)).mpr hadj
        have herase :
            ((G.neighborFinset (e p)).erase (e a)).card = (G.neighborFinset (e p)).card - 1 :=
          Finset.card_erase_of_mem ha_mem
        have hpos : 1 ≤ (G.neighborFinset (e p)).card := Finset.card_pos.mpr ⟨e a, ha_mem⟩
        have hle_ins : (forbFrom p).card ≤ ((G.neighborFinset (e p)).erase (e a)).card + 1 :=
          Finset.card_insert_le _ _
        have hdeg : (G.neighborFinset (e p)).card ≤ G.maxDegree := by
          rw [G.card_neighborFinset_eq_degree (v := e p)]
          exact G.degree_le_maxDegree (e p)
        omega
      let forbV : Finset V := backA.biUnion forbFrom
      have hforbV_card : forbV.card ≤ h * G.maxDegree := by
        calc forbV.card
            ≤ ∑ p ∈ backA, (forbFrom p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ backA, G.maxDegree := Finset.sum_le_sum hstep
          _ = backA.card * G.maxDegree := by simp
          _ ≤ h * G.maxDegree := Nat.mul_le_mul_right _ hback_card
      let forbC : Finset (Fin k) := forbV.image (fun v => f (e.symm v))
      have hforbC_lt : forbC.card < (Finset.univ : Finset (Fin k)).card := by
        have h1 : forbC.card ≤ forbV.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hne : ((Finset.univ : Finset (Fin k)) \ forbC).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin k)) ⊆ forbC :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hne with ⟨col, hcol⟩
      have hcol_not : col ∉ forbC := (Finset.mem_sdiff.mp hcol).2
      have havoid : ∀ w ∈ forbV, f (e.symm w) ≠ col := fun w hw hfw =>
        hcol_not (Finset.mem_image.mpr ⟨w, hw, hfw⟩)
      have havoid_back : ∀ j : Fin n, j.val < m → G.Adj (e j) (e a) → f j ≠ col := by
        intro j hjm hadj
        have hja : j < a := hjm
        have hj_back : j ∈ backA := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja, hadj⟩
        have hej_forb : e j ∈ forbV :=
          Finset.mem_biUnion.mpr ⟨j, hj_back, Finset.mem_insert_self _ _⟩
        have hneq := havoid (e j) hej_forb
        rwa [e.symm_apply_apply] at hneq
      have havoid_d2 :
          ∀ p j : Fin n, j.val < m → G.Adj (e p) (e a) → G.Adj (e p) (e j) → f j ≠ col := by
        intro p j hjm hpa hpj
        rcases lt_trichotomy p a with hlt | rfl | hgt
        · have hp_back : p ∈ backA := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt, hpa⟩
          have hja_ne : j ≠ a := fun h => by
            have : j.val = m := congrArg Fin.val h
            omega
          have hej_ne : e j ≠ e a := fun h => hja_ne (e.injective h)
          have hej_forb : e j ∈ forbV := Finset.mem_biUnion.mpr
            ⟨p, hp_back, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hej_ne, (G.mem_neighborFinset (e p) (e j)).mpr hpj⟩)⟩
          have hneq := havoid (e j) hej_forb
          rwa [e.symm_apply_apply] at hneq
        · exact absurd rfl (G.ne_of_adj hpa)
        · have hjp : j < p := lt_trans (show j < a from hjm) hgt
          have hja_ne : j ≠ a := fun h => by
            have : j.val = m := congrArg Fin.val h
            omega
          have hja_adj : G.Adj (e j) (e a) :=
            (he p).2 j a hjp hgt hja_ne (G.adj_symm hpj) (G.adj_symm hpa)
          exact havoid_back j hjm hja_adj
      let f' : Fin n → Fin k := Function.update f a col
      have hf'_a : f' a = col := Function.update_self a col f
      have hf'_lt : ∀ i : Fin n, i.val < m → f' i = f i := fun i him =>
        Function.update_of_ne (fun (hia : i = a) => by
          have : i.val = m := congrArg Fin.val hia
          omega) col f
      refine ⟨f', ?_, ?_⟩
      · intro i j hi hj hadj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
        · rw [hf'_lt i him, hf'_lt j hjm]
          exact hprop i j him hjm hadj
        · have hja : j = a := Fin.ext hjeq
          subst hja
          rw [hf'_lt i him, hf'_a]
          exact havoid_back i him hadj
        · have hia : i = a := Fin.ext hieq
          subst hia
          rw [hf'_a, hf'_lt j hjm]
          exact (havoid_back j hjm (G.adj_symm hadj)).symm
        · have hij : i = j := Fin.ext (hieq.trans hjeq.symm)
          subst hij
          exact absurd rfl (G.ne_of_adj hadj)
      · intro p i j hi hj hpi hpj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | hieq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjeq
        · rw [hf'_lt i him, hf'_lt j hjm]
          exact hd2 p i j him hjm hpi hpj hij
        · have hja : j = a := Fin.ext hjeq
          subst hja
          rw [hf'_lt i him, hf'_a]
          exact havoid_d2 p i him hpj hpi
        · have hia : i = a := Fin.ext hieq
          subst hia
          rw [hf'_a, hf'_lt j hjm]
          exact (havoid_d2 p j hjm hpi hpj).symm
        · exact absurd (Fin.ext (hieq.trans hjeq.symm)) hij
  rcases hpart n le_rfl with ⟨f, hprop, hd2⟩
  let c : G.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun v => f (e.symm v)) (by
      intro u v hadj
      apply hprop (e.symm u) (e.symm v) (e.symm u).isLt (e.symm v).isLt
      rwa [e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨c, ?_⟩
  intro v u w hvu hvw huw
  have hne : e.symm u ≠ e.symm w := fun h => huw (e.symm.injective h)
  apply hd2 (e.symm v) (e.symm u) (e.symm w) (e.symm u).isLt (e.symm w).isLt _ _ hne
  · rwa [e.apply_symm_apply, e.apply_symm_apply]
  · rwa [e.apply_symm_apply, e.apply_symm_apply]

/-! ### Part 2: Every finite forest admits a 1-bounded simplicial ordering -/

/-- Every finite nonempty acyclic graph has a vertex of degree at most `1`. -/
lemma exists_vert_degree_le_one_of_isAcyclic
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∃ v : V, G.degree v ≤ 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  let _ : DecidablePred (fun v : V => v ∈ C.supp) := Classical.decPred _
  by_cases hsub : Subsingleton C.supp
  · refine ⟨v₀, ?_⟩
    have hzero : G.degree v₀ = 0 := by
      rw [← G.card_neighborFinset_eq_degree (v := v₀), Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj : G.Adj v₀ w := (G.mem_neighborFinset v₀ w).mp hw
      have hwC : w ∈ C.supp :=
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)).symm
      have hv0C : v₀ ∈ C.supp := rfl
      have heq : (⟨v₀, hv0C⟩ : C.supp) = ⟨w, hwC⟩ := Subsingleton.elim _ _
      exact G.ne_of_adj hadj (congrArg Subtype.val heq)
    omega
  · have hnt : Nontrivial C.supp := not_subsingleton_iff_nontrivial.mp hsub
    have htree : (G.induce C.supp).IsTree :=
      { connected := connected_induce_supp G C, isAcyclic := hG.induce C.supp }
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    refine ⟨v.1, ?_⟩
    rw [← degree_induce_supp G C v, hv]

private lemma forest_hasSimplicialOrder_aux :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsAcyclic → ∀ h : ℕ, 0 < h →
      ∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
          ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
            G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ hcard _ _ _
    refine ⟨(Fintype.equivFin V).symm, fun i => ?_⟩
    have := i.isLt
    omega
  | succ m ih =>
    intro V _ _ G _ hcard hG h hh
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv_deg⟩ := exists_vert_degree_le_one_of_isAcyclic G hG
    let S : Set V := {u : V | u ≠ v}
    have hcardS : Fintype.card S = m := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun u : V => u ∈ S) = Finset.univ.erase v := by
        ext u
        simp [S]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    obtain ⟨e', he'⟩ := ih S (G.induce S) hcardS (hG.induce S) h hh
    let e0 : Fin m ≃ S := (finCongr hcardS).symm.trans e'
    let eMid : Fin (m + 1) ≃ V :=
      { toFun := fun i => if hi : i.val < m then (e0 ⟨i.val, hi⟩).1 else v
        invFun := fun u =>
          if hu : u = v then ⟨m, Nat.lt_succ_self m⟩
          else ⟨(e0.symm ⟨u, hu⟩).val, Nat.lt_trans (e0.symm ⟨u, hu⟩).isLt (Nat.lt_succ_self m)⟩
        left_inv := fun i => by
          by_cases hi : i.val < m
          · simp only [dif_pos hi]
            have hne_v : (e0 ⟨i.val, hi⟩).1 ≠ v := (e0 ⟨i.val, hi⟩).2
            simp only [dif_neg hne_v]
            apply Fin.ext
            simp
          · simp only [dif_neg hi, dite_true]
            apply Fin.ext
            have := i.isLt
            dsimp
            omega
        right_inv := fun u => by
          by_cases hu : u = v
          · subst hu
            simp
          · simp only [dif_neg hu]
            have hlt : (e0.symm ⟨u, hu⟩).val < m := (e0.symm ⟨u, hu⟩).isLt
            simp only [dif_pos hlt]
            change (e0 (e0.symm ⟨u, hu⟩)).1 = u
            rw [e0.apply_symm_apply] }
    let e : Fin (Fintype.card V) ≃ V := (finCongr hcard).trans eMid
    have he_lt : ∀ (j : Fin (Fintype.card V)) (hj : j.val < m),
        e j = (e' ⟨j.val, by omega⟩).1 := by
      intro j hj
      change eMid (finCongr hcard j) = (e' ⟨j.val, by omega⟩).1
      have hcast : (finCongr hcard j).val = j.val := rfl
      have hlt : (finCongr hcard j).val < m := by rwa [hcast]
      change (if hi : (finCongr hcard j).val < m then (e0 ⟨(finCongr hcard j).val, hi⟩).1 else v) =
        (e' ⟨j.val, by omega⟩).1
      rw [dif_pos hlt]
      rfl
    have he_last : ∀ (j : Fin (Fintype.card V)), j.val = m → e j = v := by
      intro j hjm
      change eMid (finCongr hcard j) = v
      dsimp only [eMid, Equiv.coe_fn_mk, finCongr]
      have hnot : ¬ j.val < m := by omega
      simp [hnot]
    refine ⟨e, fun i => ?_⟩
    by_cases him : i.val < m
    · let i' : Fin (Fintype.card S) := ⟨i.val, by omega⟩
      have hA_card :
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h := by
        let A : Finset (Fin (Fintype.card V)) :=
          Finset.univ.filter (fun j => j < i ∧ G.Adj (e j) (e i))
        let B : Finset (Fin (Fintype.card S)) :=
          Finset.univ.filter (fun j => j < i' ∧ (G.induce S).Adj (e' j) (e' i'))
        have hA_set : (A : Set (Fin (Fintype.card V))) =
            {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)} := by
          ext j; simp [A]
        have hB_set : (B : Set (Fin (Fintype.card S))) =
            {j : Fin (Fintype.card S) | j < i' ∧ (G.induce S).Adj (e' j) (e' i')} := by
          ext j; simp [B]
        rw [← hA_set, Set.ncard_coe_finset]
        have hAB : A.card = B.card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, by
            have hji : j.val < i.val := (Finset.mem_filter.mp hj).2.1
            omega⟩) ?_ ?_ ?_
          · intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨hji, hadj⟩
            have hjm : j.val < m := lt_trans hji him
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, ?_⟩
            change G.Adj (e' ⟨j.val, by omega⟩).1 (e' i').1
            rwa [← he_lt j hjm, ← he_lt i him]
          · intro j₁ _ j₂ _ hEq
            exact Fin.ext (congrArg (fun x : Fin (Fintype.card S) => x.val) hEq)
          · intro j' hj'
            rcases (Finset.mem_filter.mp hj').2 with ⟨hji', hadj'⟩
            have hjm : j'.val < m := lt_trans hji' him
            refine ⟨⟨j'.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji', ?_⟩,
              Fin.ext rfl⟩
            rw [he_lt ⟨j'.val, by omega⟩ hjm, he_lt i him]
            exact hadj'
        rw [hAB, ← Set.ncard_coe_finset B, hB_set]
        exact (he' i').1
      refine ⟨hA_card, ?_⟩
      intro j₁ j₂ hj₁ hj₂ hne12 hadj1 hadj2
      have hj₁m : j₁.val < m := lt_trans hj₁ him
      have hj₂m : j₂.val < m := lt_trans hj₂ him
      let j₁' : Fin (Fintype.card S) := ⟨j₁.val, by omega⟩
      let j₂' : Fin (Fintype.card S) := ⟨j₂.val, by omega⟩
      have hne12' : j₁' ≠ j₂' := fun h =>
        hne12 (Fin.ext (congrArg (fun x : Fin (Fintype.card S) => x.val) h))
      have hadj1' : (G.induce S).Adj (e' j₁') (e' i') := by
        change G.Adj (e' j₁').1 (e' i').1
        rwa [← he_lt j₁ hj₁m, ← he_lt i him]
      have hadj2' : (G.induce S).Adj (e' j₂') (e' i') := by
        change G.Adj (e' j₂').1 (e' i').1
        rwa [← he_lt j₂ hj₂m, ← he_lt i him]
      have hclq := (he' i').2 j₁' j₂' hj₁ hj₂ hne12' hadj1' hadj2'
      rw [he_lt j₁ hj₁m, he_lt j₂ hj₂m]
      exact hclq
    · have him_eq : i.val = m := by
        have := i.isLt
        omega
      have hei : e i = v := he_last i him_eq
      have hA_card :
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h := by
        let A : Finset (Fin (Fintype.card V)) :=
          Finset.univ.filter (fun j => j < i ∧ G.Adj (e j) (e i))
        have hA_set : (A : Set (Fin (Fintype.card V))) =
            {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)} := by
          ext j; simp [A]
        rw [← hA_set, Set.ncard_coe_finset]
        have hsub : A.image e ⊆ G.neighborFinset v := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
          have hadj : G.Adj (e j) v := hei ▸ (Finset.mem_filter.mp hj).2.2
          exact (G.mem_neighborFinset v (e j)).mpr (G.adj_symm hadj)
        have hle : A.card ≤ G.degree v := by
          calc A.card
              = (A.image e).card := (Finset.card_image_of_injective A e.injective).symm
            _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
            _ = G.degree v := G.card_neighborFinset_eq_degree (v := v)
        omega
      refine ⟨hA_card, ?_⟩
      intro j₁ j₂ _ _ hne12 hadj1 hadj2
      have h1 : e j₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v (e j₁)).mpr (G.adj_symm (hei ▸ hadj1))
      have h2 : e j₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v (e j₂)).mpr (G.adj_symm (hei ▸ hadj2))
      have hle1 : (G.neighborFinset v).card ≤ 1 := by
        rw [G.card_neighborFinset_eq_degree (v := v)]
        exact hv_deg
      have heq : e j₁ = e j₂ := Finset.card_le_one.mp hle1 (e j₁) h1 (e j₂) h2
      exact absurd (e.injective heq) hne12

/-- Every finite acyclic graph (forest) admits an `h`-bounded simplicial
elimination ordering for every `0 < h`. -/
theorem forest_hasSimplicialOrder
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (h : ℕ) (hh : 0 < h) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
        ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
          G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂) :=
  forest_hasSimplicialOrder_aux (Fintype.card V) V G rfl hG h hh

/-- Corollary: every finite acyclic graph admits a proper `h`-conflict-free
`(h * G.maxDegree + 1)`-colouring for every `0 < h`. -/
theorem exists_hcf_of_isAcyclic
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (h : ℕ) (hh : 0 < h) :
    ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
      min h (G.degree v) ≤
        (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
          ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  obtain ⟨c, hd2⟩ :=
    exists_dist2Proper_of_simplicialOrder G h (forest_hasSimplicialOrder G hG h hh)
  exact ⟨c, dist2Proper_implies_hcf c hd2⟩

end OMA.Proof_arxiv_2505_04543_R1_H1

theorem OMA.solution : OMA.R_arxiv_2505_04543_R1.H1 := by
  intro h _ V _ _ G _ hsimp
  obtain ⟨c, hd2⟩ :=
    OMA.Proof_arxiv_2505_04543_R1_H1.exists_dist2Proper_of_simplicialOrder G h hsimp
  exact ⟨c, OMA.R_arxiv_2505_04543_R1.dist2Proper_implies_hcf c hd2⟩
