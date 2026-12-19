import OMAReductions.R_mo_99770_R1

/-!
Proof of `mo-99770.R1.H1`: every 2-colorable simple graph on `Fin n` of girth at least six has
edge count at most the maximum score of the rectangle-free packing recurrence `pack a (n - a) ∅`
over `a ≤ n`.
-/

open OMA.S_mo_99770 Finset

private def packRec (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
  Nat.rec (fun _ => 0)
    (fun _ prev used =>
      (Finset.univ.filter (fun x : Finset (Fin a) =>
        ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b

private lemma packRec_succ (a b : ℕ) (used : Finset (Finset (Fin a))) :
    packRec a (b + 1) used =
      (Finset.univ.filter (fun x : Finset (Fin a) =>
        ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + packRec a b (insert x used)) :=
  rfl

private lemma packRec_ge_list (a : ℕ) :
    ∀ (L : List (Finset (Fin a))) (used : Finset (Finset (Fin a))),
      (∀ x ∈ L, ∀ y ∈ used, (x ∩ y).card ≤ 1) →
      L.Pairwise (fun x y => (x ∩ y).card ≤ 1) →
      (L.map Finset.card).sum ≤ packRec a L.length used
  | [], used, _, _ => Nat.zero_le _
  | x :: xs, used, hused, hpw => by
    rw [List.length_cons, packRec_succ, List.map_cons, List.sum_cons]
    obtain ⟨hx_xs, hxs_pw⟩ := List.pairwise_cons.mp hpw
    have hx_mem : x ∈ Finset.univ.filter (fun z : Finset (Fin a) => ∀ y ∈ used, (z ∩ y).card ≤ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hused x (List.mem_cons_self ..)⟩
    have ih : (xs.map Finset.card).sum ≤ packRec a xs.length (insert x used) := by
      apply packRec_ge_list a xs (insert x used) _ hxs_pw
      intro z hz y hy
      rcases Finset.mem_insert.mp hy with rfl | hyu
      · rw [Finset.inter_comm]
        exact hx_xs z hz
      · exact hused z (List.mem_cons_of_mem x hz) y hyu
    exact (Nat.add_le_add_left ih x.card).trans
      (Finset.le_sup (f := fun z => z.card + packRec a xs.length (insert z used)) hx_mem)

private lemma no_four_cycle {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {v₁ v₂ u₁ u₂ : Fin n}
    (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂)
    (h11 : v₁ ≠ u₁) (h12 : v₁ ≠ u₂) (h21 : v₂ ≠ u₁) (h22 : v₂ ≠ u₂)
    (e1 : G.Adj v₁ u₁) (e2 : G.Adj u₁ v₂) (e3 : G.Adj v₂ u₂) (e4 : G.Adj u₂ v₁) : False := by
  let w : G.Walk v₁ v₁ := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · simp [w]
      exact ⟨⟨⟨fun h => (h11 h).elim, hv⟩, ⟨fun h => (hv h).elim, fun h => (h12 h).elim⟩,
        ⟨fun h => (h12 h).elim, hu⟩⟩,
        ⟨⟨fun h => (h21 h.symm).elim, hu⟩, ⟨fun h => (hu h).elim, fun h => (h11 h.symm).elim⟩⟩,
        ⟨fun h => (h22 h).elim, hv.symm⟩⟩
    · simp [w, hv.symm, hu, h11.symm, h12.symm, h21.symm, h22]
  have h6 := hg v₁ w hcyc
  simp [w] at h6

theorem OMA.solution : OMA.R_mo_99770_R1.H1 := by
  classical
  dsimp only [OMA.R_mo_99770_R1.H1]
  intro n G hg hcol
  obtain ⟨c⟩ := hcol
  let A : Finset (Fin n) := Finset.univ.filter (fun v => c v = 0)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => c v = 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hA hB
    have h0 := (Finset.mem_filter.mp hA).2
    have h1 := (Finset.mem_filter.mp hB).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    have hlt := (c v).isLt
    rcases (show (c v).val = 0 ∨ (c v).val = 1 by omega) with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  have hcard_sum : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let a : ℕ := A.card
  let b : ℕ := B.card
  have hb_eq : b = n - a := by omega
  let eA : Fin a ≃ A := A.equivFin.symm
  let eB : Fin b ≃ B := B.equivFin.symm
  let N : Fin b → Finset (Fin a) := fun j =>
    Finset.univ.filter (fun i : Fin a => G.Adj (eB j).val (eA i).val)
  have hedge_card : G.edgeSet.ncard = ∑ j : Fin b, (N j).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun (p : Σ _ : Fin b, Fin a) _ => s((eB p.1).val, (eA p.2).val))
      ?_ ?_ ?_
    · rintro ⟨j, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, N, Finset.mem_filter] at hp
      exact SimpleGraph.mem_edgeFinset.mpr hp
    · rintro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨hb, ha⟩ | ⟨hba, _⟩
      · have hj : j₁ = j₂ := eB.injective (Subtype.ext hb)
        have hi : i₁ = i₂ := eA.injective (Subtype.ext ha)
        subst hj; subst hi; rfl
      · exfalso
        have h1 : c (eB j₁).val = 1 := (Finset.mem_filter.mp (eB j₁).property).2
        have h0 : c (eA i₂).val = 0 := (Finset.mem_filter.mp (eA i₂).property).2
        rw [hba, h0] at h1
        exact absurd h1 (by decide)
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      have hadj : G.Adj u v := he
      have hne : c u ≠ c v := c.valid hadj
      have hcu : c u = 0 ∨ c u = 1 := by
        have := (c u).isLt
        rcases (show (c u).val = 0 ∨ (c u).val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      have hcv : c v = 0 ∨ c v = 1 := by
        have := (c v).isLt
        rcases (show (c v).val = 0 ∨ (c v).val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hcu with hu0 | hu1 <;> rcases hcv with hv0 | hv1
      · exact (hne (hu0.trans hv0.symm)).elim
      · let i : Fin a := eA.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩⟩
        let j : Fin b := eB.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
        have hiu : (eA i).val = u := congrArg Subtype.val (eA.apply_symm_apply _)
        have hjv : (eB j).val = v := congrArg Subtype.val (eB.apply_symm_apply _)
        refine ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hjv, hiu]; exact hadj.symm⟩⟩, ?_⟩
        rw [hjv, hiu, Sym2.eq_swap]
      · let j : Fin b := eB.symm ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
        let i : Fin a := eA.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
        have hju : (eB j).val = u := congrArg Subtype.val (eB.apply_symm_apply _)
        have hiv : (eA i).val = v := congrArg Subtype.val (eA.apply_symm_apply _)
        refine ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hju, hiv]; exact hadj⟩⟩, ?_⟩
        rw [hju, hiv]
      · exact (hne (hu1.trans hv1.symm)).elim
  have hpair : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → (N j₁ ∩ N j₂).card ≤ 1 := by
    intro j₁ j₂ hjne
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    by_contra hine
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, N] at hi₁ hi₂
    have hvne : (eB j₁).val ≠ (eB j₂).val := fun h => hjne (eB.injective (Subtype.ext h))
    have hune : (eA i₁).val ≠ (eA i₂).val := fun h => hine (eA.injective (Subtype.ext h))
    have hcol_ne : ∀ (j : Fin b) (i : Fin a), (eB j).val ≠ (eA i).val := by
      intro j i h
      have h1 : c (eB j).val = 1 := (Finset.mem_filter.mp (eB j).property).2
      have h0 : c (eA i).val = 0 := (Finset.mem_filter.mp (eA i).property).2
      rw [h, h0] at h1
      exact absurd h1 (by decide)
    exact no_four_cycle hg hvne hune (hcol_ne j₁ i₁) (hcol_ne j₁ i₂)
      (hcol_ne j₂ i₁) (hcol_ne j₂ i₂) hi₁.1 hi₁.2.symm hi₂.2 hi₂.1.symm
  let L : List (Finset (Fin a)) := (List.finRange b).map N
  have hL_len : L.length = b := by simp [L]
  have hL_sum : (L.map Finset.card).sum = ∑ j : Fin b, (N j).card := by
    simp only [L, List.map_map]
    rw [← Fin.sum_univ_def]
    rfl
  have hL_pw : L.Pairwise (fun x y => (x ∩ y).card ≤ 1) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange b).imp fun {j₁ j₂} hne => hpair j₁ j₂ hne
  have hpack : ∑ j : Fin b, (N j).card ≤ packRec a (n - a) ∅ := by
    rw [← hL_sum, ← hb_eq, ← hL_len]
    exact packRec_ge_list a L ∅ (fun _ _ _ hy => (Finset.notMem_empty _ hy).elim) hL_pw
  have ha_mem : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  calc G.edgeSet.ncard = ∑ j : Fin b, (N j).card := hedge_card
    _ ≤ packRec a (n - a) ∅ := hpack
    _ ≤ (Finset.range (n + 1)).sup (fun k => packRec k (n - k) ∅) :=
        Finset.le_sup (f := fun k => packRec k (n - k) ∅) ha_mem
