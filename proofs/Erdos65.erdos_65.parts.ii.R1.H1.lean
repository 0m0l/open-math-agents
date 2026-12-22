import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1

-- Step Erdos65.erdos_65.parts.ii.R1.H1: hypothesis H1 of reduction Erdos65.erdos_65.parts.ii.R1
-- Credit: @xor2k

open SimpleGraph
open scoped Classical

private lemma completeBipartiteGraph_edgeSet_ncard (A B : Type) [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).edgeSet.ncard = Fintype.card A * Fintype.card B := by
  let f : A × B → Sym2 (A ⊕ B) := fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  have hrange : Set.range f = (completeBipartiteGraph A B).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_range, f, SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · cases x with
          | inl a =>
            cases y with
            | inl _ => simp at hy
            | inr b => exact ⟨(a, b), Or.inl ⟨rfl, rfl⟩⟩
          | inr _ => simp at hx
        · cases x with
          | inl _ => simp at hx
          | inr b =>
            cases y with
            | inl a => exact ⟨(a, b), Or.inr ⟨rfl, rfl⟩⟩
            | inr _ => simp at hy
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_prod]

private lemma filterMap_inl_length {A B : Type} (l : List (A ⊕ B)) :
    (l.filterMap (fun z => match z with | Sum.inl a => some a | Sum.inr _ => none)).length =
      (l.filter Sum.isLeft).length := by
  induction l with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [ih, List.filter_cons]

private lemma filterMap_inr_length {A B : Type} (l : List (A ⊕ B)) :
    (l.filterMap (fun z => match z with | Sum.inl _ => none | Sum.inr b => some b)).length =
      (l.filter Sum.isRight).length := by
  induction l with
  | nil => rfl
  | cons z zs ih => cases z <;> simp [ih, List.filter_cons]

private lemma walk_parity_and_counts {A B : Type} :
    ∀ {x y : A ⊕ B} (p : (completeBipartiteGraph A B).Walk x y),
      (Even p.length →
        x.isLeft = y.isLeft ∧
        (p.support.tail.filter Sum.isLeft).length = p.length / 2 ∧
        (p.support.tail.filter Sum.isRight).length = p.length / 2) ∧
      (Odd p.length →
        x.isLeft ≠ y.isLeft ∧
        (x.isLeft = true →
          (p.support.tail.filter Sum.isLeft).length = p.length / 2 ∧
          (p.support.tail.filter Sum.isRight).length = p.length / 2 + 1) ∧
        (x.isLeft = false →
          (p.support.tail.filter Sum.isLeft).length = p.length / 2 + 1 ∧
          (p.support.tail.filter Sum.isRight).length = p.length / 2))
  | x, _, .nil => by
    constructor
    · intro _
      simp
    · intro hodd
      exact absurd hodd (by simp)
  | x, y, .cons (v := z) h q => by
    have ih := walk_parity_and_counts q
    have hxz : x.isLeft ≠ z.isLeft := by
      rcases h with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
        · cases x <;> cases z <;> simp_all
    have htail : (Walk.cons h q).support.tail = z :: q.support.tail := by
      rw [Walk.support_cons, List.tail_cons]
      exact (Walk.cons_tail_support q).symm
    have hlen : (Walk.cons h q).length = q.length + 1 := rfl
    constructor
    · intro hev
      have hq_odd : Odd q.length := by
        rw [hlen] at hev
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      obtain ⟨hzy, hzL, hzR⟩ := ih.2 hq_odd
      obtain ⟨k, hk⟩ := hq_odd
      have hxy : x.isLeft = y.isLeft := by
        cases hx : x.isLeft <;> cases hz : z.isLeft <;> cases hy : y.isLeft <;> simp_all
      refine ⟨hxy, ?_, ?_⟩
      · rw [htail, List.filter_cons, hlen]
        cases hz : z.isLeft
        · have hzR' := hzR hz
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · have hzL' := hzL hz
          simp only [↓reduceIte, List.length_cons]
          omega
      · rw [htail, List.filter_cons, hlen]
        cases hz : z.isLeft
        · have hzR' := hzR hz
          have hz_right : z.isRight = true := by cases z <;> simp_all
          simp only [hz_right, ↓reduceIte, List.length_cons]
          omega
        · have hzL' := hzL hz
          have hz_right : z.isRight = false := by cases z <;> simp_all
          simp only [hz_right, Bool.false_eq_true, ↓reduceIte]
          omega
    · intro hodd
      have hq_even : Even q.length := by
        rw [hlen] at hodd
        exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hzy, hqL, hqR⟩ := ih.1 hq_even
      obtain ⟨k, hk⟩ := hq_even
      have hxy : x.isLeft ≠ y.isLeft := by rw [← hzy]; exact hxz
      refine ⟨hxy, ?_, ?_⟩
      · intro hxL
        have hzL : z.isLeft = false := by cases hz : z.isLeft <;> simp_all
        have hzR : z.isRight = true := by cases z <;> simp_all
        rw [htail, hlen, List.filter_cons, List.filter_cons]
        simp only [hzL, hzR, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · intro hxL
        have hzL : z.isLeft = true := by cases hz : z.isLeft <;> simp_all
        have hzR : z.isRight = false := by cases z <;> simp_all
        rw [htail, hlen, List.filter_cons, List.filter_cons]
        simp only [hzL, hzR, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

private lemma completeBipartiteGraph_cycleLengths_subset (A B : Type) [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).cycleLengths ⊆
      (((Finset.Icc 2 (min (Fintype.card A) (Fintype.card B))).image (2 * ·) : Finset ℕ) : Set ℕ) := by
  rintro m ⟨u, w, hw, rfl⟩
  have hev : Even w.length := by
    by_contra hnot
    have hodd : Odd w.length := Nat.not_even_iff_odd.mp hnot
    exact (walk_parity_and_counts w).2 hodd |>.1 rfl
  obtain ⟨_, hLlen, hRlen⟩ := (walk_parity_and_counts w).1 hev
  have h3 : 3 ≤ w.length := hw.three_le_length
  set j := w.length / 2
  have h2j : 2 * j = w.length := by
    obtain ⟨t, ht⟩ := hev
    omega
  have hj2 : 2 ≤ j := by omega
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hjA : j ≤ Fintype.card A := by
    let lA : List A := w.support.tail.filterMap (fun z => match z with | Sum.inl a => some a | Sum.inr _ => none)
    have hlA_len : lA.length = (w.support.tail.filter Sum.isLeft).length :=
      filterMap_inl_length w.support.tail
    have hlA_nodup : lA.Nodup := by
      refine List.Nodup.filterMap ?_ hnodup
      intro z₁ z₂ a h1 h2
      cases z₁ <;> cases z₂ <;> simp_all
    have hle := hlA_nodup.length_le_card
    omega
  have hjB : j ≤ Fintype.card B := by
    let lB : List B := w.support.tail.filterMap (fun z => match z with | Sum.inl _ => none | Sum.inr b => some b)
    have hlB_len : lB.length = (w.support.tail.filter Sum.isRight).length :=
      filterMap_inr_length w.support.tail
    have hlB_nodup : lB.Nodup := by
      refine List.Nodup.filterMap ?_ hnodup
      intro z₁ z₂ b h1 h2
      cases z₁ <;> cases z₂ <;> simp_all
    have hle := hlB_nodup.length_le_card
    omega
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨j, Finset.mem_Icc.mpr ⟨hj2, le_min hjA hjB⟩, h2j⟩

private lemma iso_cycleLengths {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.cycleLengths = H.cycleLengths := by
  ext m
  constructor
  · rintro ⟨a, w, hw, rfl⟩
    refine ⟨φ a, w.map φ.toHom, ?_, Walk.length_map _ _⟩
    exact hw.map φ.injective
  · rintro ⟨b, w, hw, rfl⟩
    refine ⟨φ.symm b, w.map φ.symm.toHom, ?_, Walk.length_map _ _⟩
    exact hw.map φ.symm.injective

private lemma iso_edgeSet_ncard {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map φ '' G.edgeSet = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact φ.map_rel_iff.mpr he'
          · exact (φ.map_rel_iff.mpr he').symm
      · intro hxy
        refine ⟨s(φ.symm x, φ.symm y), φ.symm.map_rel_iff.mpr hxy, ?_⟩
        simp
  rw [← himg]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)).symm

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1.H1 := by
  intro h k hk n V _ G hn hV hGedges A B _ _ hAB hKedges
  have hKcard : (completeBipartiteGraph A B).edgeSet.ncard = Fintype.card A * Fintype.card B :=
    completeBipartiteGraph_edgeSet_ncard A B
  have hAB_sum : Fintype.card A + Fintype.card B = n := by
    simpa [Fintype.card_sum] using hAB
  have hprod_pos : 0 < Fintype.card A * Fintype.card B := by
    have hR : (0 : ℝ) < (Fintype.card A * Fintype.card B : ℕ) := by
      rw [← hKcard, hKedges]
      positivity
    exact_mod_cast hR
  have ha_pos : 0 < Fintype.card A := Nat.pos_of_mul_pos_right hprod_pos
  have hb_pos : 0 < Fintype.card B := Nat.pos_of_mul_pos_left hprod_pos
  have hGcard : G.edgeSet.ncard = Fintype.card A * Fintype.card B := by
    have hR : (G.edgeSet.ncard : ℝ) = ((Fintype.card A * Fintype.card B : ℕ) : ℝ) := by
      rw [← hKcard, hGedges, hKedges]
    exact_mod_cast hR
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hV
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G'] }
  have hG'card : G'.edgeSet.ncard = Fintype.card A * Fintype.card B := by
    rw [← iso_edgeSet_ncard φ, hGcard]
  have hG'cyc : G'.cycleLengths = G.cycleLengths := (iso_cycleLengths φ).symm
  have hmain := h n (Fintype.card A) (Fintype.card B) G' hn ha_pos hb_pos hAB_sum hG'card
  rw [hG'cyc] at hmain
  set S : Finset ℕ := (Finset.Icc 2 (min (Fintype.card A) (Fintype.card B))).image (2 * ·)
  have hsub : (completeBipartiteGraph A B).cycleLengths ⊆ (S : Set ℕ) :=
    completeBipartiteGraph_cycleLengths_subset A B
  have hfin : (completeBipartiteGraph A B).cycleLengths.Finite := S.finite_toSet.subset hsub
  have hKsum_le : (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / (c : ℝ)) ≤
      ∑ j ∈ Finset.Icc 2 (min (Fintype.card A) (Fintype.card B)), (1 : ℝ) / (2 * (j : ℝ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hfin_sub : hfin.toFinset ⊆ S := by
      intro x hx
      exact Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hx))
    have h1 : ∑ c ∈ hfin.toFinset, (1 : ℝ) / (c : ℝ) ≤ ∑ c ∈ S, (1 : ℝ) / (c : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hfin_sub fun _ _ _ => by positivity
    have h2 : ∑ c ∈ S, (1 : ℝ) / (c : ℝ) =
        ∑ j ∈ Finset.Icc 2 (min (Fintype.card A) (Fintype.card B)), (1 : ℝ) / (2 * (j : ℝ)) := by
      rw [Finset.sum_image (by intro x _ y _ hxy; dsimp only at hxy; omega)]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rfl
    exact h1.trans (le_of_eq h2)
  exact hKsum_le.trans hmain
