import FormalConjectures.ErdosProblems.«629»

/-! Proof that n(2) = 6 for bipartite list coloring. -/

open SimpleGraph Finset

private lemma mono_choosable {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (hk : G.IsKChoosable k) : G.IsKChoosable l := by
  intro L hL
  choose M hMs hMc using fun v => exists_subset_card_eq (hkl.trans_eq (hL v).symm)
  obtain ⟨C, hC⟩ := hk M hMc
  exact ⟨C, fun v => hMs v (hC v)⟩

private lemma color_pal {V : Type*} (G : SimpleGraph V) (A : Finset V) (L : V → Finset ℕ)
    (P : Finset ℕ) (f : V → ℕ) (hX : ∀ {v w}, G.Adj v w → (v ∈ A ↔ w ∉ A))
    (hfL : ∀ v ∈ A, f v ∈ L v) (hfP : ∀ v ∈ A, f v ∈ P) (hR : ∀ v ∉ A, ¬ L v ⊆ P) :
    ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
  classical
  choose r hrL hrP using fun v (hv : v ∉ A) => not_subset.1 (hR v hv)
  refine ⟨Coloring.mk (fun v => if h : v ∈ A then f v else r v h) fun {v w} ha he => ?_,
    fun v => by by_cases h : v ∈ A <;> simp [Coloring.mk, h, hfL, hrL]⟩
  by_cases hv : v ∈ A
  · have hw := (hX ha).1 hv
    simp only [hv, ↓reduceDIte, hw] at he
    exact hrP w hw (he ▸ hfP v hv)
  · have hw : w ∈ A := Classical.byContradiction fun h => hv ((hX ha).2 h)
    simp only [hv, ↓reduceDIte, hw] at he
    exact hrP v hv (he.symm ▸ hfP w hw)

private lemma small_bip (m : ℕ) (hm : m ≤ 5) (G : SimpleGraph (Fin m)) (hG : G.Colorable 2) :
    G.IsKChoosable 2 := by
  classical
  obtain ⟨C0⟩ := hG
  let A0 : Finset (Fin m) := univ.filter fun v => C0 v = 0
  have hX0 {v w} (h : G.Adj v w) : v ∈ A0 ↔ w ∉ A0 := by
    have : ∀ x y : Fin 2, x ≠ y → (x = 0 ↔ y ≠ 0) := by decide
    simpa [A0] using this (C0 v) (C0 w) (C0.valid h)
  suffices ∀ A : Finset (Fin m), A.card ≤ 2 → (∀ {v w}, G.Adj v w → (v ∈ A ↔ w ∉ A)) →
      G.IsKChoosable 2 by
    by_cases hA : A0.card ≤ 2
    · exact this A0 hA hX0
    · exact this (univ \ A0) (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
        fun h => by simpa using not_congr (hX0 h)
  intro A hA hX L hL
  by_cases h1 : A.card ≤ 1 ∨ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (L a ∩ L b).Nonempty
  · have hstep : ∃ f : Fin m → ℕ, (∀ v ∈ A, f v ∈ L v) ∧ (A.image f).card ≤ 1 := by
      rcases h1 with hs | ⟨a, ha, b, hb, hab, c, hc⟩
      · choose f hf using fun v => card_pos.1 (by rw [hL]; decide)
        exact ⟨f, fun v _ => hf v, card_image_le.trans hs⟩
      · obtain ⟨hca, hcb⟩ := mem_inter.1 hc
        have hAb : A = {a, b} := (eq_of_subset_of_card_le
          (insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hb⟩)
          (by rw [card_pair hab]; exact hA)).symm
        refine ⟨fun _ => c, fun v hv => ?_, ?_⟩
        · rw [hAb] at hv; rcases mem_insert.1 hv with rfl | hv; exacts [hca, (mem_singleton.1 hv) ▸ hcb]
        · exact (card_le_card (image_subset_iff.2 fun _ _ => mem_singleton_self c)).trans (by simp)
    obtain ⟨f, hfL, hP⟩ := hstep
    exact color_pal G A L (A.image f) f hX hfL (fun _ hv => mem_image_of_mem f hv)
      fun v _ hs => by have := (card_le_card hs).trans hP; rw [hL v] at this; omega
  · push Not at h1
    have hA2 : A.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hA2
    have hD : Disjoint (L a) (L b) := disjoint_iff_inter_eq_empty.2
      (h1.2 a (mem_insert_self _ _) b (mem_insert_of_mem (mem_singleton_self _)) hab)
    let R := univ \ ({a, b} : Finset (Fin m))
    have hR : R.card ≤ 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]; omega
    have hgood : ∃ ab ∈ L a ×ˢ L b, ∀ v ∈ R, L v ≠ ({ab.1, ab.2} : Finset ℕ) := by
      by_contra! h
      choose g hgR hgEq using h
      have hinj : Function.Injective (fun ab : ↥(L a ×ˢ L b) => (⟨g ab.1 ab.2, hgR ab.1 ab.2⟩ : ↥R)) := by
        intro x y hxy
        have hgx : g x.1 x.2 = g y.1 y.2 := congrArg Subtype.val hxy
        have hEq : ({x.1.1, x.1.2} : Finset ℕ) = {y.1.1, y.1.2} := by
          rw [← hgEq x.1 x.2, ← hgEq y.1 y.2, hgx]
        obtain ⟨hx1, hx2⟩ := mem_product.1 x.2
        obtain ⟨hy1, hy2⟩ := mem_product.1 y.2
        have hdl := disjoint_left.1 hD
        have h1 : x.1.1 ∈ ({y.1.1, y.1.2} : Finset ℕ) := hEq ▸ mem_insert_self _ _
        have h2 : x.1.2 ∈ ({y.1.1, y.1.2} : Finset ℕ) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at h1 h2
        exact Subtype.ext (Prod.ext
          (h1.resolve_right fun e => hdl hx1 (e ▸ hy2))
          (h2.resolve_left fun e => hdl (e ▸ hy1) hx2))
      have hle := Fintype.card_le_of_injective _ hinj
      simp [Fintype.card_coe, hL a, hL b] at hle; omega
    obtain ⟨⟨x, y⟩, hxy, hgood⟩ := hgood
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    refine color_pal G {a, b} L {x, y} (fun v => if v = a then x else y) hX ?_ ?_ ?_
    · intro v hv; rcases mem_insert.1 hv with rfl | hv
      · simpa using hx
      · simpa [mem_singleton.1 hv, hab.symm] using hy
    · intro v _; by_cases h : v = a <;> simp [h]
    · intro v hv hs
      exact hgood v (mem_sdiff.2 ⟨mem_univ _, hv⟩)
        (eq_of_subset_of_card_le hs ((card_le_two).trans_eq (hL v).symm))

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.n_two := by
  let side (v : Fin 6) : Fin 2 := if v.val < 2 then 0 else 1
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun v w => side v ≠ side w
      symm := ⟨fun _ _ => Ne.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hBip : G.Colorable 2 := ⟨Coloring.mk side fun h => h⟩
  let L : Fin 6 → Finset ℕ := ![{0, 1}, {2, 3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]
  have hnot : ¬ G.IsKChoosable 2 := fun h => by
    obtain ⟨C, hC⟩ := h L fun v => by fin_cases v <;> decide
    have forbid (v : Fin 6) (hv : 2 ≤ v.val) (hLv : L v = {C 0, C 1}) : False := by
      have ha (u : Fin 6) (hu : u.val < 2) : G.Adj u v := by
        change (if u.val < 2 then (0 : Fin 2) else 1) ≠ (if v.val < 2 then 0 else 1)
        rw [if_pos hu, if_neg (by omega)]; decide
      have hc := hC v; rw [hLv, mem_insert, mem_singleton] at hc
      exact hc.elim (fun e => C.valid (ha 0 (by decide)) e.symm)
        fun e => C.valid (ha 1 (by decide)) e.symm
    have h0 : C 0 = 0 ∨ C 0 = 1 := by simpa [L] using hC 0
    have h1 : C 1 = 2 ∨ C 1 = 3 := by simpa [L] using hC 1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact forbid 2 (by decide) (by rw [h0, h1]; rfl)
    · exact forbid 3 (by decide) (by rw [h0, h1]; rfl)
    · exact forbid 4 (by decide) (by rw [h0, h1]; rfl)
    · exact forbid 5 (by decide) (by rw [h0, h1]; rfl)
  have hs : {k : ℕ | G.IsKChoosable k}.Nonempty := ⟨6, fun M hM => by
    obtain ⟨c, hi, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).1 fun S => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · exact ((card_le_univ S).trans_eq (by simp [hM v])).trans
          (card_le_card fun _ h => mem_biUnion.2 ⟨v, hv, h⟩)
    exact ⟨Coloring.mk c fun h => hi.ne h.ne, hm⟩⟩
  have hList : 2 < G.listChromaticNumber := by
    by_contra! hle; exact hnot (mono_choosable hle (Nat.sInf_mem hs))
  refine le_antisymm (Erdos629.n_le G hBip hList) (by
    by_contra! hsm
    obtain ⟨H, hHb, hHl⟩ : ∃ H : SimpleGraph (Fin (Erdos629.n 2)),
        H.Colorable 2 ∧ 2 < H.listChromaticNumber := Nat.sInf_mem (⟨6, G, hBip, hList⟩ :
      {m | ∃ H : SimpleGraph (Fin m), H.Colorable 2 ∧ 2 < H.listChromaticNumber}.Nonempty)
    have : H.listChromaticNumber ≤ 2 := Nat.sInf_le (small_bip _ (Nat.le_of_lt_succ hsm) H hHb)
    omega)
