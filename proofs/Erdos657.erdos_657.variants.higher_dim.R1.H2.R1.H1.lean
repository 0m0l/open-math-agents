import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1

/-!
# Two large families of edges with disjoint directions
(`Erdos657.erdos_657.variants.higher_dim.R1.H2.R1.H1`)

`same` is an equivalence (`DirectionGeometry.displacement_equivalence` from the reduction by
@William7743). If one class `C` has `n ≤ 3u|C|`, take `L = C` and `R` its complement: the
hypothesis at a point of `C` gives `n ≤ u|R|`. Otherwise every class has `3u|C| < n`. Among the
sets `T ⊆ F` whose saturation `L_T` (the union of the classes of `T`) has `n ≤ 3u|L_T|`, pick one
of least size. Removing a point of `T` loses at most one class, so `3u|L_T| < 2n`, while
`3u|F| ≥ 3n`; hence the complement `R` of `L_T` has `n < 3u|R|`.
-/

open Finset

namespace OMA.Erdos657HigherDimR1H2R1H1

theorem cut {E : Type*} [DecidableEq E] (F : Finset E) (same : E → E → Prop)
    [DecidableRel same] (hs : Equivalence same) (n u : ℕ) (hF : F.Nonempty) (hn : 0 < n)
    (h : ∀ x ∈ F, n ≤ u * (F.filter (fun y => ¬ same x y)).card) :
    ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
      n ≤ (3 * u) * L.card ∧ n ≤ (3 * u) * R.card := by
  obtain ⟨x0, hx0⟩ := hF
  have hnF : n ≤ u * F.card :=
    (h x0 hx0).trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
  by_cases hA : ∃ x ∈ F, n ≤ 3 * u * (F.filter (fun y => same x y)).card
  · obtain ⟨x1, hx1, hc⟩ := hA
    refine ⟨F.filter (fun y => same x1 y), filter_subset _ _,
      F.filter (fun y => ¬ same x1 y), filter_subset _ _, ?_, hc, ?_⟩
    · intro x hx y hy hxy
      exact (mem_filter.mp hy).2 (hs.trans (mem_filter.mp hx).2 hxy)
    · have h1 := h x1 hx1
      calc n ≤ u * (F.filter (fun y => ¬ same x1 y)).card := h1
        _ ≤ 3 * u * (F.filter (fun y => ¬ same x1 y)).card := by
          apply Nat.mul_le_mul_right; omega
  · push Not at hA
    let Ls : Finset E → Finset E := fun T => F.filter (fun x => ∃ t ∈ T, same t x)
    have hLsF : Ls F = F := by
      apply filter_true_of_mem
      intro x hx
      exact ⟨x, hx, hs.refl x⟩
    have hgood : F ∈ F.powerset.filter (fun T => n ≤ 3 * u * (Ls T).card) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩
      rw [hLsF]
      calc n ≤ u * F.card := hnF
        _ ≤ 3 * u * F.card := by apply Nat.mul_le_mul_right; omega
    obtain ⟨T, hT, hmin⟩ :=
      exists_min_image (F.powerset.filter (fun T => n ≤ 3 * u * (Ls T).card)) card ⟨F, hgood⟩
    obtain ⟨hTF', hTn⟩ := mem_filter.mp hT
    have hTF : T ⊆ F := mem_powerset.mp hTF'
    have hTne : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with h0 | h0
      · exfalso
        have hL0 : Ls T = ∅ := by
          rw [h0]
          apply filter_false_of_mem
          intro x _
          simp
        rw [hL0, card_empty, mul_zero] at hTn
        omega
      · exact h0
    obtain ⟨t, ht⟩ := hTne
    have hlt : 3 * u * (Ls (T.erase t)).card < n := by
      by_contra hle
      push Not at hle
      have h1 := hmin (T.erase t)
        (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hTF), hle⟩)
      have h2 := card_erase_lt_of_mem ht
      omega
    have hsub : Ls T ⊆ Ls (T.erase t) ∪ F.filter (fun y => same t y) := by
      intro x hx
      obtain ⟨hxF, t', ht', hsame⟩ := mem_filter.mp hx
      by_cases htt : t' = t
      · subst htt
        exact mem_union_right _ (mem_filter.mpr ⟨hxF, hsame⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hxF, t', mem_erase.mpr ⟨htt, ht'⟩, hsame⟩)
    have hcard : (Ls T).card ≤ (Ls (T.erase t)).card + (F.filter (fun y => same t y)).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hclass := hA t (hTF ht)
    refine ⟨Ls T, filter_subset _ _, F.filter (fun x => ¬ ∃ t ∈ T, same t x),
      filter_subset _ _, ?_, hTn, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨_, t', ht', h1⟩ := mem_filter.mp hx
      exact (mem_filter.mp hy).2 ⟨t', ht', hs.trans h1 hxy⟩
    · have hsum := card_filter_add_card_filter_not (s := F) (fun x => ∃ t ∈ T, same t x)
      set a := (Ls T).card with ha
      set a' := (Ls (T.erase t)).card
      set c := (F.filter (fun y => same t y)).card
      set b := (F.filter (fun x => ¬ ∃ t ∈ T, same t x)).card
      have e1 : 3 * u * a + 3 * u * b = 3 * (u * F.card) := by
        rw [← hsum]; ring
      have e2 : 3 * u * a ≤ 3 * u * a' + 3 * u * c := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hcard
      omega

end OMA.Erdos657HigherDimR1H2R1H1

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.H1 := by
  intro k F n u same hF hn h
  classical
  exact OMA.Erdos657HigherDimR1H2R1H1.cut F same
    (DirectionGeometry.displacement_equivalence k) n u hF hn h
