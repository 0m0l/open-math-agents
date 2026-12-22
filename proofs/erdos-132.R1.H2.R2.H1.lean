import OMAReductions.R_erdos_132_R1_H2_R2

-- Step erdos-132.R1.H2.R2.H1: hypothesis H1 of reduction erdos-132.R1.H2.R2
-- Credit: @Pampasgras
-- Route: T is the set of the L largest distances of A. In each collinear sample
-- (cut down to B) the two ends are peeled off L times; outside those at most
-- 2*L points per sample, a point sees from any q at least L distinct larger
-- distances, so its distance to q is not in T. A circle meets a collinear
-- sample at most twice, which bounds the pairs with an endpoint in the core.

namespace Erdos132CoreCount

open Finset
open scoped Classical

/-- A circle meets a collinear sample in at most two points. -/
lemma circle_line_card_le_two {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    (S.filter (fun y => dist x y = d)).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  obtain ⟨haS, had⟩ := mem_filter.mp ha
  obtain ⟨hbS, hbd⟩ := mem_filter.mp hb
  obtain ⟨hcS, hcd⟩ := mem_filter.mp hc
  rw [dist_comm] at had hbd hcd
  have hcol : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine hS.subset ?_
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact mem_coe.mpr haS
    · exact mem_coe.mpr hbS
    · exact mem_coe.mpr hcS
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hs : Sbtw ℝ a b c := ⟨h, hab.symm, hbc⟩
    have hlt := hs.dist_lt_max_dist x
    rw [had, hbd, hcd, max_self] at hlt
    exact lt_irrefl _ hlt
  · have hs : Sbtw ℝ b c a := ⟨h, hbc.symm, hac.symm⟩
    have hlt := hs.dist_lt_max_dist x
    rw [had, hbd, hcd, max_self] at hlt
    exact lt_irrefl _ hlt
  · have hs : Sbtw ℝ c a b := ⟨h, hac, hab⟩
    have hlt := hs.dist_lt_max_dist x
    rw [had, hbd, hcd, max_self] at hlt
    exact lt_irrefl _ hlt

/-- The two ends of a collinear sample: every other point of the sample is
strictly closer to any given point than one of the two ends. -/
lemma two_ends {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)), E ⊆ S ∧ E.card ≤ 2 ∧
      ∀ x ∈ S, x ∉ E → ∀ y : EuclideanSpace ℝ (Fin 2), ∃ x' ∈ E, dist x y < dist x' y := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    (S ×ˢ S).exists_max_image (fun p => dist p.1 p.2) (hne.product hne)
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have hmax' : ∀ u ∈ S, ∀ w ∈ S, dist u w ≤ dist a b :=
    fun u hu w hw => hmax (u, w) (mem_product.mpr ⟨hu, hw⟩)
  refine ⟨{a, b}, ?_, card_le_two, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ha
    · exact (mem_singleton.mp hz) ▸ hb
  intro x hx hxE y
  have hxa : x ≠ a := fun h => hxE (by simp [h])
  have hxb : x ≠ b := fun h => hxE (by simp [h])
  have hcol : Collinear ℝ ({a, x, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine hS.subset ?_
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact mem_coe.mpr ha
    · exact mem_coe.mpr hx
    · exact mem_coe.mpr hb
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hs : Sbtw ℝ a x b := ⟨h, hxa, hxb⟩
    rcases lt_max_iff.mp (hs.dist_lt_max_dist y) with h1 | h1
    · exact ⟨a, by simp, h1⟩
    · exact ⟨b, by simp, h1⟩
  · exfalso
    have h1 := h.dist_add_dist
    have h2 := hmax' x hx a ha
    have h3 : 0 < dist x b := dist_pos.mpr hxb
    rw [dist_comm b a] at h1
    linarith
  · exfalso
    have h1 := h.dist_add_dist
    have h2 := hmax' b hb x hx
    have h3 : 0 < dist a x := dist_pos.mpr (Ne.symm hxa)
    rw [dist_comm b a] at h1
    linarith

/-- Peeling the two ends `L` times: outside a set of at most `2 * L` points,
every point of a collinear sample sees, from any `y`, at least `L` distinct
larger distances to points of the sample. -/
lemma deep_points (L : ℕ) : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃ E : Finset (EuclideanSpace ℝ (Fin 2)), E ⊆ S ∧ E.card ≤ 2 * L ∧
      ∀ x ∈ S, x ∉ E → ∀ y : EuclideanSpace ℝ (Fin 2),
        L ≤ ((S.filter (fun z => dist x y < dist z y)).image (fun z => dist z y)).card := by
  induction L with
  | zero =>
    intro S _
    exact ⟨∅, empty_subset _, by simp, fun _ _ _ _ => Nat.zero_le _⟩
  | succ L ih =>
    intro S hS
    obtain ⟨E, hES, hEc, hE⟩ := ih S hS
    have hcol : Collinear ℝ ((S \ E : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      refine hS.subset ?_
      intro z hz
      exact mem_coe.mpr (mem_sdiff.mp (mem_coe.mp hz)).1
    obtain ⟨F, hFS, hFc, hF⟩ := two_ends hcol
    refine ⟨E ∪ F, union_subset hES (hFS.trans sdiff_subset), ?_, ?_⟩
    · have := card_union_le E F
      omega
    intro x hx hxEF y
    have hxE : x ∉ E := fun h => hxEF (mem_union_left _ h)
    have hxF : x ∉ F := fun h => hxEF (mem_union_right _ h)
    obtain ⟨x', hx'F, hlt⟩ := hF x (mem_sdiff.mpr ⟨hx, hxE⟩) hxF y
    obtain ⟨hx'S, hx'E⟩ := mem_sdiff.mp (hFS hx'F)
    have h1 := hE x' hx'S hx'E y
    have hsub : insert (dist x' y)
        ((S.filter (fun z => dist x' y < dist z y)).image (fun z => dist z y)) ⊆
        (S.filter (fun z => dist x y < dist z y)).image (fun z => dist z y) := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact mem_image.mpr ⟨x', mem_filter.mpr ⟨hx'S, hlt⟩, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzS, hzd⟩ := mem_filter.mp hz
        exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hzS, hlt.trans hzd⟩, rfl⟩
    have hnot : dist x' y ∉
        (S.filter (fun z => dist x' y < dist z y)).image (fun z => dist z y) := by
      intro hr
      obtain ⟨z, hz, hzeq⟩ := mem_image.mp hr
      exact (ne_of_gt (mem_filter.mp hz).2) hzeq
    have h2 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h2
    omega

/-- The `L` largest elements of a finite set of reals: each of them has fewer
than `L` elements of the set above it. -/
lemma top_set (D : Finset ℝ) : ∀ L ≤ D.card, ∃ T : Finset ℝ, T ⊆ D ∧ T.card = L ∧
    ∀ d ∈ T, (D.filter (fun r => d < r)).card < L := by
  have key : ∀ L ≤ D.card, ∃ T : Finset ℝ, T ⊆ D ∧ T.card = L ∧
      ∀ d ∈ T, ∀ r ∈ D, d < r → r ∈ T := by
    intro L
    induction L with
    | zero =>
      intro _
      exact ⟨∅, empty_subset _, rfl, by simp⟩
    | succ L ih =>
      intro hL
      obtain ⟨T, hTD, hTc, hT⟩ := ih (by omega)
      have hne : (D \ T).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hTD]
        omega
      have hm := mem_sdiff.mp (max'_mem _ hne)
      refine ⟨insert ((D \ T).max' hne) T, insert_subset hm.1 hTD, ?_, ?_⟩
      · rw [card_insert_of_notMem hm.2, hTc]
      · intro d hd r hr hlt
        rcases mem_insert.mp hd with rfl | hd
        · by_contra hrT
          have hrT' : r ∉ T := fun h => hrT (mem_insert_of_mem h)
          exact absurd (le_max' _ r (mem_sdiff.mpr ⟨hr, hrT'⟩)) (not_le.mpr hlt)
        · exact mem_insert_of_mem (hT d hd r hr hlt)
  intro L hL
  obtain ⟨T, hTD, hTc, hT⟩ := key L hL
  refine ⟨T, hTD, hTc, fun d hd => ?_⟩
  have hsub : D.filter (fun r => d < r) ⊆ T.erase d := by
    intro r hr
    obtain ⟨hrD, hdr⟩ := mem_filter.mp hr
    exact mem_erase.mpr ⟨ne_of_gt hdr, hT d hd r hrD hdr⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hd] at h1
  have h2 : 0 < T.card := card_pos.mpr ⟨d, hd⟩
  omega

/-- Ordered pairs at distance `d` from `U` into a set covered by `C` collinear
samples: each point of `U` has at most two partners on each sample. -/
lemma pairs_card_le {U V : Finset (EuclideanSpace ℝ (Fin 2))}
    {C : Finset (Finset (EuclideanSpace ℝ (Fin 2)))} (hcov : V ⊆ C.biUnion id)
    (hcol : ∀ l ∈ C, Collinear ℝ (l : Set (EuclideanSpace ℝ (Fin 2)))) (d : ℝ) :
    ((U ×ˢ V).filter (fun p => dist p.1 p.2 = d)).card ≤ U.card * (2 * C.card) := by
  have hfib : ∀ u : EuclideanSpace ℝ (Fin 2),
      (V.filter (fun y => dist u y = d)).card ≤ 2 * C.card := by
    intro u
    have hsub : V.filter (fun y => dist u y = d) ⊆
        C.biUnion (fun l => l.filter (fun y => dist u y = d)) := by
      intro y hy
      obtain ⟨hyV, hyd⟩ := mem_filter.mp hy
      obtain ⟨l, hl, hyl⟩ := mem_biUnion.mp (hcov hyV)
      exact mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨hyl, hyd⟩⟩
    calc (V.filter (fun y => dist u y = d)).card
        ≤ (C.biUnion (fun l => l.filter (fun y => dist u y = d))).card := card_le_card hsub
      _ ≤ ∑ l ∈ C, (l.filter (fun y => dist u y = d)).card := card_biUnion_le
      _ ≤ ∑ _l ∈ C, 2 := sum_le_sum (fun l hl => circle_line_card_le_two (hcol l hl) u d)
      _ = 2 * C.card := by simp [mul_comm]
  have hsub : (U ×ˢ V).filter (fun p => dist p.1 p.2 = d) ⊆
      U.biUnion (fun u => (V.filter (fun y => dist u y = d)).image (fun y => (u, y))) := by
    intro p hp
    obtain ⟨hpUV, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpU, hpV⟩ := mem_product.mp hpUV
    exact mem_biUnion.mpr ⟨p.1, hpU, mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hpV, hpd⟩, rfl⟩⟩
  calc ((U ×ˢ V).filter (fun p => dist p.1 p.2 = d)).card
      ≤ (U.biUnion (fun u => (V.filter (fun y => dist u y = d)).image (fun y => (u, y)))).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ U, ((V.filter (fun y => dist u y = d)).image (fun y => (u, y))).card :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ U, (2 * C.card) := sum_le_sum (fun u _ => card_image_le.trans (hfib u))
    _ = U.card * (2 * C.card) := by simp

end Erdos132CoreCount

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_erdos_132_R1_H2_R2.H1 := by
  intro A B C hBA _hC hcov hcol L hL
  obtain ⟨T, hTD, hTc, hT⟩ :=
    Erdos132CoreCount.top_set (A.offDiag.image (fun p => dist p.1 p.2)) L hL
  refine ⟨T, hTD, hTc, fun d hd => ?_⟩
  have hdeep : ∀ l ∈ C, ∃ E : Finset (EuclideanSpace ℝ (Fin 2)), E ⊆ l ∩ B ∧ E.card ≤ 2 * L ∧
      ∀ x ∈ l ∩ B, x ∉ E → ∀ y : EuclideanSpace ℝ (Fin 2),
        L ≤ (((l ∩ B).filter (fun z => dist x y < dist z y)).image (fun z => dist z y)).card := by
    intro l hl
    refine Erdos132CoreCount.deep_points L (l ∩ B) ((hcol l hl).subset ?_)
    intro z hz
    exact mem_coe.mpr (mem_inter.mp (mem_coe.mp hz)).1
  choose! EL hELsub hELc hELdeep using hdeep
  have hEc : (C.biUnion EL).card ≤ C.card * (2 * L) :=
    card_biUnion_le.trans ((sum_le_sum hELc).trans (by simp))
  have hclaim : ∀ p ∈ B, ∀ q ∈ A, dist p q = d → p ∈ C.biUnion EL := by
    intro p hpB q hqA hpd
    obtain ⟨l, hl, hpl⟩ := mem_biUnion.mp (hcov hpB)
    by_contra hpE
    have hpEl : p ∉ EL l := fun h => hpE (mem_biUnion.mpr ⟨l, hl, h⟩)
    have h1 := hELdeep l hl p (mem_inter.mpr ⟨hpl, hpB⟩) hpEl q
    have hsub : ((l ∩ B).filter (fun z => dist p q < dist z q)).image (fun z => dist z q) ⊆
        (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r) := by
      intro r hr
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
      obtain ⟨hzl, hzd⟩ := mem_filter.mp hz
      have hzA : z ∈ A := hBA (mem_inter.mp hzl).2
      have hzq : z ≠ q := by
        intro h
        rw [h, dist_self] at hzd
        exact absurd hzd (not_lt.mpr dist_nonneg)
      exact mem_filter.mpr
        ⟨mem_image.mpr ⟨(z, q), mem_offDiag.mpr ⟨hzA, hqA, hzq⟩, rfl⟩, hpd ▸ hzd⟩
    have h2 := card_le_card hsub
    have h3 := hT d hd
    omega
  have hcover : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      (((C.biUnion EL) ×ˢ B).filter (fun p => dist p.1 p.2 = d) ∪
        (((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).image Prod.swap) ∪
      ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)) ∪
        (A \ B).offDiag.filter (fun p => dist p.1 p.2 = d)) := by
    intro p hp
    obtain ⟨hpo, hpd⟩ := mem_filter.mp hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpo
    by_cases hb1 : p.1 ∈ B
    · by_cases hb2 : p.2 ∈ B
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hclaim p.1 hb1 p.2 h2 hpd, hb2⟩, hpd⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨h2, hb2⟩, hb1⟩,
            by rw [dist_comm]; exact hpd⟩, rfl⟩))
    · by_cases hb2 : p.2 ∈ B
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨h1, hb1⟩, hb2⟩, hpd⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_sdiff.mpr ⟨h1, hb1⟩, mem_sdiff.mpr ⟨h2, hb2⟩, hne⟩, hpd⟩))
  have b1 : (((C.biUnion EL) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card ≤
      4 * L * C.card ^ 2 :=
    calc (((C.biUnion EL) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).card
        ≤ (C.biUnion EL).card * (2 * C.card) :=
          Erdos132CoreCount.pairs_card_le hcov hcol d
      _ ≤ (C.card * (2 * L)) * (2 * C.card) := Nat.mul_le_mul_right _ hEc
      _ = 4 * L * C.card ^ 2 := by ring
  have b2 : ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d))).card ≤
      2 * C.card * (A \ B).card :=
    calc ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d))).card
        ≤ (A \ B).card * (2 * C.card) := Erdos132CoreCount.pairs_card_le hcov hcol d
      _ = 2 * C.card * (A \ B).card := by ring
  have b3 : ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).image Prod.swap).card ≤
      2 * C.card * (A \ B).card := card_image_le.trans b2
  have c0 := card_le_card hcover
  have c1 := card_union_le
    (((C.biUnion EL) ×ˢ B).filter (fun p => dist p.1 p.2 = d) ∪
        (((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).image Prod.swap)
    ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)) ∪
        (A \ B).offDiag.filter (fun p => dist p.1 p.2 = d))
  have c2 := card_union_le
    (((C.biUnion EL) ×ˢ B).filter (fun p => dist p.1 p.2 = d))
    ((((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d)).image Prod.swap)
  have c3 := card_union_le
    (((A \ B) ×ˢ B).filter (fun p => dist p.1 p.2 = d))
    ((A \ B).offDiag.filter (fun p => dist p.1 p.2 = d))
  have e : 4 * C.card * (A \ B).card =
      2 * C.card * (A \ B).card + 2 * C.card * (A \ B).card := by ring
  rw [e]
  linarith
