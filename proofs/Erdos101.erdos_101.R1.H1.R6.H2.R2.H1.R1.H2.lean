import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1

-- Credit: @zy32tang
/- Under a change of homogeneous coordinates the points at infinity are collinear.
   Discard at most one line per omitted point from each surviving pencil. The remaining
   lines are distinct after normalization and retain their intersection counts.
   The finite-set image argument is adapted from my earlier proof in PR #281833. -/

open EuclideanGeometry
open scoped Classical

private theorem chart_lift (a b x : ℝ²) :
    x ∈ line[ℝ,a,b] ↔ ∃ r s : ℝ,
      ((1 : ℝ), x) = r • ((1 : ℝ), a) + s • ((1 : ℝ), b) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨1 - t, t, Prod.ext ?_ ?_⟩
    · simp
    · exact AffineMap.lineMap_apply_module a b t
  · rintro ⟨r, s, h⟩
    have h₁ : 1 = r + s := by simpa using congrArg Prod.fst h
    have h₂ : x = r • a + s • b := congrArg Prod.snd h
    refine ⟨s, ?_⟩
    rw [AffineMap.lineMap_apply_module, show 1 - s = r by linarith, ← h₂]

private theorem chart_linear (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) :
    let f (p : ℝ²) := (φ (1,p)).1⁻¹ • (φ (1,p)).2
    (∀ a b : ℝ², (φ (1,a)).1 ≠ 0 → (φ (1,b)).1 ≠ 0 → f a = f b → a = b) ∧
    ∀ a b x : ℝ², (φ (1,a)).1 ≠ 0 → (φ (1,b)).1 ≠ 0 → (φ (1,x)).1 ≠ 0 →
      (f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) := by
  intro f
  let t (p : ℝ²) := (φ (1,p)).1
  have lift (p : ℝ²) (hp : t p ≠ 0) :
      φ (1,p) = t p • ((1 : ℝ), f p) := by
    apply Prod.ext
    · change t p = t p * 1
      exact (mul_one _).symm
    · exact (smul_inv_smul₀ hp (φ (1,p)).2).symm
  have norm (p : ℝ²) (hp : t p ≠ 0) :
      ((1 : ℝ), f p) = (t p)⁻¹ • φ (1,p) := by
    rw [lift p hp, inv_smul_smul₀ hp]
  have inc (a b x : ℝ²) (ha : t a ≠ 0) (hb : t b ≠ 0) (hx : t x ≠ 0) :
      f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b] := by
    rw [chart_lift, chart_lift]
    constructor
    · rintro ⟨r, s, h⟩
      refine ⟨t x * (r * (t a)⁻¹), t x * (s * (t b)⁻¹), φ.injective ?_⟩
      rw [lift x hx, h, norm a ha, norm b hb]
      simp only [map_add, map_smul, smul_add, mul_smul]
    · rintro ⟨r, s, h⟩
      refine ⟨(t x)⁻¹ * (r * t a), (t x)⁻¹ * (s * t b), ?_⟩
      rw [norm x hx, h, map_add, map_smul, map_smul, lift a ha, lift b hb]
      simp only [smul_add, mul_smul]
  refine ⟨?_, inc⟩
  intro a b ha hb eq
  have h : a ∈ line[ℝ,b,b] := (inc b b a hb hb ha).mp
    (by rw [eq]; exact left_mem_affineSpan_pair ..)
  simpa only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] using h

private theorem chart_kernel (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) :
    Collinear ℝ {p : ℝ² | (φ (1, p)).1 = 0} := by
  let S : Set ℝ² := {p | (φ (1, p)).1 = 0}
  change Collinear ℝ S
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]
    exact collinear_empty ℝ ℝ²
  have hp₀ : (φ (1, p)).1 = 0 := hp
  let L : ℝ² →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ²).comp (φ.toLinearMap.comp (LinearMap.inr ℝ ℝ ℝ²))
  have sub : vectorSpan ℝ S ≤ LinearMap.ker L := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    change (φ (0, q - p)).1 = 0
    rw [show ((0 : ℝ), q - p) = (1, q) - (1, p) by apply Prod.ext <;> simp, map_sub]
    change (φ (1, q)).1 = 0 at hq
    simp [hq, hp₀]
  have surj : Function.Surjective L := by
    intro r
    obtain ⟨⟨a, v⟩, h⟩ := φ.surjective (r, 0)
    refine ⟨v - a • p, ?_⟩
    change (φ (0, v - a • p)).1 = r
    rw [show ((0 : ℝ), v - a • p) = (a, v) - a • ((1 : ℝ), p) by
      apply Prod.ext <;> simp, map_sub, map_smul, h]
    simp [hp₀]
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at hr
  exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono sub).trans (by omega))

private theorem preserve_chart (U : Finset ℝ²) (f : ℝ² → ℝ²) (cap : NonCollinearFor 5 (U : Set ℝ²))
    (inj : Set.InjOn f (U : Set ℝ²))
    (inc : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) :
    NonCollinearFor 5 (↑(U.image f) : Set ℝ²) ∧
      ∀ x ∈ U, ∀ y ∈ U, line[ℝ,x,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) →
        line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²) := by
  constructor
  · intro Y hY _ five col
    let X := (U : Set ℝ²) ∩ f ⁻¹' Y
    have xu : X ⊆ (U : Set ℝ²) := Set.inter_subset_left
    have image : f '' X = Y := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hY hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have size : X.ncard = 5 := by rw [← (inj.mono xu).ncard_image, image, five]
    have fin := U.finite_toSet.subset xu
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard fin).mp (by omega)
    have pair : f a ≠ f b := fun h => hab (inj ha.1 hb.1 h)
    have onLine : X ⊆ (line[ℝ,a,b] : Set ℝ²) := by
      intro x hx
      exact (inc a ha.1 b hb.1 x hx.1).mp
        (col.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hx.2 pair)
    have straight : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ a b
    exact cap X xu fin size (straight.subset onLine)
  · intro x hx y hy rich
    have same := inc x hx y hy
    constructor
    · obtain ⟨a, ha, b, hb, hab, eq⟩ := rich.1
      refine ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h => hab (inj ha hb h), ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        ((same a ha).mpr (eq ▸ left_mem_affineSpan_pair ℝ a b))
        ((same b hb).mpr (eq ▸ right_mem_affineSpan_pair ℝ a b))
        (fun h => hab (inj ha hb h))
    · have trace : (line[ℝ,f x,f y] : Set ℝ²) ∩ ↑(U.image f) =
          f '' ((line[ℝ,x,y] : Set ℝ²) ∩ ↑U) := by
        ext z
        constructor
        · rintro ⟨hz, hzU⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzU
          exact ⟨w, ⟨(same w hw).mp hz, hw⟩, rfl⟩
        · rintro ⟨w, ⟨hl, hw⟩, rfl⟩
          exact ⟨(same w hw).mpr hl, Finset.mem_image_of_mem f hw⟩
      rw [trace, (inj.mono Set.inter_subset_right).ncard_image]
      exact rich.2

open Finset

private theorem map_pencil (S T : Finset ℝ²) (f : ℝ² → ℝ²)
    (sub : T ⊆ S) (loss : S.card ≤ T.card + 4)
    (inc : ∀ a ∈ T, ∀ b ∈ T, ∀ x ∈ T, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b])
    (pres : ∀ x ∈ T, ∀ y ∈ T, line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (↑(T.image f) : Set ℝ²))
    (p : ℝ²) (hp : p ∈ T) (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ D : Finset (AffineSubspace ℝ ℝ²), A.card ≤ D.card + 4 ∧
      ∀ L ∈ D, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (↑(T.image f) : Set ℝ²) := by
  let E := (S \ T).image fun x => line[ℝ,p,x]
  let B := A \ E
  have small : E.card ≤ 4 := card_image_le.trans (by rw [card_sdiff_of_subset sub]; omega)
  have bound : A.card ≤ B.card + 4 := by
    calc
      _ ≤ (B ∪ E).card := card_le_card (by
        intro L hl
        by_cases he : L ∈ E
        · exact mem_union_right _ he
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hl, he⟩))
      _ ≤ B.card + E.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left small _
  have good (L) (hl : L ∈ B) :
      ∃ x ∈ T, p ≠ x ∧ L = line[ℝ,p,x] ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    obtain ⟨ha, he⟩ := mem_sdiff.mp hl
    obtain ⟨pl, ⟨a, haS, b, hbS, ab, eq⟩, c⟩ := rich L ha
    subst L
    have keep (x) (hx : x ∈ S) (onL : x ∈ line[ℝ,a,b]) : x ∈ T := by
      by_contra h
      have px : p ≠ x := fun e => h (e ▸ hp)
      exact he (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx,h⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne pl onL px⟩)
    have atT := keep a haS (left_mem_affineSpan_pair ..)
    have btT := keep b hbS (right_mem_affineSpan_pair ..)
    have tr : (line[ℝ,a,b] : Set ℝ²) ∩ ↑T = (line[ℝ,a,b] : Set ℝ²) ∩ ↑S :=
      Set.Subset.antisymm (fun _ h => ⟨h.1,sub h.2⟩) (fun x h => ⟨h.1,keep x h.2 h.1⟩)
    have full : line[ℝ,a,b] ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      ⟨⟨a, atT, b, btT, ab, rfl⟩, by rw [tr]; exact c⟩
    by_cases pa : p = a
    · subst p
      exact ⟨b, btT, ab, rfl, full⟩
    · exact ⟨a, atT, pa, (affineSpan_pair_eq_of_mem_of_mem_of_ne pl
        (left_mem_affineSpan_pair ..) pa).symm, full⟩
  choose! q hq hne eq full using good
  let g (L : AffineSubspace ℝ ℝ²) := line[ℝ,f p,f (q L)]
  have inj : Set.InjOn g ↑B := by
    intro L hl M hm he
    have onM : f (q L) ∈ g M := he ▸ (show f (q L) ∈ g L from right_mem_affineSpan_pair ..)
    have u := (inc p hp (q M) (hq M hm) (q L) (hq L hl)).mp onM
    exact (eq L hl).trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) u (hne L hl)).trans (eq M hm).symm)
  refine ⟨B.image g, by rw [card_image_of_injOn inj]; exact bound, ?_⟩
  intro N hN
  obtain ⟨L, hl, rfl⟩ := mem_image.mp hN
  exact ⟨left_mem_affineSpan_pair .., pres p hp (q L) (hq L hl) ((eq L hl) ▸ full L hl)⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1.H2 := by
  intro S φ cap f keep U
  obtain ⟨h1,h2⟩ := chart_linear φ
  have sub (T : Finset ℝ²) : keep T ⊆ T := filter_subset _ _
  have inj (T : Finset ℝ²) : Set.InjOn f (↑(keep T) : Set ℝ²) := by
    intro x hx y hy
    exact h1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have inc : ∀ a ∈ keep S, ∀ b ∈ keep S, ∀ x ∈ keep S,
      f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b] := by
    intro a ha b hb x hx
    exact h2 a b x (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hx).2
  have bound (T) (ht : T ⊆ S) : T.card ≤ (keep T).card + 4 := by
    have loss : (T \ keep T).card ≤ 4 := by
      by_contra! h
      obtain ⟨X,hx,hs⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
      refine cap X (fun _ u => ht (mem_sdiff.mp (hx u)).1) X.finite_toSet
        (by rw [Set.ncard_coe_finset, hs]) ((chart_kernel φ).subset ?_)
      intro x u
      obtain ⟨hu,hv⟩ := mem_sdiff.mp (hx u)
      exact not_ne_iff.mp fun h => hv (mem_filter.mpr ⟨hu,h⟩)
    rw [card_sdiff_of_subset (sub T)] at loss
    omega
  have cap' : NonCollinearFor 5 (keep S : Set ℝ²) :=
    fun X h => cap X (fun _ u => sub S (h u))
  obtain ⟨nc,pres⟩ := preserve_chart (keep S) f cap' (inj S) inc
  refine ⟨card_image_le.trans (card_le_card (sub S)), nc, ?_,
    map_pencil S (keep S) f (sub S) (bound S Subset.rfl) inc pres⟩
  intro T ht
  rw [card_image_of_injOn (inj T)]
  exact bound T ht
