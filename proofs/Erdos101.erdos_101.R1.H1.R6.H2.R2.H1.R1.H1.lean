import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1

-- Credit: @zy32tang
/- Lift a determinant chart to a linear automorphism of homogeneous
   coordinates. The exceptional rays all contain the third anchor, which
   cannot be marked. Thus at most three marked points are lost on each
   of at most four rays, giving the stronger bound of 12.

   Chart coordinates based on @b-ionut-r's PR #78247. The incidence
   calculations reuse my PRs #281833 and #283839. -/
open EuclideanGeometry
open scoped Classical
namespace PencilChart
noncomputable section

private def area (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma line_test {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ area a b x = 0 := by
  have coord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold area
  constructor
  · rintro ⟨t, rfl⟩
    rw [coord, coord]
    ring
  intro h
  by_cases first : b 0 = a 0
  · have nz : b 1 - a 1 ≠ 0 := by
      intro e
      apply hab
      ext i
      fin_cases i
      · exact first.symm
      · exact (sub_eq_zero.mp e).symm
    have eq : x 0 = a 0 := by
      rw [first, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left nz)
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    rw [coord]
    fin_cases i <;> simp [first, eq, div_mul_cancel₀ _ nz]
  · have nz := sub_ne_zero.mpr first
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    rw [coord]
    fin_cases i
    · simpa using congrArg (fun r => r + a 0) (div_mul_cancel₀ (x 0 - a 0) nz)
    · change (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = x 1
      field_simp
      linear_combination -h

private def chart (p a b x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![area a p x / area a b x, area b p x / area a b x]

private def pole (a b : ℝ²) (i : Fin 2) := if i = 0 then a else b

private lemma difference (p a b x y : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (i : Fin 2) :
    (chart p a b y i - chart p a b x i) * (area a b y * area a b x) =
      area a b p * area (pole a b i) x y := by
  have coord (z : ℝ²) : chart p a b z i = area (pole a b i) p z / area a b z := by
    fin_cases i <;> rfl
  rw [coord, coord, div_sub_div _ _ hy hx, div_mul_cancel₀ _ (mul_ne_zero hy hx)]
  fin_cases i <;> simp [area, pole] <;> ring

private lemma transform (p a b x y z : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (hz : area a b z ≠ 0) :
    area (chart p a b x) (chart p a b y) (chart p a b z) *
      ((area a b y * area a b x) * (area a b z * area a b x)) =
      area a b p ^ 2 * area a b x * area x y z := by
  let f := chart p a b
  let D := area a b
  have plucker : area a x y * area b x z - area b x y * area a x z =
      D x * area x y z := by unfold D area; ring
  calc
    _ = ((f y 0 - f x 0) * (D y * D x)) * ((f z 1 - f x 1) * (D z * D x)) -
        ((f y 1 - f x 1) * (D y * D x)) * ((f z 0 - f x 0) * (D z * D x)) := by
      change ((f y 0 - f x 0) * (f z 1 - f x 1) - (f y 1 - f x 1) * (f z 0 - f x 0)) *
        ((D y * D x) * (D z * D x)) = _
      ring
    _ = D p ^ 2 * (area a x y * area b x z - area b x y * area a x z) := by
      unfold f D
      rw [difference p a b x y hx hy, difference p a b x z hx hz,
        difference p a b x y hx hy, difference p a b x z hx hz]
      simp only [pole, if_true, one_ne_zero, if_false]
      ring
    _ = _ := by rw [plucker, ← mul_assoc]


private theorem lift_chart (p a b : ℝ²) (h : area a b p ≠ 0) :
    ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²), (∀ x : ℝ², (φ (1,x)).1 = area a b x) ∧
      ∀ x : ℝ², (φ (1,x)).1⁻¹ • (φ (1,x)).2 = chart p a b x := by
  let form (u v : ℝ²) : (ℝ × ℝ²) →ₗ[ℝ] ℝ := {
    toFun := fun z => (v 0 - u 0) * (z.2 1 - z.1 * u 1) -
      (v 1 - u 1) * (z.2 0 - z.1 * u 0)
    map_add' := by
      intro x y
      simp [PiLp.add_apply]
      ring
    map_smul' := by
      intro c x
      simp [PiLp.smul_apply]
      ring }
  have affine (u v x : ℝ²) : form u v (1,x) = area u v x := by
    simp [form, area]
  let L : (ℝ × ℝ²) →ₗ[ℝ] (ℝ × ℝ²) := {
    toFun := fun z => (form a b z, WithLp.toLp 2 ![form a p z, form b p z])
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add (form a b) x y
      · ext i
        fin_cases i
        · exact map_add (form a p) x y
        · exact map_add (form b p) x y
    map_smul' := by
      intro c x
      apply Prod.ext
      · exact map_smul (form a b) c x
      · ext i
        fin_cases i
        · exact map_smul (form a p) c x
        · exact map_smul (form b p) c x }
  -- The three signed determinants recover every homogeneous coordinate
  -- after multiplication by the common nonzero determinant.
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have A : form a b z = 0 := congrArg Prod.fst hz
    have B : form a p z = 0 := congrArg (fun w : ℝ × ℝ² => w.2 0) hz
    have C : form b p z = 0 := congrArg (fun w : ℝ × ℝ² => w.2 1) hz
    apply Prod.ext
    · have det : area a b p * z.1 = form a b z - form a p z + form b p z := by
        simp [area, form]
        ring
      rw [A, B, C, sub_zero, add_zero] at det
      exact (mul_eq_zero.mp det).resolve_left h
    · ext i
      have det : area a b p * z.2 i =
          p i * form a b z - b i * form a p z + a i * form b p z := by
        fin_cases i <;> simp [area, form] <;> ring
      rw [A, B, C, mul_zero, mul_zero, mul_zero, sub_zero, add_zero] at det
      exact (mul_eq_zero.mp det).resolve_left h
  refine ⟨LinearEquiv.ofInjectiveEndo L inj, fun x => affine a b x, ?_⟩
  intro x
  ext i
  fin_cases i
  · change (form a b (1,x))⁻¹ * form a p (1,x) = area a p x / area a b x
    rw [affine, affine, div_eq_inv_mul]
  · change (form a b (1,x))⁻¹ * form b p (1,x) = area b p x / area a b x
    rw [affine, affine, div_eq_inv_mul]

end
end PencilChart

private theorem cap19 (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,a,b])).card ≤ 4 := by
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ a b
  by_contra! h
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  exact cap A (fun _ hx => (Finset.mem_filter.mp (hA hx)).1) A.finite_toSet
    (by rw [Set.ncard_coe_finset, ha]) (col.subset fun _ hx => (Finset.mem_filter.mp (hA hx)).2)

private theorem pencil19 (S : Finset ℝ²) (a b r : ℝ²) (f : ℝ² → ℝ²) (i : Fin 2)
    (hr : r ∈ S) (hrL : r ∈ line[ℝ,a,b]) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    let D := S.filter (fun x => x ∈ line[ℝ,a,b])
    let U := S \ D
    let T := U.image f
    Set.InjOn f (U : Set ℝ²) →
    (∀ x ∈ U, ∀ y ∈ U, f y i = f x i ↔ y ∈ line[ℝ,r,x]) →
    (∀ u : ℝ, (T.filter (fun x => x i = u)).card ≤ 3) ∧
    ∀ z ∈ U, line[ℝ,r,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (T.filter (fun x => x i = f z i)).card = 3 := by
  intro D U T inj coord
  let points (x : ℝ²) := S.filter (fun y => y ∈ line[ℝ,r,x])
  let fiber (t : ℝ) := T.filter (fun y => y i = t)
  have off (x : ℝ²) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hxS, hxD⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hxD (Finset.mem_filter.mpr ⟨hxS, h⟩)
  have count (x : ℝ²) (hx : x ∈ U) :
      (fiber (f x i)).card + 1 = (points x).card := by
    have retained : (points x).erase r ⊆ U := by
      intro y hy
      obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_sdiff.mpr ⟨hyS, fun hyD => ?_⟩
      have hyL := (Finset.mem_filter.mp hyD).2
      have e : line[ℝ,r,x] = line[ℝ,a,b] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hyM (left_mem_affineSpan_pair ..) hne).symm.trans
          (affineSpan_pair_eq_of_mem_of_mem_of_ne hyL hrL hne)
      exact off x hx (e ▸ right_mem_affineSpan_pair ℝ r x)
    have eq : fiber (f x i) = ((points x).erase r).image f := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyT, he⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyT
        exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
          ⟨fun h => off z hz (h.symm ▸ hrL), Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hz).1, (coord x hx z hz).mp he⟩⟩, rfl⟩
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hu := retained hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hu,
          (coord x hx z hu).mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2⟩
    have pole : r ∈ points x := Finset.mem_filter.mpr ⟨hr, left_mem_affineSpan_pair ..⟩
    rw [eq, Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr retained))]
    exact Finset.card_erase_add_one pole
  constructor
  · intro t
    change (fiber t).card ≤ 3
    by_cases empty : fiber t = ∅
    · simp [empty]
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hyT, hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    rw [← hyt]
    have hcount := count x hx
    have hcap : (points x).card ≤ 4 := cap19 S cap r x
    omega
  · intro x hx rich
    have eq : (↑(points x) : Set ℝ²) = (line[ℝ,r,x] : Set ℝ²) ∩ S := by
      ext y
      simp [points, and_comm]
    have four : (points x).card = 4 := by
      rw [← Set.ncard_coe_finset, eq]
      exact rich.2
    change (fiber (f x i)).card = 3
    have := count x hx
    omega

private theorem preserve19 (U : Finset ℝ²) (f : ℝ² → ℝ²) (cap : NonCollinearFor 5 (U : Set ℝ²))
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

private theorem clean_points (V W D : Finset ℝ²) (r : ℝ²)
    (cap : NonCollinearFor 5 (V : Set ℝ²)) (sub : W ⊆ V)
    (small : D.card ≤ 4) (ne : D.Nonempty) (off : r ∉ D) (hr : r ∈ V) (out : r ∉ W) :
    ∃ Y ⊆ W, W.card ≤ Y.card + 12 ∧ ∀ y ∈ Y, y ∈ V \ D ∧ r ≠ y ∧
      ∀ z ∈ D, z ∉ line[ℝ,r,y] := by
  let bad (d : ℝ²) := (V.filter (fun y => y ∈ line[ℝ,r,d])).erase r
  have three (d : ℝ²) : (bad d).card ≤ 3 := by
    have pole : r ∈ V.filter (fun y => y ∈ line[ℝ,r,d]) :=
      mem_filter.mpr ⟨hr, left_mem_affineSpan_pair ..⟩
    have h := card_erase_add_one pole
    have hc := cap19 V cap r d
    unfold bad
    omega
  have hbad : (D.biUnion bad).card ≤ 12 := by
    calc
      _ ≤ ∑ d ∈ D, (bad d).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, 3 := sum_le_sum fun d _ => three d
      _ = D.card * 3 := by simp
      _ ≤ 12 := by omega
  refine ⟨W \ D.biUnion bad, sdiff_subset, card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left hbad _), ?_⟩
  intro y hy
  obtain ⟨hyW, hyB⟩ := mem_sdiff.mp hy
  have hyV := sub hyW
  have away (d : ℝ²) (hd : d ∈ D) : y ∉ line[ℝ,r,d] := fun h =>
    hyB (mem_biUnion.mpr ⟨d, hd, mem_erase.mpr
      ⟨fun e => out (e ▸ hyW), mem_filter.mpr ⟨hyV, h⟩⟩⟩)
  refine ⟨mem_sdiff.mpr ⟨hyV, fun h => away y h (right_mem_affineSpan_pair ..)⟩, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := ne
    rintro rfl
    exact away d hd (left_mem_affineSpan_pair ..)
  · intro z hz h
    have hrz : r ≠ z := fun e => off (e.symm ▸ hz)
    have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) h hrz
    apply away z hz
    rw [eq]
    exact right_mem_affineSpan_pair ..

open PencilChart

/-- In fact the loss of marked points is at most twelve, since the
    center itself is never marked and lies on every deleted ray. -/
private theorem anchored (S B W : Finset ℝ²) (bs : B ⊆ S) (ws : W ⊆ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (nc : ¬ Collinear ℝ (B : Set ℝ²))
    (rich : ∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ,a,w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²),
      let g (x : ℝ²) := (φ (1,x)).1⁻¹ • (φ (1,x)).2
      let T := (S.filter (fun x => (φ (1,x)).1 ≠ 0)).image g
      (∀ i : Fin 2, ∀ t : ℝ, (T.filter (fun u => u i = t)).card ≤ 3) ∧
      ∃ V ⊆ T, W.card ≤ V.card + 12 ∧
        ∀ v ∈ V, (∀ i : Fin 2, (T.filter (fun u => u i = v i)).card = 3) ∧
          v ≠ 0 ∧ line[ℝ,0,v] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  have outside (u v : ℝ²) : ∃ x ∈ B, x ∉ line[ℝ,u,v] := by
    by_contra! h
    have col : Collinear ℝ (line[ℝ,u,v] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ u v
    exact nc (col.subset (fun x hx => h x hx))
  obtain ⟨a,ab,_⟩ := outside 0 0
  obtain ⟨b,bb,diff⟩ := outside a a
  obtain ⟨p,pb,off⟩ := outside a b
  have hab : a ≠ b := fun h => diff (by rw [← h]; exact left_mem_affineSpan_pair ..)
  have hp : area a b p ≠ 0 := fun h => off ((line_test hab).mpr h)
  have ha := bs ab
  have hb := bs bb
  have hpS := bs pb
  let D := S.filter (fun x => x ∈ line[ℝ,a,b])
  let U := S \ D
  have away (x) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hn (Finset.mem_filter.mpr ⟨hs, h⟩)
  have nz (x) (hx : x ∈ U) : area a b x ≠ 0 :=
    fun h => away x hx ((line_test hab).mpr h)
  let f := chart p a b
  have coord (i : Fin 2) (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      f y i = f x i ↔ y ∈ line[ℝ,pole a b i,x] := by
    have hr : pole a b i ∈ line[ℝ,a,b] := by
      unfold pole
      split
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
    have hne : pole a b i ≠ x := fun h => away x hx (h ▸ hr)
    rw [line_test hne, ← sub_eq_zero]
    have eq := difference p a b x y (nz x hx) (nz y hy) i
    exact (mul_eq_zero_iff_right (mul_ne_zero (nz y hy) (nz x hx))).symm.trans
      ((congrArg (· = 0) eq).to_iff.trans (mul_eq_zero_iff_left hp))
  have inj : Set.InjOn f (U : Set ℝ²) := by
    intro x hx y hy eq
    by_contra hne
    have left : y ∈ line[ℝ,a,x] := (coord 0 x hx y hy).mp (by rw [eq])
    have right : y ∈ line[ℝ,b,x] := (coord 1 x hx y hy).mp (by rw [eq])
    have same : line[ℝ,a,x] = line[ℝ,b,x] :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) left hne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) right hne)
    have hb' : b ∈ line[ℝ,a,x] := same.symm ▸ left_mem_affineSpan_pair ℝ b x
    apply away x hx
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a x) hb' hab]
    exact right_mem_affineSpan_pair ..
  have inc (x) (hx : x ∈ U) (y) (hy : y ∈ U) (z) (hz : z ∈ U) :
      f z ∈ line[ℝ,f x,f y] ↔ z ∈ line[ℝ,x,y] := by
    by_cases h : x = y
    · subst y
      simp only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton]
      exact inj.eq_iff hz hx
    rw [line_test (show f x ≠ f y from fun e => h (inj hx hy e)), line_test h]
    have eq := transform p a b x y z (nz x hx) (nz y hy) (nz z hz)
    have nonzero := mul_ne_zero (mul_ne_zero (nz y hy) (nz x hx))
      (mul_ne_zero (nz z hz) (nz x hx))
    exact (mul_eq_zero_iff_right nonzero).symm.trans ((congrArg (· = 0) eq).to_iff.trans
      (mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero 2 hp) (nz x hx))))
  have small : NonCollinearFor 5 (U : Set ℝ²) :=
    fun Y hY => cap Y (fun _ h => (Finset.mem_sdiff.mp (hY h)).1)
  obtain ⟨_, joins⟩ := preserve19 U f small inj inc
  have first := pencil19 S a b a f 0 ha (left_mem_affineSpan_pair ..) cap inj (coord 0)
  have second := pencil19 S a b b f 1 hb (right_mem_affineSpan_pair ..) cap inj (coord 1)

  have hD : D.card ≤ 4 := cap19 S cap a b
  have aD : a ∈ D := mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩
  have pD : p ∉ D := fun h => hp ((line_test hab).mp (mem_filter.mp h).2)
  have pu : p ∈ U := mem_sdiff.mpr ⟨hpS,pD⟩
  have ori : f p = 0 := by
    ext i
    fin_cases i <;> simp [f, chart, area, mul_comm]
  obtain ⟨φ,fst,correct⟩ := lift_chart p a b hp
  have fg : (fun x : ℝ² => (φ (1,x)).1⁻¹ • (φ (1,x)).2) = f := funext correct
  have dom : S.filter (fun x => (φ (1,x)).1 ≠ 0) = U := by
    ext x
    simp only [U,D,mem_filter,mem_sdiff,fst,line_test hab,ne_eq]
    tauto
  have notMarked : p ∉ W := fun h => (rich p pb p h).1 rfl
  obtain ⟨Y,yw,count,good⟩ := clean_points S W D p cap ws hD ⟨a,aD⟩ pD hpS notMarked
  have yu : Y ⊆ U := fun y hy => (good y hy).1
  refine ⟨φ,?_⟩
  dsimp only
  rw [fg,dom]
  refine ⟨?_,Y.image f,image_subset_image yu,?_,?_⟩
  · intro i
    fin_cases i
    · exact first.1
    · exact second.1
  · rw [card_image_of_injOn (inj.mono (show (↑Y : Set ℝ²) ⊆ ↑U from yu))]
    exact count
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨u,ne,clear⟩ := good y hy
  have wy := yw hy
  have full : line[ℝ,p,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    refine ⟨⟨p,pu,y,u,ne,rfl⟩,?_⟩
    have same : (line[ℝ,p,y] : Set ℝ²) ∩ U = (line[ℝ,p,y] : Set ℝ²) ∩ S := by
      ext z
      constructor
      · exact fun h => ⟨h.1,(mem_sdiff.mp h.2).1⟩
      · exact fun h => ⟨h.1,mem_sdiff.mpr ⟨h.2,fun d => clear z d h.1⟩⟩
    rw [same]
    exact (rich p pb y wy).2.2
  have mapped := joins p pu y u full
  rw [ori] at mapped
  refine ⟨?_, fun h => ne (inj pu u (ori.trans h.symm)),mapped⟩
  intro i
  fin_cases i
  · exact first.2 y u (rich a ab y wy).2
  · exact second.2 y u (rich b bb y wy).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2_H1_R1.H1 := by
  intro S B W bs ws cap nc rich
  obtain ⟨φ,h⟩ := anchored S B W bs ws cap nc rich
  refine ⟨φ,h.1,?_⟩
  obtain ⟨V,sub,count,ok⟩ := h.2
  exact ⟨V,sub,count.trans (Nat.add_le_add_left (by decide : 12 ≤ 16) _),ok⟩
