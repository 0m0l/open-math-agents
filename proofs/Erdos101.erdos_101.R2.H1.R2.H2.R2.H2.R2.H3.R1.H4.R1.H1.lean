import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1.H1`.

Double counting incidences between `Z` and `A` gives `∑ z ∈ Z, d(z) = |A|`, and since `X` and `Z`
are disjoint and each line in `A` is determined by any two of its points, every `z ∈ Z` satisfies
`d(z) ≤ |X|`. It therefore suffices to show that at most one `z ∈ Z` achieves `d(z) = |X|`.

Suppose two distinct points `z1, z2 ∈ Z` both have `d(z1) = d(z2) = |X|`. Then `z1` and `z2` induce
bijections `f1, f2 : X → Y` such that `Wbtw ℝ x z1 (f1 x)` and `Wbtw ℝ x z2 (f2 x)` for all
`x ∈ X`. Set `u = z2 - z1`, `D = u 0^2 + u 1^2 > 0`, `v p = (p 0 - z1 0) * u 1 - (p 1 - z1 1) * u 0`,
and `w p = (p 0 - z1 0) * u 0 + (p 1 - z1 1) * u 1`. No `x ∈ X` can satisfy `v x = 0`, else the line
through `x` and `z1` equals `line[ℝ, z1, z2]` and contains two points of `Z`. Both `f1` and `f2` map
`X⁺ = {x ∈ X | 0 < v x}` bijectively onto `Y⁻ = {y ∈ Y | v y < 0}` (and `X⁻` onto `Y⁺`), with
`w (f1 x) / v (f1 x) = w x / v x` whereas `w (f2 x) / v (f2 x) < w x / v x` on `X⁺` (and `>` on
`X⁻`). Summing `w / v` over the nonempty side yields a strict inequality contradicting equality.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1_H4_R1.H1]
  intro X Y Z A hXne hXY hdXZ hdYZ hline hX1 hY1 hZ1 hwbtw
  let d : EuclideanSpace ℝ (Fin 2) → ℕ := fun z => (A.filter (fun L => z ∈ L)).card
  have hsumA : ∑ z ∈ Z, d z = A.card := by
    have hdc : ∑ z ∈ Z, (A.filter (fun L => z ∈ L)).card =
        ∑ L ∈ A, (Z.filter (fun z => z ∈ L)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    calc
      ∑ z ∈ Z, d z = ∑ L ∈ A, (Z.filter (fun z => z ∈ L)).card := hdc
      _ = ∑ _L ∈ A, 1 := Finset.sum_congr rfl fun L hL => hZ1 L hL
      _ = A.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hd_le : ∀ z ∈ Z, d z ≤ X.card := by
    intro z hz
    have hx_ex : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        L ∈ A → ∃ x : EuclideanSpace ℝ (Fin 2), x ∈ X ∧ x ∈ L := by
      intro L hLA
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hX1 L hLA)
      have hmem : x ∈ X.filter (fun p => p ∈ L) := hx ▸ Finset.mem_singleton_self x
      exact ⟨x, Finset.mem_filter.mp hmem⟩
    let xOf : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun L => if h : L ∈ A then Classical.choose (hx_ex L h) else 0
    have hxOf : ∀ L, L ∈ A → xOf L ∈ X ∧ xOf L ∈ L := by
      intro L hLA
      dsimp only [xOf]
      rw [dif_pos hLA]
      exact Classical.choose_spec (hx_ex L hLA)
    have hinj : Set.InjOn xOf ((A.filter (fun L => z ∈ L)) :
        Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) := by
      intro L1 hL1 L2 hL2 heq
      obtain ⟨hL1A, hz1⟩ := Finset.mem_filter.mp hL1
      obtain ⟨hL2A, hz2⟩ := Finset.mem_filter.mp hL2
      obtain ⟨hx1X, hx1L1⟩ := hxOf L1 hL1A
      obtain ⟨_, hx2L2⟩ := hxOf L2 hL2A
      have hxz : xOf L1 ≠ z := fun h => Finset.disjoint_left.mp hdXZ hx1X (h ▸ hz)
      have hl1 : line[ℝ, xOf L1, z] = L1 := hline L1 hL1A (xOf L1) hx1L1 z hz1 hxz
      have hl2 : line[ℝ, xOf L1, z] = L2 := hline L2 hL2A (xOf L1) (heq ▸ hx2L2) z hz2 hxz
      exact hl1.symm.trans hl2
    have hsub : (A.filter (fun L => z ∈ L)).image xOf ⊆ X := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      exact (hxOf L (Finset.mem_filter.mp hL).1).1
    calc
      d z = ((A.filter (fun L => z ∈ L)).image xOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ X.card := Finset.card_le_card hsub
  have hfull : ∀ z ∈ Z, d z = X.card →
      ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Set.InjOn f (X : Set (EuclideanSpace ℝ (Fin 2))) ∧
        X.image f = Y ∧
        ∀ x ∈ X, f x ∈ Y ∧ Wbtw ℝ x z (f x) ∧ ∃ L ∈ A, x ∈ L ∧ z ∈ L ∧ f x ∈ L := by
    intro z hz hdz
    have hx_ex : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        L ∈ A → ∃ x : EuclideanSpace ℝ (Fin 2), x ∈ X ∧ x ∈ L := by
      intro L hLA
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hX1 L hLA)
      have hmem : x ∈ X.filter (fun p => p ∈ L) := hx ▸ Finset.mem_singleton_self x
      exact ⟨x, Finset.mem_filter.mp hmem⟩
    let xOf : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun L => if h : L ∈ A then Classical.choose (hx_ex L h) else 0
    have hxOf : ∀ L, L ∈ A → xOf L ∈ X ∧ xOf L ∈ L := by
      intro L hLA
      dsimp only [xOf]
      rw [dif_pos hLA]
      exact Classical.choose_spec (hx_ex L hLA)
    have hinjL : Set.InjOn xOf ((A.filter (fun L => z ∈ L)) :
        Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) := by
      intro L1 hL1 L2 hL2 heq
      obtain ⟨hL1A, hz1⟩ := Finset.mem_filter.mp hL1
      obtain ⟨hL2A, hz2⟩ := Finset.mem_filter.mp hL2
      obtain ⟨hx1X, hx1L1⟩ := hxOf L1 hL1A
      obtain ⟨_, hx2L2⟩ := hxOf L2 hL2A
      have hxz : xOf L1 ≠ z := fun h => Finset.disjoint_left.mp hdXZ hx1X (h ▸ hz)
      exact (hline L1 hL1A (xOf L1) hx1L1 z hz1 hxz).symm.trans
        (hline L2 hL2A (xOf L1) (heq ▸ hx2L2) z hz2 hxz)
    have himgX : (A.filter (fun L => z ∈ L)).image xOf = X := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
        exact (hxOf L (Finset.mem_filter.mp hL).1).1
      · rw [Finset.card_image_of_injOn hinjL]
        exact hdz.ge
    have hf_ex : ∀ x : EuclideanSpace ℝ (Fin 2),
        x ∈ X → ∃ y : EuclideanSpace ℝ (Fin 2),
          y ∈ Y ∧ Wbtw ℝ x z y ∧ ∃ L ∈ A, x ∈ L ∧ z ∈ L ∧ y ∈ L := by
      intro x hxX
      have hxmem : x ∈ (A.filter (fun L => z ∈ L)).image xOf := himgX ▸ hxX
      obtain ⟨L, hLz, hxL⟩ := Finset.mem_image.mp hxmem
      obtain ⟨hLA, hzL⟩ := Finset.mem_filter.mp hLz
      have hx_in_L : x ∈ L := hxL ▸ (hxOf L hLA).2
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY1 L hLA)
      obtain ⟨hyY, hyL⟩ := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
      exact ⟨y, hyY, hwbtw L hLA x hxX y hyY z hz hx_in_L hyL hzL,
        ⟨L, hLA, hx_in_L, hzL, hyL⟩⟩
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => if h : x ∈ X then Classical.choose (hf_ex x h) else 0
    have hf : ∀ x, x ∈ X → f x ∈ Y ∧ Wbtw ℝ x z (f x) ∧ ∃ L ∈ A, x ∈ L ∧ z ∈ L ∧ f x ∈ L := by
      intro x hxX
      dsimp only [f]
      rw [dif_pos hxX]
      exact Classical.choose_spec (hf_ex x hxX)
    have hfinj : Set.InjOn f (X : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x1 hx1 x2 hx2 heq
      obtain ⟨hy1Y, _, L1, hL1A, hx1L1, hzL1, hy1L1⟩ := hf x1 hx1
      obtain ⟨_, _, L2, hL2A, hx2L2, hzL2, hy2L2⟩ := hf x2 hx2
      have hyz : f x1 ≠ z := fun h => Finset.disjoint_left.mp hdYZ hy1Y (h ▸ hz)
      have hL12 : L1 = L2 :=
        (hline L1 hL1A (f x1) hy1L1 z hzL1 hyz).symm.trans
          (hline L2 hL2A (f x1) (heq ▸ hy2L2) z hzL2 hyz)
      obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp (hX1 L1 hL1A)
      have heq1 : x1 = x0 := Finset.mem_singleton.mp (hx0 ▸ Finset.mem_filter.mpr ⟨hx1, hx1L1⟩)
      have heq2 : x2 = x0 := Finset.mem_singleton.mp (hx0 ▸ Finset.mem_filter.mpr ⟨hx2, hL12 ▸ hx2L2⟩)
      exact heq1.trans heq2.symm
    have hfimg : X.image f = Y := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (hf x hx).1
      · rw [Finset.card_image_of_injOn hfinj, hXY]
    exact ⟨f, hfinj, hfimg, hf⟩
  have huniq : (Z.filter (fun z => d z = X.card)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro z1 hz1 z2 hz2
    obtain ⟨hz1Z, hdz1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz2Z, hdz2⟩ := Finset.mem_filter.mp hz2
    by_contra hne
    obtain ⟨f1, hf1inj, hf1img, hf1⟩ := hfull z1 hz1Z hdz1
    obtain ⟨f2, hf2inj, hf2img, hf2⟩ := hfull z2 hz2Z hdz2
    let u : EuclideanSpace ℝ (Fin 2) := z2 - z1
    let D : ℝ := u 0 ^ 2 + u 1 ^ 2
    have hD : 0 < D := by
      have hu_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hboth
        rw [not_or, not_ne_iff, not_ne_iff] at hboth
        apply hne
        ext i
        fin_cases i
        · have h0 : u 0 = 0 := hboth.1
          dsimp only [u] at h0
          rw [PiLp.sub_apply] at h0
          change z1 0 = z2 0
          linarith
        · have h1 : u 1 = 0 := hboth.2
          dsimp only [u] at h1
          rw [PiLp.sub_apply] at h1
          change z1 1 = z2 1
          linarith
      rcases hu_ne with h0 | h1
      · dsimp only [D]; positivity
      · dsimp only [D]; positivity
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (p 0 - z1 0) * u 1 - (p 1 - z1 1) * u 0
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (p 0 - z1 0) * u 0 + (p 1 - z1 1) * u 1
    have hv_comb : ∀ (a b : ℝ) (p q r : EuclideanSpace ℝ (Fin 2)),
        a + b = 1 → a • p + b • q = r → v r = a * v p + b * v q := by
      intro a b p q r hab hcomb
      have hr0 : r 0 = a * p 0 + b * q 0 := by
        rw [← hcomb]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hr1 : r 1 = a * p 1 + b * q 1 := by
        rw [← hcomb]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [v]
      rw [hr0, hr1]
      linear_combination (z1 0 * u 1 - z1 1 * u 0) * hab
    have hw_comb : ∀ (a b : ℝ) (p q r : EuclideanSpace ℝ (Fin 2)),
        a + b = 1 → a • p + b • q = r → w r = a * w p + b * w q := by
      intro a b p q r hab hcomb
      have hr0 : r 0 = a * p 0 + b * q 0 := by
        rw [← hcomb]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hr1 : r 1 = a * p 1 + b * q 1 := by
        rw [← hcomb]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [w]
      rw [hr0, hr1]
      linear_combination (z1 0 * u 0 + z1 1 * u 1) * hab
    have hvz1 : v z1 = 0 := by dsimp only [v]; ring
    have hwz1 : w z1 = 0 := by dsimp only [w]; ring
    have hvz2 : v z2 = 0 := by
      dsimp only [v, u]
      simp only [PiLp.sub_apply]
      ring
    have hwz2 : w z2 = D := by
      dsimp only [w, D, u]
      simp only [PiLp.sub_apply]
      ring
    have hv_ne : ∀ x ∈ X, v x ≠ 0 := by
      intro x hx hv0
      obtain ⟨_, _, L, hLA, hxL, hz1L, _⟩ := hf1 x hx
      have hxz1 : x ≠ z1 := fun h => Finset.disjoint_left.mp hdXZ hx (h ▸ hz1Z)
      have hLx : line[ℝ, x, z1] = L := hline L hLA x hxL z1 hz1L hxz1
      have hx_on : x ∈ line[ℝ, z1, z2] := by
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨w x / D, ?_⟩
        rw [AffineMap.lineMap_apply_module']
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        fin_cases i
        · change w x / D * (z2 0 - z1 0) + z1 0 = x 0
          apply mul_right_cancel₀ hD.ne'
          rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hD.ne']
          dsimp only [v, w, D, u] at hv0 ⊢
          simp only [PiLp.sub_apply] at hv0 ⊢
          linear_combination -(z2 1 - z1 1) * hv0
        · change w x / D * (z2 1 - z1 1) + z1 1 = x 1
          apply mul_right_cancel₀ hD.ne'
          rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hD.ne']
          dsimp only [v, w, D, u] at hv0 ⊢
          simp only [PiLp.sub_apply] at hv0 ⊢
          linear_combination (z2 0 - z1 0) * hv0
      have hcol : Collinear ℝ (line[ℝ, z1, z2] : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨z1, z2 - z1, fun p hp => ?_⟩
        obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
        exact ⟨r, (AffineMap.lineMap_apply_module' z1 z2 r).trans (vadd_eq_add _ _).symm⟩
      have hLeq : L = line[ℝ, z1, z2] := by
        rw [← hLx]
        have heq := hcol.affineSpan_eq_of_ne hx_on (left_mem_affineSpan_pair ℝ z1 z2) hxz1
        rwa [AffineSubspace.affineSpan_coe] at heq
      have hz2L : z2 ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ z1 z2
      obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp (hZ1 L hLA)
      have heq1 : z1 = z0 := Finset.mem_singleton.mp (hz0 ▸ Finset.mem_filter.mpr ⟨hz1Z, hz1L⟩)
      have heq2 : z2 = z0 := Finset.mem_singleton.mp (hz0 ▸ Finset.mem_filter.mpr ⟨hz2Z, hz2L⟩)
      exact hne (heq1.trans heq2.symm)
    have hwbtw_ab : ∀ (x y z : EuclideanSpace ℝ (Fin 2)),
        x ∈ X → y ∈ Y → z ∈ Z → Wbtw ℝ x z y →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • x + b • y = z := by
      intro x y z hx hy hz hw
      rcases hw.mem_segment with ⟨a, b, ha, hb, hab, hcomb⟩
      have ha0 : a ≠ 0 := by
        intro h
        have hb1 : b = 1 := by linarith
        rw [h, hb1, zero_smul, zero_add, one_smul] at hcomb
        exact Finset.disjoint_left.mp hdYZ hy (hcomb ▸ hz)
      have hb0 : b ≠ 0 := by
        intro h
        have ha1 : a = 1 := by linarith
        rw [h, ha1, zero_smul, add_zero, one_smul] at hcomb
        exact Finset.disjoint_left.mp hdXZ hx (hcomb ▸ hz)
      exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, hcomb⟩
    have hf1_rel : ∀ x ∈ X,
        (0 < v x ↔ v (f1 x) < 0) ∧ (v x < 0 ↔ 0 < v (f1 x)) ∧
        w (f1 x) / v (f1 x) = w x / v x := by
      intro x hx
      obtain ⟨hyY, hw1, _⟩ := hf1 x hx
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hwbtw_ab x (f1 x) z1 hx hyY hz1Z hw1
      have hv0 : a * v x + b * v (f1 x) = 0 := by rw [← hv_comb a b x (f1 x) z1 hab hcomb, hvz1]
      have hw0 : a * w x + b * w (f1 x) = 0 := by rw [← hw_comb a b x (f1 x) z1 hab hcomb, hwz1]
      have hvx : v x ≠ 0 := hv_ne x hx
      have hvy : v (f1 x) ≠ 0 := by intro h; rw [h, mul_zero, add_zero] at hv0; exact hvx ((mul_eq_zero.mp hv0).resolve_left ha.ne')
      refine ⟨⟨fun h => neg_of_mul_neg_right (by linarith [mul_pos ha h] : b * v (f1 x) < 0) hb.le,
               fun h => pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hb h] : 0 < a * v x) ha.le⟩,
        ⟨fun h => pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg ha h] : 0 < b * v (f1 x)) hb.le,
         fun h => neg_of_mul_neg_right (by linarith [mul_pos hb h] : a * v x < 0) ha.le⟩, ?_⟩
      rw [div_eq_div_iff hvy hvx]
      have hmul : b * (w (f1 x) * v x - w x * v (f1 x)) = 0 := by
        linear_combination v x * hw0 - w x * hv0
      have hzero : w (f1 x) * v x - w x * v (f1 x) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hb.ne'
      linarith
    have hf2_rel : ∀ x ∈ X,
        (0 < v x ↔ v (f2 x) < 0) ∧ (v x < 0 ↔ 0 < v (f2 x)) ∧
        (0 < v x → w (f2 x) / v (f2 x) < w x / v x) ∧
        (v x < 0 → w x / v x < w (f2 x) / v (f2 x)) := by
      intro x hx
      obtain ⟨hyY, hw2, _⟩ := hf2 x hx
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hwbtw_ab x (f2 x) z2 hx hyY hz2Z hw2
      have hv0 : a * v x + b * v (f2 x) = 0 := by rw [← hv_comb a b x (f2 x) z2 hab hcomb, hvz2]
      have hw0 : a * w x + b * w (f2 x) = D := by rw [← hw_comb a b x (f2 x) z2 hab hcomb, hwz2]
      have hdet : b * (w (f2 x) * v x - w x * v (f2 x)) = D * v x := by
        linear_combination v x * hw0 - w x * hv0
      refine ⟨⟨fun h => neg_of_mul_neg_right (by linarith [mul_pos ha h] : b * v (f2 x) < 0) hb.le,
               fun h => pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg hb h] : 0 < a * v x) ha.le⟩,
        ⟨fun h => pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg ha h] : 0 < b * v (f2 x)) hb.le,
         fun h => neg_of_mul_neg_right (by linarith [mul_pos hb h] : a * v x < 0) ha.le⟩,
        fun hpos => ?_, fun hneg => ?_⟩
      · have hvy : v (f2 x) < 0 :=
          neg_of_mul_neg_right (by linarith [mul_pos ha hpos] : b * v (f2 x) < 0) hb.le
        have hpos_den : 0 < b * v x * (-v (f2 x)) :=
          mul_pos (mul_pos hb hpos) (neg_pos.mpr hvy)
        have hnum : 0 < (w x / v x - w (f2 x) / v (f2 x)) * (b * v x * (-v (f2 x))) := by
          have h1 : w x / v x * v x = w x := div_mul_cancel₀ _ hpos.ne'
          have h2 : w (f2 x) / v (f2 x) * v (f2 x) = w (f2 x) := div_mul_cancel₀ _ hvy.ne
          have heq : (w x / v x - w (f2 x) / v (f2 x)) * (b * v x * (-v (f2 x))) =
              b * (w (f2 x) * v x - w x * v (f2 x)) := by
            linear_combination (-b * v (f2 x)) * h1 + (b * v x) * h2
          rw [heq, hdet]
          exact mul_pos hD hpos
        exact sub_pos.mp (pos_of_mul_pos_left hnum hpos_den.le)
      · have hvy : 0 < v (f2 x) :=
          pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg ha hneg] : 0 < b * v (f2 x)) hb.le
        have hpos_den : 0 < b * (-v x) * v (f2 x) :=
          mul_pos (mul_pos hb (neg_pos.mpr hneg)) hvy
        have hnum : 0 < (w (f2 x) / v (f2 x) - w x / v x) * (b * (-v x) * v (f2 x)) := by
          have h1 : w x / v x * v x = w x := div_mul_cancel₀ _ hneg.ne
          have h2 : w (f2 x) / v (f2 x) * v (f2 x) = w (f2 x) := div_mul_cancel₀ _ hvy.ne'
          have heq : (w (f2 x) / v (f2 x) - w x / v x) * (b * (-v x) * v (f2 x)) =
              -(b * (w (f2 x) * v x - w x * v (f2 x))) := by
            linear_combination (b * v (f2 x)) * h1 + (-b * v x) * h2
          rw [heq, hdet]
          exact neg_pos.mpr (mul_neg_of_pos_of_neg hD hneg)
        exact sub_pos.mp (pos_of_mul_pos_left hnum hpos_den.le)
    obtain ⟨x0, hx0⟩ := hXne
    rcases lt_or_gt_of_ne (hv_ne x0 hx0) with hneg0 | hpos0
    · let Xm := X.filter (fun x => v x < 0)
      let Yp := Y.filter (fun y => 0 < v y)
      have hXm_ne : Xm.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hneg0⟩⟩
      have himg1 : Xm.image f1 = Yp := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Xm, Yp]
        constructor
        · rintro ⟨x, ⟨hxX, hvx⟩, rfl⟩
          exact ⟨(hf1 x hxX).1, (hf1_rel x hxX).2.1.mp hvx⟩
        · rintro ⟨hyY, hvy⟩
          have hyimg : y ∈ X.image f1 := hf1img ▸ hyY
          obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyimg
          exact ⟨x, ⟨hxX, (hf1_rel x hxX).2.1.mpr hvy⟩, rfl⟩
      have himg2 : Xm.image f2 = Yp := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Xm, Yp]
        constructor
        · rintro ⟨x, ⟨hxX, hvx⟩, rfl⟩
          exact ⟨(hf2 x hxX).1, (hf2_rel x hxX).2.1.mp hvx⟩
        · rintro ⟨hyY, hvy⟩
          have hyimg : y ∈ X.image f2 := hf2img ▸ hyY
          obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyimg
          exact ⟨x, ⟨hxX, (hf2_rel x hxX).2.1.mpr hvy⟩, rfl⟩
      have hsum1 : ∑ y ∈ Yp, w y / v y = ∑ x ∈ Xm, w x / v x := by
        rw [← himg1, Finset.sum_image (hf1inj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
        exact Finset.sum_congr rfl fun x hx => (hf1_rel x (Finset.mem_filter.mp hx).1).2.2
      have hsum2 : ∑ x ∈ Xm, w x / v x < ∑ y ∈ Yp, w y / v y := by
        rw [← himg2, Finset.sum_image (hf2inj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
        exact Finset.sum_lt_sum_of_nonempty hXm_ne fun x hx =>
          (hf2_rel x (Finset.mem_filter.mp hx).1).2.2.2 (Finset.mem_filter.mp hx).2
      linarith
    · let Xp := X.filter (fun x => 0 < v x)
      let Ym := Y.filter (fun y => v y < 0)
      have hXp_ne : Xp.Nonempty := ⟨x0, Finset.mem_filter.mpr ⟨hx0, hpos0⟩⟩
      have himg1 : Xp.image f1 = Ym := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Xp, Ym]
        constructor
        · rintro ⟨x, ⟨hxX, hvx⟩, rfl⟩
          exact ⟨(hf1 x hxX).1, (hf1_rel x hxX).1.mp hvx⟩
        · rintro ⟨hyY, hvy⟩
          have hyimg : y ∈ X.image f1 := hf1img ▸ hyY
          obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyimg
          exact ⟨x, ⟨hxX, (hf1_rel x hxX).1.mpr hvy⟩, rfl⟩
      have himg2 : Xp.image f2 = Ym := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Xp, Ym]
        constructor
        · rintro ⟨x, ⟨hxX, hvx⟩, rfl⟩
          exact ⟨(hf2 x hxX).1, (hf2_rel x hxX).1.mp hvx⟩
        · rintro ⟨hyY, hvy⟩
          have hyimg : y ∈ X.image f2 := hf2img ▸ hyY
          obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyimg
          exact ⟨x, ⟨hxX, (hf2_rel x hxX).1.mpr hvy⟩, rfl⟩
      have hsum1 : ∑ y ∈ Ym, w y / v y = ∑ x ∈ Xp, w x / v x := by
        rw [← himg1, Finset.sum_image (hf1inj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
        exact Finset.sum_congr rfl fun x hx => (hf1_rel x (Finset.mem_filter.mp hx).1).2.2
      have hsum2 : ∑ y ∈ Ym, w y / v y < ∑ x ∈ Xp, w x / v x := by
        rw [← himg2, Finset.sum_image (hf2inj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
        exact Finset.sum_lt_sum_of_nonempty hXp_ne fun x hx =>
          (hf2_rel x (Finset.mem_filter.mp hx).1).2.2.1 (Finset.mem_filter.mp hx).2
      linarith
  calc
    A.card + Z.card = ∑ z ∈ Z, (d z + 1) := by
      rw [Finset.sum_add_distrib, hsumA, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ z ∈ Z, (X.card + if d z = X.card then 1 else 0) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hle := hd_le z hz
      split_ifs <;> omega
    _ = Z.card * X.card + (Z.filter (fun z => d z = X.card)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter]
    _ ≤ X.card * Z.card + 1 := by
      rw [mul_comm Z.card X.card]
      exact Nat.add_le_add_left huniq _
