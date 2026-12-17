import OMAStatements.S_mo_471819

open Set Metric MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_471819

private theorem plane_finrank : Module.finrank ℝ Plane = 2 := by
  simp

private theorem polygon_convex {P : Set Plane} (h : IsPolygon P) : Convex ℝ P := by
  obtain ⟨_, V, rfl⟩ := h
  exact convex_convexHull ℝ _

private theorem polygon_closed {P : Set Plane} (h : IsPolygon P) : IsClosed P := by
  obtain ⟨_, V, rfl⟩ := h
  exact (V.finite_toSet.isCompact_convexHull ℝ).isClosed

private theorem piece_subset {P : Set Plane} {F : Set (Set Plane)}
    (h : ⋃₀ F = P) {A : Set Plane} (hA : A ∈ F) : A ⊆ P := by
  rw [← h]
  exact subset_sUnion_of_mem hA

private theorem extreme_of_locally_equal {P A : Set Plane} (hP : Convex ℝ P)
    (hAP : A ⊆ P) {x : Plane} (hx : x ∈ A.extremePoints ℝ) {r : ℝ}
    (hr : 0 < r) (hlocal : P ∩ ball x r ⊆ A) : x ∈ P.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left] at hx ⊢
  refine ⟨hAP hx.1, ?_⟩
  intro u hu v hv hxuv
  rcases hxuv with ⟨a, b, ha, hb, hab, hsum⟩
  let L : ℝ := 1 + ‖u - x‖ + ‖v - x‖
  have hL : 0 < L := by dsimp [L]; positivity
  let t : ℝ := min 1 (r / (2 * L))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htr : t * (2 * L) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let near : Plane → Plane := fun w => (1 - t) • x + t • w
  have near_mem (w : Plane) (hw : w ∈ P) (hn : ‖w - x‖ < L) : near w ∈ A := by
    apply hlocal
    refine ⟨hP (hAP hx.1) hw (sub_nonneg.mpr ht₁) ht.le (by ring), ?_⟩
    have hm : near w - x = t • (w - x) := by dsimp [near]; module
    rw [mem_ball, dist_eq_norm, hm, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hn' := mul_lt_mul_of_pos_left hn ht
    nlinarith
  have hu' : near u ∈ A := near_mem u hu (by dsimp [L]; linarith [norm_nonneg (v - x)])
  have hv' : near v ∈ A := near_mem v hv (by dsimp [L]; linarith [norm_nonneg (u - x)])
  have hcomb : a • near u + b • near v = x := by
    calc
      _ = (a + b) • ((1 - t) • x) + t • (a • u + b • v) := by dsimp [near]; module
      _ = x := by rw [hab, hsum]; module
  have heq := hx.2 (near u) hu' (near v) hv' ⟨a, b, ha, hb, hab, hcomb⟩
  have hzero : t • (u - x) = 0 := by
    calc
      _ = near u - x := by dsimp [near]; module
      _ = 0 := sub_eq_zero.mpr heq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.ne')

private theorem extreme_mem_other_piece {n : ℕ} {P : Set Plane} {F : Set (Set Plane)}
    (hP : Convex ℝ P) (hF : IsDissection n P F) {A : Set Plane} (hA : A ∈ F)
    {x : Plane} (hx : x ∈ A.extremePoints ℝ) (hxp : x ∉ P.extremePoints ℝ) :
    ∃ B ∈ F, B ≠ A ∧ x ∈ B := by
  rcases hF with ⟨hfin, _, hcover, hpoly, _⟩
  by_contra! h
  let U : Set Plane := ⋃ B ∈ F \ {A}, B
  have hclosed : IsClosed U := hfin.sdiff.isClosed_biUnion fun B hB =>
    polygon_closed (hpoly B hB.1)
  have hxU : x ∉ U := by
    simp only [U, mem_iUnion, mem_sdiff, mem_singleton_iff]
    rintro ⟨B, ⟨hBF, hBA⟩, hxB⟩
    exact h B hBF hBA hxB
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hxU
  apply hxp (extreme_of_locally_equal hP (piece_subset hcover hA) hx hr ?_)
  rintro y ⟨hyP, hyball⟩
  rw [← hcover, mem_sUnion] at hyP
  obtain ⟨B, hBF, hyB⟩ := hyP
  by_cases hBA : B = A
  · simpa [hBA] using hyB
  · exact (hb hyball (mem_iUnion₂.mpr ⟨B, ⟨hBF, hBA⟩, hyB⟩)).elim

private theorem intersection_sphere_card {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hd : Disjoint (interior A) (interior B)) (c : Plane) (r : ℝ) :
    (A ∩ B ∩ sphere c r).encard ≤ 2 := by
  let T := A ∩ B ∩ sphere c r
  have hthree (x y z : Plane) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
    have hs : EuclideanGeometry.Cospherical (sphere c r) := ⟨c, r, fun _ h => h⟩
    have hi := hs.affineIndependent_of_mem_of_ne hx.2 hy.2 hz.2 hxy hxz hyz
    have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
    have hrange : range (![x, y, z] : Fin 3 → Plane) ⊆ A ∩ B := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hx.1
      · exact hy.1
      · exact hz.1
    have hc : Convex ℝ (A ∩ B) := hA.inter hB
    have hspan : affineSpan ℝ (A ∩ B) = ⊤ :=
      top_unique (ht ▸ affineSpan_mono ℝ hrange)
    have hn := hc.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
    rw [interior_inter, ← not_disjoint_iff_nonempty_inter] at hn
    exact hn hd
  by_cases hh : 1 < T.encard
  · obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.mp hh
    have hsub : T ⊆ {x, y} := by
      intro z hz
      by_contra! hz'
      rw [mem_insert_iff, mem_singleton_iff] at hz'
      exact hthree x y z hx hy hz hxy (Ne.symm (not_or.mp hz').1) (Ne.symm (not_or.mp hz').2)
    exact (encard_mono hsub).trans_eq (encard_pair hxy)
  · exact (le_of_not_gt hh).trans (by decide)
private theorem finite_cover_card_bound {X I : Type*} {F : Set I} (hF : F.Finite)
    (U : I → Set X) (k : ℕ) (hU : ∀ i ∈ F, (U i).ncard ≤ k) :
    (⋃ i ∈ F, U i).ncard ≤ F.ncard * k := by
  classical
  have h := hF.toFinset.set_ncard_biUnion_le U
  simp only [hF.mem_toFinset] at h
  refine h.trans ?_
  rw [ncard_eq_toFinset_card _ hF]
  simpa using Finset.sum_le_sum (fun i hi => hU i (hF.mem_toFinset.mp hi) :
    ∀ i ∈ hF.toFinset, (U i).ncard ≤ k)

private theorem two_spheres_card (c d : Plane) (r : ℝ) (hcd : c ≠ d)
    {S : Set Plane} (hS : S.Finite) (hs : S ⊆ sphere c r ∩ sphere d r) : S.ncard ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (two_lt_ncard_iff hS).mp h
  let C : EuclideanGeometry.Sphere Plane := ⟨c, r⟩
  let D : EuclideanGeometry.Sphere Plane := ⟨d, r⟩
  have hne : C ≠ D := fun h => hcd (congrArg EuclideanGeometry.Sphere.center h)
  exact (EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    plane_finrank hne hxy (hs hx).1 (hs hy).1 (hs hz).1
    (hs hx).2 (hs hy).2 (hs hz).2).elim hxz.symm hyz.symm

-- A tile with many circular vertices forces every congruence from it to fix the center.
private theorem fan_center_mem {n : ℕ} {P V : Set Plane} {F : Set (Set Plane)}
    {c : Plane} {r : ℝ} (hr : 0 < r) (hfV : V.Finite) (hV : V ⊆ sphere c r)
    (hlarge : n * (n * 2 + 3) < V.ncard) (hP : P = convexHull ℝ (insert c V))
    (hF : IsDissection n P F) :
    ∀ B ∈ F, c ∈ B ∧ ∀ D ∈ F, ∃ e : Plane ≃ᵢ Plane, e c = c ∧ e '' B = D := by
  classical
  obtain ⟨hfin, hn, hcover, hpoly, hcongr⟩ := hF
  have hcoverV : (⋃ A ∈ F, A ∩ V) = V := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨A, _, _, hx⟩
      exact hx
    · intro hx
      have hxp : x ∈ P := hP ▸ subset_convexHull ℝ _ (mem_insert_of_mem _ hx)
      rw [← hcover, mem_sUnion] at hxp
      obtain ⟨A, hA, hxa⟩ := hxp
      exact ⟨A, hA, hxa, hx⟩
  have hbox : P ⊆ closedBall c r := by
    rw [hP]
    apply convexHull_min _ (convex_closedBall _ _)
    rw [insert_subset_iff]
    exact ⟨mem_closedBall_self hr.le, hV.trans sphere_subset_closedBall⟩
  obtain ⟨A, hA, hmany⟩ : ∃ A ∈ F, n * 2 + 3 < (A ∩ V).ncard := by
    by_contra! h
    have hb := finite_cover_card_bound hfin (fun A => A ∩ V) (n * 2 + 3) h
    rw [hcoverV, hn] at hb
    exact (not_le_of_gt hlarge) hb
  obtain ⟨C, hC, hcC⟩ : ∃ C ∈ F, c ∈ C := by
    have hcP : c ∈ P := hP ▸ subset_convexHull ℝ _ (mem_insert _ _)
    rw [← hcover, mem_sUnion] at hcP
    exact hcP
  have fixes (B : Set Plane) (hB : B ∈ F) (e : Plane ≃ᵢ Plane)
      (he : e '' A = B) : e c = c := by
    by_contra hne
    let S := e '' (A ∩ V)
    have hSf : S.Finite := (hfV.subset inter_subset_right).image _
    have hScard : S.ncard = (A ∩ V).ncard := ncard_image_of_injective _ e.injective
    have hSB : S ⊆ B := he ▸ image_mono inter_subset_left
    have hSs : S ⊆ sphere (e c) r := by
      rw [← e.image_sphere]
      exact image_mono (inter_subset_right.trans hV)
    have hBbox : B ⊆ closedBall (e c) r := by
      rw [← he, ← e.image_closedBall]
      exact image_mono ((piece_subset hcover hA).trans hbox)
    let U : Set Plane → Set Plane := fun D => if D = B then ∅ else S ∩ D
    have hU (D : Set Plane) (hD : D ∈ F) : (U D).ncard ≤ 2 := by
      by_cases hd : D = B
      · simp [U, hd]
      · rw [show U D = S ∩ D by simp [U, hd]]
        have hbound := intersection_sphere_card
          (polygon_convex (hpoly B hB)) (polygon_convex (hpoly D hD))
          ((hcongr B hB D hD).1 (Ne.symm hd)) (e c) r
        have hf : (B ∩ D ∩ sphere (e c) r).Finite :=
          finite_of_encard_le_coe (k := 2) hbound
        have hsub : S ∩ D ⊆ B ∩ D ∩ sphere (e c) r := by
          rintro x ⟨hxS, hxD⟩
          exact ⟨⟨hSB hxS, hxD⟩, hSs hxS⟩
        exact (ncard_le_ncard hsub hf).trans (ENat.toNat_le_of_le_natCast hbound)
    have hbad := finite_cover_card_bound hfin U 2 hU
    rw [hn] at hbad
    let G := S ∩ sphere c r
    have hg : G.ncard ≤ 2 := two_spheres_card c (e c) r (Ne.symm hne)
      (hSf.subset inter_subset_left) fun _ hx => ⟨hx.2, hSs hx.1⟩
    have hcvr : S ⊆ (G ∪ {c}) ∪ ⋃ D ∈ F, U D := by
      intro x hx
      by_cases hxe : x ∈ P.extremePoints ℝ
      · have hxv := extremePoints_convexHull_subset (hP ▸ hxe)
        rcases mem_insert_iff.mp hxv with rfl | hxv
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl ⟨hx, hV hxv⟩)
      · have hxb : x ∈ B.extremePoints ℝ := by
          rw [mem_extremePoints_iff_left]
          have h := StrictConvexSpace.sphere_subset_extremePoints_closedBall (e c) hr.ne' (hSs hx)
          exact ⟨hSB hx, fun u hu v hv huv => h.2 (hBbox hu) (hBbox hv) huv⟩
        obtain ⟨D, hD, hd, hxD⟩ := extreme_mem_other_piece
          (hP ▸ convex_convexHull ℝ _) ⟨hfin, hn, hcover, hpoly, hcongr⟩ hB hxb hxe
        exact Or.inr (mem_iUnion₂.mpr ⟨D, hD, by simp [U, hd, hx, hxD]⟩)
    have hT : (⋃ D ∈ F, U D).Finite := hSf.subset (by
      rintro x hx
      obtain ⟨D, _, hD⟩ := mem_iUnion₂.mp hx
      by_cases hd : D = B <;> simp_all [U])
    have hbound := (ncard_le_ncard hcvr (((hSf.subset inter_subset_left).union (finite_singleton c)).union hT)).trans
      (ncard_union_le _ _)
    have hbound' := ncard_union_le G ({c} : Set Plane)
    simp only [ncard_singleton, hScard] at hbound hbound'
    omega
  intro B hB
  obtain ⟨f, hf⟩ := (hcongr A hA C hC).2
  have hcA : c ∈ A := by
    have h : c ∈ f '' A := hf ▸ hcC
    obtain ⟨x, hx, hx'⟩ := h
    rwa [show x = c from f.injective (hx'.trans (fixes C hC f hf).symm)] at hx
  obtain ⟨e, he⟩ := (hcongr A hA B hB).2
  refine ⟨he ▸ ⟨c, hcA, fixes B hB e he⟩, ?_⟩
  intro D hD
  obtain ⟨f, hf⟩ := (hcongr A hA D hD).2
  refine ⟨e.symm.trans f, ?_, ?_⟩
  · change f (e.symm c) = c
    rw [show e.symm c = c from e.symm_apply_eq.mpr (fixes B hB e he).symm]
    exact fixes D hD f hf
  · change (f ∘ e.symm) '' B = D
    simpa only [← he, image_image, Function.comp_apply, e.symm_apply_apply] using hf

private noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private noncomputable def ray (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem ray_coords (t : ℝ) : (ray t).re = Real.cos t ∧ (ray t).im = Real.sin t := by
  rw [ray, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  constructor
  · simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.ofReal_cos t).symm
  · simpa only [Complex.ofReal_re] using congrArg Complex.re (Complex.ofReal_sin t).symm

private theorem ray_norm (t : ℝ) : ‖ray t‖ = 1 := by
  simp [ray, Complex.norm_exp, Complex.mul_re]

private theorem ray_add (s t : ℝ) : ray (s + t) = ray s * ray t := by
  simp [ray, add_mul, Complex.exp_add]

private theorem ray_arg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (ray t).arg = t := by
  rw [ray, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

private noncomputable def raySide (t : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  Real.cos t • Complex.imLm - Real.sin t • Complex.reLm

private noncomputable def rayDot (t : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  Real.cos t • Complex.reLm + Real.sin t • Complex.imLm

private theorem raySide_apply (t : ℝ) (x : ℂ) :
    raySide t x = Real.cos t * x.im - Real.sin t * x.re := rfl

private theorem rayDot_apply (t : ℝ) (x : ℂ) :
    rayDot t x = Real.cos t * x.re + Real.sin t * x.im := rfl

private theorem raySide_ray (s t : ℝ) : raySide s (ray t) = Real.sin (t - s) := by
  rw [raySide_apply, (ray_coords t).1, (ray_coords t).2, Real.sin_sub]
  ring

private theorem rayDot_ray (s t : ℝ) : rayDot s (ray t) = Real.cos (t - s) := by
  rw [rayDot_apply, (ray_coords t).1, (ray_coords t).2, Real.cos_sub]
  ring

private theorem ray_arg_dir {x : ℂ} (_hx : x ≠ 0) : ‖x‖ • ray x.arg = x := by
  exact Complex.norm_mul_exp_arg_mul_I x

private theorem sin_nonneg_small {t : ℝ} (hl : -Real.pi < t) (hu : t < Real.pi) :
    0 ≤ Real.sin t ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra! ht
    have h' := Real.sin_pos_of_pos_of_lt_pi (show 0 < -t by linarith) (show -t < Real.pi by linarith)
    rw [Real.sin_neg] at h'
    linarith
  · intro h
    exact Real.sin_nonneg_of_nonneg_of_le_pi h hu.le

private theorem side_nonneg_iff {x : ℂ} (hx : 0 < x.re) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) : 0 ≤ raySide t x ↔ t ≤ x.arg := by
  have hne : x ≠ 0 := fun h => hx.ne' (h ▸ Complex.zero_re)
  have ha : |x.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hp := Real.pi_gt_three
  conv_lhs => rw [← ray_arg_dir hne]
  rw [map_smul, raySide_ray, smul_eq_mul, mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr hne)]
  have ⟨hal, hau⟩ := abs_lt.mp ha
  rw [sin_nonneg_small (by linarith) (by linarith)]
  exact sub_nonneg

private theorem side_nonpos_iff {x : ℂ} (hx : 0 < x.re) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1) : raySide t x ≤ 0 ↔ x.arg ≤ t := by
  have hne : x ≠ 0 := fun h => hx.ne' (h ▸ Complex.zero_re)
  have ha : |x.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hp := Real.pi_gt_three
  conv_lhs => rw [← ray_arg_dir hne]
  have ⟨hal, hau⟩ := abs_lt.mp ha
  rw [map_smul, raySide_ray, smul_eq_mul, ← neg_nonneg, ← mul_neg,
    mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr hne), ← Real.sin_neg,
    sin_nonneg_small (by linarith) (by linarith), neg_nonneg]
  exact sub_nonpos

private theorem triangle_from_sides {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    {x : ℂ} (hlo : 0 ≤ raySide a x) (hhi : raySide b x ≤ 0)
    (hd : rayDot ((a + b) / 2) x ≤ Real.cos ((b - a) / 2)) :
    x ∈ convexHull ℝ ({0, ray a, ray b} : Set ℂ) := by
  have hπ := Real.pi_gt_three
  have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let u := -(raySide b x) / Real.sin (b - a)
  let v := raySide a x / Real.sin (b - a)
  have hu : 0 ≤ u := div_nonneg (neg_nonneg.mpr hhi) hs.le
  have hv : 0 ≤ v := div_nonneg hlo hs.le
  have he : u • ray a + v • ray b = x := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, (ray_coords a).1, (ray_coords b).1]
      dsimp [u, v]
      rw [raySide_apply, raySide_apply]
      field_simp [hs.ne']
      rw [Real.sin_sub]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, (ray_coords a).2, (ray_coords b).2]
      dsimp [u, v]
      rw [raySide_apply, raySide_apply]
      field_simp [hs.ne']
      rw [Real.sin_sub]
      ring
  have hd' := congrArg (rayDot ((a + b) / 2)) he
  rw [map_add, map_smul, map_smul, rayDot_ray, rayDot_ray, smul_eq_mul, smul_eq_mul,
    show a - (a + b) / 2 = -((b-a)/2) by ring, Real.cos_neg,
    show b - (a + b) / 2 = (b-a)/2 by ring, ← add_mul] at hd'
  have hc : 0 < Real.cos ((b - a) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have huv : u + v ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos hc (sub_pos.mpr h)]
  let T := convexHull ℝ ({0, ray a, ray b} : Set ℂ)
  have hT : Convex ℝ T := convex_convexHull ℝ _
  have h0 : (0 : ℂ) ∈ T := subset_convexHull ℝ _ (by simp)
  have h1 : ray a ∈ T := subset_convexHull ℝ _ (by simp)
  have h2 : ray b ∈ T := subset_convexHull ℝ _ (by simp)
  by_cases hv' : v = 1
  · have hu' : u = 0 := by linarith
    simpa [← he, hv', hu'] using h2
  · have hv1 : 0 < 1 - v := by
      have : v < 1 := lt_of_le_of_ne (by linarith) hv'
      linarith
    let w := u / (1 - v)
    have hw : 0 ≤ w := div_nonneg hu hv1.le
    have hw' : w ≤ 1 := (div_le_one hv1).mpr (by linarith)
    have h1' : w • ray a ∈ T := by
      simpa using hT h0 h1 (sub_nonneg.mpr hw') hw (show (1-w)+w=1 by ring)
    have hx := hT h1' h2 hv1.le hv (show (1-v)+v=1 by ring)
    rw [smul_smul, show (1 - v) * w = u by dsimp [w]; field_simp [hv1.ne'], he] at hx
    exact hx
-- The consecutive chords of a circular arc bound the triangles of the fan.
private noncomputable def gridAngle (m i : ℕ) : ℝ := i / (m : ℝ)

private noncomputable def gridPoints (m a b : ℕ) : Set ℂ :=
  (fun i => ray (gridAngle m i)) '' Icc a b

private noncomputable def sector (m a b : ℕ) : Set ℂ :=
  convexHull ℝ (insert 0 (gridPoints m a b))

private theorem gridAngle_le {m i j : ℕ} (h : i ≤ j) :
    gridAngle m i ≤ gridAngle m j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem gridAngle_lt {m i j : ℕ} (hm : 0 < m) (h : i < j) :
    gridAngle m i < gridAngle m j :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

private theorem gridAngle_mem {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    gridAngle m i ∈ Icc (0 : ℝ) 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact ⟨by unfold gridAngle; positivity, (div_le_one hm').mpr (by exact_mod_cast hi)⟩

private theorem sector_has_ray {m a b i : ℕ} (hi : i ∈ Icc a b) :
    ray (gridAngle m i) ∈ sector m a b :=
  subset_convexHull ℝ _ (Or.inr ⟨i, hi, rfl⟩)

private theorem linear_bound_on_sector {m a b : ℕ} (L : ℂ →ₗ[ℝ] ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ Icc a b, L (ray (gridAngle m i)) ≤ c) :
    ∀ x ∈ sector m a b, L x ≤ c := by
  apply convexHull_min _ ((convex_Iic c).linear_preimage L)
  rintro x (rfl | ⟨i, hi, rfl⟩)
  · simpa
  · exact h i hi

private theorem sector_side_bounds {m a b : ℕ} (hm : 0 < m) (hb : b ≤ m) {x : ℂ}
    (hx : x ∈ sector m a b) :
    0 ≤ raySide (gridAngle m a) x ∧ raySide (gridAngle m b) x ≤ 0 := by
  constructor
  · have h := linear_bound_on_sector (-raySide (gridAngle m a)) (c := 0) le_rfl ?_ x hx
    · simpa using h
    · intro i hi
      have hp := Real.pi_gt_three
      have hai := gridAngle_le (m := m) hi.1
      have hia := gridAngle_mem hm (hi.2.trans hb)
      have haa := gridAngle_mem hm (hi.1.trans (hi.2.trans hb))
      simpa [raySide_ray] using (Real.sin_nonneg_of_nonneg_of_le_pi
        (x := gridAngle m i - gridAngle m a) (by linarith) (by linarith [hia.2, haa.1]))
  · apply linear_bound_on_sector (raySide (gridAngle m b)) le_rfl _ x hx
    intro i hi
    rw [raySide_ray, show gridAngle m i - gridAngle m b = -(gridAngle m b - gridAngle m i) by ring, Real.sin_neg]
    have hp := Real.pi_gt_three
    have hib := gridAngle_le (m := m) hi.2
    have hia := gridAngle_mem hm (hi.2.trans hb)
    have hba := gridAngle_mem hm hb
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith [hba.2, hia.1]))

private theorem sector_re_pos {m a b : ℕ} (hm : 0 < m) (hb : b ≤ m) {x : ℂ}
    (hx : x ∈ sector m a b) (hne : x ≠ 0) : 0 < x.re := by
  let S : Set ℂ := {z | z = 0 ∨ 0 < z.re}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · simp [S]
    · rcases hb.eq_or_lt with rfl | hb
      · simp [S]
      · exact Or.inr (by simpa using mul_pos hb hv)
    · rcases ha.eq_or_lt with rfl | ha
      · simp [S]
      · exact Or.inr (by simpa using mul_pos ha hu)
    · right
      simp only [Complex.add_re, Complex.smul_re]
      rcases ha.eq_or_lt with rfl | ha
      · simpa using mul_pos (show 0 < b by linarith) hv
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb hv.le)
  have hsub : sector m a b ⊆ S := by
    apply convexHull_min _ hS
    rintro y (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · right
      rw [(ray_coords _).1]
      have ht := gridAngle_mem hm (hi.2.trans hb)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three],
        by linarith [ht.2, Real.pi_gt_three]⟩
  exact (hsub hx).resolve_left hne

private theorem sector_arg_bounds {m a b : ℕ} (hm : 0 < m) (hab : a ≤ b) (hb : b ≤ m)
    {x : ℂ} (hx : x ∈ sector m a b) (hne : x ≠ 0) :
    x.arg ∈ Icc (gridAngle m a) (gridAngle m b) := by
  obtain ⟨hl, hr⟩ := sector_side_bounds hm hb hx
  obtain ⟨ha₀, ha₁⟩ := gridAngle_mem hm (hab.trans hb)
  obtain ⟨hb₀, hb₁⟩ := gridAngle_mem hm hb
  have hx₀ := sector_re_pos hm hb hx hne
  exact ⟨(side_nonneg_iff hx₀ ha₀ ha₁).mp hl, (side_nonpos_iff hx₀ hb₀ hb₁).mp hr⟩

private theorem fan_triangle_cover {m j : ℕ} (hm : 0 < m) (hj : j < m)
    {x : ℂ} (hx : x ∈ sector m 0 m) (hne : x ≠ 0)
    (hxj : x.arg ∈ Icc (gridAngle m j) (gridAngle m (j + 1))) :
    x ∈ convexHull ℝ ({0, ray (gridAngle m j), ray (gridAngle m (j + 1))} : Set ℂ) := by
  let a := gridAngle m j
  let b := gridAngle m (j + 1)
  have hab : a < b := gridAngle_lt hm (by omega)
  obtain ⟨ha, ha'⟩ := gridAngle_mem hm hj.le
  obtain ⟨hb', hb⟩ := gridAngle_mem hm (show j+1 ≤ m by omega)
  have hx₀ := sector_re_pos hm le_rfl hx hne
  apply triangle_from_sides ha hb hab
    ((side_nonneg_iff hx₀ ha ha').mpr hxj.1)
    ((side_nonpos_iff hx₀ hb' hb).mpr hxj.2)
  refine linear_bound_on_sector (rayDot ((a+b)/2))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
    ?_ x hx
  intro i hi
  rw [rayDot_ray, ← Real.cos_abs (gridAngle m i - (a+b)/2)]
  have ht := gridAngle_mem hm hi.2
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, Real.pi_gt_three])
  by_cases hij : i ≤ j
  · have hia : gridAngle m i ≤ a := gridAngle_le hij
    linarith [neg_le_abs (gridAngle m i - (a+b)/2)]
  · have hib : b ≤ gridAngle m i := gridAngle_le (by omega)
    linarith [le_abs_self (gridAngle m i - (a+b)/2)]

private theorem grid_locate {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ j < m, t ∈ Icc (gridAngle m j) (gridAngle m (j+1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases ht' : t = 1
  · refine ⟨m-1, by omega, ?_, ?_⟩
    · exact (gridAngle_mem hm (by omega : m-1 ≤ m)).2.trans_eq ht'.symm
    · rw [show m - 1 + 1 = m by omega, ht', gridAngle, div_self hm'.ne']
  · let j := ⌊t * m⌋₊
    have hj₁ := Nat.floor_le (mul_nonneg ht.1 hm'.le)
    have hj : j < m := by
      have hp : (j : ℝ) < m := hj₁.trans_lt (by
        have h := mul_lt_mul_of_pos_right (lt_of_le_of_ne ht.2 ht') hm'
        simpa using h)
      exact_mod_cast hp
    refine ⟨j, hj, (div_le_iff₀ hm').mpr hj₁, (le_div_iff₀ hm').mpr ?_⟩
    exact (Nat.lt_floor_add_one (t * m)).le.trans_eq (by push_cast; rfl)
private theorem sector_interior {m a b : ℕ} (hm : 0 < m) (hab : a < b) (hb : b ≤ m) :
    (interior (sector m a b)).Nonempty := by
  have ha := gridAngle_mem hm (hab.le.trans hb)
  have hb' := gridAngle_mem hm hb
  have hab' := gridAngle_lt (m := m) hm hab
  have hsin : 0 < Real.sin (gridAngle m b - gridAngle m a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three, ha.1, hb'.2])
  let u := ray (gridAngle m a)
  let v := ray (gridAngle m b)
  have hu : u ∈ sector m a b := sector_has_ray ⟨le_rfl, hab.le⟩
  have hv : v ∈ sector m a b := sector_has_ray ⟨hab.le, le_rfl⟩
  have h0 : 0 ∈ sector m a b := subset_convexHull ℝ _ (Or.inl rfl)
  have hu' : u ≠ 0 := by intro h; have hn := ray_norm (gridAngle m a); simp [u, h] at hn
  have hin : LinearIndependent ℝ (![u, v] : Fin 2 → ℂ) := by
    rw [LinearIndependent.pair_iffₛ]
    intro s t s' t' h
    have h' := congrArg (raySide (gridAngle m a)) h
    simp only [map_add, map_smul, u, v, raySide_ray, sub_self, Real.sin_zero, smul_eq_mul,
      mul_zero, zero_add] at h'
    have ht : t = t' := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t-t') * Real.sin (gridAngle m b-gridAngle m a) = 0 by linarith)).resolve_right hsin.ne')
    subst t'
    have h'' : (s-s') • u = 0 := by rw [sub_smul, sub_eq_zero]; exact add_right_cancel h
    exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp h'').resolve_right hu'), rfl⟩
  apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
  have ht := hin.span_eq_top_of_card_eq_finrank (by simp : Fintype.card (Fin 2) = Module.finrank ℝ ℂ)
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ h0⟩).mp
  apply top_unique
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hp : ∀ z ∈ sector m a b, z ∈ (affineSpan ℝ (sector m a b)).direction := by
    intro z hz
    simpa using (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hz)
      (subset_affineSpan ℝ _ h0))
  fin_cases i
  · exact hp _ hu
  · exact hp _ hv

private theorem sector_polygon {m a b : ℕ} (hm : 0 < m) (hab : a < b) (hb : b ≤ m) :
    IsPolygon (toPlane '' sector m a b) := by
  have hfin : (insert 0 (gridPoints m a b)).Finite := ((finite_Icc a b).image _).insert _
  refine ⟨?_, (hfin.image toPlane).toFinset, ?_⟩
  · change (interior (toPlane.toHomeomorph '' sector m a b)).Nonempty
    rw [← toPlane.toHomeomorph.image_interior]
    exact (sector_interior hm hab hb).image _
  · rw [Finite.coe_toFinset]
    exact toPlane.toLinearMap.image_convexHull _

private noncomputable def spin (t : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z => ray t * z
      invFun := fun z => ray (-t) * z
      left_inv := fun z => by dsimp; rw [← mul_assoc, ← ray_add, neg_add_cancel, show ray 0 = 1 by simp [ray], one_mul]
      right_inv := fun z => by dsimp; rw [← mul_assoc, ← ray_add, add_neg_cancel, show ray 0 = 1 by simp [ray], one_mul]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp [Complex.real_smul]; ring }
  norm_map' := fun z => by change ‖ray t * z‖ = ‖z‖; rw [norm_mul, ray_norm, one_mul]

private theorem spin_sector (m a b : ℕ) :
    spin (gridAngle m a) '' sector m 0 b = sector m a (a+b) := by
  have hgrid (i : ℕ) : gridAngle m a + gridAngle m i = gridAngle m (a+i) := by
    unfold gridAngle
    push_cast
    ring
  have he : spin (gridAngle m a) '' gridPoints m 0 b = gridPoints m a (a+b) := by
    ext z
    simp only [gridPoints, image_image, mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a+i, ⟨by omega, by have := hi.2; omega⟩, by
        change ray (gridAngle m (a+i)) = ray (gridAngle m a) * ray (gridAngle m i)
        rw [← hgrid, ray_add]⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i-a, ⟨Nat.zero_le _, by have := hi.2; omega⟩, ?_⟩
      have h := Nat.add_sub_of_le hi.1
      change ray (gridAngle m a) * ray (gridAngle m (i-a)) = ray (gridAngle m i)
      rw [← ray_add, hgrid, show a + (i-a) = i by omega]
  unfold sector
  have hmap := (spin (gridAngle m a)).toLinearMap.image_convexHull (insert 0 (gridPoints m 0 b))
  change spin (gridAngle m a) '' convexHull ℝ (insert 0 (gridPoints m 0 b)) =
    convexHull ℝ (spin (gridAngle m a) '' insert 0 (gridPoints m 0 b)) at hmap
  rw [hmap, image_insert_eq, map_zero, he]

private theorem side_surjective (t : ℝ) : Function.Surjective (raySide t) := by
  intro y
  refine ⟨y • ray (t + Real.pi / 2), ?_⟩
  rw [map_smul, raySide_ray, show t + Real.pi / 2 - t = Real.pi / 2 by ring,
    Real.sin_pi_div_two, smul_eq_mul, mul_one]

private theorem sector_interior_arg {m a b : ℕ} (hm : 0 < m) (hab : a ≤ b) (hb : b ≤ m)
    {x : ℂ} (hx : x ∈ interior (sector m a b)) :
    x.arg ∈ Ioo (gridAngle m a) (gridAngle m b) := by
  have hbds (z : ℂ) (hz : z ∈ sector m a b) := sector_side_bounds hm hb hz
  have hp : 0 < raySide (gridAngle m a) x := by
    have hsub : sector m a b ⊆ (raySide (gridAngle m a)) ⁻¹' Ici 0 := fun z hz => (hbds z hz).1
    have h := (raySide (gridAngle m a)).isOpenMap_of_finiteDimensional
      (side_surjective _) |>.interior_preimage_subset_preimage_interior (interior_mono hsub hx)
    simpa [mem_preimage] using h
  have hn : raySide (gridAngle m b) x < 0 := by
    have hsub : sector m a b ⊆ (raySide (gridAngle m b)) ⁻¹' Iic 0 := fun z hz => (hbds z hz).2
    have h := (raySide (gridAngle m b)).isOpenMap_of_finiteDimensional
      (side_surjective _) |>.interior_preimage_subset_preimage_interior (interior_mono hsub hx)
    simpa [mem_preimage] using h
  have hne : x ≠ 0 := by rintro rfl; simp at hp
  have hx' := sector_re_pos hm hb (interior_subset hx) hne
  obtain ⟨ha, ha'⟩ := gridAngle_mem hm (hab.trans hb)
  obtain ⟨hb', hb''⟩ := gridAngle_mem hm hb
  exact ⟨lt_of_not_ge fun h => (not_le_of_gt hp) ((side_nonpos_iff hx' ha ha').mpr h),
    lt_of_not_ge fun h => (not_le_of_gt hn) ((side_nonneg_iff hx' hb' hb'').mpr h)⟩

private theorem sector_mono {m a b c d : ℕ} (hca : c ≤ a) (hbd : b ≤ d) :
    sector m a b ⊆ sector m c d :=
  convexHull_mono (insert_subset_insert (image_mono (Icc_subset_Icc hca hbd)))

private theorem candidate_dissection {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    IsDissection n (toPlane '' sector (n*k) 0 (n*k))
      (range (fun i : Fin n => toPlane '' sector (n*k) (i*k) ((i+1)*k))) := by
  classical
  let m := n*k
  have hm : 0 < m := Nat.mul_pos hn hk
  let A : Fin n → Set ℂ := fun i => sector m (i*k) ((i+1)*k)
  let F : Fin n → Set Plane := fun i => toPlane '' A i
  have hidx (i : Fin n) : (i.val+1)*k ≤ m := Nat.mul_le_mul_right _ i.isLt
  have hlt (i : Fin n) : i.val*k < (i.val+1)*k := Nat.mul_lt_mul_of_pos_right (by omega) hk
  have hpoly (i : Fin n) : IsPolygon (F i) := sector_polygon hm (hlt i) (hidx i)
  have hint (i : Fin n) {z : Plane} (hz : z ∈ interior (F i)) :
      (toPlane.symm z).arg ∈ Ioo (gridAngle m (i*k)) (gridAngle m ((i+1)*k)) := by
    have hz' : toPlane.symm z ∈ interior (A i) := by
      change z ∈ interior (toPlane.toHomeomorph '' A i) at hz
      rw [← toPlane.toHomeomorph.image_interior] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simpa using hx
    exact sector_interior_arg hm (hlt i).le (hidx i) hz'
  have hdisj (i j : Fin n) (h : i ≠ j) : Disjoint (interior (F i)) (interior (F j)) := by
    rw [disjoint_left]
    intro z hi hj
    have hi := hint i hi
    have hj := hint j hj
    rcases lt_or_gt_of_ne h with hij | hji
    · have hb := gridAngle_le (m := m) (Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hij))
      exact (not_lt_of_ge hb) (hj.1.trans hi.2)
    · have hb := gridAngle_le (m := m) (Nat.mul_le_mul_right k (show j.val+1 ≤ i.val from hji))
      exact (not_lt_of_ge hb) (hi.1.trans hj.2)
  have hFi : Function.Injective F := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    rw [← hij, disjoint_self] at hd
    exact (hpoly i).1.ne_empty hd
  refine ⟨finite_range F, (ncard_range_of_injective hFi).trans (by simp), ?_, ?_, ?_⟩
  · rw [sUnion_range]
    ext z
    constructor
    · intro hz
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact ⟨x, sector_mono (Nat.zero_le _) (hidx i) hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases h0 : x = 0
      · subst x
        exact mem_iUnion.mpr ⟨⟨0, hn⟩, 0, subset_convexHull ℝ _ (Or.inl rfl), rfl⟩
      · have hangle := sector_arg_bounds hm (Nat.zero_le m) (le_refl m) hx h0
        have hangle' : x.arg ∈ Icc 0 1 := by simpa [gridAngle, Nat.ne_of_gt hm] using hangle
        obtain ⟨j, hj, hjx⟩ := grid_locate hm hangle'
        let i : Fin n := ⟨j/k, (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [m, mul_comm] using hj)⟩
        have hlo : i.val*k ≤ j := Nat.div_mul_le_self _ _
        have hhi : j+1 ≤ (i.val+1)*k := by
          have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (j/k))
          simpa [i, Nat.succ_eq_add_one, Nat.add_one_le_iff] using h
        refine mem_iUnion.mpr ⟨i, x, ?_, rfl⟩
        refine convexHull_mono ?_ (fan_triangle_cover hm hj hx h0 hjx)
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨Or.inl rfl, Or.inr ⟨j, ⟨hlo, by omega⟩, rfl⟩,
          Or.inr ⟨j+1, ⟨by omega, hhi⟩, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact hpoly i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨fun hn => hdisj i j (fun h => hn (congrArg F h)), ?_⟩
    let E (l : Fin n) : ℂ ≃ₗᵢ[ℝ] Plane := (spin (gridAngle m (l*k))).trans toPlane
    have hE (l : Fin n) : E l '' sector m 0 k = F l := by
      change (toPlane ∘ spin (gridAngle m (l*k))) '' _ = _
      have hh := image_image (f := spin (gridAngle m (l*k))) (g := toPlane) (s := sector m 0 k)
      change toPlane '' (spin (gridAngle m (l*k)) '' sector m 0 k) =
        (toPlane ∘ spin (gridAngle m (l*k))) '' sector m 0 k at hh
      rw [← hh, spin_sector]
      simp only [F, A, Nat.add_mul, one_mul]
    let e := (E i).symm.trans (E j)
    refine ⟨e.toIsometryEquiv, ?_⟩
    change (E j ∘ (E i).symm) '' F i = F j
    rw [← hE i, ← hE j]
    simp only [image_image, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem polygon_closure_interior {A : Set Plane} (hA : IsPolygon A) :
    closure (interior A) = A := by
  rw [(polygon_convex hA).closure_interior_eq_closure_of_nonempty_interior hA.1,
    (polygon_closed hA).closure_eq]

private theorem polygon_eq_of_subset_volume {A B : Set Plane} (hA : IsPolygon A) (hB : IsPolygon B)
    (hAB : A ⊆ B) (hvol : volume A = volume B) : A = B := by
  have hcomp : IsCompact A := by
    obtain ⟨_, V, rfl⟩ := hA
    exact V.finite_toSet.isCompact_convexHull _
  by_contra hne
  have hd : (interior B \ A).Nonempty := by
    by_contra! h
    have hsub : interior B ⊆ A := fun x hx => by
      by_contra hx'
      have hx'' : x ∈ interior B \ A := ⟨hx, hx'⟩
      simp [h] at hx''
    exact hne (hAB.antisymm (by
      rw [← polygon_closure_interior hB]
      exact closure_minimal hsub (polygon_closed hA)))
  have hpos : 0 < volume (interior B \ A) :=
    (isOpen_interior.sdiff (polygon_closed hA)).measure_pos _ hd
  have hlt : volume A < volume A + volume (interior B \ A) :=
    ENNReal.lt_add_right hcomp.measure_ne_top hpos.ne'
  have hle : volume A + volume (interior B \ A) ≤ volume B := by
    have hdisj : Disjoint A (interior B \ A) := disjoint_left.mpr fun _ ha hb => hb.2 ha
    rw [← measure_union hdisj
      ((isOpen_interior.sdiff (polygon_closed hA)).measurableSet)]
    exact measure_mono (union_subset hAB (sdiff_subset.trans interior_subset))
  rw [← hvol] at hle
  exact hlt.not_ge hle

private theorem fixed_isometry_volume {A B : Set Plane} (hA : IsPolygon A)
    (e : Plane ≃ᵢ Plane) (h0 : e 0 = 0) (he : e '' A = B) :
    volume A = volume B := by
  let L := e.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hL (x : Plane) : L x = e x := by
    have h := e.toRealAffineIsometryEquiv.map_vsub x 0
    change L (x - 0) = e x - e 0 at h
    simpa [h0] using h
  have hpre : L ⁻¹' B = A := by
    rw [← he]
    exact congrArg (fun g : Plane → Plane => g ⁻¹' (e '' A)) (funext hL) |>.trans
      (e.injective.preimage_image A)
  have h := L.measurePreserving.measure_preimage
    ((show MeasurableSet B from he ▸
      (e.toHomeomorph.isClosedMap _ (polygon_closed hA)).measurableSet).nullMeasurableSet)
  simpa [hpre] using h

private theorem dissection_piece_volume {n : ℕ} {P : Set Plane} {F : Set (Set Plane)}
    (hF : IsDissection n P F)
    (hfix : ∀ A ∈ F, ∀ B ∈ F, ∃ e : Plane ≃ᵢ Plane, e 0 = 0 ∧ e '' A = B)
    {A : Set Plane} (hA : A ∈ F) : volume P = (n : ℝ≥0∞) * volume A := by
  classical
  obtain ⟨hfin, hn, hcov, hpoly, hpair⟩ := hF
  have hmeasure : ∀ B ∈ F, MeasurableSet B := fun B hB => (polygon_closed (hpoly B hB)).measurableSet
  have had : Set.Pairwise F (AEDisjoint (volume : Measure Plane)) := by
    intro B hB C hC hne
    have hi := (hpair B hB C hC).1 hne
    have hnB := (polygon_convex (hpoly B hB)).addHaar_frontier volume
    have hnC := (polygon_convex (hpoly C hC)).addHaar_frontier volume
    have hsub : B ∩ C ⊆ frontier B ∪ frontier C := by
      rintro x ⟨hxB, hxC⟩
      by_cases hb : x ∈ interior B
      · exact Or.inr ⟨subset_closure hxC, (disjoint_left.mp hi hb ·)⟩
      · exact Or.inl ⟨subset_closure hxB, hb⟩
    exact measure_mono_null hsub (measure_union_null hnB hnC)
  rw [← hcov, sUnion_eq_biUnion]
  have h := measure_biUnion_finset₀ (μ := volume) (s := hfin.toFinset) (f := id)
    (fun B hB C hC hBC => had (hfin.mem_toFinset.mp hB) (hfin.mem_toFinset.mp hC) hBC) (fun B hB => (hmeasure B (hfin.mem_toFinset.mp hB)).nullMeasurableSet)
  simp only [hfin.mem_toFinset, id_eq] at h
  rw [h]
  have hvol (B : Set Plane) (hB : B ∈ hfin.toFinset) : volume B = volume A := by
    obtain ⟨e, hef, he⟩ := hfix A hA B (hfin.mem_toFinset.mp hB)
    exact (fixed_isometry_volume (hpoly A hA) e hef he).symm
  rw [Finset.sum_congr rfl hvol, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hn, nsmul_eq_mul]
private noncomputable def bearing (x : Plane) : ℝ := (toPlane.symm x).arg

private noncomputable def cutSide (t : ℝ) : Plane →ₗ[ℝ] ℝ :=
  (raySide t).comp toPlane.symm.toLinearMap

private theorem cutSide_nonneg {x : Plane} (hx : 0 < (toPlane.symm x).re) {t : ℝ}
    (ht : t ∈ Icc 0 1) : 0 ≤ cutSide t x ↔ t ≤ bearing x :=
  side_nonneg_iff hx ht.1 ht.2

private theorem cutSide_nonpos {x : Plane} (hx : 0 < (toPlane.symm x).re) {t : ℝ}
    (ht : t ∈ Icc 0 1) : cutSide t x ≤ 0 ↔ bearing x ≤ t :=
  side_nonpos_iff hx ht.1 ht.2

private theorem cutSide_open (t : ℝ) : IsOpenMap (cutSide t) :=
  (cutSide t).isOpenMap_of_finiteDimensional ((side_surjective t).comp toPlane.symm.surjective)

private structure Bounds (A : Set Plane) where
  lo : ℝ
  hi : ℝ
  hlo : lo ∈ Icc 0 1
  hhi : hi ∈ Icc 0 1
  low : ∃ x ∈ A, x ≠ 0 ∧ bearing x = lo
  high : ∃ x ∈ A, x ≠ 0 ∧ bearing x = hi
  closedBounds : ∀ x ∈ A, x ≠ 0 → bearing x ∈ Icc lo hi
  openBounds : ∀ x ∈ interior A, x ≠ 0 ∧ bearing x ∈ Ioo lo hi

private theorem polygon_bounds {A : Set Plane} (hA : IsPolygon A)
    (hpos : ∀ x ∈ A, x ≠ 0 → 0 < (toPlane.symm x).re)
    (hangle : ∀ x ∈ A, x ≠ 0 → bearing x ∈ Icc 0 1) : Nonempty (Bounds A) := by
  classical
  obtain ⟨hAi, V, hV⟩ := hA
  have hv (v : Plane) (hv : v ∈ V) : v ∈ A := hV ▸ subset_convexHull ℝ _ hv
  have hne : (V.erase 0).Nonempty := by
    by_contra h
    have hsub : A ⊆ {0} := by
      rw [hV]
      apply convexHull_min _ (convex_singleton _)
      intro v hv
      by_contra hve
      exact h ⟨v, Finset.mem_erase.mpr ⟨hve, hv⟩⟩
    obtain ⟨x, hx⟩ := hAi
    have hx' : x ∈ interior ({0} : Set Plane) := interior_mono hsub hx
    simp at hx'
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (V.erase 0) bearing hne
  obtain ⟨v, hv', hmax⟩ := Finset.exists_max_image (V.erase 0) bearing hne
  have huA := hv u (Finset.mem_of_mem_erase hu)
  have hvA := hv v (Finset.mem_of_mem_erase hv')
  have hu0 := (Finset.mem_erase.mp hu).1
  have hv0 := (Finset.mem_erase.mp hv').1
  let a := bearing u
  let b := bearing v
  have ha : a ∈ Icc 0 1 := hangle u huA hu0
  have hb : b ∈ Icc 0 1 := hangle v hvA hv0
  have hl : A ⊆ cutSide a ⁻¹' Ici 0 := by
    rw [hV]
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).linear_preimage _)
    intro x hx
    change 0 ≤ cutSide a x
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact (cutSide_nonneg (hpos x (hv x hx) hx0) ha).mpr (hmin x (Finset.mem_erase.mpr ⟨hx0, hx⟩))
  have hr : A ⊆ cutSide b ⁻¹' Iic 0 := by
    rw [hV]
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).linear_preimage _)
    intro x hx
    change cutSide b x ≤ 0
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact (cutSide_nonpos (hpos x (hv x hx) hx0) hb).mpr (hmax x (Finset.mem_erase.mpr ⟨hx0, hx⟩))
  refine ⟨⟨a, b, ha, hb, ⟨u, huA, hu0, rfl⟩, ⟨v, hvA, hv0, rfl⟩, ?_, ?_⟩⟩
  · intro x hx hx0
    exact ⟨(cutSide_nonneg (hpos x hx hx0) ha).mp (hl hx),
      (cutSide_nonpos (hpos x hx hx0) hb).mp (hr hx)⟩
  · intro x hx
    have hp : 0 < cutSide a x := by
      simpa using (cutSide_open a).interior_preimage_subset_preimage_interior (interior_mono hl hx)
    have hn : cutSide b x < 0 := by
      simpa using (cutSide_open b).interior_preimage_subset_preimage_interior (interior_mono hr hx)
    have hx0 : x ≠ 0 := by intro h; simp [h] at hp
    have hx' := hpos x (interior_subset hx) hx0
    exact ⟨hx0, lt_of_not_ge (fun h => hp.not_ge ((cutSide_nonpos hx' ha).mpr h)),
      lt_of_not_ge (fun h => hn.not_ge ((cutSide_nonneg hx' hb).mpr h))⟩

private theorem interior_bearing {A : Set Plane} (hA : IsPolygon A)
    (hpos : ∀ x ∈ A, x ≠ 0 → 0 < (toPlane.symm x).re) (B : Bounds A)
    {t : ℝ} (ht : t ∈ Ioo B.lo B.hi) :
    ∃ x ∈ interior A, x ≠ 0 ∧ bearing x = t := by
  obtain ⟨u, hu, hu0, hue⟩ := B.low
  obtain ⟨v, hv, hv0, hve⟩ := B.high
  have ht' : t ∈ Icc 0 1 := ⟨B.hlo.1.trans ht.1.le, ht.2.le.trans B.hhi.2⟩
  have hul : cutSide t u < 0 := lt_of_not_ge fun h =>
    (ht.1.not_ge) (hue ▸ (cutSide_nonneg (hpos u hu hu0) ht').mp h)
  have hvr : 0 < cutSide t v := lt_of_not_ge fun h =>
    (ht.2.not_ge) (hve ▸ (cutSide_nonpos (hpos v hv hv0) ht').mp h)
  have hcont : Continuous (cutSide t) := (cutSide t).continuous_of_finiteDimensional
  obtain ⟨p, hp', hp⟩ := _root_.mem_closure_iff.mp ((polygon_closure_interior hA).symm ▸ hu)
    (cutSide t ⁻¹' Iio 0) (isOpen_Iio.preimage hcont) hul
  obtain ⟨q, hq', hq⟩ := _root_.mem_closure_iff.mp ((polygon_closure_interior hA).symm ▸ hv)
    (cutSide t ⁻¹' Ioi 0) (isOpen_Ioi.preimage hcont) hvr
  have hp'' : cutSide t p < 0 := hp'
  have hq'' : 0 < cutSide t q := hq'
  have hc := ((polygon_convex hA).interior.linear_image (cutSide t)).ordConnected
  have hzero : (0 : ℝ) ∈ cutSide t '' interior A :=
    hc.out (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) ⟨hp''.le, hq''.le⟩
  obtain ⟨z, hz, hze⟩ := hzero
  obtain ⟨hz0, _⟩ := B.openBounds z hz
  have hzr := hpos z (interior_subset hz) hz0
  exact ⟨z, hz, hz0,
    ((cutSide_nonpos hzr ht').mp hze.le).antisymm ((cutSide_nonneg hzr ht').mp hze.ge)⟩

private theorem same_bearing_meets {A B : Set Plane} (hA : IsPolygon A)
    (hB : IsPolygon B) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {x y : Plane} (hx : x ∈ interior A) (hy : y ∈ B) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hangle : bearing x = bearing y) : ¬ Disjoint (interior A) (interior B) := by
  intro hdisj
  have hb : B ⊆ (interior A)ᶜ := by
    rw [← polygon_closure_interior hB]
    exact closure_minimal (fun z hz hz' => disjoint_left.mp hdisj hz' hz) isOpen_interior.isClosed_compl
  let v := toPlane (ray (bearing x))
  have hx' : ‖x‖ • v = x := by
    have h := congrArg toPlane (ray_arg_dir (x := toPlane.symm x) (by simpa using hx0))
    rw [map_smul, toPlane.apply_symm_apply, toPlane.symm.norm_map] at h
    exact h
  have hy' : ‖y‖ • v = y := by
    have h := congrArg toPlane (ray_arg_dir (x := toPlane.symm y) (by simpa using hy0))
    rw [map_smul, toPlane.apply_symm_apply, toPlane.symm.norm_map] at h
    change ‖y‖ • toPlane (ray (bearing y)) = y at h
    rw [← hangle] at h
    exact h
  let r := min ‖x‖ ‖y‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hy0)
  have hrx : r ≤ ‖x‖ := min_le_left _ _
  have hry : r ≤ ‖y‖ := min_le_right _ _
  have hAx : r • v ∈ interior A := by
    have h := (polygon_convex hA).combo_self_interior_mem_interior h0A hx
      (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hx0)).mpr hrx))
      (div_pos hr (norm_pos_iff.mpr hx0)) (by ring : 1-r/‖x‖+r/‖x‖=1)
    rw [smul_zero, zero_add] at h
    have heq : (r / ‖x‖) • x = r • v := by
      calc
        _ = (r / ‖x‖) • (‖x‖ • v) := congrArg ((r / ‖x‖) • ·) hx'.symm
        _ = _ := by rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
    exact heq ▸ h
  have hBy : r • v ∈ B := by
    have h := (polygon_convex hB) h0B hy
      (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hy0)).mpr hry))
      (div_nonneg hr.le (norm_nonneg _)) (by ring : 1-r/‖y‖+r/‖y‖=1)
    rw [smul_zero, zero_add] at h
    have heq : (r / ‖y‖) • y = r • v := by
      calc
        _ = (r / ‖y‖) • (‖y‖ • v) := congrArg ((r / ‖y‖) • ·) hy'.symm
        _ = _ := by rw [smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
    exact heq ▸ h
  exact hb hBy hAx

private theorem piece_contains_between {n : ℕ} {P : Set Plane} {F : Set (Set Plane)}
    (hF : IsDissection n P F) (hc : ∀ A ∈ F, (0 : Plane) ∈ A)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (toPlane.symm x).re)
    {A : Set Plane} (hA : A ∈ F) (D : Bounds A) {x : Plane}
    (hx : x ∈ P) (hx0 : x ≠ 0) (hx' : bearing x ∈ Ioo D.lo D.hi) : x ∈ A := by
  obtain ⟨_, _, hcover, hpol, hcongr⟩ := hF
  obtain ⟨y, hy, hy0, hy'⟩ := interior_bearing (hpol A hA)
    (fun z hz hz0 => hpos z (piece_subset hcover hA hz) hz0) D hx'
  rw [← hcover, mem_sUnion] at hx
  obtain ⟨B, hB, hxB⟩ := hx
  have hBA : B = A := by
    by_contra h
    exact same_bearing_meets (hpol A hA) (hpol B hB) (hc A hA) (hc B hB)
      hy hxB hy0 hx0 hy' ((hcongr A hA B hB).1 (Ne.symm h))
  simpa [hBA] using hxB
-- Compare the first tile where two radial dissections differ.
private theorem no_first_difference {n : ℕ} {P : Set Plane} {F G : Set (Set Plane)}
    (hF : IsDissection n P F) (hG : IsDissection n P G)
    (hcF : ∀ A ∈ F, (0 : Plane) ∈ A) (hcG : ∀ A ∈ G, (0 : Plane) ∈ A)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (toPlane.symm x).re)
    (hvolume : ∀ A ∈ F, ∀ B ∈ G, volume A = volume B)
    (l : Set Plane → ℝ) (boundsF : ∀ A ∈ F, Bounds A) (boundsG : ∀ B ∈ G, Bounds B)
    (hlF : ∀ A (h : A ∈ F), (boundsF A h).lo = l A)
    (hlG : ∀ B (h : B ∈ G), (boundsG B h).lo = l B)
    {A : Set Plane} (hAF : A ∈ F) (hAG : A ∉ G)
    (hmin : ∀ B ∈ G \ F, l A ≤ l B) : False := by
  classical
  let D := boundsF A hAF
  have hlA : D.lo = l A := hlF A hAF
  have hpA := hF.2.2.2.1 A hAF
  have haP := piece_subset hF.2.2.1 hAF
  have hd : D.lo < D.hi := by
    obtain ⟨x, hx⟩ := hpA.1
    obtain ⟨_, hx'⟩ := D.openBounds x hx
    exact hx'.1.trans hx'.2
  let T := hG.1.toFinset.filter (fun B => l A < l B)
  obtain ⟨t, ht, hrestrict⟩ : ∃ t ∈ Ioo D.lo D.hi, ∀ B ∈ G, l A < l B → t < l B := by
    by_cases hT : T.Nonempty
    · obtain ⟨B, hBT, hBm⟩ := Finset.exists_min_image T l hT
      have hBlt := (Finset.mem_filter.mp hBT).2
      let U := min D.hi (l B)
      have hU : D.lo < U := lt_min hd (by rwa [hlA])
      refine ⟨(D.lo + U)/2, ⟨by linarith, ?_⟩, ?_⟩
      · linarith [min_le_left D.hi (l B)]
      · intro C hC hCl
        have hBC := hBm C (Finset.mem_filter.mpr ⟨hG.1.mem_toFinset.mpr hC, hCl⟩)
        linarith [min_le_right D.hi (l B)]
    · refine ⟨(D.lo + D.hi)/2, ⟨by linarith, by linarith⟩, ?_⟩
      intro B hB hBlt
      exact (hT ⟨B, Finset.mem_filter.mpr ⟨hG.1.mem_toFinset.mpr hB, hBlt⟩⟩).elim
  obtain ⟨x, hx, hx0, hxt⟩ := interior_bearing hpA (fun z hz => hpos z (haP hz)) D ht
  have hxP := haP (interior_subset hx)
  rw [← hG.2.2.1, mem_sUnion] at hxP
  obtain ⟨B, hBG, hxB⟩ := hxP
  have hBF : B ∉ F := by
    intro hBF
    have hne : A ≠ B := fun he => hAG (he ▸ hBG)
    have hd := (hF.2.2.2.2 A hAF B hBF).1 hne
    have hpB := hF.2.2.2.1 B hBF
    have hsub : B ⊆ (interior A)ᶜ := by
      rw [← polygon_closure_interior hpB]
      exact closure_minimal (fun y hy hy' => disjoint_left.mp hd hy' hy) isOpen_interior.isClosed_compl
    exact hsub hxB hx
  let E := boundsG B hBG
  have hlB : E.lo = l B := hlG B hBG
  have hBll : l A ≤ l B := hmin B ⟨hBG, hBF⟩
  have htB : l B ≤ t := by
    simpa only [hlB, hxt] using (E.closedBounds x hxB hx0).1
  have hl : D.lo = E.lo := by
    rw [hlA, hlB]
    exact hBll.antisymm (not_lt.mp fun hh => (hrestrict B hBG hh).not_ge htB)
  have hpB := hG.2.2.2.1 B hBG
  have hbP := piece_subset hG.2.2.1 hBG
  have hv := hvolume A hAF B hBG
  have hab : A = B := by
    rcases le_total D.hi E.hi with h | h
    · apply polygon_eq_of_subset_volume hpA hpB _ hv
      rw [← polygon_closure_interior hpA]
      apply closure_minimal _ (polygon_closed hpB)
      intro y hy
      obtain ⟨hy0, hy'⟩ := D.openBounds y hy
      exact piece_contains_between hG hcG hpos hBG E (haP (interior_subset hy)) hy0
        ⟨hl ▸ hy'.1, hy'.2.trans_le h⟩
    · symm
      apply polygon_eq_of_subset_volume hpB hpA _ hv.symm
      rw [← polygon_closure_interior hpB]
      apply closure_minimal _ (polygon_closed hpA)
      intro y hy
      obtain ⟨hy0, hy'⟩ := E.openBounds y hy
      exact piece_contains_between hF hcF hpos hAF D (hbP (interior_subset hy)) hy0
        ⟨hl.symm ▸ hy'.1, hy'.2.trans_le h⟩
  exact hAG (hab ▸ hBG)

private theorem radial_dissection_unique {n : ℕ} (hn : 0 < n) {P : Set Plane}
    {F G : Set (Set Plane)} (hF : IsDissection n P F) (hG : IsDissection n P G)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < (toPlane.symm x).re)
    (hang : ∀ x ∈ P, x ≠ 0 → bearing x ∈ Icc 0 1)
    (hfixF : ∀ A ∈ F, (0 : Plane) ∈ A ∧ ∀ B ∈ F, ∃ e : Plane ≃ᵢ Plane, e 0 = 0 ∧ e '' A = B)
    (hfixG : ∀ A ∈ G, (0 : Plane) ∈ A ∧ ∀ B ∈ G, ∃ e : Plane ≃ᵢ Plane, e 0 = 0 ∧ e '' A = B) :
    F = G := by
  classical
  have hvol (A : Set Plane) (hA : A ∈ F) (B : Set Plane) (hB : B ∈ G) :
      volume A = volume B := by
    apply (ENNReal.mul_right_inj (a := (n : ℝ≥0∞)) (by simp [hn.ne']) (by simp)).mp
    exact (dissection_piece_volume hF (fun C hC => (hfixF C hC).2) hA).symm.trans
      (dissection_piece_volume hG (fun C hC => (hfixG C hC).2) hB)
  have hbounds (A : Set Plane) (hA : A ∈ F ∪ G) : Nonempty (Bounds A) := by
    obtain ⟨hp, hsub⟩ : IsPolygon A ∧ A ⊆ P := by
      rcases hA with h | h
      · exact ⟨hF.2.2.2.1 A h, piece_subset hF.2.2.1 h⟩
      · exact ⟨hG.2.2.2.1 A h, piece_subset hG.2.2.1 h⟩
    exact polygon_bounds hp (fun x hx => hpos x (hsub hx)) (fun x hx => hang x (hsub hx))
  let b (A : Set Plane) (hA : A ∈ F ∪ G) := (hbounds A hA).some
  let l (A : Set Plane) := if h : A ∈ F ∪ G then (b A h).lo else 0
  let bF (A : Set Plane) (hA : A ∈ F) := b A (Or.inl hA)
  let bG (A : Set Plane) (hA : A ∈ G) := b A (Or.inr hA)
  have hlF (A : Set Plane) (hA : A ∈ F) : (bF A hA).lo = l A := by simp [l, bF, hA]
  have hlG (A : Set Plane) (hA : A ∈ G) : (bG A hA).lo = l A := by simp [l, bG, hA]
  by_contra hne
  let S := (F \ G) ∪ (G \ F)
  have hSf : S.Finite := hF.1.sdiff.union hG.1.sdiff
  have hSn : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hne
    ext C
    constructor <;> intro hC <;> by_contra hnC
    · have hc : C ∈ S := Or.inl ⟨hC, hnC⟩
      simp [h] at hc
    · have hc : C ∈ S := Or.inr ⟨hC, hnC⟩
      simp [h] at hc
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image hSf.toFinset l (by simpa using hSn)
  have hAS := hSf.mem_toFinset.mp hA
  rcases hAS with ⟨hAF, hAG⟩ | ⟨hAG, hAF⟩
  · exact no_first_difference hF hG (fun B hB => (hfixF B hB).1)
      (fun B hB => (hfixG B hB).1) hpos hvol l bF bG hlF hlG hAF hAG
      (fun B hB => hmin B (hSf.mem_toFinset.mpr (Or.inr hB)))
  · exact no_first_difference hG hF (fun B hB => (hfixG B hB).1)
      (fun B hB => (hfixF B hB).1) hpos (fun B hB C hC => (hvol C hC B hB).symm)
      l bG bF hlG hlF hAG hAF (fun B hB => hmin B (hSf.mem_toFinset.mpr (Or.inl hB)))

private theorem unique_fan (n : ℕ) (hn : 2 < n) :
    ∃ P : Set Plane, IsPolygon P ∧ ∃! pieces : Set (Set Plane), IsDissection n P pieces := by
  classical
  let k := n * 2 + 4
  let m := n * k
  have hn' : 0 < n := by omega
  have hk : 0 < k := by dsimp [k]; omega
  have hm : 0 < m := Nat.mul_pos hn' hk
  let P := toPlane '' sector m 0 m
  let V := toPlane '' gridPoints m 0 m
  let F := range (fun i : Fin n => toPlane '' sector m (i*k) ((i+1)*k))
  have hF : IsDissection n P F := candidate_dissection hn' hk
  have hP : P = convexHull ℝ (insert 0 V) := by
    unfold P sector V
    exact (toPlane.toLinearMap.image_convexHull _).trans (by rw [image_insert_eq, map_zero]; rfl)
  have hVf : V.Finite := ((finite_Icc 0 m).image _).image _
  have hVs : V ⊆ sphere 0 1 := by
    rintro _ ⟨z, ⟨i, hi, rfl⟩, rfl⟩
    rw [mem_sphere, dist_zero_right, toPlane.norm_map, ray_norm]
  have hlarge : n * (n * 2 + 3) < V.ncard := by
    have hinj : InjOn (fun i => toPlane (ray (gridAngle m i))) (Icc (0 : ℕ) m) := by
      intro i hi j hj he
      apply le_antisymm <;> by_contra! hh
      all_goals
        have hi' := gridAngle_mem hm hi.2
        have hj' := gridAngle_mem hm hj.2
        have he' := congrArg Complex.arg (toPlane.injective he)
        rw [ray_arg hi'.1 hi'.2, ray_arg hj'.1 hj'.2] at he'
        first | exact (gridAngle_lt (m := m) hm hh).ne he' | exact (gridAngle_lt (m := m) hm hh).ne he'.symm
    change n * (n * 2 + 3) < (toPlane '' ((fun i => ray (gridAngle m i)) '' Icc 0 m)).ncard
    rw [image_image, hinj.ncard_image, ncard_Icc_nat, Nat.sub_zero]
    have hm' : n * (n*2+3) < m := Nat.mul_lt_mul_of_pos_left (by dsimp [k]; omega) hn'
    omega
  have hpos : ∀ x ∈ P, x ≠ 0 → 0 < (toPlane.symm x).re := by
    rintro _ ⟨x, hx, rfl⟩ hx0
    simpa using sector_re_pos hm le_rfl hx (fun h => hx0 (by simp [h]))
  have hang : ∀ x ∈ P, x ≠ 0 → bearing x ∈ Icc 0 1 := by
    rintro _ ⟨x, hx, rfl⟩ hx0
    have h := sector_arg_bounds hm (Nat.zero_le _) le_rfl hx (fun h => hx0 (by simp [h]))
    simpa [bearing, gridAngle, hm.ne'] using h
  refine ⟨P, sector_polygon hm hm le_rfl, F, hF, ?_⟩
  intro G hG
  exact radial_dissection_unique hn' hG hF hpos hang
    (fan_center_mem one_pos hVf hVs hlarge hP hG)
    (fan_center_mem one_pos hVf hVs hlarge hP hF)
end OMA.S_mo_471819

theorem OMA.solution : type_of% @OMA.S_mo_471819.main := by
  exact OMA.S_mo_471819.unique_fan
