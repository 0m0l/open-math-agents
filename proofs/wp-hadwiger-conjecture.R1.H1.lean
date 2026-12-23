import OMAReductions.R_wp_hadwiger_conjecture_R1
import Mathlib

/-!
# The planar Hadwiger covering theorem

Call a nonzero normal good if it is in the interior of no normal cone of the body.
An open half-plane through the origin must contain a good normal. Otherwise all its
normals would maximize at the same point, and the two opposite limiting normals
would force the body into a line.

Carathéodory's theorem and the half-plane property give either three good rays
surrounding the origin or two lines containing all good rays. In the first case
the rays divide the normal plane into three sectors, each with a common inward
direction. Separation and compactness turn these directions into three smaller
homothets. In the second case the four sectors yield the four corners of an affine
rectangle, and a smaller homothet can cover at most one corner.
-/

open Set
open scoped Topology
open OMA.S_wp_hadwiger_conjecture

namespace HadwigerPlane

private abbrev E := Fin 2 → ℝ

private def dot (u x : E) : ℝ := u 0 * x 0 + u 1 * x 1

private def det (u x : E) : ℝ := u 0 * x 1 - u 1 * x 0

private def dotL (u : E) : E →L[ℝ] ℝ :=
  u 0 • ContinuousLinearMap.proj 0 + u 1 • ContinuousLinearMap.proj 1

private theorem dotL_apply (u x : E) : dotL u x = dot u x := rfl

private theorem continuous_dot_left (x : E) : Continuous (fun u => dot u x) := by
  unfold dot
  fun_prop

private theorem dot_self_pos {x : E} (hx : x ≠ 0) : 0 < dot x x := by
  by_contra! h
  have h0 : x 0 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by unfold dot at h; nlinarith [sq_nonneg (x 0)]
  apply hx
  funext i
  fin_cases i <;> assumption

private theorem linear_as_dot (f : E →L[ℝ] ℝ) :
    ∃ u : E, ∀ x, f x = dot u x := by
  refine ⟨![f ![1, 0], f ![0, 1]], fun x => ?_⟩
  have h : x 0 • (![1, 0] : E) + x 1 • (![0, 1] : E) = x := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [← h, map_add, map_smul, map_smul]
  simp [dot, mul_comm]

private def normal (K : Set E) (x : E) : Set E := {u | ∀ y ∈ K, dot u y ≤ dot u x}

private theorem normal_closed (K : Set E) (x : E) : IsClosed (normal K x) := by
  have h : normal K x = ⋂ y : K, {u | dot u y ≤ dot u x} := by ext u; simp [normal]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_le (continuous_dot_left _) (continuous_dot_left _)

private theorem normal_convex (K : Set E) (x : E) : Convex ℝ (normal K x) := by
  intro u hu v hv a b ha hb _ y hy
  have h₁ := mul_le_mul_of_nonneg_left (hu y hy) ha
  have h₂ := mul_le_mul_of_nonneg_left (hv y hy) hb
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  linarith

private theorem normal_smul {K : Set E} {x u : E} {r : ℝ} (hr : 0 ≤ r)
    (hu : u ∈ normal K x) : r • u ∈ normal K x := by
  intro y hy
  have h := mul_le_mul_of_nonneg_left (hu y hy) hr
  simp only [dot, Pi.smul_apply, smul_eq_mul] at *
  linarith

private theorem normal_add {K : Set E} {x u v : E}
    (hu : u ∈ normal K x) (hv : v ∈ normal K x) : u + v ∈ normal K x := by
  intro y hy
  have h₁ := hu y hy
  have h₂ := hv y hy
  simp only [dot, Pi.add_apply] at *
  linarith

private theorem normal_strict {K : Set E} {x o u : E} (ho : o ∈ interior K)
    (hu : u ∈ normal K x) (hne : u ≠ 0) : dot u o < dot u x := by
  have h : K ⊆ (dotL u) ⁻¹' Iic (dot u x) := fun y hy => hu y hy
  have huL : dotL u ≠ 0 := by
    intro he
    have := dot_self_pos hne
    rw [← dotL_apply, he] at this
    exact (lt_irrefl (0 : ℝ)) this
  have hopen := (dotL u).isOpenMap_of_ne_zero huL
  have hsub : dotL u '' interior K ⊆ Iic (dot u x) := by
    rintro _ ⟨y, hy, rfl⟩
    exact h (interior_subset hy)
  have := interior_maximal hsub (hopen _ isOpen_interior) (mem_image_of_mem (dotL u) ho)
  simpa [interior_Iic, dotL_apply] using this

private theorem normal_int_zero {K : Set E} (hi : (interior K).Nonempty) (x : E) :
    (0 : E) ∉ interior (normal K x) := by
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ h
  let e : E := ![1, 0]
  have he : e ≠ 0 := by intro h'; have := congrFun h' 0; norm_num [e] at this
  let t : ℝ := r / (2 * (‖e‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hnorm : ‖t • e‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg e]
  have hp : t • e ∈ normal K x :=
    interior_subset (hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))
  have hm : -(t • e) ∈ normal K x :=
    interior_subset (hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm))
  obtain ⟨o, ho⟩ := hi
  have hn := smul_ne_zero ht.ne' he
  have h₁ := normal_strict ho hp hn
  have h₂ := normal_strict ho hm (neg_ne_zero.mpr hn)
  simp only [dot, Pi.neg_apply] at *
  linarith

private def good (K : Set E) : Set E := {u | u ≠ 0 ∧ ∀ x ∈ K, u ∉ interior (normal K x)}

private theorem good_smul {K : Set E} {u : E} {r : ℝ} (hr : 0 < r)
    (hu : u ∈ good K) : r • u ∈ good K := by
  refine ⟨smul_ne_zero hr.ne' hu.1, fun x hx h => hu.2 x hx ?_⟩
  let e := (Homeomorph.smul (Units.mk0 r hr.ne') : E ≃ₜ E)
  have he : e '' normal K x = normal K x := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact normal_smul hr.le hw
    · intro w hw
      refine ⟨r⁻¹ • w, normal_smul (inv_nonneg.mpr hr.le) hw, ?_⟩
      change r • (r⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [← he, ← e.image_interior] at h
  exact (e.injective.mem_set_image).mp h

private theorem normal_int_unique {K : Set E} {x y u : E} (hx : x ∈ K) (hy : y ∈ K)
    (hu : u ∈ interior (normal K x)) (hv : u ∈ normal K y) : x = y := by
  by_contra hxy
  have hu' := interior_subset hu
  have heq : dot u y = dot u x := le_antisymm (hu' y hy) (hv x hx)
  let f := dotL (y - x)
  have hf : f ≠ 0 := by
    intro h
    have hp := dot_self_pos (sub_ne_zero.mpr (Ne.symm hxy))
    rw [← dotL_apply] at hp
    change 0 < f (y - x) at hp
    simp [h] at hp
  have hsub : f '' interior (normal K x) ⊆ Iic 0 := by
    rintro _ ⟨w, hw, rfl⟩
    have hh := (interior_subset hw) y hy
    change dot (y - x) w ≤ 0
    simp only [dot, Pi.sub_apply] at *
    linarith
  have hi := interior_maximal hsub ((f.isOpenMap_of_ne_zero hf) _ isOpen_interior)
    (mem_image_of_mem f hu)
  have hz : f u = 0 := by
    change dot (y - x) u = 0
    simp only [dot, Pi.sub_apply] at *
    linarith
  simp [hz] at hi

/-- On a connected open sector without good normals, every normal maximizes at the same vertex. -/
private theorem constant_max {K U : Set E} (hU : IsPreconnected U) (hne : U.Nonempty)
    (hbad : ∀ u ∈ U, u ≠ 0 ∧ u ∉ good K) :
    ∃ x ∈ K, U ⊆ interior (normal K x) := by
  have hex : ∀ u ∈ U, ∃ x ∈ K, u ∈ interior (normal K x) := by
    intro u hu
    by_contra! hh
    exact (hbad u hu).2 ⟨(hbad u hu).1, hh⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨x, hx, hux⟩ := hex u hu
  let V := ⋃ y : {y : K // y.1 ≠ x}, interior (normal K y.1.1)
  have hVo : IsOpen V := isOpen_iUnion fun _ => isOpen_interior
  have hd : Disjoint (interior (normal K x)) V := by
    refine Set.disjoint_left.mpr fun w hw hv => ?_
    obtain ⟨y, hy⟩ := mem_iUnion.mp hv
    exact y.2 (normal_int_unique hx y.1.2 hw (interior_subset hy)).symm
  refine ⟨x, hx, hU.subset_left_of_subset_union isOpen_interior hVo hd ?_ ⟨u, hu, hux⟩⟩
  intro w hw
  obtain ⟨y, hy, hwy⟩ := hex w hw
  by_cases h : y = x
  · exact Or.inl (h ▸ hwy)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨y, hy⟩, h⟩, hwy⟩)

private theorem good_halfplane {K : Set E} (hi : (interior K).Nonempty)
    {d : E} (hd : d ≠ 0) : ∃ u ∈ good K, 0 < dot u d := by
  by_contra! h
  let U := {u : E | 0 < dot u d}
  have hu : d ∈ U := by
    change 0 < dot d d
    exact dot_self_pos hd
  have hcv : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    change 0 < dot u d at hu
    change 0 < dot v d at hv
    change 0 < dot (a • u + b • v) d
    have h₁ := mul_nonneg ha hu.le
    have h₂ := mul_nonneg hb hv.le
    rcases ha.eq_or_lt with h₃ | h₃
    · have h₄ : 0 < b := by linarith
      have := mul_pos h₄ hv
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      linarith
    · have := mul_pos h₃ hu
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      linarith
  obtain ⟨x, hx, hU⟩ := constant_max hcv.isPreconnected ⟨d, hu⟩ (fun u hu => by
    change 0 < dot u d at hu
    refine ⟨?_, fun hg => (h u hg).not_gt hu⟩
    rintro rfl
    simp [dot] at hu)
  have hcl : closure U ⊆ normal K x :=
    closure_minimal (hU.trans interior_subset) (normal_closed K x)
  obtain ⟨o, ho⟩ := hi
  let w : E := ![-d 1, d 0]
  have hw : w ≠ 0 := by
    intro hh
    apply hd
    have h₀ := congrFun hh 0
    have h₁ := congrFun hh 1
    funext i
    fin_cases i <;> simp_all [w]
  have hb (v : E) (hv : dot v d = 0) : v ∈ closure U := by
    rw [mem_closure_iff_nhds]
    intro S hS
    have hc : Continuous (fun t : ℝ => v + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hV : (fun t : ℝ => v + t • d) ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hS
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨v + (ε / 2) • d, hεS (by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith), ?_⟩
    change 0 < dot (v + (ε / 2) • d) d
    have hpos := mul_pos (half_pos hε) (dot_self_pos hd)
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  have h₁ := normal_strict ho (hcl (hb w (by simp [w, dot]; ring))) hw
  have h₂ := normal_strict ho (hcl (hb (-w) (by simp [w, dot]; ring))) (neg_ne_zero.mpr hw)
  simp only [dot, Pi.neg_apply] at h₁ h₂
  linarith

private theorem vec2_ext {u v : E} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  funext i
  fin_cases i <;> assumption

private theorem det_eq_zero_smul {a b : E} (ha : a ≠ 0) (h : det a b = 0) :
    ∃ r : ℝ, b = r • a := by
  unfold det at h
  by_cases h₀ : a 0 = 0
  · have h₁ : a 1 ≠ 0 := fun h₁ => ha (vec2_ext h₀ h₁)
    refine ⟨b 1 / a 1, vec2_ext ?_ ?_⟩
    · simp [Pi.smul_apply, h₀]
      rw [h₀, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h₁
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨b 0 / a 0, vec2_ext ?_ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linarith

private noncomputable def mix (a b : E) (h : det a b ≠ 0) : E ≃ₗ[ℝ] E where
  toFun x := x 0 • a + x 1 • b
  invFun u := ![det u b / det a b, det a u / det a b]
  map_add' x y := by
    apply vec2_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  map_smul' r x := by
    apply vec2_ext <;> simp only [RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      ring
  left_inv x := by
    apply vec2_ext <;> apply (div_eq_iff h).mpr <;>
      simp only [det, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  right_inv x := by
    apply vec2_ext
    · change det x b / det a b * a 0 + det a x / det a b * b 0 = x 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (div_eq_iff h).mpr
      unfold det
      ring
    · change det x b / det a b * a 1 + det a x / det a b * b 1 = x 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      apply (div_eq_iff h).mpr
      unfold det
      ring

private theorem mix_apply (a b : E) (h : det a b ≠ 0) (x : E) :
    mix a b h x = x 0 • a + x 1 • b := rfl

private theorem mix_symm_apply (a b : E) (h : det a b ≠ 0) (x : E) :
    (mix a b h).symm x = ![det x b / det a b, det a x / det a b] := rfl

private noncomputable def frame (a b : E) (h : det a b ≠ 0) : E ≃ₗ[ℝ] E :=
  mix ![a 0, b 0] ![a 1, b 1] (by simpa [det, mul_comm] using h)

private theorem frame_apply (a b : E) (h : det a b ≠ 0) (x : E) :
    frame a b h x = ![dot a x, dot b x] := by
  apply vec2_ext <;> simp [frame, mix_apply, dot, mul_comm]

private theorem normal_frame (K : Set E) (a b : E) (h : det a b ≠ 0) (x : E) :
    normal (frame a b h '' K) (frame a b h x) =
      mix a b h ⁻¹' normal K x := by
  have he (u y : E) : dot u (frame a b h y) = dot (mix a b h u) y := by
    rw [frame_apply, mix_apply]
    simp [dot]
    ring
  ext u
  simp only [normal, mem_ofPred_eq, forall_mem_image, mem_preimage, he]

private theorem good_frame (K : Set E) (a b : E) (h : det a b ≠ 0) (u : E) :
    u ∈ good (frame a b h '' K) ↔ mix a b h u ∈ good K := by
  change (_ ∧ _) ↔ (_ ∧ _)
  have he : mix a b h u ≠ 0 ↔ u ≠ 0 := by
    simpa only [map_zero] using ((mix a b h).injective.ne_iff (x := u) (y := 0))
  rw [he]
  simp only [forall_mem_image, normal_frame]
  have H (x : E) : interior (mix a b h ⁻¹' normal K x) =
      mix a b h ⁻¹' interior (normal K x) :=
    ((mix a b h).toContinuousLinearEquiv.toHomeomorph.preimage_interior _).symm
  simp only [H, mem_preimage]

private theorem cover_image {K : Set E} {m : ℕ} (f : E ≃ᵃ[ℝ] E) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  obtain ⟨s, v, hs, hc⟩ := h
  refine ⟨s, fun i => f (v i) - s i • f 0, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (hc hx)
  refine mem_iUnion.mpr ⟨i, f y, mem_image_of_mem f hy, ?_⟩
  have h₁ := f.map_vadd (v i) (s i • y)
  have h₂ := f.map_vadd 0 y
  simp only [vadd_eq_add, add_zero, map_smul] at h₁ h₂
  dsimp only
  rw [h₁, h₂, smul_add]
  abel

private theorem cover_four_of_three {K : Set E} (h : CoveredBy K 3) : CoveredBy K 4 := by
  obtain ⟨s, v, hs, hc⟩ := h
  let f : Fin 4 → Fin 3 := fun i => if hi : i.val < 3 then ⟨i.val, hi⟩ else 0
  refine ⟨s ∘ f, v ∘ f, fun i => hs (f i), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
  exact mem_iUnion.mpr ⟨i.castSucc, by simpa [f, i.isLt] using hi⟩

private def cube : Set E := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

private def corner (r : Fin 2 → Fin 2) : E := fun i => (r i).val

private theorem corner_mem (r : Fin 2 → Fin 2) : corner r ∈ cube := by
  intro i
  have hi := (r i).isLt
  have hv : (r i).val = 0 ∨ (r i).val = 1 := by omega
  rcases hv with hh | hh <;> norm_num [corner, hh]

private theorem cube_four : CoveredBy cube 4 := by
  classical
  let e : (Fin 2 → Fin 2) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun _ => 1 / 2, fun i => (1 / 2 : ℝ) • corner (e.symm i),
    fun _ => by norm_num, fun x hx => ?_⟩
  let r : Fin 2 → Fin 2 := fun i => if x i ≤ 1 / 2 then 0 else 1
  let y : E := fun i => 2 * x i - corner r i
  refine mem_iUnion.mpr ⟨e r, y, ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1⟩ := hx i
    dsimp [y, corner, r]
    split <;> simp <;> constructor <;> linarith
  · funext i
    simp [y, Pi.smul_apply, smul_eq_mul]
    ring

private theorem cube_not_three : ¬ CoveredBy cube 3 := by
  classical
  rintro ⟨s, v, hs, hc⟩
  have hcov (r : Fin 2 → Fin 2) : ∃ i : Fin 3,
      ∃ y ∈ cube, s i • y + v i = corner r := mem_iUnion.mp (hc (corner_mem r))
  choose f y hy he using hcov
  have hf : Function.Injective f := by
    intro r r' h
    funext j
    have e₁ := congrFun (he r) j
    have e₂ := congrFun (he r') j
    rw [← h] at e₂
    have h₁ := hy r j
    have h₂ := hy r' j
    have h₃ := hs (f r)
    have h₄ : 0 ≤ s (f r) * y r j := mul_nonneg h₃.1.le h₁.1
    have h₅ : 0 ≤ s (f r) * y r' j := mul_nonneg h₃.1.le h₂.1
    have h₆ := mul_le_mul_of_nonneg_left h₁.2 h₃.1.le
    have h₇ := mul_le_mul_of_nonneg_left h₂.2 h₃.1.le
    have hlt := h₃.2
    rw [mul_one] at h₆ h₇
    rcases (show r j = 0 ∨ r j = 1 by omega) with hr | hr <;>
      rcases (show r' j = 0 ∨ r' j = 1 by omega) with hr' | hr' <;>
      simp only [corner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, hr', Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one] at e₁ e₂ ⊢ <;>
      first | rfl | exfalso; linarith only [e₁, e₂, h₄, h₅, h₆, h₇, hlt]
  have hh := Fintype.card_le_of_injective f hf
  norm_num at hh

private theorem good_det_pos {K : Set E} (hi : (interior K).Nonempty) {a : E} (ha : a ≠ 0) :
    ∃ b ∈ good K, 0 < det a b := by
  let d : E := ![-a 1, a 0]
  have hd : d ≠ 0 := by
    intro h
    apply ha
    apply vec2_ext
    · simpa [d] using congrFun h 1
    · simpa [d] using congrFun h 0
  obtain ⟨b, hb, hp⟩ := good_halfplane hi hd
  refine ⟨b, hb, ?_⟩
  simp [dot, d] at hp
  unfold det
  linarith

private theorem good_nonempty {K : Set E} (hi : (interior K).Nonempty) : (good K).Nonempty := by
  obtain ⟨u, hu, _⟩ := good_halfplane hi (show (![1, 0] : E) ≠ 0 by
    intro h
    have := congrFun h 0
    norm_num at this)
  exact ⟨u, hu⟩

private theorem zero_mem_good_hull {K : Set E} (hi : (interior K).Nonempty) :
    (0 : E) ∈ convexHull ℝ (good K) := by
  obtain ⟨a, ha⟩ := good_nonempty hi
  obtain ⟨b, hb, hab⟩ := good_det_pos hi ha.1
  let e := (mix a b hab.ne').toContinuousLinearEquiv.toHomeomorph
  let U : Set E := {x | 0 < x 0} ∩ {x | 0 < x 1}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have hs : e '' U ⊆ convexHull ℝ (good K) := by
    rintro _ ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
    change 0 < x 0 at hx₀
    change 0 < x 1 at hx₁
    have h₀ := subset_convexHull ℝ (good K) (good_smul (by positivity : 0 < 2 * x 0) ha)
    have h₁ := subset_convexHull ℝ (good K) (good_smul (by positivity : 0 < 2 * x 1) hb)
    have hm := (convex_convexHull ℝ (good K)) h₀ h₁
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simpa [e, mix_apply, smul_smul] using hm
  have hn : (interior (convexHull ℝ (good K))).Nonempty :=
    ⟨e ![1, 1], interior_maximal hs (e.isOpenMap _ hU) (mem_image_of_mem e (by norm_num [U]))⟩
  apply interior_subset
  by_contra h
  obtain ⟨f, hf, hbound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ (good K)) h hn
  obtain ⟨d, hd⟩ := linear_as_dot f
  have hne : d ≠ 0 := by
    rintro rfl
    apply hf
    ext x
    simp [hd, dot]
  obtain ⟨u, hu, hpos⟩ := good_halfplane hi hne
  have hle := hbound u (subset_convexHull ℝ (good K) hu)
  rw [map_zero, hd] at hle
  unfold dot at hpos hle
  nlinarith only [hpos, hle]

private def Triple (K : Set E) : Prop :=
  ∃ a b, a ∈ good K ∧ b ∈ good K ∧ det a b ≠ 0 ∧ -(a + b) ∈ good K

private theorem opposite_axes_or_triple {K : Set E} (hi : (interior K).Nonempty)
    {a : E} (ha : a ∈ good K) (hna : -a ∈ good K) :
    Triple K ∨ ∃ b, b ∈ good K ∧ -b ∈ good K ∧ det a b ≠ 0 := by
  obtain ⟨b, hb, hbp⟩ := good_det_pos hi ha.1
  obtain ⟨c, hc, hcp⟩ := good_det_pos hi hna.1
  have hcn : det a c < 0 := by
    simp only [det, Pi.neg_apply] at *
    linarith
  let p := (-det a c) • b
  let q := det a b • c
  have hp := good_smul (neg_pos.mpr hcn) hb
  have hq := good_smul hbp hc
  change p ∈ good K at hp
  change q ∈ good K at hq
  have hdp : det a b * (-det a c) = det a p := by
    simp only [p, det, Pi.smul_apply, smul_eq_mul]
    ring
  have hp' : 0 < det a p := hdp ▸ mul_pos hbp (neg_pos.mpr hcn)
  have he : det a (p + q) = 0 := by
    simp only [p, q, det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := det_eq_zero_smul ha.1 he
  by_cases hz : r = 0
  · have hh : q = -p := by
      rw [hz, zero_smul] at hr
      exact eq_neg_of_add_eq_zero_right hr
    exact Or.inr ⟨p, hp, hh ▸ hq, hp'.ne'⟩
  · left
    refine ⟨p, q, hp, hq, ?_, ?_⟩
    · intro hd
      have hh : det p (p + q) = 0 := by
        simp only [det, Pi.add_apply] at *
        linarith
      rw [hr] at hh
      have H : det p (r • a) = -r * det a p := by
        simp only [det, Pi.smul_apply, smul_eq_mul]
        ring
      rw [H] at hh
      exact (mul_ne_zero (neg_ne_zero.mpr hz) hp'.ne') hh
    · rw [hr]
      rcases lt_or_gt_of_ne hz with hl | hl
      · simpa using good_smul (neg_pos.mpr hl) ha
      · simpa using good_smul hl hna

private theorem triple_or_opposite_of_sum {K : Set E} (n : ℕ) (hn₀ : 0 < n) (hn₁ : n ≤ 3)
    (u : Fin n → E) (hu : ∀ i, u i ∈ good K) (hs : ∑ i, u i = 0) :
    Triple K ∨ ∃ a, a ∈ good K ∧ -a ∈ good K := by
  interval_cases n
  · rw [Fin.sum_univ_one] at hs
    exact ((hu 0).1 hs).elim
  · rw [Fin.sum_univ_two] at hs
    exact Or.inr ⟨u 0, hu 0, (eq_neg_of_add_eq_zero_right hs) ▸ hu 1⟩
  · rw [Fin.sum_univ_succ, Fin.sum_univ_two, ← add_assoc] at hs
    have he : u 2 = -(u 0 + u 1) := eq_neg_of_add_eq_zero_right hs
    by_cases h : det (u 0) (u 1) = 0
    · right
      obtain ⟨r, hr⟩ := det_eq_zero_smul (hu 0).1 h
      by_cases hn : r < 0
      · refine ⟨u 0, hu 0, ?_⟩
        have h₁ := good_smul (neg_pos.mpr (inv_lt_zero.mpr hn)) (hu 1)
        rwa [hr, smul_smul, neg_mul, inv_mul_cancel₀ hn.ne, neg_one_smul] at h₁
      · have ht : 0 < (1 + r)⁻¹ := inv_pos.mpr (by linarith)
        refine ⟨u 0, hu 0, ?_⟩
        have h₂ := good_smul ht (hu 2)
        have hsum : u 0 + r • u 0 = (1 + r) • u 0 := by rw [add_smul, one_smul]
        rwa [he, hr, hsum, smul_neg, smul_smul,
          inv_mul_cancel₀ (by linarith : 1 + r ≠ 0), one_smul] at h₂
    · exact Or.inl ⟨u 0, u 1, hu 0, hu 1, h, he ▸ hu 2⟩

private theorem triple_or_opposite {K : Set E} (hi : (interior K).Nonempty) :
    Triple K ∨ ∃ a, a ∈ good K ∧ -a ∈ good K := by
  classical
  obtain ⟨ι, inst, z, w, hz, hind, hw, hones, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_mem_good_hull hi)
  have hcard : Fintype.card ι ≤ 3 := by
    have hle := (vectorSpan ℝ (range z)).finrank_le
    rw [Module.finrank_fin_fun] at hle
    exact hind.card_le_finrank_succ.trans (Nat.add_le_add_right hle 1)
  have hpos : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hones
  let e := (Fintype.equivFin ι).symm
  exact triple_or_opposite_of_sum _ hpos hcard (fun i => w (e i) • z (e i))
    (fun i => good_smul (hw _) (hz (mem_range_self _)))
    ((e.sum_comp (fun j => w j • z j)).trans hsum)

/-- Without three good normals positively surrounding the origin, all good normals lie on
two lines. -/
private theorem axes_of_no_triple {K : Set E} (hi : (interior K).Nonempty) (h : ¬ Triple K) :
    ∃ a b, det a b ≠ 0 ∧ ∀ u ∈ good K, det a u = 0 ∨ det u b = 0 := by
  obtain ⟨a, ha, hna⟩ := (triple_or_opposite hi).resolve_left h
  obtain ⟨b, hb, hnb, hab⟩ := (opposite_axes_or_triple hi ha hna).resolve_left h
  refine ⟨a, b, hab, fun u hu => ?_⟩
  by_contra! hne
  let p := det u b / det a b
  let q := det a u / det a b
  have hp : p ≠ 0 := div_ne_zero hne.2 hab
  have hq : q ≠ 0 := div_ne_zero hne.1 hab
  have he : p • a + q • b = u := (mix a b hab).apply_symm_apply u
  have aux {x : E} (hx : x ∈ good K) (hnx : -x ∈ good K) {r : ℝ} (hr : r ≠ 0) :
      (-r) • x ∈ good K := by
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · exact good_smul (neg_pos.mpr hr') hx
    · simpa only [smul_neg, neg_smul] using good_smul hr' hnx
  apply h
  refine ⟨(-p) • a, (-q) • b, aux ha hna hp, aux hb hnb hq, ?_, ?_⟩
  · have hdet : det ((-p) • a) ((-q) • b) = p * q * det a b := by
      simp only [det, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero hp hq) hab
  · simpa only [neg_smul, ← neg_add, neg_neg, he] using hu

private theorem move_inside {K : Set E} (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x d : E} (hx : x ∈ K) (h : ∀ u ∈ normal K x, u ≠ 0 → dot u d < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K := by
  by_contra! hn
  let g : ℝ → E := fun t => x + t • d
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hc : closure (Ioi (0 : ℝ)) ⊆ g ⁻¹' (interior K)ᶜ :=
    closure_minimal (fun t ht => hn t ht) (isOpen_interior.isClosed_compl.preimage hg)
  let L : Set E := g '' Ici (0 : ℝ)
  have hLc : Convex ℝ L := by
    intro u hu v hv a b ha hb hab
    obtain ⟨t, ht, rfl⟩ := hu
    obtain ⟨s, hs, rfl⟩ := hv
    refine ⟨a * t + b * s, add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hs), ?_⟩
    dsimp [g]
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    have hsum : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    calc
      _ = (a • x + b • x) + ((a * t) • d + (b * s) • d) := by rw [hsum]
      _ = _ := by abel
  have hLx : x ∈ L := ⟨0, self_mem_Ici, by simp [g]⟩
  have hLd : x + d ∈ L := ⟨1, mem_Ici.mpr zero_le_one, by simp [g]⟩
  have hd : Disjoint (interior K) L := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hy ⟨t, ht, rfl⟩
    exact hc (by simpa [closure_Ioi] using ht) hy
  obtain ⟨f, c, hf, hK, hL⟩ :=
    geometric_hahn_banach_of_nonempty_interior hv hLc hd hi ⟨x, hLx⟩
  obtain ⟨u, hu⟩ := linear_as_dot f
  have hun : u ≠ 0 := by
    rintro rfl
    apply hf
    ext y
    simp [hu, dot]
  have hnu : u ∈ normal K x := fun y hy => by
    rw [← hu, ← hu]
    exact (hK y hy).trans (hL x hLx)
  have hh := (hK x hx).trans (hL _ hLd)
  rw [map_add] at hh
  have hfd : 0 ≤ f d := by linarith
  rw [hu] at hfd
  exact hfd.not_gt (h u hnu hun)

private theorem move_inside_of_le {K : Set E} (hv : Convex ℝ K) {x d : E} (hx : x ∈ K)
    {t s : ℝ} (ht : x + t • d ∈ interior K) (hs : 0 < s) (hst : s ≤ t) :
    x + s • d ∈ interior K := by
  have htp : 0 < t := hs.trans_le hst
  have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_iff₀ htp).mpr (by simpa using hst))
  have hb : 0 < s / t := div_pos hs htp
  have he : (1 - s / t) • x + (s / t) • (x + t • d) = x + s • d := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ htp.ne', ← add_assoc, ← add_smul]
    simp
  rw [← he]
  exact hv.combo_self_interior_mem_interior hx ht ha hb (by ring)

/-- Directions that enter the interior give a finite cover by strictly smaller copies. -/
private theorem cover_of_directions {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    {m : ℕ} (d : Fin m → E)
    (h : ∀ x ∈ K, ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) :
    CoveredBy K m := by
  let P := {t : ℝ // 0 < t}
  let U (t : P) := Kᶜ ∪ ⋃ i, {x : E | x + (t : ℝ) • d i ∈ interior K}
  have : Nonempty P := ⟨⟨1, zero_lt_one⟩⟩
  have hopen (t : P) : IsOpen (U t) :=
    hc.isClosed.isOpen_compl.union (isOpen_iUnion fun i =>
      isOpen_interior.preimage (continuous_id.add continuous_const))
  have hcov : K ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨i, t, ht, hi⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, Or.inr (mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hmono (t s : P) (hs : (s : ℝ) ≤ t) : U t ⊆ U s := by
    intro x hx
    by_cases hK : x ∈ K
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hx.resolve_left (by simpa using hK))
      exact Or.inr (mem_iUnion.mpr ⟨i, move_inside_of_le hv hK hi s.2 hs⟩)
    · exact Or.inl hK
  obtain ⟨t, ht⟩ := hc.elim_directed_cover U hopen hcov (fun t s =>
    ⟨⟨min t.1 s.1, lt_min t.2 s.2⟩, hmono _ _ (min_le_left _ _),
      hmono _ _ (min_le_right _ _)⟩)
  let V : Set (ℝ × E) := ⋃ i, {p | p.1 • (p.2 + t.1 • d i) ∈ interior K}
  have hVo : IsOpen V := isOpen_iUnion fun i => isOpen_interior.preimage (by fun_prop)
  have hVK : ({1} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨r, x⟩ ⟨hr, hx⟩
    have hr' : r = 1 := hr
    subst r
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((ht hx).resolve_left (by simpa using hx))
    exact mem_iUnion.mpr ⟨i, by simpa only [mem_ofPred_eq, one_smul] using hi⟩
  obtain ⟨A, B, hA, _, h1, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hc hVo hVK
  have h1A : (1 : ℝ) ∈ A := h1 (mem_singleton _)
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.mp hA 1 h1A
  let r : ℝ := 1 + ε / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrA : r ∈ A := hεA (by
    simp only [Metric.mem_ball, Real.dist_eq, r, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith)
  refine ⟨fun _ => r⁻¹, fun i => -(t.1 • d i),
    fun _ => ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hr⟩, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hAB (show (r, x) ∈ A ×ˢ B from ⟨hrA, hKB hx⟩))
  refine mem_iUnion.mpr ⟨i, r • (x + t.1 • d i), interior_subset hi, ?_⟩
  change r⁻¹ • (r • (x + t.1 • d i)) + -(t.1 • d i) = x
  rw [smul_smul, inv_mul_cancel₀ (by linarith : r ≠ 0), one_smul, add_neg_cancel_right]

private theorem open_positive (f : E →L[ℝ] ℝ) : IsOpen {u | 0 < f u} :=
  isOpen_lt continuous_const f.continuous

private theorem convex_positive (f : E →L[ℝ] ℝ) : Convex ℝ {u | 0 < f u} :=
  (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage f.toLinearMap

private theorem closure_positive_pair {f g : E →L[ℝ] ℝ} {w u : E}
    (hwf : 0 < f w) (hwg : 0 < g w) (huf : 0 ≤ f u) (hug : 0 ≤ g u) :
    u ∈ closure ({v | 0 < f v} ∩ {v | 0 < g v}) := by
  let k : ℝ → E := fun t => u + t • w
  have hk : Continuous k := continuous_const.add (continuous_id.smul continuous_const)
  have hs : Ioi (0 : ℝ) ⊆ k ⁻¹' ({v | 0 < f v} ∩ {v | 0 < g v}) := by
    intro t ht
    change 0 < t at ht
    change 0 < f (u + t • w) ∧ 0 < g (u + t • w)
    simp only [map_add, map_smul, smul_eq_mul]
    exact ⟨add_pos_of_nonneg_of_pos huf (mul_pos ht hwf),
      add_pos_of_nonneg_of_pos hug (mul_pos ht hwg)⟩
  have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
  have h := hk.closure_preimage_subset _ (closure_mono hs hz)
  simpa [k] using h

private theorem exists_sector {ι : Type*} {S : Set E} (hS : IsPreconnected S)
    (hne : S.Nonempty) (U : ι → Set E) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (hcov : S ⊆ ⋃ i, U i) :
    ∃ i, S ⊆ U i := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hu)
  let V := ⋃ j : {j // j ≠ i}, U j
  have hVo : IsOpen V := isOpen_iUnion fun j => ho j
  have hdis : Disjoint (U i) V := by
    refine Set.disjoint_left.mpr fun w hw hv => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (hd (Ne.symm j.2)) hw hj
  refine ⟨i, hS.subset_left_of_subset_union (ho i) hVo hdis ?_ ⟨u, hu, hi⟩⟩
  intro w hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hw)
  by_cases h : j = i
  · exact Or.inl (h ▸ hj)
  · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)

private theorem normal_int_of_det {K : Set E} {x u v : E}
    (hu : u ∈ normal K x) (hv : v ∈ normal K x) (h : det u v ≠ 0) :
    (interior (normal K x)).Nonempty := by
  let e := (mix u v h).toContinuousLinearEquiv.toHomeomorph
  let U : Set E := {p | 0 < p 0} ∩ {p | 0 < p 1}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have hs : e '' U ⊆ normal K x := by
    rintro _ ⟨p, ⟨hp, hq⟩, rfl⟩
    change 0 < p 0 at hp
    change 0 < p 1 at hq
    change p 0 • u + p 1 • v ∈ normal K x
    exact normal_add (normal_smul hp.le hu) (normal_smul hq.le hv)
  exact ⟨e ![1, 1], interior_maximal hs (e.isOpenMap _ hU) (mem_image_of_mem e (by norm_num [U]))⟩

private def v₀ : E := ![1, 0]
private def v₁ : E := ![0, 1]
private def v₂ : E := ![-1, -1]

private def sectorA : Fin 3 → E →L[ℝ] ℝ :=
  ![dotL v₀, dotL ![-1, 0], dotL ![0, -1]]

private def sectorB : Fin 3 → E →L[ℝ] ℝ :=
  ![dotL v₁, dotL ![-1, 1], dotL ![1, -1]]

private def sectors (i : Fin 3) : Set E :=
  {u | 0 < sectorA i u} ∩ {u | 0 < sectorB i u}

private def inward : Fin 3 → E := ![![-1, -1], ![2, -1], ![-1, 2]]

private theorem sectors_disjoint : Pairwise (fun i j => Disjoint (sectors i) (sectors j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun u hu hv => ?_
  rcases hu with ⟨ha, hb⟩
  rcases hv with ⟨hc, hd⟩
  change 0 < sectorA i u at ha
  change 0 < sectorB i u at hb
  change 0 < sectorA j u at hc
  change 0 < sectorB j u at hd
  fin_cases i <;> fin_cases j <;> (try exact hij rfl) <;>
    norm_num [sectorA, sectorB, dotL_apply, dot, v₀, v₁] at ha hb hc hd <;> linarith

private theorem sectors_cover_normal_int {K : Set E} (hi : (interior K).Nonempty)
    {x : E} (hx : x ∈ K) (h₀ : v₀ ∈ good K) (h₁ : v₁ ∈ good K) (h₂ : v₂ ∈ good K) :
    interior (normal K x) ⊆ ⋃ i, sectors i := by
  intro u hu
  have not_good : u ∉ good K := fun h => h.2 x hx hu
  have hc₀ : ¬ (u 0 = 0 ∧ u 1 = 0) := by
    rintro ⟨h0, h1⟩
    have he : u = 0 := vec2_ext h0 h1
    exact normal_int_zero hi x (he ▸ hu)
  have hc₁ : ¬ (0 < u 0 ∧ u 1 = 0) := by
    rintro ⟨hp, hz⟩
    apply not_good
    have e : u = u 0 • v₀ := vec2_ext (by simp [v₀, Pi.smul_apply]) (by simp [v₀, Pi.smul_apply, hz])
    exact e.symm ▸ good_smul hp h₀
  have hc₂ : ¬ (u 0 = 0 ∧ 0 < u 1) := by
    rintro ⟨hz, hp⟩
    apply not_good
    have e : u = u 1 • v₁ := vec2_ext (by simp [v₁, Pi.smul_apply, hz]) (by simp [v₁, Pi.smul_apply])
    exact e.symm ▸ good_smul hp h₁
  have hc₃ : ¬ (u 0 < 0 ∧ u 0 = u 1) := by
    rintro ⟨hp, hz⟩
    apply not_good
    have e : u = (-u 0) • v₂ := vec2_ext (by simp [v₂, Pi.smul_apply])
      (by simp [v₂, Pi.smul_apply, hz])
    exact e.symm ▸ good_smul (neg_pos.mpr hp) h₂
  have h_ineq : (0 < u 0 ∧ 0 < u 1) ∨ (u 0 < 0 ∧ u 0 < u 1) ∨ (u 1 < 0 ∧ u 1 < u 0) := by
    rcases lt_trichotomy (u 0) 0 with a | a | a <;>
      rcases lt_trichotomy (u 1) 0 with b | b | b <;>
      rcases lt_trichotomy (u 0) (u 1) with c | c | c <;>
      first | exact Or.inl ⟨a, b⟩ | exact Or.inr (Or.inl ⟨a, c⟩) |
        exact Or.inr (Or.inr ⟨b, c⟩) | exact (hc₀ ⟨a, b⟩).elim |
        exact (hc₁ ⟨a, b⟩).elim | exact (hc₂ ⟨a, b⟩).elim |
        exact (hc₃ ⟨a, c⟩).elim | exfalso; linarith
  rcases h_ineq with h | h | h
  · exact mem_iUnion.mpr ⟨0, by simpa [sectors, sectorA, sectorB, dotL_apply, dot, v₀, v₁] using h⟩
  · obtain ⟨h0, h1⟩ := h
    refine mem_iUnion.mpr ⟨1, ?_⟩
    constructor <;> norm_num [mem_ofPred_eq, sectorA, sectorB, dotL_apply, dot] <;> linarith
  · obtain ⟨h0, h1⟩ := h
    refine mem_iUnion.mpr ⟨2, ?_⟩
    constructor <;> norm_num [mem_ofPred_eq, sectorA, sectorB, dotL_apply, dot,
      Matrix.cons_val_two] <;> linarith

private theorem dot_inward_neg {i : Fin 3} {u : E}
    (ha : 0 ≤ sectorA i u) (hb : 0 ≤ sectorB i u) (hu : u ≠ 0) :
    dot u (inward i) < 0 := by
  by_contra! h
  apply hu
  fin_cases i <;> norm_num [inward, dot, sectorA, sectorB, dotL_apply, v₀, v₁] at ha hb h <;>
    exact vec2_ext (by change u 0 = 0; linarith) (by change u 1 = 0; linarith)

private theorem exists_inward {u : E} (hu : u ≠ 0) : ∃ i, dot u (inward i) < 0 := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [inward, dot, Matrix.cons_val_two] at h₀ h₁ h₂
  exact hu (vec2_ext (by change u 0 = 0; linarith) (by change u 1 = 0; linarith))

private theorem three_of_standard_normals {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (h₀ : v₀ ∈ good K) (h₁ : v₁ ∈ good K) (h₂ : v₂ ∈ good K) :
    CoveredBy K 3 := by
  apply cover_of_directions hc hv inward
  intro x hx
  suffices ∃ i, ∀ u ∈ normal K x, u ≠ 0 → dot u (inward i) < 0 by
    obtain ⟨i, hh⟩ := this
    exact ⟨i, move_inside hv hi hx hh⟩
  by_cases hn : (interior (normal K x)).Nonempty
  · obtain ⟨i, hsub⟩ := exists_sector (normal_convex K x).interior.isPreconnected hn sectors
      (fun i => (open_positive _).inter (open_positive _)) sectors_disjoint
      (sectors_cover_normal_int hi hx h₀ h₁ h₂)
    have hcl : normal K x ⊆ closure (sectors i) := by
      rw [← (normal_closed K x).closure_eq,
        ← (normal_convex K x).closure_interior_eq_closure_of_nonempty_interior hn]
      exact closure_mono hsub
    have hcA : closure (sectors i) ⊆ {u | 0 ≤ sectorA i u} :=
      closure_minimal (fun u hu => show 0 ≤ sectorA i u from (show 0 < sectorA i u from hu.1).le)
        (isClosed_le continuous_const (sectorA i).continuous)
    have hcB : closure (sectors i) ⊆ {u | 0 ≤ sectorB i u} :=
      closure_minimal (fun u hu => show 0 ≤ sectorB i u from (show 0 < sectorB i u from hu.2).le)
        (isClosed_le continuous_const (sectorB i).continuous)
    exact ⟨i, fun u hu hne => dot_inward_neg (hcA (hcl hu)) (hcB (hcl hu)) hne⟩
  · by_cases hex : ∃ u ∈ normal K x, u ≠ 0
    · obtain ⟨u, hu, hne⟩ := hex
      obtain ⟨i, hneg⟩ := exists_inward hne
      refine ⟨i, fun v hv hnv => ?_⟩
      have hd : det u v = 0 := by
        by_contra hd
        exact hn (normal_int_of_det hu hv hd)
      obtain ⟨r, hr⟩ := det_eq_zero_smul hne hd
      obtain ⟨o, ho⟩ := hi
      have hpu := normal_strict ho hu hne
      have hpv := normal_strict ho hv hnv
      have hreq (y : E) : dot v y = r * dot u y := by
        rw [hr]
        simp only [dot, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hreq, hreq] at hpv
      have hpr : 0 < r := by
        by_contra! h
        have := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hpu.le)
        nlinarith
      rw [hreq]
      exact mul_neg_of_pos_of_neg hpr hneg
    · exact ⟨0, fun u hu hne => (hex ⟨u, hu, hne⟩).elim⟩

private theorem rectangle_corners {K : Set E} (haxes : ∀ u ∈ good K, u 0 = 0 ∨ u 1 = 0)
    {p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    ∃ x ∈ K, (∀ y ∈ K, p * y 0 ≤ p * x 0) ∧ (∀ y ∈ K, q * y 1 ≤ q * x 1) := by
  let f := dotL ![p, 0]
  let g := dotL ![0, q]
  let U : Set E := {v | 0 < f v} ∩ {v | 0 < g v}
  let w : E := ![p, q]
  have hf (u : E) : f u = p * u 0 := by simp [f, dotL_apply, dot]
  have hg (u : E) : g u = q * u 1 := by simp [g, dotL_apply, dot]
  have hwf : 0 < f w := by rcases hp with rfl | rfl <;> norm_num [hf, w]
  have hwg : 0 < g w := by rcases hq with rfl | rfl <;> norm_num [hg, w]
  obtain ⟨x, hx, hU⟩ := constant_max
    ((convex_positive f).inter (convex_positive g)).isPreconnected
    (show U.Nonempty from ⟨w, hwf, hwg⟩) (by
      intro u hu
      rcases hu with ⟨hu₀, hu₁⟩
      change 0 < f u at hu₀
      change 0 < g u at hu₁
      rw [hf] at hu₀
      rw [hg] at hu₁
      refine ⟨?_, fun hh => ?_⟩
      · rintro rfl
        simp at hu₀
      · rcases haxes u hh with h | h
        · simp [h] at hu₀
        · simp [h] at hu₁)
  have hc : closure U ⊆ normal K x :=
    closure_minimal (hU.trans interior_subset) (normal_closed K x)
  have h₀ : (![p, 0] : E) ∈ normal K x := hc (closure_positive_pair hwf hwg
    (by rcases hp with rfl | rfl <;> norm_num [hf]) (by norm_num [hg]))
  have h₁ : (![0, q] : E) ∈ normal K x := hc (closure_positive_pair hwf hwg
    (by norm_num [hf]) (by rcases hq with rfl | rfl <;> norm_num [hg]))
  exact ⟨x, hx, fun y hy => by simpa [dot] using h₀ y hy,
    fun y hy => by simpa [dot] using h₁ y hy⟩

private theorem rectangle_is_image {l h : E} (hpos : ∀ i, l i < h i) :
    IsParallelepiped {x | ∀ i, x i ∈ Icc (l i) (h i)} := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.piCongrRight
    (fun i => LinearEquiv.smulOfNeZero ℝ ℝ (h i - l i) (sub_ne_zero.mpr (hpos i).ne'))
  let f := e.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E l)
  have hf (x : E) (i : Fin 2) : f x i = l i + (h i - l i) * x i := by
    simp [f, e]
  refine ⟨f, Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨fun i => (x i - l i) / (h i - l i), fun i => ?_, vec2_ext ?_ ?_⟩
    · obtain ⟨h₀, h₁⟩ := hx i
      exact ⟨div_nonneg (sub_nonneg.mpr h₀) (sub_pos.mpr (hpos i)).le,
        (div_le_one (sub_pos.mpr (hpos i))).mpr (sub_le_sub_right h₁ _)⟩
    · rw [hf]
      field_simp [sub_ne_zero.mpr (hpos 0).ne']
      ring
    · rw [hf]
      field_simp [sub_ne_zero.mpr (hpos 1).ne']
      ring
  · rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨h₀, h₁⟩ := hx i
    have hp := sub_pos.mpr (hpos i)
    have h₃ := mul_nonneg hp.le h₀
    have h₄ := mul_le_mul_of_nonneg_left h₁ hp.le
    rw [hf]
    constructor <;> linarith

private theorem rectangle_of_axis_normals {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (haxes : ∀ u ∈ good K, u 0 = 0 ∨ u 1 = 0) :
    IsParallelepiped K := by
  have hn := hi.mono interior_subset
  have hmin (i : Fin 2) := hc.exists_isMinOn hn (continuous_apply i).continuousOn
  have hmax (i : Fin 2) := hc.exists_isMaxOn hn (continuous_apply i).continuousOn
  choose L hL hLo using hmin
  choose H hH hHi using hmax
  let l : E := fun i => L i i
  let h : E := fun i => H i i
  have hl (x : E) (hx : x ∈ K) (i : Fin 2) : l i ≤ x i := hLo i hx
  have hh (x : E) (hx : x ∈ K) (i : Fin 2) : x i ≤ h i := hHi i hx
  have hpos (i : Fin 2) : l i < h i := by
    obtain ⟨o, ho⟩ := hi
    let u : E := Pi.single i 1
    have hu : u ≠ 0 := by
      intro he
      have := congrFun he i
      simp [u] at this
    have hdot (x : E) : dot u x = x i := by
      fin_cases i <;> simp [u, dot, Pi.single]
    have hn' : u ∈ normal K (H i) := fun x hx => by
      rw [hdot, hdot]
      exact hh x hx i
    have hlt := normal_strict ho hn' hu
    rw [hdot, hdot] at hlt
    exact (hl o (interior_subset ho) i).trans_lt hlt
  have heq : K = {x | ∀ i, x i ∈ Icc (l i) (h i)} := by
    apply Subset.antisymm
    · intro x hx i
      exact ⟨hl x hx i, hh x hx i⟩
    · intro x hx
      by_contra hnot
      obtain ⟨f, c, hfc, hcx⟩ :=
        geometric_hahn_banach_closed_point hv hc.isClosed hnot
      obtain ⟨u, hu⟩ := linear_as_dot f
      let p : ℝ := if 0 ≤ u 0 then 1 else -1
      let q : ℝ := if 0 ≤ u 1 then 1 else -1
      have hp : p = 1 ∨ p = -1 := by unfold p; split <;> simp
      have hq : q = 1 ∨ q = -1 := by unfold q; split <;> simp
      obtain ⟨y, hy, hy₀, hy₁⟩ := rectangle_corners haxes hp hq
      have hcoord (i : Fin 2)
          (hb : ∀ y' ∈ K, (if 0 ≤ u i then (1 : ℝ) else -1) * y' i ≤
            (if 0 ≤ u i then (1 : ℝ) else -1) * y i) : u i * x i ≤ u i * y i := by
        by_cases hp : 0 ≤ u i
        · have hb' := hb (H i) (hH i)
          simp only [hp, if_true, one_mul] at hb'
          have hx' : x i ≤ h i := (hx i).2
          exact mul_le_mul_of_nonneg_left (hx'.trans hb') hp
        · have hb' := hb (L i) (hL i)
          simp only [hp, if_false, neg_one_mul, neg_le_neg_iff] at hb'
          have hx' : l i ≤ x i := (hx i).1
          exact mul_le_mul_of_nonpos_left (hb'.trans hx') (le_of_not_ge hp)
      have hd : dot u x ≤ dot u y := add_le_add (hcoord 0 hy₀) (hcoord 1 hy₁)
      rw [← hu, ← hu] at hd
      exact (lt_trans (hfc y hy) hcx).not_ge hd
  rw [heq]
  exact rectangle_is_image hpos

private theorem three_of_triple {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : Triple K) : CoveredBy K 3 := by
  obtain ⟨a, b, ha, hb, hab, hneg⟩ := h
  let e := frame a b hab
  let f := e.toAffineEquiv
  let g := e.toContinuousLinearEquiv.toHomeomorph
  have h₀ : v₀ ∈ good (e '' K) := (good_frame K a b hab v₀).mpr (by simp [mix_apply, v₀, ha])
  have h₁ : v₁ ∈ good (e '' K) := (good_frame K a b hab v₁).mpr (by simp [mix_apply, v₁, hb])
  have h₂ : v₂ ∈ good (e '' K) := (good_frame K a b hab v₂).mpr
    (by convert hneg using 1; simp [mix_apply, v₂]; abel)
  have hi' : (interior (e '' K)).Nonempty := by
    change (interior (g '' K)).Nonempty
    rw [← g.image_interior]
    exact hi.image g
  have hcov := three_of_standard_normals (hc.image g.continuous) (hv.linear_image e.toLinearMap)
    hi' h₀ h₁ h₂
  have h' := cover_image f.symm hcov
  change CoveredBy (f.symm '' (f '' K)) 3 at h'
  rw [image_image, show (fun x => f.symm (f x)) = id from funext f.symm_apply_apply, image_id] at h'
  exact h'

private theorem parallelepiped_of_no_triple {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : ¬ Triple K) : IsParallelepiped K := by
  obtain ⟨a, b, hab, haxes⟩ := axes_of_no_triple hi h
  let e := frame a b hab
  let g := e.toContinuousLinearEquiv.toHomeomorph
  let f := e.toAffineEquiv
  have hi' : (interior (e '' K)).Nonempty := by
    change (interior (g '' K)).Nonempty
    rw [← g.image_interior]
    exact hi.image g
  have haxes' (u : E) (hu : u ∈ good (e '' K)) : u 0 = 0 ∨ u 1 = 0 := by
    have h := haxes _ ((good_frame K a b hab u).mp hu)
    have h₀ : det a (mix a b hab u) = u 1 * det a b := by
      simp only [mix_apply, det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h₁ : det (mix a b hab u) b = u 0 * det a b := by
      simp only [mix_apply, det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h₀, h₁, mul_eq_zero, mul_eq_zero] at h
    tauto
  obtain ⟨r, hr⟩ := rectangle_of_axis_normals (hc.image g.continuous)
    (hv.linear_image e.toLinearMap) hi' haxes'
  change f '' K = r '' cube at hr
  refine ⟨r.trans f.symm, ?_⟩
  calc
    K = f.symm '' (f '' K) := by
      rw [image_image, show (fun x => f.symm (f x)) = id from funext f.symm_apply_apply, image_id]
    _ = _ := by rw [hr, image_image]; rfl

theorem plane (K : Set E) (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty) :
    CoveredBy K 4 ∧ (¬ CoveredBy K 3 ↔ IsParallelepiped K) := by
  classical
  have hpar (hp : IsParallelepiped K) : CoveredBy K 4 ∧ ¬ CoveredBy K 3 := by
    obtain ⟨f, rfl⟩ := hp
    refine ⟨cover_image f cube_four, fun h => cube_not_three ?_⟩
    have h' := cover_image f.symm h
    rw [image_image, show (fun x => f.symm (f x)) = id from funext f.symm_apply_apply, image_id] at h'
    exact h'
  have himp : ¬ CoveredBy K 3 → IsParallelepiped K :=
    fun h => parallelepiped_of_no_triple hc hv hi (fun ht => h (three_of_triple hc hv hi ht))
  refine ⟨?_, ⟨himp, fun h => (hpar h).2⟩⟩
  by_cases h : CoveredBy K 3
  · exact cover_four_of_three h
  · exact (hpar (himp h)).1

end HadwigerPlane

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1.H1 := by
  exact HadwigerPlane.plane
