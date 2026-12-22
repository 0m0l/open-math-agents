import OMAStatements.S_mo_277510

open scoped BigOperators RealInnerProductSpace Topology

namespace OMA.ConeExample

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 3)

private def q (x : E) : ℝ := ⟪x, x⟫

private theorem q_norm (x : E) : q x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

private theorem q_nonneg (x : E) : 0 ≤ q x := by rw [q_norm]; positivity

private theorem q_pos {x : E} (hx : x ≠ 0) : 0 < q x := by
  rw [q_norm]
  exact pow_pos (norm_pos_iff.mpr hx) _

private def kernel (x z : E) : ℝ := 2 * ⟪x, z⟫ ^ 2 - q x * q z

private theorem kernel_comm (x z : E) : kernel x z = kernel z x := by
  unfold kernel
  rw [real_inner_comm x z, mul_comm (q x)]

private theorem kernel_self (x : E) : kernel x x = q x ^ 2 := by
  unfold kernel q
  ring

private theorem kernel_smul (c : ℝ) (x z : E) : kernel (c • x) z = c ^ 2 * kernel x z := by
  simp only [kernel, q, real_inner_smul_left, real_inner_smul_right]
  ring

private def d (x y : E) : ℝ := ‖x - y‖ * ‖x + y‖

private theorem d_nonneg (x y : E) : 0 ≤ d x y := by unfold d; positivity

private theorem d_sq (x y : E) :
    d x y ^ 2 = q x ^ 2 + q y ^ 2 - 2 * kernel x y := by
  unfold d
  rw [mul_pow, ← q_norm, ← q_norm]
  simp only [q, kernel, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_comm y x]
  ring

private def reflection (v z : E) : E := (2 * ⟪v, z⟫) • z - v

private theorem reflection_norm (v z : E) (hz : q z = 1) :
    ‖reflection v z‖ = ‖v‖ := by
  change ⟪z, z⟫ = 1 at hz
  have h : q (reflection v z) = q v := by
    change ⟪reflection v z, reflection v z⟫ = q v
    unfold reflection
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, q, hz, real_inner_comm z v]
    ring
  rw [q_norm, q_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem kernel_sub (x y z : E) :
    kernel x z - kernel y z =
      ⟪x + y, reflection (x - y) z⟫ + (1 - q z) * (q x - q y) := by
  unfold reflection kernel
  simp only [q, inner_sub_right, inner_add_left, inner_sub_left,
    real_inner_smul_right, real_inner_comm y x]
  ring

private theorem kernel_bound (x y z : E) (hz : q z = 1) :
    |kernel x z - kernel y z| ≤ d x y := by
  rw [kernel_sub, hz, sub_self, zero_mul, add_zero]
  unfold d
  rw [mul_comm, ← reflection_norm (x - y) z hz]
  exact abs_real_inner_le_norm _ _

private theorem unit_smul {v : E} (hv : v ≠ 0) :
    q (‖v‖⁻¹ • v) = 1 := by
  have h := (norm_pos_iff.mpr hv).ne'
  simp [q_norm, norm_smul, h]

private theorem kernel_attained (x y : E) (hxy : x + y ≠ 0) :
    ∃ z, q z = 1 ∧ |kernel x z - kernel y z| = d x y := by
  let u := x + y
  let v := x - y
  let U := ‖u‖⁻¹ • u
  have hU : q U = 1 := unit_smul hxy
  by_cases hv : v = 0
  · have h : x = y := sub_eq_zero.mp hv
    exact ⟨U, hU, by simp [h, d]⟩
  let V := ‖v‖⁻¹ • v
  have hV : q V = 1 := unit_smul hv
  have huU : u = ‖u‖ • U := by
    dsimp [U]
    rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hxy).ne', one_smul]
  have hvV : v = ‖v‖ • V := by
    dsimp [V]
    rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne', one_smul]
  have refl_smul (c : ℝ) (z : E) : reflection (c • V) z = c • reflection V z := by
    simp only [reflection, real_inner_smul_left, smul_sub, smul_smul]
    congr 1
    ring
  suffices ∃ z, q z = 1 ∧ |⟪U, reflection V z⟫| = 1 by
    obtain ⟨z, hz, hz'⟩ := this
    refine ⟨z, hz, ?_⟩
    rw [kernel_sub, hz, sub_self, zero_mul, add_zero]
    change |⟪u, reflection v z⟫| = ‖v‖ * ‖u‖
    have hinner : ⟪u, reflection v z⟫ = ‖u‖ * (‖v‖ * ⟪U, reflection V z⟫) := by
      conv_lhs => rw [huU, hvV, refl_smul, real_inner_smul_left, real_inner_smul_right]
    rw [hinner, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg u),
      abs_of_nonneg (norm_nonneg v), hz']
    ring
  by_cases h : U + V = 0
  · have he : U = -V := eq_neg_of_add_eq_zero_left h
    refine ⟨V, hV, ?_⟩
    rw [show reflection V V = V by
      change (2 * q V) • V - V = V
      rw [hV, mul_one, two_smul, add_sub_cancel_right]]
    rw [he, inner_neg_left, ← q, hV]
    norm_num
  · let z := ‖U + V‖⁻¹ • (U + V)
    refine ⟨z, unit_smul h, ?_⟩
    have hh : 2 * ⟪V, U + V⟫ = ‖U + V‖ ^ 2 := by
      rw [← q_norm]
      simp only [q, inner_add_left, inner_add_right, real_inner_comm U V] at hU hV ⊢
      rw [hU, hV]
      ring
    have he : reflection V z = U := by
      simp only [reflection, z, real_inner_smul_right, smul_smul]
      rw [show 2 * (‖U + V‖⁻¹ * ⟪V, U + V⟫) * ‖U + V‖⁻¹ = 1 by
        calc
          _ = (‖U + V‖ ^ 2)⁻¹ * (2 * ⟪V, U + V⟫) := by rw [← inv_pow]; ring
          _ = 1 := by rw [hh, inv_mul_cancel₀ (pow_ne_zero _ (norm_pos_iff.mpr h).ne')]]
      simp
    rw [he, ← q, hU, abs_one]

private def positive : Set E := {x | ∀ i, 0 < x i}
private abbrev X := ↥positive

private theorem coord_inner (x y : E) :
    ⟪x, y⟫ = ∑ i : Fin 3, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem pos_ne (x : X) : x.val ≠ 0 := by
  intro h
  have hx := x.property 0
  rw [h] at hx
  simp at hx

private theorem pos_inner (x y : X) : 0 < ⟪x.val, y.val⟫ := by
  rw [coord_inner, Fin.sum_univ_three]
  exact add_pos
    (add_pos (mul_pos (x.property 0) (y.property 0)) (mul_pos (x.property 1) (y.property 1)))
    (mul_pos (x.property 2) (y.property 2))

private theorem pos_add_ne (x y : X) : x.val + y.val ≠ 0 := by
  intro h
  have he := congrArg (fun z : E => z 0) h
  exact (add_pos (x.property 0) (y.property 0)).ne' he

private theorem d_lower (x y : X) : ‖x.val - y.val‖ * ‖x.val‖ ≤ d x.val y.val := by
  have h : ‖x.val‖ ≤ ‖x.val + y.val‖ := by
    have hq : q x.val ≤ q (x.val + y.val) := by
      have hy := q_nonneg y.val
      have hxy := pos_inner x y
      change 0 ≤ ⟪y.val, y.val⟫ at hy
      change q x.val ≤ ⟪x.val + y.val, x.val + y.val⟫
      simp only [inner_add_left, inner_add_right, q, real_inner_comm x.val y.val]
      linarith
    simp only [q_norm] at hq
    nlinarith [norm_nonneg x.val, norm_nonneg (x.val + y.val)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private theorem open_positive : IsOpen positive := by
  rw [show positive = ⋂ i : Fin 3, {x : E | 0 < x i} by ext x; simp [positive]]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
    (PiLp.continuous_apply 2 _ i))

private abbrev coneMetric : MetricSpace X := by
  refine MetricSpace.ofDistTopology (fun x y : X => d x.val y.val) ?_ ?_ ?_ ?_ ?_
  · intro x
    simp [d]
  · intro x y
    simp only [d, add_comm y.val x.val, norm_sub_rev y.val x.val]
  · intro x y z
    obtain ⟨v, hv, he⟩ := kernel_attained x.val z.val (pos_add_ne x z)
    rw [← he]
    calc
      _ = |(kernel x.val v - kernel y.val v) + (kernel y.val v - kernel z.val v)| := by
        congr 1
        ring
      _ ≤ |kernel x.val v - kernel y.val v| + |kernel y.val v - kernel z.val v| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add (kernel_bound _ _ _ hv) (kernel_bound _ _ _ hv)
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨ε * ‖x.val‖, mul_pos hε (norm_pos_iff.mpr (pos_ne x)), fun y hy => hb ?_⟩
      rw [Metric.mem_ball]
      change ‖y.val - x.val‖ < ε
      rw [norm_sub_rev]
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (d_lower x y) hy) (norm_nonneg _)
    · intro hs
      refine Metric.isOpen_iff.mpr fun x hx => ?_
      obtain ⟨ε, hε, hb⟩ := hs x hx
      have hc : Continuous (fun y : X => d x.val y.val) := by
        unfold d
        fun_prop
      have ht : {y : X | d x.val y.val < ε} ∈ 𝓝 x :=
        (isOpen_lt hc continuous_const).mem_nhds (show d x.val x.val < ε by simpa [d] using hε)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
      exact ⟨r, hr, fun y hy => hb y (hball hy)⟩
  · intro x y h
    apply Subtype.ext
    have hh := d_lower x y
    rw [h] at hh
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
      (norm_pos_iff.mpr (pos_ne x)))

private theorem q_zero {v : E} (h : q v = 0) : v = 0 := by
  by_contra hv
  exact (q_pos hv).ne' h

private theorem q_smul (c : ℝ) (x : E) : q (c • x) = c ^ 2 * q x := by
  simp only [q, real_inner_smul_left, real_inner_smul_right]
  ring

private def plane (x y : E) : Submodule ℝ E :=
  Submodule.span ℝ {x} ⊔ Submodule.span ℝ {y}

private theorem plane_left (x y : E) : x ∈ plane x y :=
  Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)

private theorem plane_right (x y : E) : y ∈ plane x y :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)

private theorem plane_le {x y : E} {W : Submodule ℝ E} (hx : x ∈ W) (hy : y ∈ W) :
    plane x y ≤ W :=
  sup_le (Submodule.span_le.mpr (by simpa using hx))
    (Submodule.span_le.mpr (by simpa using hy))

private theorem orthogonal_bound (u v z : E) (hu : 0 < q u) (huv : ⟪u, v⟫ = 0) :
    q v / q u * kernel u z + kernel v z ≤ 0 := by
  by_cases hv : q v = 0
  · simp [q_zero hv, kernel, q]
  have hvu : ⟪v, u⟫ = 0 := (real_inner_comm u v).trans huv
  let a := ⟪u, z⟫ / q u
  let b := ⟪v, z⟫ / q v
  have hres : q (z - a • u - b • v) = q z - ⟪u, z⟫ ^ 2 / q u - ⟪v, z⟫ ^ 2 / q v := by
    have hu' : ⟪u, u⟫ ≠ 0 := hu.ne'
    have hv' : ⟪v, v⟫ ≠ 0 := hv
    simp only [a, b, q, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u z, real_inner_comm v z, huv, hvu]
    field_simp
    ring
  have hn := mul_nonneg (q_nonneg v) (q_nonneg (z - a • u - b • v))
  rw [hres] at hn
  calc
    _ = -2 * (q v * (q z - ⟪u, z⟫ ^ 2 / q u - ⟪v, z⟫ ^ 2 / q v)) := by
      unfold kernel
      field_simp [hu.ne', hv]
      ring
    _ ≤ 0 := by linarith

private theorem orthogonal_eq (u v z : E) (hu : 0 < q u) (huv : ⟪u, v⟫ = 0)
    (hz : z ∈ plane u v) : q v / q u * kernel u z + kernel v z = 0 := by
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hr
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hs
  have hvu : ⟪v, u⟫ = 0 := (real_inner_comm u v).trans huv
  have hu' : ⟪u, u⟫ ≠ 0 := hu.ne'
  simp only [kernel, q, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huv, hvu]
  field_simp
  ring

private theorem rotated_kernel (a b z : E) (D k : ℝ) :
    kernel (D • a + k • b) z + kernel ((-k) • a + D • b) z =
      (D ^ 2 + k ^ 2) * (kernel a z + kernel b z) := by
  simp only [kernel, q, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem pos_combo (a b : ℝ) (x y : X) (ha : 0 < a) (hb : 0 < b) :
    a • x.val + b • y.val ∈ positive := by
  intro i
  exact add_pos (mul_pos ha (x.property i)) (mul_pos hb (y.property i))

private theorem interpolate (x y : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : X, m.val ∈ plane x.val y.val ∧
      (∀ z : E, (1 - t) * kernel x.val z + t * kernel y.val z ≤ kernel m.val z) ∧
      (∀ z ∈ plane x.val y.val,
        kernel m.val z = (1 - t) * kernel x.val z + t * kernel y.val z) ∧
      (t = 0 → m = x) ∧ (t = 1 → m = y) := by
  rcases eq_or_lt_of_le ht.1 with h | ht₀
  · subst t
    exact ⟨x, plane_left _ _, by simp, by simp, by simp, by norm_num⟩
  rcases eq_or_lt_of_le ht.2 with h | ht₁
  · subst t
    exact ⟨y, plane_right _ _, by simp, by simp, by norm_num, by simp⟩
  let c := Real.sqrt (1 - t)
  let e := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.2 (sub_pos.2 ht₁)
  have he : 0 < e := Real.sqrt_pos.2 ht₀
  have hc₂ : c ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.2 ht.2)
  have he₂ : e ^ 2 = t := Real.sq_sqrt ht.1
  let a := c • x.val
  let b := e • y.val
  let A := q a
  let B := q b
  let D := ⟪a, b⟫
  have hD : 0 < D := by
    dsimp [D, a, b]
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_pos hc (mul_pos he (pos_inner x y))
  let R := Real.sqrt ((A - B) ^ 2 + 4 * D ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R ^ 2 = (A - B) ^ 2 + 4 * D ^ 2 := Real.sq_sqrt (by positivity)
  let k := (B - A + R) / 2
  have hk : 0 < k := by
    have hh : A - B < R := by
      by_contra! h
      have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A - B + R by linarith)
      nlinarith only [hh, hR₂, sq_pos_of_pos hD]
    dsimp only [k]
    linarith
  have hk₂ : D ^ 2 - k ^ 2 = (A - B) * k := by
    dsimp only [k]
    nlinarith only [hR₂]
  let L := D ^ 2 + k ^ 2
  have hL : 0 < L := by dsimp only [L]; positivity
  let U := D • a + k • b
  let V := (-k) • a + D • b
  have hUV : ⟪U, V⟫ = 0 := by
    change ⟪D • a + k • b, (-k) • a + D • b⟫ = 0
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b]
    rw [show ⟪a, a⟫ = A from rfl, show ⟪b, b⟫ = B from rfl, show ⟪a, b⟫ = D from rfl]
    linear_combination D * hk₂
  have hdiff : q U - q V = k * ((A - B) ^ 2 + 4 * D ^ 2) := by
    change q (D • a + k • b) - q ((-k) • a + D • b) = _
    simp only [q, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b]
    rw [show ⟪a, a⟫ = A from rfl, show ⟪b, b⟫ = B from rfl, show ⟪a, b⟫ = D from rfl]
    linear_combination (A - B) * hk₂
  have hdiff_pos : 0 < q U - q V := by rw [hdiff]; positivity
  have hU : 0 < q U := by linarith [q_nonneg V]
  let f := Real.sqrt ((q U - q V) / (L * q U))
  have hf : 0 < f := Real.sqrt_pos.2 (div_pos hdiff_pos (mul_pos hL hU))
  have hf₂ : f ^ 2 = (q U - q V) / (L * q U) :=
    Real.sq_sqrt (div_nonneg hdiff_pos.le (mul_nonneg hL.le hU.le))
  have hmpos : f • U ∈ positive := by
    change f • (D • (c • x.val) + k • (e • y.val)) ∈ positive
    simp only [smul_add, smul_smul]
    exact pos_combo _ _ x y (mul_pos hf (mul_pos hD hc)) (mul_pos hf (mul_pos hk he))
  let m : X := ⟨f • U, hmpos⟩
  let P := plane x.val y.val
  let W := plane U V
  have hmP : m.val ∈ P :=
    P.smul_mem _ (P.add_mem (P.smul_mem _ (P.smul_mem _ (plane_left _ _)))
      (P.smul_mem _ (P.smul_mem _ (plane_right _ _))))
  have hUW : U ∈ W := plane_left _ _
  have hVW : V ∈ W := plane_right _ _
  have mult_mem (l : ℝ) (hl : l ≠ 0) (v : E) (hv : l • v ∈ W) : v ∈ W := by
    have h := W.smul_mem l⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at h
  have haW : a ∈ W := by
    apply mult_mem L hL.ne'
    have h : L • a = D • U - k • V := by
      dsimp only [L, U, V]
      module
    rw [h]
    exact W.sub_mem (W.smul_mem _ hUW) (W.smul_mem _ hVW)
  have hbW : b ∈ W := by
    apply mult_mem L hL.ne'
    have h : L • b = k • U + D • V := by
      dsimp only [L, U, V]
      module
    rw [h]
    exact W.add_mem (W.smul_mem _ hUW) (W.smul_mem _ hVW)
  have hPW : P ≤ W := plane_le (mult_mem c hc.ne' _ haW) (mult_mem e he.ne' _ hbW)
  have hidentity (z : E) :
      L * (kernel m.val z - ((1 - t) * kernel x.val z + t * kernel y.val z)) =
        -(q V / q U * kernel U z + kernel V z) := by
    have h := rotated_kernel a b z D k
    change kernel U z + kernel V z = L * (kernel (c • x.val) z + kernel (e • y.val) z) at h
    rw [kernel_smul, kernel_smul, hc₂, he₂] at h
    change L * (kernel (f • U) z - _) = _
    rw [kernel_smul, hf₂]
    have hcoef : L * ((q U - q V) / (L * q U)) = 1 - q V / q U := by
      field_simp [hL.ne', hU.ne']
    calc
      _ = (L * ((q U - q V) / (L * q U))) * kernel U z -
          L * ((1 - t) * kernel x.val z + t * kernel y.val z) := by ring
      _ = _ := by rw [hcoef, ← h]; ring
  refine ⟨m, hmP, ?_, ?_, fun h => (ht₀.ne' h).elim, fun h => (ht₁.ne h).elim⟩
  · intro z
    have hz := orthogonal_bound U V z hU hUV
    have hm := hidentity z
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith only [hm, hz]) hL)
  · intro z hz
    have hm := hidentity z
    rw [orthogonal_eq U V z hU hUV (hPW hz), neg_zero] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hL.ne')

private theorem comparison :
    @OMA.S_mo_277510.HasCATZeroComparison X coneMetric := by
  intro x y
  choose g hmem hle heq hzero hone using interpolate x y
  let γ : ℝ → X := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then g t ht else x
  have hγ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t = g t ht := dif_pos ht
  have hP (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (γ t).val ∈ plane x.val y.val := by
    rw [hγ t ht]
    exact hmem t ht
  have hbilin (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      kernel (γ s).val (γ t).val =
        (1 - s) * (1 - t) * q x.val ^ 2 +
          (s * (1 - t) + (1 - s) * t) * kernel x.val y.val + s * t * q y.val ^ 2 := by
    have H (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : E) (hz : z ∈ plane x.val y.val) :
        kernel (γ r).val z = (1 - r) * kernel x.val z + r * kernel y.val z := by
      rw [hγ r hr]
      exact heq r hr z hz
    rw [H s hs _ (hP t ht), kernel_comm x.val (γ t).val, kernel_comm y.val (γ t).val,
      H t ht _ (plane_left _ _), H t ht _ (plane_right _ _),
      kernel_self, kernel_self, kernel_comm y.val x.val]
    ring
  have hdiag (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      q (γ s).val ^ 2 =
        (1 - s) * (1 - s) * q x.val ^ 2 +
          (s * (1 - s) + (1 - s) * s) * kernel x.val y.val + s * s * q y.val ^ 2 := by
    rw [← kernel_self, hbilin s s hs hs]
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨γ, (hγ 0 h₀).trans (hzero 0 h₀ rfl), (hγ 1 h₁).trans (hone 1 h₁ rfl), ?_, ?_⟩
  · intro s hs t ht
    change d (γ s).val (γ t).val = |s - t| * d x.val y.val
    have hd : d (γ s).val (γ t).val ^ 2 = (|s - t| * d x.val y.val) ^ 2 := by
      rw [mul_pow, sq_abs, d_sq, d_sq x.val y.val, hdiag s hs, hdiag t ht, hbilin s t hs ht]
      ring
    exact (sq_eq_sq₀ (d_nonneg _ _) (mul_nonneg (abs_nonneg _) (d_nonneg _ _))).mp hd
  · intro z
    change d z.val (γ (1 / 2)).val ^ 2 ≤
      (d z.val x.val ^ 2 + d z.val y.val ^ 2) / 2 - d x.val y.val ^ 2 / 4
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h := hle (1 / 2) ht z.val
    rw [← hγ (1 / 2) ht] at h
    rw [d_sq, d_sq z.val x.val, d_sq z.val y.val, d_sq x.val y.val, hdiag _ ht,
      kernel_comm z.val (γ (1 / 2)).val, kernel_comm z.val x.val, kernel_comm z.val y.val]
    linarith only [h]

private def sample (i : Fin 3) : X :=
  ⟨WithLp.toLp 2 (fun j => if i = j then (10 : ℝ) else 1), by
    intro j
    change 0 < if i = j then (10 : ℝ) else 1
    split <;> norm_num⟩

private theorem sample_coord (i j : Fin 3) :
    (sample i).val j = if i = j then 10 else 1 := rfl

private theorem q_coord (z : E) : q z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  change ⟪z, z⟫ = _
  rw [coord_inner, Fin.sum_univ_three]
  ring

private theorem sample_q (i : Fin 3) : q (sample i).val = 102 := by
  rw [q_coord]
  fin_cases i <;> norm_num [sample_coord, Fin.ext_iff]

private def score (z : E) : ℝ := ∑ i : Fin 3, kernel (sample i).val z

private theorem score_nonpos (z : E) : score z ≤ 0 := by
  have h : score z =
      -18 * q z - 42 * ((z 0 - z 1) ^ 2 + (z 0 - z 2) ^ 2 + (z 1 - z 2) ^ 2) := by
    simp only [score, kernel, sample_q, coord_inner, Fin.sum_univ_three, sample_coord, q_coord]
    norm_num [Fin.ext_iff]
    <;> ring
  rw [h]
  nlinarith only [q_nonneg z, sq_nonneg (z 0 - z 1),
    sq_nonneg (z 0 - z 2), sq_nonneg (z 1 - z 2)]

private def loss (z : X) : ℝ := ∑ i : Fin 3, (1 / 3 : ℝ) * d z.val (sample i).val ^ 2

private theorem loss_eq (z : X) : loss z = 102 ^ 2 + q z.val ^ 2 - (2 / 3) * score z.val := by
  simp only [loss, score, d_sq, sample_q, Fin.sum_univ_three]
  rw [kernel_comm z.val (sample 0).val, kernel_comm z.val (sample 1).val,
    kernel_comm z.val (sample 2).val]
  ring

private theorem improves (x : X) : ∃ y : X, loss y < loss x := by
  let y : X := ⟨(1 / 2 : ℝ) • x.val, by
    intro i
    exact mul_pos (by norm_num) (x.property i)⟩
  have hscore : score y.val = (1 / 2 : ℝ) ^ 2 * score x.val := by
    rw [score, score, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change kernel (sample i).val ((1 / 2 : ℝ) • x.val) = _
    rw [kernel_comm (sample i).val, kernel_smul, kernel_comm x.val]
  refine ⟨y, ?_⟩
  rw [loss_eq, loss_eq, hscore, show q y.val = (1 / 2 : ℝ) ^ 2 * q x.val from q_smul _ _]
  nlinarith only [score_nonpos x.val, sq_pos_of_pos (q_pos (pos_ne x))]

private theorem coneLocallyCompact :
    letI : MetricSpace X := coneMetric
    LocallyCompactSpace X :=
  open_positive.locallyCompactSpace

private theorem lift_comparison [MetricSpace X] (h : OMA.S_mo_277510.HasCATZeroComparison X) :
    OMA.S_mo_277510.HasCATZeroComparison (ULift X) := by
  intro x y
  obtain ⟨γ, h0, h1, hd, hm⟩ := h x.down y.down
  exact ⟨fun t => ⟨γ t⟩, congrArg ULift.up h0, congrArg ULift.up h1, hd, fun z => hm z.down⟩

private theorem liftLocallyCompact [MetricSpace X] [LocallyCompactSpace X] :
    LocallyCompactSpace (ULift X) := by
  let h : X ≃ₜ ULift X :=
    ⟨Equiv.ulift.symm, Isometry.continuous (fun _ _ => rfl),
      Isometry.continuous (fun _ _ => rfl)⟩
  exact h.symm.isOpenEmbedding.locallyCompactSpace

end

end OMA.ConeExample

open OMA.ConeExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277510.main) := by
  intro h
  letI : MetricSpace X := coneMetric
  let _ : LocallyCompactSpace X := coneLocallyCompact
  letI : LocallyCompactSpace (ULift X) := liftLocallyCompact
  obtain ⟨x, hx⟩ := h (ULift X) (lift_comparison comparison) 3
    (fun i => ULift.up (sample i)) (fun _ => 1 / 3) (by intro i; norm_num)
    (by norm_num [Fin.sum_univ_three])
  obtain ⟨y, hy⟩ := improves x.down
  exact (not_lt_of_ge (hx (Set.mem_univ (ULift.up y)))) hy
