import OMAStatements.S_mo_510110

namespace TangleCube

noncomputable section

private def atSlice (m s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (m : ℝ), by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    have ht := mul_le_mul_of_nonneg_left t.property.2 hs
    have hm := mul_le_mul_of_nonneg_left m.property.2 s.property.1
    constructor
    · exact add_nonneg (mul_nonneg hs t.property.1) (mul_nonneg s.property.1 m.property.1)
    · linarith⟩

private theorem atSlice_zero (m t : I) : atSlice m 0 t = t := by
  apply Subtype.ext
  simp [atSlice]

private theorem atSlice_one (m t : I) : atSlice m 1 t = m := by
  apply Subtype.ext
  simp [atSlice]

private theorem atSlice_fixed (m s : I) : atSlice m s m = m := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * (m : ℝ) + (s : ℝ) * (m : ℝ) = (m : ℝ)
  ring

private def upper (s t : I) : I :=
  ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    have hprod : (1 - (s : ℝ)) * (t : ℝ) ≤ 1 - (s : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hs
    exact ⟨add_nonneg s.property.1 (mul_nonneg hs t.property.1), by linarith only [hprod]⟩⟩

private theorem upper_zero_left (t : I) : upper 0 t = t := by
  apply Subtype.ext
  simp [upper]

private theorem upper_one_left (t : I) : upper 1 t = 1 := by
  apply Subtype.ext
  simp [upper]

private theorem upper_one_right (s : I) : upper s 1 = 1 := by
  apply Subtype.ext
  simp [upper]

private theorem continuous_atSlice (m : I) :
    Continuous (fun p : I × I => atSlice m p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem continuous_upper : Continuous (fun p : I × I => upper p.1 p.2) := by
  exact ((continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable {S : Type*} [TopologicalSpace S]

private def onSlice (m : I) (f : C(Square, I × S)) : C(Square, I × S) :=
  ⟨fun p => (m, (f p).2), continuous_const.prodMk f.continuous.snd⟩

/-- The product deformation onto the slice preserves the boundary of a based square. -/
private theorem onto_slice (A : Set (I × S)) (m : I) (b : S)
    (slice : ∀ z : S, (m, z) ∈ A)
    (f : C(Square, I × S)) (hf : Absolute (m, b) f) :
    ∃ g : C(Square, I × S),
      (∀ p, g p ∈ A) ∧ ContinuousMap.HomotopicWith f g (Absolute (m, b)) := by
  refine ⟨onSlice m f, fun p => slice (f p).2, ?_⟩
  refine ⟨{ toFun := fun sp => (atSlice m sp.1 (f sp.2).1, (f sp.2).2)
            continuous_toFun := ((continuous_atSlice m).comp
              (continuous_fst.prodMk (f.continuous.comp continuous_snd).fst)).prodMk
                (f.continuous.comp continuous_snd).snd
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro p
    rw [atSlice_zero]
  · intro p
    simp [onSlice, atSlice_one]
  · intro t p hp
    change (atSlice m t (f p).1, (f p).2) = (m, b)
    rw [hf p hp]
    simp [atSlice_fixed]

/-- The canonical map sending absolute squares to relative classes has zero image. -/
theorem canonical_trivial (A : Set (I × S)) (m : I) (b : S)
    (slice : ∀ z : S, (m, z) ∈ A)
    (f : C(Square, I × S)) (hf : Absolute (m, b) f) :
    ContinuousMap.HomotopicWith f (ContinuousMap.const Square (m, b)) (Relative A (m, b)) := by
  obtain ⟨g, hgA, ⟨H⟩⟩ := onto_slice A m b slice f hf
  have hleft : ContinuousMap.HomotopicWith f g (Relative A (m, b)) := by
    refine ⟨{ toHomotopy := H.toHomotopy
              prop' := ?_ }⟩
    intro t
    constructor
    · intro p hp
      exact H.prop' t p (Or.inl hp)
    · intro x
      change H (t,(x,0)) ∈ A
      rw [show H (t,(x,0)) = (m, b) from H.prop' t (x,0) (Or.inr rfl)]
      exact slice b
  have hg : Absolute (m, b) g := by
    intro p hp
    exact (H.map_one_left p).symm.trans (H.prop' 1 p hp)
  have hright : ContinuousMap.HomotopicWith g (ContinuousMap.const Square (m, b)) (Relative A (m, b)) := by
    refine ⟨{ toFun := fun sp => g (sp.2.1, upper sp.1 sp.2.2)
              continuous_toFun := g.continuous.comp (continuous_snd.fst.prodMk
                (continuous_upper.comp (continuous_fst.prodMk continuous_snd.snd)))
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro p
      rw [upper_zero_left]
    · intro p
      rw [upper_one_left]
      exact hg _ (Or.inl (Or.inr (Or.inr rfl)))
    · intro t
      constructor
      · intro p hp
        change g (p.1, upper t p.2) = (m, b)
        apply hg
        rcases hp with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (h ▸ upper_one_right t)))
      · intro x
        exact hgA (x, upper t 0)
  exact hleft.trans hright

end

end TangleCube

namespace TangleCube.Classes

theorem canonical_zero_of_slice {S : Type*} [TopologicalSpace S] (A : Set (I × S)) (m : I) (b : S)
    (slice : ∀ q : S, (m, q) ∈ A) (c : HomotopyGroup.Pi 2 (I × S) (m, b)) :
    canonical A (m, b) (slice b) c = zeroClass A (m, b) (slice b) := by
  refine Quotient.inductionOn c ?_
  intro f
  exact Quotient.sound (canonical_trivial A m b slice (squareOfLoop f).val (squareOfLoop f).property)

end TangleCube.Classes

namespace TangleTube

noncomputable section

open TangleCube

private theorem radius_lt {r : ℝ} (h : (r - 1/8) ^ 2 < (1/16 : ℝ) ^ 2) : r < 3/16 := by
  by_contra! h'
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ r - 1/16 by linarith)]

private theorem tube0_time {p : X} (h : p ∈ tube0) : (p.1 : ℝ) < 1/4 := by
  have hr : radius p.1 p.2.val.1 < 3/16 := by
    apply radius_lt
    linarith [h.2, sq_nonneg p.2.val.2.1]
  have ht : (p.1 : ℝ) ≤ radius p.1 p.2.val.1 := by
    calc
      (p.1 : ℝ) = Real.sqrt ((p.1 : ℝ) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg p.1.property.1]
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2.val.1])
  linarith

private theorem tube1_time {p : X} (h : p ∈ tube1) : 3/4 < (p.1 : ℝ) := by
  have h' := tube0_time (p := (flip p.1, p.2)) h
  change 1 - (p.1 : ℝ) < 1/4 at h'
  linarith

private theorem middle_mem_exterior (b : Sphere) : (half, b) ∈ (tube0 ∪ tube1)ᶜ := by
  rintro (h | h)
  · have h' := tube0_time h
    norm_num [half] at h'
  · have h' := tube1_time h
    norm_num [half] at h'

private theorem eq_of_nonneg_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
    congrArg Real.sqrt h

private def radial (d : Disk) : ℝ := 1/8 + d.val.1

private theorem disk_first (d : Disk) : d.val.1 ^ 2 < (1/16 : ℝ) ^ 2 := by
  linarith [d.property, sq_nonneg d.val.2]

private theorem disk_second (d : Disk) : d.val.2 ^ 2 < (1/16 : ℝ) ^ 2 := by
  linarith [d.property, sq_nonneg d.val.1]

private theorem radial_pos (d : Disk) : 0 < radial d := by
  have h := disk_first d
  unfold radial
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ -d.val.1 - 1/8 by linarith)
    (show 0 ≤ -d.val.1 + 1/8 by linarith)]

private theorem radial_lt (d : Disk) : radial d < 3/16 := by
  apply radius_lt
  convert disk_first d using 1
  unfold radial
  ring

private def angle (u : I) : ℝ := 2 * (u : ℝ) - 1

private def height (u : I) : ℝ := Real.sqrt (1 - angle u ^ 2)

private theorem angle_sq_le (u : I) : angle u ^ 2 ≤ 1 := by
  unfold angle
  nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)]

private theorem height_sq (u : I) : height u ^ 2 = 1 - angle u ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (angle_sq_le u))

private theorem height_le (u : I) : height u ≤ 1 := by
  unfold height
  simpa only [Real.sqrt_one] using
    (Real.sqrt_le_sqrt (show 1 - angle u ^ 2 ≤ 1 by nlinarith [sq_nonneg (angle u)]))

private def tubeTime (u : I) (d : Disk) : ℝ := radial d * height u

private def tubeX (u : I) (d : Disk) : ℝ := radial d * angle u

private theorem tubeTime_nonneg (u : I) (d : Disk) : 0 ≤ tubeTime u d :=
  mul_nonneg (radial_pos d).le (Real.sqrt_nonneg _)

private theorem tubeTime_le (u : I) (d : Disk) : tubeTime u d ≤ 1 :=
  ((mul_le_mul_of_nonneg_left (height_le u) (radial_pos d).le).trans
    (by simpa only [mul_one] using (radial_lt d).le.trans (by norm_num)))

private theorem tube_coords_sq (u : I) (d : Disk) :
    tubeTime u d ^ 2 + tubeX u d ^ 2 = radial d ^ 2 := by
  unfold tubeTime tubeX
  rw [mul_pow, mul_pow, ← mul_add, height_sq]
  ring

private theorem tube_sphere_bound (u : I) (d : Disk) :
    0 < 1 - tubeX u d ^ 2 - d.val.2 ^ 2 := by
  have hr : radial d ^ 2 < (3/16 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr (radial_lt d)) (show 0 < 3/16 + radial d by
      linarith [radial_pos d])]
  linarith [tube_coords_sq u d, sq_nonneg (tubeTime u d), disk_second d]

private theorem tube_coords_radius (u : I) (d : Disk) :
    radius (tubeTime u d) (tubeX u d) = radial d := by
  unfold radius
  rw [tube_coords_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (radial_pos d).le]

/-- Polar coordinates in the half-plane give a tube about the bottom semicircle. -/
private def toTube (a : I × Disk) : tube0 := by
  let u := a.1
  let d := a.2
  let t : I := ⟨tubeTime u d, tubeTime_nonneg u d, tubeTime_le u d⟩
  let s : Sphere := ⟨(tubeX u d, d.val.2, Real.sqrt (1 - tubeX u d ^ 2 - d.val.2 ^ 2)), by
    change tubeX u d ^ 2 + d.val.2 ^ 2 + Real.sqrt (1 - tubeX u d ^ 2 - d.val.2 ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (tube_sphere_bound u d).le]
    ring⟩
  refine ⟨(t, s), Real.sqrt_pos.2 (tube_sphere_bound u d), ?_⟩
  change (radius (tubeTime u d) (tubeX u d) - 1/8) ^ 2 + d.val.2 ^ 2 < (1/16 : ℝ) ^ 2
  rw [tube_coords_radius]
  convert d.property using 1
  unfold radial
  ring

private def pointRadius (p : tube0) : ℝ := radius p.val.1 p.val.2.val.1

private theorem point_radius_pos (p : tube0) : 0 < pointRadius p := by
  have h := p.property.2
  change (pointRadius p - 1/8) ^ 2 + p.val.2.val.2.1 ^ 2 < (1/16 : ℝ) ^ 2 at h
  by_contra! hn
  nlinarith [sq_nonneg p.val.2.val.2.1,
    mul_nonneg (neg_nonneg.mpr hn) (show 0 ≤ 1/4 - pointRadius p by linarith)]

private theorem point_x_abs_le (p : tube0) : |p.val.2.val.1| ≤ pointRadius p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.val.1 : ℝ)])

private def fromTube (p : tube0) : I × Disk := by
  let q := p.val.2.val.1 / pointRadius p
  have hq : -1 ≤ q ∧ q ≤ 1 := by
    constructor
    · apply (le_div_iff₀ (point_radius_pos p)).2
      simpa only [neg_one_mul] using (abs_le.mp (point_x_abs_le p)).1
    · apply (div_le_iff₀ (point_radius_pos p)).2
      simpa only [one_mul] using (abs_le.mp (point_x_abs_le p)).2
  exact (⟨(q + 1) / 2, by constructor <;> linarith [hq.1, hq.2]⟩,
    ⟨(pointRadius p - 1/8, p.val.2.val.2.1), p.property.2⟩)

private theorem toTube_continuous : Continuous toTube := by
  unfold toTube tubeTime tubeX radial height angle
  dsimp only
  fun_prop

private theorem pointRadius_continuous : Continuous pointRadius := by
  unfold pointRadius radius
  fun_prop

private theorem fromTube_continuous : Continuous fromTube := by
  unfold fromTube
  dsimp only
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (((show Continuous (fun p : tube0 => p.val.2.val.1) by fun_prop).div
      pointRadius_continuous (fun p => (point_radius_pos p).ne')).add continuous_const).div_const 2
  · apply Continuous.subtype_mk
    exact (pointRadius_continuous.sub continuous_const).prodMk (by fun_prop)

private theorem from_to (a : I × Disk) : fromTube (toTube a) = a := by
  obtain ⟨u, d⟩ := a
  apply Prod.ext
  · apply Subtype.ext
    change (tubeX u d / radius (tubeTime u d) (tubeX u d) + 1) / 2 = (u : ℝ)
    rw [tube_coords_radius]
    unfold tubeX angle
    field_simp [(radial_pos d).ne']
    ring
  · apply Subtype.ext
    apply Prod.ext
    · change radius (tubeTime u d) (tubeX u d) - 1/8 = d.val.1
      rw [tube_coords_radius]
      unfold radial
      ring
    · rfl

private theorem to_from (p : tube0) : toTube (fromTube p) = p := by
  let u := (fromTube p).1
  let d := (fromTube p).2
  have hr : radial d = pointRadius p := by
    change 1/8 + (pointRadius p - 1/8) = pointRadius p
    ring
  have ha : angle u = p.val.2.val.1 / pointRadius p := by
    change 2 * ((p.val.2.val.1 / pointRadius p + 1) / 2) - 1 = _
    ring
  have hx : tubeX u d = p.val.2.val.1 := by
    unfold tubeX
    rw [hr, ha]
    field_simp [(point_radius_pos p).ne']
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change tubeTime u d = (p.val.1 : ℝ)
    apply eq_of_nonneg_of_sq_eq (tubeTime_nonneg u d) p.val.1.property.1
    have h := tube_coords_sq u d
    rw [hx, hr, pointRadius, radius, Real.sq_sqrt (by positivity)] at h
    linarith
  · apply Subtype.ext
    apply Prod.ext
    · exact hx
    · apply Prod.ext
      · rfl
      · change Real.sqrt (1 - tubeX u d ^ 2 - d.val.2 ^ 2) = p.val.2.val.2.2
        apply eq_of_nonneg_of_sq_eq (Real.sqrt_nonneg _) p.property.1.le
        rw [Real.sq_sqrt (tube_sphere_bound u d).le, hx]
        have h := p.val.2.property
        change p.val.2.val.1 ^ 2 + p.val.2.val.2.1 ^ 2 + p.val.2.val.2.2 ^ 2 = 1 at h
        change 1 - p.val.2.val.1 ^ 2 - p.val.2.val.2.1 ^ 2 = p.val.2.val.2.2 ^ 2
        linarith

private def chart0 : I × Disk ≃ₜ tube0 where
  toFun := toTube
  invFun := fromTube
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := toTube_continuous
  continuous_invFun := fromTube_continuous

private theorem flip_flip (t : I) : flip (flip t) = t := by
  apply Subtype.ext
  change 1 - (1 - (t : ℝ)) = (t : ℝ)
  ring

private theorem flip_eq_one (t : I) : flip t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change 1 - (t : ℝ) = 1 at h'
    apply Subtype.ext
    change (t : ℝ) = 0
    linarith
  · rintro rfl
    apply Subtype.ext
    change (1 : ℝ) - 0 = 1
    norm_num

private theorem reflect_continuous : Continuous (fun p : X => (flip p.1, p.2)) := by
  apply Continuous.prodMk _ continuous_snd
  unfold flip
  apply Continuous.subtype_mk
  fun_prop

private def reflectTube : tube0 ≃ₜ tube1 where
  toFun p := ⟨(flip p.val.1, p.val.2), by
    change (flip (flip p.val.1), p.val.2) ∈ tube0
    rw [flip_flip]
    exact p.property⟩
  invFun p := ⟨(flip p.val.1, p.val.2), p.property⟩
  left_inv p := by
    apply Subtype.ext
    change (flip (flip p.val.1), p.val.2) = p.val
    rw [flip_flip]
  right_inv p := by
    apply Subtype.ext
    change (flip (flip p.val.1), p.val.2) = p.val
    rw [flip_flip]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact reflect_continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact reflect_continuous.comp continuous_subtype_val

private def chart1 : I × Disk ≃ₜ tube1 := chart0.trans reflectTube

private theorem tube0_open : IsOpen tube0 := by
  have hz : Continuous (fun p : X => p.2.val.2.2) := by fun_prop
  have hr : Continuous (fun p : X =>
      (radius p.1 p.2.val.1 - 1/8) ^ 2 + p.2.val.2.1 ^ 2) := by
    unfold radius
    fun_prop
  exact (isOpen_lt continuous_const hz).inter (isOpen_lt hr continuous_const)

private theorem tube1_open : IsOpen tube1 := tube0_open.preimage reflect_continuous

private theorem tubes_disjoint : Disjoint tube0 tube1 := by
  rw [Set.disjoint_left]
  intro p h0 h1
  linarith [tube0_time h0, tube1_time h1]

private theorem core_embedding {tube : Set X} (chart : I × Disk ≃ₜ tube) :
    Topology.IsClosedEmbedding (fun u : I => (chart (u, diskZero)).val) := by
  refine (continuous_subtype_val.comp (chart.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosedEmbedding ?_
  intro u v h
  exact congrArg Prod.fst (chart.injective (Subtype.ext h))

private theorem chart0_boundary (u : I) (d : Disk) :
    (chart0 (u, d)).val.1 = 0 ↔ u = 0 ∨ u = 1 := by
  constructor
  · intro h
    have ht : tubeTime u d = 0 := congrArg Subtype.val h
    have hh := (mul_eq_zero.mp ht).resolve_left (radial_pos d).ne'
    have hs := height_sq u
    change height u = 0 at hh
    rw [hh] at hs
    have ha : (angle u - 1) * (angle u + 1) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp ha with h1 | h0
    · right
      apply Subtype.ext
      change (u : ℝ) = 1
      unfold angle at h1
      linarith
    · left
      apply Subtype.ext
      change (u : ℝ) = 0
      unfold angle at h0
      linarith
  · rintro (rfl | rfl) <;> apply Subtype.ext <;>
      change tubeTime _ d = 0 <;> norm_num [tubeTime, height, angle]

private theorem chart1_boundary (u : I) (d : Disk) :
    (chart1 (u, d)).val.1 = 1 ↔ u = 0 ∨ u = 1 := by
  change flip (chart0 (u, d)).val.1 = 1 ↔ _
  rw [flip_eq_one, chart0_boundary]

end

end TangleTube

namespace OMA.S_mo_510110

open TangleTube TangleCube TangleCube.Classes

private theorem result : type_of% @main := by
  refine ⟨tube0_open, tube1_open, tubes_disjoint, fun _ => tube0_time, fun _ => tube1_time,
    ⟨chart0, chart1, core_embedding chart0, core_embedding chart1, chart0_boundary, chart1_boundary⟩,
    middle_mem_exterior, ?_⟩
  intro b hb
  have hzero := canonical_zero_of_slice (tube0 ∪ tube1)ᶜ half b middle_mem_exterior
  refine ⟨hzero, ?_⟩
  intro fromInt hinj
  have heq : (0 : ℤ) = 1 := hinj ((hzero (fromInt 0)).trans (hzero (fromInt 1)).symm)
  exact zero_ne_one heq

end OMA.S_mo_510110

theorem OMA.solution : type_of% @OMA.S_mo_510110.main := OMA.S_mo_510110.result
