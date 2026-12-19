import OMAReductions.R_mo_408200_R1

namespace RectangleContactGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem dot_coordinates (v w : Plane) :
    inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private noncomputable def sector (v : Plane) : Fin 4 :=
  if 0 < v 0 ∧ 0 ≤ v 1 then 0
  else if v 0 ≤ 0 ∧ 0 < v 1 then 1
  else if v 0 < 0 ∧ v 1 ≤ 0 then 2
  else 3

private theorem last_sector {v : Plane} (hv : v ≠ 0)
    (h0 : ¬ (0 < v 0 ∧ 0 ≤ v 1)) (h1 : ¬ (v 0 ≤ 0 ∧ 0 < v 1))
    (h2 : ¬ (v 0 < 0 ∧ v 1 ≤ 0)) : 0 ≤ v 0 ∧ v 1 < 0 := by
  have hx : 0 ≤ v 0 := by
    by_contra! h
    rcases le_or_gt (v 1) 0 with hy | hy
    · exact h2 ⟨h, hy⟩
    · exact h1 ⟨h.le, hy⟩
  refine ⟨hx, ?_⟩
  by_contra! hy
  have hx0 : v 0 = 0 := le_antisymm (le_of_not_gt fun h => h0 ⟨h, hy⟩) hx
  have hy0 : v 1 = 0 := le_antisymm (le_of_not_gt fun h => h1 ⟨hx0.le, h⟩) hy
  apply hv
  ext i
  fin_cases i
  · exact hx0
  · exact hy0

private theorem positive_inner_of_same_sector {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    (edge : sector v = sector w) : 0 < inner ℝ v w := by
  rw [dot_coordinates]
  unfold sector at edge
  split_ifs at edge <;> norm_num [Fin.ext_iff] at edge
  · exact add_pos_of_pos_of_nonneg (mul_pos ‹0 < v 0 ∧ 0 ≤ v 1›.1 ‹0 < w 0 ∧ 0 ≤ w 1›.1)
      (mul_nonneg ‹0 < v 0 ∧ 0 ≤ v 1›.2 ‹0 < w 0 ∧ 0 ≤ w 1›.2)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg_of_nonpos_of_nonpos ‹v 0 ≤ 0 ∧ 0 < v 1›.1 ‹w 0 ≤ 0 ∧ 0 < w 1›.1)
      (mul_pos ‹v 0 ≤ 0 ∧ 0 < v 1›.2 ‹w 0 ≤ 0 ∧ 0 < w 1›.2)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos_of_neg_of_neg ‹v 0 < 0 ∧ v 1 ≤ 0›.1 ‹w 0 < 0 ∧ w 1 ≤ 0›.1)
      (mul_nonneg_of_nonpos_of_nonpos ‹v 0 < 0 ∧ v 1 ≤ 0›.2 ‹w 0 < 0 ∧ w 1 ≤ 0›.2)
  · have a := last_sector hv ‹_› ‹_› ‹_›
    have b := last_sector hw ‹_› ‹_› ‹_›
    exact add_pos_of_nonneg_of_pos (mul_nonneg a.1 b.1) (mul_pos_of_neg_of_neg a.2 b.2)

/-- In the plane every five nonzero vectors include two with positive inner product. -/
theorem exists_positive_pair (v : Fin 5 → Plane) (nonzero : ∀ i, v i ≠ 0) :
    ∃ i j, i ≠ j ∧ 0 < inner ℝ (v i) (v j) := by
  by_contra! h
  have injective : Function.Injective (sector ∘ v) := by
    intro i j eq
    by_contra neq
    exact (not_lt_of_ge (h i j neq))
      (positive_inner_of_same_sector (nonzero i) (nonzero j) eq)
  have := Fintype.card_le_of_injective (sector ∘ v) injective
  simp at this

private theorem component_gt_neg_one {a b : ℝ} (positive : 0 < a + b)
    (squareBound : a ^ 2 + b ^ 2 ≤ 2) : -1 < a := by
  by_contra! ha
  have hb : 1 < b := by linarith
  have qa : 1 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ -1 - a by linarith) (show 0 ≤ 1 - a by linarith)]
  have qb : 1 < b ^ 2 := by
    nlinarith [mul_pos (show 0 < b - 1 by linarith) (show 0 < b + 1 by linarith)]
  linarith

private theorem on_bisector {a : Fin 2 → Plane} (axes : Orthonormal ℝ a) (i : Fin 2) :
    inner ℝ (a i) (a 0 + a 1) = 1 := by
  rw [inner_add_right, orthonormal_iff_ite.mp axes i 0, orthonormal_iff_ite.mp axes i 1]
  fin_cases i <;> norm_num [Fin.ext_iff]

private theorem bisector_norm {a : Fin 2 → Plane} (axes : Orthonormal ℝ a) :
    inner ℝ (a 0 + a 1) (a 0 + a 1) = 2 := by
  rw [inner_add_left, on_bisector axes 0, on_bisector axes 1]
  norm_num

private theorem overlap_half {a : Fin 2 → Plane} (axes : Orthonormal ℝ a) {w : Plane}
    (hw : inner ℝ w w = 2) (positive : 0 < inner ℝ (a 0 + a 1) w) (i : Fin 2) :
    0 < inner ℝ (a i) ((a 0 + a 1) + w) := by
  have squares : (inner ℝ (a 0) w) ^ 2 + (inner ℝ (a 1) w) ^ 2 ≤ 2 := by
    have normSquare : ‖w‖ ^ 2 = 2 := (real_inner_self_eq_norm_sq w).symm.trans hw
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, normSquare] using
      Orthonormal.sum_inner_products_le w (s := Finset.univ) axes
  rw [inner_add_left] at positive
  rw [inner_add_right, on_bisector axes i]
  fin_cases i
  · change 0 < 1 + inner ℝ (a 0) w
    linarith [component_gt_neg_one positive squares]
  · change 0 < 1 + inner ℝ (a 1) w
    linarith [component_gt_neg_one (by linarith : 0 < inner ℝ (a 1) w + inner ℝ (a 0) w)
      (by linarith : (inner ℝ (a 1) w) ^ 2 + (inner ℝ (a 0) w) ^ 2 ≤ 2)]

/-- Among five orthonormal frames in the plane, two of their open positive
quadrants share a direction. -/
theorem two_quadrants_overlap (axes : Fin 5 → Fin 2 → Plane) (ortho : ∀ i, Orthonormal ℝ (axes i)) :
    ∃ i j, i ≠ j ∧ ∃ w : Plane, ∀ k, 0 < inner ℝ (axes i k) w ∧ 0 < inner ℝ (axes j k) w := by
  let diagonal (i : Fin 5) := axes i 0 + axes i 1
  have normDiagonal (i : Fin 5) : inner ℝ (diagonal i) (diagonal i) = 2 :=
    bisector_norm (ortho i)
  have nonzero (i : Fin 5) : diagonal i ≠ 0 := by
    intro eq
    simpa [eq] using normDiagonal i
  obtain ⟨i, j, hij, hi⟩ := exists_positive_pair diagonal nonzero
  refine ⟨i, j, hij, diagonal i + diagonal j, fun k => ⟨?_, ?_⟩⟩
  · exact overlap_half (ortho i) (normDiagonal j) hi k
  · have hj : 0 < inner ℝ (diagonal j) (diagonal i) := by rwa [real_inner_comm]
    rw [add_comm (diagonal i) (diagonal j)]
    exact overlap_half (ortho j) (normDiagonal i) hj k

open OMA.S_mo_408200
open scoped Topology

private def side (R : Rectangle) : Fin 2 → Plane := ![R.firstSide, R.secondSide]

private theorem length_pos (R : Rectangle) (i : Fin 2) : 0 < ‖side R i‖ := by
  apply norm_pos_iff.mpr
  fin_cases i
  · exact R.firstSide_ne
  · exact R.secondSide_ne

private noncomputable def axis (R : Rectangle) (i : Fin 2) : Plane :=
  ‖side R i‖⁻¹ • side R i

private theorem axisOrthonormal (R : Rectangle) : Orthonormal ℝ (axis R) := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [axis, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (length_pos R i)),
      inv_mul_cancel₀ (length_pos R i).ne']
  · intro i j hij
    have reverseOrthogonal : inner ℝ R.secondSide R.firstSide = 0 := by
      rw [real_inner_comm]
      exact R.perpendicular
    fin_cases i <;> fin_cases j <;>
      simp [axis, side, real_inner_smul_left, real_inner_smul_right, R.perpendicular,
        reverseOrthogonal] at hij ⊢

private theorem scale_axis (R : Rectangle) (i : Fin 2) :
    ‖side R i‖ • axis R i = side R i := by
  simp [axis, smul_smul, mul_inv_cancel₀ (length_pos R i).ne']

private theorem coord_axis_side (R : Rectangle) (i j : Fin 2) :
    inner ℝ (axis R i) (side R j) = ‖side R j‖ * (if i = j then 1 else 0) := by
  conv_lhs => rw [← scale_axis R j]
  rw [real_inner_smul_right, orthonormal_iff_ite.mp (axisOrthonormal R)]

private noncomputable def coord (R : Rectangle) (q : Plane) (i : Fin 2) : ℝ :=
  inner ℝ (axis R i) (q - R.origin)

private theorem coord_decompose (R : Rectangle) (q : Plane) :
    coord R q 0 • axis R 0 + coord R q 1 • axis R 1 = q - R.origin := by
  let v := basisOfOrthonormalOfCardEqFinrank (axisOrthonormal R)
    (by simp)
  let b := v.toOrthonormalBasis (by simpa [v] using axisOrthonormal R)
  have basis_eq : (b : Fin 2 → Plane) = axis R := by simp [b, v]
  have hb := b.sum_repr' (q - R.origin)
  simpa only [Fin.sum_univ_two, basis_eq, coord] using hb

private theorem weak_coords_in_rectangle (R : Rectangle) (z : Plane)
    (inside : ∀ i, coord R z i ∈ Set.Icc 0 ‖side R i‖) : z ∈ R.points := by
  have unitInterval (i : Fin 2) :
      coord R z i / ‖side R i‖ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (inside i).1 (length_pos R i).le,
      (div_le_one (length_pos R i)).mpr (inside i).2⟩
  refine ⟨coord R z 0 / ‖side R 0‖, unitInterval 0,
    coord R z 1 / ‖side R 1‖, unitInterval 1, ?_⟩
  have scale (i : Fin 2) : (coord R z i / ‖side R i‖) • side R i = coord R z i • axis R i := by
    calc
      _ = (coord R z i / ‖side R i‖) • (‖side R i‖ • axis R i) :=
        congrArg (fun v : Plane => (coord R z i / ‖side R i‖) • v) (scale_axis R i).symm
      _ = _ := by rw [smul_smul, div_mul_cancel₀ _ (length_pos R i).ne']
  change z = R.origin + (coord R z 0 / ‖side R 0‖) • side R 0 +
      (coord R z 1 / ‖side R 1‖) • side R 1
  rw [scale 0, scale 1, add_assoc, coord_decompose]
  abel

private theorem strict_coords_interior (R : Rectangle) (q : Plane)
    (inside : ∀ i, coord R q i ∈ Set.Ioo 0 ‖side R i‖) : q ∈ interior R.points := by
  let U := (fun z : Plane => coord R z 0) ⁻¹' Set.Ioo 0 ‖side R 0‖ ∩
    (fun z : Plane => coord R z 1) ⁻¹' Set.Ioo 0 ‖side R 1‖
  have cont (i : Fin 2) : Continuous (fun z : Plane => coord R z i) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have openU : IsOpen U := (isOpen_Ioo.preimage (cont 0)).inter (isOpen_Ioo.preimage (cont 1))
  apply interior_maximal _ openU ⟨inside 0, inside 1⟩
  rintro z ⟨h0, h1⟩
  apply weak_coords_in_rectangle R z
  intro i
  fin_cases i
  · exact Set.Ioo_subset_Icc_self h0
  · exact Set.Ioo_subset_Icc_self h1

private theorem coords_on_rectangle (R : Rectangle) {p : Plane} (hp : p ∈ R.points) :
    ∀ i, coord R p i ∈ Set.Icc 0 ‖side R i‖ := by
  obtain ⟨a, ha, b, hb, eq⟩ := hp
  have eq' : p - R.origin = a • side R 0 + b • side R 1 := by rw [eq]; abel
  have lower_upper (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
      t * ‖side R i‖ ∈ Set.Icc 0 ‖side R i‖ :=
    ⟨mul_nonneg ht.1 (length_pos R i).le, by
      simpa using mul_le_mul_of_nonneg_right ht.2 (length_pos R i).le⟩
  intro i
  simp only [coord, eq', inner_add_right, real_inner_smul_right, coord_axis_side]
  fin_cases i
  · simpa using lower_upper a ha 0
  · simpa using lower_upper b hb 1

private noncomputable def signIn (R : Rectangle) (p : Plane) (i : Fin 2) : ℝ :=
  if coord R p i = ‖side R i‖ then -1 else 1

private noncomputable def inward (R : Rectangle) (p : Plane) (i : Fin 2) : Plane :=
  signIn R p i • axis R i

private theorem signedOrthonormal (R : Rectangle) (sign : Fin 2 → ℝ)
    (valid : ∀ i, sign i = -1 ∨ sign i = 1) :
    Orthonormal ℝ (fun i => sign i • axis R i) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp (axisOrthonormal R)]
  split_ifs with h
  · subst j
    rcases valid i with eq | eq <;> norm_num [eq]
  · simp

private theorem inwardOrthonormal (R : Rectangle) (p : Plane) : Orthonormal ℝ (inward R p) := by
  apply signedOrthonormal R (signIn R p)
  intro i
  unfold signIn
  split_ifs <;> simp

private theorem segment_step {c L d : ℝ}
    (bounds : c ∈ Set.Icc 0 L) (lowDirection : c = 0 → 0 < d)
    (highDirection : c = L → d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, c + t * d ∈ Set.Ioo 0 L := by
  have cont : Continuous (fun t : ℝ => c + t * d) := by fun_prop
  have lim : Filter.Tendsto (fun t : ℝ => c + t * d) (𝓝[>] 0) (𝓝 c) := by
    simpa using (cont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lower : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < c + t * d := by
    by_cases zero : c = 0
    · filter_upwards [positive] with t ht
      simpa [zero] using mul_pos ht (lowDirection zero)
    · exact lim.eventually (Ioi_mem_nhds (lt_of_le_of_ne bounds.1 (Ne.symm zero)))
  have upper : ∀ᶠ t : ℝ in 𝓝[>] 0, c + t * d < L := by
    by_cases top : c = L
    · filter_upwards [positive] with t ht
      linarith [mul_neg_of_pos_of_neg ht (highDirection top)]
    · exact lim.eventually (Iio_mem_nhds (lt_of_le_of_ne bounds.2 top))
  exact lower.and upper

private theorem move_interior_signed (R : Rectangle) {p : Plane} (hp : p ∈ R.points)
    (w : Plane) (sign : Fin 2 → ℝ)
    (lower : ∀ i, coord R p i = 0 → sign i = 1)
    (upper : ∀ i, coord R p i = ‖side R i‖ → sign i = -1)
    (direction : ∀ i, 0 < inner ℝ (sign i • axis R i) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • w ∈ interior R.points := by
  have step (i : Fin 2) := segment_step (coords_on_rectangle R hp i)
    (fun h => by simpa [real_inner_smul_left, lower i h] using direction i)
    (fun h => by simpa [real_inner_smul_left, upper i h] using direction i)
  filter_upwards [step 0, step 1] with t h0 h1
  apply strict_coords_interior
  intro i
  have eq : coord R (p + t • w) i = coord R p i + t * inner ℝ (axis R i) w := by
    have shift : p + t • w - R.origin = (p - R.origin) + t • w := by abel
    simp [coord, shift, inner_add_right, real_inner_smul_right]
  rw [eq]
  fin_cases i
  · exact h0
  · exact h1

private theorem move_interior (R : Rectangle) {p : Plane} (hp : p ∈ R.points)
    (w : Plane) (direction : ∀ i, 0 < inner ℝ (inward R p i) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • w ∈ interior R.points := by
  apply move_interior_signed R hp w (signIn R p) _ _ direction
  · intro i h
    simp [signIn, h, (length_pos R i).ne]
  · intro i h
    simp [signIn, h]

/-- Five nondegenerate rectangles with pairwise disjoint interiors cannot
all contain one point, even when their side directions differ. -/
theorem no_five_at_point (R : Fin 5 → Rectangle) (p : Plane)
    (disjoint : ∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) :
    ¬ ∀ i, p ∈ (R i).points := by
  intro contains
  obtain ⟨i, j, neq, w, direction⟩ := two_quadrants_overlap (fun i => inward (R i) p)
    (fun i => inwardOrthonormal (R i) p)
  obtain ⟨t, hi, hj⟩ := ((move_interior (R i) (contains i) w fun k => (direction k).1).and
    (move_interior (R j) (contains j) w fun k => (direction k).2)).exists
  exact Set.disjoint_left.mp (disjoint i j neq) hi hj

private noncomputable def tilted (n d : Plane) : Plane :=
  !₂[(n 0 - n 1) * d 0 + (n 1 + n 0) * d 1,
     (n 0 + n 1) * d 0 + (n 1 - n 0) * d 1]

private theorem dot_tilted {n : Plane} (unit : inner ℝ n n = 1) (v w : Plane) :
    inner ℝ (tilted n v) (tilted n w) = 2 * inner ℝ v w := by
  have normalized : n 0 * n 0 + n 1 * n 1 = 1 := (dot_coordinates n n).symm.trans unit
  calc
    inner ℝ (tilted n v) (tilted n w) =
        2 * (n 0 * n 0 + n 1 * n 1) * inner ℝ v w := by
      simp [dot_coordinates, tilted]
      ring
    _ = _ := by rw [normalized, mul_one]

private theorem tilted_sum (n d : Plane) :
    tilted n d 0 + tilted n d 1 = 2 * inner ℝ n d := by
  simp [dot_coordinates, tilted]
  ring

private theorem sector_two {d : Plane} (h : sector d = 2) : d 0 < 0 ∧ d 1 ≤ 0 := by
  unfold sector at h
  split_ifs at h <;> norm_num [Fin.ext_iff] at h
  assumption

/-- Four pairwise nonacute vectors of norm `√2` cannot all have
projection strictly greater than `-1` on a fixed unit vector. -/
theorem four_exposed_bisectors {n : Plane} (unit : inner ℝ n n = 1) (v : Fin 4 → Plane)
    (size : ∀ i, inner ℝ (v i) (v i) = 2)
    (separate : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 0)
    (exposed : ∀ i, -1 < inner ℝ n (v i)) : False := by
  have square (i : Fin 4) : inner ℝ (tilted n (v i)) (tilted n (v i)) = 4 := by
    rw [dot_tilted unit, size]
    norm_num
  have nonzero (i : Fin 4) : tilted n (v i) ≠ 0 := by
    intro eq
    simpa [eq] using square i
  have avoid (i : Fin 4) : sector (tilted n (v i)) ≠ 2 := by
    intro hs
    let d := tilted n (v i)
    have negative : d 0 < 0 ∧ d 1 ≤ 0 := sector_two hs
    have sumGt : -2 < d 0 + d 1 := by
      change -2 < tilted n (v i) 0 + tilted n (v i) 1
      rw [tilted_sum]
      linarith [exposed i]
    have squared : d 0 * d 0 + d 1 * d 1 = 4 :=
      (dot_coordinates d d).symm.trans (square i)
    have sumLe : d 0 + d 1 ≤ 0 := add_nonpos negative.1.le negative.2
    have prod : 0 ≤ d 0 * d 1 := mul_nonneg_of_nonpos_of_nonpos negative.1.le negative.2
    have ltSq : 0 < (2 + (d 0 + d 1)) * (2 - (d 0 + d 1)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  let assign (i : Fin 4) : {s : Fin 4 // s ≠ 2} :=
    ⟨sector (tilted n (v i)), avoid i⟩
  have injective : Function.Injective assign := by
    intro i j eq
    by_contra neq
    have positive := positive_inner_of_same_sector (nonzero i) (nonzero j)
      (congrArg Subtype.val eq)
    rw [dot_tilted unit] at positive
    linarith [separate i j neq]
  have card := Fintype.card_le_of_injective assign injective
  have cardThree : Fintype.card {s : Fin 4 // s ≠ 2} = 3 := by decide
  norm_num [cardThree] at card

private theorem coord_difference (R : Rectangle) (p q : Plane) (i : Fin 2) :
    inner ℝ (axis R i) (q - p) = coord R q i - coord R p i := by
  have eq : q - p = (q - R.origin) - (p - R.origin) := by abel
  rw [eq, inner_sub_right]
  rfl

private theorem unit_axis (R : Rectangle) (i : Fin 2) :
    inner ℝ (axis R i) (axis R i) = 1 := by
  rw [orthonormal_iff_ite.mp (axisOrthonormal R) i i, if_pos rfl]

private theorem outside_projection (R : Rectangle) {p : Plane} (outside : p ∉ R.points) :
    ∃ n : Plane, inner ℝ n n = 1 ∧ ∀ q ∈ R.points, 0 < inner ℝ n (q - p) := by
  have outsideCoord : ¬ ∀ i, coord R p i ∈ Set.Icc 0 ‖side R i‖ :=
    fun all => outside (weak_coords_in_rectangle R p all)
  push Not at outsideCoord
  obtain ⟨i, hi⟩ := outsideCoord
  by_cases low : coord R p i < 0
  · refine ⟨axis R i, unit_axis R i, ?_⟩
    intro q hq
    rw [coord_difference]
    exact sub_pos.mpr (low.trans_le (coords_on_rectangle R hq i).1)
  · have high : ‖side R i‖ < coord R p i :=
      lt_of_not_ge (fun h => hi ⟨le_of_not_gt low, h⟩)
    refine ⟨-axis R i, by rw [inner_neg_left, inner_neg_right, neg_neg, unit_axis], ?_⟩
    intro q hq
    rw [inner_neg_left, coord_difference]
    linarith [(coords_on_rectangle R hq i).2]

private theorem corner_point (R : Rectangle) {q : Plane} (hq : q ∈ R.corners) : q ∈ R.points := by
  simp only [Rectangle.corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num, 0, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, 0, by norm_num, by simp⟩
  · exact ⟨0, by norm_num, 1, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, 1, by norm_num, by simp⟩

private theorem contact_point {R S : Rectangle} (h : Touch R S) : ∃ q, q ∈ R.points ∧ q ∈ S.points := by
  rcases h with ⟨q, hR, hS⟩ | ⟨q, hq, -⟩
  · exact ⟨q, corner_point R hR, corner_point S hS⟩
  · exact ⟨q, hq.1, hq.2⟩

private noncomputable def turnTo (R : Rectangle) (p q : Plane) (i : Fin 2) : ℝ :=
  if coord R q i < coord R p i ∨ coord R p i = ‖side R i‖ then -1 else 1

private theorem turnTo_valid (R : Rectangle) (p q : Plane) (i : Fin 2) :
    turnTo R p q i = -1 ∨ turnTo R p q i = 1 := by
  unfold turnTo
  split_ifs <;> simp

private theorem turnTo_low (R : Rectangle) (p q : Plane) (hq : q ∈ R.points) (i : Fin 2)
    (low : coord R p i = 0) : turnTo R p q i = 1 := by
  simp [turnTo, low, (length_pos R i).ne, not_lt_of_ge (coords_on_rectangle R hq i).1]

private theorem turnTo_high (R : Rectangle) (p q : Plane) (i : Fin 2)
    (high : coord R p i = ‖side R i‖) : turnTo R p q i = -1 := by
  simp [turnTo, high]

private theorem turnTo_coeff_nonneg (R : Rectangle) (p q : Plane) (hq : q ∈ R.points)
    (i : Fin 2) : 0 ≤ turnTo R p q i * (coord R q i - coord R p i) := by
  unfold turnTo
  split_ifs with h
  · rcases h with h | h
    · linarith
    · linarith [(coords_on_rectangle R hq i).2]
  · have pos : coord R p i ≤ coord R q i := le_of_not_gt (fun hlt => h (Or.inl hlt))
    linarith

private theorem signed_difference (R : Rectangle) (p q : Plane) :
    q - p =
      (turnTo R p q 0 * (coord R q 0 - coord R p 0)) • (turnTo R p q 0 • axis R 0) +
      (turnTo R p q 1 * (coord R q 1 - coord R p 1)) • (turnTo R p q 1 • axis R 1) := by
  have cancel (i : Fin 2) :
      (turnTo R p q i * (coord R q i - coord R p i)) • (turnTo R p q i • axis R i) =
        (coord R q i - coord R p i) • axis R i := by
    rw [smul_smul]
    congr 1
    rcases turnTo_valid R p q i with h | h <;> rw [h] <;> ring
  rw [cancel 0, cancel 1]
  calc
    q - p = (q - R.origin) - (p - R.origin) := by abel
    _ = _ := by
      rw [← coord_decompose R q, ← coord_decompose R p]
      simp only [sub_smul]
      abel

private theorem exposure_of_contact (R : Rectangle) (p q n : Plane) (hq : q ∈ R.points)
    (unit : inner ℝ n n = 1) (positive : 0 < inner ℝ n (q - p)) :
    -1 < inner ℝ n (turnTo R p q 0 • axis R 0 + turnTo R p q 1 • axis R 1) := by
  let e (i : Fin 2) := turnTo R p q i • axis R i
  have ortho : Orthonormal ℝ e := signedOrthonormal R _ (turnTo_valid R p q)
  have somePositive : 0 < inner ℝ n (e 0) ∨ 0 < inner ℝ n (e 1) := by
    by_contra! h
    let c (i : Fin 2) := turnTo R p q i * (coord R q i - coord R p i)
    have eval : inner ℝ n (q - p) = c 0 * inner ℝ n (e 0) + c 1 * inner ℝ n (e 1) := by
      rw [signed_difference R p q]
      change inner ℝ n (c 0 • e 0 + c 1 • e 1) = _
      rw [inner_add_right, real_inner_smul_right n (e 0) (c 0),
        real_inner_smul_right n (e 1) (c 1)]
    rw [eval] at positive
    exact (not_lt_of_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (turnTo_coeff_nonneg R p q hq 0) h.1)
      (mul_nonpos_of_nonneg_of_nonpos (turnTo_coeff_nonneg R p q hq 1) h.2))) positive
  have normN : ‖n‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg n), ← real_inner_self_eq_norm_sq, unit, Real.sqrt_one]
  have bound (i : Fin 2) : -1 ≤ inner ℝ n (e i) := by
    apply neg_le_of_abs_le
    simpa [normN, ortho.norm_eq_one i] using abs_real_inner_le_norm n (e i)
  change -1 < inner ℝ n (e 0 + e 1)
  rw [inner_add_right]
  rcases somePositive with h | h
  · linarith [bound 1]
  · linarith [bound 0]

/-- A fifth rectangle outside a common point of four interior-disjoint
rectangles cannot touch all four. -/
theorem outside_fifth_excluded (R : Fin 4 → Rectangle) (S : Rectangle) (p : Plane)
    (packing : ∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points))
    (contains : ∀ i, p ∈ (R i).points) (outside : p ∉ S.points) :
    ∃ i, ¬ Touch S (R i) := by
  classical
  by_contra! touches
  choose q hqS hqR using fun i => contact_point (touches i)
  obtain ⟨n, normN, expose⟩ := outside_projection S outside
  let sign (i : Fin 4) := turnTo (R i) p (q i)
  let axes (i : Fin 4) (k : Fin 2) := sign i k • axis (R i) k
  let bisectors (i : Fin 4) := axes i 0 + axes i 1
  have orth (i : Fin 4) : Orthonormal ℝ (axes i) :=
    signedOrthonormal (R i) (sign i) (turnTo_valid (R i) p (q i))
  have size (i : Fin 4) : inner ℝ (bisectors i) (bisectors i) = 2 := bisector_norm (orth i)
  have exposed (i : Fin 4) : -1 < inner ℝ n (bisectors i) :=
    exposure_of_contact (R i) p (q i) n (hqR i) normN (expose (q i) (hqS i))
  have separated (i j : Fin 4) (neq : i ≠ j) : inner ℝ (bisectors i) (bisectors j) ≤ 0 := by
    by_contra! positive
    let w := bisectors i + bisectors j
    have direction_i (k : Fin 2) : 0 < inner ℝ (axes i k) w :=
      overlap_half (orth i) (size j) positive k
    have direction_j (k : Fin 2) : 0 < inner ℝ (axes j k) w := by
      have reverse : 0 < inner ℝ (bisectors j) (bisectors i) := by rwa [real_inner_comm]
      simpa only [w, add_comm (bisectors i) (bisectors j)] using
        overlap_half (orth j) (size i) reverse k
    have within (a : Fin 4) (direction : ∀ k, 0 < inner ℝ (axes a k) w) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • w ∈ interior (R a).points :=
      move_interior_signed (R a) (contains a) w (sign a)
        (turnTo_low (R a) p (q a) (hqR a)) (turnTo_high (R a) p (q a)) direction
    obtain ⟨t, hi, hj⟩ := ((within i direction_i).and (within j direction_j)).exists
    exact Set.disjoint_left.mp (packing i j neq) hi hj
  exact four_exposed_bisectors normN bisectors size separated exposed

end RectangleContactGeometry

open OMA.S_mo_408200 in
theorem OMA.solution : OMA.R_mo_408200_R1.H2 := by
  intro R p k packing four
  have outside : p ∉ (R k).points := by
    intro belongs
    refine RectangleContactGeometry.no_five_at_point R p packing fun j => ?_
    by_cases h : j = k
    · simpa only [h] using belongs
    · exact four j h
  obtain ⟨i, misses⟩ := RectangleContactGeometry.outside_fifth_excluded
    (R ∘ k.succAbove) (R k) p
    (fun i j h => packing _ _ (fun eq => h (Fin.succAbove_right_injective eq)))
    (fun i => four _ (Fin.succAbove_ne k i)) outside
  exact ⟨k.succAbove i, (Fin.succAbove_ne k i).symm, misses⟩
