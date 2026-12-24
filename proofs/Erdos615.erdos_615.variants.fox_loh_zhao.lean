import FormalConjectures.ErdosProblems.«615»
import Mathlib

/-!
A Bollobás–Erdős graph on two copies of an integer lattice shell. Coordinate
compression bounds the size of each independent set, and disjoint translates
of a thin slab bound the number of missing cross edges.
-/

open Finset Function Filter SimpleGraph MeasureTheory Metric
open scoped Classical ENNReal RealInnerProductSpace Pointwise
namespace Erdos615FLZ
noncomputable section

variable {d : ℕ}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Grid (d : ℕ) := Fin d → ℤ

private def pt : Grid d →+ Euc d where
  toFun x := WithLp.toLp 2 fun i => (x i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma pt_apply (x : Grid d) (i : Fin d) : (pt x) i = (x i : ℝ) := rfl

private lemma norm_le_dim {x : Euc d} (h : ∀ i, |x i| ≤ 1) : ‖x‖ ≤ d := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := sum_le_sum fun i _ => by
      simpa using sq_le_sq.mpr (show |x i| ≤ |(1 : ℝ)| by simpa using h i)
    _ ≤ _ := by simp; norm_cast; nlinarith

-- Center each coordinate fiber while preserving its cardinality and the diameter bound.
private def centered (k : ℕ) : Finset ℤ := Icc (-((k : ℤ) / 2)) (((k : ℤ) - 1) / 2)

private lemma centered_card (k : ℕ) : (centered k).card = k := by
  simp only [centered, Int.card_Icc]
  omega

private lemma centered_mono : Monotone centered := by
  intro a b h x
  simp only [centered, mem_Icc]
  omega

private def opposite (a : ℤ) := if a < 0 then -a - 1 else -a

private lemma opposite_mem {k : ℕ} {a : ℤ} (h : a ∈ centered k) : opposite a ∈ centered k := by
  simp only [centered, mem_Icc] at h ⊢
  unfold opposite
  split <;> omega

private lemma spread (s : Finset ℤ) (h : s.Nonempty) :
    (s.card : ℤ) ≤ s.max' h - s.min' h + 1 := by
  have hb : s ⊆ Icc (s.min' h) (s.max' h) := fun a ha =>
    mem_Icc.mpr ⟨min'_le _ _ ha, le_max' _ _ ha⟩
  have hc := card_le_card hb
  rw [Int.card_Icc] at hc
  have := min'_le s _ (max'_mem s h)
  omega

private lemma centered_gap {s t : Finset ℤ} {u v : ℤ}
    (hu : u ∈ centered s.card) (hv : v ∈ centered t.card) :
    ∃ a ∈ s, ∃ b ∈ t, |u - v| ≤ |a - b| := by
  have hs : s.Nonempty := card_pos.mp (by simpa [centered_card] using card_pos.mpr ⟨u, hu⟩)
  have ht : t.Nonempty := card_pos.mp (by simpa [centered_card] using card_pos.mpr ⟨v, hv⟩)
  by_cases hab : |u - v| ≤ |s.max' hs - t.min' ht|
  · exact ⟨_, max'_mem _ _, _, min'_mem _ _, hab⟩
  by_cases hba : |u - v| ≤ |s.min' hs - t.max' ht|
  · exact ⟨_, min'_mem _ _, _, max'_mem _ _, hba⟩
  exfalso
  have h1 := (le_abs_self (s.max' hs - t.min' ht)).trans_lt (lt_of_not_ge hab)
  have h2 := (neg_le_abs (s.min' hs - t.max' ht)).trans_lt (lt_of_not_ge hba)
  have h3 := spread s hs
  have h4 := spread t ht
  simp only [centered, mem_Icc] at hu hv
  rw [abs_eq_max_neg] at h1 h2
  rcases max_cases (u - v) (-(u - v)) with h | h <;> rw [h.1] at h1 h2 <;> omega

private def fiber (S : Finset (Grid d)) (i : Fin d) (x : Grid d) : Finset ℤ :=
  (S.filter fun y => update y i 0 = update x i 0).image fun y => y i

private lemma mem_fiber {S : Finset (Grid d)} {i : Fin d} {x : Grid d} {a : ℤ} :
    a ∈ fiber S i x ↔ update x i a ∈ S := by
  simp only [fiber, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    have h : y = update x i (y i) := by
      simpa using congrArg (fun z => update z i (y i)) he
    rwa [← h]
  · intro hx
    exact ⟨update x i a, ⟨hx, by simp⟩, by simp⟩

private lemma fiber_update (S : Finset (Grid d)) (i : Fin d) (x : Grid d) (a : ℤ) :
    fiber S i (update x i a) = fiber S i x := by simp [fiber]

private def compress (S : Finset (Grid d)) (i : Fin d) : Finset (Grid d) :=
  (S.image fun x => update x i 0).biUnion fun x =>
    (centered (fiber S i x).card).image (update x i)

private lemma mem_compress {S : Finset (Grid d)} {i : Fin d} {x : Grid d} :
    x ∈ compress S i ↔ x i ∈ centered (fiber S i x).card := by
  simp only [compress, mem_biUnion, mem_image]
  constructor
  · rintro ⟨_, _, a, ha, rfl⟩
    simpa [fiber_update] using ha
  · intro hx
    have hc : 0 < (fiber S i x).card := by
      simpa [centered_card] using card_pos.mpr ⟨x i, hx⟩
    obtain ⟨a, ha⟩ := card_pos.mp hc
    refine ⟨update x i 0, ⟨update x i a, mem_fiber.mp ha, by simp⟩, x i, ?_, by simp⟩
    simpa [fiber_update] using hx

private lemma compress_card (S : Finset (Grid d)) (i : Fin d) :
    (compress S i).card = S.card := by
  unfold compress
  rw [card_biUnion, card_eq_sum_card_image (fun x => update x i 0) S]
  · apply sum_congr rfl
    intro x hx
    have hx0 : update x i 0 = x := by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; simp
    rw [card_image_of_injective _ (update_injective x i), centered_card]
    unfold fiber
    rw [hx0, card_image_of_injOn]
    intro a ha b hb hab
    have he := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    funext j
    by_cases hj : j = i
    · simpa [hj] using hab
    · simpa [update_of_ne hj] using congrFun he j
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr ?_
    rintro w hw1 hw2
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw1
    obtain ⟨k, _, hk⟩ := mem_image.mp hw2
    exact hab (by simpa using (congrArg (fun z => update z i 0) hk).symm)

private lemma compress_diam {S : Finset (Grid d)} {D : ℝ} (i : Fin d)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖pt (x - y)‖ ^ 2 ≤ D) :
    ∀ x ∈ compress S i, ∀ y ∈ compress S i, ‖pt (x - y)‖ ^ 2 ≤ D := by
  intro x hx y hy
  obtain ⟨a, ha, b, hb, hab⟩ := centered_gap (mem_compress.mp hx) (mem_compress.mp hy)
  refine le_trans ?_ (h _ (mem_fiber.mp ha) _ (mem_fiber.mp hb))
  simp only [EuclideanSpace.real_norm_sq_eq, pt_apply, Pi.sub_apply]
  apply sum_le_sum
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [update_self, Int.cast_sub]
    have hr : |(x i : ℝ) - y i| ≤ |(a : ℝ) - b| := by exact_mod_cast hab
    exact (sq_le_sq).mpr hr
  · simp [update_of_ne hj]

private def Packed (S : Finset (Grid d)) (i : Fin d) : Prop :=
  ∀ x ∈ S, update x i (opposite (x i)) ∈ S

private lemma compress_packed (S : Finset (Grid d)) (i : Fin d) :
    Packed (compress S i) i := by
  intro x hx
  simpa [mem_compress, fiber_update] using opposite_mem (mem_compress.mp hx)

private lemma compress_keeps_packed {S : Finset (Grid d)} {i j : Fin d}
    (hij : i ≠ j) (h : Packed S i) : Packed (compress S j) i := by
  intro x hx
  rw [mem_compress] at hx ⊢
  simp only [update_of_ne hij.symm]
  apply centered_mono _ hx
  apply card_le_card
  intro a ha
  rw [mem_fiber] at ha ⊢
  simpa [update_comm hij, update_of_ne hij] using h _ ha

private lemma packed_exists (S : Finset (Grid d)) (D : ℝ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ‖pt (x - y)‖ ^ 2 ≤ D) :
    ∃ T : Finset (Grid d), T.card = S.card ∧
      (∀ x ∈ T, ∀ y ∈ T, ‖pt (x - y)‖ ^ 2 ≤ D) ∧ ∀ i, Packed T i := by
  suffices ∀ I : Finset (Fin d), ∃ T : Finset (Grid d), T.card = S.card ∧
      (∀ x ∈ T, ∀ y ∈ T, ‖pt (x - y)‖ ^ 2 ≤ D) ∧ ∀ i ∈ I, Packed T i by simpa using this univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨S, rfl, hS, by simp⟩
  | @insert j I hj ih =>
    obtain ⟨T, hc, hd, hp⟩ := ih
    refine ⟨compress T j, (compress_card _ _).trans hc, compress_diam j hd, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact compress_packed _ _
    · exact compress_keeps_packed (ne_of_mem_of_not_mem hi hj) (hp i hi)

private lemma all_opposite {T : Finset (Grid d)} (hp : ∀ i, Packed T i)
    {x : Grid d} (hx : x ∈ T) : (fun i => opposite (x i)) ∈ T := by
  suffices ∀ I : Finset (Fin d), (fun i => if i ∈ I then opposite (x i) else x i) ∈ T by
    simpa using this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa using hx
  | @insert j I hj ih =>
    convert hp j _ ih using 1
    ext i
    by_cases hi : i = j <;> simp [hi, hj, update_of_ne]

private lemma norm_double (x : Euc d) : ‖x + x‖ = 2 * ‖x‖ := by
  rw [← two_smul ℝ x, norm_smul]
  norm_num

private lemma packed_ball (S : Finset (Grid d)) {r : ℝ} (hr : 0 ≤ r)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ‖pt (x - y)‖ ^ 2 ≤ (2 * r) ^ 2) :
    ∃ T : Finset (Grid d), T.card = S.card ∧ ∀ x ∈ T, ‖pt x‖ ≤ r + d := by
  obtain ⟨T, hc, hd, hp⟩ := packed_exists S _ hS
  refine ⟨T, hc, fun x hx => ?_⟩
  let y : Grid d := fun i => opposite (x i)
  have hxy : ‖pt (x - y)‖ ≤ 2 * r := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hd _ hx _ (all_opposite hp hx))
  have hsum := norm_le_dim (x := pt (x + y)) fun i => by
    simp only [pt_apply, Pi.add_apply, Int.cast_add, y, opposite]
    split <;> push_cast <;> ring_nf <;> norm_num
  have ht := norm_add_le (pt (x - y)) (pt (x + y))
  rw [← map_add, show x - y + (x + y) = x + x by abel, map_add, norm_double] at ht
  linarith


-- Unit lattice cells compare counts with Euclidean volumes.
private def cell (x : Grid d) : Set (Euc d) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun i => Set.Ico (x i : ℝ) ((x i : ℝ) + 1))

private lemma mem_cell {x : Grid d} {y : Euc d} :
    y ∈ cell x ↔ ∀ i, (x i : ℝ) ≤ y i ∧ y i < (x i : ℝ) + 1 := by
  simp [cell, Set.mem_pi]

private lemma cell_measurable (x : Grid d) : MeasurableSet (cell x) :=
  (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp _).measurable

private lemma cell_volume (x : Grid d) : volume (cell x) = 1 := by
  rw [cell, (PiLp.volume_preserving_ofLp _).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi, Real.volume_Ico]

private lemma cell_disjoint : Pairwise (Disjoint on (cell (d := d))) := by
  intro x y hxy
  refine Set.disjoint_left.mpr fun z hx hy => hxy (funext fun i => ?_)
  obtain ⟨ha, hb⟩ := mem_cell.mp hx i
  obtain ⟨hc, hd⟩ := mem_cell.mp hy i
  have h1 : x i < y i + 1 := by exact_mod_cast ha.trans_lt hd
  have h2 : y i < x i + 1 := by exact_mod_cast hc.trans_lt hb
  omega

private def cells (S : Finset (Grid d)) : Set (Euc d) := ⋃ x ∈ S, cell x

private lemma cells_measurable (S : Finset (Grid d)) : MeasurableSet (cells S) :=
  S.measurableSet_biUnion fun x _ => cell_measurable x

private lemma cells_volume (S : Finset (Grid d)) : volume (cells S) = S.card := by
  rw [cells, measure_biUnion_finset (fun x _ y _ h => cell_disjoint h) (fun x _ => cell_measurable x)]
  simp [cell_volume]

private lemma cell_dist {x : Grid d} {y : Euc d} (h : y ∈ cell x) :
    ‖y - pt x‖ ≤ d := by
  apply norm_le_dim
  intro i
  obtain ⟨ha, hb⟩ := mem_cell.mp h i
  change |y i - (x i : ℝ)| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith

private def gridBox (d M : ℕ) : Finset (Grid d) :=
  Fintype.piFinset fun _ => Icc (-(M : ℤ)) M

private lemma mem_gridBox {M : ℕ} {x : Grid d} :
    x ∈ gridBox d M ↔ ∀ i, |(x i : ℝ)| ≤ M := by
  simp only [gridBox, Fintype.mem_piFinset, mem_Icc, abs_le]
  exact forall_congr' fun i => by norm_cast

private lemma gridBox_card {M : ℕ} : (gridBox d M).card = (2 * M + 1) ^ d := by
  rw [gridBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

private lemma norm_mem_gridBox {M : ℕ} {x : Grid d} (h : ‖pt x‖ ≤ (M : ℝ)) :
    x ∈ gridBox d M :=
  mem_gridBox.mpr fun i => (show ‖(pt x) i‖ ≤ ‖pt x‖ from PiLp.norm_apply_le _ _).trans h

private def ballVol (d : ℕ) (r : ℝ) : ℝ :=
  (volume : Measure (Euc d)).real (closedBall 0 r)

private lemma ballVol_pos (d : ℕ) {r : ℝ} (hr : 0 < r) : 0 < ballVol d r :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne

private lemma ballVol_mono (d : ℕ) : Monotone (ballVol d) :=
  fun _ _ h => measureReal_mono (closedBall_subset_closedBall h) measure_closedBall_lt_top.ne

private lemma ballVol_scale (d : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ballVol d (a * r) = a ^ d * ballVol d r := by
  simp [ballVol, measureReal_def, Measure.addHaar_closedBall_mul volume (0 : Euc d) ha hr,
    ENNReal.toReal_ofReal (pow_nonneg ha d)]

private lemma card_le_ballVol {S : Finset (Grid d)} {r : ℝ}
    (hS : ∀ x ∈ S, ‖pt x‖ ≤ r) : (S.card : ℝ) ≤ ballVol d (r + d) := by
  have hs : cells S ⊆ closedBall 0 (r + d) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_insert' y (pt x), hS x hx, cell_dist hxy]
  simpa [ballVol, measureReal_def, cells_volume] using
    (measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne)

private def gridBall (d M : ℕ) : Finset (Grid d) :=
  (gridBox d M).filter fun x => ‖pt x‖ ≤ (M : ℝ)

private lemma ballVol_le_gridBall (d M : ℕ) :
    ballVol d ((M : ℝ) - d) ≤ ((gridBall d M).card : ℝ) := by
  have hs : closedBall 0 ((M : ℝ) - d) ⊆ cells (gridBall d M) := by
    intro y hy
    let x : Grid d := fun i => ⌊y i⌋
    have hx : y ∈ cell x := mem_cell.mpr fun i => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hyb := mem_closedBall_zero_iff.mp hy
    have hb : ‖pt x‖ ≤ (M : ℝ) := by
      linarith [norm_le_insert' (pt x) y, norm_sub_rev (pt x) y, cell_dist hx]
    exact Set.mem_iUnion₂.mpr ⟨x, mem_filter.mpr ⟨norm_mem_gridBox hb, hb⟩, hx⟩
  simpa [ballVol, measureReal_def, cells_volume] using (measureReal_mono (μ := volume) hs
    (by simp [cells_volume]))

private def shell (d M : ℕ) :=
  (gridBall d M).filter fun x => (M : ℝ) / 2 ≤ ‖pt x‖

private lemma mem_shell {M : ℕ} {x : Grid d} :
    x ∈ shell d M ↔ (M : ℝ) / 2 ≤ ‖pt x‖ ∧ ‖pt x‖ ≤ (M : ℝ) := by
  simp only [shell, gridBall, mem_filter]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨norm_mem_gridBox h.2, h.2⟩, h.1⟩⟩

private lemma shell_lower {M : ℕ} (hd : 1 ≤ d) (hM : (7 * d : ℝ) ≤ (M : ℝ)) :
    ballVol d ((M : ℝ) - d) ≤ 4 * ((shell d M).card : ℝ) := by
  let B := (gridBall d M).filter fun x => ¬ (M : ℝ) / 2 ≤ ‖pt x‖
  have hb : (B.card : ℝ) ≤ (3 / 4) * ballVol d ((M : ℝ) - d) := by
    have h₀ : 0 ≤ (M : ℝ) - d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      (B.card : ℝ) ≤ ballVol d ((M : ℝ) / 2 + d) := card_le_ballVol fun x hx =>
        le_of_not_ge (mem_filter.mp hx).2
      _ ≤ ballVol d ((3 / 4) * ((M : ℝ) - d)) := ballVol_mono d (by linarith)
      _ ≤ _ := by
        rw [ballVol_scale d (by norm_num) h₀]
        exact mul_le_mul_of_nonneg_right
          (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
          ENNReal.toReal_nonneg
  have hc : ((shell d M).card : ℝ) + B.card = ((gridBall d M).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := gridBall d M)
      (p := fun x => (M : ℝ) / 2 ≤ ‖pt x‖)
  linarith [ballVol_le_gridBall d M]

private lemma power_exp {a : ℝ} (ha : -1 ≤ a) (d : ℕ) :
    (1 + a) ^ d ≤ Real.exp (a * d) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) d

private lemma cells_in_slab {M : ℕ} {x : Grid d} {e : ℝ}
    (hx : x ∈ shell d M) (he : (M : ℝ) * d ≤ e)
    {y : Euc d} (hy : y ∈ cells ((shell d M).filter fun z => |⟪pt x, pt z⟫| ≤ e)) :
    ‖y‖ ≤ (M : ℝ) + d ∧ |⟪pt x, y⟫| ≤ 2 * e := by
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨hz, hb⟩ := mem_filter.mp hz
  have hn := (mem_shell.mp hz).2
  have hyb := cell_dist hyz
  refine ⟨by linarith [norm_le_insert' y (pt z)], ?_⟩
  have hd := (abs_real_inner_le_norm (pt x) (y - pt z)).trans
    (mul_le_mul (mem_shell.mp hx).2 hyb (norm_nonneg _) (Nat.cast_nonneg _))
  rw [inner_sub_right] at hd
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hd).1, (abs_le.mp hb).1],
    by linarith [(abs_le.mp hd).2, (abs_le.mp hb).2]⟩)

-- Translates of the central slab fit into a slightly enlarged ball.
set_option maxHeartbeats 600000 in
private lemma slab_card {M k : ℕ} (hd : (4 : ℝ) ≤ d) (hM : (d : ℝ) ^ 2 ≤ M)
    {x : Grid d} (hx : x ∈ shell d M) {e : ℝ} (he : (M : ℝ) * d ≤ e)
    (hk : 5 * e * k * √(d : ℝ) ≤ ‖pt x‖ ^ 2) (ht : 4 * e * √(d : ℝ) ≤ (M : ℝ) ^ 2) :
    (k : ℝ) * ((shell d M).filter fun z => |⟪pt x, pt z⟫| ≤ e).card ≤
      Real.exp 4 * ballVol d ((M : ℝ) - d) := by
  let R : ℝ := M
  let q := √(d : ℝ)
  have hd0 : (0 : ℝ) < d := by linarith
  have hq : 0 < q := Real.sqrt_pos.mpr hd0
  have hq2 : q ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
  have hR : 0 < R := by dsimp [R]; nlinarith
  have he0 : 0 < e := (mul_pos hR hd0).trans_le he
  have hu := mem_shell.mp hx
  let u := pt x
  have hu0 : 0 < ‖u‖ := by dsimp [u]; linarith [hu.1]
  let S := (shell d M).filter fun z => |⟪u, pt z⟫| ≤ e
  let a (j : Fin k) : ℝ := 5 * e * (j.val : ℝ) / ‖u‖ ^ 2
  have ha0 (j) : 0 ≤ a j := by dsimp [a]; positivity
  have ha (j) : a j ≤ 1 / q := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) hq]
    have h : (j.val : ℝ) ≤ k := by exact_mod_cast j.isLt.le
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 5 * e * q by positivity)
    have hh' : 5 * e * k * q ≤ ‖u‖ ^ 2 := hk
    nlinarith only [hh, hh']
  have ha_mul (j) : a j * ‖u‖ ^ 2 = 5 * e * j.val :=
    div_mul_cancel₀ _ (pow_ne_zero _ hu0.ne')
  let C (j : Fin k) : Set (Euc d) := (fun y => -(a j • u) + y) ⁻¹' cells S
  have hC (j) : MeasurableSet (C j) := (cells_measurable S).preimage (by fun_prop)
  have hcv (j) : volume (C j) = S.card := by
    dsimp [C]
    rw [measure_preimage_add, cells_volume]
  have hc_inner (j) {y : Euc d} (hy : y ∈ C j) :
      |⟪u, y⟫ - 5 * e * j.val| ≤ 2 * e := by
    have hb := (cells_in_slab hx he hy).2
    rwa [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ha_mul, neg_add_eq_sub] at hb
  have hdis' (j l : Fin k) (hlt : j < l) : Disjoint (C j) (C l) := by
    refine Set.disjoint_left.mpr fun y hyj hyl => ?_
    have hcast : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hlt
    nlinarith only [(abs_le.mp (hc_inner j hyj)).2, (abs_le.mp (hc_inner l hyl)).1,
      mul_le_mul_of_nonneg_left hcast he0.le, he0]
  have hdis : Pairwise (Disjoint on C) :=
    fun j l h => (lt_or_gt_of_ne h).elim (hdis' j l) (fun h => (hdis' l j h).symm)
  let b := R / (d : ℝ)
  have hb : 0 ≤ b := by positivity
  have hdb : (d : ℝ) ≤ b := (le_div_iff₀ hd0).mpr (by simpa [sq, R] using hM)
  have hRqsq : (R / q) ^ 2 = R * b := by rw [div_pow, hq2]; dsimp [b]; ring
  have hbound (j) : C j ⊆ closedBall 0 (R + d + b) := by
    intro z hz
    let y := -(a j • u) + z
    have hzy : z = y + a j • u := by dsimp [y]; abel
    have hy : y ∈ cells S := hz
    obtain ⟨hyn, hyi⟩ := cells_in_slab hx he hy
    have hy2 : ‖y‖ ^ 2 ≤ (R + d) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hyn
    have hun : ‖u‖ ≤ R := hu.2
    have hv : ‖a j • u‖ ≤ R / q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 j), div_eq_inv_mul]
      exact mul_le_mul (by simpa [one_div] using ha j) hun (norm_nonneg _) (by positivity)
    have hv2 : ‖a j • u‖ ^ 2 ≤ R * b := by
      rw [← hRqsq]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv
    have hi : 2 * ⟪y, a j • u⟫ ≤ R * b := by
      rw [real_inner_smul_right, real_inner_comm u y]
      calc
        _ ≤ 2 * (a j * (2 * e)) := by gcongr; exact (abs_le.mp hyi).2
        _ ≤ 2 * (1 / q * (2 * e)) := by gcongr; exact ha j
        _ ≤ _ := by
          rw [← hRqsq, div_pow]
          apply (le_div_iff₀ (sq_pos_of_pos hq)).2
          calc
            2 * (1 / q * (2 * e)) * q ^ 2 = 4 * e * q := by field_simp; ring
            _ ≤ _ := ht
    rw [mem_closedBall_zero_iff, hzy]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real]
    nlinarith only [hy2, hv2, hi, sq_nonneg b, mul_nonneg hd0.le hb]
  have hvol := measure_mono (μ := volume) (Set.iUnion_subset hbound)
  rw [measure_iUnion hdis hC, tsum_fintype] at hvol
  simp only [hcv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvol
  have hreal := ENNReal.toReal_mono measure_closedBall_lt_top.ne hvol
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hRad : R + d + b ≤ (1 + 4 / (d : ℝ)) * (R - d) := by
    have hh : (1 + 4 / (d : ℝ)) * (R - d) = R - d + 4 * b - 4 := by
      dsimp [b]; field_simp; ring
    linarith
  have hr : 0 ≤ R - d := by
    dsimp [R]
    nlinarith [sq_nonneg ((d : ℝ) - 2)]
  have hpow : (1 + 4 / (d : ℝ)) ^ d ≤ Real.exp 4 := by
    convert power_exp (d := d) (a := 4 / (d : ℝ)) (by linarith [show 0 ≤ 4 / (d : ℝ) by positivity])
    field_simp
  exact hreal.trans ((ballVol_mono d hRad).trans (by
    rw [ballVol_scale d (by positivity) hr]
    exact mul_le_mul_of_nonneg_right hpow ENNReal.toReal_nonneg))

private def Separated (e : ℝ) (S : Finset (Grid d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, 4 * e < ‖pt (x + y)‖ ^ 2

-- The parallelogram law turns antipodal separation into a diameter bound.
private lemma shell_independent {M : ℕ} {t : ℝ} (hd : 1 ≤ d)
    (hM : (7 * d : ℝ) ≤ M) (ht : 0 < t) (ht1 : t ≤ 1) (hsize : (12 * d : ℝ) ≤ t * M)
    {S : Finset (Grid d)} (hS : S ⊆ shell d M)
    (hsep : Separated (t * (M : ℝ) ^ 2) S) :
    (S.card : ℝ) ≤ 4 * Real.exp (-(t * d / 4)) * (shell d M).card := by
  let R : ℝ := M
  let r := √(R ^ 2 - t * R ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hr2 : r ^ 2 = R ^ 2 - t * R ^ 2 :=
    Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg R)])
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖pt (x - y)‖ ^ 2 ≤ (2 * r) ^ 2 := by
    intro x hx y hy
    have hn (a) (ha : a ∈ S) : ‖pt a‖ ^ 2 ≤ R ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hR).mpr (mem_shell.mp (hS ha)).2
    have hp := parallelogram_law_with_norm ℝ (pt x) (pt y)
    have hs := hsep x hx y hy
    simp only [map_add, map_sub] at hs ⊢
    nlinarith only [hp, hs, hn x hx, hn y hy, hr2]
  obtain ⟨T, hc, hT⟩ := packed_ball S hr hdiam
  have hr' : r ≤ (1 - t / 2) * R := by
    apply (sq_le_sq₀ hr (mul_nonneg (by linarith) hR)).mp
    nlinarith only [hr2, sq_nonneg (t * R)]
  have hrad : r + d + d ≤ (1 - t / 4) * (R - d) := by
    nlinarith only [hr', hsize, mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) d)]
  have hp := power_exp (a := -t / 4) (by linarith) d
  have hpow : (1 - t / 4) ^ d ≤ Real.exp (-(t * d / 4)) := by
    convert hp using 2 <;> ring
  rw [← hc]
  calc
    (T.card : ℝ) ≤ ballVol d (r + d + d) := card_le_ballVol hT
    _ ≤ ballVol d ((1 - t / 4) * (R - d)) := ballVol_mono d hrad
    _ ≤ _ := by
      rw [ballVol_scale d (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d])]
      have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ ballVol d (R - d) from ENNReal.toReal_nonneg)
      have hsp := mul_le_mul_of_nonneg_left (shell_lower hd hM) (Real.exp_pos (-(t * d / 4))).le
      linarith only [hh, hsp]

private lemma cross_count (A : Finset (Grid d)) (x : Grid d) {e η : ℝ}
    (he : 0 ≤ e) (hneg : ∀ y ∈ A, -y ∈ A)
    (hm : ((A.filter fun y => |⟪pt x, pt y⟫| ≤ e).card : ℝ) ≤ η * A.card) :
    (1 / 2 - η / 2) * A.card ≤ ((A.filter fun y => e < ⟪pt x, pt y⟫).card : ℝ) := by
  let P := A.filter fun y => e < ⟪pt x, pt y⟫
  let N := A.filter fun y => ⟪pt x, pt y⟫ < -e
  let B := A.filter fun y => |⟪pt x, pt y⟫| ≤ e
  have hpn : P.card = N.card := by
    apply card_bij (fun y _ => -y)
    · intro y hy
      obtain ⟨hy, hp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hneg y hy, by simpa [map_neg, inner_neg_right] using neg_lt_neg hp⟩
    · exact fun _ _ _ _ h => neg_injective h
    · intro y hy
      obtain ⟨hy, hn⟩ := mem_filter.mp hy
      exact ⟨-y, mem_filter.mpr ⟨hneg y hy, by simpa [map_neg, inner_neg_right] using neg_lt_neg hn⟩,
        neg_neg y⟩
  have hdis : Disjoint N B := by
    apply Finset.disjoint_left.mpr
    intro y hn hb
    exact (not_lt_of_ge (abs_le.mp (mem_filter.mp hb).2).1) (mem_filter.mp hn).2
  have hpart : A.filter (fun y => ¬ e < ⟪pt x, pt y⟫) = N ∪ B := by
    ext y
    simp only [N, B, mem_filter, mem_union, not_lt, abs_le]
    constructor
    · rintro ⟨hy, hp⟩
      rcases lt_or_ge ⟪pt x, pt y⟫ (-e) with hn | hn
      · exact Or.inl ⟨hy, hn⟩
      · exact Or.inr ⟨hy, hn, hp⟩
    · rintro (⟨hy, hn⟩ | ⟨hy, _, hp⟩)
      · exact ⟨hy, by linarith⟩
      · exact ⟨hy, hp⟩
  have hc := card_filter_add_card_filter_not (s := A) (fun y => e < ⟪pt x, pt y⟫)
  rw [hpart, card_union_of_disjoint hdis] at hc
  change P.card + (N.card + B.card) = A.card at hc
  rw [← hpn] at hc
  have hc' : (P.card : ℝ) + (P.card + (B.card : ℝ)) = A.card := by exact_mod_cast hc
  change (B.card : ℝ) ≤ η * A.card at hm
  change _ ≤ (P.card : ℝ)
  linarith only [hc', hm]

private lemma close_sum {a : Euc d} {e : ℝ} (he : 0 ≤ e)
    (ha : ‖a‖ ^ 2 ≤ 4 * e) : ‖a‖ ≤ 2 * √e := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [ha, Real.sq_sqrt he]

private lemma triangle_bound {a b c : Euc d} {e : ℝ} (he : 0 ≤ e)
    (hab : ‖a + b‖ ^ 2 ≤ 4 * e) (hbc : ‖b + c‖ ^ 2 ≤ 4 * e)
    (hca : ‖c + a‖ ^ 2 ≤ 4 * e) : ‖a‖ ^ 2 ≤ 9 * e := by
  have h := norm_sub_le ((a + b) + (c + a)) (b + c)
  rw [show (a + b) + (c + a) - (b + c) = a + a by abel, norm_double] at h
  have h' : ‖a‖ ≤ 3 * √e := by
    linarith only [h, norm_add_le (a + b) (c + a), close_sum he hab, close_sum he hbc, close_sum he hca]
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h'
  nlinarith only [hs, Real.sq_sqrt he]

private lemma cross_impossible {a b c v : Euc d} {e : ℝ} (he : 0 ≤ e)
    (hab : ‖a + b‖ ^ 2 ≤ 4 * e) (hcv : ‖c + v‖ ^ 2 ≤ 4 * e)
    (hac : e < ⟪a, c⟫) (hav : e < ⟪a, v⟫) (hbc : e < ⟪b, c⟫) (hbv : e < ⟪b, v⟫) :
    False := by
  have h := (real_inner_le_norm (a + b) (c + v)).trans
    (mul_le_mul (close_sum he hab) (close_sum he hcv) (norm_nonneg _) (by positivity))
  simp only [inner_add_left, inner_add_right] at h
  nlinarith only [h, hac, hav, hbc, hbv, Real.sq_sqrt he]

-- Put edges between almost antipodal points on each side and between aligned points across sides.
private def beGraph (A : Finset (Grid d)) (e : ℝ)
    (hA : ∀ x ∈ A, 9 * e < ‖pt x‖ ^ 2) : SimpleGraph (Bool × A) where
  Adj u v := if u.1 = v.1 then ‖pt u.2.val + pt v.2.val‖ ^ 2 ≤ 4 * e
    else e < ⟪pt u.2.val, pt v.2.val⟫
  symm := ⟨by
    intro u v
    simp only [eq_comm (a := v.1) (b := u.1), add_comm (pt v.2.val) (pt u.2.val),
      real_inner_comm (pt v.2.val) (pt u.2.val), imp_self]⟩
  loopless := ⟨by
    intro u h
    simp only [if_true, norm_double] at h
    nlinarith only [h, hA _ u.2.2, sq_nonneg ‖pt u.2.val‖]⟩

set_option maxHeartbeats 600000 in
private lemma beGraph_comap_free {A : Finset (Grid d)} {e : ℝ} (he : 0 ≤ e)
    (hA : ∀ x ∈ A, 9 * e < ‖pt x‖ ^ 2) {V : Type*} (f : V → Bool × A) :
    ((beGraph A e hA).comap f).CliqueFree 4 := by
  let G := beGraph A e hA
  have tri {a b c : Bool × A} (h₁ : a.1 = b.1) (h₂ : a.1 = c.1)
      (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
    simp [G, beGraph, ← h₁, ← h₂] at hab hbc hca
    exact (hA _ a.2.2).not_ge (triangle_bound he hab hbc hca)
  have quad {a b c v : Bool × A} (h₁ : a.1 = b.1) (h₂ : c.1 = v.1) (h₃ : a.1 ≠ c.1)
      (hab : G.Adj a b) (hcv : G.Adj c v) (hac : G.Adj a c) (hav : G.Adj a v)
      (hbc : G.Adj b c) (hbv : G.Adj b v) : False := by
    simp only [G, beGraph, ← h₁, ← h₂, if_true, if_neg h₃] at hab hcv hac hav hbc hbv
    exact cross_impossible he hab hcv hac hav hbc hbv
  intro s hs
  obtain ⟨u, w, z, t, hnuw, hnuz, hnut, hnwz, hnwt, hnzt, rfl⟩ := card_eq_four.mp hs.card_eq
  have edge {x y : V} (hx : x ∈ ({u, w, z, t} : Finset V))
      (hy : y ∈ ({u, w, z, t} : Finset V)) (hne : x ≠ y) : G.Adj (f x) (f y) :=
    hs.isClique hx hy hne
  have hab := edge (by simp) (by simp) hnuw
  have hac := edge (by simp) (by simp) hnuz
  have hav := edge (by simp) (by simp) hnut
  have hbc := edge (by simp) (by simp) hnwz
  have hbv := edge (by simp) (by simp) hnwt
  have hcv := edge (by simp) (by simp) hnzt
  have split (a b c v : Bool) :
      (a = b ∧ a = c) ∨ (a = b ∧ a = v) ∨ (a = c ∧ a = v) ∨ (b = c ∧ b = v) ∨
      (a = b ∧ c = v ∧ a ≠ c) ∨ (a = c ∧ b = v ∧ a ≠ b) ∨ (a = v ∧ b = c ∧ a ≠ b) := by
    cases a <;> cases b <;> cases c <;> cases v <;> decide
  rcases split (f u).1 (f w).1 (f z).1 (f t).1 with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact tri h₁ h₂ hab hbc hac.symm
  · exact tri h₁ h₂ hab hbv hav.symm
  · exact tri h₁ h₂ hac hcv hav.symm
  · exact tri h₁ h₂ hbc hcv hbv.symm
  · exact quad h₁ h₂ h₃ hab hcv hac hav hbc hbv
  · exact quad h₁ h₂ h₃ hac hbv hab hav hbc.symm hcv
  · exact quad h₁ h₂ h₃ hav hbc hab hac hbv.symm hcv.symm

private lemma be_indep {A : Finset (Grid d)} {e δ : ℝ}
    (hA : ∀ x ∈ A, 9 * e < ‖pt x‖ ^ 2)
    (hsmall : ∀ S ⊆ A, Separated e S →
      (S.card : ℝ) ≤ δ * A.card)
    {I : Finset (Bool × A)} (hI : (beGraph A e hA).IsIndepSet I) :
    (I.card : ℝ) ≤ 2 * δ * A.card := by
  let label : Bool × A → Grid d := fun v => v.2.val
  have side (b : Bool) : (((I.filter fun v => v.1 = b).card) : ℝ) ≤ δ * A.card := by
    let J := I.filter fun v => v.1 = b
    have hcard : (J.image label).card = J.card := by
      apply card_image_of_injOn
      intro u hu v hv huv
      exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) (Subtype.ext huv)
    rw [← hcard]
    apply hsmall _ (by rintro _ hx; obtain ⟨v, _, rfl⟩ := mem_image.mp hx; exact v.2.2)
    rintro _ hx _ hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    by_cases h : u = v
    · subst v
      simp only [label, map_add, norm_double]
      nlinarith only [hA _ u.2.2, sq_nonneg ‖pt u.2.val‖]
    · have h' := hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 h
      have hside := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      simpa [beGraph, hside, label, map_add, not_le] using h'
  have hp : ((I.filter fun v => v.1 = false).card : ℝ) +
      ((I.filter fun v => v.1 = true).card : ℝ) = I.card := by
    exact mod_cast (by simpa using card_filter_add_card_filter_not (s := I) (fun v => v.1 = false))
  linarith only [side false, side true, hp]

private lemma map_indep_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).indepNum ≤ G.indepNum + (Fintype.card W - Fintype.card V) := by
  obtain ⟨s, hs⟩ := (G.map f).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  let I := s.preimage f f.injective.injOn
  have hI : G.IsIndepSet I := by
    intro u hu v hv huv hadj
    exact hs.isIndepSet (mem_preimage.mp hu) (mem_preimage.mp hv) (f.injective.ne huv)
      (map_adj_apply.mpr hadj)
  have hsplit := card_filter_add_card_filter_not (s := s) (fun v => v ∈ Set.range f)
  rw [← card_preimage s f f.injective.injOn] at hsplit
  change I.card + _ = _ at hsplit
  have hsub : s.filter (fun v => v ∉ Set.range f) ⊆ (univ.map f)ᶜ := by
    intro w hw
    simpa [Finset.mem_compl, Finset.mem_map, Set.mem_range] using (mem_filter.mp hw).2
  have hcard := card_le_card hsub
  rw [card_compl, card_map, card_univ] at hcard
  have := hI.card_le_indepNum
  omega

set_option maxHeartbeats 700000 in
private lemma build_graph (A : Finset (Grid d)) {e η δ : ℝ}
    (he : 0 ≤ e) (hA : ∀ x ∈ A, 9 * e < ‖pt x‖ ^ 2)
    (hsmall : ∀ S ⊆ A, Separated e S →
      (S.card : ℝ) ≤ δ * A.card)
    (hdeg : ∀ x ∈ A, (1 / 2 - η) * A.card ≤ ((A.filter fun y => e < ⟪pt x, pt y⟫).card : ℝ))
    (n q : ℕ) (hq : 2 * (A.card * q) ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ 2 * δ * ((A.card * q : ℕ) : ℝ) + ((n : ℝ) - 2 * (A.card * q : ℕ)) ∧
      (1 / 2 - η) * ((A.card * q : ℕ) : ℝ) ^ 2 ≤ G.edgeFinset.card := by
  let V := Bool × (A × Fin q)
  let g : V → Bool × A := fun v => (v.1, v.2.1)
  let B := beGraph A e hA
  let G := B.comap g
  have hV : Fintype.card V = 2 * (A.card * q) := by simp [V]
  let f : V ↪ Fin n := (Fintype.equivFinOfCardEq hV).toEmbedding.trans (Fin.castLEEmb hq)
  have hfree : G.CliqueFree 4 := beGraph_comap_free he hA g
  refine ⟨G.map f, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, _⟩ := (isNClique_map_iff (by decide : 1 < 4)).mp hs
    exact hfree t ht
  · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
    have hi : B.IsIndepSet (I.image g) := by
      rintro _ hu _ hv huv
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hu
      obtain ⟨v, hv', rfl⟩ := mem_image.mp hv
      exact hI.isIndepSet hu' hv' (ne_of_apply_ne g huv)
    have hc : I.card ≤ q * (I.image g).card := by
      apply card_le_mul_card_image
      intro u _
      have : (I.filter fun v => g v = u).card ≤ (univ : Finset (Fin q)).card := by
        apply card_le_card_of_injOn (fun v : V => v.2.2) (fun _ _ => mem_univ _)
        intro a ha b hb hab
        have h := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        exact Prod.ext (congrArg (Prod.fst : Bool × A → Bool) h)
          (Prod.ext (congrArg (Prod.snd : Bool × A → A) h) hab)
      simpa using this
    have hcast : (I.card : ℝ) ≤ (q : ℝ) * (I.image g).card := by exact_mod_cast hc
    have hp := map_indep_le G f
    rw [hV, Fintype.card_fin, ← hI.card_eq] at hp
    have hp' : ((G.map f).indepNum : ℝ) ≤ (I.card : ℝ) + ((n : ℝ) - 2 * (A.card * q : ℕ)) := by
      exact_mod_cast hp
    have hb := mul_le_mul_of_nonneg_left (be_indep hA hsmall hi) (Nat.cast_nonneg (α := ℝ) q)
    push_cast at hp' ⊢
    nlinarith only [hcast, hp', hb]
  · have hmap : (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
      rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
    simp only [edgeFinset, ← Set.ncard_eq_toFinset_card', hmap]
    let m : ℝ := (A.card : ℝ) * q
    have hb (u : V) : (1 / 2 - η) * m ≤ (G.degree u : ℝ) := by
      let P := A.filter fun y => e < ⟪pt u.2.1.val, pt y⟫
      let vmap : P × Fin q → V := fun v => (!u.1, (⟨v.1, (mem_filter.mp v.1.2).1⟩, v.2))
      have hc' : P.card * q ≤ G.degree u := by
        rw [← card_neighborSet_eq_degree]
        let emb (v : P × Fin q) : G.neighborSet u := ⟨vmap v, by
          have hv := (mem_filter.mp v.1.2).2
          change B.Adj (g u) (g (vmap v))
          simpa [g, vmap, B, beGraph] using hv⟩
        have hinj : Injective emb := by
          intro a b h
          have h' : vmap a = vmap b := congrArg Subtype.val h
          exact Prod.ext (Subtype.ext (congrArg (fun v : V => v.2.1.val) h'))
            (congrArg (fun v : V => v.2.2) h')
        simpa using Fintype.card_le_of_injective emb hinj
      have hr : (P.card : ℝ) * q ≤ G.degree u := by exact_mod_cast hc'
      dsimp [m]
      nlinarith only [hr, mul_le_mul_of_nonneg_right (hdeg _ u.2.1.2) (Nat.cast_nonneg (α := ℝ) q)]
    have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ => hb u)
    have hE : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast (by simpa only [edgeFinset, ← Set.ncard_eq_toFinset_card'] using
        G.sum_degrees_eq_twice_card_edges : ∑ u : V, G.degree u = 2 * G.edgeSet.ncard)
    simp only [sum_const, card_univ, nsmul_eq_mul, hV, Nat.cast_mul, Nat.cast_ofNat] at hsum
    change (2 * m) * ((1 / 2 - η) * m) ≤ _ at hsum
    push_cast
    change (1 / 2 - η) * m ^ 2 ≤ _
    nlinarith only [hE, hsum]

private lemma shell_size {L : ℝ} (hL : 3 ≤ L) (hLL : 1 ≤ Real.log L)
    (hd : (d : ℝ) ≤ (L / Real.log L) / 20) :
    ((shell d (d ^ 3)).card : ℝ) ≤ Real.exp (L / 3) := by
  have hb : (d : ℝ) ≤ L := hd.trans ((div_le_self (by positivity) (by norm_num)).trans
    (div_le_self (by linarith) hLL))
  have hcard : (shell d (d ^ 3)).card ≤ (2 * d ^ 3 + 1) ^ d := by
    rw [← gridBox_card]
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
  have hL4 := mul_le_mul_of_nonneg_right hL (show 0 ≤ L ^ 3 by positivity)
  have hbase : 2 * (d : ℝ) ^ 3 + 1 ≤ L ^ 4 := by
    nlinarith only [hL3, hL4, pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) hb 3]
  calc
    _ ≤ (2 * (d : ℝ) ^ 3 + 1) ^ d := by exact_mod_cast hcard
    _ ≤ (L ^ 4) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = Real.exp (4 * d * Real.log L) := by
      rw [← Real.exp_log (by linarith : 0 < L), ← pow_mul, ← Real.exp_nat_mul, Real.log_exp]
      push_cast
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).mp hd
      have hh := (le_div_iff₀ (by linarith : 0 < Real.log L)).mp h
      linarith only [hh, hL]

end
end Erdos615FLZ

open Erdos615FLZ in
set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @Erdos615.erdos_615.variants.fox_loh_zhao := by
  intro f _ hfo ε hε
  let ρ : ℝ := min ε (1 / 4)
  have hρ : 0 < ρ := lt_min hε (by norm_num)
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.exp 4 / ρ)
  have hk0 : (0 : ℝ) < k := (by positivity : 0 < 2 * Real.exp 4 / ρ).trans hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.cast_pos.mp hk0)
  let c : ℝ := 1 / (400 * (k : ℝ))
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let D : ℝ := max (1600 * (k : ℝ)) ((2 * Real.log 8 / c) ^ 2)
  have hD : (1 : ℝ) ≤ D := (by linarith : (1 : ℝ) ≤ 1600 * k).trans (le_max_left _ _)
  let L (n : ℕ) := Real.log (n : ℝ)
  let LL (n : ℕ) := Real.log (L n)
  let X (n : ℕ) := Real.exp (L n / 3)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hL
  have hX : Tendsto X atTop atTop := Real.tendsto_exp_atTop.comp (hL.atTop_div_const (by norm_num))
  have hUev : ∀ᶠ n in atTop, 40 * D ≤ L n / LL n := by
    have hD0 : 0 < 40 * D := by linarith
    filter_upwards [hL.eventually (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hD0)),
      hL.eventually (eventually_ge_atTop 1), hLL.eventually (eventually_ge_atTop 1)] with n h h₁ h₂
    change ‖LL n‖ ≤ _ at h
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h₁),
      abs_of_nonneg (zero_le_one.trans h₂)] at h
    rw [le_div_iff₀ (by linarith : 0 < LL n)]
    have hh := (le_div_iff₀ hD0).mp (by simpa [div_eq_mul_inv, mul_comm] using h :
      LL n ≤ L n / (40 * D))
    linarith only [hh]
  have hfEv := Metric.tendsto_nhds.mp hfo (c / 16) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hL.eventually (eventually_ge_atTop 3),
    hLL.eventually (eventually_ge_atTop 1), hX.eventually (eventually_ge_atTop (max 4 (1 / ρ))),
    hUev, hfEv] with n hn hnL hnLL hnX hU hfo'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 < L n := by linarith
  have hLL0 : 0 < LL n := by linarith
  let U := L n / LL n
  have hU0 : 0 < U := div_pos hL0 hLL0
  change 40 * D ≤ U at hU
  let d := ⌊U / 20⌋₊
  have hdi : (d : ℝ) ≤ U / 20 := Nat.floor_le (by positivity)
  have hdu : U ≤ 40 * (d : ℝ) := by
    have h := Nat.sub_one_lt_floor (U / 20)
    change U / 20 - 1 < (d : ℝ) at h
    linarith
  have hDd : D ≤ (d : ℝ) := by linarith only [hU, hdu]
  have hdk : (1600 : ℝ) * k ≤ d := (le_max_left _ _).trans hDd
  have hd4 : (4 : ℝ) ≤ d := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
  have hd0 : (0 : ℝ) < d := by linarith
  let r := √(d : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hd0
  have hr2 : r ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
  have hr1 : 1 ≤ r := (sq_le_sq₀ zero_le_one hr.le).mp (by rw [one_pow, hr2]; linarith)
  have hrd : r ≤ (d : ℝ) := by nlinarith only [hr2, mul_le_mul_of_nonneg_right hr1 hr.le]
  have hrU : √U ≤ 7 * r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hU0.le]
    nlinarith only [hdu, hr2, hd0]
  have hU_L : √U ≤ L n := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hL0.le).mp
    rw [Real.sq_sqrt hU0.le]
    exact (div_le_self hL0.le hnLL).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hnL hL0.le, hL0])
  have hfn : f n ≤ c / 16 * √U := by
    change dist (f n / √U) 0 < c / 16 at hfo'
    rw [Real.dist_eq, sub_zero] at hfo'
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr hU0)).mp (abs_lt.mp hfo').2 |>.le
  have hfL : f n ≤ L n / 3 := by
    nlinarith only [hfn, mul_le_mul_of_nonneg_left hU_L (by positivity : 0 ≤ c / 16),
      mul_nonneg (sub_nonneg.mpr hc1) hL0.le, hL0]
  have hgap : f n + Real.log 8 ≤ c * r := by
    have h : (2 * Real.log 8 / c) ^ 2 ≤ (d : ℝ) := (le_max_right _ _).trans hDd
    have hlog := (sq_le_sq₀ (by positivity) hr.le).mp (hr2 ▸ h :
      (2 * Real.log 8 / c) ^ 2 ≤ r ^ 2)
    have hlog' := (div_le_iff₀ hc).mp hlog
    have h' := mul_le_mul_of_nonneg_left hrU (by positivity : 0 ≤ c / 16)
    linarith only [hfn, hlog', h', mul_pos hc hr]
  let M := d ^ 3
  let R : ℝ := M
  have hR_eq : R = (d : ℝ) ^ 3 := by simp [R, M]
  have hR0 : 0 < R := hR_eq ▸ pow_pos hd0 3
  have hRM : (d : ℝ) ^ 2 ≤ R := by
    rw [hR_eq]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have hR7 : (7 * d : ℝ) ≤ R := by
    rw [hR_eq]
    nlinarith only [mul_nonneg hd0.le (show (0 : ℝ) ≤ (d : ℝ) ^ 2 - 7 by nlinarith)]
  let t : ℝ := 1 / (100 * (k : ℝ) * r)
  have ht0 : 0 < t := by positivity
  have htr : t * r = 1 / (100 * (k : ℝ)) := by dsimp [t]; field_simp
  have htr100 : t * r ≤ 1 / 100 := by
    rw [htr, div_le_iff₀ (by positivity)]
    linarith
  have ht100 : t ≤ 1 / 100 :=
    (by simpa using mul_le_mul_of_nonneg_left hr1 ht0.le : t ≤ t * r).trans htr100
  have htd : t * (d : ℝ) / 4 = c * r := by
    rw [← hr2, show t * r ^ 2 / 4 = (t * r) / 4 * r by ring, htr]
    dsimp [c]
    ring
  have hsize : (12 * d : ℝ) ≤ t * R := by
    change _ ≤ 1 / (100 * (k : ℝ) * r) * R
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), hR_eq]
    have h := mul_le_mul (show (1200 : ℝ) * k ≤ d by linarith) hrd hr.le hd0.le
    have hh := mul_le_mul_of_nonneg_right h hd0.le
    nlinarith only [hh]
  let A := shell d M
  let e := t * R ^ 2
  let δ := 4 * Real.exp (-(c * r))
  have he : 0 ≤ e := by positivity
  have hnorm : ∀ x ∈ A, 9 * e < ‖pt x‖ ^ 2 := by
    intro x hx
    have hn' := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (mem_shell.mp hx).1
    have ht' := mul_le_mul_of_nonneg_right ht100 (sq_nonneg R)
    dsimp [e]
    nlinarith only [hn', ht', sq_pos_of_pos hR0]
  have hind : ∀ S ⊆ A, Separated e S →
      (S.card : ℝ) ≤ δ * A.card := by
    intro S hS hs
    have hh := shell_independent hd1 hR7 ht0 (ht100.trans (by norm_num)) hsize hS hs
    change (S.card : ℝ) ≤ 4 * Real.exp (-(t * (d : ℝ) / 4)) * A.card at hh
    rwa [htd] at hh
  have hδ : δ ≤ 1 / 2 * Real.exp (-f n) := by
    calc
      _ ≤ 4 * Real.exp (-f n - Real.log 8) := by dsimp [δ]; gcongr; linarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 8), Real.exp_log (by norm_num)]; ring
  have hdeg : ∀ x ∈ A, (1 / 2 - ρ) * A.card ≤ ((A.filter fun y => e < ⟪pt x, pt y⟫).card : ℝ) := by
    intro x hx
    have hEx : R * (d : ℝ) ≤ e := by
      have h := mul_le_mul_of_nonneg_right hsize hR0.le
      dsimp [e]
      nlinarith only [h, mul_nonneg hd0.le hR0.le]
    have hcross : 5 * e * k * r ≤ ‖pt x‖ ^ 2 := by
      have h := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (mem_shell.mp hx).1
      calc
        _ = 5 * R ^ 2 * k * (t * r) := by dsimp [e]; ring
        _ = R ^ 2 / 20 := by rw [htr]; field_simp; ring
        _ ≤ _ := by nlinarith only [h, sq_nonneg R]
    have hcross' : 4 * e * r ≤ R ^ 2 := by
      dsimp [e]
      nlinarith only [mul_le_mul_of_nonneg_right htr100 (sq_nonneg R), sq_nonneg R]
    have hm := (slab_card hd4 hRM hx hEx hcross hcross').trans
      (mul_le_mul_of_nonneg_left (shell_lower hd1 hR7) (Real.exp_pos 4).le)
    have hm' : ((A.filter fun y => |⟪pt x, pt y⟫| ≤ e).card : ℝ) ≤ (2 * ρ) * A.card := by
      have h := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hρ).mp hk).le (Nat.cast_nonneg (α := ℝ) A.card)
      exact le_of_mul_le_mul_left (by linarith only [hm, h]) hk0
    have hsym : ∀ y ∈ A, -y ∈ A := by intro y hy; simpa [A, mem_shell, map_neg, norm_neg] using hy
    convert cross_count A x he hsym hm' using 1
    ring
  have hApos : 0 < A.card := by
    have hh := shell_lower hd1 hR7
    have hpos := ballVol_pos d (show (0 : ℝ) < R - d by linarith)
    exact_mod_cast (show (0 : ℝ) < (A.card : ℝ) by linarith)
  have hA := shell_size hnL hnLL hdi
  let q := n / (2 * A.card)
  let m := A.card * q
  have hq : 2 * m ≤ n := by simpa [m, q, ← mul_assoc, mul_comm] using Nat.div_mul_le_self n (2 * A.card)
  have hrest : n - 2 * m < 2 * A.card := by
    have h := Nat.mod_add_div n (2 * A.card)
    have h' := Nat.mod_lt n (by omega : 0 < 2 * A.card)
    rw [mul_assoc] at h
    change n % (2 * A.card) + 2 * m = n at h
    omega
  have hm : (2 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hq
  have hrest' : (n : ℝ) - 2 * (m : ℝ) ≤ 2 * X n := by
    have h : (n : ℝ) - 2 * (m : ℝ) < 2 * (A.card : ℝ) := by exact_mod_cast hrest
    linarith only [h, hA]
  have hX3 : X n ^ 3 = (n : ℝ) := by
    dsimp [X]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 3 * (L n / 3) = L n by ring]
    exact Real.exp_log hn0
  have hX4 : 4 ≤ X n := (le_max_left _ _).trans hnX
  have hXρ : 1 / ρ ≤ X n := (le_max_right _ _).trans hnX
  obtain ⟨G, hG, hi, hedges⟩ := build_graph A he hnorm hind hdeg n q hq
  refine ⟨G, hG, ?_, ?_⟩
  · have hbudget : X n ^ 2 ≤ (n : ℝ) * Real.exp (-f n) := by
      calc
        _ = (n : ℝ) * Real.exp (-(L n / 3)) := by
          rw [← hX3, Real.exp_neg]
          change X n ^ 2 = X n ^ 3 * (X n)⁻¹
          field_simp [show X n ≠ 0 from (Real.exp_pos _).ne']
        _ ≤ _ := by gcongr
    have h₀ := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ 2 * (m : ℝ))
    have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1 / 2) * Real.exp (-f n))
    have h₂ := mul_le_mul_of_nonneg_right hX4 (by positivity : 0 ≤ X n)
    change (G.indepNum : ℝ) ≤ 2 * δ * (m : ℝ) + ((n : ℝ) - 2 * (m : ℝ)) at hi
    nlinarith only [hi, h₀, h₁, h₂, hrest', hbudget]
  · have hXn : X n ^ 2 ≤ (n : ℝ) := by
      rw [← hX3]
      exact pow_le_pow_right₀ (by linarith) (by decide)
    have hρX : X n ≤ ρ * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hXρ) (show 0 ≤ X n by linarith)
      nlinarith only [h, mul_le_mul_of_nonneg_left hXn hρ.le]
    have hsq : (n : ℝ) ^ 2 / 4 - (n : ℝ) * X n ≤ (m : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hrest' hn0.le
      nlinarith only [h, sq_nonneg ((n : ℝ) / 2 - m)]
    have hcoef : 0 ≤ 1 / 2 - ρ := by linarith
    have hlow := mul_le_mul_of_nonneg_left hsq hcoef
    have herr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hρX hn0.le) hcoef
    change (1 / 2 - ρ) * (m : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) at hedges
    nlinarith only [hlow, herr, hedges, mul_nonneg (sub_nonneg.mpr hρε) (sq_nonneg (n : ℝ)),
      mul_nonneg hρ.le (sq_nonneg (n : ℝ)), sq_nonneg (ρ * n)]

