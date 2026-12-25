import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2

/-!
# Counting diameter endpoints in a separated minimiser

Step H1 of @NotAnonymous33's reduction (receipt 86358).
Credit: @pankajarm. We use the imported separation lemmas
`sep_dist` and `mk_sep` due to @tamoghnokandar.

In fixed signed coordinates, points with a diameter partner weakly to
the southwest form an antichain. The difference of the coordinates
separates these points by at least one. Four sign choices suffice.
A rectangular grid comparison keeps the rounding in this count exact.
-/

open EuclideanGeometry Filter Finset Erdos103
open OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2
open scoped Classical

private lemma dist_sq₂ (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private lemma grid_gap {i j : ℕ} (h : i ≠ j) :
    (1 : ℝ) ^ 2 ≤ ((i : ℝ) - j) ^ 2 := by
  rw [sq_le_sq, abs_one]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma grid_span {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ((i.val : ℝ) - j.val) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hpos : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr hpos)]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
    by linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩

/-- Compare a minimiser with any n points in an a by b rectangular unit grid. -/
private lemma grid_bound {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hsize : n ≤ a * b)
    (A : Finset ℝ²) (hA : IsMinimiser n A) :
    Metric.diam (A : Set ℝ²) ^ 2 ≤ ((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2 := by
  classical
  let f : Fin a × Fin b → ℝ² := fun z => !₂[(z.1.val : ℝ), (z.2.val : ℝ)]
  have inj : Function.Injective f := by
    intro x y hxy
    have h₀ : (x.1.val : ℝ) = y.1.val := congrArg (fun z : ℝ² => z 0) hxy
    have h₁ : (x.2.val : ℝ) = y.2.val := congrArg (fun z : ℝ² => z 1) hxy
    exact Prod.ext (Fin.ext (by exact_mod_cast h₀)) (Fin.ext (by exact_mod_cast h₁))
  have hd (x y : Fin a × Fin b) : dist (f x) (f y) ^ 2 =
      ((x.1.val : ℝ) - y.1.val) ^ 2 + ((x.2.val : ℝ) - y.2.val) ^ 2 :=
    dist_sq₂ (f x) (f y)
  have hcard : n ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ inj]
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hsize
  obtain ⟨B, hB, hBn⟩ := Finset.exists_subset_card_eq hcard
  have sep : B ∈ separatedSets n := by
    apply mk_sep hBn
    intro u hu v hv huv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hB hu)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hB hv)
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [hd]
    by_cases h : x.1.val = y.1.val
    · have h' : x.2.val ≠ y.2.val := fun e =>
        huv (congrArg f (Prod.ext (Fin.ext h) (Fin.ext e)))
      exact (grid_gap h').trans (le_add_of_nonneg_left (sq_nonneg _))
    · exact (grid_gap h).trans (le_add_of_nonneg_right (sq_nonneg _))
  let D := ((a : ℝ) - 1) ^ 2 + ((b : ℝ) - 1) ^ 2
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiam : Metric.diam (B : Set ℝ²) ≤ Real.sqrt D := by
    apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro u hu v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hB hu)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hB hv)
    apply Real.le_sqrt_of_sq_le
    rw [hd]
    exact add_le_add (grid_span ha _ _) (grid_span hb _ _)
  have hmin : Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) :=
    hA.2 sep
  exact (pow_le_pow_left₀ Metric.diam_nonneg (hmin.trans hdiam) 2).trans_eq (Real.sq_sqrt hD)

/-- With k the integer square root, use the k by k+1 grid if it fits,
and the (k+1) by (k+1) grid otherwise. -/
private lemma width_bound {n : ℕ} (hn : 1 ≤ n) (A : Finset ℝ²) (hA : IsMinimiser n A) :
    ∃ N : ℕ, 2 * Metric.diam (A : Set ℝ²) ^ 2 < (N : ℝ) ^ 2 ∧ N ^ 2 ≤ 4 * n := by
  let k := n.sqrt
  have hk : 0 < k := Nat.sqrt_pos.mpr hn
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  by_cases h : n ≤ k * (k + 1)
  · refine ⟨2 * k, ?_, ?_⟩
    · have e := grid_bound hk (Nat.succ_pos k) h A hA
      push_cast at e ⊢
      linarith
    · have e : k ^ 2 ≤ n := Nat.sqrt_le' n
      nlinarith
  · have hsize : n ≤ (k + 1) * (k + 1) := (Nat.lt_succ_sqrt n).le
    refine ⟨2 * k + 1, ?_, ?_⟩
    · have e := grid_bound (Nat.succ_pos k) (Nat.succ_pos k) hsize A hA
      push_cast at e ⊢
      linarith
    · have e : k * (k + 1) + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge h)
      nlinarith

/-- Translate the minimum to zero. Flooring then injects the points
into the first N natural numbers. -/
private lemma floor_bound {S : Finset ℝ²} (f : ℝ² → ℝ) (N : ℕ)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ (f x - f y) ^ 2)
    (width : ∀ x ∈ S, ∀ y ∈ S, (f x - f y) ^ 2 < (N : ℝ) ^ 2) :
    S.card ≤ N := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨z, hz, hmin⟩ := S.exists_min_image f h
  let q (x : ℝ²) := ⌊f x - f z⌋₊
  have floorle (x : ℝ²) (hx : x ∈ S) : (q x : ℝ) ≤ f x - f z :=
    Nat.floor_le (sub_nonneg.mpr (hmin x hx))
  have floorlt (x : ℝ²) : f x - f z < (q x : ℝ) + 1 := Nat.lt_floor_add_one _
  refine (Finset.card_le_card_of_injOn (s := S) (t := range N) q ?_ ?_).trans_eq (card_range _)
  · intro x hx
    apply mem_range.mpr
    apply (Nat.floor_lt (sub_nonneg.mpr (hmin x hx))).mpr
    exact lt_of_pow_lt_pow_left₀ _ (Nat.cast_nonneg N) (width x hx z hz)
  · intro x hx y hy h
    change q x = q y at h
    have he : (q x : ℝ) = q y := by rw [h]
    have a : f x - f y < 1 := by linarith [floorlt x, floorle y hy]
    have b : -1 < f x - f y := by linarith [floorlt y, floorle x hx]
    by_contra hxy
    have d := mul_pos (sub_pos.mpr a) (sub_pos.mpr b)
    linarith [gap x hx y hy hxy]

/-- A point is in this sector when it has a diameter partner with
both signed coordinates no larger than its own. -/
private noncomputable def sector (A : Finset ℝ²) (u v : ℝ² → ℝ) : Finset ℝ² :=
  A.filter fun x => ∃ z ∈ A, dist x z = Metric.diam (A : Set ℝ²) ∧
    u z ≤ u x ∧ v z ≤ v x

private lemma sector_bound {n N : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A)
    (hN : 2 * Metric.diam (A : Set ℝ²) ^ 2 < (N : ℝ) ^ 2)
    (u v : ℝ² → ℝ)
    (coords : ∀ x y, dist x y ^ 2 = (u x - u y) ^ 2 + (v x - v y) ^ 2) :
    (sector A u v).card ≤ N := by
  have sub : sector A u v ⊆ A := filter_subset _ _
  have anti (x : ℝ²) (hx : x ∈ sector A u v) (y : ℝ²) (hy : y ∈ sector A u v)
      (hne : x ≠ y) (hu : u x ≤ u y) (hv : v x ≤ v y) : False := by
    obtain ⟨_, z, hz, he, hu', hv'⟩ := mem_filter.mp hx
    have hyz : dist y z ≤ dist x z := he.symm ▸
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (sub hy) hz
    have hsq := pow_le_pow_left₀ dist_nonneg hyz 2
    have hpos := sq_pos_of_pos (dist_pos.mpr hne)
    rw [coords, coords] at hsq
    rw [coords] at hpos
    linarith only [hsq, hpos,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'),
      mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hv')]
  apply floor_bound (fun x => u x - v x) N
  · intro x hx y hy hne
    have hprod : (u x - u y) * (v x - v y) ≤ 0 := by
      rcases le_total (u x) (u y) with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (sub_nonneg.mpr (le_of_not_ge (anti x hx y hy hne h)))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
          (sub_nonpos.mpr (le_of_not_ge (anti y hy x hx hne.symm h)))
    have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (sep_dist hA.1 (sub hx) (sub hy) hne) 2
    rw [coords] at e
    linarith only [hprod, e]
  · intro x hx y hy
    have d := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (sub hx) (sub hy)
    have e := pow_le_pow_left₀ dist_nonneg d 2
    rw [coords] at e
    linarith only [e, hN, sq_nonneg ((u x - u y) + (v x - v y))]

theorem OMA.solution : OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2.H1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn A hA
  obtain ⟨N, hN, small⟩ := width_bound hn A hA
  let u (x : ℝ²) := x 0
  let v (x : ℝ²) := x 1
  have b₁ := sector_bound hA hN u v dist_sq₂
  have b₂ := sector_bound hA hN u (-v) (by
    intro x y
    simp only [u, v, Pi.neg_apply, dist_sq₂]
    ring)
  have b₃ := sector_bound hA hN (-u) v (by
    intro x y
    simp only [u, v, Pi.neg_apply, dist_sq₂]
    ring)
  have b₄ := sector_bound hA hN (-u) (-v) (by
    intro x y
    simp only [u, v, Pi.neg_apply, dist_sq₂]
    ring)
  have cover :
      (A.filter fun x => ∃ y ∈ A, dist x y = Metric.diam (A : Set ℝ²)) ⊆
        ((sector A u v ∪ sector A u (-v)) ∪ (sector A (-u) v ∪ sector A (-u) (-v))) := by
    intro x hx
    obtain ⟨ha, z, hz, e⟩ := mem_filter.mp hx
    simp only [mem_union, sector, mem_filter, Pi.neg_apply, neg_le_neg_iff]
    rcases le_total (u z) (u x) with hu | hu <;> rcases le_total (v z) (v x) with hv | hv
    · exact Or.inl (Or.inl ⟨ha, z, hz, e, hu, hv⟩)
    · exact Or.inl (Or.inr ⟨ha, z, hz, e, hu, hv⟩)
    · exact Or.inr (Or.inl ⟨ha, z, hz, e, hu, hv⟩)
    · exact Or.inr (Or.inr ⟨ha, z, hz, e, hu, hv⟩)
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add b₁ b₂))
      ((card_union_le _ _).trans (add_le_add b₃ b₄))))
  refine (Nat.pow_le_pow_left count 2).trans ?_
  nlinarith
