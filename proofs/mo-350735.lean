import OMAStatements.S_mo_350735

open OMA.S_mo_350735 MeasureTheory

namespace OMA.P_mo_350735

noncomputable def mkPt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  have hnn : 0 ≤ ∑ i : Fin 2, dist (p i) (q i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [Real.sq_sqrt hnn, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

noncomputable def ptO : Plane := mkPt 0 0
noncomputable def ptU : Plane := mkPt 1 0
noncomputable def ptV : Plane := mkPt 1 (1 / 5)
noncomputable def ptM : Plane := mkPt 0 (1 / 10)
noncomputable def ptW : Plane := mkPt 2 (1 / 10)
noncomputable def ptC : Plane := mkPt (1 / 2) (1 / 10)
noncomputable def ptD : Plane := mkPt 1 (1 / 10)
noncomputable def ptE : Plane := mkPt 1 (1 / 20)

noncomputable def triA : Set Plane := triangle ptO ptU ptV
noncomputable def triB : Set Plane := triangle ptO ptM ptW

noncomputable def vtx0 : Finset Plane := {ptC, ptD, ptV}
noncomputable def vtx1 : Finset Plane := {ptO, ptE, ptD, ptC}
noncomputable def vtx2 : Finset Plane := {ptO, ptU, ptE}

noncomputable def piece0 : Set Plane := convexHull ℝ (vtx0 : Set Plane)
noncomputable def piece1 : Set Plane := convexHull ℝ (vtx1 : Set Plane)
noncomputable def piece2 : Set Plane := convexHull ℝ (vtx2 : Set Plane)

lemma mem_convexHull_three {S : Set Plane} {a b c p : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {wa wb wc : ℝ} (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc)
    (hsum : wa + wb + wc = 1)
    (h0 : p 0 = wa * a 0 + wb * b 0 + wc * c 0)
    (h1 : p 1 = wa * a 1 + wb * b 1 + wc * c 1) :
    p ∈ convexHull ℝ S := by
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have ha' : a ∈ convexHull ℝ S := subset_convexHull ℝ S ha
  have hb' : b ∈ convexHull ℝ S := subset_convexHull ℝ S hb
  have hc' : c ∈ convexHull ℝ S := subset_convexHull ℝ S hc
  by_cases hbc : wb + wc = 0
  · have hwb0 : wb = 0 := by linarith
    have hwc0 : wc = 0 := by linarith
    have hwa1 : wa = 1 := by linarith
    have hp : p = a := plane_ext (by rw [h0, hwa1, hwb0, hwc0]; ring)
      (by rw [h1, hwa1, hwb0, hwc0]; ring)
    rw [hp]
    exact ha'
  · have hbc_pos : 0 < wb + wc := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
    let q : Plane := (wb / (wb + wc)) • b + (wc / (wb + wc)) • c
    have hq : q ∈ convexHull ℝ S := by
      apply hconv hb' hc'
      · exact div_nonneg hwb hbc_pos.le
      · exact div_nonneg hwc hbc_pos.le
      · field_simp [hbc]
    have hpq : p = wa • a + (wb + wc) • q := by
      apply plane_ext
      · simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h0]
        field_simp [hbc]
        ring
      · simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [h1]
        field_simp [hbc]
        ring
    rw [hpq]
    exact hconv ha' hq hwa hbc_pos.le (by linarith)

lemma mem_triA_iff (p : Plane) :
    p ∈ triA ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ (1 / 5) * p 0 := by
  constructor
  · intro hp
    have hsub : triA ⊆ {q : Plane | 0 ≤ q 0 ∧ q 0 ≤ 1 ∧ 0 ≤ q 1 ∧ q 1 ≤ (1 / 5) * q 0} := by
      apply convexHull_min
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [Set.mem_setOf_eq, ptO, ptU, ptV, mkPt_zero, mkPt_one] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hp
  · rintro ⟨hx0, hx1, hy0, hyx⟩
    exact mem_convexHull_three
      (a := ptO) (b := ptU) (c := ptV)
      (by simp) (by simp) (by simp)
      (wa := 1 - p 0) (wb := p 0 - 5 * p 1) (wc := 5 * p 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by simp [ptO, ptU, ptV])
      (by simp [ptO, ptU, ptV]; ring)

lemma mem_triB_iff (p : Plane) :
    p ∈ triB ↔ 0 ≤ p 0 ∧ (1 / 20) * p 0 ≤ p 1 ∧ p 1 ≤ 1 / 10 := by
  constructor
  · intro hp
    have hsub : triB ⊆ {q : Plane | 0 ≤ q 0 ∧ (1 / 20) * q 0 ≤ q 1 ∧ q 1 ≤ 1 / 10} := by
      apply convexHull_min
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [Set.mem_setOf_eq, ptO, ptM, ptW, mkPt_zero, mkPt_one] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hp
  · rintro ⟨hx0, hyx, hy1⟩
    exact mem_convexHull_three
      (a := ptO) (b := ptM) (c := ptW)
      (by simp) (by simp) (by simp)
      (wa := 1 - 10 * p 1) (wb := 10 * p 1 - p 0 / 2) (wc := p 0 / 2)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by simp [ptO, ptM, ptW])
      (by simp [ptO, ptM, ptW]; ring)

lemma mem_piece0_iff (p : Plane) :
    p ∈ piece0 ↔ p 0 ≤ 1 ∧ 1 / 10 ≤ p 1 ∧ p 1 ≤ (1 / 5) * p 0 := by
  constructor
  · intro hp
    have hsub : piece0 ⊆ {q : Plane | q 0 ≤ 1 ∧ 1 / 10 ≤ q 1 ∧ q 1 ≤ (1 / 5) * q 0} := by
      apply convexHull_min
      · intro q hq
        simp only [vtx0, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [Set.mem_setOf_eq, ptC, ptD, ptV, mkPt_zero, mkPt_one] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hp
  · rintro ⟨hx1, hy0, hyx⟩
    exact mem_convexHull_three
      (a := ptC) (b := ptD) (c := ptV)
      (by simp [vtx0]) (by simp [vtx0]) (by simp [vtx0])
      (wa := 2 - 2 * p 0) (wb := 2 * p 0 - 10 * p 1) (wc := 10 * p 1 - 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by simp [ptC, ptD, ptV]; ring)
      (by simp [ptC, ptD, ptV]; ring)

lemma mem_piece2_iff (p : Plane) :
    p ∈ piece2 ↔ 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ (1 / 20) * p 0 := by
  constructor
  · intro hp
    have hsub : piece2 ⊆ {q : Plane | 0 ≤ q 0 ∧ q 0 ≤ 1 ∧ 0 ≤ q 1 ∧ q 1 ≤ (1 / 20) * q 0} := by
      apply convexHull_min
      · intro q hq
        simp only [vtx2, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          simp only [Set.mem_setOf_eq, ptO, ptU, ptE, mkPt_zero, mkPt_one] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hp
  · rintro ⟨hx0, hx1, hy0, hyx⟩
    exact mem_convexHull_three
      (a := ptO) (b := ptU) (c := ptE)
      (by simp [vtx2]) (by simp [vtx2]) (by simp [vtx2])
      (wa := 1 - p 0) (wb := p 0 - 20 * p 1) (wc := 20 * p 1)
      (by linarith) (by linarith) (by linarith) (by ring)
      (by simp [ptO, ptU, ptE])
      (by simp [ptO, ptU, ptE]; ring)

lemma mem_piece1_iff (p : Plane) :
    p ∈ piece1 ↔ p 0 ≤ 1 ∧ (1 / 20) * p 0 ≤ p 1 ∧ p 1 ≤ 1 / 10 ∧ p 1 ≤ (1 / 5) * p 0 := by
  constructor
  · intro hp
    have hsub : piece1 ⊆
        {q : Plane | q 0 ≤ 1 ∧ (1 / 20) * q 0 ≤ q 1 ∧ q 1 ≤ 1 / 10 ∧ q 1 ≤ (1 / 5) * q 0} := by
      apply convexHull_min
      · intro q hq
        simp only [vtx1, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          simp only [Set.mem_setOf_eq, ptO, ptE, ptD, ptC, mkPt_zero, mkPt_one] <;> norm_num
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    exact hsub hp
  · rintro ⟨hx1, hyl, hy1, hyu⟩
    by_cases hdiag : p 1 ≤ (1 / 10) * p 0
    · exact mem_convexHull_three
        (a := ptO) (b := ptE) (c := ptD)
        (by simp [vtx1]) (by simp [vtx1]) (by simp [vtx1])
        (wa := 1 - p 0) (wb := 2 * p 0 - 20 * p 1) (wc := 20 * p 1 - p 0)
        (by linarith) (by linarith) (by linarith) (by ring)
        (by simp [ptO, ptE, ptD]; ring)
        (by simp [ptO, ptE, ptD]; ring)
    · exact mem_convexHull_three
        (a := ptO) (b := ptD) (c := ptC)
        (by simp [vtx1]) (by simp [vtx1]) (by simp [vtx1])
        (wa := 1 - 10 * p 1) (wb := 2 * p 0 - 10 * p 1) (wc := 20 * p 1 - 2 * p 0)
        (by linarith) (by linarith) (by linarith) (by ring)
        (by simp [ptO, ptD, ptC]; ring)
        (by simp [ptO, ptD, ptC]; ring)

lemma interior_nonempty_of_open_subset {S U : Set Plane} (hopen : IsOpen U)
    (hsub : U ⊆ S) {q : Plane} (hq : q ∈ U) : (interior S).Nonempty :=
  ⟨q, mem_interior.mpr ⟨U, hsub, hopen, hq⟩⟩

lemma isOpen_lt_affine (a b c : ℝ) :
    IsOpen {p : Plane | a * p 0 + b * p 1 < c} := by
  have hcont : Continuous (fun p : Plane => a * p 0 + b * p 1) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add
      (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
  exact isOpen_lt hcont continuous_const

lemma isOpen_gt_affine (a b c : ℝ) :
    IsOpen {p : Plane | c < a * p 0 + b * p 1} := by
  have hcont : Continuous (fun p : Plane => a * p 0 + b * p 1) :=
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add
      (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
  exact isOpen_lt continuous_const hcont

lemma interior_triA_nonempty : (interior triA).Nonempty := by
  let U : Set Plane :=
    {p : Plane | 0 < 1 * p 0 + 0 * p 1} ∩
    {p : Plane | 1 * p 0 + 0 * p 1 < 1} ∩
    {p : Plane | 0 < 0 * p 0 + 1 * p 1} ∩
    {p : Plane | (-1 / 5) * p 0 + 1 * p 1 < 0}
  have hopen : IsOpen U :=
    (((isOpen_gt_affine 1 0 0).inter (isOpen_lt_affine 1 0 1)).inter
      (isOpen_gt_affine 0 1 0)).inter (isOpen_lt_affine (-1 / 5) 1 0)
  apply interior_nonempty_of_open_subset hopen _ (q := mkPt (1 / 2) (1 / 20))
  · simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    norm_num
  · intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
    rw [mem_triA_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma interior_triB_nonempty : (interior triB).Nonempty := by
  let U : Set Plane :=
    {p : Plane | 0 < 1 * p 0 + 0 * p 1} ∩
    {p : Plane | 0 < (-1 / 20) * p 0 + 1 * p 1} ∩
    {p : Plane | 0 * p 0 + 1 * p 1 < 1 / 10}
  have hopen : IsOpen U :=
    ((isOpen_gt_affine 1 0 0).inter (isOpen_gt_affine (-1 / 20) 1 0)).inter
      (isOpen_lt_affine 0 1 (1 / 10))
  apply interior_nonempty_of_open_subset hopen _ (q := mkPt (1 / 2) (1 / 20))
  · simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    norm_num
  · intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
    rw [mem_triB_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

lemma interior_piece0_nonempty : (interior piece0).Nonempty := by
  let U : Set Plane :=
    {p : Plane | 1 * p 0 + 0 * p 1 < 1} ∩
    {p : Plane | 1 / 10 < 0 * p 0 + 1 * p 1} ∩
    {p : Plane | (-1 / 5) * p 0 + 1 * p 1 < 0}
  have hopen : IsOpen U :=
    ((isOpen_lt_affine 1 0 1).inter (isOpen_gt_affine 0 1 (1 / 10))).inter
      (isOpen_lt_affine (-1 / 5) 1 0)
  apply interior_nonempty_of_open_subset hopen _ (q := mkPt (4 / 5) (3 / 25))
  · simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    norm_num
  · intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
    rw [mem_piece0_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

lemma interior_piece1_nonempty : (interior piece1).Nonempty := by
  let U : Set Plane :=
    {p : Plane | 1 * p 0 + 0 * p 1 < 1} ∩
    {p : Plane | 0 < (-1 / 20) * p 0 + 1 * p 1} ∩
    {p : Plane | 0 * p 0 + 1 * p 1 < 1 / 10} ∩
    {p : Plane | (-1 / 5) * p 0 + 1 * p 1 < 0}
  have hopen : IsOpen U :=
    (((isOpen_lt_affine 1 0 1).inter (isOpen_gt_affine (-1 / 20) 1 0)).inter
      (isOpen_lt_affine 0 1 (1 / 10))).inter (isOpen_lt_affine (-1 / 5) 1 0)
  apply interior_nonempty_of_open_subset hopen _ (q := mkPt (1 / 2) (1 / 20))
  · simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    norm_num
  · intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
    rw [mem_piece1_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma interior_piece2_nonempty : (interior piece2).Nonempty := by
  let U : Set Plane :=
    {p : Plane | 0 < 1 * p 0 + 0 * p 1} ∩
    {p : Plane | 1 * p 0 + 0 * p 1 < 1} ∩
    {p : Plane | 0 < 0 * p 0 + 1 * p 1} ∩
    {p : Plane | (-1 / 20) * p 0 + 1 * p 1 < 0}
  have hopen : IsOpen U :=
    (((isOpen_gt_affine 1 0 0).inter (isOpen_lt_affine 1 0 1)).inter
      (isOpen_gt_affine 0 1 0)).inter (isOpen_lt_affine (-1 / 20) 1 0)
  apply interior_nonempty_of_open_subset hopen _ (q := mkPt (1 / 2) (1 / 100))
  · simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    norm_num
  · intro p hp
    simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
    rw [mem_piece2_iff]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma polygonalPiece_of_convexHull (v : Finset Plane)
    (hne : (interior (convexHull ℝ (v : Set Plane))).Nonempty) :
    PolygonalPiece (convexHull ℝ (v : Set Plane)) := by
  refine ⟨(convex_convexHull ℝ (v : Set Plane)).interior.isConnected hne,
    1, fun _ => v, fun _ => hne, ?_⟩
  ext x
  simp

lemma strict_le_of_mem_interior {S : Set Plane} {p : Plane} (hp : p ∈ interior S)
    {a b c : ℝ} (hsub : ∀ q ∈ S, a * q 0 + b * q 1 ≤ c)
    (hnonzero : a ≠ 0 ∨ b ≠ 0) :
    a * p 0 + b * p 1 < c := by
  have hp' := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  rcases hp' with ⟨r, hr, hball⟩
  rcases hnonzero with ha | hb
  · have heps : 0 < r / 2 := by linarith
    let sgn : ℝ := if 0 < a then 1 else -1
    let q : Plane := mkPt (p 0 + sgn * (r / 2)) (p 1)
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball]
      have hdist_sq : dist q p ^ 2 = (r / 2) ^ 2 := by
        rw [dist_sq_eq]
        simp only [q, mkPt_zero, mkPt_one, sgn]
        split_ifs <;> ring
      have hdist : dist q p = r / 2 := by
        nlinarith [dist_nonneg (x := q) (y := p)]
      linarith
    have hq := hsub q (hball hq_ball)
    simp only [q, mkPt_zero, mkPt_one, sgn] at hq
    split_ifs at hq with hpos
    · nlinarith
    · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
      nlinarith
  · have heps : 0 < r / 2 := by linarith
    let sgn : ℝ := if 0 < b then 1 else -1
    let q : Plane := mkPt (p 0) (p 1 + sgn * (r / 2))
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball]
      have hdist_sq : dist q p ^ 2 = (r / 2) ^ 2 := by
        rw [dist_sq_eq]
        simp only [q, mkPt_zero, mkPt_one, sgn]
        split_ifs <;> ring
      have hdist : dist q p = r / 2 := by
        nlinarith [dist_nonneg (x := q) (y := p)]
      linarith
    have hq := hsub q (hball hq_ball)
    simp only [q, mkPt_zero, mkPt_one, sgn] at hq
    split_ifs at hq with hpos
    · nlinarith
    · have hneg : b < 0 := lt_of_le_of_ne (not_lt.mp hpos) hb
      nlinarith

lemma disjoint_interiors_of_sep {S T : Set Plane} {a b c : ℝ}
    (hS : ∀ q ∈ S, a * q 0 + b * q 1 ≤ c)
    (hT : ∀ q ∈ T, c ≤ a * q 0 + b * q 1)
    (hnonzero : a ≠ 0 ∨ b ≠ 0) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro p hpS hpT
  have h1 := strict_le_of_mem_interior hpS hS hnonzero
  have h2 := hT p (interior_subset hpT)
  linarith

noncomputable def rot180 (c : Plane) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.neg Plane).trans (IsometryEquiv.addLeft ((2 : ℝ) • c))

@[simp] lemma rot180_apply_zero (c p : Plane) :
    rot180 c p 0 = 2 * c 0 - p 0 := by
  simp only [rot180, IsometryEquiv.trans_apply, IsometryEquiv.neg_apply,
    IsometryEquiv.addLeft_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

@[simp] lemma rot180_apply_one (c p : Plane) :
    rot180 c p 1 = 2 * c 1 - p 1 := by
  simp only [rot180, IsometryEquiv.trans_apply, IsometryEquiv.neg_apply,
    IsometryEquiv.addLeft_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

lemma rot180_involutive (c p : Plane) : rot180 c (rot180 c p) = p := by
  apply plane_ext <;> simp <;> ring

noncomputable def move0 : Plane ≃ᵢ Plane := rot180 ptC
noncomputable def move1 : Plane ≃ᵢ Plane := IsometryEquiv.refl Plane
noncomputable def move2 : Plane ≃ᵢ Plane := rot180 ptE

lemma mem_move0_piece0_iff (p : Plane) :
    p ∈ move0 '' piece0 ↔ 0 ≤ p 0 ∧ p 1 ≤ 1 / 10 ∧ (1 / 5) * p 0 ≤ p 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_piece0_iff] at hq
    simp only [move0, rot180_apply_zero, rot180_apply_one, ptC, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hy1, hyx⟩
    refine ⟨move0 p, ?_, rot180_involutive ptC p⟩
    rw [mem_piece0_iff]
    simp only [move0, rot180_apply_zero, rot180_apply_one, ptC, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith⟩

lemma mem_move1_piece1_iff (p : Plane) :
    p ∈ move1 '' piece1 ↔ p 0 ≤ 1 ∧ (1 / 20) * p 0 ≤ p 1 ∧ p 1 ≤ 1 / 10 ∧ p 1 ≤ (1 / 5) * p 0 := by
  have h : move1 '' piece1 = piece1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [h, mem_piece1_iff]

lemma mem_move2_piece2_iff (p : Plane) :
    p ∈ move2 '' piece2 ↔ 1 ≤ p 0 ∧ p 0 ≤ 2 ∧ (1 / 20) * p 0 ≤ p 1 ∧ p 1 ≤ 1 / 10 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_piece2_iff] at hq
    simp only [move2, rot180_apply_zero, rot180_apply_one, ptE, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx1, hx2, hyx, hy1⟩
    refine ⟨move2 p, ?_, rot180_involutive ptE p⟩
    rw [mem_piece2_iff]
    simp only [move2, rot180_apply_zero, rot180_apply_one, ptE, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma dissects_three : Dissects triA triB 3 := by
  let p : Fin 3 → Set Plane := ![piece0, piece1, piece2]
  let m : Fin 3 → Plane ≃ᵢ Plane := ![move0, move1, move2]
  refine ⟨p, m, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact polygonalPiece_of_convexHull vtx0 interior_piece0_nonempty
    · exact polygonalPiece_of_convexHull vtx1 interior_piece1_nonempty
    · exact polygonalPiece_of_convexHull vtx2 interior_piece2_nonempty
  · ext x
    have hmem : x ∈ ⋃ i, p i ↔ x ∈ piece0 ∨ x ∈ piece1 ∨ x ∈ piece2 := by
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      · rintro (h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    rw [hmem, mem_triA_iff, mem_piece0_iff, mem_piece1_iff, mem_piece2_iff]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hy1 : 1 / 10 ≤ x 1
      · left; exact ⟨h2, hy1, h4⟩
      · by_cases hy2 : (1 / 20) * x 0 ≤ x 1
        · right; left; exact ⟨h2, hy2, by linarith, h4⟩
        · right; right; exact ⟨h1, h2, h3, by linarith⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact (disjoint_interiors_of_sep (a := 0) (b := 1) (c := 1 / 10)
        (fun q hq => (mem_piece1_iff q).mp hq |>.2.2.1 |> fun h => by linarith)
        (fun q hq => (mem_piece0_iff q).mp hq |>.2.1 |> fun h => by linarith)
        (Or.inr one_ne_zero)).symm
    · exact (disjoint_interiors_of_sep (a := 0) (b := 1) (c := 1 / 10)
        (fun q hq => by have := (mem_piece2_iff q).mp hq; linarith)
        (fun q hq => by have := (mem_piece0_iff q).mp hq; linarith)
        (Or.inr one_ne_zero)).symm
    · exact disjoint_interiors_of_sep (a := 0) (b := 1) (c := 1 / 10)
        (fun q hq => by have := (mem_piece1_iff q).mp hq; linarith)
        (fun q hq => by have := (mem_piece0_iff q).mp hq; linarith)
        (Or.inr one_ne_zero)
    · exact (disjoint_interiors_of_sep (a := -1 / 20) (b := 1) (c := 0)
        (fun q hq => by have := (mem_piece2_iff q).mp hq; linarith)
        (fun q hq => by have := (mem_piece1_iff q).mp hq; linarith)
        (Or.inr one_ne_zero)).symm
    · exact disjoint_interiors_of_sep (a := 0) (b := 1) (c := 1 / 10)
        (fun q hq => by have := (mem_piece2_iff q).mp hq; linarith)
        (fun q hq => by have := (mem_piece0_iff q).mp hq; linarith)
        (Or.inr one_ne_zero)
    · exact disjoint_interiors_of_sep (a := -1 / 20) (b := 1) (c := 0)
        (fun q hq => by have := (mem_piece2_iff q).mp hq; linarith)
        (fun q hq => by have := (mem_piece1_iff q).mp hq; linarith)
        (Or.inr one_ne_zero)
  · ext x
    have hmem : x ∈ ⋃ i, m i '' p i ↔
        x ∈ move0 '' piece0 ∨ x ∈ move1 '' piece1 ∨ x ∈ move2 '' piece2 := by
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr hi)
      · rintro (h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    rw [hmem, mem_triB_iff, mem_move0_piece0_iff, mem_move1_piece1_iff, mem_move2_piece2_iff]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;>
        exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hx1 : (1 / 5) * x 0 ≤ x 1
      · left; exact ⟨h1, h3, hx1⟩
      · by_cases hx2 : x 0 ≤ 1
        · right; left; exact ⟨hx2, h2, h3, by linarith⟩
        · right; right; exact ⟨by linarith, by linarith, h2, h3⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact (disjoint_interiors_of_sep (a := -1 / 5) (b := 1) (c := 0)
        (fun q hq => by
          change q ∈ move1 '' piece1 at hq
          rw [mem_move1_piece1_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move0 '' piece0 at hq
          rw [mem_move0_piece0_iff] at hq
          linarith)
        (Or.inr one_ne_zero)).symm
    · exact disjoint_interiors_of_sep (a := 1) (b := 0) (c := 1)
        (fun q hq => by
          change q ∈ move0 '' piece0 at hq
          rw [mem_move0_piece0_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move2 '' piece2 at hq
          rw [mem_move2_piece2_iff] at hq
          linarith)
        (Or.inl one_ne_zero)
    · exact disjoint_interiors_of_sep (a := -1 / 5) (b := 1) (c := 0)
        (fun q hq => by
          change q ∈ move1 '' piece1 at hq
          rw [mem_move1_piece1_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move0 '' piece0 at hq
          rw [mem_move0_piece0_iff] at hq
          linarith)
        (Or.inr one_ne_zero)
    · exact disjoint_interiors_of_sep (a := 1) (b := 0) (c := 1)
        (fun q hq => by
          change q ∈ move1 '' piece1 at hq
          rw [mem_move1_piece1_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move2 '' piece2 at hq
          rw [mem_move2_piece2_iff] at hq
          linarith)
        (Or.inl one_ne_zero)
    · exact (disjoint_interiors_of_sep (a := 1) (b := 0) (c := 1)
        (fun q hq => by
          change q ∈ move0 '' piece0 at hq
          rw [mem_move0_piece0_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move2 '' piece2 at hq
          rw [mem_move2_piece2_iff] at hq
          linarith)
        (Or.inl one_ne_zero)).symm
    · exact (disjoint_interiors_of_sep (a := 1) (b := 0) (c := 1)
        (fun q hq => by
          change q ∈ move1 '' piece1 at hq
          rw [mem_move1_piece1_iff] at hq
          linarith)
        (fun q hq => by
          change q ∈ move2 '' piece2 at hq
          rw [mem_move2_piece2_iff] at hq
          linarith)
        (Or.inl one_ne_zero)).symm

noncomputable def areaMap : Plane →ₗ[ℝ] Plane where
  toFun p := mkPt (10 * p 1) ((1 / 10) * p 0)
  map_add' x y := by
    apply plane_ext <;> simp <;> ring
  map_smul' r x := by
    apply plane_ext <;> simp <;> ring

lemma areaMap_det : LinearMap.det areaMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b areaMap 0 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, areaMap, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b areaMap 0 1 = 10 := by
    simp [b, LinearMap.toMatrix_apply, areaMap, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b areaMap 1 0 = 1 / 10 := by
    simp [b, LinearMap.toMatrix_apply, areaMap, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b areaMap 1 1 = 0 := by
    simp [b, LinearMap.toMatrix_apply, areaMap, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h10, h11]
  norm_num

lemma areaMap_image_triA : areaMap '' triA = triB := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_triA_iff] at hq
    rw [mem_triB_iff]
    simp only [areaMap, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro hp
    rw [mem_triB_iff] at hp
    refine ⟨mkPt (10 * p 1) ((1 / 10) * p 0), ?_, ?_⟩
    · rw [mem_triA_iff]
      simp only [mkPt_zero, mkPt_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · apply plane_ext <;> simp [areaMap]

lemma volume_triA_eq_triB : volume triA = volume triB := by
  rw [← areaMap_image_triA, Measure.addHaar_image_linearMap, areaMap_det]
  simp

lemma dist_sq_le_triA {u v : Plane} (hu : u ∈ triA) (hv : v ∈ triA) :
    dist u v ^ 2 ≤ 104 / 100 := by
  rw [mem_triA_iff] at hu hv
  rw [dist_sq_eq]
  nlinarith

lemma not_congruent : ¬ ∃ f : Plane ≃ᵢ Plane, f '' triA = triB := by
  rintro ⟨f, hf⟩
  have hO : ptO ∈ triB := by rw [mem_triB_iff]; simp [ptO]
  have hW : ptW ∈ triB := by rw [mem_triB_iff]; simp [ptW]; norm_num
  rw [← hf] at hO hW
  rcases hO with ⟨u, hu, huO⟩
  rcases hW with ⟨v, hv, hvW⟩
  have hle := dist_sq_le_triA hu hv
  have hdist : dist (f u) (f v) = dist u v := f.dist_eq u v
  have hOW : dist ptO ptW ^ 2 = 401 / 100 := by
    rw [dist_sq_eq]; simp [ptO, ptW]; norm_num
  have heq : dist u v ^ 2 = 401 / 100 := by
    rw [← hdist, huO, hvW]
    exact hOW
  linarith [hle, heq]

lemma not_dissects_zero : ¬ Dissects triA triB 0 := by
  rintro ⟨p, _, _, hA, _, _, _⟩
  have hO : ptO ∈ triA := by rw [mem_triA_iff]; simp [ptO]
  rw [← hA] at hO
  simp at hO

lemma not_dissects_one : ¬ Dissects triA triB 1 := by
  rintro ⟨p, move, _, hA, _, hB, _⟩
  apply not_congruent
  refine ⟨move 0, ?_⟩
  have hp0 : p 0 = triA := by
    rw [← hA]
    ext x
    simp
  have hq0 : move 0 '' p 0 = triB := by
    rw [← hB]
    ext x
    simp
  rw [← hp0, hq0]

lemma no_four_points_in_triA {u0 u1 u2 u3 : Plane}
    (hu0 : u0 ∈ triA) (hu1 : u1 ∈ triA) (hu2 : u2 ∈ triA) (hu3 : u3 ∈ triA)
    (hd01 : dist u0 u1 ^ 2 = 1 / 100)
    (hd21 : dist u2 u1 ^ 2 = 81 / 100)
    (hd02 : dist u0 u2 ^ 2 = 82 / 100)
    (hd32 : dist u3 u2 ^ 2 = 121 / 40000)
    (hd31 : dist u3 u1 ^ 2 = 32521 / 40000)
    (hd30 : dist u3 u0 ^ 2 = 32481 / 40000) : False := by
  rw [mem_triA_iff] at hu0 hu1 hu2 hu3
  rw [dist_sq_eq] at hd01 hd21 hd02 hd32 hd31 hd30
  set vx : ℝ := u2 0 - u1 0
  set vy : ℝ := u2 1 - u1 1
  set wx : ℝ := u0 0 - u1 0
  set wy : ℝ := u0 1 - u1 1
  set zx : ℝ := u3 0 - u2 0
  set zy : ℝ := u3 1 - u2 1
  have hv_sq : vx ^ 2 + vy ^ 2 = 81 / 100 := hd21
  have hw_sq : wx ^ 2 + wy ^ 2 = 1 / 100 := hd01
  have hz_sq : zx ^ 2 + zy ^ 2 = 121 / 40000 := hd32
  have hvw : vx * wx + vy * wy = 0 := by
    have h1 : (wx - vx) ^ 2 + (wy - vy) ^ 2 = 82 / 100 := by
      simpa only [vx, vy, wx, wy, sub_sub_sub_cancel_right] using hd02
    linear_combination (hv_sq + hw_sq - h1) / 2
  have hvz : vx * zx + vy * zy = 0 := by
    have h1 : (vx + zx) ^ 2 + (vy + zy) ^ 2 = 32521 / 40000 := by
      have hx : u3 0 - u1 0 = vx + zx := by simp [vx, zx]
      have hy : u3 1 - u1 1 = vy + zy := by simp [vy, zy]
      rw [hx, hy] at hd31
      exact hd31
    linear_combination (h1 - hv_sq - hz_sq) / 2
  have hwz : wx * zx + wy * zy = 11 / 2000 := by
    have h1 : (vx + zx - wx) ^ 2 + (vy + zy - wy) ^ 2 = 32481 / 40000 := by
      have hx : u3 0 - u0 0 = vx + zx - wx := by simp [vx, zx, wx]
      have hy : u3 1 - u0 1 = vy + zy - wy := by simp [vy, zy, wy]
      rw [hx, hy] at hd30
      exact hd30
    linear_combination (hv_sq + hz_sq + hw_sq + 2 * hvz - 2 * hvw - h1) / 2
  have hsq : (zx - (11 / 20) * wx) ^ 2 + (zy - (11 / 20) * wy) ^ 2 = 0 := by
    linear_combination hz_sq - (11 / 10) * hwz + (121 / 400) * hw_sq
  have hzx_eq : zx = (11 / 20) * wx := by
    nlinarith only [hsq]
  have hzy_eq : zy = (11 / 20) * wy := by
    nlinarith only [hsq]
  have hvy_bound : -(2 / 10) ≤ vy ∧ vy ≤ 2 / 10 := by
    constructor <;> linarith [hu1.2.1, hu1.2.2.1, hu1.2.2.2, hu2.2.1, hu2.2.2.1, hu2.2.2.2]
  have hvy_sq : vy ^ 2 ≤ 4 / 100 := by
    nlinarith only [hvy_bound.1, hvy_bound.2]
  have hvx_sq : 77 / 100 ≤ vx ^ 2 := by
    linarith only [hv_sq, hvy_sq]
  have hwx_sq : 81 * wx ^ 2 = vy ^ 2 := by
    have h2 : vx * wx = -(vy * wy) := by linarith only [hvw]
    have h3 : (vx ^ 2 + vy ^ 2) * wx ^ 2 = vy ^ 2 * (wx ^ 2 + wy ^ 2) := by
      calc (vx ^ 2 + vy ^ 2) * wx ^ 2
          = (vx * wx) ^ 2 + vy ^ 2 * wx ^ 2 := by ring
        _ = (-(vy * wy)) ^ 2 + vy ^ 2 * wx ^ 2 := by rw [h2]
        _ = vy ^ 2 * (wx ^ 2 + wy ^ 2) := by ring
    rw [hv_sq, hw_sq] at h3
    linarith only [h3]
  have hwy_sq : 81 * wy ^ 2 = vx ^ 2 := by
    have h2 : vy * wy = -(vx * wx) := by linarith only [hvw]
    have h3 : (vx ^ 2 + vy ^ 2) * wy ^ 2 = vx ^ 2 * (wx ^ 2 + wy ^ 2) := by
      calc (vx ^ 2 + vy ^ 2) * wy ^ 2
          = vx ^ 2 * wy ^ 2 + (vy * wy) ^ 2 := by ring
        _ = vx ^ 2 * wy ^ 2 + (-(vx * wx)) ^ 2 := by rw [h2]
        _ = vx ^ 2 * (wx ^ 2 + wy ^ 2) := by ring
    rw [hv_sq, hw_sq] at h3
    linarith only [h3]
  have hwx_bound : -(3 / 100) ≤ wx ∧ wx ≤ 3 / 100 := by
    have h1 : wx ^ 2 ≤ 4 / 8100 := by linarith only [hwx_sq, hvy_sq]
    constructor <;> nlinarith only [h1]
  have hwy_big : 81 / 10000 ≤ wy ^ 2 := by
    linarith only [hwy_sq, hvx_sq]
  have hvx_big : vx ≤ -(87 / 100) ∨ 87 / 100 ≤ vx := by
    by_contra h
    push Not at h
    nlinarith only [h.1, h.2, hvx_sq]
  rcases hvx_big with hvx_neg | hvx_pos
  · have hu2_small : u2 0 ≤ 13 / 100 := by
      linarith only [hvx_neg, hu1.2.1]
    have hu3_small : u3 0 ≤ 16 / 100 := by
      have hx : u3 0 = u2 0 + zx := by simp [zx]
      linarith only [hx, hu2_small, hzx_eq, hwx_bound.2]
    have hzy_small : -(32 / 1000) ≤ zy ∧ zy ≤ 32 / 1000 := by
      have hy : zy = u3 1 - u2 1 := rfl
      constructor <;> linarith only [hy, hu2_small, hu3_small, hu2.2.2.1, hu2.2.2.2, hu3.2.2.1, hu3.2.2.2]
    have hwy_small : wy ^ 2 ≤ (64 / 1100) ^ 2 := by
      nlinarith only [hzy_eq, hzy_small.1, hzy_small.2]
    linarith only [hwy_small, hwy_big]
  · have hu1_small : u1 0 ≤ 13 / 100 := by
      linarith only [hvx_pos, hu2.2.1]
    have hu0_small : u0 0 ≤ 16 / 100 := by
      have hx : u0 0 = u1 0 + wx := by simp [wx]
      linarith only [hx, hu1_small, hwx_bound.2]
    have hwy_small : -(32 / 1000) ≤ wy ∧ wy ≤ 32 / 1000 := by
      have hy : wy = u0 1 - u1 1 := rfl
      constructor <;> linarith only [hy, hu1_small, hu0_small, hu1.2.2.1, hu1.2.2.2, hu0.2.2.1, hu0.2.2.2]
    nlinarith only [hwy_small.1, hwy_small.2, hwy_big]

lemma not_dissects_two : ¬ Dissects triA triB 2 := by
  rintro ⟨p, move, _, hA, _, hB, _⟩
  have hp_sub : ∀ i : Fin 2, p i ⊆ triA := by
    intro i x hx
    rw [← hA]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hdiam : ∀ (i : Fin 2) {x y : Plane},
      x ∈ move i '' p i → y ∈ move i '' p i → dist x y ^ 2 ≤ 104 / 100 := by
    rintro i x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [(move i).dist_eq]
    exact dist_sq_le_triA (hp_sub i hu) (hp_sub i hv)
  have hB_mem : ∀ x ∈ triB, x ∈ move 0 '' p 0 ∨ x ∈ move 1 '' p 1 := by
    intro x hx
    rw [← hB] at hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  let w0 : Plane := mkPt 0 0
  let w1 : Plane := mkPt 0 (1 / 10)
  let w2 : Plane := mkPt (9 / 10) (1 / 10)
  let w3 : Plane := mkPt (9 / 10) (9 / 200)
  have hw0B : w0 ∈ triB := by rw [mem_triB_iff]; simp [w0]
  have hw1B : w1 ∈ triB := by rw [mem_triB_iff]; simp [w1]
  have hw2B : w2 ∈ triB := by rw [mem_triB_iff]; simp [w2]; norm_num
  have hw3B : w3 ∈ triB := by rw [mem_triB_iff]; simp [w3]; norm_num
  have hptWB : ptW ∈ triB := by rw [mem_triB_iff]; simp [ptW]; norm_num
  have hfar0 : 104 / 100 < dist w0 ptW ^ 2 := by rw [dist_sq_eq]; simp [w0, ptW]; norm_num
  have hfar1 : 104 / 100 < dist w1 ptW ^ 2 := by rw [dist_sq_eq]; simp [w1, ptW]; norm_num
  have hfar2 : 104 / 100 < dist w2 ptW ^ 2 := by rw [dist_sq_eq]; simp [w2, ptW]; norm_num
  have hfar3 : 104 / 100 < dist w3 ptW ^ 2 := by rw [dist_sq_eq]; simp [w3, ptW]; norm_num
  have hstep : ∀ (i : Fin 2),
      w0 ∈ move i '' p i → w1 ∈ move i '' p i → w2 ∈ move i '' p i → w3 ∈ move i '' p i → False := by
    intro i h0 h1 h2 h3
    rcases h0 with ⟨u0, hu0, hu0'⟩
    rcases h1 with ⟨u1, hu1, hu1'⟩
    rcases h2 with ⟨u2, hu2, hu2'⟩
    rcases h3 with ⟨u3, hu3, hu3'⟩
    apply no_four_points_in_triA (hp_sub i hu0) (hp_sub i hu1) (hp_sub i hu2) (hp_sub i hu3)
    · rw [← (move i).dist_eq, hu0', hu1', dist_sq_eq]; simp [w0, w1]; norm_num
    · rw [← (move i).dist_eq, hu2', hu1', dist_sq_eq]; simp [w2, w1]; norm_num
    · rw [← (move i).dist_eq, hu0', hu2', dist_sq_eq]; simp [w0, w2]; norm_num
    · rw [← (move i).dist_eq, hu3', hu2', dist_sq_eq]; simp [w3, w2]; norm_num
    · rw [← (move i).dist_eq, hu3', hu1', dist_sq_eq]; simp [w3, w1]; norm_num
    · rw [← (move i).dist_eq, hu3', hu0', dist_sq_eq]; simp [w3, w0]; norm_num
  rcases hB_mem ptW hptWB with hW0 | hW1
  · apply hstep 1
    · rcases hB_mem w0 hw0B with h | h
      · linarith [hdiam 0 h hW0, hfar0]
      · exact h
    · rcases hB_mem w1 hw1B with h | h
      · linarith [hdiam 0 h hW0, hfar1]
      · exact h
    · rcases hB_mem w2 hw2B with h | h
      · linarith [hdiam 0 h hW0, hfar2]
      · exact h
    · rcases hB_mem w3 hw3B with h | h
      · linarith [hdiam 0 h hW0, hfar3]
      · exact h
  · apply hstep 0
    · rcases hB_mem w0 hw0B with h | h
      · exact h
      · linarith [hdiam 1 h hW1, hfar0]
    · rcases hB_mem w1 hw1B with h | h
      · exact h
      · linarith [hdiam 1 h hW1, hfar1]
    · rcases hB_mem w2 hw2B with h | h
      · exact h
      · linarith [hdiam 1 h hW1, hfar2]
    · rcases hB_mem w3 hw3B with h | h
      · exact h
      · linarith [hdiam 1 h hW1, hfar3]

end OMA.P_mo_350735

theorem OMA.solution : type_of% @OMA.S_mo_350735.main := by
  refine ⟨OMA.P_mo_350735.triA, OMA.P_mo_350735.triB, ?_, ?_,
    OMA.P_mo_350735.volume_triA_eq_triB, OMA.P_mo_350735.not_congruent,
    OMA.P_mo_350735.dissects_three, ?_⟩
  · exact ⟨OMA.P_mo_350735.ptO, OMA.P_mo_350735.ptU, OMA.P_mo_350735.ptV,
      rfl, OMA.P_mo_350735.interior_triA_nonempty⟩
  · exact ⟨OMA.P_mo_350735.ptO, OMA.P_mo_350735.ptM, OMA.P_mo_350735.ptW,
      rfl, OMA.P_mo_350735.interior_triB_nonempty⟩
  · intro n hn
    interval_cases n
    · exact OMA.P_mo_350735.not_dissects_zero
    · exact OMA.P_mo_350735.not_dissects_one
    · exact OMA.P_mo_350735.not_dissects_two
