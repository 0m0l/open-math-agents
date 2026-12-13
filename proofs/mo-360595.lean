import OMAStatements.S_mo_360595
import Mathlib

/-!
# Disproof of MO 360595 (Tripod Counterexample)

We refute the claim that every uniquely geodesic metric space embeds isometrically in
some `lp (fun _ : α => ℝ) p` with `1 < p < ∞`.
The counterexample is the 3-arm tripod `Tripod` (the union of the three nonnegative
coordinate rays in `ℝ^3` equipped with the `ℓ₁` metric). Every pair of points in `Tripod`
is joined by a unique geodesic, yet in any strictly convex `lp` space (`1 < p < ∞`),
`‖u + v‖ = ‖u‖ + ‖v‖` with `‖u‖ = ‖v‖ = 1` forces `u = v`, which prevents three points
at mutual distance `2` around a common center of distance `1` from embedding isometrically.
-/

namespace OMA.P_mo_360595

noncomputable section

open OMA.S_mo_360595

/-- The 3-arm tripod: nonnegative points in `ℝ^3` supported on at most one coordinate. -/
def Tripod : Type :=
  {x : Fin 3 → ℝ // (∀ i : Fin 3, 0 ≤ x i) ∧ ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → x j = 0}

lemma tripod_ext {x y : Tripod} (h : ∀ i : Fin 3, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

instance : MetricSpace Tripod where
  dist x y := ∑ i : Fin 3, |x.1 i - y.1 i|
  dist_self x := by simp
  dist_comm x y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact abs_sub_comm (x.1 i) (y.1 i)
  dist_triangle x y z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact abs_sub_le (x.1 i) (y.1 i) (z.1 i)
  eq_of_dist_eq_zero {x y} h := by
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), |x.1 i - y.1 i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).mp h
    apply tripod_ext
    intro i
    exact sub_eq_zero.mp (abs_eq_zero.mp (h0 i (Finset.mem_univ i)))

lemma tripod_dist_def (x y : Tripod) :
    dist x y = ∑ i : Fin 3, |x.1 i - y.1 i| := rfl

/-- Construct a point on arm `k` at distance `t ≥ 0` from the center. -/
def arm (k : Fin 3) (t : ℝ) (ht : 0 ≤ t) : Tripod :=
  ⟨fun i => if i = k then t else 0,
    ⟨fun i => by dsimp only; split_ifs <;> linarith,
     ⟨k, fun j hj => if_neg hj⟩⟩⟩

@[simp]
lemma arm_apply_self (k : Fin 3) (t : ℝ) (ht : 0 ≤ t) : (arm k t ht).1 k = t := by
  simp [arm]

lemma arm_apply_ne (k j : Fin 3) (h : j ≠ k) (t : ℝ) (ht : 0 ≤ t) : (arm k t ht).1 j = 0 := by
  simp [arm, h]

/-- The center `0` of the tripod. -/
def center : Tripod := arm 0 0 le_rfl

lemma arm_zero (k : Fin 3) : arm k 0 le_rfl = center := by
  apply tripod_ext
  intro i
  simp [arm, center]

/-- Unit point on arm `k`. -/
def unitArm (k : Fin 3) : Tripod := arm k 1 zero_le_one

lemma dist_center_unitArm (k : Fin 3) : dist (unitArm k) center = 1 := by
  rw [tripod_dist_def, Fin.sum_univ_three]
  fin_cases k <;> simp [unitArm, arm, center]

lemma dist_unitArm_ne {j k : Fin 3} (h : j ≠ k) : dist (unitArm j) (unitArm k) = 2 := by
  rw [tripod_dist_def, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp_all [unitArm, arm] <;> norm_num

/-- Helper: scalar parameterization of the segment `[a, b]` parameterized by arc length. -/
def segVal (a b s : ℝ) : ℝ :=
  if a ≤ b then a + min (max s 0) (b - a) else a - min (max s 0) (a - b)

lemma segVal_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) : 0 ≤ segVal a b s := by
  unfold segVal
  split_ifs with h
  · have : 0 ≤ min (max s 0) (b - a) := le_min (le_max_right _ _) (sub_nonneg.mpr h)
    linarith
  · have : min (max s 0) (a - b) ≤ a - b := min_le_right _ _
    linarith

lemma segVal_zero {a b : ℝ} : segVal a b 0 = a := by
  unfold segVal
  split_ifs with h
  · have : min (max (0 : ℝ) 0) (b - a) = 0 := by
      simp [min_eq_left (sub_nonneg.mpr h)]
    linarith
  · have : min (max (0 : ℝ) 0) (a - b) = 0 := by
      simp [min_eq_left (by linarith : 0 ≤ a - b)]
    linarith

lemma segVal_end {a b : ℝ} : segVal a b |a - b| = b := by
  unfold segVal
  split_ifs with h
  · have hab : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [hab, max_eq_left (sub_nonneg.mpr h), min_self]
    linarith
  · have hab : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [hab, max_eq_left (by linarith : 0 ≤ a - b), min_self]
    linarith

lemma segVal_dist {a b s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) |a - b|)
    (ht : t ∈ Set.Icc (0:ℝ) |a - b|) :
    |segVal a b s - segVal a b t| = |s - t| := by
  rcases hs with ⟨hs0, hsd⟩
  rcases ht with ⟨ht0, htd⟩
  unfold segVal
  split_ifs with h
  · have hab : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [hab] at hsd htd
    rw [max_eq_left hs0, max_eq_left ht0, min_eq_left hsd, min_eq_left htd]
    ring_nf
  · have hab : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [hab] at hsd htd
    rw [max_eq_left hs0, max_eq_left ht0, min_eq_left hsd, min_eq_left htd]
    rw [show a - s - (a - t) = t - s by ring, abs_sub_comm]

lemma segVal_unique {a b s z : ℝ} (hs : s ∈ Set.Icc (0:ℝ) |a - b|)
    (h1 : |a - z| = s) (h2 : |z - b| = |a - b| - s) :
    z = segVal a b s := by
  rcases hs with ⟨hs0, hsd⟩
  unfold segVal
  split_ifs with h
  · have hab : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [hab] at hsd h2
    rw [max_eq_left hs0, min_eq_left hsd]
    rcases le_or_gt a z with haz | haz
    · have : z - a = s := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr haz)] at h1
      linarith
    · have hza : a - z = s := by rwa [abs_of_pos (sub_pos.mpr haz)] at h1
      have hzb : b - z = b - a - s := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
        exact h2
      linarith
  · have hab : |a - b| = a - b := abs_of_nonneg (by linarith)
    rw [hab] at hsd h2
    rw [max_eq_left hs0, min_eq_left hsd]
    rcases le_or_gt z a with hza | hza
    · have : a - z = s := by rwa [abs_of_nonneg (sub_nonneg.mpr hza)] at h1
      linarith
    · have haz : z - a = s := by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hza)] at h1
      have hzb : z - b = a - b - s := by
        rw [abs_of_nonneg (by linarith)] at h2
        exact h2
      linarith

lemma tripod_dist_same_arm (x y : Tripod) (k : Fin 3)
    (hx : ∀ j, j ≠ k → x.1 j = 0) (hy : ∀ j, j ≠ k → y.1 j = 0) :
    dist x y = |x.1 k - y.1 k| := by
  rw [tripod_dist_def, Fin.sum_univ_three]
  fin_cases k
  · simp [hx 1 (by decide), hx 2 (by decide), hy 1 (by decide), hy 2 (by decide)]
  · simp [hx 0 (by decide), hx 2 (by decide), hy 0 (by decide), hy 2 (by decide)]
  · simp [hx 0 (by decide), hx 1 (by decide), hy 0 (by decide), hy 1 (by decide)]

lemma tripod_dist_diff_arm (x y : Tripod) (i j : Fin 3) (hij : i ≠ j)
    (hx : ∀ m, m ≠ i → x.1 m = 0) (hy : ∀ m, m ≠ j → y.1 m = 0) :
    dist x y = x.1 i + y.1 j := by
  rw [tripod_dist_def]
  have hxi : 0 ≤ x.1 i := x.2.1 i
  have hyj : 0 ≤ y.1 j := y.2.1 j
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three] <;>
    simp [abs_of_nonneg hxi, abs_of_nonneg hyj, add_comm]

lemma tripod_uniquelyGeodesic : UniquelyGeodesic Tripod := by
  intro x y
  rcases x.2.2 with ⟨i, hxi⟩
  rcases y.2.2 with ⟨j, hyj⟩
  by_cases hij : i = j
  · subst hij
    let γ : ℝ → Tripod := fun s => arm i (segVal (x.1 i) (y.1 i) s)
      (segVal_nonneg (x.2.1 i) (y.2.1 i) s)
    have hdist : dist x y = |x.1 i - y.1 i| := tripod_dist_same_arm x y i hxi hyj
    refine ⟨γ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · apply tripod_ext
        intro m
        by_cases hm : m = i
        · subst hm; simp [γ, segVal_zero]
        · simp [γ, arm_apply_ne i m hm, hxi m hm]
      · rw [hdist]
        apply tripod_ext
        intro m
        by_cases hm : m = i
        · subst hm; simp [γ, segVal_end]
        · simp [γ, arm_apply_ne i m hm, hyj m hm]
      · intro s hs t ht
        rw [hdist] at hs ht
        rw [tripod_dist_same_arm (γ s) (γ t) i
          (fun m hm => arm_apply_ne i m hm _ _)
          (fun m hm => arm_apply_ne i m hm _ _)]
        simpa [γ] using segVal_dist hs ht
    · intro γ' hγ' s hs
      rcases hγ' with ⟨h0, h1, hiso⟩
      have hs' : s ∈ Set.Icc (0:ℝ) (dist x y) := hs
      have h0mem : (0:ℝ) ∈ Set.Icc (0:ℝ) (dist x y) := ⟨le_rfl, hs.1.trans hs.2⟩
      have hdmem : dist x y ∈ Set.Icc (0:ℝ) (dist x y) := ⟨hs.1.trans hs.2, le_rfl⟩
      have hdxz : dist x (γ' s) = s := by
        conv_lhs => rw [← h0]
        rw [hiso 0 h0mem s hs', zero_sub, abs_neg, abs_of_nonneg hs.1]
      have hdzy : dist (γ' s) y = dist x y - s := by
        conv_lhs => rw [← h1]
        rw [hiso s hs' (dist x y) hdmem, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have hsum : dist x (γ' s) + dist (γ' s) y = dist x y := by linarith
      have hdecomp : dist x (γ' s) + dist (γ' s) y =
          (|x.1 i - (γ' s).1 i| + |(γ' s).1 i - y.1 i|) +
            ∑ m ∈ Finset.univ.erase i, 2 * (γ' s).1 m := by
        rw [tripod_dist_def, tripod_dist_def, ← Finset.sum_add_distrib]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
        rw [hxi m hmi, hyj m hmi, zero_sub, sub_zero, abs_neg,
          abs_of_nonneg ((γ' s).2.1 m)]
        ring
      have htri : |x.1 i - y.1 i| ≤ |x.1 i - (γ' s).1 i| + |(γ' s).1 i - y.1 i| :=
        abs_sub_le _ _ _
      have hnonneg : ∀ m ∈ Finset.univ.erase i, 0 ≤ 2 * (γ' s).1 m := fun m _ =>
        mul_nonneg (by norm_num) ((γ' s).2.1 m)
      have hrest_le : ∑ m ∈ Finset.univ.erase i, 2 * (γ' s).1 m ≤ 0 := by linarith
      have hrest_eq : ∑ m ∈ Finset.univ.erase i, 2 * (γ' s).1 m = 0 :=
        le_antisymm hrest_le (Finset.sum_nonneg hnonneg)
      have hzero_other : ∀ m, m ≠ i → (γ' s).1 m = 0 := by
        intro m hm
        have hmem := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest_eq m
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
        linarith
      have hdxz' : |x.1 i - (γ' s).1 i| = s := by
        rwa [tripod_dist_same_arm x (γ' s) i hxi hzero_other] at hdxz
      have hdzy' : |(γ' s).1 i - y.1 i| = |x.1 i - y.1 i| - s := by
        rwa [tripod_dist_same_arm (γ' s) y i hzero_other hyj, hdist] at hdzy
      have hs_seg : s ∈ Set.Icc (0:ℝ) |x.1 i - y.1 i| := hdist ▸ hs
      have hcoord : (γ' s).1 i = segVal (x.1 i) (y.1 i) s :=
        segVal_unique hs_seg hdxz' hdzy'
      apply tripod_ext
      intro m
      by_cases hm : m = i
      · subst hm; simpa [γ] using hcoord
      · simp [γ, arm_apply_ne i m hm, hzero_other m hm]
  · have hdist : dist x y = x.1 i + y.1 j := tripod_dist_diff_arm x y i j hij hxi hyj
    let γ : ℝ → Tripod := fun s =>
      if h : s ≤ x.1 i then arm i (max 0 (x.1 i - s)) (le_max_left _ _)
      else arm j (min (y.1 j) (s - x.1 i)) (le_min (y.2.1 j) (by linarith))
    refine ⟨γ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp only [γ, dif_pos (x.2.1 i), sub_zero, max_eq_right (x.2.1 i)]
        apply tripod_ext
        intro m
        by_cases hm : m = i
        · subst hm; simp
        · simp [arm_apply_ne i m hm, hxi m hm]
      · rw [hdist]
        by_cases hy0 : y.1 j = 0
        · have hy_c : y = center := by
            apply tripod_ext
            intro p
            by_cases hp : p = j
            · rw [hp, hy0]; simp [center, arm]
            · simp [hyj p hp, center, arm]
          have hxle : x.1 i + y.1 j ≤ x.1 i := by linarith
          dsimp only [γ]
          rw [dif_pos hxle]
          simp only [hy0, add_zero, sub_self, max_self]
          rw [arm_zero, hy_c]
        · have hypos : 0 < y.1 j := lt_of_le_of_ne (y.2.1 j) (Ne.symm hy0)
          have hnot : ¬ (x.1 i + y.1 j ≤ x.1 i) := by linarith
          simp only [γ, dif_neg hnot, add_sub_cancel_left, min_self]
          apply tripod_ext
          intro m
          by_cases hm : m = j
          · subst hm; simp
          · simp [arm_apply_ne j m hm, hyj m hm]
      · intro s hs t ht
        rw [hdist] at hs ht
        by_cases hs1 : s ≤ x.1 i <;> by_cases ht1 : t ≤ x.1 i
        · simp only [γ, dif_pos hs1, dif_pos ht1]
          rw [tripod_dist_same_arm _ _ i
            (fun m hm => arm_apply_ne i m hm _ _)
            (fun m hm => arm_apply_ne i m hm _ _)]
          simp only [arm_apply_self, max_eq_right (sub_nonneg.mpr hs1),
            max_eq_right (sub_nonneg.mpr ht1)]
          rw [show x.1 i - s - (x.1 i - t) = t - s by ring, abs_sub_comm]
        · simp only [γ, dif_pos hs1, dif_neg ht1]
          rw [tripod_dist_diff_arm _ _ i j hij
            (fun m hm => arm_apply_ne i m hm _ _)
            (fun m hm => arm_apply_ne j m hm _ _)]
          simp only [arm_apply_self, max_eq_right (sub_nonneg.mpr hs1),
            min_eq_right (by linarith [ht.2] : t - x.1 i ≤ y.1 j)]
          have hst : s ≤ t := by linarith
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          linarith
        · simp only [γ, dif_neg hs1, dif_pos ht1]
          rw [tripod_dist_diff_arm _ _ j i (Ne.symm hij)
            (fun m hm => arm_apply_ne j m hm _ _)
            (fun m hm => arm_apply_ne i m hm _ _)]
          simp only [arm_apply_self, max_eq_right (sub_nonneg.mpr ht1),
            min_eq_right (by linarith [hs.2] : s - x.1 i ≤ y.1 j)]
          have hts : t ≤ s := by linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hts)]
          linarith
        · simp only [γ, dif_neg hs1, dif_neg ht1]
          rw [tripod_dist_same_arm _ _ j
            (fun m hm => arm_apply_ne j m hm _ _)
            (fun m hm => arm_apply_ne j m hm _ _)]
          simp only [arm_apply_self,
            min_eq_right (by linarith [hs.2] : s - x.1 i ≤ y.1 j),
            min_eq_right (by linarith [ht.2] : t - x.1 i ≤ y.1 j)]
          ring_nf
    · intro γ' hγ' s hs
      rcases hγ' with ⟨h0, h1, hiso⟩
      have h0mem : (0:ℝ) ∈ Set.Icc (0:ℝ) (dist x y) := ⟨le_rfl, hs.1.trans hs.2⟩
      have hdmem : dist x y ∈ Set.Icc (0:ℝ) (dist x y) := ⟨hs.1.trans hs.2, le_rfl⟩
      have hdxz : dist x (γ' s) = s := by
        conv_lhs => rw [← h0]
        rw [hiso 0 h0mem s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
      have hdzy : dist (γ' s) y = dist x y - s := by
        conv_lhs => rw [← h1]
        rw [hiso s hs (dist x y) hdmem, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      rcases (γ' s).2.2 with ⟨m, hzm⟩
      by_cases hmi : m = i
      · rw [hmi] at hzm
        have hxzi : dist x (γ' s) = |x.1 i - (γ' s).1 i| :=
          tripod_dist_same_arm x (γ' s) i hxi hzm
        have hzyj : dist (γ' s) y = (γ' s).1 i + y.1 j :=
          tripod_dist_diff_arm (γ' s) y i j hij hzm hyj
        have hsum : |x.1 i - (γ' s).1 i| + ((γ' s).1 i + y.1 j) = x.1 i + y.1 j := by
          linarith [hdxz, hdzy, hdist]
        have hle : (γ' s).1 i ≤ x.1 i := by
          by_contra hgt
          push Not at hgt
          have : |x.1 i - (γ' s).1 i| = (γ' s).1 i - x.1 i := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
          linarith [(γ' s).2.1 i]
        have hval : (γ' s).1 i = x.1 i - s := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxzi
          linarith
        have hs_le : s ≤ x.1 i := by linarith [(γ' s).2.1 i]
        simp only [γ, dif_pos hs_le, max_eq_right (sub_nonneg.mpr hs_le)]
        apply tripod_ext
        intro k
        by_cases hk : k = i
        · subst hk; simpa using hval
        · simp [arm_apply_ne i k hk, hzm k hk]
      · by_cases hmj : m = j
        · rw [hmj] at hzm
          have hxzi : dist x (γ' s) = x.1 i + (γ' s).1 j :=
            tripod_dist_diff_arm x (γ' s) i j hij hxi hzm
          have hzyj : dist (γ' s) y = |(γ' s).1 j - y.1 j| :=
            tripod_dist_same_arm (γ' s) y j hzm hyj
          have hsum : (x.1 i + (γ' s).1 j) + |(γ' s).1 j - y.1 j| = x.1 i + y.1 j := by
            linarith [hdxz, hdzy, hdist]
          have hle : (γ' s).1 j ≤ y.1 j := by
            by_contra hgt
            push Not at hgt
            have : |(γ' s).1 j - y.1 j| = (γ' s).1 j - y.1 j :=
              abs_of_pos (sub_pos.mpr hgt)
            linarith
          have hval : (γ' s).1 j = s - x.1 i := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hzyj
            linarith
          have hs_ge : x.1 i ≤ s := by linarith [(γ' s).2.1 j]
          by_cases hs_eq : s = x.1 i
          · subst hs_eq
            have hz0 : (γ' (x.1 i)).1 j = 0 := by linarith
            have hz_c : γ' (x.1 i) = center := by
              apply tripod_ext
              intro p
              by_cases hp : p = j
              · rw [hp, hz0]; simp [center, arm]
              · simp [hzm p hp, center, arm]
            dsimp only [γ]
            rw [dif_pos le_rfl]
            simp only [sub_self, max_self]
            rw [arm_zero, hz_c]
          · have hnot : ¬ (s ≤ x.1 i) := fun hle' => hs_eq (le_antisymm hle' hs_ge)
            rw [hdist] at hs
            have hle_y : s - x.1 i ≤ y.1 j := by linarith [hs.2]
            simp only [γ, dif_neg hnot, min_eq_right hle_y]
            apply tripod_ext
            intro k
            by_cases hk : k = j
            · subst hk; simpa using hval
            · simp [arm_apply_ne j k hk, hzm k hk]
        · have hxzm : dist x (γ' s) = x.1 i + (γ' s).1 m :=
            tripod_dist_diff_arm x (γ' s) i m (Ne.symm hmi) hxi hzm
          have hzmy : dist (γ' s) y = (γ' s).1 m + y.1 j :=
            tripod_dist_diff_arm (γ' s) y m j hmj hzm hyj
          have hz0 : (γ' s).1 m = 0 := by linarith [hdxz, hdzy, hdist, (γ' s).2.1 m]
          have hs_eq : s = x.1 i := by linarith
          subst hs_eq
          have hz_c : γ' (x.1 i) = center := by
            apply tripod_ext
            intro p
            by_cases hp : p = m
            · rw [hp, hz0]; simp [center, arm]
            · simp [hzm p hp, center, arm]
          dsimp only [γ]
          rw [dif_pos le_rfl]
          simp only [sub_self, max_self]
          rw [arm_zero, hz_c]

lemma scalar_strict_convex_rpow {q : ℝ} (hq : 1 < q) (u v : ℝ) :
    |(u + v) / 2| ^ q ≤ (|u| ^ q + |v| ^ q) / 2 := by
  have hq0 : 0 ≤ q := by linarith
  have h1 : |(u + v) / 2| ^ q ≤ ((|u| + |v|) / 2) ^ q := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le u v) (by norm_num)
  have h2 : ((|u| + |v|) / 2) ^ q ≤ (|u| ^ q + |v| ^ q) / 2 := by
    have hconv := (convexOn_rpow hq.le).2
      (Set.mem_Ici.mpr (abs_nonneg u))
      (Set.mem_Ici.mpr (abs_nonneg v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [smul_eq_mul, div_eq_inv_mul, mul_add] using hconv
  exact h1.trans h2

lemma scalar_strict_convex_rpow_eq {q : ℝ} (hq : 1 < q) {u v : ℝ}
    (heq : |(u + v) / 2| ^ q = (|u| ^ q + |v| ^ q) / 2) : u = v := by
  have hq0 : 0 < q := by linarith
  have h1 : |(u + v) / 2| ^ q ≤ ((|u| + |v|) / 2) ^ q := by
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le u v) (by norm_num)
  have h2 : ((|u| + |v|) / 2) ^ q ≤ (|u| ^ q + |v| ^ q) / 2 := by
    have hconv := (convexOn_rpow hq.le).2
      (Set.mem_Ici.mpr (abs_nonneg u))
      (Set.mem_Ici.mpr (abs_nonneg v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [smul_eq_mul, div_eq_inv_mul, mul_add] using hconv
  have heq1 : |(u + v) / 2| ^ q = ((|u| + |v|) / 2) ^ q := le_antisymm h1 (heq ▸ h2)
  have heq2 : ((|u| + |v|) / 2) ^ q = (|u| ^ q + |v| ^ q) / 2 := le_antisymm h2 (heq ▸ h1)
  have habs_eq : |u| = |v| := by
    by_contra hne
    have hsc := (strictConvexOn_rpow hq).2
      (Set.mem_Ici.mpr (abs_nonneg u))
      (Set.mem_Ici.mpr (abs_nonneg v))
      hne
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hlt : ((|u| + |v|) / 2) ^ q < (|u| ^ q + |v| ^ q) / 2 := by
      simpa [smul_eq_mul, div_eq_inv_mul, mul_add] using hsc
    linarith
  have habs_add : |(u + v) / 2| = (|u| + |v|) / 2 := by
    by_contra hne
    have hlt_base : |(u + v) / 2| < (|u| + |v|) / 2 := by
      refine lt_of_le_of_ne ?_ hne
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le u v) (by norm_num)
    have hlt := Real.rpow_lt_rpow (abs_nonneg _) hlt_base hq0
    linarith
  rcases abs_eq_abs.mp habs_eq with rfl | rfl
  · rfl
  · simp only [neg_add_cancel, zero_div, abs_zero, abs_neg] at habs_add
    have : |v| = 0 := by linarith
    simp [abs_eq_zero.mp this]

lemma lp_strict_convex_unit {α : Type} {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p < ⊤) {a b : lp (fun _ : α => ℝ) p}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a + b‖ = 2) : a = b := by
  have hq : 1 < p.toReal := by
    have h1 : (1 : ENNReal).toReal < p.toReal :=
      ENNReal.toReal_strict_mono hp_top.ne hp1
    simpa using h1
  have hq0 : 0 < p.toReal := by linarith
  have hq_ne : p.toReal ≠ 0 := hq0.ne'
  have hnorm_a : ‖a‖ ^ p.toReal = ∑' i, |a i| ^ p.toReal := by
    rw [lp.norm_eq_tsum_rpow hq0, one_div, Real.rpow_inv_rpow
      (tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg (a i)) _) hq_ne]
    simp [Real.norm_eq_abs]
  have hnorm_b : ‖b‖ ^ p.toReal = ∑' i, |b i| ^ p.toReal := by
    rw [lp.norm_eq_tsum_rpow hq0, one_div, Real.rpow_inv_rpow
      (tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg (b i)) _) hq_ne]
    simp [Real.norm_eq_abs]
  let m : lp (fun _ : α => ℝ) p := (1 / 2 : ℝ) • (a + b)
  have hm_norm : ‖m‖ = 1 := by
    change ‖(1 / 2 : ℝ) • (a + b)‖ = 1
    rw [norm_smul, hab]
    norm_num
  have hm_apply : ∀ i : α, |m i| = |a i + b i| / 2 := fun i => by
    have hi : m i = (a i + b i) / 2 := by
      simp only [m, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hnorm_m : ‖m‖ ^ p.toReal = ∑' i, |(a i + b i) / 2| ^ p.toReal := by
    rw [lp.norm_eq_tsum_rpow hq0, one_div, Real.rpow_inv_rpow
      (tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg (m i)) _) hq_ne]
    simp [Real.norm_eq_abs, hm_apply, abs_div]
  have hsum_a : Summable (fun i => |a i| ^ p.toReal) := by
    simpa [Real.norm_eq_abs] using (lp.memℓp a).summable hq0
  have hsum_b : Summable (fun i => |b i| ^ p.toReal) := by
    simpa [Real.norm_eq_abs] using (lp.memℓp b).summable hq0
  have hsum_m : Summable (fun i => |(a i + b i) / 2| ^ p.toReal) := by
    simpa [Real.norm_eq_abs, hm_apply, abs_div] using (lp.memℓp m).summable hq0
  have hsum_avg : Summable (fun i => (|a i| ^ p.toReal + |b i| ^ p.toReal) / 2) :=
    (hsum_a.add hsum_b).div_const 2
  have htsum_eq :
      (∑' i, |(a i + b i) / 2| ^ p.toReal) =
        ∑' i, (|a i| ^ p.toReal + |b i| ^ p.toReal) / 2 := by
    have hm1 : ∑' i, |(a i + b i) / 2| ^ p.toReal = 1 := by
      rw [← hnorm_m, hm_norm, Real.one_rpow]
    have ha1 : ∑' i, |a i| ^ p.toReal = 1 := by
      rw [← hnorm_a, ha, Real.one_rpow]
    have hb1 : ∑' i, |b i| ^ p.toReal = 1 := by
      rw [← hnorm_b, hb, Real.one_rpow]
    rw [hm1, tsum_div_const, hsum_a.tsum_add hsum_b, ha1, hb1]
    norm_num
  have hdiff_eq :
      ∑' i, ((|a i| ^ p.toReal + |b i| ^ p.toReal) / 2 - |(a i + b i) / 2| ^ p.toReal) = 0 := by
    rw [hsum_avg.tsum_sub hsum_m, htsum_eq, sub_self]
  have hdiff_nonneg : ∀ i : α,
      0 ≤ (|a i| ^ p.toReal + |b i| ^ p.toReal) / 2 - |(a i + b i) / 2| ^ p.toReal :=
    fun i => sub_nonneg.mpr (scalar_strict_convex_rpow hq (a i) (b i))
  have hpt : ∀ i : α,
      (|a i| ^ p.toReal + |b i| ^ p.toReal) / 2 - |(a i + b i) / 2| ^ p.toReal = 0 := by
    intro i
    have hle := (hsum_avg.sub hsum_m).le_tsum i (fun j _ => hdiff_nonneg j)
    rw [hdiff_eq] at hle
    exact le_antisymm hle (hdiff_nonneg i)
  ext i
  exact scalar_strict_convex_rpow_eq hq (sub_eq_zero.mp (hpt i)).symm

theorem disproof : ¬ (type_of% @OMA.S_mo_360595.main) := by
  intro hmain
  rcases hmain Tripod tripod_uniquelyGeodesic with ⟨p, _, α, f, hp1, hp_top, hiso⟩
  let u : Fin 3 → lp (fun _ : α => ℝ) p := fun k => f (unitArm k) - f center
  have hnorm : ∀ k : Fin 3, ‖u k‖ = 1 := by
    intro k
    change ‖f (unitArm k) - f center‖ = 1
    rw [← dist_eq_norm, hiso.dist_eq, dist_center_unitArm]
  have hdist2 : ∀ j k : Fin 3, j ≠ k → ‖u j - u k‖ = 2 := by
    intro j k hjk
    have heq : u j - u k = f (unitArm j) - f (unitArm k) := by
      dsimp [u]; abel
    rw [heq, ← dist_eq_norm, hiso.dist_eq, dist_unitArm_ne hjk]
  have h01 : u 0 = -u 1 :=
    lp_strict_convex_unit hp1 hp_top (hnorm 0)
      (by simpa using hnorm 1) (by simpa [sub_eq_add_neg] using hdist2 0 1 (by decide))
  have h02 : u 0 = -u 2 :=
    lp_strict_convex_unit hp1 hp_top (hnorm 0)
      (by simpa using hnorm 2) (by simpa [sub_eq_add_neg] using hdist2 0 2 (by decide))
  have h12_eq : u 1 = u 2 := by
    have : -u 1 = -u 2 := h01.symm.trans h02
    exact neg_inj.mp this
  have hcontra := hdist2 1 2 (by decide)
  rw [h12_eq, sub_self, norm_zero] at hcontra
  norm_num at hcontra

end

end OMA.P_mo_360595

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360595.main) := OMA.P_mo_360595.disproof
