import OMAReductions.R_wp_sphere_packing_R3

/-!
# Four-dimensional excluded volume from bounded local configurations

Give each site the part of its open radius-two ball strictly nearer to it
than to any other site. These regions are disjoint even on ties.

Inside radius 61/50 only sites closer than 61/25 can cut the region.
Moving any one of them radially in to distance two can only enlarge
its cut. H1 bounds this single cap. The choice of radius makes the
union bound pay for 22 cuts even with the lower estimate 3.14 for π.

For the remaining sites we complete the neighbors within radius four to
a saturated configuration there. This can only decrease the region.
H2 is a stronger local geometric problem, with at most 625 sites including
the center. No uniform bound on the original cluster size is needed.
-/

namespace OMA.R_wp_sphere_packing_R3_H1_R1

open MeasureTheory Metric OMA.S_wp_sphere_packing
open OMA.R_wp_sphere_packing_R3
open scoped Classical

/-- Volume of one cap at unit offset in a ball of radius 61/50. -/
def H1 : Prop :=
  ∀ x y : (EuclideanSpace ℝ (Fin 4)), dist x y = 2 →
    volume.real {z ∈ ball x (61/50) | dist z y ≤ dist z x} ≤ 33/250

/-- A local cell estimate for saturated neighborhoods with many close sites. -/
def H2 : Prop :=
  ∀ (x : (EuclideanSpace ℝ (Fin 4))) (S : Finset (EuclideanSpace ℝ (Fin 4))), x ∈ S → IsSpherePacking 4 (↑S : Set (EuclideanSpace ℝ (Fin 4))) →
    (∀ y ∈ S, dist y x < 4) → S.card ≤ 625 →
    23 ≤ ((S.erase x).filter (fun y => dist y x < 61/25)).card →
    (∀ z ∈ ball x 4, ∃ y ∈ S, dist z y < 2) →
    8 ≤ volume.real {z ∈ ball x 2 | ∀ y ∈ S, y ≠ x → dist z x < dist z y}

theorem ball_vol (x : (EuclideanSpace ℝ (Fin 4))) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ 4 * (Real.pi ^ 2 / 2) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), vol_ball4]

private lemma size_bound (x : (EuclideanSpace ℝ (Fin 4))) (S : Finset (EuclideanSpace ℝ (Fin 4)))
    (hp : IsSpherePacking 4 (↑S : Set (EuclideanSpace ℝ (Fin 4)))) (hs : ∀ y ∈ S, dist y x < 4) :
    S.card ≤ 625 := by
  have hd : (↑S : Set (EuclideanSpace ℝ (Fin 4))).PairwiseDisjoint (fun y => ball y 1) := by
    intro y hy w hw hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h1 : dist z y < 1 := hz
    have h2 : dist z w < 1 := hz'
    linarith [hp y hy w hw hne, dist_triangle y z w, dist_comm y z]
  have sub : (⋃ y ∈ S, ball y 1) ⊆ ball x 5 := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    rw [mem_ball] at hzy ⊢
    linarith [hs y hy, dist_triangle z y x]
  have h := measureReal_mono (μ := volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), ball_vol x (by norm_num : (0 : ℝ) < 5)] at h
  simp only [ball_vol _ (by norm_num : (0 : ℝ) < 1), one_pow, one_mul,
    Finset.sum_const, nsmul_eq_mul] at h
  have h' := le_of_mul_le_mul_right h (by positivity : 0 < Real.pi ^ 2 / 2)
  norm_num at h'
  exact_mod_cast h'

private lemma complete_neighborhood (x : (EuclideanSpace ℝ (Fin 4))) (T : Finset (EuclideanSpace ℝ (Fin 4)))
    (hp : IsSpherePacking 4 (↑T : Set (EuclideanSpace ℝ (Fin 4)))) (ht : ∀ y ∈ T, dist y x < 4) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 4)), T ⊆ S ∧ IsSpherePacking 4 (↑S : Set (EuclideanSpace ℝ (Fin 4))) ∧
      (∀ y ∈ S, dist y x < 4) ∧ S.card ≤ 625 ∧
      ∀ z ∈ ball x 4, ∃ y ∈ S, dist z y < 2 := by
  let sizes : Set ℕ := {n | ∃ S : Finset (EuclideanSpace ℝ (Fin 4)), T ⊆ S ∧ IsSpherePacking 4 (↑S : Set (EuclideanSpace ℝ (Fin 4))) ∧
    (∀ y ∈ S, dist y x < 4) ∧ S.card = n}
  have bound : 625 ∈ upperBounds sizes := by
    rintro _ ⟨S, _, hS, hs, rfl⟩
    exact size_bound x S hS hs
  have ne : sizes.Nonempty := ⟨_, T, Finset.Subset.refl T, hp, ht, rfl⟩
  obtain ⟨S, hT, hS, hs, he⟩ := Nat.sSup_mem ne ⟨625, bound⟩
  refine ⟨S, hT, hS, hs, size_bound x S hS hs, ?_⟩
  intro z hz
  by_contra! hfar
  have hn : z ∉ S := fun h => by have h0 := hfar z h; norm_num at h0
  have hi : IsSpherePacking 4 (↑(insert z S) : Set (EuclideanSpace ℝ (Fin 4))) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hfar b hb
    · rw [dist_comm]
      exact hfar a ha
    · exact hS a ha b hb hab
  have hmem : (insert z S).card ∈ sizes := by
    refine ⟨_, hT.trans (Finset.subset_insert _ _), hi, ?_, rfl⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hz
    · exact hs y hy
  have hle := le_csSup (show BddAbove sizes from ⟨625, bound⟩) hmem
  rw [Finset.card_insert_of_notMem hn, he] at hle
  exact Nat.not_succ_le_self _ hle

private lemma cap_bound (h : H1) (x y : (EuclideanSpace ℝ (Fin 4))) (hd : 2 ≤ dist x y) :
    volume.real {z ∈ ball x (61/50) | dist z y ≤ dist z x} ≤ 33/250 := by
  let t := 2 / dist x y
  have hpos : 0 < dist x y := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one hpos).mpr hd
  let w := (1-t) • x + t • y
  have hw : dist x w = 2 := by
    rw [dist_comm, dist_eq_norm, show w - x = t • (y - x) by unfold w; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, ← dist_eq_norm, dist_comm y x]
    exact div_mul_cancel₀ _ hpos.ne'
  refine le_trans (measureReal_mono ?_ (measure_mono
    (show {z ∈ ball x (61/50) | dist z w ≤ dist z x} ⊆ ball x (61/50) from
      fun _ hz => hz.1) |>.trans_lt measure_ball_lt_top).ne) (h x w hw)
  rintro z ⟨hz, hzy⟩
  have hx : x ∈ closedBall z (dist z x) := by rw [mem_closedBall, dist_comm]
  have hy : y ∈ closedBall z (dist z x) := by rwa [mem_closedBall, dist_comm]
  have hw' : w ∈ closedBall z (dist z x) :=
    convex_closedBall z _ hx hy (sub_nonneg.mpr ht') ht (by ring)
  exact ⟨hz, by rwa [← dist_comm, ← mem_closedBall]⟩

private lemma local_bound (h1 : H1) (h2 : H2) (F : Finset (EuclideanSpace ℝ (Fin 4)))
    (hp : IsSpherePacking 4 (↑F : Set (EuclideanSpace ℝ (Fin 4)))) (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ F) :
    8 ≤ volume.real {z ∈ ball x 2 | ∀ y ∈ F, y ≠ x → dist z x < dist z y} := by
  let C := {z ∈ ball x 2 | ∀ y ∈ F, y ≠ x → dist z x < dist z y}
  let N := (F.erase x).filter (fun y => dist y x < 61/25)
  have fin : volume C ≠ ⊤ :=
    ((measure_mono (show C ⊆ ball x 2 from fun _ hz => hz.1)).trans_lt measure_ball_lt_top).ne
  change 8 ≤ volume.real C
  rcases Nat.lt_or_ge N.card 23 with small | large
  · let cap := fun y : (EuclideanSpace ℝ (Fin 4)) => {z ∈ ball x (61/50) | dist z y ≤ dist z x}
    have hcap : ∀ y ∈ N, volume.real (cap y) ≤ 33/250 := by
      intro y hy
      obtain ⟨hne, hyF⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hy).1
      exact cap_bound h1 x y (hp x hx y hyF hne.symm)
    have cover : ball x (61/50) ⊆ C ∪ ⋃ y ∈ N, cap y := by
      intro z hz
      have hz' := mem_ball.mp hz
      by_cases h : ∀ y ∈ F, y ≠ x → dist z x < dist z y
      · exact Or.inl ⟨mem_ball.mpr (by linarith), h⟩
      push Not at h
      obtain ⟨y, hy, hne, hcut⟩ := h
      have hnear : dist y x < 61/25 := by
        linarith [dist_triangle y z x, dist_comm y z]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨y,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hy⟩, hnear⟩, hz, hcut⟩)
    have fin' : volume (C ∪ ⋃ y ∈ N, cap y) ≠ ⊤ := by
      have sub : (C ∪ ⋃ y ∈ N, cap y) ⊆ ball x 2 := by
        rintro z (hz | hz)
        · exact hz.1
        obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.mp hz
        exact ball_subset_ball (by norm_num : (61:ℝ)/50 ≤ 2) hy.1
      exact ((measure_mono sub).trans_lt measure_ball_lt_top).ne
    have hvol : volume.real (ball x (61/50)) ≤ volume.real C + N.card * (33/250 : ℝ) := by
      refine (measureReal_mono cover fin').trans ((measureReal_union_le _ _).trans
        (add_le_add_right ((measureReal_biUnion_finset_le N cap).trans ?_) _))
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hcap
    rw [ball_vol x (by norm_num : (0:ℝ) < 61/50)] at hvol
    have hn : (N.card : ℝ) ≤ 22 := by exact_mod_cast (show N.card ≤ 22 by omega)
    have hpi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 2
    linarith
  · let T := F.filter (fun y => dist y x < 4)
    have hp' : IsSpherePacking 4 (↑T : Set (EuclideanSpace ℝ (Fin 4))) := fun a ha b hb =>
      hp a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    obtain ⟨S, hT, hS, hs, sz, sat⟩ := complete_neighborhood x T hp'
      (fun _ hy => (Finset.mem_filter.mp hy).2)
    have hxS : x ∈ S := hT (Finset.mem_filter.mpr ⟨hx, by simp⟩)
    have sub : N ⊆ (S.erase x).filter (fun y => dist y x < 61/25) := by
      intro y hy
      obtain ⟨he, hnear⟩ := Finset.mem_filter.mp hy
      obtain ⟨hne, hyF⟩ := Finset.mem_erase.mp he
      have hyS := hT (Finset.mem_filter.mpr ⟨hyF, by linarith⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hyS⟩, hnear⟩
    refine (h2 x S hxS hS hs sz (large.trans (Finset.card_le_card sub)) sat).trans
      (measureReal_mono ?_ fin)
    rintro z ⟨hz, hclose⟩
    refine ⟨hz, ?_⟩
    intro y hy hne
    by_cases h : dist y x < 4
    · exact hclose y (hT (Finset.mem_filter.mpr ⟨hy, h⟩)) hne
    · linarith [mem_ball.mp hz, dist_triangle y z x, dist_comm y z]

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R3.H1 := by
  intro h1 h2 F hp _ _
  let C := fun x : (EuclideanSpace ℝ (Fin 4)) => {z ∈ ball x 2 | ∀ y ∈ F, y ≠ x → dist z x < dist z y}
  have disj : (↑F : Set (EuclideanSpace ℝ (Fin 4))).PairwiseDisjoint C := by
    intro x hx y hy hne
    exact Set.disjoint_left.mpr fun _ h k => (h.2 y hy hne.symm).not_ge (k.2 x hx hne).le
  have meas : ∀ x ∈ F, MeasurableSet (C x) := by
    intro x _
    have eq : C x = ball x 2 ∩ ⋂ y ∈ F.erase x, {z | dist z x < dist z y} := by
      ext z
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase]
      grind
    rw [eq]
    exact measurableSet_ball.inter (MeasurableSet.biInter (F.erase x).countable_toSet
      fun y _ => (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet)
  have sub : ∀ x, C x ⊆ ball x 2 := fun _ _ hz => hz.1
  have fin : ∀ x ∈ F, volume (C x) ≠ ⊤ := fun x _ =>
    ((measure_mono (sub x)).trans_lt measure_ball_lt_top).ne
  calc
    _ = ∑ _x ∈ F, (8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ F, volume.real (C x) := Finset.sum_le_sum (local_bound h1 h2 F hp)
    _ = volume.real (⋃ x ∈ F, C x) := (measureReal_biUnion_finset disj meas fin).symm
    _ ≤ _ := measureReal_mono (Set.iUnion₂_mono fun x _ => sub x) (excluded_finite F)

end OMA.R_wp_sphere_packing_R3_H1_R1
