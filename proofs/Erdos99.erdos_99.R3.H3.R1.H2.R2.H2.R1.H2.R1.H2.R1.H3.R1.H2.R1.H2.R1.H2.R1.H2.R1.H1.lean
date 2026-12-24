import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Proof of `DeepRimPop` (`B12.H1`): a relaxed k-pop contracts the open pin chain

Deleting a nonempty subset `S ⊆ V` of diametral pins leaves an open chain `V \ S` that
cannot support a nonzero nonnegative equilibrium stress (by `exposed_active`, any deleted
strictly exposed pin `s0 ∈ S` would have to carry nonzero stress). Gordan's alternative
(`alt`) then gives a velocity field on `V \ S` strictly opening all remaining unit rim edges
and shortening all remaining diameters, while the replacement interior `T` stays fixed.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace DeepRimPopProof

open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- ## The small step

lemma small_step (W T : Finset ℝ²) (D : ℝ) (hD : 1 < D)
    (hW1 : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → 1 ≤ dist p q)
    (hWD : ∀ p ∈ W, ∀ q ∈ W, dist p q ≤ D)
    (hT1 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t)
    (hTW : ∀ t ∈ T, ∀ v ∈ W, 1 < dist t v)
    (hTD : ∀ t ∈ T, ∀ y ∈ W ∪ T, dist t y < D)
    (w : ℝ² → ℝ²)
    (hw1 : ∀ p ∈ W, ∀ q ∈ W, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ)
    (hwD : ∀ p ∈ W, ∀ q ∈ W, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0) :
    ∃ B : Finset ℝ², B.card = W.card + T.card ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D := by
  classical
  let w' : ℝ² → ℝ² := fun x => if x ∈ W then w x else 0
  let f (t : ℝ) (p : ℝ²) := p + t • w' p
  have hdisj : Disjoint W T := by
    rw [Finset.disjoint_left]
    intro x hxW hxT
    have h := hTW x hxT x hxW
    rw [dist_self] at h
    linarith
  have hC1 : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hxW | hxT <;>
      rcases Finset.mem_union.mp hy with hyW | hyT
    · exact hW1 x hxW y hyW hne
    · rw [dist_comm]
      exact (hTW y hyT x hxW).le
    · exact (hTW x hxT y hyW).le
    · exact hT1 x hxT y hyT hne
  have hCD : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y ≤ D := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxW | hxT
    · rcases Finset.mem_union.mp hy with hyW | hyT
      · exact hWD x hxW y hyW
      · rw [dist_comm]
        exact (hTD y hyT x hx).le
    · exact (hTD x hxT y hy).le
  have hunit : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y = 1 →
      (x ∈ W ∧ y ∈ W) ∨ (x ∉ W ∧ y ∉ W) := by
    intro x hx y hy h
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · exact Or.inl ⟨hxW, hyW⟩
    · have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_left hyW
      have h' := hTW y hyT x hxW
      rw [dist_comm, h] at h'
      exact absurd h' (lt_irrefl _)
    · have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left hxW
      have h' := hTW x hxT y hyW
      rw [h] at h'
      exact absurd h' (lt_irrefl _)
    · exact Or.inr ⟨hxW, hyW⟩
  have hdiamW : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist x y = D → x ∈ W ∧ y ∈ W := by
    intro x hx y hy h
    constructor
    · by_contra hxW
      have hxT : x ∈ T := (Finset.mem_union.mp hx).resolve_left hxW
      have h' := hTD x hxT y hy
      rw [h] at h'
      exact lt_irrefl _ h'
    · by_contra hyW
      have hyT : y ∈ T := (Finset.mem_union.mp hy).resolve_left hyW
      have h' := hTD y hyT x hx
      rw [dist_comm, h] at h'
      exact lt_irrefl _ h'
  have hcont (p q : ℝ²) : Continuous (fun t => dist (f t p) (f t q)) := by
    dsimp [f]
    fun_prop
  have hev1 : ∀ z ∈ ((W ∪ T) ×ˢ (W ∪ T)).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hevD : ∀ z ∈ ((W ∪ T) ×ˢ (W ∪ T)).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hsq (t : ℝ) (p q : ℝ²) (hp : p ∈ W) (hq : q ∈ W) :
      dist (f t p) (f t q) ^ 2 =
        dist p q ^ 2 + 2 * t * ⟪p - q, w p - w q⟫_ℝ + t ^ 2 * ‖w p - w q‖ ^ 2 := by
    have hh : f t p - f t q = (p - q) + t • (w p - w q) := by
      simp only [f, w', hp, hq, if_true]
      rw [smul_sub]
      abel
    rw [dist_eq_norm, hh, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← dist_eq_norm]
    ring
  have hevDD : ∀ z ∈ (W ×ˢ W).filter (fun z => dist z.1 z.2 = D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    obtain ⟨hzW, hzD⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hzW
    have hc := hwD z.1 hz1 z.2 hz2 hzD
    have hδ : 0 < -2 * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ / (‖w z.1 - w z.2‖ ^ 2 + 1) :=
      div_pos (by linarith) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have h1 : t * (‖w z.1 - w z.2‖ ^ 2 + 1) < -2 * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ :=
      (lt_div_iff₀ (by positivity)).mp ht.2
    have h2 := hsq t z.1 z.2 hz1 hz2
    rw [hzD] at h2
    have h3 : dist (f t z.1) (f t z.2) ^ 2 < D ^ 2 := by
      nlinarith [mul_pos ht.1 (sub_pos.mpr h1), sq_nonneg t]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h3
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, htD, htDD⟩ := (ht0.and (((Filter.eventually_all_finset _).mpr hev1).and
    (((Filter.eventually_all_finset _).mpr hevD).and
      ((Filter.eventually_all_finset _).mpr hevDD)))).exists
  have hfixW (x : ℝ²) (hx : x ∉ W) : f t x = x := by simp [f, w', hx]
  have hstrict1 (x : ℝ²) (hx : x ∈ W) (y : ℝ²) (hy : y ∈ W) (h : dist x y = 1) :
      1 < dist (f t x) (f t y) := by
    have h2 := hsq t x y hx hy
    rw [h] at h2
    have hpos := hw1 x hx y hy h
    nlinarith [mul_pos ht hpos, mul_nonneg (sq_nonneg t) (sq_nonneg ‖w x - w y‖),
      dist_nonneg (x := f t x) (y := f t y)]
  have hsep' : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, x ≠ y → 1 ≤ dist (f t x) (f t y) := by
    intro x hx y hy hne
    rcases (hC1 x hx y hy hne).lt_or_eq with h | h
    · exact (ht1 (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)).le
    · rcases hunit x hx y hy h.symm with ⟨hxW, hyW⟩ | ⟨hxW, hyW⟩
      · exact (hstrict1 x hxW y hyW h.symm).le
      · rw [hfixW x hxW, hfixW y hyW, ← h]
  have hlt' : ∀ x ∈ W ∪ T, ∀ y ∈ W ∪ T, dist (f t x) (f t y) < D := by
    intro x hx y hy
    rcases (hCD x hx y hy).lt_or_eq with h | h
    · exact htD (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
    · obtain ⟨hxW, hyW⟩ := hdiamW x hx y hy h
      exact htDD (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxW, hyW⟩, h⟩)
  have hinj : Set.InjOn (f t) ((W ∪ T : Finset ℝ²) : Set ℝ²) := by
    intro p hp q hq he
    by_contra hn
    have h := hsep' p hp q hq hn
    rw [he, dist_self] at h
    norm_num at h
  refine ⟨(W ∪ T).image (f t), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj]
  · intro p hp q hq hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    exact hsep' x hx y hy (fun he => hn (congrArg (f t) he))
  · by_cases hne : ((W ∪ T).image (f t)).Nonempty
    · obtain ⟨⟨x, y⟩, hxy, hm⟩ := Finset.exists_max_image
        (((W ∪ T).image (f t)) ×ˢ ((W ∪ T).image (f t))) (fun z => dist z.1 z.2)
        (hne.product hne)
      have h1 : diam (((W ∪ T).image (f t) : Finset ℝ²) : Set ℝ²) ≤ dist x y :=
        Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
          hm (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact h1.trans_lt (hlt' x' hx' y' hy')
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty, Metric.diam_empty]
      linarith


end DeepRimPopProof

theorem OMA.solution :
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop 65] with n hn
  intro A hcard D V hsep hpop
  obtain ⟨S, hSV, hSne, -, T, hTc, hT1, hTW, hTD⟩ := hpop
  obtain ⟨s0, hs0S⟩ := hSne
  obtain ⟨hs0A, s0', hs0'A, hs00⟩ := Finset.mem_filter.mp (hSV hs0S)
  have hWA : V \ S ⊆ A := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hWV : ∀ v ∈ V \ S, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have hD2 : (2 : ℝ) ≤ diam (A : Set ℝ²) :=
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.diam_ge_two A (by omega) hsep
  have hD1 : diam (A : Set ℝ²) ≠ 1 := by linarith
  rcases OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.alt
      (V \ S) (diam (A : Set ℝ²)) hD1 with ⟨w, hw1, hwD⟩ | ⟨β, hβ, hβs, hβne, heq⟩
  · obtain ⟨B, hBc, hBs, hBd⟩ := DeepRimPopProof.small_step (V \ S) T (diam (A : Set ℝ²)) (by linarith)
      (fun p hp q hq hne => hsep p (hWA hp) q (hWA hq) hne)
      (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded (hWA hp) (hWA hq))
      hT1 hTW hTD w hw1 hwD
    refine ⟨B, ?_, hBs, hBd⟩
    have c1 := Finset.card_sdiff_add_card_eq_card hSV
    have c2 := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) A)
    rw [hBc, hTc]
    change (V \ S).card + ((A \ V).card + S.card) = n
    change (A \ V).card + V.card = A.card at c2
    omega
  · obtain ⟨q, hq⟩ := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.exposed_active
      A (V \ S) hsep hD2 hWA hWV β hβ hβs heq hβne s0 hs0A _ _
      (OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.expose_all A s0 s0' hs0'A hs00)
    exact absurd (hβs s0 q hq).1 (fun h => (Finset.mem_sdiff.mp h).2 hs0S)
