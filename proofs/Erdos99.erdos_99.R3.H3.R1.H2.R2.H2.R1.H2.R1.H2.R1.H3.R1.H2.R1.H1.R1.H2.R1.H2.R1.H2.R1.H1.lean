import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# A relaxed pop contracts the open chain (`Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`)

A unit pair of two diametral points is an edge of the convex hull (Lemma E). Hence the
deleted diametral point, being strictly exposed, would have to carry stress
(`exposed_active` from the reduction file), which it cannot. So no stress survives on the
open chain, and the strict alternative gives a contracting motion.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace L2popLean

open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-- Lemma E (supporting-line form). -/
def LemmaE : Prop :=
  ∀ A : Finset ℝ², let D := diam (A : Set ℝ²)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → 2 ≤ D →
  ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (∃ p' ∈ A, dist p p' = D) → (∃ q' ∈ A, dist q q' = D) →
  ∃ u : ℝ², inner ℝ u p = inner ℝ u q ∧ ∀ r ∈ A, r ≠ p → r ≠ q → inner ℝ u r < inner ℝ u p

theorem lemmaE : LemmaE := by
  intro A D hsep hD p hp q hq hpq hp' hq'
  obtain ⟨p', hp'A, hpp'⟩ := hp'
  have hp'p : p' ≠ p := by
    intro h
    rw [h, dist_self] at hpp'
    linarith
  have hp'q : p' ≠ q := by
    intro h
    rw [h, hpq] at hpp'
    linarith
  let k : ℝ := (q 0 - p 0) * (p' 1 - p 1) - (q 1 - p 1) * (p' 0 - p 0)
  refine ⟨WithLp.toLp 2 ![k * (q 1 - p 1), -(k * (q 0 - p 0))], ?_, ?_⟩
  · rw [inner_coord, inner_coord]
    simp
    ring
  · intro r hr hrp hrq
    have h := side A hsep hD p q hp hq hpq ⟨p', hp'A, hpp'⟩ hq' r p' hr hp'A hrp hrq hp'p hp'q
    rw [inner_coord, inner_coord]
    simp
    nlinarith [h]

-- ## Gordan alternative for the chain

/-- Either a velocity field strictly opens all unit pairs and strictly shortens all pairs at
distance `D` inside `W`, or `W` carries a nonzero nonnegative stress in equilibrium. -/
lemma alt (W : Finset ℝ²) (D : ℝ) (hD : D ≠ 1) :
    (∃ w : ℝ² → ℝ², (∀ p ∈ W, ∀ q ∈ W, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
      (∀ p ∈ W, ∀ q ∈ W, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0)) ∨
    (∃ β : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ β p q ∧ β p q = β q p) ∧
      (∀ p q, β p q ≠ 0 → p ∈ W ∧ q ∈ W ∧ (dist p q = 1 ∨ dist p q = D)) ∧
      (∃ p q, β p q ≠ 0) ∧
      ∀ v ∈ W, ∀ X : ℝ²,
        ∑ q ∈ W, β v q * ((if dist v q = 1 then (1 : ℝ) else -1) * ⟪v - q, X⟫_ℝ) = 0) := by
  classical
  let E := (W ×ˢ W).filter (fun z => dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D)
  let σ (z : ℝ² × ℝ²) : ℝ := if dist z.1 z.2 = 1 then 1 else -1
  let R : (ℝ² → ℝ²) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w e => σ e.1 * ⟪e.1.1 - e.1.2, w e.1.1 - w e.1.2⟫_ℝ
      map_add' := by
        intro a b
        funext e
        simp only [Pi.add_apply]
        rw [show a e.1.1 + b e.1.1 - (a e.1.2 + b e.1.2) =
          (a e.1.1 - a e.1.2) + (b e.1.1 - b e.1.2) by abel, inner_add_right, mul_add]
      map_smul' := by
        intro a b
        funext e
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [← smul_sub, inner_smul_right]
        ring }
  rcases OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.gordan R with
    ⟨w, hw⟩ | ⟨s0, hs0, ⟨e0, he0⟩, hwork⟩
  · left
    refine ⟨w, ?_, ?_⟩
    · intro p hp q hq h
      have h' := hw ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, Or.inl h⟩⟩
      simpa [R, σ, h] using h'
    · intro p hp q hq h
      have h' := hw ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, Or.inr h⟩⟩
      have hne : dist p q ≠ 1 := by
        rw [h]
        exact hD
      simpa [R, σ, hne] using h'
  right
  let b (z : ℝ² × ℝ²) : ℝ := if h : z ∈ E then s0 ⟨z, h⟩ else 0
  let β (p q : ℝ²) := b (p, q) + b (q, p)
  have hbn (z : ℝ² × ℝ²) : 0 ≤ b z := by
    by_cases hz : z ∈ E <;> simp [b, hz, hs0]
  have hbs (z : ℝ² × ℝ²) (h : b z ≠ 0) : z ∈ E := by
    by_contra hn
    simp [b, hn] at h
  have hσ (p q : ℝ²) : σ (p, q) = σ (q, p) := by simp [σ, dist_comm]
  have hEmem (z : ℝ² × ℝ²) (hz : z ∈ E) :
      z.1 ∈ W ∧ z.2 ∈ W ∧ (dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D) := by
    obtain ⟨hpq, hd⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_product.mp hpq).1, (Finset.mem_product.mp hpq).2, hd⟩
  refine ⟨β, fun p q => ⟨add_nonneg (hbn _) (hbn _), add_comm _ _⟩, ?_, ?_, ?_⟩
  · intro p q hn
    by_cases h : b (p, q) = 0
    · have h2 : b (q, p) ≠ 0 := by simpa [β, h] using hn
      obtain ⟨h1, h2', h3⟩ := hEmem _ (hbs _ h2)
      exact ⟨h2', h1, by simpa [dist_comm] using h3⟩
    · exact hEmem _ (hbs _ h)
  · exact ⟨e0.1.1, e0.1.2, (add_pos_of_pos_of_nonneg
      (by simpa [b, e0.property] using he0) (hbn _)).ne'⟩
  · intro v hv X
    let w : ℝ² → ℝ² := fun x => if x = v then X else 0
    have hsum : ∑ a ∈ W, ∑ q ∈ W, b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) = 0 := by
      let g (z : ℝ² × ℝ²) := b z * (σ z * ⟪z.1 - z.2, w z.1 - w z.2⟫_ℝ)
      have hh : ∑ e : E, g e.val = 0 := by
        simpa [g, b, R] using hwork w
      rw [← Finset.sum_product']
      change ∑ z ∈ W ×ˢ W, g z = 0
      rw [← Finset.sum_filter_of_ne (p := fun z : ℝ² × ℝ² =>
        dist z.1 z.2 = 1 ∨ dist z.1 z.2 = D)]
      · change ∑ z ∈ E, g z = 0
        rw [← Finset.sum_attach]
        simpa only [Finset.univ_eq_attach] using hh
      · intro z hz hne
        have hmem : z ∈ E := hbs z (fun he => hne (by simp [g, he]))
        exact (Finset.mem_filter.mp hmem).2
    have hterm (a q : ℝ²) : b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) =
        (if a = v then b (a, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) else 0) +
        (if q = v then b (a, q) * (σ (v, a) * ⟪v - a, X⟫_ℝ) else 0) := by
      by_cases ha : a = v <;> by_cases hq : q = v
      · subst a
        subst q
        simp [w]
      · subst a
        simp [w, hq]
      · subst q
        have hwa : w a = 0 := by simp [w, ha]
        have hwv : w v = X := by simp [w]
        rw [hwa, hwv, if_neg ha, if_pos rfl, zero_add, zero_sub, inner_neg_right,
          ← inner_neg_left, neg_sub, hσ a v]
      · simp [w, ha, hq]
    have ht : ∑ a ∈ W, ∑ q ∈ W, b (a, q) * (σ (a, q) * ⟪a - q, w a - w q⟫_ℝ) =
        ∑ q ∈ W, β v q * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
      simp only [hterm, Finset.sum_add_distrib]
      have hrow : ∑ a ∈ W, ∑ q ∈ W,
          (if a = v then b (a, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) else 0) =
          ∑ q ∈ W, b (v, q) * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq', hv]
      have hcol : ∑ a ∈ W, ∑ q ∈ W,
          (if q = v then b (a, q) * (σ (v, a) * ⟪v - a, X⟫_ℝ) else 0) =
          ∑ q ∈ W, b (q, v) * (σ (v, q) * ⟪v - q, X⟫_ℝ) := by
        simp [Finset.sum_ite_eq', hv]
      rw [hrow, hcol, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by
        dsimp [β]
        ring
    change ∑ q ∈ W, β v q * (σ (v, q) * ⟪v - q, X⟫_ℝ) = 0
    rw [← ht, hsum]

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

-- ## The open-chain theorem without window, stress and bound on the size of S

def L2popE : Prop :=
  ∀ A : Finset ℝ², let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → 2 ≤ D →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ S ⊆ V, S.Nonempty ∧ ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  ∃ B : Finset ℝ², B.card = A.card ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
    diam (B : Set ℝ²) < D

theorem l2popE : L2popE := by
  classical
  intro A D V hsep hD _ hpop
  obtain ⟨S, hSV, hSne, T, hTc, hT1, hTW, hTD⟩ := hpop
  obtain ⟨s0, hs0S⟩ := hSne
  obtain ⟨hs0A, s0', hs0'A, hs00⟩ := Finset.mem_filter.mp (hSV hs0S)
  have hWA : V \ S ⊆ A := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hWV : ∀ v ∈ V \ S, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  have hD2 : (2 : ℝ) ≤ diam (A : Set ℝ²) := hD
  have hD1 : diam (A : Set ℝ²) ≠ 1 := by
    intro h
    rw [h] at hD2
    norm_num at hD2
  rcases alt (V \ S) (diam (A : Set ℝ²)) hD1 with ⟨w, hw1, hwD⟩ | ⟨β, hβ, hβs, hβne, heq⟩
  · obtain ⟨B, hBc, hBs, hBd⟩ := small_step (V \ S) T (diam (A : Set ℝ²)) (by linarith)
      (fun p hp q hq hne => hsep p (hWA hp) q (hWA hq) hne)
      (fun p hp q hq => dist_le_diam_of_mem A.finite_toSet.isBounded (hWA hp) (hWA hq))
      hT1 hTW hTD w hw1 hwD
    refine ⟨B, ?_, hBs, hBd⟩
    have c1 := Finset.card_sdiff_add_card_eq_card hSV
    have c2 := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) A)
    rw [hBc, hTc]
    change (V \ S).card + ((A \ V).card + S.card) = A.card
    change (A \ V).card + V.card = A.card at c2
    omega
  · -- the deleted point `s0` is strictly exposed, so it would have to carry stress
    obtain ⟨q, hq⟩ := exposed_active A (V \ S) hsep hD2 hWA hWV β hβ hβs heq hβne s0 hs0A
      _ _ (expose_all A s0 s0' hs0'A hs00)
    exact absurd (hβs s0 q hq).1 (fun h => (Finset.mem_sdiff.mp h).2 hs0S)

end L2popLean

theorem OMA.solution :
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 65] with n hn
  intro A hcard D V hsep hrim hpop
  obtain ⟨S, hSV, hSne, T, hT⟩ := hpop
  have hD2 : 2 ≤ D :=
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.diam_ge_two A (by omega) hsep
  simpa [hcard] using L2popLean.l2popE A hsep hD2 hrim ⟨S, hSV.subset, hSne, T, hT⟩
