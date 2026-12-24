import OMAStatements.S_mo_314696
import Mathlib

namespace O14h

open Set Filter Topology OMA.S_mo_314696

theorem interp {X A B θ : ℝ} (hX : 0 ≤ X) (hA : X ≤ A) (hB : X ≤ B) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : X ≤ A ^ (1 - θ) * B ^ θ := by
  calc X = X ^ (1 - θ) * X ^ θ := by
        rw [← Real.rpow_add' hX (by norm_num : (1 - θ) + θ ≠ 0)]; simp
    _ ≤ A ^ (1 - θ) * B ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hX hA (by linarith)) (Real.rpow_le_rpow hX hB h0)
          (Real.rpow_nonneg hX _) (Real.rpow_nonneg (hX.trans hA) _)

theorem lipx {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |f (x, t) - f (y, t)| ≤ C * |x - y| := by
  have hd : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (fun z => f (z, t)) z :=
    fun z hz => (hf.1 (z, t) ⟨hz, ht⟩).1
  have hb : ∀ z ∈ Ioo a b, ‖deriv (fun z => f (z, t)) z‖ ≤ C := by
    intro z hz
    have := hf.2.2.1.1 (z, t) ⟨hz, ht⟩
    simpa [Real.norm_eq_abs, spaceDeriv] using this
  have := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hd hb hy hx
  simpa [Real.norm_eq_abs] using this

theorem lipt {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f)
    {x : ℝ} (hx : x ∈ Ioo a b) {t s : ℝ} (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) :
    |f (x, t) - f (x, s)| ≤ C * |t - s| := by
  have hd : ∀ z ∈ Ioo 0 T, DifferentiableAt ℝ (fun z => f (x, z)) z :=
    fun z hz => (hf.1 (x, z) ⟨hx, hz⟩).2.2
  have hb : ∀ z ∈ Ioo 0 T, ‖deriv (fun z => f (x, z)) z‖ ≤ C := by
    intro z hz
    have := hf.2.2.2.2.1 (x, z) ⟨hx, hz⟩
    simpa [Real.norm_eq_abs, timeDeriv] using this
  have := (convex_Ioo 0 T).norm_image_sub_le_of_norm_deriv_le hd hb hs ht
  simpa [Real.norm_eq_abs] using this

theorem key (a b T σ : ℝ) (hab : a < b) (hT : 0 < T) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (u : ℕ → ℝ × ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ n, upperBound a b T σ (σ / 2) C (u n)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → ℝ), StrictMono φ ∧
      (∃ D : ℝ, 0 ≤ D ∧ holderBound a b T σ (σ / 2) D v) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        holderBound a b T σ (σ / 2) ε (fun p => u (φ n) p - v p) := by
  set R := rectangle a b T with hR
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 T with hK
  have hRK : R ⊆ K := fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  set L : NNReal := Real.toNNReal (2 * C) with hL
  have hLc : (L : ℝ) = 2 * C := Real.coe_toNNReal _ (by linarith)
  have hlipR : ∀ n, LipschitzOnWith L (u n) R := by
    intro n
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩ ⟨q1, q2⟩ ⟨hq1, hq2⟩
    rw [hLc, Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 := lipx (hu n) hp2 hp1 hq1
    have h2 := lipt (hu n) hq1 hp2 hq2
    have h3 := abs_sub_le (u n (p1, p2)) (u n (q1, p2)) (u n (q1, q2))
    have hm1 := mul_le_mul_of_nonneg_left (le_max_left |p1 - q1| |p2 - q2|) hC
    have hm2 := mul_le_mul_of_nonneg_left (le_max_right |p1 - q1| |p2 - q2|) hC
    simp only at h1 h2 h3 ⊢
    linarith
  choose g hg hgeq using fun n => (hlipR n).extend_real
  obtain ⟨q0, hq0d⟩ : ∃ q0 : ℝ × ℝ, q0 = ((a + b) / 2, T / 2) := ⟨_, rfl⟩
  have hq0 : q0 ∈ R := by
    rw [hq0d]
    show (a < (a + b) / 2 ∧ (a + b) / 2 < b) ∧ (0 < T / 2 ∧ T / 2 < T)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set B := C + 2 * C * ((b - a) + T) with hBd
  have hbound : ∀ n, ∀ p ∈ K, |g n p| ≤ B := by
    intro n p hp
    have h1 : |g n q0| ≤ C := by rw [← hgeq n hq0]; exact (hu n).2.1.1 q0 hq0
    have h2 : dist (g n p) (g n q0) ≤ L * dist p q0 := (hg n).dist_le_mul p q0
    have h3 : dist p q0 ≤ (b - a) + T := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hq0d]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
      dsimp only
      apply max_le
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    rw [Real.dist_eq, hLc] at h2
    have h4 := abs_sub_abs_le_abs_sub (g n p) (g n q0)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 2 * C)
    linarith
  let F : ℕ → (BoundedContinuousFunction K ℝ) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun p => g n p.1, (hg n).continuous.comp continuous_subtype_val⟩
  have hFapp : ∀ n (p : K), F n p = g n p.1 := fun n p => rfl
  have hcomp : IsCompact (closure (Set.range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (Set.range F) ?_ ?_
    · rintro f p ⟨n, rfl⟩
      rw [hFapp]
      exact abs_le.1 (hbound n p.1 p.2)
    · have : UniformEquicontinuous (fun (c : Set.range F) => ((c : BoundedContinuousFunction K ℝ) : K → ℝ)) := by
        refine LipschitzWith.uniformEquicontinuous _ L ?_
        rintro ⟨f, n, rfl⟩
        exact LipschitzWith.of_dist_le_mul fun p q => (hg n).dist_le_mul p.1 q.1
      exact this.equicontinuous
  obtain ⟨G, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  set δ : ℕ → ℝ := fun n => dist (F (φ n)) G with hδd
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hlim
  set v : ℝ × ℝ → ℝ := fun p => if h : p ∈ K then G ⟨p, h⟩ else 0 with hvd
  have hclose : ∀ n, ∀ p ∈ R, |u (φ n) p - v p| ≤ δ n := by
    intro n p hp
    have e1 : u (φ n) p = F (φ n) ⟨p, hRK hp⟩ := by rw [hFapp]; exact hgeq _ hp
    have e2 : v p = G ⟨p, hRK hp⟩ := by simp only [hvd, dif_pos (hRK hp)]
    rw [e1, e2, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hpt : ∀ p ∈ R, Tendsto (fun n => u (φ n) p) atTop (𝓝 (v p)) := by
    intro p hp
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hδ
    rw [Real.dist_eq]; exact hclose n p hp
  have hvb : ∀ p ∈ R, |v p| ≤ C := fun p hp =>
    le_of_tendsto' ((hpt p hp).abs) (fun n => (hu (φ n)).2.1.1 p hp)
  have hvx : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      |v (x, t) - v (y, t)| ≤ C * |x - y| ^ σ := fun x hx y hy t ht =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hy, ht⟩)).abs)
      (fun n => (hu (φ n)).2.1.2.1 x hx y hy t ht)
  have hvt : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      |v (x, t) - v (x, s)| ≤ C * |t - s| ^ (σ / 2) := fun x hx t ht s hs =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hx, hs⟩)).abs)
      (fun n => (hu (φ n)).2.1.2.2 x hx t ht s hs)
  have hvlx : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      |v (x, t) - v (y, t)| ≤ C * |x - y| := fun x hx y hy t ht =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hy, ht⟩)).abs)
      (fun n => lipx (hu (φ n)) ht hx hy)
  have hvlt : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      |v (x, t) - v (x, s)| ≤ C * |t - s| := fun x hx t ht s hs =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hx, hs⟩)).abs)
      (fun n => lipt (hu (φ n)) hx ht hs)
  refine ⟨φ, v, hφ, ⟨C, hC, hvb, hvx, hvt⟩, ?_⟩
  intro ε hε
  have t1 : Tendsto (fun n => (2 * δ n) ^ (1 - σ) * (2 * C) ^ σ) atTop (𝓝 0) := by
    have := ((hδ.const_mul 2).rpow_const (Or.inr (by linarith : (0:ℝ) ≤ 1 - σ))).mul_const
      ((2 * C) ^ σ)
    simpa [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)] using this
  have t2 : Tendsto (fun n => (2 * δ n) ^ (1 - σ / 2) * (2 * C) ^ (σ / 2)) atTop (𝓝 0) := by
    have := ((hδ.const_mul 2).rpow_const (Or.inr (by linarith : (0:ℝ) ≤ 1 - σ / 2))).mul_const
      ((2 * C) ^ (σ / 2))
    simpa [Real.zero_rpow (by linarith : (1 - σ / 2) ≠ 0)] using this
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hδ.eventually (gt_mem_nhds hε)).and
    ((t1.eventually (gt_mem_nhds hε)).and (t2.eventually (gt_mem_nhds hε))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e0, e1, e2⟩ := hN n hn
  refine ⟨fun p hp => (hclose n p hp).trans e0.le, ?_, ?_⟩
  · intro x hx y hy t ht
    show |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤ ε * |x - y| ^ σ
    have hX1 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤ 2 * δ n := by
      have h1 := hclose n (x, t) ⟨hx, ht⟩
      have h2 := hclose n (y, t) ⟨hy, ht⟩
      have h3 := abs_sub (u (φ n) (x, t) - v (x, t)) (u (φ n) (y, t) - v (y, t))
      linarith
    have hX2 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤
        (2 * C) * |x - y| := by
      have h1 := lipx (hu (φ n)) ht hx hy
      have h2 := hvlx x hx y hy t ht
      have h3 := abs_sub (u (φ n) (x, t) - u (φ n) (y, t)) (v (x, t) - v (y, t))
      have e : (u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t)) =
          (u (φ n) (x, t) - u (φ n) (y, t)) - (v (x, t) - v (y, t)) := by ring
      rw [e]; linarith
    have hI := interp (abs_nonneg _) hX1 hX2 hσ0.le hσ1.le
    rw [Real.mul_rpow (by linarith) (abs_nonneg _)] at hI
    calc _ ≤ (2 * δ n) ^ (1 - σ) * ((2 * C) ^ σ * |x - y| ^ σ) := hI
      _ = ((2 * δ n) ^ (1 - σ) * (2 * C) ^ σ) * |x - y| ^ σ := by ring
      _ ≤ ε * |x - y| ^ σ :=
          mul_le_mul_of_nonneg_right e1.le (Real.rpow_nonneg (abs_nonneg _) _)
  · intro x hx t ht s hs
    show |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤ ε * |t - s| ^ (σ / 2)
    have hX1 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤ 2 * δ n := by
      have h1 := hclose n (x, t) ⟨hx, ht⟩
      have h2 := hclose n (x, s) ⟨hx, hs⟩
      have h3 := abs_sub (u (φ n) (x, t) - v (x, t)) (u (φ n) (x, s) - v (x, s))
      linarith
    have hX2 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤
        (2 * C) * |t - s| := by
      have h1 := lipt (hu (φ n)) hx ht hs
      have h2 := hvlt x hx t ht s hs
      have h3 := abs_sub (u (φ n) (x, t) - u (φ n) (x, s)) (v (x, t) - v (x, s))
      have e : (u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s)) =
          (u (φ n) (x, t) - u (φ n) (x, s)) - (v (x, t) - v (x, s)) := by ring
      rw [e]; linarith
    have hI := interp (θ := σ / 2) (abs_nonneg _) hX1 hX2 (by linarith) (by linarith)
    rw [Real.mul_rpow (by linarith) (abs_nonneg _)] at hI
    calc _ ≤ (2 * δ n) ^ (1 - σ / 2) * ((2 * C) ^ (σ / 2) * |t - s| ^ (σ / 2)) := hI
      _ = ((2 * δ n) ^ (1 - σ / 2) * (2 * C) ^ (σ / 2)) * |t - s| ^ (σ / 2) := by ring
      _ ≤ ε * |t - s| ^ (σ / 2) :=
          mul_le_mul_of_nonneg_right e2.le (Real.rpow_nonneg (abs_nonneg _) _)

end O14h

theorem OMA.solution : type_of% @OMA.S_mo_314696.main := by
  intro a b T σ hab hT hσ0 hσ1 u C hC hu
  exact O14h.key a b T σ hab hT hσ0 hσ1 u C hC hu
