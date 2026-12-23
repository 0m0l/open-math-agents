import OMAReductions.R_mo_460882_R1

-- Step mo-460882.R1.H2: hypothesis H2 of reduction mo-460882.R1
-- Credit: @scipher888

open Metric Filter Topology OMA.S_mo_460882

theorem OMA.solution : OMA.R_mo_460882_R1.H2 := by
  intro P hP C hC happrox
  obtain ⟨p₀, hp₀⟩ := hP
  have hfn : ∀ n : ℕ, ∃ f : P2 ≃ᵢ P2, ∀ p ∈ P, ∃ c ∈ C, dist (f p) c ≤ 1 / ((n : ℝ) + 1) :=
    fun n => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  choose f hf using hfn
  -- Translate each f n to a linear isometry L n with L n x = f n x - f n 0
  let L : ℕ → (P2 ≃ₗᵢ[ℝ] P2) := fun n =>
    ((f n).trans (IsometryEquiv.addRight (-(f n 0)))).toRealLinearIsometryEquivOfMapZero
      (by simp)
  have hL_apply : ∀ n x, L n x = f n x - f n 0 := fun n x => by
    simp [L, sub_eq_add_neg]
  have hf_eq : ∀ n x, f n x = L n (x - p₀) + f n p₀ := fun n x => by
    rw [map_sub, hL_apply, hL_apply]
    abel
  -- Bound f n p₀ in a compact closed ball
  obtain ⟨R, hCR⟩ := hC.isBounded.subset_closedBall (0 : P2)
  have hfp₀_mem : ∀ n, f n p₀ ∈ closedBall (0 : P2) (R + 1) := by
    intro n
    obtain ⟨c, hcC, hdist⟩ := hf n p₀ hp₀
    have hc_le : dist c (0 : P2) ≤ R := mem_closedBall.mp (hCR hcC)
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact mem_closedBall.mpr (by linarith [dist_triangle (f n p₀) c 0])
  -- Standard basis of P2 = EuclideanSpace ℝ (Fin 2)
  let e₀ : P2 := EuclideanSpace.single 0 1
  let e₁ : P2 := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he_inner : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hdecomp : ∀ x : P2, x = x 0 • e₀ + x 1 • e₁ := by
    intro x
    ext i
    fin_cases i <;> simp [e₀, e₁]
  -- Package (L n e₀, L n e₁, f n p₀) in a compact product of closed balls
  let K : Set (P2 × P2 × P2) :=
    closedBall (0 : P2) 1 ×ˢ (closedBall (0 : P2) 1 ×ˢ closedBall (0 : P2) (R + 1))
  have hKcomp : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let seq : ℕ → P2 × P2 × P2 := fun n => (L n e₀, L n e₁, f n p₀)
  have hseq_mem : ∀ n, seq n ∈ K := by
    intro n
    refine ⟨?_, ?_, hfp₀_mem n⟩
    · rw [mem_closedBall_zero_iff, (L n).norm_map, he₀_norm]
    · rw [mem_closedBall_zero_iff, (L n).norm_map, he₁_norm]
  obtain ⟨⟨u₀, u₁, v₀⟩, _, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hseq_mem
  have hu₀_lim : Tendsto (fun n => L (φ n) e₀) atTop (𝓝 u₀) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hu₁_lim : Tendsto (fun n => L (φ n) e₁) atTop (𝓝 u₁) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_lim
  have hv₀_lim : Tendsto (fun n => f (φ n) p₀) atTop (𝓝 v₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_lim
  -- Orthonormality of (u₀, u₁)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have h1 : Tendsto (fun n => ‖L (φ n) e₀‖) atTop (𝓝 ‖u₀‖) := hu₀_lim.norm
    have h2 : (fun n => ‖L (φ n) e₀‖) = fun _ => (1 : ℝ) := by
      ext n; rw [(L (φ n)).norm_map, he₀_norm]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu₁_norm : ‖u₁‖ = 1 := by
    have h1 : Tendsto (fun n => ‖L (φ n) e₁‖) atTop (𝓝 ‖u₁‖) := hu₁_lim.norm
    have h2 : (fun n => ‖L (φ n) e₁‖) = fun _ => (1 : ℝ) := by
      ext n; rw [(L (φ n)).norm_map, he₁_norm]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu_inner : inner ℝ u₀ u₁ = 0 := by
    have h1 : Tendsto (fun n => inner ℝ (L (φ n) e₀) (L (φ n) e₁)) atTop (𝓝 (inner ℝ u₀ u₁)) :=
      hu₀_lim.inner hu₁_lim
    have h2 : (fun n => inner ℝ (L (φ n) e₀) (L (φ n) e₁)) = fun _ => (0 : ℝ) := by
      ext n; rw [(L (φ n)).inner_map_map, he_inner]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu_inner' : inner ℝ u₁ u₀ = 0 := by rw [real_inner_comm, hu_inner]
  -- Build limit linear isometry L_lim x = x 0 • u₀ + x 1 • u₁
  let L_map : P2 →ₗ[ℝ] P2 :=
    { toFun := fun x => x 0 • u₀ + x 1 • u₁
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hL_norm : ∀ x : P2, ‖L_map x‖ = ‖x‖ := by
    intro x
    have hsq : ‖L_map x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, show L_map x = x 0 • u₀ + x 1 • u₁ from rfl]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hu₀_norm, hu₁_norm, hu_inner, hu_inner']
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (L_map x), norm_nonneg x]
  let L_iso : P2 →ₗᵢ[ℝ] P2 := ⟨L_map, hL_norm⟩
  let L_equiv : P2 ≃ₗᵢ[ℝ] P2 := L_iso.toLinearIsometryEquiv rfl
  let f_lim : P2 ≃ᵢ P2 :=
    (IsometryEquiv.addRight (-p₀)).trans (L_equiv.toIsometryEquiv.trans (IsometryEquiv.addRight v₀))
  refine ⟨f_lim, fun p hp => ?_⟩
  -- Show f (φ n) p → f_lim p
  have hf_lim : Tendsto (fun n => f (φ n) p) atTop (𝓝 (f_lim p)) := by
    have h1 : ∀ n, f (φ n) p = (p - p₀) 0 • L (φ n) e₀ + (p - p₀) 1 • L (φ n) e₁ + f (φ n) p₀ := by
      intro n
      rw [hf_eq]
      congr 1
      conv_lhs => rw [hdecomp (p - p₀)]
      rw [map_add, map_smul, map_smul]
    have h2 : f_lim p = (p - p₀) 0 • u₀ + (p - p₀) 1 • u₁ + v₀ := by
      simp [f_lim, L_equiv, L_iso, L_map, sub_eq_add_neg]
    rw [show (fun n => f (φ n) p) = _ from funext h1, h2]
    exact ((hu₀_lim.const_smul _).add (hu₁_lim.const_smul _)).add hv₀_lim
  -- Choose c_n ∈ C with dist (f (φ n) p) c_n ≤ 1 / (φ n + 1)
  have hc_ex : ∀ n, ∃ c ∈ C, dist (f (φ n) p) c ≤ 1 / ((φ n : ℝ) + 1) :=
    fun n => hf (φ n) p hp
  choose c hcC hcdist using hc_ex
  have hdist0 : Tendsto (fun n => dist (f (φ n) p) (c n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) hcdist ?_
    have hφ_top : Tendsto (fun n : ℕ => (φ n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hφ_top
  have hc_lim : Tendsto c atTop (𝓝 (f_lim p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => dist_triangle_left (c n) (f_lim p) (f (φ n) p)) ?_
    have h3 : Tendsto (fun n => dist (f (φ n) p) (c n) + dist (f (φ n) p) (f_lim p)) atTop (𝓝 (0 + 0)) :=
      hdist0.add (tendsto_iff_dist_tendsto_zero.mp hf_lim)
    simpa [dist_comm] using h3
  exact hC.isClosed.mem_of_tendsto hc_lim (Eventually.of_forall hcC)
