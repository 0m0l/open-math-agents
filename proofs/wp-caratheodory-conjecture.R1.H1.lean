import OMAReductions.R_wp_caratheodory_conjecture_R1

/-!
Proof of `wp-caratheodory-conjecture.R1.H1`: every origin-symmetric compact convex body in `ℝ³`
with `0 ∈ interior K` and `C²` boundary admits at least two distinct umbilical points.
-/

namespace OMA.P_wp_caratheodory_conjecture_R1_H1

open Set MeasureTheory Filter Topology
open scoped Classical Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S2 : Set E3 := Metric.sphere (0 : E3) 1

private lemma e3_finrank : Module.finrank ℝ E3 = 3 := by
  simp [E3]

private lemma e3_rank_gt_one : (1 : Cardinal) < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, e3_finrank]
  norm_num

private lemma mem_S2_iff {u : E3} : u ∈ S2 ↔ ‖u‖ = 1 := by
  simp [S2]

private lemma isCompact_S2 : IsCompact S2 := isCompact_sphere (0 : E3) 1

private lemma isConnected_S2 : IsConnected S2 :=
  isConnected_sphere e3_rank_gt_one (0 : E3) zero_le_one

private lemma e3_basis_det (L : E3 →L[ℝ] E3) :
    L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).det := by
  change LinearMap.det L.toLinearMap = _
  exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearMap).symm

/-- Polynomial identity impossibility: no real cubic polynomial satisfies
`P(t)² = V² (1 + t²)³` on an open interval `(-ε, ε)` when `V ≠ 0`. -/
private lemma no_cubic_sq_eq_one_add_sq_cube
    {a₀ a₁ a₂ a₃ V ε : ℝ} (hε : 0 < ε) (hV : V ≠ 0)
    (h : ∀ t : ℝ, |t| < ε →
      (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ 3) :
    False := by
  open Polynomial in
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3
  let Q : ℝ[X] := P ^ 2 - C (V ^ 2) * (1 + X ^ 2) ^ 3
  have hinf : (Set.Ioo (-ε) ε).Infinite := Set.Ioo_infinite (by linarith)
  have hroots : Set.Ioo (-ε) ε ⊆ {t : ℝ | Q.IsRoot t} := by
    intro t ht
    have habs : |t| < ε := abs_lt.mpr ht
    have heq := h t habs
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    linarith
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (hinf.mono hroots)
  have hc0 : Q.coeff 0 = 0 := by rw [hQ0]; simp
  have hc1 : Q.coeff 1 = 0 := by rw [hQ0]; simp
  have hc3 : Q.coeff 3 = 0 := by rw [hQ0]; simp
  have hc6 : Q.coeff 6 = 0 := by rw [hQ0]; simp
  have hQ_expand : Q =
      C (a₀ ^ 2 - V ^ 2)
      + C (2 * a₀ * a₁) * X
      + C (2 * a₀ * a₂ + a₁ ^ 2 - 3 * V ^ 2) * X ^ 2
      + C (2 * a₀ * a₃ + 2 * a₁ * a₂) * X ^ 3
      + C (2 * a₁ * a₃ + a₂ ^ 2 - 3 * V ^ 2) * X ^ 4
      + C (2 * a₂ * a₃) * X ^ 5
      + C (a₃ ^ 2 - V ^ 2) * X ^ 6 := by
    dsimp only [Q, P]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hQ_expand] at hc0 hc1 hc3 hc6
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Nat.reduceEqDiff, ite_true, ite_false,
    mul_zero, mul_one, add_zero, zero_add] at hc0 hc1 hc3 hc6
  have ha0 : a₀ ≠ 0 := by
    intro h0
    rw [h0] at hc0
    exact hV (by nlinarith)
  have ha1 : a₁ = 0 := by
    have : 2 * a₀ * a₁ = 0 := hc1
    rcases mul_eq_zero.mp this with h2 | h1
    · rcases mul_eq_zero.mp h2 with h2' | h0
      · norm_num at h2'
      · exact (ha0 h0).elim
    · exact h1
  rw [ha1] at hc3
  have ha3 : a₃ = 0 := by
    have : 2 * a₀ * a₃ = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h3
    · rcases mul_eq_zero.mp h2 with h2' | h0
      · norm_num at h2'
      · exact (ha0 h0).elim
    · exact h3
  rw [ha3] at hc6
  exact hV (by nlinarith)

/-- Smooth Stone-Weierstrass approximation of a continuous unit tangent field on `S²` by a
`C¹` tangent field `W` on `ℝ³ \ {0}` satisfying `⟨x, W x⟩ = 0` and `‖W x‖ = ‖x‖`. -/
private lemma smooth_tangent_field_of_continuous
    (v : E3 → E3)
    (hv_cont : ContinuousOn v S2)
    (hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ S2, ‖v u‖ = 1) :
    ∃ W : E3 → E3,
      (∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 W x) ∧
      (∀ x : E3, x ≠ 0 → inner ℝ x (W x) = 0) ∧
      (∀ x : E3, x ≠ 0 → ‖W x‖ = ‖x‖) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp isCompact_S2
  let SmoothSubalg : Subalgebra ℝ C(S2, ℝ) := {
    carrier := {g : C(S2, ℝ) | ∃ F : E3 → ℝ, ContDiff ℝ ⊤ F ∧ ∀ u : S2, F u.1 = g u}
    mul_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x * G x, hF.mul hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨F, hF, rfl_F⟩ ⟨G, hG, rfl_G⟩
      exact ⟨fun x => F x + G x, hF.add hG, fun u => by simp [rfl_F u, rfl_G u]⟩
    zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
    algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
  }
  have hsep : SmoothSubalg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hex : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    let gi : C(S2, ℝ) := ⟨fun u => u.1 i,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val⟩
    refine ⟨gi, ⟨gi, ?_, rfl⟩, hi⟩
    exact ⟨fun z => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  have hdense : SmoothSubalg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints SmoothSubalg hsep
  have happrox : ∀ i : Fin 3, ∃ F : E3 → ℝ, ContDiff ℝ ⊤ F ∧
      ∀ u ∈ S2, |F u - (v u) i| < 1 / 6 := by
    intro i
    let vi : C(S2, ℝ) := ⟨fun u : S2 => (v u.1) i,
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp hv_cont.domRestrict⟩
    have hmem : vi ∈ closure (SmoothSubalg : Set C(S2, ℝ)) := by
      change vi ∈ (SmoothSubalg.topologicalClosure : Set C(S2, ℝ))
      rw [hdense]
      trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg, hdist⟩ := hmem (1 / 6) (by norm_num)
    obtain ⟨F, hF, hFg⟩ := hg
    refine ⟨F, hF, fun u hu => ?_⟩
    have h1 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) ≤ dist vi g :=
      ContinuousMap.dist_apply_le_dist (f := vi) (g := g) (⟨u, hu⟩ : S2)
    have h2 : dist (vi ⟨u, hu⟩) (g ⟨u, hu⟩) < 1 / 6 := lt_of_le_of_lt h1 hdist
    rw [Real.dist_eq, abs_sub_comm] at h2
    have hvi : vi ⟨u, hu⟩ = (v u) i := rfl
    rwa [hvi, ← hFg ⟨u, hu⟩] at h2
  choose F hF_cd hF_close using happrox
  let Fvec : E3 → E3 := fun x => ∑ i : Fin 3, F i x • EuclideanSpace.single i (1 : ℝ)
  have hFvec_cd : ContDiff ℝ ⊤ Fvec := by
    refine ContDiff.sum fun i _ => (hF_cd i).smul contDiff_const
  have hFvec_coord : ∀ x i, (Fvec x) i = F i x := by
    intro x i
    simp [Fvec, Finset.sum_apply, Pi.single_apply]
  have hFvec_close : ∀ u ∈ S2, ‖Fvec u - v u‖ < 1 / 3 := by
    intro u hu
    have hsq : ‖Fvec u - v u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 3, ‖(Fvec u - v u) i‖ ^ 2 < (1 / 6 : ℝ) ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, PiLp.sub_apply, hFvec_coord u i]
        have hlt := hF_close i u hu
        nlinarith [abs_nonneg (F i u - (v u) i)]
      calc ∑ i : Fin 3, ‖(Fvec u - v u) i‖ ^ 2
          < ∑ _i : Fin 3, (1 / 6 : ℝ) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
        _ = 3 * (1 / 6 : ℝ) ^ 2 := by simp
        _ < (1 / 3 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (Fvec u - v u)]
  let g : E3 → E3 := fun x => Fvec (‖x‖⁻¹ • x)
  let W0 : E3 → E3 := fun x => g x - (inner ℝ (g x) x / ‖x‖ ^ 2) • x
  let W : E3 → E3 := fun x => (‖x‖ / ‖W0 x‖) • W0 x
  have hW0_orth : ∀ x : E3, x ≠ 0 → inner ℝ x (W0 x) = 0 := by
    intro x hx
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    simp only [W0, inner_sub_right, real_inner_smul_right, hxx]
    rw [real_inner_comm (g x) x]
    field_simp [hnx]
    ring
  have hW0_ge : ∀ x : E3, x ≠ 0 → 2 / 3 ≤ ‖W0 x‖ := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E3 := ‖x‖⁻¹ • x
    have hu : u ∈ S2 := by
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
        inv_mul_cancel₀ hnx.ne']
    have hW0_eq : W0 x = Fvec u - inner ℝ (Fvec u) u • u := by
      have hg_u : g x = Fvec u := rfl
      have hx_eq : x = ‖x‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hcoef : (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x = inner ℝ (Fvec u) u • u := by
        have h1 : inner ℝ (Fvec u) x = ‖x‖ * inner ℝ (Fvec u) u := by
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right]
        calc (inner ℝ (Fvec u) x / ‖x‖ ^ 2) • x
            = (‖x‖ * inner ℝ (Fvec u) u / ‖x‖ ^ 2) • (‖x‖ • u) := by
              rw [h1]; congr 1
          _ = inner ℝ (Fvec u) u • u := by
              rw [smul_smul]
              congr 1
              field_simp [hnx.ne']
      simpa only [W0, hg_u] using congrArg (fun z => Fvec u - z) hcoef
    have hvu : inner ℝ (v u) u = 0 := by rw [real_inner_comm]; exact hv_orth u hu
    have hdiff : W0 x - v u = (Fvec u - v u) - inner ℝ (Fvec u - v u) u • u := by
      rw [hW0_eq, inner_sub_left, hvu, sub_zero]
      abel
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hdiff_le : ‖W0 x - v u‖ ≤ ‖Fvec u - v u‖ := by
      have hsq : ‖W0 x - v u‖ ^ 2 ≤ ‖Fvec u - v u‖ ^ 2 := by
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnu, mul_one,
          sq_abs, real_inner_smul_right]
        nlinarith [sq_nonneg (inner ℝ (Fvec u - v u) u)]
      nlinarith [norm_nonneg (W0 x - v u), norm_nonneg (Fvec u - v u)]
    have hlt : ‖W0 x - v u‖ < 1 / 3 := lt_of_le_of_lt hdiff_le (hFvec_close u hu)
    have htri : ‖v u‖ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := by
      calc ‖v u‖ = ‖W0 x - (W0 x - v u)‖ := by abel_nf
        _ ≤ ‖W0 x‖ + ‖W0 x - v u‖ := norm_sub_le _ _
    rw [hv_norm u hu] at htri
    linarith
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm_cd : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖) x :=
      contDiffAt_id.norm ℝ hx
    have hg_cd : ContDiffAt ℝ 1 g x := by
      have hinv : ContDiffAt ℝ 1 (fun z : E3 => ‖z‖⁻¹ • z) x :=
        (hnorm_cd.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
      exact (hFvec_cd.contDiffAt.of_le (by simp)).comp x hinv
    have hW0_cd : ContDiffAt ℝ 1 W0 x := by
      have hden : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hcoef : ContDiffAt ℝ 1 (fun z : E3 => inner ℝ (g z) z / ‖z‖ ^ 2) x :=
        (hg_cd.inner ℝ contDiffAt_id).div (hnorm_cd.pow 2) hden
      exact hg_cd.sub (hcoef.smul contDiffAt_id)
    have hW0_ne : W0 x ≠ 0 := by
      intro h0
      have := hW0_ge x hx
      rw [h0, norm_zero] at this
      linarith
    have hW0_norm_cd : ContDiffAt ℝ 1 (fun z : E3 => ‖W0 z‖) x :=
      hW0_cd.norm ℝ hW0_ne
    exact (hnorm_cd.div hW0_norm_cd (norm_ne_zero_iff.mpr hW0_ne)).smul hW0_cd
  · intro x hx
    simp only [W, real_inner_smul_right, hW0_orth x hx, mul_zero]
  · intro x hx
    have hW0_pos : 0 < ‖W0 x‖ := lt_of_lt_of_le (by norm_num) (hW0_ge x hx)
    simp only [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg x) hW0_pos.le)]
    exact div_mul_cancel₀ ‖x‖ hW0_pos.ne'

/-- Connectedness of the open spherical shell `{x : E3 | 1/2 < ‖x‖ ∧ ‖x‖ < 1}`. -/
private lemma isConnected_openShell :
    IsConnected {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} := by
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  change IsConnected U
  have hprod : IsConnected (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ S2) :=
    (isConnected_Ioo (by norm_num : (1 / 2 : ℝ) < 1)).prod isConnected_S2
  have himg : (fun p : ℝ × E3 => p.1 • p.2) '' (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ S2) = U := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, mem_S2_iff, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu, mul_one]
      exact ⟨hr1, hr2⟩
    · rintro ⟨h1, h2⟩
      have hpos : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

/-- Shell diffeomorphism properties for Milnor's perturbation `f t x = x + t • W x`. -/
private lemma milnor_shell_props
    {W : E3 → E3}
    (hW_cd : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ 1 W x)
    (hW_orth : ∀ x : E3, x ≠ 0 → inner ℝ x (W x) = 0)
    (hW_norm : ∀ x : E3, x ≠ 0 → ‖W x‖ = ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| < ε →
        Set.InjOn (fun x => x + t • W x) {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        (fun x => x + t • W x) '' {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} =
          Real.sqrt (1 + t ^ 2) • {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1} ∧
        ∀ x ∈ {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1},
          0 < (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x).det := by
  let A : Set E3 := {x : E3 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let A' : Set E3 := {x : E3 | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA'_nz : ∀ x ∈ A', x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hA_sub_A' : A ⊆ A' := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E3) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hA'_comp : IsCompact A' :=
    (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hW_cont_A : ContinuousOn W A := fun x hx =>
    (hW_cd x (hA'_nz x (hA_sub_A' hx))).continuousAt.continuousWithinAt
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : E3 | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : E3 | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  obtain ⟨M0, hM0⟩ := hA'_comp.exists_bound_of_continuousOn
    (hDf_cont_nz.mono fun x hx => hA'_nz x hx)
  let M : ℝ := max M0 1
  have hDf_le : ∀ x ∈ A', ‖fderiv ℝ W x‖ ≤ M := fun x hx =>
    (hM0 x hx).trans (le_max_left _ _)
  let L : ℝ := max M 8
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hM_le_L : M ≤ L := le_max_left _ _
  have hW_lip : ∀ x ∈ A, ∀ y ∈ A, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : ‖x - y‖ < 1 / 4
    · have hball_sub : Metric.closedBall x (1 / 4) ⊆ A' := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h1 : ‖x‖ - ‖z - x‖ ≤ ‖z‖ := by
          have := norm_sub_norm_le x z
          rw [norm_sub_rev] at this
          linarith
        have h2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_sub_norm_le z x
          linarith
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconv : Convex ℝ (Metric.closedBall x (1 / 4)) := convex_closedBall x (1 / 4)
      have hbound := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := W) (f' := fderiv ℝ W) (C := M)
        (fun z hz => ((hW_cd z (hA'_nz z (hball_sub hz))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hDf_le z (hball_sub hz))
        (Metric.mem_closedBall_self (by norm_num))
        (by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hxy.le)
      rw [norm_sub_rev, norm_sub_rev y x] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · push Not at hxy
      have hnx : ‖W x‖ ≤ 1 := by rw [hW_norm x (hA'_nz x (hA_sub_A' hx))]; exact hx.2
      have hny : ‖W y‖ ≤ 1 := by rw [hW_norm y (hA'_nz y (hA_sub_A' hy))]; exact hy.2
      have hle : ‖W x - W y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h8 : 2 ≤ 8 * ‖x - y‖ := by linarith
      exact hle.trans (h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let ε : ℝ := 1 / (2 * L)
  have hε_pos : 0 < ε := by positivity
  let f : ℝ → E3 → E3 := fun t x => x + t • W x
  let Df : ℝ → E3 → (E3 →L[ℝ] E3) := fun t x =>
    ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x
  have hf_norm : ∀ t (x : E3), x ≠ 0 → ‖f t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
    intro t x hx
    have hsq : ‖f t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
        hW_orth x hx, mul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hW_norm x hx]
      ring
    have hnonneg : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := by positivity
    nlinarith [norm_nonneg (f t x)]
  have hf_inj : ∀ t, |t| < ε → Set.InjOn (f t) A := by
    intro t ht x hx y hy heq
    have hsum0 : (x - y) + t • (W x - W y) = 0 := by
      rw [smul_sub]
      calc (x - y) + (t • W x - t • W y) = (x + t • W x) - (y + t • W y) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hdiff : x - y = -(t • (W x - W y)) := eq_neg_of_add_eq_zero_left hsum0
    have hle : ‖x - y‖ ≤ |t| * L * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(t • (W x - W y))‖ := congrArg norm hdiff
        _ = |t| * ‖W x - W y‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hW_lip x hx y hy) (abs_nonneg t)
        _ = |t| * L * ‖x - y‖ := by ring
    have htL : |t| * L < 1 / 2 := by
      have : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hf_strict : ∀ t x, x ≠ 0 → HasStrictFDerivAt (f t) (Df t x) x := by
    intro t x hx
    exact (hasStrictFDerivAt_id x).add
      (((hW_cd x hx).hasStrictFDerivAt (by simp)).const_smul t)
  have hDf_inj : ∀ t, |t| < ε → ∀ x ∈ A', Function.Injective (Df t x).toLinearMap := by
    intro t ht x hx
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : w + t • fderiv ℝ W x w = 0 := hw
    have hw_eq : w = -(t • fderiv ℝ W x w) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖w‖ ≤ |t| * M * ‖w‖ := by
      calc ‖w‖ = ‖-(t • fderiv ℝ W x w)‖ := congrArg norm hw_eq
        _ = |t| * ‖fderiv ℝ W x w‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (‖fderiv ℝ W x‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg t)
        _ ≤ |t| * (M * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hDf_le x hx) (norm_nonneg w)) (abs_nonneg t)
        _ = |t| * M * ‖w‖ := by ring
    have htM : |t| * M < 1 / 2 := by
      have h1 : |t| * M ≤ |t| * L := mul_le_mul_of_nonneg_left hM_le_L (abs_nonneg t)
      have h2 : |t| * L < ε * L := mul_lt_mul_of_pos_right ht hL_pos
      have heL : ε * L = 1 / 2 := by dsimp only [ε]; field_simp [hL_pos.ne']
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hDf_surj : ∀ t, |t| < ε → ∀ x ∈ A', (Df t x).range = ⊤ := fun t ht x hx =>
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hDf_inj t ht x hx))
  have hDf_det_pos : ∀ t, |t| < ε → ∀ x ∈ A', 0 < (Df t x).det := by
    intro t ht x hx
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let M0mat := LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
    have hcont : Continuous (fun s : ℝ => (Df s x).det) := by
      have heq : (fun s : ℝ => (Df s x).det) =
          fun s => (1 + s • M0mat).det := by
        funext s
        rw [e3_basis_det (Df s x)]
        have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E3).toLinearMap = 1 :=
          LinearMap.toMatrix_id b
        change (LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E3).toLinearMap +
          s • (fderiv ℝ W x).toLinearMap)).det = (1 + s • M0mat).det
        rw [map_add, map_smul, h1]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun s : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + s * M0mat i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hne : ∀ s, |s| < ε → (Df s x).det ≠ 0 := by
      intro s hs hdet0
      have hinj := hDf_inj s hs x hx
      let e := LinearEquiv.ofBijective (Df s x).toLinearMap
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      have h1 : LinearMap.det (e.symm.toLinearMap.comp (Df s x).toLinearMap) = 1 := by
        change LinearMap.det (e.symm.toLinearMap.comp e.toLinearMap) = 1
        rw [e.symm_comp, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det (Df s x).toLinearMap = 0 at hdet0
      rw [hdet0, mul_zero] at h1
      norm_num at h1
    by_contra hle
    push Not at hle
    have h0 : (Df 0 x).det = 1 := by
      have h1 : (Df 0 x).toLinearMap = LinearMap.id := by simp [Df]
      change LinearMap.det (Df 0 x).toLinearMap = 1
      rw [h1, LinearMap.det_id]
    have hzero : ∃ s ∈ Set.uIcc 0 t, (Df s x).det = 0 := by
      apply intermediate_value_uIcc hcont.continuousOn
      rw [h0]
      exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩)
    obtain ⟨s, hs, hdet0⟩ := hzero
    have hs_abs : |s| < ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self t) ht)
      · rw [abs_of_nonpos h2]; have := neg_le_neg h1; linarith [neg_le_abs t]
    exact hne s hs_abs hdet0
  refine ⟨ε, hε_pos, fun t ht => ⟨(hf_inj t ht).mono hU_sub_A, ?_, fun x hx =>
    hDf_det_pos t ht x (hA_sub_A' (hU_sub_A hx))⟩⟩
  set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrU_eq : r • U = {y : E3 | r * (1 / 2) < ‖y‖ ∧ ‖y‖ < r * 1} := by
    ext y
    simp only [Set.mem_smul_set, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact ⟨mul_lt_mul_of_pos_left h1 hr_pos, mul_lt_mul_of_pos_left h2 hr_pos⟩
    · rintro ⟨h1, h2⟩
      refine ⟨r⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hr_pos.ne' y⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (lt_inv_mul_iff₀ hr_pos).mpr (by linarith)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        exact (inv_mul_lt_iff₀ hr_pos).mpr (by linarith)
  have hsub : f t '' U ⊆ r • U := by
    rintro y ⟨x, hx, rfl⟩
    rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))]
    exact ⟨mul_lt_mul_of_pos_left hx.1 hr_pos, mul_lt_mul_of_pos_left hx.2 hr_pos⟩
  have hopen : IsOpen (f t '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hf_strict t x (hA'_nz x (hA_sub_A' (hU_sub_A hx)))).map_nhds_eq_of_surj
      (hDf_surj t ht x (hA_sub_A' (hU_sub_A hx)))
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hclosed_in : f t '' U = (f t '' A) ∩ (r • U) := by
    apply subset_antisymm
    · exact Set.subset_inter (Set.image_mono hU_sub_A) hsub
    · rintro y ⟨⟨x, hxA, rfl⟩, hyrU⟩
      rw [hrU_eq, Set.mem_ofPred_eq, hf_norm t x (hA'_nz x (hA_sub_A' hxA))] at hyrU
      exact ⟨x, ⟨lt_of_mul_lt_mul_left hyrU.1 hr_pos.le,
        lt_of_mul_lt_mul_left hyrU.2 hr_pos.le⟩, rfl⟩
  have hA_img_closed : IsClosed (f t '' A) := by
    have hcont : ContinuousOn (f t) A :=
      continuousOn_id.add (hW_cont_A.const_smul t)
    exact (hA_comp.image_of_continuousOn hcont).isClosed
  have hrU_conn : IsConnected (r • U) :=
    isConnected_openShell.image (fun x => r • x) (continuousOn_id.const_smul r)
  have hne : (f t '' U).Nonempty := by
    let x0 : E3 := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact ⟨f t x0, x0, hx0, rfl⟩
  have hcompl_open : IsOpen ((f t '' A)ᶜ) := hA_img_closed.isOpen_compl
  have hcov : r • U ⊆ (f t '' U) ∪ (f t '' A)ᶜ := by
    intro y hy
    by_cases hmem : y ∈ f t '' A
    · exact Or.inl (hclosed_in ▸ ⟨hmem, hy⟩)
    · exact Or.inr hmem
  have hnot_empty : ((r • U) ∩ (f t '' U)).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hsub hy, hy⟩
  have hleft : r • U ⊆ f t '' U := by
    intro y hy
    by_contra hy_not
    have hy_compl : y ∈ (f t '' A)ᶜ := (hcov hy).resolve_left hy_not
    obtain ⟨z, _, hzU, hzC⟩ :=
      hrU_conn.isPreconnected (f t '' U) (f t '' A)ᶜ hopen hcompl_open hcov hnot_empty
        ⟨y, hy, hy_compl⟩
    exact hzC (Set.image_mono hU_sub_A hzU)
  exact subset_antisymm hsub hleft

/-- Milnor's analytic proof of the Hairy Ball Theorem on `S²`. -/
private lemma hairy_ball_S2
    (v : E3 → E3)
    (hv_cont : ContinuousOn v S2)
    (hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0)
    (hv_norm : ∀ u ∈ S2, ‖v u‖ = 1) :
    False := by
  obtain ⟨W, hW_cd, hW_orth, hW_norm⟩ :=
    smooth_tangent_field_of_continuous v hv_cont hv_orth hv_norm
  obtain ⟨ε, hε_pos, hprops⟩ := milnor_shell_props hW_cd hW_orth hW_norm
  let A : Set E3 := {x : E3 | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let U : Set E3 := {x : E3 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}
  have hA_nz : ∀ x ∈ A, x ≠ 0 := fun x hx h0 => by
    have := hx.1; rw [h0, norm_zero] at this; linarith
  have hU_sub_A : U ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E3) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun x hx => by simp [Metric.mem_closedBall, hx.2])
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hDf_cont_nz : ContinuousOn (fun x => fderiv ℝ W x) {x : E3 | x ≠ 0} := by
    have hcdOn : ContDiffOn ℝ 1 W {x : E3 | x ≠ 0} :=
      fun x hx => (hW_cd x hx).contDiffWithinAt
    exact hcdOn.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hU_vol_pos : 0 < volume U := by
    let x0 : E3 := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hx0 : x0 ∈ U := by
      simp only [U, Set.mem_ofPred_eq, x0, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single]
      norm_num
    exact hU_open.measure_pos volume ⟨x0, hx0⟩
  have hU_vol_lt_top : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => by
      show x ∈ Metric.closedBall (0 : E3) 1
      simp [Metric.mem_closedBall, hx.2.le]) measure_closedBall_lt_top
  let V : ℝ := (volume U).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt_top.ne
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Mmat : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    LinearMap.toMatrix b b (fderiv ℝ W x).toLinearMap
  have hMmat_cont : ContinuousOn Mmat A := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have hproj : Continuous (fun T : E3 →L[ℝ] E3 =>
        LinearMap.toMatrix b b T.toLinearMap i j) := by
      have h1 : ∀ T : E3 →L[ℝ] E3, LinearMap.toMatrix b b T.toLinearMap i j =
          (T (EuclideanSpace.single j (1 : ℝ))) i := by
        intro T
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      simp_rw [h1]
      exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j (1 : ℝ))).continuous
    exact hproj.comp_continuousOn (hDf_cont_nz.mono hA_nz)
  let c1 : E3 → ℝ := fun x =>
    Mmat x 0 0 + Mmat x 1 1 + Mmat x 2 2
  let c2 : E3 → ℝ := fun x =>
    (Mmat x 0 0 * Mmat x 1 1 - Mmat x 0 1 * Mmat x 1 0) +
    (Mmat x 0 0 * Mmat x 2 2 - Mmat x 0 2 * Mmat x 2 0) +
    (Mmat x 1 1 * Mmat x 2 2 - Mmat x 1 2 * Mmat x 2 1)
  let c3 : E3 → ℝ := fun x => (Mmat x).det
  let Df : ℝ → E3 → (E3 →L[ℝ] E3) := fun t x =>
    ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ W x
  have hdet_poly : ∀ t x, (Df t x).det = 1 + c1 x * t + c2 x * t ^ 2 + c3 x * t ^ 3 := by
    intro t x
    rw [e3_basis_det (Df t x)]
    have hmat : LinearMap.toMatrix b b (Df t x).toLinearMap = 1 + t • Mmat x := by
      have h1 : LinearMap.toMatrix b b (ContinuousLinearMap.id ℝ E3).toLinearMap = 1 :=
        LinearMap.toMatrix_id b
      change LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E3).toLinearMap +
        t • (fderiv ℝ W x).toLinearMap) = 1 + t • Mmat x
      rw [map_add, map_smul, h1]
    rw [hmat, Matrix.det_fin_three]
    dsimp only [c1, c2, c3]
    rw [Matrix.det_fin_three]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    ring
  have hint_c : ∀ g : E3 → ℝ, ContinuousOn g A → IntegrableOn g U volume := fun g hg =>
    (hg.integrableOn_compact hA_comp).mono_set hU_sub_A
  have hint0 : IntegrableOn (fun _ : E3 => (1 : ℝ)) U volume :=
    integrableOn_const hU_vol_lt_top.ne
  have hint1 : IntegrableOn c1 U volume := by
    apply hint_c
    have h := fun i j => (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hMmat_cont)
    exact ((h 0 0).add (h 1 1)).add (h 2 2)
  have hint2 : IntegrableOn c2 U volume := by
    apply hint_c
    have h := fun i j => (continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hMmat_cont)
    exact ((((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).add
      (((h 0 0).mul (h 2 2)).sub ((h 0 2).mul (h 2 0)))).add
      (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))
  have hint3 : IntegrableOn c3 U volume := by
    apply hint_c
    exact (Continuous.matrix_det continuous_id).comp_continuousOn hMmat_cont
  let a0 : ℝ := ∫ _ in U, (1 : ℝ) ∂volume
  let a1 : ℝ := ∫ x in U, c1 x ∂volume
  let a2 : ℝ := ∫ x in U, c2 x ∂volume
  let a3 : ℝ := ∫ x in U, c3 x ∂volume
  have hpoly_eq : ∀ t : ℝ, |t| < ε →
      (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) ^ 2 = V ^ 2 * (1 + t ^ 2) ^ 3 := by
    intro t ht
    obtain ⟨hinj, himg, hdet_pos⟩ := hprops t ht
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hU_meas
      (f := fun x => x + t • W x) (f' := Df t)
      (fun x hx => ((hasStrictFDerivAt_id x).add
        (((hW_cd x (hA_nz x (hU_sub_A hx))).hasStrictFDerivAt (by simp)).const_smul t)).hasFDerivAt.hasFDerivWithinAt)
      hinj
      (fun _ => (1 : ℝ))
    have hLHS : ∫ _ in (fun x => x + t • W x) '' U, (1 : ℝ) ∂volume = r ^ 3 * V := by
      rw [himg, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Measure.addHaar_smul_of_nonneg volume hr_pos.le U, e3_finrank,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hRHS : ∫ x in U, |(Df t x).det| • (1 : ℝ) ∂volume =
        a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
      have hcongr : Set.EqOn (fun x => |(Df t x).det| • (1 : ℝ))
          (fun x => (1 : ℝ) + c1 x * t + c2 x * t ^ 2 + c3 x * t ^ 3) U := by
        intro x hx
        dsimp only
        rw [smul_eq_mul, mul_one, abs_of_pos (hdet_pos x hx), hdet_poly t x]
      rw [setIntegral_congr_fun hU_meas hcongr]
      have h12 : IntegrableOn (fun x => (1 : ℝ) + c1 x * t) U volume :=
        hint0.add (hint1.mul_const t)
      have h123 : IntegrableOn (fun x => (1 : ℝ) + c1 x * t + c2 x * t ^ 2) U volume :=
        h12.add (hint2.mul_const (t ^ 2))
      rw [integral_add h123 (hint3.mul_const (t ^ 3)),
        integral_add h12 (hint2.mul_const (t ^ 2)),
        integral_add hint0 (hint1.mul_const t),
        integral_mul_const, integral_mul_const, integral_mul_const]
    have heq : a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = r ^ 3 * V := by
      linarith [hcov, hLHS, hRHS]
    rw [heq, mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  exact no_cubic_sq_eq_one_add_sq_cube hε_pos hV_pos.ne' hpoly_eq

/-- Elementary meridian lifting: no continuous rank-1 tangent line field exists on `S²`. -/
private lemma line_field_lift_S2
    (Q : E3 → (E3 →L[ℝ] E3))
    (hQ_cont : ContinuousOn Q S2)
    (hQ_proj : ∀ u ∈ S2, ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∀ x : E3, Q u x = inner ℝ e x • e) :
    False := by
  have hQ_idem : ∀ u ∈ S2, ∀ x : E3, Q u (Q u x) = Q u x := by
    intro u hu x
    obtain ⟨e, he, _, hQ⟩ := hQ_proj u hu
    rw [hQ, hQ, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp
  have hQ_orth : ∀ u ∈ S2, ∀ x : E3, inner ℝ u (Q u x) = 0 := by
    intro u hu x
    obtain ⟨e, _, hue, hQ⟩ := hQ_proj u hu
    rw [hQ, real_inner_smul_right, hue, mul_zero]
  have hunif : UniformContinuousOn Q S2 :=
    isCompact_S2.uniformContinuousOn_of_continuous hQ_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  have hM_pos : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hM_step : 8 / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ_pos).mp hM |>.trans_eq (mul_comm _ _))
  have hhemi : ∀ (p0 : E3), p0 ∈ S2 →
      ∃ w : E3 → E3,
        ContinuousOn w {u ∈ S2 | 0 ≤ inner ℝ u p0} ∧
        (∀ u ∈ S2, 0 ≤ inner ℝ u p0 → ‖w u‖ = 1) ∧
        (∀ u ∈ S2, 0 ≤ inner ℝ u p0 → Q u (w u) = w u) := by
    intro p0 hp0
    let H : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u p0}
    let raw : ℝ → E3 → E3 := fun t u => (1 - t) • p0 + t • u
    let γ : ℝ → E3 → E3 := fun t u => ‖raw t u‖⁻¹ • raw t u
    have hraw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, 1 / 2 ≤ ‖raw t u‖ := by
      intro t ht u hu
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖raw t u‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1,
          mem_S2_iff.mp hp0, mem_S2_iff.mp hu.1, mul_one, mul_one]
        have hinner : inner ℝ ((1 - t) • p0) (t • u) = (1 - t) * t * inner ℝ u p0 := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm p0 u]
          ring
        rw [hinner]
        have h1 : 0 ≤ (1 - t) * t * inner ℝ u p0 := by
          have := hu.2; have := ht.1; have := ht.2; positivity
        nlinarith
      nlinarith [norm_nonneg (raw t u)]
    have hγ_S2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ H, γ t u ∈ S2 := by
      intro t ht u hu
      have hpos : 0 < ‖raw t u‖ := lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu)
      rw [mem_S2_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have hγ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (γ t) H := by
      intro t ht
      have hrc : ContinuousOn (raw t) H :=
        continuousOn_const.add (continuousOn_id.const_smul t)
      exact ((continuous_norm.comp_continuousOn hrc).inv₀ fun u hu =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (hraw_norm t ht u hu))).smul hrc
    have hγ_step : ∀ j : ℕ, j < M → ∀ u ∈ H,
        dist (γ (((j + 1 : ℕ) : ℝ) / M) u) (γ ((j : ℝ) / M) u) < δ := by
      intro j hj u hu
      set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
      set t0 : ℝ := (j : ℝ) / M
      have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
      have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
      set a := raw t1 u
      set b := raw t0 u
      have ha : 1 / 2 ≤ ‖a‖ := hraw_norm t1 ht1 u hu
      have hb : 1 / 2 ≤ ‖b‖ := hraw_norm t0 ht0 u hu
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hb
      have hab : ‖a - b‖ ≤ 2 / (M : ℝ) := by
        have hdiff : a - b = (t1 - t0) • (u - p0) := by
          dsimp only [a, b, raw]; module
        have ht_diff : t1 - t0 = 1 / (M : ℝ) := by
          dsimp only [t1, t0]; push_cast; ring
        rw [hdiff, ht_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM_pos)]
        have hup : ‖u - p0‖ ≤ 2 := (norm_sub_le u p0).trans
          (by rw [mem_S2_iff.mp hu.1, mem_S2_iff.mp hp0]; norm_num)
        calc (1 / (M : ℝ)) * ‖u - p0‖ ≤ (1 / (M : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left hup (by positivity)
          _ = 2 / (M : ℝ) := by ring
      have hnorm_diff : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 4 * ‖a - b‖ := by
        have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
            ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
        rw [hsplit]
        have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
          have : ‖a‖⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ 2 * ‖a - b‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hsub : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
          have hcancel : |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
            field_simp [ha_pos.ne', hb_pos.ne']
          rw [hcancel]
          have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
          have hinv : 1 / ‖a‖ ≤ 2 := by
            rw [div_le_iff₀ ha_pos]; linarith
          calc |‖b‖ - ‖a‖| / ‖a‖ = (1 / ‖a‖) * |‖b‖ - ‖a‖| := by ring
            _ ≤ 2 * ‖a - b‖ := mul_le_mul hinv htri (abs_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by linarith)
      rw [dist_eq_norm]
      calc ‖γ t1 u - γ t0 u‖ ≤ 4 * ‖a - b‖ := hnorm_diff
        _ ≤ 4 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hab (by norm_num)
        _ = 8 / (M : ℝ) := by ring
        _ < δ := hM_step
    obtain ⟨e0, he0_norm, _, he0_Q⟩ := hQ_proj p0 hp0
    have hstep : ∀ j : ℕ, j ≤ M →
        ∃ w : E3 → E3,
          ContinuousOn w H ∧
          (∀ u ∈ H, ‖w u‖ = 1) ∧
          (∀ u ∈ H, Q (γ ((j : ℝ) / M) u) (w u) = w u) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => e0, continuousOn_const, fun _ _ => he0_norm, fun u _ => ?_⟩
        have hγ0 : γ 0 u = p0 := by
          simp [γ, raw, mem_S2_iff.mp hp0]
        rw [Nat.cast_zero, zero_div, hγ0, he0_Q, real_inner_self_eq_norm_sq, he0_norm]
        simp
      | succ j ih =>
        intro hj
        obtain ⟨wj, hwj_cont, hwj_norm, hwj_fix⟩ := ih (Nat.le_of_succ_le hj)
        set t0 : ℝ := (j : ℝ) / M
        set t1 : ℝ := ((j + 1 : ℕ) : ℝ) / M
        have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hj))⟩
        have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
        let raw_w : E3 → E3 := fun u => Q (γ t1 u) (wj u)
        have hraw_w_ge : ∀ u ∈ H, 1 / 2 < ‖raw_w u‖ := by
          intro u hu
          have hdist_Q : ‖Q (γ t1 u) - Q (γ t0 u)‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact hδ _ (hγ_S2 t1 ht1 u hu) _ (hγ_S2 t0 ht0 u hu) (hγ_step j hj u hu)
          have hsub : ‖raw_w u - wj u‖ < 1 / 2 := by
            have heq : raw_w u - wj u = (Q (γ t1 u) - Q (γ t0 u)) (wj u) := by
              simp [raw_w, hwj_fix u hu]
            rw [heq]
            calc ‖(Q (γ t1 u) - Q (γ t0 u)) (wj u)‖
                ≤ ‖Q (γ t1 u) - Q (γ t0 u)‖ * ‖wj u‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖Q (γ t1 u) - Q (γ t0 u)‖ := by rw [hwj_norm u hu, mul_one]
              _ < 1 / 2 := hdist_Q
          have htri : ‖wj u‖ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := by
            calc ‖wj u‖ = ‖raw_w u - (raw_w u - wj u)‖ := by abel_nf
              _ ≤ ‖raw_w u‖ + ‖raw_w u - wj u‖ := norm_sub_le _ _
          rw [hwj_norm u hu] at htri
          linarith
        let wnext : E3 → E3 := fun u => ‖raw_w u‖⁻¹ • raw_w u
        have hraw_w_cont : ContinuousOn raw_w H :=
          (hQ_cont.comp (hγ_cont t1 ht1) (fun u hu => hγ_S2 t1 ht1 u hu)).clm_apply hwj_cont
        refine ⟨wnext, ?_, ?_, ?_⟩
        · exact ((continuous_norm.comp_continuousOn hraw_w_cont).inv₀ fun u hu =>
            ne_of_gt (lt_trans (by norm_num) (hraw_w_ge u hu))).smul hraw_w_cont
        · intro u hu
          have hpos : 0 < ‖raw_w u‖ := lt_trans (by norm_num) (hraw_w_ge u hu)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        · intro u hu
          simp only [wnext, raw_w, map_smul, hQ_idem _ (hγ_S2 t1 ht1 u hu)]
    obtain ⟨wM, hwM_cont, hwM_norm, hwM_fix⟩ := hstep M le_rfl
    have hγ1 : ∀ u ∈ H, γ ((M : ℝ) / M) u = u := by
      intro u hu
      rw [div_self hM_pos.ne']
      simp [γ, raw, mem_S2_iff.mp hu.1]
    refine ⟨wM, hwM_cont, fun u hu1 hu2 => hwM_norm u ⟨hu1, hu2⟩, fun u hu1 hu2 => ?_⟩
    simpa [hγ1 u ⟨hu1, hu2⟩] using hwM_fix u ⟨hu1, hu2⟩
  let e2 : E3 := EuclideanSpace.single 2 (1 : ℝ)
  have he2 : e2 ∈ S2 := by simp [S2, e2]
  have hne2 : -e2 ∈ S2 := by simp [S2, e2]
  obtain ⟨wp, hwp_cont, hwp_norm, hwp_fix⟩ := hhemi e2 he2
  obtain ⟨wm, hwm_cont, hwm_norm, hwm_fix⟩ := hhemi (-e2) hne2
  let Dp : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u e2}
  let Dm : Set E3 := {u ∈ S2 | 0 ≤ inner ℝ u (-e2)}
  let Eq : Set E3 := {u ∈ S2 | inner ℝ u e2 = 0}
  have hEq_conn : IsConnected Eq := by
    let φ : ℝ → E3 := fun θ =>
      Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) + Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)
    have hφ_cont : Continuous φ :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have himg : φ '' Set.univ = Eq := by
      ext u
      simp only [Set.mem_image, Set.mem_univ, true_and, Eq, Set.mem_ofPred_eq, mem_S2_iff]
      constructor
      · rintro ⟨θ, rfl⟩
        constructor
        · have hsq : ‖φ θ‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [φ, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (φ θ)]
        · simp [φ, e2, EuclideanSpace.inner_single_right]
      · rintro ⟨hnu, hu2⟩
        have hu2' : u 2 = 0 := by simpa [e2, EuclideanSpace.inner_single_right] using hu2
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u
          rw [hnu, one_pow, Fin.sum_univ_three] at this
          simp only [Real.norm_eq_abs, sq_abs, hu2', ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero] at this
          linarith
        let z : ℂ := ⟨u 0, u 1⟩
        have hz : ‖z‖ = 1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]
          simp [z, hsq]
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hz; norm_num at hz
        refine ⟨Complex.arg z, ?_⟩
        ext i
        fin_cases i
        · show (φ (Complex.arg z)) 0 = u 0
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          rw [Complex.cos_arg hz_ne, hz]
          simp [z]
        · show (φ (Complex.arg z)) 1 = u 1
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          rw [Complex.sin_arg, hz]
          simp [z]
        · show (φ (Complex.arg z)) 2 = u 2
          simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hu2']
          simp
    rw [← himg]
    exact isConnected_univ.image φ hφ_cont.continuousOn
  let s : E3 → ℝ := fun u => inner ℝ (wp u) (wm u)
  have hs_pm : ∀ u ∈ Eq, s u = 1 ∨ s u = -1 := by
    intro u hu
    obtain ⟨e, he_norm, _, hQe⟩ := hQ_proj u hu.1
    have h1 : wp u = inner ℝ e (wp u) • e := by
      have := hwp_fix u hu.1 (le_of_eq hu.2.symm)
      rw [hQe] at this; exact this.symm
    have h2 : wm u = inner ℝ e (wm u) • e := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_fix u hu.1 hu_neg
      rw [hQe] at this; exact this.symm
    have ha : |inner ℝ e (wp u)| = 1 := by
      have := hwp_norm u hu.1 (le_of_eq hu.2.symm)
      rw [h1, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hb : |inner ℝ e (wm u)| = 1 := by
      have hu_neg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right, hu.2, neg_zero]
      have := hwm_norm u hu.1 hu_neg
      rw [h2, norm_smul, Real.norm_eq_abs, he_norm, mul_one] at this; exact this
    have hs_eq : s u = inner ℝ e (wp u) * inner ℝ e (wm u) := by
      dsimp only [s]
      conv_lhs => rw [h1, h2]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
      ring
    rw [hs_eq]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1 <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1 <;>
    simp [ha1, hb1]
  have hs_cont : ContinuousOn s Eq :=
    (hwp_cont.mono fun u hu => ⟨hu.1, le_of_eq hu.2.symm⟩).inner
      (hwm_cont.mono fun u hu => ⟨hu.1, by rw [inner_neg_right, hu.2, neg_zero]⟩)
  have hs_const : (∀ u ∈ Eq, s u = 1) ∨ (∀ u ∈ Eq, s u = -1) := by
    have himg_conn := hEq_conn.image s hs_cont
    obtain ⟨u0, hu0⟩ := hEq_conn.nonempty
    rcases hs_pm u0 hu0 with h0 | h0
    · left
      intro u hu
      by_contra hne
      have hm1 : s u = -1 := (hs_pm u hu).resolve_left hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u, hu, rfl⟩ ⟨u0, hu0, rfl⟩
          ⟨by rw [hm1]; norm_num, by rw [h0]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
    · right
      intro u hu
      by_contra hne
      have hp1 : s u = 1 := (hs_pm u hu).resolve_right hne
      have h0mem : (0 : ℝ) ∈ s '' Eq :=
        himg_conn.isPreconnected.Icc_subset ⟨u0, hu0, rfl⟩ ⟨u, hu, rfl⟩
          ⟨by rw [h0]; norm_num, by rw [hp1]; norm_num⟩
      obtain ⟨w, hw, hsw⟩ := h0mem
      rcases hs_pm w hw with h1 | h1 <;> linarith
  obtain ⟨σ, hσ_abs, hagree⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ u ∈ Eq, wp u = σ • wm u := by
    rcases hs_const with hpos | hneg
    · refine ⟨1, by norm_num, fun u hu => ?_⟩
      rw [one_smul]
      have hsq : ‖wp u - wm u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = 1 from hpos u hu]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u - wm u)]))
    · refine ⟨-1, by norm_num, fun u hu => ?_⟩
      rw [neg_one_smul]
      have hsq : ‖wp u + wm u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hwp_norm u hu.1 (le_of_eq hu.2.symm),
          hwm_norm u hu.1 (by rw [inner_neg_right, hu.2, neg_zero]),
          show inner ℝ (wp u) (wm u) = -1 from hneg u hu]
        ring
      exact eq_neg_of_add_eq_zero_left
        (norm_eq_zero.mp (by nlinarith [norm_nonneg (wp u + wm u)]))
  let v : E3 → E3 := fun u => if 0 ≤ inner ℝ u e2 then wp u else σ • wm u
  have hv_Dp : Set.EqOn v wp Dp := fun u hu => by simp [v, hu.2]
  have hv_Dm : Set.EqOn v (fun u => σ • wm u) Dm := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · have hle : inner ℝ u e2 ≤ 0 := by
        have := hu.2; rw [inner_neg_right] at this; linarith
      have heq : inner ℝ u e2 = 0 := le_antisymm hle h0
      simp only [v, h0, ite_true]
      exact hagree u ⟨hu.1, heq⟩
    · simp [v, h0]
  have hDp_closed : IsClosed Dp := by
    have hc : Continuous (fun u : E3 => inner ℝ u e2) := by
      have heq : (fun u : E3 => inner ℝ u e2) = ⇑(innerSL ℝ e2) :=
        funext fun u => (real_inner_comm u e2).symm
      rw [heq]
      exact (innerSL ℝ e2).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hDm_closed : IsClosed Dm := by
    have hc : Continuous (fun u : E3 => inner ℝ u (-e2)) := by
      have heq : (fun u : E3 => inner ℝ u (-e2)) = ⇑(innerSL ℝ (-e2)) :=
        funext fun u => (real_inner_comm u (-e2)).symm
      rw [heq]
      exact (innerSL ℝ (-e2)).continuous
    exact isCompact_S2.isClosed.inter (isClosed_le continuous_const hc)
  have hS2_union : Dp ∪ Dm = S2 := by
    ext u
    simp only [Set.mem_union, Dp, Dm, Set.mem_ofPred_eq, inner_neg_right]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 (inner ℝ u e2) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by linarith⟩
  have hv_cont : ContinuousOn v S2 := by
    rw [← hS2_union]
    exact ContinuousOn.union_of_isClosed (hwp_cont.congr hv_Dp)
      ((hwm_cont.const_smul σ).congr hv_Dm) hDp_closed hDm_closed
  have hv_orth : ∀ u ∈ S2, inner ℝ u (v u) = 0 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      rw [← hwp_fix u hu h0]
      exact hQ_orth u hu _
    · simp only [v, h0, ite_false, real_inner_smul_right]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      rw [← hwm_fix u hu hneg, hQ_orth u hu _, mul_zero]
  have hv_norm : ∀ u ∈ S2, ‖v u‖ = 1 := by
    intro u hu
    by_cases h0 : 0 ≤ inner ℝ u e2
    · simp only [v, h0, ite_true]
      exact hwp_norm u hu h0
    · simp only [v, h0, ite_false, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hneg : 0 ≤ inner ℝ u (-e2) := by rw [inner_neg_right]; linarith
      exact hwm_norm u hu hneg
  exact hairy_ball_S2 v hv_cont hv_orth hv_norm

-- Part 3: Convex C2 surface geometry, Weingarten operator, and umbilic existence

open OMA.S_wp_caratheodory_conjecture

private noncomputable def e3 (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)
private noncomputable def e2 (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℝ)

private lemma inner_e3_right (x : E3) (i : Fin 3) : inner ℝ x (e3 i) = x i := by
  simp [e3, EuclideanSpace.inner_single_right]

private lemma inner_e3_left (x : E3) (i : Fin 3) : inner ℝ (e3 i) x = x i := by
  rw [real_inner_comm, inner_e3_right]

private lemma e3_sum_repr (x : E3) : ∑ i : Fin 3, x i • e3 i = x := by
  ext j
  simp [e3, Finset.sum_apply, Pi.single_apply]

private lemma inner_e3_eq_sum (x y : E3) :
    inner ℝ x y = ∑ i : Fin 3, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Basis-independent trace of a continuous linear endomorphism of `E3`. -/
private noncomputable def tr3 (T : E3 →L[ℝ] E3) : ℝ :=
  ∑ i : Fin 3, inner ℝ (T (e3 i)) (e3 i)

private lemma continuous_tr3 : Continuous tr3 := by
  unfold tr3
  refine continuous_finsetSum _ fun i _ => ?_
  have heq : (fun T : E3 →L[ℝ] E3 => inner ℝ (T (e3 i)) (e3 i)) =
      fun T => (T (e3 i)) i := funext fun T => inner_e3_right _ i
  rw [heq]
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp
    (ContinuousLinearMap.apply ℝ E3 (e3 i)).continuous

private lemma tr3_isometry_invar (T : E3 →L[ℝ] E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) :
    ∑ i : Fin 3, inner ℝ (T (Φ (e3 i))) (Φ (e3 i)) = tr3 T := by
  have h1 : ∀ i : Fin 3,
      inner ℝ (T (Φ (e3 i))) (Φ (e3 i)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        ((Φ (e3 i)) j * (Φ (e3 i)) k) * inner ℝ (T (e3 j)) (e3 k) := by
    intro i
    conv_lhs => rw [← e3_sum_repr (Φ (e3 i))]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k =>
    ((Φ (e3 i)) _ * (Φ (e3 i)) k) * inner ℝ (T (e3 _)) (e3 k))]
  unfold tr3
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : ∀ j k : Fin 3,
      ∑ i : Fin 3, (Φ (e3 i)) j * (Φ (e3 i)) k = if j = k then 1 else 0 := by
    intro j k
    have hcoeff : ∀ i m : Fin 3, (Φ (e3 i)) m = (Φ.symm (e3 m)) i := by
      intro i m
      calc (Φ (e3 i)) m = inner ℝ (Φ (e3 i)) (e3 m) := (inner_e3_right _ _).symm
        _ = inner ℝ (Φ (e3 i)) (Φ (Φ.symm (e3 m))) := by rw [Φ.apply_symm_apply]
        _ = inner ℝ (e3 i) (Φ.symm (e3 m)) := Φ.inner_map_map _ _
        _ = (Φ.symm (e3 m)) i := inner_e3_left _ _
    simp_rw [hcoeff]
    rw [← inner_e3_eq_sum (Φ.symm (e3 j)) (Φ.symm (e3 k)), Φ.symm.inner_map_map,
      inner_e3_right]
    simp [e3, eq_comm]
  have hrow : ∑ k : Fin 3, ∑ i : Fin 3,
      ((Φ (e3 i)) j * (Φ (e3 i)) k) * inner ℝ (T (e3 j)) (e3 k) =
      inner ℝ (T (e3 j)) (e3 j) := by
    simp_rw [← Finset.sum_mul, hcoord]
    simp
  exact hrow

private lemma tr3_rank_one (w : E3) (T : E3 →L[ℝ] E3)
    (hT : ∀ x, T x = inner ℝ w x • w) : tr3 T = ‖w‖ ^ 2 := by
  unfold tr3
  have hterm : ∀ i : Fin 3, inner ℝ (T (e3 i)) (e3 i) = (w i) ^ 2 := by
    intro i
    rw [hT, real_inner_smul_left, inner_e3_right]
    ring
  simp_rw [hterm]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- Orthogonal projection `x ↦ x - ⟨n, x⟩ n` onto `n⊥` (for unit `n`). -/
private noncomputable def projOrth (n : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n

private lemma projOrth_apply (n x : E3) :
    projOrth n x = x - inner ℝ n x • n := rfl

private lemma continuous_projOrth : Continuous projOrth := by
  unfold projOrth
  refine continuous_const.sub ?_
  have h1 : Continuous (fun n : E3 => (innerSL ℝ n : E3 →L[ℝ] ℝ)) :=
    (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).continuous
  have h2 : Continuous (fun p : (E3 →L[ℝ] ℝ) × E3 => p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ E3 E3).continuous₂
  exact h2.comp (h1.prodMk continuous_id)

private lemma projOrth_orth {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    inner ℝ n (projOrth n x) = 0 := by
  rw [projOrth_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

private lemma projOrth_self_eq_zero {n : E3} (hn : ‖n‖ = 1) :
    projOrth n n = 0 := by
  rw [projOrth_apply, real_inner_self_eq_norm_sq, hn]
  simp

private lemma projOrth_of_orth {n x : E3} (h : inner ℝ n x = 0) :
    projOrth n x = x := by
  rw [projOrth_apply, h, zero_smul, sub_zero]

private lemma projOrth_symm (n x y : E3) :
    inner ℝ (projOrth n x) y = inner ℝ x (projOrth n y) := by
  simp only [projOrth_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y n, real_inner_comm x n]
  ring

/-- Convex combination of a point in `K` and a point in `interior K` stays in `interior K`. -/
private lemma convex_combo_mem_interior {K : Set E3} (hK : Convex ℝ K)
    {p y : E3} (hp : p ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • y ∈ interior K := by
  rw [mem_interior] at hy ⊢
  obtain ⟨s, hsK, hs_open, hys⟩ := hy
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hs_open y hys
  refine ⟨Metric.ball ((1 - t) • p + t • y) (t * δ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos ht0 hδ_pos)⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let w : E3 := y + t⁻¹ • (z - ((1 - t) • p + t • y))
  have hw_ball : w ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w - y = t⁻¹ • (z - ((1 - t) • p + t • y)) := by dsimp only [w]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    exact (inv_mul_lt_iff₀ ht0).mpr hz
  have hwK : w ∈ K := hsK (hball hw_ball)
  have hz_eq : z = (1 - t) • p + t • w := by
    dsimp only [w]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hK hp hwK (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- Embedding `E2 →ₗ[ℝ] E3` into the first two coordinates, and its left-inverse projection. -/
private noncomputable def emb23 : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (e3 0) +
  (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (e3 1)

private noncomputable def proj32 : E3 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (e2 0) +
  (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (e2 1)

private lemma emb23_apply (x : E2) : emb23 x = x 0 • e3 0 + x 1 • e3 1 := rfl

private lemma proj32_apply (v : E3) : proj32 v = v 0 • e2 0 + v 1 • e2 1 := rfl

private lemma proj32_emb23 (x : E2) : proj32 (emb23 x) = x := by
  ext i
  fin_cases i <;> simp [proj32_apply, emb23_apply, e2, e3]

private lemma proj32_e3_two : proj32 (e3 2) = 0 := by
  ext i
  fin_cases i <;> simp [proj32_apply, e2, e3]

private lemma inner_emb23_e3_two (x : E2) : inner ℝ (emb23 x) (e3 2) = 0 := by
  simp [emb23_apply, e3, inner_add_left, EuclideanSpace.inner_single_right]

private lemma inner_emb23_emb23 (x y : E2) : inner ℝ (emb23 x) (emb23 y) = inner ℝ x y := by
  rw [inner_e3_eq_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp [emb23_apply, e3, Fin.sum_univ_three, Fin.sum_univ_two, dotProduct]
  ring

private lemma emb23_proj32_add_e3_two (v : E3) :
    emb23 (proj32 v) + v 2 • e3 2 = v := by
  ext i
  fin_cases i <;> simp [emb23_apply, proj32_apply, e2, e3]

private lemma chartPoint_eq (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    chartPoint p Φ h x = p + Φ (emb23 x + h x • e3 2) := rfl

private lemma proj32_chartPoint (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    proj32 (Φ.symm (chartPoint p Φ h x - p)) = x := by
  rw [chartPoint_eq, add_sub_cancel_left, Φ.symm_apply_apply, map_add, map_smul,
    proj32_emb23, proj32_e3_two, smul_zero, add_zero]

/-- Supporting hyperplane & unique outward unit normal at every `p ∈ frontier K`. -/
private lemma graphChart_normal_sign {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0_int : (0 : E3) ∈ interior K)
    {p : E3} (hp : p ∈ frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hGC : GraphChart (frontier K) p Φ h) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ y ∈ interior K, inner ℝ (σ • Φ (e3 2)) (y - p) < 0) ∧
      (∀ y ∈ K, inner ℝ (σ • Φ (e3 2)) (y - p) ≤ 0) ∧
      0 < inner ℝ (σ • Φ (e3 2)) p := by
  rcases hGC with ⟨hc2, hh0, hdf0, U, V, hUo, h0U, hVo, hpV, hSV⟩
  have hpK : p ∈ K := by
    have := hp.1
    rwa [hK_comp.isClosed.closure_eq] at this
  let n : E3 := Φ (e3 2)
  have hne_zero : ∀ y ∈ interior K, inner ℝ n (y - p) ≠ 0 := by
    intro y hy hinner0
    have hy_nhds : interior K ∈ 𝓝 y := isOpen_interior.mem_nhds hy
    obtain ⟨η, hη_pos, hball⟩ := Metric.mem_nhds_iff.mp hy_nhds
    let η' : ℝ := η / 2
    have hη'_pos : 0 < η' := by positivity
    have hnn : ‖n‖ = 1 := by simp [n, e3]
    have hyp : y + η' • n ∈ interior K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hη'_pos, hnn, mul_one]; dsimp only [η']; linarith)
    have hym : y - η' • n ∈ interior K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hη'_pos, hnn, mul_one]; dsimp only [η']; linarith)
    let a : E2 := proj32 (Φ.symm (y - p))
    have hya : Φ (emb23 a) = y - p := by
      have hcoord2 : (Φ.symm (y - p)) 2 = 0 := by
        rw [← inner_e3_left, ← Φ.inner_map_map, Φ.apply_symm_apply]
        exact hinner0
      have hdec := emb23_proj32_add_e3_two (Φ.symm (y - p))
      rw [hcoord2, zero_smul, add_zero] at hdec
      calc Φ (emb23 a) = Φ (Φ.symm (y - p)) := congrArg Φ hdec
        _ = y - p := Φ.apply_symm_apply _
    -- Since fderiv h 0 = 0, |h (t • a)| < t * η' for sufficiently small t > 0
    have hderiv0 : HasDerivAt (fun t : ℝ => h (t • a)) 0 0 := by
      have hh_diff : HasFDerivAt h (0 : E2 →L[ℝ] ℝ) ((0 : ℝ) • a) := by
        rw [zero_smul, ← hdf0]
        exact (hc2.differentiable (by decide)).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • a) a 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const a
        rwa [one_smul] at h1
      have hcomp := hh_diff.comp_hasDerivAt 0 hline
      simpa only [Function.comp_def, zero_apply] using hcomp
    have htend : Tendsto (fun t : ℝ => (t - 0)⁻¹ * (h (t • a) - h ((0 : ℝ) • a))) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv0
      have hfun : slope (fun t : ℝ => h (t • a)) 0 =
          fun t : ℝ => (t - 0)⁻¹ * (h (t • a) - h ((0 : ℝ) • a)) := by
        funext t
        simp [slope, vsub_eq_sub, smul_eq_mul]
      rwa [hfun] at h1
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := htend (η' / 2) (by positivity)
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.isOpen_iff.mp hUo 0 h0U
    let t : ℝ := min (min (1 / 2) (δ1 / 2)) (δ2 / (2 * (‖a‖ + 1)))
    have ht_pos : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
    have hta_U : t • a ∈ U := hδ2 (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have ht_le : t ≤ δ2 / (2 * (‖a‖ + 1)) := min_le_right _ _
      have hden : 0 < 2 * (‖a‖ + 1) := by positivity
      calc t * ‖a‖ ≤ (δ2 / (2 * (‖a‖ + 1))) * ‖a‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg a)
        _ < (δ2 / (2 * (‖a‖ + 1))) * (2 * (‖a‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg a]) (div_pos hδ2_pos hden)
        _ = δ2 := div_mul_cancel₀ δ2 hden.ne')
    have hta_small : |h (t • a)| < t * η' := by
      have ht_lt1 : dist t 0 < δ1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
      have hslope := hδ1 ht_pos.ne' ht_lt1
      rw [Real.dist_eq, sub_zero, sub_zero, zero_smul, hh0, sub_zero, abs_mul,
        abs_inv, abs_of_pos ht_pos] at hslope
      have h1 : |h (t • a)| < t * (η' / 2) := (inv_mul_lt_iff₀ ht_pos).mp hslope
      linarith [mul_pos ht_pos hη'_pos]
    -- Both z+ and z- are in interior K, hence their convex combination chartPoint p Φ h (t • a) is!
    let zp : E3 := (1 - t) • p + t • (y + η' • n)
    let zm : E3 := (1 - t) • p + t • (y - η' • n)
    have hzp : zp ∈ interior K := convex_combo_mem_interior hK_conv hpK hyp ht_pos ht_le1
    have hzm : zm ∈ interior K := convex_combo_mem_interior hK_conv hpK hym ht_pos ht_le1
    let lam : ℝ := (t * η' + h (t • a)) / (2 * (t * η'))
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith [neg_abs_le (h (t • a))]) (by positivity)
    have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [le_abs_self (h (t • a))])
    have hcomb : (1 - lam) • zm + lam • zp = chartPoint p Φ h (t • a) := by
      have hzp_eq : zp = p + t • (y - p) + (t * η') • n := by
        dsimp only [zp]; rw [smul_add, smul_smul]; module
      have hzm_eq : zm = p + t • (y - p) - (t * η') • n := by
        dsimp only [zm]; rw [smul_sub, smul_smul]; module
      rw [hzp_eq, hzm_eq, chartPoint_eq, map_add, map_smul, map_smul, hya]
      have hcoef : lam * (t * η') - (1 - lam) * (t * η') = h (t • a) := by
        dsimp only [lam]; field_simp [(mul_pos ht_pos hη'_pos).ne']; ring
      calc (1 - lam) • (p + t • (y - p) - (t * η') • n) + lam • (p + t • (y - p) + (t * η') • n)
          = p + t • (y - p) + (lam * (t * η') - (1 - lam) * (t * η')) • n := by module
        _ = p + (t • (y - p) + Φ (h (t • a) • e3 2)) := by
            rw [hcoef, map_smul]; dsimp only [n]; abel
    have hmem_int : chartPoint p Φ h (t • a) ∈ interior K := by
      rw [← hcomb]
      exact hK_conv.interior hzm hzp (sub_nonneg.mpr hlam1) hlam0 (by ring)
    have hmem_fr : chartPoint p Φ h (t • a) ∈ frontier K := by
      have : chartPoint p Φ h (t • a) ∈ frontier K ∩ V := by
        rw [hSV]; exact ⟨t • a, hta_U, rfl⟩
      exact this.1
    exact hmem_fr.2 hmem_int
  -- Constant sign on connected interior K
  have h0_ne : inner ℝ n (0 - p) ≠ 0 := hne_zero 0 h0_int
  let σ : ℝ := if 0 < inner ℝ n p then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_pos : 0 < inner ℝ (σ • n) p := by
    rw [real_inner_smul_left]
    dsimp only [σ]
    split_ifs with hpos
    · linarith
    · push Not at hpos
      have hneg : inner ℝ n p < 0 := lt_of_le_of_ne hpos fun heq => by
        apply h0_ne; rw [zero_sub, inner_neg_right, heq, neg_zero]
      linarith
  have hlt_int : ∀ y ∈ interior K, inner ℝ (σ • n) (y - p) < 0 := by
    intro y hy
    by_contra hge
    push Not at hge
    have hgt : 0 < inner ℝ (σ • n) (y - p) := lt_of_le_of_ne hge fun heq => by
      apply hne_zero y hy
      rw [real_inner_smul_left] at heq
      rcases hσ_pm with hσ1 | hσ1 <;> (rw [hσ1] at heq; linarith)
    have h0_lt : inner ℝ (σ • n) (0 - p) < 0 := by
      rw [zero_sub, inner_neg_right]; linarith
    have hconn : IsConnected (interior K) := hK_conv.interior.isConnected ⟨0, h0_int⟩
    have hc : Continuous (fun z : E3 => inner ℝ (σ • n) (z - p)) :=
      (innerSL ℝ (σ • n)).continuous.comp (continuous_id.sub continuous_const)
    have h0_mem : (0 : ℝ) ∈ (fun z => inner ℝ (σ • n) (z - p)) '' interior K :=
      (hconn.image _ hc.continuousOn).isPreconnected.Icc_subset
        ⟨0, h0_int, rfl⟩ ⟨y, hy, rfl⟩ ⟨h0_lt.le, hgt.le⟩
    obtain ⟨w, hw, hw0⟩ := h0_mem
    dsimp only at hw0
    apply hne_zero w hw
    rw [real_inner_smul_left] at hw0
    rcases hσ_pm with hσ1 | hσ1 <;> (rw [hσ1] at hw0; linarith)
  have hle_K : ∀ y ∈ K, inner ℝ (σ • n) (y - p) ≤ 0 := by
    intro y hy
    by_contra hpos
    push Not at hpos
    have hinner_pos : 0 < inner ℝ (σ • n) (y - p) := hpos
    -- Take t small enough that (1-t)•y + t•0 ∈ interior K still has positive inner product!
    let A : ℝ := inner ℝ (σ • n) (y - p)
    let B : ℝ := inner ℝ (σ • n) p
    let t : ℝ := min (1 / 2) (A / (2 * (A + B)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hinner_pos (by linarith))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmem : (1 - t) • y + t • (0 : E3) ∈ interior K :=
      convex_combo_mem_interior hK_conv hy h0_int ht_pos ht_le1
    have hneg := hlt_int _ hmem
    have hcalc : inner ℝ (σ • n) ((1 - t) • y + t • (0 : E3) - p) = (1 - t) * A - t * B := by
      have heq : (1 - t) • y + t • (0 : E3) - p = (1 - t) • (y - p) - t • p := by module
      rw [heq, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    rw [hcalc] at hneg
    have ht_le : t ≤ A / (2 * (A + B)) := min_le_right _ _
    have h1 : t * (A + B) ≤ A / 2 := by
      have := mul_le_mul_of_nonneg_right ht_le (show 0 ≤ A + B by linarith)
      have hAB : A + B ≠ 0 := by linarith
      have hrhs : A / (2 * (A + B)) * (A + B) = A / 2 := by field_simp [hAB]
      linarith
    linarith
  exact ⟨σ, hσ_pm, hlt_int, hle_K, hσ_pos⟩

/-- Uniqueness of unit outward supporting normal at any smooth boundary point. -/
private lemma supporting_normal_unique {K : Set E3}
    (hK_comp : IsCompact K) (h0_int : (0 : E3) ∈ interior K)
    {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hGC : GraphChart (frontier K) p Φ h)
    {v1 v2 : E3} (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1)
    (h1 : ∀ y ∈ K, inner ℝ v1 (y - p) ≤ 0)
    (h2 : ∀ y ∈ K, inner ℝ v2 (y - p) ≤ 0) : v1 = v2 := by
  rcases hGC with ⟨hc2, hh0, hdf0, U, V, hUo, h0U, _, _, hSV⟩
  have hfr_sub_K : frontier K ⊆ K := by
    intro y hy; have := hy.1; rwa [hK_comp.isClosed.closure_eq] at this
  have horth : ∀ (v : E3), (∀ y ∈ K, inner ℝ v (y - p) ≤ 0) →
      ∀ w : E2, inner ℝ v (Φ (emb23 w)) = 0 := by
    intro v hv w
    let γ : ℝ → E3 := fun t => chartPoint p Φ h (t • w)
    have hloc : IsLocalMax (fun t : ℝ => inner ℝ v (γ t - p)) 0 := by
      have hnhds : {t : ℝ | t • w ∈ U} ∈ 𝓝 (0 : ℝ) :=
        (hUo.preimage (continuous_id.smul continuous_const)).mem_nhds (by simpa using h0U)
      filter_upwards [hnhds] with t ht
      have hmemK : γ t ∈ K := hfr_sub_K (by
        have : γ t ∈ frontier K ∩ V := by rw [hSV]; exact ⟨t • w, ht, rfl⟩
        exact this.1)
      have h0 : inner ℝ v (γ 0 - p) = 0 := by
        simp [γ, chartPoint_eq, hh0, emb23_apply]
      rw [h0]
      exact hv (γ t) hmemK
    have hderiv_h : HasDerivAt (fun t : ℝ => h (t • w)) 0 0 := by
      have hh_diff : HasFDerivAt h (0 : E2 →L[ℝ] ℝ) ((0 : ℝ) • w) := by
        rw [zero_smul, ← hdf0]
        exact (hc2.differentiable (by decide)).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        have h1 := (hasDerivAt_id (0 : ℝ)).smul_const w
        rwa [one_smul] at h1
      have hcomp := hh_diff.comp_hasDerivAt 0 hline
      simpa only [Function.comp_def, zero_apply] using hcomp
    have hderiv_γ : HasDerivAt (fun t : ℝ => γ t - p) (Φ (emb23 w)) 0 := by
      have heq : (fun t : ℝ => γ t - p) = fun t => t • Φ (emb23 w) + h (t • w) • Φ (e3 2) := by
        funext t; simp [γ, chartPoint_eq, map_add, map_smul]
      rw [heq]
      have h1' : HasDerivAt (fun t : ℝ => t • Φ (emb23 w)) (Φ (emb23 w)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Φ (emb23 w))
      have h2' : HasDerivAt (fun t : ℝ => h (t • w) • Φ (e3 2)) 0 0 := by
        simpa using hderiv_h.smul_const (Φ (e3 2))
      have hsum := h1'.add h2'
      rwa [add_zero] at hsum
    have hderiv_in : HasDerivAt (fun t : ℝ => inner ℝ v (γ t - p)) (inner ℝ v (Φ (emb23 w))) 0 :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hderiv_γ
    exact hloc.hasDerivAt_eq_zero hderiv_in
  have hpos_p : ∀ (v : E3), ‖v‖ = 1 → (∀ y ∈ K, inner ℝ v (y - p) ≤ 0) → 0 < inner ℝ v p := by
    intro v hvn hv
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
    have hmem : (δ / 2) • v ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        hvn, mul_one]; linarith))
    have hle := hv _ hmem
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hvn] at hle
    linarith
  have hpar : ∀ (v : E3), ‖v‖ = 1 → (∀ y ∈ K, inner ℝ v (y - p) ≤ 0) →
      v = inner ℝ v (Φ (e3 2)) • Φ (e3 2) := by
    intro v _ hv
    have hw0 : (Φ.symm v) 0 = 0 := by
      rw [← inner_e3_right, ← Φ.inner_map_map, Φ.apply_symm_apply]
      have : Φ (e3 0) = Φ (emb23 (e2 0)) := by
        congr 1; simp [emb23_apply, e2]
      rw [this]; exact horth v hv (e2 0)
    have hw1 : (Φ.symm v) 1 = 0 := by
      rw [← inner_e3_right, ← Φ.inner_map_map, Φ.apply_symm_apply]
      have : Φ (e3 1) = Φ (emb23 (e2 1)) := by
        congr 1; simp [emb23_apply, e2]
      rw [this]; exact horth v hv (e2 1)
    have hsymm : Φ.symm v = (Φ.symm v) 2 • e3 2 := by
      ext i; fin_cases i <;> simp [e3, hw0, hw1]
    have hcoeff : (Φ.symm v) 2 = inner ℝ v (Φ (e3 2)) := by
      rw [← inner_e3_right, ← Φ.inner_map_map, Φ.apply_symm_apply]
    calc v = Φ (Φ.symm v) := (Φ.apply_symm_apply v).symm
      _ = inner ℝ v (Φ (e3 2)) • Φ (e3 2) := by rw [hsymm, hcoeff, map_smul]
  have hp1 := hpar v1 hv1 h1
  have hp2 := hpar v2 hv2 h2
  set c1 : ℝ := inner ℝ v1 (Φ (e3 2))
  set c2 : ℝ := inner ℝ v2 (Φ (e3 2))
  have hc1 : |c1| = 1 := by
    have := hv1; rw [hp1, norm_smul, Real.norm_eq_abs, Φ.norm_map] at this
    simpa [e3] using this
  have hc2 : |c2| = 1 := by
    have := hv2; rw [hp2, norm_smul, Real.norm_eq_abs, Φ.norm_map] at this
    simpa [e3] using this
  have hpos1 : 0 < c1 * inner ℝ (Φ (e3 2)) p := by
    have := hpos_p v1 hv1 h1; rw [hp1, real_inner_smul_left] at this; exact this
  have hpos2 : 0 < c2 * inner ℝ (Φ (e3 2)) p := by
    have := hpos_p v2 hv2 h2; rw [hp2, real_inner_smul_left] at this; exact this
  have heq_c : c1 = c2 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc1 with h1' | h1' <;>
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc2 with h2' | h2' <;>
    nlinarith
  rw [hp1, hp2, heq_c]

/-- Chart unit normal vector field `gUnit Φ h x` for a `C²` graph chart. -/
private noncomputable def gRaw (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) : E3 :=
  Φ ((-(fderiv ℝ h x (e2 0))) • e3 0 + (-(fderiv ℝ h x (e2 1))) • e3 1 + e3 2)

private noncomputable def gUnit (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) : E3 :=
  ‖gRaw Φ h x‖⁻¹ • gRaw Φ h x

private lemma gRaw_norm_ge_one (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    1 ≤ ‖gRaw Φ h x‖ := by
  have hsq : 1 ≤ ‖gRaw Φ h x‖ ^ 2 := by
    rw [gRaw, Φ.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [e3]
    nlinarith [sq_nonneg (fderiv ℝ h x (e2 0)), sq_nonneg (fderiv ℝ h x (e2 1))]
  nlinarith [norm_nonneg (gRaw Φ h x)]

private lemma gUnit_norm (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    ‖gUnit Φ h x‖ = 1 := by
  have hpos : 0 < ‖gRaw Φ h x‖ := lt_of_lt_of_le zero_lt_one (gRaw_norm_ge_one Φ h x)
  rw [gUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma gUnit_zero {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ} (hdf0 : fderiv ℝ h 0 = 0) :
    gUnit Φ h 0 = Φ (e3 2) := by
  have hraw : gRaw Φ h 0 = Φ (e3 2) := by rw [gRaw, hdf0]; simp
  have hnorm : ‖gRaw Φ h 0‖ = 1 := by rw [hraw, Φ.norm_map]; simp [e3]
  rw [gUnit, hnorm, hraw, inv_one, one_smul]

private lemma gUnit_contDiff {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ} (hc2 : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (gUnit Φ h) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ h) := hc2.fderiv_right (by norm_num)
  have hd0 : ContDiff ℝ 1 (fun x => fderiv ℝ h x (e2 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2 0)).contDiff.of_le le_top).comp hdf
  have hd1 : ContDiff ℝ 1 (fun x => fderiv ℝ h x (e2 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).contDiff.of_le le_top).comp hdf
  have hraw_cd : ContDiff ℝ 1 (gRaw Φ h) := by
    unfold gRaw
    exact (Φ.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.of_le le_top).comp
      (((hd0.neg.smul contDiff_const).add (hd1.neg.smul contDiff_const)).add contDiff_const)
  have hnz : ∀ x, gRaw Φ h x ≠ 0 := fun x h0 => by
    have := gRaw_norm_ge_one Φ h x; rw [h0, norm_zero] at this; linarith
  have hnorm_cd : ContDiff ℝ 1 (fun x => ‖gRaw Φ h x‖) :=
    contDiff_iff_contDiffAt.mpr fun x => (hraw_cd.contDiffAt).norm ℝ (hnz x)
  have hinv_cd : ContDiff ℝ 1 (fun x => ‖gRaw Φ h x‖⁻¹) :=
    hnorm_cd.inv fun x => norm_ne_zero_iff.mpr (hnz x)
  exact hinv_cd.smul hraw_cd

/-- Formula for `fderiv ℝ (gUnit Φ h) 0` when `fderiv ℝ h 0 = 0`. -/
private lemma fderiv_gUnit_zero {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc2 : ContDiff ℝ 2 h) (hdf0 : fderiv ℝ h 0 = 0) (u v : E2) :
    inner ℝ (fderiv ℝ (gUnit Φ h) 0 u) (Φ (emb23 v)) = - iteratedFDeriv ℝ 2 h 0 ![u, v] := by
  have hdf_cd : ContDiff ℝ 1 (fderiv ℝ h) := hc2.fderiv_right (by norm_num)
  have hd0 : HasFDerivAt (fun x => -(fderiv ℝ h x (e2 0)))
      (-((ContinuousLinearMap.apply ℝ ℝ (e2 0)).comp (fderiv ℝ (fderiv ℝ h) 0))) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2 0)).hasFDerivAt.comp 0
      (hdf_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).neg
  have hd1 : HasFDerivAt (fun x => -(fderiv ℝ h x (e2 1)))
      (-((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp (fderiv ℝ (fderiv ℝ h) 0))) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).hasFDerivAt.comp 0
      (hdf_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt).neg
  let Lraw : E2 →L[ℝ] E3 :=
    Φ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((-((ContinuousLinearMap.apply ℝ ℝ (e2 0)).comp (fderiv ℝ (fderiv ℝ h) 0))).smulRight (e3 0)) +
       ((-((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp (fderiv ℝ (fderiv ℝ h) 0))).smulRight (e3 1)))
  have hraw_fderiv : HasFDerivAt (gRaw Φ h) Lraw 0 := by
    have hinner : HasFDerivAt
        (fun x => (-(fderiv ℝ h x (e2 0))) • e3 0 + (-(fderiv ℝ h x (e2 1))) • e3 1 + e3 2)
        (((-((ContinuousLinearMap.apply ℝ ℝ (e2 0)).comp (fderiv ℝ (fderiv ℝ h) 0))).smulRight (e3 0)) +
         ((-((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp (fderiv ℝ (fderiv ℝ h) 0))).smulRight (e3 1))) 0 := by
      have h1 := ((hd0.smul_const (e3 0)).add (hd1.smul_const (e3 1))).add (hasFDerivAt_const (e3 2) 0)
      rwa [add_zero] at h1
    exact Φ.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 hinner
  have hraw0 : gRaw Φ h 0 = Φ (e3 2) := by rw [gRaw, hdf0]; simp
  have hraw0_norm : ‖gRaw Φ h 0‖ = 1 := by rw [hraw0, Φ.norm_map]; simp [e3]
  have hraw0_ne : gRaw Φ h 0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hraw0_norm; norm_num at hraw0_norm
  -- Derivative of ‖gRaw‖² at 0 is 0 because Lraw u ⊥ gRaw 0 = Φ(e3 2)
  have hnorm_sq_deriv : HasFDerivAt (fun x => ‖gRaw Φ h x‖ ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
    have hsq_eq : (fun x => ‖gRaw Φ h x‖ ^ 2) = fun x => inner ℝ (gRaw Φ h x) (gRaw Φ h x) :=
      funext fun x => (real_inner_self_eq_norm_sq _).symm
    rw [hsq_eq]
    have h1 := hraw_fderiv.inner ℝ hraw_fderiv
    have hzero : (fderivInnerCLM ℝ (gRaw Φ h 0, gRaw Φ h 0)).comp (Lraw.prod Lraw) = 0 := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, zero_apply, hraw0, Lraw]
      have hLw : Φ.toContinuousLinearEquiv.toContinuousLinearMap
          (((-(ContinuousLinearMap.apply ℝ ℝ (e2 0) ∘L fderiv ℝ (fderiv ℝ h) 0)).smulRight (e3 0) +
            (-(ContinuousLinearMap.apply ℝ ℝ (e2 1) ∘L fderiv ℝ (fderiv ℝ h) 0)).smulRight (e3 1)) w) =
          Φ ((-(fderiv ℝ (fderiv ℝ h) 0 w (e2 0))) • e3 0 +
            (-(fderiv ℝ (fderiv ℝ h) 0 w (e2 1))) • e3 1) := rfl
      rw [hLw, Φ.inner_map_map, Φ.inner_map_map]
      simp [e3, inner_add_left, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
    rwa [hzero] at h1
  have hnorm_deriv : HasFDerivAt (fun x => ‖gRaw Φ h x‖) (0 : E2 →L[ℝ] ℝ) 0 := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖gRaw Φ h 0‖ ^ 2))) (‖gRaw Φ h 0‖ ^ 2) :=
      Real.hasDerivAt_sqrt (by rw [hraw0_norm]; norm_num)
    have hcomp : HasFDerivAt (fun x => Real.sqrt (‖gRaw Φ h x‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖gRaw Φ h 0‖ ^ 2))) • (0 : E2 →L[ℝ] ℝ)) 0 :=
      hsqrt.comp_hasFDerivAt 0 hnorm_sq_deriv
    rw [smul_zero] at hcomp
    have heq : (fun x => Real.sqrt (‖gRaw Φ h x‖ ^ 2)) = fun x => ‖gRaw Φ h x‖ :=
      funext fun x => Real.sqrt_sq (norm_nonneg _)
    rwa [heq] at hcomp
  have hinv_deriv : HasFDerivAt (fun x => ‖gRaw Φ h x‖⁻¹) (0 : E2 →L[ℝ] ℝ) 0 := by
    have hi : HasFDerivAt (fun x => (‖gRaw Φ h x‖)⁻¹)
        ((-(‖gRaw Φ h 0‖ ^ 2)⁻¹) • (0 : E2 →L[ℝ] ℝ)) 0 :=
      (hasDerivAt_inv (x := ‖gRaw Φ h 0‖) (by rw [hraw0_norm]; norm_num)).comp_hasFDerivAt 0
        hnorm_deriv
    rwa [smul_zero] at hi
  have hgUnit_deriv : HasFDerivAt (gUnit Φ h) Lraw 0 := by
    have hsmul := hinv_deriv.smul hraw_fderiv
    simp only [hraw0_norm, inv_one, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] at hsmul
    exact hsmul
  have hLraw_u : Lraw u = Φ ((-(fderiv ℝ (fderiv ℝ h) 0 u (e2 0))) • e3 0 +
      (-(fderiv ℝ (fderiv ℝ h) 0 u (e2 1))) • e3 1) := rfl
  rw [hgUnit_deriv.fderiv, hLraw_u, Φ.inner_map_map]
  have hv_decomp : v = v 0 • e2 0 + v 1 • e2 1 := by
    ext i; fin_cases i <;> simp [e2]
  rw [iteratedFDeriv_two_apply]
  have hlin : fderiv ℝ (fderiv ℝ h) 0 u v =
      v 0 * fderiv ℝ (fderiv ℝ h) 0 u (e2 0) + v 1 * fderiv ℝ (fderiv ℝ h) 0 u (e2 1) := by
    conv_lhs => rw [hv_decomp]
    simp [map_add, map_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hlin]
  simp [emb23_apply, inner_add_left, inner_add_right, real_inner_smul_right, e3,
    EuclideanSpace.inner_single_right]
  ring

/-- Local chart formula for the intrinsic normal `N` on a small ball around `0 ∈ U`. -/
private lemma chart_normal_eq_gUnit {K : Set E3}
    (hK_comp : IsCompact K)
    (N : E3 → E3)
    (hN_norm : ∀ q ∈ frontier K, ‖N q‖ = 1)
    (hN_supp : ∀ q ∈ frontier K, ∀ y ∈ K, inner ℝ (N q) (y - q) ≤ 0)
    (hN_pos : ∀ q ∈ frontier K, 0 < inner ℝ (N q) q)
    {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hGC : GraphChart (frontier K) p Φ h) :
    ∃ r : ℝ, 0 < r ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Metric.ball (0 : E2) r ⊆ (Classical.choose hGC.2.2.2) ∧
      ∀ x ∈ Metric.ball (0 : E2) r,
        chartPoint p Φ h x ∈ frontier K ∧
        N (chartPoint p Φ h x) = σ • gUnit Φ h x := by
  have hfr_sub_K : frontier K ⊆ K := by
    intro y hy; have := hy.1; rwa [hK_comp.isClosed.closure_eq] at this
  rcases hGC with ⟨hc2, hh0, hdf0, hUV⟩
  let U := Classical.choose hUV
  have hUV' := Classical.choose_spec hUV
  let V := Classical.choose hUV'
  obtain ⟨hUo, h0U, hVo, hpV, hSV⟩ := Classical.choose_spec hUV'
  obtain ⟨r, hr_pos, hball_U⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hchart_fr : ∀ x ∈ Metric.ball (0 : E2) r, chartPoint p Φ h x ∈ frontier K := by
    intro x hx
    have : chartPoint p Φ h x ∈ frontier K ∩ V := by rw [hSV]; exact ⟨x, hball_U hx, rfl⟩
    exact this.1
  -- At every x ∈ ball 0 r, N(chartPoint x) = ± gUnit Φ h x
  have hpm : ∀ x ∈ Metric.ball (0 : E2) r,
      N (chartPoint p Φ h x) = gUnit Φ h x ∨ N (chartPoint p Φ h x) = -gUnit Φ h x := by
    intro x hx
    set q := chartPoint p Φ h x
    have hq : q ∈ frontier K := hchart_fr x hx
    have horth : ∀ w : E2,
        inner ℝ (N q) (Φ (emb23 w + fderiv ℝ h x w • e3 2)) = 0 := by
      intro w
      let γ : ℝ → E3 := fun t => chartPoint p Φ h (x + t • w)
      have hloc : IsLocalMax (fun t : ℝ => inner ℝ (N q) (γ t - q)) 0 := by
        have hnhds : {t : ℝ | x + t • w ∈ U} ∈ 𝓝 (0 : ℝ) :=
          (hUo.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
            (by simpa using hball_U hx)
        filter_upwards [hnhds] with t ht
        have hmemK : γ t ∈ K := hfr_sub_K (by
          have : γ t ∈ frontier K ∩ V := by rw [hSV]; exact ⟨x + t • w, ht, rfl⟩
          exact this.1)
        have h0 : inner ℝ (N q) (γ 0 - q) = 0 := by simp [γ, q]
        rw [h0]
        exact hN_supp q hq (γ t) hmemK
      have hderiv_h : HasDerivAt (fun t : ℝ => h (x + t • w)) (fderiv ℝ h x w) 0 := by
        have hdiff : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • w) := by
          rw [zero_smul, add_zero]
          exact (hc2.differentiable (by decide)).differentiableAt.hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
          rwa [zero_add, one_smul] at h1
        exact hdiff.comp_hasDerivAt 0 hline
      have hderiv_γ : HasDerivAt (fun t : ℝ => γ t - q)
          (Φ (emb23 w + fderiv ℝ h x w • e3 2)) 0 := by
        have heq : (fun t : ℝ => γ t - q) =
            fun t => t • Φ (emb23 w) + (h (x + t • w) - h x) • Φ (e3 2) := by
          funext t
          simp only [γ, q, chartPoint_eq, map_add, map_smul]
          rw [sub_smul]
          abel
        rw [heq]
        have h1' : HasDerivAt (fun t : ℝ => t • Φ (emb23 w)) (Φ (emb23 w)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Φ (emb23 w))
        have h2' : HasDerivAt (fun t : ℝ => (h (x + t • w) - h x) • Φ (e3 2))
            (fderiv ℝ h x w • Φ (e3 2)) 0 := by
          simpa using (hderiv_h.sub_const (h x)).smul_const (Φ (e3 2))
        have hsum := h1'.add h2'
        rwa [← map_smul, ← map_add] at hsum
      exact hloc.hasDerivAt_eq_zero ((innerSL ℝ (N q)).hasFDerivAt.comp_hasDerivAt 0 hderiv_γ)
    let v : E3 := Φ.symm (N q)
    have hv0 : v 0 + fderiv ℝ h x (e2 0) * v 2 = 0 := by
      have h0 := horth (e2 0)
      rw [← Φ.apply_symm_apply (N q), Φ.inner_map_map] at h0
      simpa [v, emb23_apply, e2, e3, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, PiLp.single_apply, mul_comm] using h0
    have hv1 : v 1 + fderiv ℝ h x (e2 1) * v 2 = 0 := by
      have h1 := horth (e2 1)
      rw [← Φ.apply_symm_apply (N q), Φ.inner_map_map] at h1
      simpa [v, emb23_apply, e2, e3, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, PiLp.single_apply, mul_comm] using h1
    have hNq_eq : N q = v 2 • gRaw Φ h x := by
      have hv_eq : v = v 2 • ((-(fderiv ℝ h x (e2 0))) • e3 0 +
          (-(fderiv ℝ h x (e2 1))) • e3 1 + e3 2) := by
        ext i; fin_cases i
        · simp [e3]; linarith
        · simp [e3]; linarith
        · simp [e3]
      calc N q = Φ v := (Φ.apply_symm_apply _).symm
        _ = v 2 • gRaw Φ h x := by
            conv_lhs => rw [hv_eq]
            rw [map_smul]; rfl
    have hnorm1 : |v 2| * ‖gRaw Φ h x‖ = 1 := by
      have := hN_norm q hq
      rwa [hNq_eq, norm_smul, Real.norm_eq_abs] at this
    have hraw_pos : 0 < ‖gRaw Φ h x‖ := lt_of_lt_of_le zero_lt_one (gRaw_norm_ge_one Φ h x)
    have hv2_abs : |v 2| = ‖gRaw Φ h x‖⁻¹ := by
      field_simp [hraw_pos.ne']; exact hnorm1
    rcases abs_eq (inv_nonneg.mpr hraw_pos.le) |>.mp hv2_abs with hv2p | hv2m
    · left; rw [hNq_eq, hv2p]; rfl
    · right; rw [hNq_eq, hv2m, neg_smul]; rfl
  -- Sign is constant on connected ball 0 r because ⟨gUnit x, chartPoint x⟩ never vanishes
  have hinner_ne : ∀ x ∈ Metric.ball (0 : E2) r,
      inner ℝ (gUnit Φ h x) (chartPoint p Φ h x) ≠ 0 := by
    intro x hx
    have hpos := hN_pos _ (hchart_fr x hx)
    rcases hpm x hx with heq | heq
    · rw [← heq]; exact hpos.ne'
    · intro h0; rw [heq, inner_neg_left, h0, neg_zero] at hpos; linarith
  have hinner_cont : Continuous (fun x => inner ℝ (gUnit Φ h x) (chartPoint p Φ h x)) := by
    have hc1 : Continuous (gUnit Φ h) := (gUnit_contDiff hc2).continuous
    have hc2' : Continuous (chartPoint p Φ h) := by
      unfold chartPoint
      have hh_cont : Continuous h := hc2.continuous
      exact continuous_const.add (Φ.continuous.comp
        (((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.smul continuous_const).add
         ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.smul continuous_const) |>.add
         (hh_cont.smul continuous_const)))
    exact Continuous.inner hc1 hc2'
  let σ : ℝ := if 0 < inner ℝ (gUnit Φ h 0) (chartPoint p Φ h 0) then 1 else -1
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_pos0 : 0 < inner ℝ (σ • gUnit Φ h 0) (chartPoint p Φ h 0) := by
    rw [real_inner_smul_left]
    dsimp only [σ]
    split_ifs with hpos
    · linarith
    · push Not at hpos
      have hne := hinner_ne 0 (Metric.mem_ball_self hr_pos)
      have hlt : inner ℝ (gUnit Φ h 0) (chartPoint p Φ h 0) < 0 := lt_of_le_of_ne hpos hne
      linarith
  have hσ_pos_all : ∀ x ∈ Metric.ball (0 : E2) r,
      0 < inner ℝ (σ • gUnit Φ h x) (chartPoint p Φ h x) := by
    intro x hx
    by_contra hle
    push Not at hle
    have hconn : IsConnected (Metric.ball (0 : E2) r) :=
      (convex_ball (0 : E2) r).isConnected ⟨0, Metric.mem_ball_self hr_pos⟩
    have hc : Continuous (fun z => inner ℝ (σ • gUnit Φ h z) (chartPoint p Φ h z)) := by
      have heq : (fun z => inner ℝ (σ • gUnit Φ h z) (chartPoint p Φ h z)) =
          fun z => σ * inner ℝ (gUnit Φ h z) (chartPoint p Φ h z) :=
        funext fun z => real_inner_smul_left _ _ _
      rw [heq]; exact continuous_const.mul hinner_cont
    have h0_mem : (0 : ℝ) ∈
        (fun z => inner ℝ (σ • gUnit Φ h z) (chartPoint p Φ h z)) '' Metric.ball (0 : E2) r :=
      (hconn.image _ hc.continuousOn).isPreconnected.Icc_subset
        ⟨x, hx, rfl⟩ ⟨0, Metric.mem_ball_self hr_pos, rfl⟩ ⟨hle, hσ_pos0.le⟩
    obtain ⟨w, hw, hw0⟩ := h0_mem
    dsimp only at hw0
    rw [real_inner_smul_left] at hw0
    rcases hσ_pm with hσ1 | hσ1 <;> (rw [hσ1] at hw0; exact hinner_ne w hw (by linarith))
  refine ⟨r, hr_pos, σ, hσ_pm, hball_U, fun x hx => ⟨hchart_fr x hx, ?_⟩⟩
  have hposN := hN_pos _ (hchart_fr x hx)
  have hposG := hσ_pos_all x hx
  rcases hpm x hx with heq | heq <;> rcases hσ_pm with hσ1 | hσ1
  · rw [heq, hσ1, one_smul]
  · rw [heq] at hposN; rw [hσ1, neg_one_smul, inner_neg_left] at hposG; linarith
  · rw [heq, inner_neg_left] at hposN; rw [hσ1, one_smul] at hposG; linarith
  · rw [heq, hσ1, neg_one_smul]

/-- Ambient `C¹` extension of a chart's unit normal field. -/
private noncomputable def chartNormalExt (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (σ : ℝ) :
    E3 → E3 :=
  fun y => σ • gUnit Φ h (proj32 (Φ.symm (y - p)))

private lemma chartNormalExt_contDiff {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc2 : ContDiff ℝ 2 h) (σ : ℝ) :
    ContDiff ℝ 1 (chartNormalExt p Φ h σ) := by
  unfold chartNormalExt
  have hlin : ContDiff ℝ 1 (fun y : E3 => proj32 (Φ.symm (y - p))) :=
    ((proj32.comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.of_le le_top).comp
      (contDiff_id.sub contDiff_const)
  exact ((gUnit_contDiff hc2).comp hlin).const_smul σ

/-- Continuous radial projection from `S²` onto `frontier K` for compact convex `K` with `0 ∈ int K`. -/
private lemma radial_frontier_map {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0_int : (0 : E3) ∈ interior K) :
    ∃ ρ : E3 → ℝ, ContinuousOn ρ S2 ∧ (∀ u ∈ S2, 0 < ρ u) ∧
      (∀ u ∈ S2, ρ u • u ∈ frontier K) := by
  obtain ⟨rmin, hrmin_pos, hball_int⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
  obtain ⟨rmax, hrmax⟩ := hK_comp.isBounded.subset_closedBall (0 : E3)
  let ρ : E3 → ℝ := fun u => sSup {t : ℝ | 0 ≤ t ∧ t • u ∈ K}
  have hρ_bdd : ∀ u ∈ S2, BddAbove {t : ℝ | 0 ≤ t ∧ t • u ∈ K} := fun u hu =>
    ⟨max rmax 1, fun t ht => by
      have hle : ‖t • u‖ ≤ rmax := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hrmax ht.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mem_S2_iff.mp hu, mul_one] at hle
      exact hle.trans (le_max_left _ _)⟩
  have hρ_mem0 : ∀ u ∈ S2, rmin / 2 ∈ {t : ℝ | 0 ≤ t ∧ t • u ∈ K} := fun u hu => by
    refine ⟨by positivity, interior_subset (hball_int ?_)⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mem_S2_iff.mp hu, mul_one]
    linarith
  have hρ_pos : ∀ u ∈ S2, 0 < ρ u := fun u hu =>
    lt_of_lt_of_le (by positivity) (le_csSup (hρ_bdd u hu) (hρ_mem0 u hu))
  have hr_fr : ∀ u ∈ S2, ρ u • u ∈ frontier K := by
    intro u hu
    have hnu : ‖u‖ = 1 := mem_S2_iff.mp hu
    have hpos : 0 < ρ u := hρ_pos u hu
    have hcl_set : IsClosed {t : ℝ | 0 ≤ t ∧ t • u ∈ K} :=
      isClosed_Ici.inter (hK_comp.isClosed.preimage (continuous_id.smul continuous_const))
    have hmemK : ρ u • u ∈ K := (hcl_set.csSup_mem ⟨_, hρ_mem0 u hu⟩ (hρ_bdd u hu)).2
    refine ⟨subset_closure hmemK, ?_⟩
    intro hint
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hmem_gt : (ρ u + δ / 2) • u ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (ρ u + δ / 2) • u - ρ u • u = (δ / 2) • u := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnu, mul_one]; linarith))
    have hle : ρ u + δ / 2 ≤ ρ u := le_csSup (hρ_bdd u hu) ⟨by linarith, hmem_gt⟩
    linarith
  have hρ_cont : ContinuousOn ρ S2 := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    have hpos : 0 < ρ u := hρ_pos u hu
    let ε' : ℝ := min (ε / 2) (ρ u / 2)
    have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
    have hmemK : ρ u • u ∈ K := by
      have := (hr_fr u hu).1; rwa [hK_comp.isClosed.closure_eq] at this
    have hlow_int : (ρ u - ε') • u ∈ interior K := by
      let t : ℝ := ε' / ρ u
      have ht0 : 0 < t := div_pos hε'_pos hpos
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr ((min_le_right _ _).trans (by linarith))
      have heq : (1 - t) • (ρ u • u) + t • (0 : E3) = (ρ u - ε') • u := by
        dsimp only [t]; rw [smul_zero, add_zero, smul_smul]; congr 1
        field_simp [hpos.ne']
      rw [← heq]
      exact convex_combo_mem_interior hK_conv hmemK h0_int ht0 ht1
    have hhigh_out : (ρ u + ε') • u ∈ Kᶜ := fun hmem => by
      have hle : ρ u + ε' ≤ ρ u := le_csSup (hρ_bdd u hu) ⟨by linarith, hmem⟩
      linarith
    have hnhds1 : {w : E3 | (ρ u - ε') • w ∈ interior K} ∈ 𝓝 u :=
      (isOpen_interior.preimage (continuous_id.const_smul (ρ u - ε'))).mem_nhds hlow_int
    have hnhds2 : {w : E3 | (ρ u + ε') • w ∈ Kᶜ} ∈ 𝓝 u :=
      (hK_comp.isClosed.isOpen_compl.preimage (continuous_id.const_smul (ρ u + ε'))).mem_nhds hhigh_out
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨δ, hδ_pos, fun w hw hdw => ?_⟩
    obtain ⟨hw_in, hw_out⟩ := hδ hdw
    have hge : ρ u - ε' ≤ ρ w :=
      le_csSup (hρ_bdd w hw) ⟨by linarith [min_le_right (ε / 2) (ρ u / 2)], interior_subset hw_in⟩
    have hle : ρ w ≤ ρ u + ε' := by
      by_contra hgt
      push Not at hgt
      have hmemKw : ρ w • w ∈ K := by
        have := (hr_fr w hw).1; rwa [hK_comp.isClosed.closure_eq] at this
      let s : ℝ := (ρ u + ε') / ρ w
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (hρ_pos w hw).le
      have hs1 : s ≤ 1 := (div_le_one (hρ_pos w hw)).mpr hgt.le
      have heq : (1 - s) • (0 : E3) + s • (ρ w • w) = (ρ u + ε') • w := by
        dsimp only [s]; rw [smul_zero, zero_add, smul_smul]; congr 1
        field_simp [(hρ_pos w hw).ne']
      exact hw_out (heq ▸ hK_conv (interior_subset h0_int) hmemKw (sub_nonneg.mpr hs1) hs0 (by ring))
    rw [Real.dist_eq, abs_lt]
    have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    constructor <;> linarith
  exact ⟨ρ, hρ_cont, hρ_pos, hr_fr⟩

/-- Elementary algebraic half-angle factorization for unit vectors `(c, s)` with `c² + s² = 1`. -/
private lemma unit_half_angle_split {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ u0 u1 : ℝ, u0 ^ 2 = (1 + c) / 2 ∧ u1 ^ 2 = (1 - c) / 2 ∧ u0 * u1 = s / 2 := by
  by_cases hc : 0 ≤ c
  · let d : ℝ := Real.sqrt (2 * (1 + c))
    have h1c : (1 + c) ≠ 0 := by linarith
    have hd_sq : d ^ 2 = 2 * (1 + c) := Real.sq_sqrt (by linarith)
    refine ⟨(1 + c) / d, s / d, ?_, ?_, ?_⟩
    · rw [div_pow, hd_sq]; field_simp [h1c]
    · rw [div_pow, hd_sq]
      have hs2 : s ^ 2 = (1 - c) * (1 + c) := by nlinarith
      rw [hs2]; field_simp [h1c]
    · rw [div_mul_div_comm, ← pow_two, hd_sq]; field_simp [h1c]
  · push Not at hc
    let d : ℝ := Real.sqrt (2 * (1 - c))
    have h1c : (1 - c) ≠ 0 := by linarith
    have hd_sq : d ^ 2 = 2 * (1 - c) := Real.sq_sqrt (by linarith)
    refine ⟨s / d, (1 - c) / d, ?_, ?_, ?_⟩
    · rw [div_pow, hd_sq]
      have hs2 : s ^ 2 = (1 - c) * (1 + c) := by nlinarith
      rw [hs2]; field_simp [h1c]
    · rw [div_pow, hd_sq]; field_simp [h1c]
    · rw [div_mul_div_comm, ← pow_two, hd_sq]; field_simp [h1c]

/-- Rank-1 principal-direction projection at a single non-umbilic point `q ∈ frontier K`. -/
private lemma principal_proj_at_point {K : Set E3} {q nq : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3}
    {h : E2 → ℝ} {σ : ℝ} (hGC : GraphChart (frontier K) q Φ h) (hσ : σ = 1 ∨ σ = -1)
    (hnq : nq = σ • Φ (e3 2)) (hno_umb : ¬ IsUmbilic (frontier K) q) :
    let Lq : E3 →L[ℝ] E3 := (fderiv ℝ (chartNormalExt q Φ h σ) q).comp (projOrth nq)
    let Aq : E3 →L[ℝ] E3 := Lq - (tr3 Lq / 2) • projOrth nq
    let μq : ℝ := Real.sqrt ((1 / 2 : ℝ) * tr3 (Aq.comp Aq))
    let Pq : E3 →L[ℝ] E3 := (1 / 2 : ℝ) • (projOrth nq + μq⁻¹ • Aq)
    0 < μq ∧ ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ nq e = 0 ∧ ∀ x : E3, Pq x = inner ℝ e x • e := by
  intro Lq Aq μq Pq
  have hnq_norm : ‖nq‖ = 1 := by
    rw [hnq, norm_smul, Real.norm_eq_abs, Φ.norm_map]; rcases hσ with rfl | rfl <;> simp [e3]
  have hfd_ext : fderiv ℝ (chartNormalExt q Φ h σ) q =
      σ • ((fderiv ℝ (gUnit Φ h) 0).comp
        (proj32.comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
    have hlin : HasFDerivAt (fun y : E3 => proj32 (Φ.symm (y - q)))
        (proj32.comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap) q := by
      have h1 := (proj32.comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp q
        ((hasFDerivAt_id q).sub_const q)
      rwa [ContinuousLinearMap.comp_id] at h1
    have hg : HasFDerivAt (gUnit Φ h) (fderiv ℝ (gUnit Φ h) 0) (proj32 (Φ.symm (q - q))) := by
      have hq0 : proj32 (Φ.symm (q - q)) = 0 := by simp
      rw [hq0]
      exact ((gUnit_contDiff hGC.1).differentiable (by decide)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (chartNormalExt q Φ h σ)
        (σ • ((fderiv ℝ (gUnit Φ h) 0).comp
          (proj32.comp Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap))) q :=
      (hg.comp q hlin).const_smul σ
    exact hcomp.fderiv
  let b0 : E3 := Φ (e3 0)
  let b1 : E3 := Φ (e3 1)
  let b2 : E3 := Φ (e3 2)
  have hb0_orth : inner ℝ nq b0 = 0 := by
    rw [hnq, real_inner_smul_left, Φ.inner_map_map]; simp [e3, EuclideanSpace.inner_single_right]
  have hb1_orth : inner ℝ nq b1 = 0 := by
    rw [hnq, real_inner_smul_left, Φ.inner_map_map]; simp [e3, EuclideanSpace.inner_single_right]
  have hL_apply : ∀ u : E2, Lq (Φ (emb23 u)) = σ • fderiv ℝ (gUnit Φ h) 0 u := by
    intro u
    have hu_orth : inner ℝ nq (Φ (emb23 u)) = 0 := by
      rw [hnq, real_inner_smul_left, Φ.inner_map_map, real_inner_comm, inner_emb23_e3_two, mul_zero]
    rw [show Lq = (fderiv ℝ (chartNormalExt q Φ h σ) q).comp (projOrth nq) from rfl,
      ContinuousLinearMap.comp_apply, projOrth_of_orth hu_orth, hfd_ext]
    simp [proj32_emb23]
  have hL_inner : ∀ u v : E2,
      inner ℝ (Lq (Φ (emb23 u))) (Φ (emb23 v)) = -σ * iteratedFDeriv ℝ 2 h 0 ![u, v] := by
    intro u v
    rw [hL_apply u, real_inner_smul_left, fderiv_gUnit_zero hGC.1 hGC.2.2.1 u v]
    ring
  have hN_b2 : b2 = σ • nq := by
    rw [hnq, smul_smul]; rcases hσ with rfl | rfl <;> simp [b2]
  have hL_b2 : Lq b2 = 0 := by
    rw [hN_b2, map_smul]
    simp only [Lq, ContinuousLinearMap.comp_apply, projOrth_self_eq_zero hnq_norm, map_zero, smul_zero]
  have hL_orth_b2 : ∀ x : E3, inner ℝ (Lq x) b2 = 0 := by
    intro x
    have hg_orth : ∀ u : E2, inner ℝ (fderiv ℝ (gUnit Φ h) 0 u) b2 = 0 := by
      intro u
      have hconst : HasFDerivAt (fun z => inner ℝ (gUnit Φ h z) (gUnit Φ h z)) (0 : E2 →L[ℝ] ℝ) 0 := by
        have heq : (fun z => inner ℝ (gUnit Φ h z) (gUnit Φ h z)) = fun _ => (1 : ℝ) := by
          funext z; rw [real_inner_self_eq_norm_sq, gUnit_norm, one_pow]
        rw [heq]; exact hasFDerivAt_const 1 0
      have hd : HasFDerivAt (gUnit Φ h) (fderiv ℝ (gUnit Φ h) 0) 0 :=
        ((gUnit_contDiff hGC.1).differentiable (by decide)).differentiableAt.hasFDerivAt
      have heq_f := (hd.inner ℝ hd).unique hconst
      have hu := congrArg (fun F : E2 →L[ℝ] ℝ => F u) heq_f
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, zero_apply, gUnit_zero hGC.2.2.1] at hu
      change inner ℝ (fderiv ℝ (gUnit Φ h) 0 u) (Φ (e3 2)) = 0
      rw [real_inner_comm (fderiv ℝ (gUnit Φ h) 0 u) (Φ (e3 2))] at hu
      linarith
    simp only [Lq, ContinuousLinearMap.comp_apply, hfd_ext, smul_apply, real_inner_smul_left]
    rw [hg_orth, mul_zero]
  let L00 : ℝ := inner ℝ (Lq b0) b0
  let L01 : ℝ := inner ℝ (Lq b0) b1
  let L10 : ℝ := inner ℝ (Lq b1) b0
  let L11 : ℝ := inner ℝ (Lq b1) b1
  have hsymm01 : L01 = L10 := by
    have hb0_e : b0 = Φ (emb23 (e2 0)) := by simp [b0, emb23_apply, e2]
    have hb1_e : b1 = Φ (emb23 (e2 1)) := by simp [b1, emb23_apply, e2]
    dsimp only [L01, L10]
    rw [hb0_e, hb1_e, hL_inner, hL_inner, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg ((-σ) * ·)
      ((hGC.1.contDiffAt (x := (0 : E2))).isSymmSndFDerivAt (by simp) (e2 0) (e2 1))
  have htrL : tr3 Lq = L00 + L11 := by
    rw [← tr3_isometry_invar Lq Φ, Fin.sum_univ_three]
    change L00 + L11 + inner ℝ (Lq b2) b2 = L00 + L11
    rw [hL_b2, inner_zero_left, add_zero]
  let α : ℝ := (L00 - L11) / 2
  let β : ℝ := L01
  have hA_b0 : Aq b0 = α • b0 + β • b1 := by
    have hdecomp : Lq b0 = L00 • b0 + L01 • b1 := by
      have h1 := e3_sum_repr (Φ.symm (Lq b0))
      have h2 : Lq b0 = ∑ i : Fin 3, inner ℝ (Lq b0) (Φ (e3 i)) • Φ (e3 i) := by
        calc Lq b0 = Φ (Φ.symm (Lq b0)) := (Φ.apply_symm_apply _).symm
          _ = Φ (∑ i : Fin 3, (Φ.symm (Lq b0)) i • e3 i) := congrArg Φ h1.symm
          _ = ∑ i : Fin 3, inner ℝ (Lq b0) (Φ (e3 i)) • Φ (e3 i) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, ← inner_e3_right, ← Φ.apply_symm_apply (Lq b0), Φ.inner_map_map,
                Φ.symm_apply_apply]
      rw [h2, Fin.sum_univ_three]
      change L00 • b0 + L01 • b1 + inner ℝ (Lq b0) b2 • b2 = L00 • b0 + L01 • b1
      rw [hL_orth_b2, zero_smul, add_zero]
    simp only [Aq, sub_apply, smul_apply, projOrth_of_orth hb0_orth, htrL, hdecomp]
    dsimp only [α, β]; module
  have hA_b1 : Aq b1 = β • b0 - α • b1 := by
    have hdecomp : Lq b1 = L10 • b0 + L11 • b1 := by
      have h1 := e3_sum_repr (Φ.symm (Lq b1))
      have h2 : Lq b1 = ∑ i : Fin 3, inner ℝ (Lq b1) (Φ (e3 i)) • Φ (e3 i) := by
        calc Lq b1 = Φ (Φ.symm (Lq b1)) := (Φ.apply_symm_apply _).symm
          _ = Φ (∑ i : Fin 3, (Φ.symm (Lq b1)) i • e3 i) := congrArg Φ h1.symm
          _ = ∑ i : Fin 3, inner ℝ (Lq b1) (Φ (e3 i)) • Φ (e3 i) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, ← inner_e3_right, ← Φ.apply_symm_apply (Lq b1), Φ.inner_map_map,
                Φ.symm_apply_apply]
      rw [h2, Fin.sum_univ_three]
      change L10 • b0 + L11 • b1 + inner ℝ (Lq b1) b2 • b2 = L10 • b0 + L11 • b1
      rw [hL_orth_b2, zero_smul, add_zero]
    simp only [Aq, sub_apply, smul_apply, projOrth_of_orth hb1_orth, htrL, hdecomp, ← hsymm01]
    dsimp only [α, β]; module
  have hA_b2 : Aq b2 = 0 := by
    simp only [Aq, sub_apply, smul_apply, hL_b2]
    rw [hN_b2, map_smul, projOrth_self_eq_zero hnq_norm, smul_zero, smul_zero, sub_zero]
  have hαβ_pos : 0 < α ^ 2 + β ^ 2 := by
    by_contra hle
    push Not at hle
    have hα0 : α = 0 := by nlinarith
    have hβ0 : β = 0 := by nlinarith
    have hL00_11 : L00 = L11 := by dsimp only [α] at hα0; linarith
    have hL01_0 : L01 = 0 := hβ0
    apply hno_umb
    refine ⟨Φ, h, hGC, -σ * L00, fun u v => ?_⟩
    have hΦu : Φ (emb23 u) = u 0 • b0 + u 1 • b1 := by
      simp [b0, b1, emb23_apply, map_add, map_smul]
    have hΦv : Φ (emb23 v) = v 0 • b0 + v 1 • b1 := by
      simp [b0, b1, emb23_apply, map_add, map_smul]
    have hL_val : inner ℝ (Lq (Φ (emb23 u))) (Φ (emb23 v)) = L00 * inner ℝ u v := by
      rw [hΦu, hΦv, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      change u 0 * (v 0 * L00) + u 0 * (v 1 * L01) + (u 1 * (v 0 * L10) + u 1 * (v 1 * L11)) =
        L00 * inner ℝ u v
      rw [← hsymm01, hL01_0, ← hL00_11, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]; ring
    have hhess := hL_inner u v
    rw [hL_val] at hhess
    rcases hσ with rfl | rfl <;> linarith
  have h00 : inner ℝ b0 b0 = 1 := by rw [Φ.inner_map_map]; simp [e3]
  have h11 : inner ℝ b1 b1 = 1 := by rw [Φ.inner_map_map]; simp [e3]
  have h01 : inner ℝ b0 b1 = 0 := by rw [Φ.inner_map_map]; simp [e3, EuclideanSpace.inner_single_right]
  have h10 : inner ℝ b1 b0 = 0 := by rw [real_inner_comm]; exact h01
  have htrA2 : tr3 (Aq.comp Aq) = 2 * (α ^ 2 + β ^ 2) := by
    rw [← tr3_isometry_invar (Aq.comp Aq) Φ, Fin.sum_univ_three]
    change inner ℝ (Aq (Aq b0)) b0 + inner ℝ (Aq (Aq b1)) b1 +
      inner ℝ (Aq (Aq b2)) b2 = 2 * (α ^ 2 + β ^ 2)
    rw [hA_b0, hA_b1, hA_b2, map_zero, inner_zero_left, add_zero,
      map_add, map_smul, map_smul, map_sub, map_smul, map_smul, hA_b0, hA_b1]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, h00, h11, h01, h10]
    ring
  have hμ_eq : μq = Real.sqrt (α ^ 2 + β ^ 2) := by
    dsimp only [μq]; rw [htrA2]; congr 1; ring
  have hμ_pos : 0 < μq := by rw [hμ_eq]; exact Real.sqrt_pos.mpr hαβ_pos
  have hμ_sq : μq ^ 2 = α ^ 2 + β ^ 2 := by rw [hμ_eq, Real.sq_sqrt hαβ_pos.le]
  let c : ℝ := α / μq
  let s : ℝ := β / μq
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : c ^ 2 + s ^ 2 = (α ^ 2 + β ^ 2) / μq ^ 2 := by
      dsimp only [c, s]; ring
    rw [h1, hμ_sq, div_self hαβ_pos.ne']
  have hP_b0 : Pq b0 = ((1 + c) / 2) • b0 + (s / 2) • b1 := by
    simp only [Pq, smul_apply, add_apply, projOrth_of_orth hb0_orth, hA_b0]
    dsimp only [c, s]; rw [div_eq_inv_mul, div_eq_inv_mul]; module
  have hP_b1 : Pq b1 = (s / 2) • b0 + ((1 - c) / 2) • b1 := by
    simp only [Pq, smul_apply, add_apply, projOrth_of_orth hb1_orth, hA_b1]
    dsimp only [c, s]; rw [div_eq_inv_mul, div_eq_inv_mul]; module
  have hP_b2 : Pq b2 = 0 := by
    simp only [Pq, smul_apply, add_apply, hA_b2, smul_zero, add_zero]
    rw [hN_b2, map_smul, projOrth_self_eq_zero hnq_norm, smul_zero, smul_zero]
  obtain ⟨u0, u1, hu0, hu1, hu01⟩ := unit_half_angle_split hcs
  let e : E3 := u0 • b0 + u1 • b1
  refine ⟨hμ_pos, e, ?_, ?_, ?_⟩
  · have hsq : ‖e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, h11, h01, h10]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg e), hsq, Real.sqrt_one]
  · simp only [e, inner_add_right, real_inner_smul_right, hb0_orth, hb1_orth, mul_zero, add_zero]
  · intro x
    have hx_dec : x = inner ℝ b0 x • b0 + inner ℝ b1 x • b1 + inner ℝ b2 x • b2 := by
      have h1 := e3_sum_repr (Φ.symm x)
      calc x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
        _ = Φ (∑ i : Fin 3, (Φ.symm x) i • e3 i) := congrArg Φ h1.symm
        _ = ∑ i : Fin 3, inner ℝ (Φ (e3 i)) x • Φ (e3 i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, ← inner_e3_left, ← Φ.apply_symm_apply x, Φ.inner_map_map,
              Φ.symm_apply_apply]
        _ = inner ℝ b0 x • b0 + inner ℝ b1 x • b1 + inner ℝ b2 x • b2 := by
            rw [Fin.sum_univ_three]
    conv_lhs => rw [hx_dec]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hP_b0, hP_b1, hP_b2, smul_zero, add_zero]
    have hex : inner ℝ e x = u0 * inner ℝ b0 x + u1 * inner ℝ b1 x := by
      simp [e, inner_add_left, real_inner_smul_left]
    rw [hex]
    dsimp only [e]
    rw [← hu0, ← hu1, ← hu01]
    module

/-- Derivative of a linear curve inside a `C²` graph chart. -/
private lemma chart_curve_hasDerivAt {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc2 : ContDiff ℝ 2 h) (x u : E2) :
    HasDerivAt (fun t : ℝ => chartPoint p Φ h (x + t • u))
      (Φ (emb23 u + fderiv ℝ h x u • e3 2)) 0 := by
  have hderiv_h : HasDerivAt (fun t : ℝ => h (x + t • u)) (fderiv ℝ h x u) 0 := by
    have hdiff : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact (hc2.differentiable (by decide)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
      rwa [zero_add, one_smul] at h1
    exact hdiff.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ => chartPoint p Φ h (x + t • u)) =
      fun t => (p + Φ (emb23 x)) + t • Φ (emb23 u) + h (x + t • u) • Φ (e3 2) := by
    funext t; simp only [chartPoint_eq, map_add, map_smul]; abel
  rw [heq]
  have h1' : HasDerivAt (fun t : ℝ => (p + Φ (emb23 x)) + t • Φ (emb23 u)) (Φ (emb23 u)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) (p + Φ (emb23 x))).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Φ (emb23 u)))
    rwa [zero_add, one_smul] at h1
  have h2' : HasDerivAt (fun t : ℝ => h (x + t • u) • Φ (e3 2)) (fderiv ℝ h x u • Φ (e3 2)) 0 :=
    hderiv_h.smul_const (Φ (e3 2))
  have hsum := h1'.add h2'
  rwa [← map_smul, ← map_add] at hsum

/-- Chart independence of the ambient-extended Weingarten operator on `N(y)⊥`. -/
private lemma weingarten_chart_agree {K : Set E3} {N : E3 → E3}
    {p y : E3} {Φ Φy : E3 ≃ₗᵢ[ℝ] E3} {h hy_fn : E2 → ℝ} {σ σy : ℝ} {W Wy : Set E3}
    (hNy_norm : ‖N y‖ = 1) (hc2 : ContDiff ℝ 2 h) (hc2y : ContDiff ℝ 2 hy_fn)
    (hσ : σ = 1 ∨ σ = -1) (hWy_open : IsOpen Wy) (hyWy : y ∈ Wy)
    (hy : y ∈ frontier K ∩ W)
    (hW_eq : y = chartPoint p Φ h (proj32 (Φ.symm (y - p))))
    (hN_loc : ∀ z ∈ frontier K ∩ W, N z = chartNormalExt p Φ h σ z)
    (hNy_loc : ∀ z ∈ frontier K ∩ Wy, N z = chartNormalExt y Φy hy_fn σy z)
    (hcurve : ∀ w : E3, inner ℝ (N y) w = 0 →
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        chartPoint p Φ h (proj32 (Φ.symm (y - p)) + t • proj32 (Φ.symm w)) ∈ frontier K ∩ W) :
    (fderiv ℝ (chartNormalExt y Φy hy_fn σy) y).comp (projOrth (N y)) =
      (fderiv ℝ (chartNormalExt p Φ h σ) y).comp (projOrth (N y)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply]
  set wt : E3 := projOrth (N y) w
  have hwt_orth : inner ℝ (N y) wt = 0 := projOrth_orth hNy_norm w
  set x := proj32 (Φ.symm (y - p))
  set u := proj32 (Φ.symm wt)
  have hwt_tangent : Φ (emb23 u + fderiv ℝ h x u • e3 2) = wt := by
    have hNy_eq : N y = σ • gUnit Φ h x := hN_loc y hy
    have hg_orth : inner ℝ (gRaw Φ h x) wt = 0 := by
      rw [hNy_eq, gUnit, smul_smul, real_inner_smul_left] at hwt_orth
      have hpos : 0 < ‖gRaw Φ h x‖ := lt_of_lt_of_le zero_lt_one (gRaw_norm_ge_one Φ h x)
      have hnz : σ * ‖gRaw Φ h x‖⁻¹ ≠ 0 := by rcases hσ with rfl | rfl <;> positivity
      exact (mul_eq_zero.mp hwt_orth).resolve_left hnz
    have hcoord2 : (Φ.symm wt) 2 = fderiv ℝ h x u := by
      have h1 : inner ℝ (Φ.symm (gRaw Φ h x)) (Φ.symm wt) = 0 := by
        rwa [Φ.symm.inner_map_map]
      have h2 : Φ.symm (gRaw Φ h x) =
          (-(fderiv ℝ h x (e2 0))) • e3 0 + (-(fderiv ℝ h x (e2 1))) • e3 1 + e3 2 := by
        unfold gRaw; exact Φ.symm_apply_apply _
      rw [h2] at h1
      have hu_decomp : u = (Φ.symm wt) 0 • e2 0 + (Φ.symm wt) 1 • e2 1 := rfl
      have hlin : fderiv ℝ h x u =
          (Φ.symm wt) 0 * fderiv ℝ h x (e2 0) + (Φ.symm wt) 1 * fderiv ℝ h x (e2 1) := by
        rw [hu_decomp]; simp [map_add, map_smul]
      simp only [inner_add_left, real_inner_smul_left, inner_e3_left] at h1
      linarith
    calc Φ (emb23 u + fderiv ℝ h x u • e3 2)
        = Φ (emb23 (proj32 (Φ.symm wt)) + (Φ.symm wt) 2 • e3 2) := by rw [hcoord2]
      _ = Φ (Φ.symm wt) := congrArg Φ (emb23_proj32_add_e3_two _)
      _ = wt := Φ.apply_symm_apply wt
  let γ : ℝ → E3 := fun t => chartPoint p Φ h (x + t • u)
  have hγ0 : γ 0 = y := by dsimp only [γ]; rw [zero_smul, add_zero]; exact hW_eq.symm
  have hderiv_γ : HasDerivAt γ wt 0 := by
    rw [← hwt_tangent]; exact chart_curve_hasDerivAt hc2 x u
  obtain ⟨δ, hδ_pos, hδ⟩ := hcurve wt hwt_orth
  have hγ_nhds_Wy : {t : ℝ | γ t ∈ Wy} ∈ 𝓝 (0 : ℝ) :=
    hderiv_γ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hWy_open.mem_nhds hyWy)
  have hev_eq : (fun t => chartNormalExt y Φy hy_fn σy (γ t)) =ᶠ[𝓝 0]
      (fun t => chartNormalExt p Φ h σ (γ t)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos, hγ_nhds_Wy] with t ht_ball ht_Wy
    have ht_abs : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
    have hmem := hδ t ht_abs
    rw [← hNy_loc (γ t) ⟨hmem.1, ht_Wy⟩, hN_loc (γ t) hmem]
  have hd1 : HasDerivAt (fun t => chartNormalExt y Φy hy_fn σy (γ t))
      (fderiv ℝ (chartNormalExt y Φy hy_fn σy) y wt) 0 := by
    have hdiff : HasFDerivAt (chartNormalExt y Φy hy_fn σy)
        (fderiv ℝ (chartNormalExt y Φy hy_fn σy) y) (γ 0) := by
      rw [hγ0]
      exact ((chartNormalExt_contDiff hc2y σy).differentiable (by decide)).differentiableAt.hasFDerivAt
    exact hdiff.comp_hasDerivAt 0 hderiv_γ
  have hd2 : HasDerivAt (fun t => chartNormalExt p Φ h σ (γ t))
      (fderiv ℝ (chartNormalExt p Φ h σ) y wt) 0 := by
    have hdiff : HasFDerivAt (chartNormalExt p Φ h σ)
        (fderiv ℝ (chartNormalExt p Φ h σ) y) (γ 0) := by
      rw [hγ0]
      exact ((chartNormalExt_contDiff hc2 σ).differentiable (by decide)).differentiableAt.hasFDerivAt
    exact hdiff.comp_hasDerivAt 0 hderiv_γ
  exact (hd1.congr_of_eventuallyEq hev_eq.symm).unique hd2

/-- Pull back a continuous rank-1 tangent line field on `frontier K` radially to `S²` and derive `False`. -/
private lemma pullback_line_field_S2 {K : Set E3}
    (N : E3 → E3) (P : E3 → (E3 →L[ℝ] E3)) (ρ : E3 → ℝ)
    (hN_pos : ∀ p ∈ frontier K, 0 < inner ℝ (N p) p)
    (hP_cont : ContinuousOn P (frontier K))
    (hP_rank1 : ∀ q ∈ frontier K, ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ (N q) e = 0 ∧
      ∀ x : E3, P q x = inner ℝ e x • e)
    (hρ_cont : ContinuousOn ρ S2)
    (hρ_fr : ∀ u ∈ S2, ρ u • u ∈ frontier K) : False := by
  let r : E3 → E3 := fun u => ρ u • u
  have hr_cont : ContinuousOn r S2 := hρ_cont.smul continuousOn_id
  let B : E3 → (E3 →L[ℝ] E3) := fun u => (projOrth u).comp ((P (r u)).comp (projOrth u))
  let Q : E3 → (E3 →L[ℝ] E3) := fun u => (tr3 (B u))⁻¹ • B u
  have hB_props : ∀ u ∈ S2, 0 < tr3 (B u) ∧
      ∃ e' : E3, ‖e'‖ = 1 ∧ inner ℝ u e' = 0 ∧ ∀ x : E3, Q u x = inner ℝ e' x • e' := by
    intro u hu
    obtain ⟨e, he_norm, he_orth, hPe⟩ := hP_rank1 (r u) (hρ_fr u hu)
    let w : E3 := projOrth u e
    have hBw : ∀ x : E3, B u x = inner ℝ w x • w := by
      intro x
      simp only [B, ContinuousLinearMap.comp_apply, hPe, map_smul]
      rw [projOrth_symm u e x]
    have htrB : tr3 (B u) = ‖w‖ ^ 2 := tr3_rank_one w (B u) hBw
    have hw_ne : w ≠ 0 := by
      intro hw0
      have he_par : e = inner ℝ u e • u := sub_eq_zero.mp hw0
      have habs : |inner ℝ u e| = 1 := by
        have := he_norm; rw [he_par, norm_smul, Real.norm_eq_abs, mem_S2_iff.mp hu, mul_one] at this
        exact this
      have hpos_N := hN_pos (r u) (hρ_fr u hu)
      have hru_eq : inner ℝ (N (r u)) (r u) = ρ u * inner ℝ (N (r u)) u := by
        dsimp only [r]; rw [real_inner_smul_right]
      have hNu_zero : inner ℝ (N (r u)) u = 0 := by
        rw [he_par, real_inner_smul_right] at he_orth
        have hnz : inner ℝ u e ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; norm_num at habs
        exact (mul_eq_zero.mp he_orth).resolve_left hnz
      rw [hru_eq, hNu_zero, mul_zero] at hpos_N
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨by rw [htrB]; positivity, ‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
    · rw [real_inner_smul_right, projOrth_orth (mem_S2_iff.mp hu) e, mul_zero]
    · intro x
      simp only [Q, smul_apply, hBw, htrB, real_inner_smul_left, smul_smul]
      congr 1
      field_simp [hw_pos.ne']
  have hB_cont : ContinuousOn B S2 := by
    have hcomp := (ContinuousLinearMap.compL ℝ E3 E3 E3).continuous₂
    have hPr : ContinuousOn (fun u => P (r u)) S2 := hP_cont.comp hr_cont hρ_fr
    have hinner : ContinuousOn (fun u => (P (r u)).comp (projOrth u)) S2 :=
      hcomp.comp_continuousOn (hPr.prodMk continuous_projOrth.continuousOn)
    exact hcomp.comp_continuousOn (continuous_projOrth.continuousOn.prodMk hinner)
  have hQ_cont : ContinuousOn Q S2 :=
    ((continuous_tr3.comp_continuousOn hB_cont).inv₀ fun u hu => (hB_props u hu).1.ne').smul hB_cont
  exact line_field_lift_S2 Q hQ_cont fun u hu => (hB_props u hu).2

/-- Existence of at least one umbilical point on any compact convex `C²` surface in `ℝ³`. -/
private lemma exists_umbilic_of_convex_smooth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0_int : (0 : E3) ∈ interior K)
    (hsmooth : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    ∃ p ∈ frontier K, IsUmbilic (frontier K) p := by
  by_contra hno_umb
  push Not at hno_umb
  -- 1. Unique outward unit normal N : E3 → E3 on frontier K
  have hN_ex : ∀ p ∈ frontier K, ∃ n : E3, ‖n‖ = 1 ∧
      (∀ y ∈ K, inner ℝ n (y - p) ≤ 0) ∧ 0 < inner ℝ n p := by
    intro p hp
    obtain ⟨Φ, h, hGC⟩ := hsmooth p hp
    obtain ⟨σ, hσ, _, hle, hpos⟩ := graphChart_normal_sign hK_comp hK_conv h0_int hp hGC
    refine ⟨σ • Φ (e3 2), ?_, hle, hpos⟩
    rw [norm_smul, Real.norm_eq_abs, Φ.norm_map]
    rcases hσ with rfl | rfl <;> simp [e3]
  let N : E3 → E3 := fun p => if hp : p ∈ frontier K then Classical.choose (hN_ex p hp) else 0
  have hN_norm : ∀ p ∈ frontier K, ‖N p‖ = 1 := fun p hp => by
    simp only [N, dif_pos hp]; exact (Classical.choose_spec (hN_ex p hp)).1
  have hN_supp : ∀ p ∈ frontier K, ∀ y ∈ K, inner ℝ (N p) (y - p) ≤ 0 := fun p hp => by
    simp only [N, dif_pos hp]; exact (Classical.choose_spec (hN_ex p hp)).2.1
  have hN_pos : ∀ p ∈ frontier K, 0 < inner ℝ (N p) p := fun p hp => by
    simp only [N, dif_pos hp]; exact (Classical.choose_spec (hN_ex p hp)).2.2
  -- Local chart agreement data around every p ∈ frontier K
  have hlocal : ∀ p ∈ frontier K,
      ∃ (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (σ : ℝ) (W : Set E3),
        GraphChart (frontier K) p Φ h ∧ (σ = 1 ∨ σ = -1) ∧ IsOpen W ∧ p ∈ W ∧
        (∀ y ∈ frontier K ∩ W, y = chartPoint p Φ h (proj32 (Φ.symm (y - p)))) ∧
        (∀ y ∈ frontier K ∩ W, N y = chartNormalExt p Φ h σ y) ∧
        (∀ y ∈ frontier K ∩ W, ∀ w : E3, inner ℝ (N y) w = 0 →
          ∃ δ > 0, ∀ t : ℝ, |t| < δ →
            chartPoint p Φ h (proj32 (Φ.symm (y - p)) + t • proj32 (Φ.symm w)) ∈ frontier K ∩ W) := by
    intro p hp
    obtain ⟨Φ, h, hGC⟩ := hsmooth p hp
    obtain ⟨r, hr_pos, σ, hσ, hball_U, hchart_eq⟩ :=
      chart_normal_eq_gUnit hK_comp N hN_norm hN_supp hN_pos hGC
    have hUV := hGC.2.2.2
    let U := Classical.choose hUV
    have hUV' := Classical.choose_spec hUV
    let V := Classical.choose hUV'
    obtain ⟨_, _, hVo, hpV, hSV⟩ := Classical.choose_spec hUV'
    let W : Set E3 := V ∩ {y : E3 | proj32 (Φ.symm (y - p)) ∈ Metric.ball (0 : E2) r}
    have hproj_cont : Continuous (fun y : E3 => proj32 (Φ.symm (y - p))) :=
      proj32.continuous.comp (Φ.symm.continuous.comp (continuous_id.sub continuous_const))
    have hW_open : IsOpen W := hVo.inter (Metric.isOpen_ball.preimage hproj_cont)
    have hpW : p ∈ W := ⟨hpV, by simp [hr_pos]⟩
    have hW_eq : ∀ y ∈ frontier K ∩ W,
        y = chartPoint p Φ h (proj32 (Φ.symm (y - p))) := by
      intro y ⟨hyf, hyV, _⟩
      have : y ∈ frontier K ∩ V := ⟨hyf, hyV⟩
      rw [hSV] at this
      obtain ⟨x, _, rfl⟩ := this
      rw [proj32_chartPoint]
    refine ⟨Φ, h, σ, W, hGC, hσ, hW_open, hpW, hW_eq, ?_, ?_⟩
    · intro y hy
      have hy_eq := hW_eq y hy
      have hx_ball : proj32 (Φ.symm (y - p)) ∈ Metric.ball (0 : E2) r := hy.2.2
      have hN_eq := (hchart_eq _ hx_ball).2
      rw [← hy_eq] at hN_eq
      exact hN_eq
    · intro y hy w _
      set x := proj32 (Φ.symm (y - p))
      set u := proj32 (Φ.symm w)
      have hcurve_cont : Continuous (fun t : ℝ => chartPoint p Φ h (x + t • u)) := by
        have hch_cont : Continuous (chartPoint p Φ h) := by
          unfold chartPoint
          exact continuous_const.add (Φ.continuous.comp
            (((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.smul continuous_const).add
             ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.smul continuous_const) |>.add
             (hGC.1.continuous.smul continuous_const)))
        exact hch_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h0_mem : chartPoint p Φ h (x + (0 : ℝ) • u) ∈ W := by
        rw [zero_smul, add_zero, ← hW_eq y hy]
        exact hy.2
      have hnhds : {t : ℝ | chartPoint p Φ h (x + t • u) ∈ W} ∈ 𝓝 (0 : ℝ) :=
        (hW_open.preimage hcurve_cont).mem_nhds h0_mem
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ, hδ_pos, fun t ht => ?_⟩
      have htW : chartPoint p Φ h (x + t • u) ∈ W := hδ (by simpa [Real.dist_eq] using ht)
      have hx_t : x + t • u ∈ Metric.ball (0 : E2) r := by
        have hmem := htW.2
        change proj32 (Φ.symm (chartPoint p Φ h (x + t • u) - p)) ∈ Metric.ball (0 : E2) r at hmem
        rwa [proj32_chartPoint] at hmem
      exact ⟨(hchart_eq _ hx_t).1, htW⟩
  -- Continuity of N on frontier K
  have hN_cont : ContinuousOn N (frontier K) := by
    intro p hp
    obtain ⟨Φ, h, σ, W, hGC, _, hW_open, hpW, _, hN_loc, _⟩ := hlocal p hp
    have hcont_ext : ContinuousAt (chartNormalExt p Φ h σ) p :=
      (chartNormalExt_contDiff hGC.1 σ).continuous.continuousAt
    refine (hcont_ext.continuousWithinAt).congr_of_eventuallyEq ?_ (hN_loc p ⟨hp, hpW⟩)
    filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hpW), self_mem_nhdsWithin] with y hyW hyf
    exact hN_loc y ⟨hyf, hyW⟩
  -- 2. Intrinsic Weingarten shape operator L : E3 → (E3 →L[ℝ] E3)
  let L : E3 → (E3 →L[ℝ] E3) := fun q =>
    if hq : q ∈ frontier K then
      let Φ := Classical.choose (hlocal q hq)
      let h := Classical.choose (Classical.choose_spec (hlocal q hq))
      let σ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hlocal q hq)))
      (fderiv ℝ (chartNormalExt q Φ h σ) q).comp (projOrth (N q))
    else 0
  have hL_chart_agree : ∀ {p : E3} (hp : p ∈ frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
      {σ : ℝ} {W : Set E3},
      GraphChart (frontier K) p Φ h → (σ = 1 ∨ σ = -1) → IsOpen W → p ∈ W →
      (∀ y ∈ frontier K ∩ W, y = chartPoint p Φ h (proj32 (Φ.symm (y - p)))) →
      (∀ y ∈ frontier K ∩ W, N y = chartNormalExt p Φ h σ y) →
      (∀ y ∈ frontier K ∩ W, ∀ w : E3, inner ℝ (N y) w = 0 →
        ∃ δ > 0, ∀ t : ℝ, |t| < δ →
          chartPoint p Φ h (proj32 (Φ.symm (y - p)) + t • proj32 (Φ.symm w)) ∈ frontier K ∩ W) →
      ∀ y ∈ frontier K ∩ W,
        L y = (fderiv ℝ (chartNormalExt p Φ h σ) y).comp (projOrth (N y)) := by
    intro p _ Φ h σ W hGC hσ _ _ hW_eq hN_loc hcurve y hy
    have hyf : y ∈ frontier K := hy.1
    let Φy := Classical.choose (hlocal y hyf)
    have hsp1 := Classical.choose_spec (hlocal y hyf)
    let hy_fn := Classical.choose hsp1
    have hsp2 := Classical.choose_spec hsp1
    let σy := Classical.choose hsp2
    have hsp3 := Classical.choose_spec hsp2
    let Wy := Classical.choose hsp3
    obtain ⟨hGCy, _, hWy_open, hyWy, _, hNy_loc, _⟩ := Classical.choose_spec hsp3
    have hLy_def : L y = (fderiv ℝ (chartNormalExt y Φy hy_fn σy) y).comp (projOrth (N y)) := by
      simp only [L, dif_pos hyf]; rfl
    rw [hLy_def]
    exact weingarten_chart_agree (hN_norm y hyf) hGC.1 hGCy.1 hσ hWy_open hyWy hy
      (hW_eq y hy) hN_loc hNy_loc (hcurve y hy)
  -- Continuity of L on frontier K
  have hL_cont : ContinuousOn L (frontier K) := by
    intro p hp
    obtain ⟨Φ, h, σ, W, hGC, hσ, hW_open, hpW, hW_eq, hN_loc, hcurve⟩ := hlocal p hp
    have hfd_cont : Continuous (fun y : E3 => fderiv ℝ (chartNormalExt p Φ h σ) y) :=
      (chartNormalExt_contDiff hGC.1 σ).continuous_fderiv (by decide)
    have hcomp_cont : ContinuousOn
        (fun y => (fderiv ℝ (chartNormalExt p Φ h σ) y).comp (projOrth (N y))) (frontier K) :=
      (ContinuousLinearMap.compL ℝ E3 E3 E3).continuous₂.comp_continuousOn
        (hfd_cont.continuousOn.prodMk (continuous_projOrth.comp_continuousOn hN_cont))
    refine (hcomp_cont p hp).congr_of_eventuallyEq ?_
      (hL_chart_agree hp hGC hσ hW_open hpW hW_eq hN_loc hcurve p ⟨hp, hpW⟩)
    filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hpW), self_mem_nhdsWithin] with y hyW hyf
    exact hL_chart_agree hp hGC hσ hW_open hpW hW_eq hN_loc hcurve y ⟨hyf, hyW⟩
  -- 3. At each q ∈ frontier K, principal projection P q on N(q)⊥ via `principal_proj_at_point`
  let Aop : E3 → (E3 →L[ℝ] E3) := fun q => L q - (tr3 (L q) / 2) • projOrth (N q)
  let μ : E3 → ℝ := fun q => Real.sqrt ((1 / 2 : ℝ) * tr3 ((Aop q).comp (Aop q)))
  let P : E3 → (E3 →L[ℝ] E3) := fun q => (1 / 2 : ℝ) • (projOrth (N q) + (μ q)⁻¹ • Aop q)
  have hP_props : ∀ q ∈ frontier K,
      0 < μ q ∧ ∃ e : E3, ‖e‖ = 1 ∧ inner ℝ (N q) e = 0 ∧
        ∀ x : E3, P q x = inner ℝ e x • e := by
    intro q hq
    let Φ := Classical.choose (hlocal q hq)
    have hsp1 := Classical.choose_spec (hlocal q hq)
    let h := Classical.choose hsp1
    have hsp2 := Classical.choose_spec hsp1
    let σ := Classical.choose hsp2
    have hsp3 := Classical.choose_spec hsp2
    let W := Classical.choose hsp3
    obtain ⟨hGC, hσ, _, hqW, _, hNq_loc, _⟩ := Classical.choose_spec hsp3
    have hNq : N q = σ • Φ (e3 2) := by
      have h1 := hNq_loc q ⟨hq, hqW⟩
      rw [chartNormalExt, sub_self, map_zero, map_zero, gUnit_zero hGC.2.2.1] at h1
      exact h1
    have hLq_def : L q = (fderiv ℝ (chartNormalExt q Φ h σ) q).comp (projOrth (N q)) := by
      simp only [L, dif_pos hq]; rfl
    have hres := principal_proj_at_point hGC hσ hNq (hno_umb q hq)
    simpa only [P, μ, Aop, hLq_def] using hres
  have hAop_cont : ContinuousOn Aop (frontier K) :=
    hL_cont.sub (((continuous_tr3.comp_continuousOn hL_cont).div_const 2).smul
      (continuous_projOrth.comp_continuousOn hN_cont))
  have hμ_cont : ContinuousOn μ (frontier K) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (continuous_tr3.comp_continuousOn
        ((ContinuousLinearMap.compL ℝ E3 E3 E3).continuous₂.comp_continuousOn
          (hAop_cont.prodMk hAop_cont))))
  have hP_cont : ContinuousOn P (frontier K) :=
    ((continuous_projOrth.comp_continuousOn hN_cont).add
      ((hμ_cont.inv₀ fun q hq => (hP_props q hq).1.ne').smul hAop_cont)).const_smul (1 / 2 : ℝ)
  -- 4. Continuous radial map and pullback to S2 via `pullback_line_field_S2`
  obtain ⟨ρ, hρ_cont, _, hr_fr⟩ := radial_frontier_map hK_comp hK_conv h0_int
  exact pullback_line_field_S2 N P ρ hN_pos hP_cont (fun q hq => (hP_props q hq).2) hρ_cont hr_fr

/-- Antipodal pairing for origin-symmetric bodies: one umbilic yields a second distinct umbilic. -/
private lemma antipodal_umbilic_pair {K : Set E3}
    (h0_int : (0 : E3) ∈ interior K) (hsymm : ∀ x ∈ K, -x ∈ K)
    {p : E3} (hp : p ∈ frontier K) (humb : IsUmbilic (frontier K) p) :
    -p ∈ frontier K ∧ p ≠ -p ∧ IsUmbilic (frontier K) (-p) := by
  let negIso : E3 ≃ₗᵢ[ℝ] E3 := {
    toFun := fun x => -x
    map_add' := fun x y => neg_add x y
    map_smul' := fun r x => by simp
    invFun := fun x => -x
    left_inv := fun x => neg_neg x
    right_inv := fun x => neg_neg x
    norm_map' := fun x => norm_neg x
  }
  have hK_eq : (⇑negIso) '' K = K := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hsymm x hx, fun hy => ⟨-y, hsymm y hy, neg_neg y⟩⟩
  have hf_eq : (⇑negIso) '' frontier K = frontier K := by
    have himg := negIso.toHomeomorph.image_frontier K
    change (⇑negIso) '' frontier K = frontier ((⇑negIso) '' K) at himg
    rwa [hK_eq] at himg
  have hnp_front : -p ∈ frontier K := by rw [← hf_eq]; exact ⟨p, hp, rfl⟩
  have hp_ne_neg : p ≠ -p := fun heq => by
    have hp0 : p = 0 := by
      have h2 : (2 : ℝ) • p = 0 := by
        calc (2 : ℝ) • p = p + p := two_smul ℝ p
          _ = p + (-p) := by nth_rw 2 [heq]
          _ = 0 := add_neg_cancel p
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hp0] at hp; exact hp.2 h0_int
  obtain ⟨Φ, h, ⟨hc2, hh0, hdf0, U, V, hUo, h0U, hVo, hpV, hSV⟩, c, hc⟩ := humb
  have hGC_neg : GraphChart (frontier K) (-p) (Φ.trans negIso) h := by
    refine ⟨hc2, hh0, hdf0, U, (⇑negIso) '' V, hUo, h0U, negIso.toHomeomorph.isOpenMap V hVo,
      ⟨p, hpV, rfl⟩, ?_⟩
    rw [← hf_eq, ← Set.image_inter negIso.injective, hSV, ← Set.image_comp]
    refine congrArg (fun f => f '' U) (funext fun x => ?_)
    change negIso (chartPoint p Φ h x) = chartPoint (-p) (Φ.trans negIso) h x
    simp only [chartPoint, LinearIsometryEquiv.trans_apply, negIso, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, neg_add]
  exact ⟨hnp_front, hp_ne_neg, ⟨Φ.trans negIso, h, hGC_neg, c, hc⟩⟩

end OMA.P_wp_caratheodory_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_caratheodory_conjecture_R1.H1 := by
  intro K hK_comp hK_conv h0_int hsymm hsmooth
  obtain ⟨p, hp, humb⟩ :=
    OMA.P_wp_caratheodory_conjecture_R1_H1.exists_umbilic_of_convex_smooth
      hK_comp hK_conv h0_int hsmooth
  obtain ⟨hq, hpq, humb_q⟩ :=
    OMA.P_wp_caratheodory_conjecture_R1_H1.antipodal_umbilic_pair h0_int hsymm hp humb
  exact ⟨p, hp, -p, hq, hpq, humb, humb_q⟩

