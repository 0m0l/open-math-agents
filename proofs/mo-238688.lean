import OMAStatements.S_mo_238688
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-238688`: Tubular neighborhood and Hessian of squared distance to a `C³` Jordan curve

Let `γ : ℝ → EuclideanSpace ℝ (Fin 3)` be a `C³`, `T`-periodic (`T > 0`) curve, injective on
`[0, T)`, with everywhere nonvanishing derivative `deriv γ t ≠ 0`.

Consider the `C²` orthogonality function `F (x, t) = ⟪x - γ t, deriv γ t⟫`. At every
`(γ t₀, t₀)`, we have `F (γ t₀, t₀) = 0` and `∂F/∂t (γ t₀, t₀) = -‖deriv γ t₀‖ ^ 2 ≠ 0`,
so the partial derivative `fderiv ℝ F (γ t₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ` is
invertible. By the implicit function theorem (`ContDiffAt.implicitFunction`), there exists a
local `C²` parameter map `τ₀ : E → ℝ` near `γ t₀` such that on `ball (γ t₀) r₀ × ball t₀ δ₀`,
`F (x, t) = 0 ↔ t = τ₀ x`.

Because `γ` is periodic and injective on `[0, T)`, compactness of `[t₀ - T/2, t₀ + T/2] \ ball t₀ δ₀`
yields `ρ₀ > 0` such that `dist (γ s) (γ t₀) < ρ₀` forces `γ s = γ t` for some `t ∈ ball t₀ δ₀`.
Setting `ε₀ = min r₀ (ρ₀ / 2) > 0`, every closest point `y ∈ range γ` to `x ∈ ball (γ t₀) ε₀`
satisfies `dist y (γ t₀) < ρ₀` and hence arises from a parameter `t ∈ ball t₀ δ₀` minimizing
`u ↦ ‖x - γ u‖ ^ 2`, so `F (x, t) = 0` and therefore `t = τ₀ x` and `y = γ (τ₀ x)`.
Taking `U = ⋃ t₀, ball (γ t₀) (ε t₀)` and defining `π x` as the unique closest point in
`range γ`, `π` agrees locally with `γ ∘ τ₀`, hence is `C²` on `U`, and `y ↦ infDist y (range γ) ^ 2`
agrees on `U` with `y ↦ ‖y - π y‖ ^ 2`. Differentiating `y ↦ ‖y - π y‖ ^ 2` twice using
`HasFDerivAt.norm_sq`, `HasFDerivAt.clm_apply`, and `fderiv_inner_apply` yields the exact
Hessian identity.
-/

open scoped Topology RealInnerProductSpace

private lemma periodic_add_int_mul {α : Type*} {γ : ℝ → α} {T : ℝ}
    (hper : Function.Periodic γ T) (k : ℤ) (x : ℝ) :
    γ (x + (k : ℝ) * T) = γ x := by
  have hnat : ∀ (n : ℕ) (y : ℝ), γ (y + (n : ℝ) * T) = γ y := by
    intro n
    induction n with
    | zero =>
      intro y
      rw [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      intro y
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
  have hsub : ∀ y : ℝ, γ (y - T) = γ y := fun y => by
    have h := hper (y - T)
    rw [sub_add_cancel] at h
    exact h.symm
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact hnat n x
  | negSucc n =>
    have hneg : ∀ (m : ℕ) (y : ℝ), γ (y - (m : ℝ) * T) = γ y := by
      intro m
      induction m with
      | zero =>
        intro y
        rw [Nat.cast_zero, zero_mul, sub_zero]
      | succ m ih =>
        intro y
        rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, hsub, ih]
    have hcast : x + (Int.negSucc n : ℝ) * T = x - ((n + 1 : ℕ) : ℝ) * T := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [hcast]
    exact hneg (n + 1) x

private lemma shift_into_Ico {T : ℝ} (hT : 0 < T) (a s : ℝ) :
    ∃ k : ℤ, s - (k : ℝ) * T ∈ Set.Ico a (a + T) := by
  let k : ℤ := ⌊(s - a) / T⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ (s - a) / T := Int.floor_le ((s - a) / T)
    have hmul := mul_le_mul_of_nonneg_right hle hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at hmul
    linarith
  · have hlt : (s - a) / T < (k : ℝ) + 1 := Int.lt_floor_add_one ((s - a) / T)
    have hmul := mul_lt_mul_of_pos_right hlt hT
    rw [div_mul_cancel₀ _ hT.ne'] at hmul
    linarith

private lemma periodic_inj_eq_imp_sub_int_mul {α : Type*} {γ : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hinj : Set.InjOn γ (Set.Ico 0 T)) {s t : ℝ}
    (hst : γ s = γ t) : ∃ k : ℤ, s - t = (k : ℝ) * T := by
  obtain ⟨k₁, hk₁⟩ := shift_into_Ico hT 0 s
  obtain ⟨k₂, hk₂⟩ := shift_into_Ico hT 0 t
  rw [zero_add] at hk₁ hk₂
  have hs' : γ (s - (k₁ : ℝ) * T) = γ s := by
    have h := periodic_add_int_mul hper (-k₁) s
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h
  have ht' : γ (t - (k₂ : ℝ) * T) = γ t := by
    have h := periodic_add_int_mul hper (-k₂) t
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h
  have heq : s - (k₁ : ℝ) * T = t - (k₂ : ℝ) * T :=
    hinj hk₁ hk₂ (hs'.trans (hst.trans ht'.symm))
  refine ⟨k₁ - k₂, ?_⟩
  rw [Int.cast_sub]
  linarith

private lemma real_clm_isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hc : L 1 ≠ 0) :
    L.IsInvertible := by
  let c : ℝ := L 1
  have hc' : c ≠ 0 := hc
  let A : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t => t * c
      invFun := fun t => t * c⁻¹
      left_inv := fun t => by dsimp only; rw [mul_assoc, mul_inv_cancel₀ hc', mul_one]
      right_inv := fun t => by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hc', mul_one]
      map_add' := fun a b => add_mul a b c
      map_smul' := fun a b => by simp only [smul_eq_mul, RingHom.id_apply, mul_assoc]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  refine ⟨A, ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change t * L 1 = L t
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

private lemma hessian_norm_sq_sub_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {π : E → E} {x : E} (hπ : ContDiffAt ℝ 2 π x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => ‖y - π y‖ ^ 2)) x v w =
      -2 * inner ℝ (fderiv ℝ (fderiv ℝ π) x v w) (x - π x)
        + 2 * inner ℝ (w - fderiv ℝ π x w) (v - fderiv ℝ π x v) := by
  let g : E → ℝ := fun y => ‖y - π y‖ ^ 2
  have hπ_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 π y := hπ.eventually (by simp)
  have hπ'_at : ContDiffAt ℝ 1 (fderiv ℝ π) x :=
    hπ.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ 2 by omega))
  have hπ'_diff : DifferentiableAt ℝ (fderiv ℝ π) x := hπ'_at.differentiableAt one_ne_zero
  have hg_cd : ContDiffAt ℝ 2 g x := (contDiffAt_id.sub hπ).norm_sq ℝ
  have hg'_at : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
    hg_cd.fderiv_right (m := 1) (by exact_mod_cast (show 1 + 1 ≤ 2 by omega))
  have hg'_diff : DifferentiableAt ℝ (fderiv ℝ g) x := hg'_at.differentiableAt one_ne_zero
  have h1 : fderiv ℝ (fun y : E => fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
    have hclm := hg'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    rw [hclm.fderiv]
    change (fderiv ℝ g x) ((0 : E →L[ℝ] E) v) + (fderiv ℝ (fderiv ℝ g) x).flip w v =
      fderiv ℝ (fderiv ℝ g) x v w
    rw [zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  have hfg_ev : ∀ᶠ y in 𝓝 x,
      fderiv ℝ g y w = 2 * ⟪y - π y, w - fderiv ℝ π y w⟫ := by
    refine hπ_ev.mono fun y hy => ?_
    have hy_diff : DifferentiableAt ℝ π y := hy.differentiableAt two_ne_zero
    have hsub : HasFDerivAt (fun z : E => z - π z)
        (ContinuousLinearMap.id ℝ E - fderiv ℝ π y) y :=
      (hasFDerivAt_id y).sub hy_diff.hasFDerivAt
    have hnsq := hsub.norm_sq
    rw [hnsq.fderiv]
    change ((2 : ℕ) • ((innerSL ℝ (y - π y)).comp
      (ContinuousLinearMap.id ℝ E - fderiv ℝ π y))) w = 2 * ⟪y - π y, w - fderiv ℝ π y w⟫
    rw [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
  let u₁ : E → E := fun y => y - π y
  let u₂ : E → E := fun y => w - fderiv ℝ π y w
  have hu₁_has : HasFDerivAt u₁ (ContinuousLinearMap.id ℝ E - fderiv ℝ π x) x :=
    (hasFDerivAt_id x).sub (hπ.differentiableAt two_ne_zero).hasFDerivAt
  have hu₂_has : HasFDerivAt u₂ (-(fderiv ℝ (fderiv ℝ π) x).flip w) x := by
    have hclm := hπ'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have hsub := (hasFDerivAt_const w x).sub hclm
    have heq : (0 : E →L[ℝ] E) - ((fderiv ℝ π x).comp (0 : E →L[ℝ] E) +
        (fderiv ℝ (fderiv ℝ π) x).flip w) = -(fderiv ℝ (fderiv ℝ π) x).flip w := by
      ext z
      simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, map_zero,
        zero_add, zero_sub, neg_apply]
    rwa [heq] at hsub
  have hinner_diff : DifferentiableAt ℝ (fun y : E => ⟪u₁ y, u₂ y⟫) x :=
    hu₁_has.differentiableAt.inner ℝ hu₂_has.differentiableAt
  have h2 : fderiv ℝ (fun y : E => 2 * ⟪u₁ y, u₂ y⟫) x v =
      2 * (⟪u₁ x, fderiv ℝ u₂ x v⟫ + ⟪fderiv ℝ u₁ x v, u₂ x⟫) := by
    have hcm := hinner_diff.hasFDerivAt.const_mul (2 : ℝ)
    rw [hcm.fderiv, smul_apply, smul_eq_mul,
      fderiv_inner_apply ℝ hu₁_has.differentiableAt hu₂_has.differentiableAt v]
  rw [← h1, Filter.EventuallyEq.fderiv_eq hfg_ev, h2, hu₁_has.fderiv, hu₂_has.fderiv]
  change 2 * (⟪x - π x, -((fderiv ℝ (fderiv ℝ π) x).flip w v)⟫ +
      ⟪(ContinuousLinearMap.id ℝ E - fderiv ℝ π x) v, w - fderiv ℝ π x w⟫) = _
  rw [ContinuousLinearMap.flip_apply, sub_apply, ContinuousLinearMap.id_apply,
    inner_neg_right, real_inner_comm (x - π x), real_inner_comm (v - fderiv ℝ π x v)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_238688.main := by
  intro γ T hT hγ_cd hper hinj hγ'_ne
  let E := EuclideanSpace ℝ (Fin 3)
  have hγ_cd2 : ContDiff ℝ 2 γ :=
    hγ_cd.of_le (by exact_mod_cast (show 2 ≤ 3 by omega))
  have hγ'_cd : ContDiff ℝ 2 (deriv γ) := by
    have h3 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) γ := by
      have hcast : (2 : WithTop ℕ∞) + 1 = 3 := by norm_cast
      rwa [hcast]
    exact h3.deriv'
  have hγ_diff : Differentiable ℝ γ := hγ_cd2.differentiable two_ne_zero
  have hγ'_diff : Differentiable ℝ (deriv γ) := hγ'_cd.differentiable two_ne_zero
  have hrange_eq : Set.range γ = γ '' Set.Icc 0 T := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨k, hk⟩ := shift_into_Ico hT 0 s
      rw [zero_add] at hk
      refine ⟨s - (k : ℝ) * T, ⟨hk.1, hk.2.le⟩, ?_⟩
      have h := periodic_add_int_mul hper (-k) s
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
      exact h
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  have hrange_compact : IsCompact (Set.range γ) := by
    rw [hrange_eq]
    exact isCompact_Icc.image hγ_cd2.continuous
  have hrange_ne : (Set.range γ).Nonempty := ⟨γ 0, ⟨0, rfl⟩⟩
  let F : E × ℝ → ℝ := fun p => ⟪p.1 - γ p.2, deriv γ p.2⟫
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_fst.sub (hγ_cd2.comp contDiff_snd)).inner ℝ (hγ'_cd.comp contDiff_snd)
  have hF_diff : Differentiable ℝ F := hF_cd.differentiable two_ne_zero
  have hlocal : ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : E → ℝ), 0 < ε ∧ ContDiffOn ℝ 2 τ (Metric.ball (γ t₀) ε) ∧
      ∀ x ∈ Metric.ball (γ t₀) ε, ∀ y ∈ Set.range γ,
        dist x y = Metric.infDist x (Set.range γ) → y = γ (τ x) := by
    intro t₀
    have hF0 : F (γ t₀, t₀) = 0 := by
      dsimp only [F]
      rw [sub_self, inner_zero_left]
    have hinv : (fderiv ℝ F (γ t₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
      refine real_clm_isInvertible_of_apply_one_ne_zero ?_
      have h1 : HasDerivAt (fun t : ℝ => (γ t₀, t)) (0, (1 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ (γ t₀)).prodMk (hasDerivAt_id t₀)
      have hcomp : HasDerivAt (fun t : ℝ => F (γ t₀, t))
          (fderiv ℝ F (γ t₀, t₀) (0, (1 : ℝ))) t₀ :=
        (hF_diff (γ t₀, t₀)).hasFDerivAt.comp_hasDerivAt t₀ h1
      have hdirect : HasDerivAt (fun t : ℝ => F (γ t₀, t)) (-‖deriv γ t₀‖ ^ 2) t₀ := by
        have hsub : HasDerivAt (fun t : ℝ => γ t₀ - γ t) (0 - deriv γ t₀) t₀ :=
          (hasDerivAt_const t₀ (γ t₀)).sub (hγ_diff t₀).hasDerivAt
        have hinner := hsub.inner ℝ (hγ'_diff t₀).hasDerivAt
        have hval : ⟪γ t₀ - γ t₀, deriv (deriv γ) t₀⟫ + ⟪0 - deriv γ t₀, deriv γ t₀⟫ =
            -‖deriv γ t₀‖ ^ 2 := by
          rw [sub_self, inner_zero_left, zero_add, zero_sub, inner_neg_left,
            real_inner_self_eq_norm_sq]
        rwa [hval] at hinner
      have heq : fderiv ℝ F (γ t₀, t₀) (0, (1 : ℝ)) = -‖deriv γ t₀‖ ^ 2 :=
        hcomp.unique hdirect
      change fderiv ℝ F (γ t₀, t₀) (0, (1 : ℝ)) ≠ 0
      rw [heq]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ'_ne t₀)))
    let τ : E → ℝ := (hF_cd.contDiffAt (x := (γ t₀, t₀))).implicitFunction two_ne_zero hinv
    have hτ_cd : ContDiffAt ℝ 2 τ (γ t₀) :=
      (hF_cd.contDiffAt (x := (γ t₀, t₀))).contDiffAt_implicitFunction two_ne_zero hinv
    have hτ_iff : ∀ᶠ p in 𝓝 (γ t₀, t₀), F p = 0 ↔ τ p.1 = p.2 := by
      have h := (hF_cd.contDiffAt (x := (γ t₀, t₀))).eventually_apply_eq_iff_implicitFunction
        two_ne_zero hinv
      simpa only [hF0] using h
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := mem_nhds_prod_iff.mp hτ_iff
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨δ₁, hδ₁, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    obtain ⟨r₂, hr₂, hball_cd⟩ := Metric.mem_nhds_iff.mp (hτ_cd.eventually (by simp))
    let r₀ : ℝ := min r₁ r₂
    have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
    let δ₀ : ℝ := min δ₁ (T / 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ₁ (half_pos hT)
    have hclose : ∃ ρ : ℝ, 0 < ρ ∧
        ∀ s : ℝ, dist (γ s) (γ t₀) < ρ → ∃ t ∈ Metric.ball t₀ δ₀, γ t = γ s := by
      let K : Set ℝ := Set.Icc (t₀ - T / 2) (t₀ + T / 2) \ Metric.ball t₀ δ₀
      have hK_compact : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
      by_cases hK_empty : K = ∅
      · refine ⟨1, zero_lt_one, fun s _ => ?_⟩
        obtain ⟨k, hk⟩ := shift_into_Ico hT (t₀ - T / 2) s
        have ht_mem : s - (k : ℝ) * T ∈ Set.Icc (t₀ - T / 2) (t₀ + T / 2) :=
          ⟨hk.1, by linarith [hk.2]⟩
        have ht_ball : s - (k : ℝ) * T ∈ Metric.ball t₀ δ₀ := by
          by_contra hnot
          have hmemK : s - (k : ℝ) * T ∈ K := ⟨ht_mem, hnot⟩
          rw [hK_empty] at hmemK
          exact hmemK
        refine ⟨s - (k : ℝ) * T, ht_ball, ?_⟩
        have h := periodic_add_int_mul hper (-k) s
        rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
        exact h
      · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
        have hdist_cont : ContinuousOn (fun s : ℝ => dist (γ s) (γ t₀)) K :=
          (hγ_cd2.continuous.dist continuous_const).continuousOn
        obtain ⟨s₀, hs₀_K, hs₀_min⟩ := hK_compact.exists_isMinOn hK_ne hdist_cont
        have hρ_pos : 0 < dist (γ s₀) (γ t₀) := by
          rw [dist_pos]
          intro heq
          obtain ⟨k, hk⟩ := periodic_inj_eq_imp_sub_int_mul hT hper hinj heq
          have hne0 : s₀ ≠ t₀ := by
            intro hst
            exact hs₀_K.2 (hst ▸ Metric.mem_ball_self hδ₀)
          have hk_ne : k ≠ 0 := by
            intro hk0
            rw [hk0, Int.cast_zero, zero_mul] at hk
            exact hne0 (sub_eq_zero.mp hk)
          have habs_k : (1 : ℝ) ≤ |(k : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
            exact_mod_cast h1
          have habs_sub : |s₀ - t₀| ≤ T / 2 := abs_sub_le_iff.mpr ⟨by linarith [hs₀_K.1.2],
            by linarith [hs₀_K.1.1]⟩
          have hge : T ≤ |s₀ - t₀| := by
            rw [hk, abs_mul, abs_of_pos hT]
            nlinarith
          linarith
        refine ⟨dist (γ s₀) (γ t₀), hρ_pos, fun s hs => ?_⟩
        obtain ⟨k, hk⟩ := shift_into_Ico hT (t₀ - T / 2) s
        let t : ℝ := s - (k : ℝ) * T
        have hγt : γ t = γ s := by
          dsimp only [t]
          have h := periodic_add_int_mul hper (-k) s
          rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
          exact h
        have ht_Icc : t ∈ Set.Icc (t₀ - T / 2) (t₀ + T / 2) := ⟨hk.1, by linarith [hk.2]⟩
        have ht_ball : t ∈ Metric.ball t₀ δ₀ := by
          by_contra hnot
          have hle : dist (γ s₀) (γ t₀) ≤ dist (γ t) (γ t₀) := hs₀_min ⟨ht_Icc, hnot⟩
          rw [hγt] at hle
          linarith
        exact ⟨t, ht_ball, hγt⟩
    obtain ⟨ρ₀, hρ₀, hclose_spec⟩ := hclose
    let ε : ℝ := min r₀ (ρ₀ / 2)
    have hε : 0 < ε := lt_min hr₀ (half_pos hρ₀)
    refine ⟨ε, τ, hε, ?_, ?_⟩
    · intro x hx
      have hx2 : x ∈ Metric.ball (γ t₀) r₂ :=
        Metric.ball_subset_ball ((min_le_left r₀ (ρ₀ / 2)).trans (min_le_right r₁ r₂)) hx
      have hcd : ContDiffAt ℝ 2 τ x := hball_cd hx2
      exact hcd.contDiffWithinAt
    · intro x hx y hy hdist
      obtain ⟨s, rfl⟩ := hy
      have hdist_xt₀ : dist x (γ t₀) < ε := Metric.mem_ball.mp hx
      have hinf_le : Metric.infDist x (Set.range γ) ≤ dist x (γ t₀) :=
        Metric.infDist_le_dist_of_mem ⟨t₀, rfl⟩
      have hdist_s : dist (γ s) (γ t₀) < ρ₀ := by
        have hε_le : ε ≤ ρ₀ / 2 := min_le_right r₀ (ρ₀ / 2)
        calc
          dist (γ s) (γ t₀) ≤ dist (γ s) x + dist x (γ t₀) := dist_triangle (γ s) x (γ t₀)
          _ = dist x (γ s) + dist x (γ t₀) := by rw [dist_comm]
          _ = Metric.infDist x (Set.range γ) + dist x (γ t₀) := by rw [hdist]
          _ ≤ dist x (γ t₀) + dist x (γ t₀) := add_le_add hinf_le le_rfl
          _ < ρ₀ := by linarith
      obtain ⟨t, ht_ball, hγt⟩ := hclose_spec s hdist_s
      have hmin : IsLocalMin (fun u : ℝ => ‖x - γ u‖ ^ 2) t := by
        refine Filter.Eventually.of_forall fun u => ?_
        have hle : Metric.infDist x (Set.range γ) ≤ dist x (γ u) :=
          Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
        rw [← hdist, ← hγt, dist_eq_norm, dist_eq_norm] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hd0 : deriv (fun u : ℝ => ‖x - γ u‖ ^ 2) t = 0 := hmin.deriv_eq_zero
      have hhasd : HasDerivAt (fun u : ℝ => ‖x - γ u‖ ^ 2)
          (2 * ⟪x - γ t, 0 - deriv γ t⟫) t :=
        ((hasDerivAt_const t x).sub (hγ_diff t).hasDerivAt).norm_sq
      have hFt : F (x, t) = 0 := by
        have h0 : 2 * ⟪x - γ t, 0 - deriv γ t⟫ = 0 := hhasd.deriv.symm.trans hd0
        rw [zero_sub, inner_neg_right] at h0
        dsimp only [F]
        linarith
      have hx1 : x ∈ Metric.ball (γ t₀) r₁ :=
        Metric.ball_subset_ball ((min_le_left r₀ (ρ₀ / 2)).trans (min_le_left r₁ r₂)) hx
      have ht1 : t ∈ Metric.ball t₀ δ₁ :=
        Metric.ball_subset_ball (min_le_left δ₁ (T / 2)) ht_ball
      have hmem_prod : (x, t) ∈ U₁ ×ˢ U₂ := ⟨hball₁ hx1, hball₂ ht1⟩
      have ht_eq : τ x = t := (hU_sub hmem_prod).mp hFt
      rw [← hγt, ← ht_eq]
  let εfun : ℝ → ℝ := fun t₀ => Classical.choose (hlocal t₀)
  let τfun : ℝ → E → ℝ := fun t₀ => Classical.choose (Classical.choose_spec (hlocal t₀))
  have hlocal_spec : ∀ t₀ : ℝ,
      0 < εfun t₀ ∧ ContDiffOn ℝ 2 (τfun t₀) (Metric.ball (γ t₀) (εfun t₀)) ∧
      ∀ x ∈ Metric.ball (γ t₀) (εfun t₀), ∀ y ∈ Set.range γ,
        dist x y = Metric.infDist x (Set.range γ) → y = γ (τfun t₀ x) := fun t₀ =>
    Classical.choose_spec (Classical.choose_spec (hlocal t₀))
  let U : Set E := ⋃ t₀ : ℝ, Metric.ball (γ t₀) (εfun t₀)
  let π : E → E := fun x =>
    Classical.choose (hrange_compact.exists_infDist_eq_dist hrange_ne x)
  have hπ_spec : ∀ x : E, π x ∈ Set.range γ ∧ dist x (π x) = Metric.infDist x (Set.range γ) := by
    intro x
    have h := Classical.choose_spec (hrange_compact.exists_infDist_eq_dist hrange_ne x)
    exact ⟨h.1, h.2.symm⟩
  have hU_open : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hrange_sub : Set.range γ ⊆ U := by
    rintro _ ⟨t₀, rfl⟩
    exact Set.mem_iUnion.mpr ⟨t₀, Metric.mem_ball_self (hlocal_spec t₀).1⟩
  have huniq : ∀ x ∈ U, π x ∈ Set.range γ ∧ dist x (π x) = Metric.infDist x (Set.range γ) ∧
      ∀ y ∈ Set.range γ, dist x y = Metric.infDist x (Set.range γ) → y = π x := by
    intro x hx
    obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp hx
    refine ⟨(hπ_spec x).1, (hπ_spec x).2, fun y hy hdist => ?_⟩
    have h1 := (hlocal_spec t₀).2.2 x ht₀ y hy hdist
    have h2 := (hlocal_spec t₀).2.2 x ht₀ (π x) (hπ_spec x).1 (hπ_spec x).2
    exact h1.trans h2.symm
  have hπ_cdAt : ∀ x ∈ U, ContDiffAt ℝ 2 π x := by
    intro x hx
    obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp hx
    have hev : π =ᶠ[𝓝 x] fun z => γ (τfun t₀ z) := by
      refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht₀) fun z hz => ?_
      exact (hlocal_spec t₀).2.2 z hz (π z) (hπ_spec z).1 (hπ_spec z).2
    have hτ_at : ContDiffAt ℝ 2 (τfun t₀) x :=
      (hlocal_spec t₀).2.1.contDiffAt (Metric.isOpen_ball.mem_nhds ht₀)
    exact (hγ_cd2.contDiffAt.comp x hτ_at).congr_of_eventuallyEq hev
  have hπ_cdOn : ContDiffOn ℝ 2 π U := fun x hx => (hπ_cdAt x hx).contDiffWithinAt
  have hinf_ev : ∀ x ∈ U,
      (fun y : E => Metric.infDist y (Set.range γ) ^ 2) =ᶠ[𝓝 x] fun y : E => ‖y - π y‖ ^ 2 := by
    intro x hx
    refine Filter.mem_of_superset (hU_open.mem_nhds hx) fun y hy => ?_
    change Metric.infDist y (Set.range γ) ^ 2 = ‖y - π y‖ ^ 2
    rw [← (hπ_spec y).2, dist_eq_norm]
  have hinf_cdOn : ContDiffOn ℝ 2 (fun y : E => Metric.infDist y (Set.range γ) ^ 2) U := by
    intro x hx
    have hcd : ContDiffAt ℝ 2 (fun y : E => ‖y - π y‖ ^ 2) x :=
      (contDiffAt_id.sub (hπ_cdAt x hx)).norm_sq ℝ
    exact (hcd.congr_of_eventuallyEq (hinf_ev x hx)).contDiffWithinAt
  refine ⟨U, π, hU_open, hrange_sub, huniq, hπ_cdOn, hinf_cdOn, ?_⟩
  intro x hx v w
  have hf1 : fderiv ℝ (fun y : E => Metric.infDist y (Set.range γ) ^ 2) =ᶠ[𝓝 x]
      fderiv ℝ (fun y : E => ‖y - π y‖ ^ 2) := (hinf_ev x hx).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun y : E => Metric.infDist y (Set.range γ) ^ 2)) x =
      fderiv ℝ (fderiv ℝ (fun y : E => ‖y - π y‖ ^ 2)) x := hf1.fderiv_eq
  rw [hf2]
  exact hessian_norm_sq_sub_map (hπ_cdAt x hx) v w
