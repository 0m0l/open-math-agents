import OMAStatements.S_mo_419733
import Mathlib

open OMA.S_mo_419733

open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace NNReal

namespace NSGal

theorem ode_bounded {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F : W → W) (K M : ℝ≥0) (hK : LipschitzWith K F) (hM : ∀ x, ‖F x‖ ≤ M) (x0 : W) (T : ℝ)
    (hT : 0 ≤ T) :
    ∃ x : ℝ → W, x 0 = x0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl _, hT⟩
  have hP : IsPicardLindelof (fun _ : ℝ => F) (⟨0, h0⟩ : Icc (0 : ℝ) T) x0
      (M * T.toNNReal) 0 M K := by
    refine ⟨fun t _ => hK.lipschitzOnWith, fun x _ => continuousOn_const, fun t _ x _ => hM x, ?_⟩
    simp [hT]
  exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem deriv_Ici {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {f' : W}
    {T t : ℝ} (h : HasDerivWithinAt f f' (Icc 0 T) t) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

theorem ode_abs {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : W →L[ℝ] H) (hj : Function.Injective j)
    (F : W → W) (hF : ContDiff ℝ 1 F) (hneg : ∀ x, ⟪j x, j (F x)⟫ ≤ 0) (x0 : W) (T : ℝ)
    (hT : 0 ≤ T) :
    ∃ x : ℝ → W, x 0 = x0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨κ, hκ, hanti⟩ := LinearMap.exists_antilipschitzWith (j : W →ₗ[ℝ] H)
    (LinearMap.ker_eq_bot.2 hj)
  have hb : ∀ x, ‖x‖ ≤ κ * ‖j x‖ := fun x => by
    have := hanti.le_mul_dist x 0
    simpa using this
  let R : ℝ := κ * ‖j x0‖ + 1
  have hR : 0 < R := by positivity
  let χ : ContDiffBump (0 : W) := ⟨R, R + 1, hR, by linarith⟩
  let G : W → W := fun x => χ x • F x
  have hG : ContDiff ℝ 1 G := (χ.contDiff).smul hF
  have hGs : HasCompactSupport G := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hG.lipschitzWith_of_hasCompactSupport hGs one_ne_zero
  obtain ⟨M, hM⟩ := hGs.exists_bound_of_continuous hG.continuous
  obtain ⟨x, hx0, hx⟩ := ode_bounded G K M.toNNReal hK
    (fun x => (hM x).trans (Real.le_coe_toNNReal M)) x0 T hT
  refine ⟨x, hx0, ?_⟩
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => ‖j (x s)‖ ^ 2)
      (2 * ⟪j (x t), j (G (x t))⟫) (Icc 0 T) t := fun t ht =>
    ((j.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht))).norm_sq
  have hle : ∀ ⦃t⦄, t ∈ Icc 0 T → ‖j (x t)‖ ^ 2 ≤ ‖j x0‖ ^ 2 := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun s => ‖j (x s)‖ ^ 2)
      (B := fun _ => ‖j x0‖ ^ 2) (B' := fun _ => 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => deriv_Ici (hd t ⟨ht.1, ht.2.le⟩) ht) (by simp [hx0]) continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) ?_
    intro t ht
    have : ⟪j (x t), j (G (x t))⟫ = χ (x t) * ⟪j (x t), j (F (x t))⟫ := by
      simp [G, inner_smul_right]
    rw [this]
    have h5 : 0 ≤ χ (x t) := χ.nonneg
    nlinarith [mul_nonneg h5 (neg_nonneg.2 (hneg (x t)))]
  intro t ht
  have h1 : ‖j (x t)‖ ≤ ‖j x0‖ := le_of_sq_le_sq (hle ht) (norm_nonneg _)
  have h2 : ‖x t‖ ≤ R := by
    have := hb (x t)
    have h3 : (κ : ℝ) * ‖j (x t)‖ ≤ κ * ‖j x0‖ := by gcongr
    simp only [R]; linarith
  have h3 : χ (x t) = 1 := χ.one_of_mem_closedBall (by simpa using h2)
  have := hx t ht
  simpa [G, h3] using this

section
variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

set_option maxHeartbeats 1600000 in
theorem galerkin_exists (i : V →L[ℝ] H) (g : V →L[ℝ] G) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hi : Function.Injective i) (b0 : ∀ u v, b u v v = 0) (ν : ℝ) (hν : 0 ≤ ν)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] (a : V) (ha : a ∈ W) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U U' U'' : ℝ → V, U 0 = a ∧ ∀ t ∈ Icc 0 T, U t ∈ W ∧ U' t ∈ W ∧
      HasDerivWithinAt U (U' t) (Icc 0 T) t ∧ HasDerivWithinAt U' (U'' t) (Icc 0 T) t ∧
      (∀ v ∈ W, ⟪i (U' t), i v⟫ + ν * ⟪g (U t), g v⟫ + b (U t) (U t) v = 0) ∧
      (∀ v ∈ W, ⟪i (U'' t), i v⟫ + ν * ⟪g (U' t), g v⟫ + b (U' t) (U t) v
        + b (U t) (U' t) v = 0) := by
  let β : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y : W => ⟪i x, i y⟫)
    (by intros; simp [inner_add_left]) (by intros; simp [inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [inner_smul_right])
  have hβ : Function.Injective β := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have : β x x = 0 := by rw [hx]; rfl
    have h2 : i x = 0 := by simpa [β] using this
    have h3 : (x : V) = 0 := hi (by simpa using h2)
    exact_mod_cast h3
  let e : W ≃ₗ[ℝ] Module.Dual ℝ W :=
    LinearMap.linearEquivOfInjective β hβ (Subspace.dual_finrank_eq).symm
  have he : ∀ (φ : Module.Dual ℝ W) (v : W), ⟪i (e.symm φ : V), i v⟫ = φ v := by
    intro φ v
    have : e (e.symm φ) v = φ v := by rw [e.apply_symm_apply]
    exact this
  let α : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y : W => ν * ⟪g x, g y⟫)
    (by intros; simp [inner_add_left, mul_add]) (by intros; simp [inner_smul_left]; ring)
    (by intros; simp [inner_add_right, mul_add]) (by intros; simp [inner_smul_right]; ring)
  let A : W →ₗ[ℝ] W := -(e.symm.toLinearMap ∘ₗ α)
  let B : W →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ
    (fun x y : W => -(e.symm ((b x y).comp W.subtype)))
    (by intros; simp [LinearMap.add_comp]; abel) (by intros; simp [LinearMap.smul_comp])
    (by intros; simp [LinearMap.add_comp]; abel) (by intros; simp [LinearMap.smul_comp])
  have hA : ∀ x v : W, ⟪i (A x : V), i v⟫ = - (ν * ⟪g x, g v⟫) := by
    intro x v
    have := he (α x) v
    simp only [A, LinearMap.neg_apply, LinearMap.comp_apply, Submodule.coe_neg, map_neg,
      inner_neg_left]
    rw [neg_inj]; exact this
  have hB : ∀ x y v : W, ⟪i (B x y : V), i v⟫ = - b x y v := by
    intro x y v
    have := he ((b x y).comp W.subtype) v
    simp only [B, LinearMap.mk₂_apply, Submodule.coe_neg, map_neg, inner_neg_left]
    rw [neg_inj]; exact this
  let Ac : W →L[ℝ] W := LinearMap.toContinuousLinearMap A
  let Bc : W →L[ℝ] W →L[ℝ] W :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap).toLinearMap ∘ₗ B)
  have hAc : ∀ x, Ac x = A x := fun x => rfl
  have hBc : ∀ x y, Bc x y = B x y := fun x y => rfl
  let F : W → W := fun x => Ac x + Bc x x
  have hFd : ∀ x, HasFDerivAt F (Ac + (Bc.flip x + Bc x)) x := by
    intro x
    refine Ac.hasFDerivAt.add ?_
    have := (Bc.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    change Bc x y + Bc y x = Bc y x + Bc x y
    exact add_comm _ _
  have hFc : ContDiff ℝ 1 F := Ac.contDiff.add (Bc.contDiff.clm_apply contDiff_id)
  let j : W →L[ℝ] H := i.comp W.subtypeL
  have hjinj : Function.Injective j := hi.comp Subtype.val_injective
  obtain ⟨x, hx0, hx⟩ := ode_abs j hjinj F hFc (by
    intro x
    have h1 : ⟪j x, j (F x)⟫ = ⟪i (A x : V), i x⟫ + ⟪i (B x x : V), i x⟫ := by
      rw [real_inner_comm, ← inner_add_left, ← map_add]; rfl
    rw [h1, hA, hB, b0]
    have : 0 ≤ ⟪g x, g x⟫ := real_inner_self_nonneg
    nlinarith [mul_nonneg hν this]) ⟨a, ha⟩ T hT
  refine ⟨fun t => (x t : V), fun t => (F (x t) : V),
    fun t => ((Ac + (Bc.flip (x t) + Bc (x t))) (F (x t)) : W), by simp [hx0], ?_⟩
  intro t ht
  refine ⟨(x t).2, (F (x t)).2, ?_, ?_, ?_, ?_⟩
  · exact W.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  · exact W.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
      ((hFd (x t)).comp_hasDerivWithinAt t (hx t ht))
  · intro v hv
    have h1 := hA (x t) ⟨v, hv⟩
    have h2 := hB (x t) (x t) ⟨v, hv⟩
    have h3 : i (F (x t) : V) = i (A (x t) : V) + i (B (x t) (x t) : V) := by
      rw [← map_add]; rfl
    simp only at h1 h2
    rw [h3, inner_add_left, h1, h2]; ring
  · intro v hv
    have h1 := hA (F (x t)) ⟨v, hv⟩
    have h2 := hB (F (x t)) (x t) ⟨v, hv⟩
    have h2' := hB (x t) (F (x t)) ⟨v, hv⟩
    have h3 : i (((Ac + (Bc.flip (x t) + Bc (x t))) (F (x t)) : W) : V)
        = i (A (F (x t)) : V) + (i (B (F (x t)) (x t) : V) + i (B (x t) (F (x t)) : V)) := by
      rw [← map_add, ← map_add]; rfl
    simp only at h1 h2 h2'
    rw [h3, inner_add_left, inner_add_left, h1, h2, h2']; ring

end
end NSGal
open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace NNReal

namespace NSGal

theorem young_cube {α β ν : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hν : 0 < ν) :
    α ^ 3 * β ≤ ν * α ^ 4 + β ^ 4 / ν ^ 3 := by
  rcases le_total β (ν * α) with h | h
  · have h1 : α ^ 3 * β ≤ α ^ 3 * (ν * α) := by gcongr
    have h2 : 0 ≤ β ^ 4 / ν ^ 3 := by positivity
    nlinarith
  · have h0 : α ≤ β / ν := by rw [le_div_iff₀ hν]; linarith
    have h1 : α ^ 3 * β ≤ (β / ν) ^ 3 * β := by gcongr
    have h2 : (β / ν) ^ 3 * β = β ^ 4 / ν ^ 3 := by field_simp
    have h3 : 0 ≤ ν * α ^ 4 := by positivity
    linarith

theorem scalar_key {ν C M : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ p r g q y' s : ℝ, 0 ≤ p → 0 ≤ r → 0 ≤ g → 0 ≤ s → s ≤ 1 →
      p ^ 4 + ν * q ≤ C * g ^ 2 * p * r → y' / 2 ≤ -ν * r ^ 4 + C * p * r ^ 3 * g →
      ν * g ^ 2 + s ^ 2 * p ^ 4 ≤ M → 2 * s * (2 * ν * q + p ^ 4 + s ^ 2 * y') < L := by
  let ε : ℝ := min 1 ν
  have hε : 0 < ε := lt_min one_pos hν
  let N : ℝ := M / ν
  have hN : 0 ≤ N := by positivity
  refine ⟨2 * (C ^ 2 * N ^ 2 / ε + (2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3) + 1, by positivity, ?_⟩
  intro p r g q y' s hp hr hg hs hs1 h1 h2 h3
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 2 = s := ⟨√s, Real.sqrt_nonneg _, Real.sq_sqrt hs⟩
  have hg2 : g ^ 2 ≤ N := by
    rw [le_div_iff₀ hν]
    have : 0 ≤ (σ ^ 2) ^ 2 * p ^ 4 := by positivity
    linarith
  have hg4 : (g ^ 2) ^ 2 ≤ N ^ 2 := by gcongr
  have hP : (σ * p) ^ 4 ≤ M := by
    have : 0 ≤ ν * g ^ 2 := by positivity
    have e : (σ * p) ^ 4 = (σ ^ 2) ^ 2 * p ^ 4 := by ring
    linarith
  set b := σ * r with hb
  have hb0 : 0 ≤ b := by positivity
  have k1 : σ ^ 2 * (2 * ν * q + p ^ 4 + (σ ^ 2) ^ 2 * y') ≤
      2 * C * g ^ 2 * (σ * p * b) - σ ^ 2 * p ^ 4 - 2 * ν * σ ^ 2 * b ^ 4
        + σ ^ 2 * (b ^ 3 * (2 * C * (σ * p) * g)) := by
    have e1 : 2 * ν * q + p ^ 4 + (σ ^ 2) ^ 2 * y' ≤ 2 * (C * g ^ 2 * p * r) - p ^ 4
        + (σ ^ 2) ^ 2 * (2 * (-ν * r ^ 4 + C * p * r ^ 3 * g)) := by
      have : (σ ^ 2) ^ 2 * y' ≤ (σ ^ 2) ^ 2 * (2 * (-ν * r ^ 4 + C * p * r ^ 3 * g)) := by
        gcongr; linarith
      linarith
    calc _ ≤ σ ^ 2 * (2 * (C * g ^ 2 * p * r) - p ^ 4
        + (σ ^ 2) ^ 2 * (2 * (-ν * r ^ 4 + C * p * r ^ 3 * g))) := by gcongr
      _ = _ := by rw [hb]; ring
  have k2 : b ^ 3 * (2 * C * (σ * p) * g) ≤ ν * b ^ 4 + (2 * C * (σ * p) * g) ^ 4 / ν ^ 3 :=
    young_cube hb0 (by positivity) hν
  have k3 : (2 * C * (σ * p) * g) ^ 4 / ν ^ 3 ≤ (2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3 := by
    have e : (2 * C * (σ * p) * g) ^ 4 = (2 * C) ^ 4 * ((σ * p) ^ 4 * (g ^ 2) ^ 2) := by ring
    rw [e]; gcongr
  have k4 : 2 * C * g ^ 2 * (σ * p * b) ≤ σ ^ 2 * p ^ 4 + σ ^ 2 * ν * b ^ 4 + C ^ 2 * N ^ 2 / ε := by
    have a1 : 2 * (C * g ^ 2) * (σ * p * b) ≤ ε * (σ * p * b) ^ 2 + (C * g ^ 2) ^ 2 / ε := by
      have : 0 ≤ (ε * (σ * p * b) - C * g ^ 2) ^ 2 / ε := by positivity
      have e : (ε * (σ * p * b) - C * g ^ 2) ^ 2 / ε =
        ε * (σ * p * b) ^ 2 - 2 * (C * g ^ 2) * (σ * p * b) + (C * g ^ 2) ^ 2 / ε := by
        field_simp; ring
      linarith
    have a2 : (C * g ^ 2) ^ 2 / ε ≤ C ^ 2 * N ^ 2 / ε := by
      have e : (C * g ^ 2) ^ 2 = C ^ 2 * (g ^ 2) ^ 2 := by ring
      rw [e]; gcongr
    have a3 : ε * (p ^ 2 * b ^ 2) ≤ p ^ 4 + ν * b ^ 4 := by
      have c1 : p ^ 2 * b ^ 2 ≤ p ^ 4 + b ^ 4 := by
        nlinarith [sq_nonneg (p ^ 2 - b ^ 2), sq_nonneg (p ^ 2), sq_nonneg (b ^ 2)]
      have c2 : ε * p ^ 4 ≤ 1 * p ^ 4 := by gcongr; exact min_le_left _ _
      have c3 : ε * b ^ 4 ≤ ν * b ^ 4 := by gcongr; exact min_le_right _ _
      nlinarith
    have a4 : ε * (σ * p * b) ^ 2 ≤ σ ^ 2 * (p ^ 4 + ν * b ^ 4) := by
      calc ε * (σ * p * b) ^ 2 = σ ^ 2 * (ε * (p ^ 2 * b ^ 2)) := by ring
        _ ≤ _ := by gcongr
    linarith
  have k5 : σ ^ 2 * (b ^ 3 * (2 * C * (σ * p) * g)) ≤
      σ ^ 2 * ν * b ^ 4 + (2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3 := by
    have c0 : 0 ≤ (2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3 := by positivity
    calc _ ≤ σ ^ 2 * (ν * b ^ 4 + (2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3) := by gcongr; linarith
      _ = σ ^ 2 * ν * b ^ 4 + σ ^ 2 * ((2 * C) ^ 4 * (M * N ^ 2) / ν ^ 3) := by ring
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left c0 hs1
  linarith

theorem deriv_Ici' {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {f' : W}
    {T t : ℝ} (h : HasDerivWithinAt f f' (Icc 0 T) t) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

theorem comp_sq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → W} {f' : W}
    {S s : ℝ} (h : HasDerivWithinAt f f' (Icc 0 (S ^ 2)) (s ^ 2)) (_hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (fun x => f (x ^ 2)) ((2 * s) • f') (Icc 0 S) s := by
  have h1 : HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * s) (Icc 0 S) s := by
    simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have h2 : MapsTo (fun x : ℝ => x ^ 2) (Icc 0 S) (Icc 0 (S ^ 2)) := fun x hx =>
    ⟨by positivity, by have := hx.1; have := hx.2; simp only; gcongr⟩
  exact HasDerivWithinAt.scomp (h := fun x : ℝ => x ^ 2) s h h1 h2

section
variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A smooth solution of the Galerkin system in `W`, with time derivatives. -/
structure GalSol (i : V →L[ℝ] H) (g : V →L[ℝ] G) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ν T : ℝ)
    (W : Submodule ℝ V) (U U' U'' : ℝ → V) : Prop where
  mem : ∀ t ∈ Icc 0 T, U t ∈ W
  mem' : ∀ t ∈ Icc 0 T, U' t ∈ W
  d1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (U' t) (Icc 0 T) t
  d2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt U' (U'' t) (Icc 0 T) t
  e1 : ∀ t ∈ Icc 0 T, ∀ v ∈ W, ⟪i (U' t), i v⟫ + ν * ⟪g (U t), g v⟫ + b (U t) (U t) v = 0
  e2 : ∀ t ∈ Icc 0 T, ∀ v ∈ W, ⟪i (U'' t), i v⟫ + ν * ⟪g (U' t), g v⟫ + b (U' t) (U t) v
        + b (U t) (U' t) v = 0

theorem apriori (i : V →L[ℝ] H) (g : V →L[ℝ] G) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b0 : ∀ u v, b u v v = 0) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (B1 : ∀ u v w, |b u v w| ≤ C * ‖g u‖ * ‖g v‖ * (√‖i w‖ * √‖g w‖))
    (B2 : ∀ u v w, |b u v w| ≤ C * (√‖i u‖ * √‖g u‖) * ‖g v‖ * ‖g w‖) (Z : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 < M ∧ ∀ (W : Submodule ℝ V) (U U' U'' : ℝ → V),
      GalSol i g b ν T W U U' U'' → ‖g (U 0)‖ ≤ Z →
      ∀ t ∈ Icc 0 T, ν * ‖g (U t)‖ ^ 2 + t * ‖i (U' t)‖ ^ 2 ≤ M := by
  let M : ℝ := ν * Z ^ 2 + 2
  have hM : 0 < M := by positivity
  obtain ⟨L, hL, key⟩ := scalar_key (M := M) hν hC hM.le
  let S : ℝ := min 1 (1 / L)
  have hS : 0 < S := lt_min one_pos (by positivity)
  have hS1 : S ≤ 1 := min_le_left _ _
  have hSL : L * S ≤ 1 := by
    have : S ≤ 1 / L := min_le_right _ _
    calc L * S ≤ L * (1 / L) := by gcongr
      _ = 1 := by field_simp
  refine ⟨S ^ 2, M, by positivity, hM, ?_⟩
  intro W U U' U'' h hZ
  let q : ℝ → ℝ := fun t => ⟪g (U t), g (U' t)⟫
  let y' : ℝ → ℝ := fun t => 2 * ⟪i (U' t), i (U'' t)⟫
  let Φ : ℝ → ℝ := fun s => ν * ‖g (U (s ^ 2))‖ ^ 2 + s ^ 2 * ‖i (U' (s ^ 2))‖ ^ 2
  have mem2 : ∀ s ∈ Icc 0 S, s ^ 2 ∈ Icc 0 (S ^ 2) := fun s hs =>
    ⟨by positivity, by have := hs.1; have := hs.2; gcongr⟩
  have hΦ : ∀ s ∈ Icc 0 S, HasDerivWithinAt Φ
      (2 * s * (2 * ν * q (s ^ 2) + ‖i (U' (s ^ 2))‖ ^ 2 + s ^ 2 * y' (s ^ 2))) (Icc 0 S) s := by
    intro s hs
    have d1 := comp_sq (h.d1 _ (mem2 s hs)) hs
    have d2 := comp_sq (h.d2 _ (mem2 s hs)) hs
    have f1 := (g.hasFDerivAt.comp_hasDerivWithinAt s d1).norm_sq
    have f2 := (i.hasFDerivAt.comp_hasDerivWithinAt s d2).norm_sq
    have f3 : HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * s) (Icc 0 S) s := by
      simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt
    refine ((f1.const_mul ν).add (f3.mul f2)).congr_deriv ?_
    simp only [Function.comp, map_smul, inner_smul_right, q, y']
    ring
  have hB : ∀ ⦃s⦄, s ∈ Icc 0 S → Φ s ≤ (ν * Z ^ 2 + 1) + L * s := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := Φ)
      (B := fun s => (ν * Z ^ 2 + 1) + L * s) (B' := fun _ => L)
      (fun s hs => (hΦ s hs).continuousWithinAt)
      (fun s hs => deriv_Ici' (hΦ s ⟨hs.1, hs.2.le⟩) hs) ?_ (by fun_prop) ?_ ?_
    · have : ‖g (U 0)‖ ^ 2 ≤ Z ^ 2 := by gcongr
      have : ν * ‖g (U 0)‖ ^ 2 ≤ ν * Z ^ 2 := by gcongr
      simp [Φ]; linarith
    · intro s _
      simpa using (((hasDerivAt_id s).const_mul L).const_add (ν * Z ^ 2 + 1)).hasDerivWithinAt
    · intro s hs hsB
      have hs' : s ∈ Icc 0 S := ⟨hs.1, hs.2.le⟩
      have ht := mem2 s hs'
      have hP : √‖i (U' (s ^ 2))‖ ^ 4 = ‖i (U' (s ^ 2))‖ ^ 2 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (norm_nonneg _)]
      have hR2 : √‖g (U' (s ^ 2))‖ ^ 2 = ‖g (U' (s ^ 2))‖ := Real.sq_sqrt (norm_nonneg _)
      have hR : √‖g (U' (s ^ 2))‖ ^ 4 = ‖g (U' (s ^ 2))‖ ^ 2 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (norm_nonneg _)]
      have := key √‖i (U' (s ^ 2))‖ √‖g (U' (s ^ 2))‖ ‖g (U (s ^ 2))‖ (q (s ^ 2)) (y' (s ^ 2)) s
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) hs.1 (hs.2.le.trans hS1) ?_ ?_ ?_
      · rwa [hP] at this
      · have e := h.e1 _ ht _ (h.mem' _ ht)
        have b1 := neg_abs_le (b (U (s ^ 2)) (U (s ^ 2)) (U' (s ^ 2)))
        have b2 := B1 (U (s ^ 2)) (U (s ^ 2)) (U' (s ^ 2))
        rw [real_inner_self_eq_norm_sq] at e
        rw [hP]
        simp only [q]
        nlinarith
      · have e := h.e2 _ ht _ (h.mem' _ ht)
        have b1 := neg_abs_le (b (U' (s ^ 2)) (U (s ^ 2)) (U' (s ^ 2)))
        have b2 := B2 (U' (s ^ 2)) (U (s ^ 2)) (U' (s ^ 2))
        rw [b0, real_inner_self_eq_norm_sq, real_inner_comm] at e
        rw [hR]
        have e3 : C * √‖i (U' (s ^ 2))‖ * √‖g (U' (s ^ 2))‖ ^ 3 * ‖g (U (s ^ 2))‖ =
          C * (√‖i (U' (s ^ 2))‖ * √‖g (U' (s ^ 2))‖) * ‖g (U (s ^ 2))‖ * ‖g (U' (s ^ 2))‖ := by
          rw [show √‖g (U' (s ^ 2))‖ ^ 3 = √‖g (U' (s ^ 2))‖ ^ 2 * √‖g (U' (s ^ 2))‖ by ring, hR2]
          ring
        rw [e3]
        simp only [y']
        linarith
      · rw [hP]
        have : Φ s ≤ M := by
          rw [hsB]
          have : L * s ≤ L * S := by gcongr; exact hs.2.le
          simp only [M]; linarith
        exact this
  intro t ht
  have hs : √t ∈ Icc 0 S := ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hS.le, ht.2⟩⟩
  have h1 := hB hs
  simp only [Φ, Real.sq_sqrt ht.1] at h1
  have : L * √t ≤ L * S := by gcongr; exact hs.2
  simp only [M]; linarith

theorem GalSol.holder {i : V →L[ℝ] H} {g : V →L[ℝ] G} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν T M : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {W : Submodule ℝ V} {U U' U'' : ℝ → V} (h : GalSol i g b ν T W U U' U'')
    (hM : ∀ t ∈ Icc 0 T, ν * ‖g (U t)‖ ^ 2 + t * ‖i (U' t)‖ ^ 2 ≤ M) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖i (U t) - i (U s)‖ ≤ 2 * √M * |√t - √s| := by
  obtain ⟨S, hS, rfl⟩ : ∃ S : ℝ, 0 < S ∧ S ^ 2 = T := ⟨√T, Real.sqrt_pos.2 hT, Real.sq_sqrt hT.le⟩
  have mem2 : ∀ s ∈ Icc 0 S, s ^ 2 ∈ Icc 0 (S ^ 2) := fun s hs =>
    ⟨by positivity, by have := hs.1; have := hs.2; gcongr⟩
  have hd : ∀ s ∈ Icc 0 S, HasDerivWithinAt (fun x => i (U (x ^ 2)))
      (i ((2 * s) • U' (s ^ 2))) (Icc 0 S) s := fun s hs =>
    i.hasFDerivAt.comp_hasDerivWithinAt s (comp_sq (h.d1 _ (mem2 s hs)) hs)
  have hb : ∀ s ∈ Icc 0 S, ‖i ((2 * s) • U' (s ^ 2))‖ ≤ 2 * √M := by
    intro s hs
    have h1 := hM _ (mem2 s hs)
    have h2 : (s * ‖i (U' (s ^ 2))‖) ^ 2 ≤ M := by
      have : 0 ≤ ν * ‖g (U (s ^ 2))‖ ^ 2 := by positivity
      calc _ = s ^ 2 * ‖i (U' (s ^ 2))‖ ^ 2 := by ring
        _ ≤ M := by linarith
    have h3 : s * ‖i (U' (s ^ 2))‖ ≤ √M := Real.le_sqrt_of_sq_le h2
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by have := hs.1; positivity)]
    linarith
  intro s hs t ht
  have m : ∀ t ∈ Icc 0 (S ^ 2), √t ∈ Icc 0 S := fun t ht =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hS.le, ht.2⟩⟩
  have := (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (m s hs) (m t ht)
  simpa [Real.sq_sqrt hs.1, Real.sq_sqrt ht.1] using this

theorem ftc {f f' : ℝ → ℝ} {T : ℝ} (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hc : ContinuousOn f' (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ r in s..t, f' r = f t - f s := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (fun r hr => ((h r (hsub hr)).continuousWithinAt.mono hsub)) (fun r hr => ?_) ?_
  · exact (h r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds (hs.trans_lt hr.1) (hr.2.trans_le ht))
  · exact ((hc.mono hsub).intervalIntegrable_of_Icc hst)

theorem GalSol.contU {i : V →L[ℝ] H} {g : V →L[ℝ] G} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν T : ℝ} {W : Submodule ℝ V} {U U' U'' : ℝ → V} (h : GalSol i g b ν T W U U' U'') :
    ContinuousOn U (Icc 0 T) := fun t ht => (h.d1 t ht).continuousWithinAt

theorem GalSol.weak {i : V →L[ℝ] H} {g : V →L[ℝ] G} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {ν T : ℝ} {W : Submodule ℝ V} {U U' U'' : ℝ → V} (h : GalSol i g b ν T W U U' U'')
    {v : V} (hv : v ∈ W) :
    ContinuousOn (fun s => ν * ⟪g (U s), g v⟫ + b (U s) (U s) v) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ⟪i (U t), i v⟫ + ∫ s in (0:ℝ)..t, (ν * ⟪g (U s), g v⟫ + b (U s) (U s) v)
      = ⟪i (U 0), i v⟫ := by
  have hc : ContinuousOn (fun s => ⟪i (U' s), i v⟫) (Icc 0 T) := by
    have : ContinuousOn U' (Icc 0 T) := fun t ht => (h.d2 t ht).continuousWithinAt
    exact (i.continuous.comp_continuousOn this).inner continuousOn_const
  have he : ∀ s ∈ Icc 0 T, ν * ⟪g (U s), g v⟫ + b (U s) (U s) v = -⟪i (U' s), i v⟫ :=
    fun s hs => by linarith [h.e1 s hs v hv]
  refine ⟨hc.neg.congr he, fun t ht => ?_⟩
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => ⟪i (U r), i v⟫) ⟪i (U' s), i v⟫
      (Icc 0 T) s := fun s hs => by
    have := (i.hasFDerivAt.comp_hasDerivWithinAt s (h.d1 s hs)).inner ℝ
      (hasDerivWithinAt_const s (Icc 0 T) (i v))
    simpa using this
  have h1 := ftc hd hc le_rfl ht.1 ht.2
  have h2 : ∫ s in (0:ℝ)..t, (ν * ⟪g (U s), g v⟫ + b (U s) (U s) v) =
      - ∫ s in (0:ℝ)..t, ⟪i (U' s), i v⟫ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => he s ?_
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  rw [h2, h1]; ring

theorem GalSol.energy {i : V →L[ℝ] H} {g : V →L[ℝ] G} {b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (b0 : ∀ u v, b u v v = 0)
    {ν T : ℝ} {W : Submodule ℝ V} {U U' U'' : ℝ → V} (h : GalSol i g b ν T W U U' U'')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖i (U t)‖ ^ 2 / 2 + ν * ∫ r in s..t, ‖g (U r)‖ ^ 2 = ‖i (U s)‖ ^ 2 / 2 := by
  have hc : ContinuousOn (fun s => -(ν * ‖g (U s)‖ ^ 2)) (Icc 0 T) :=
    (((g.continuous.comp_continuousOn h.contU).norm.pow 2).const_smul ν).neg
  have hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => ‖i (U r)‖ ^ 2 / 2) (-(ν * ‖g (U s)‖ ^ 2))
      (Icc 0 T) s := fun s hs => by
    have := (i.hasFDerivAt.comp_hasDerivWithinAt s (h.d1 s hs)).norm_sq.div_const 2
    refine this.congr_deriv ?_
    have e := h.e1 s hs _ (h.mem s hs)
    rw [b0, real_inner_self_eq_norm_sq, real_inner_comm] at e
    simp only [Function.comp]
    linarith
  have h1 := ftc hd hc hs hst ht
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
  linarith

end
end NSGal

open scoped Interval
namespace NSGal
section
variable {V H G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem weak_lim [CompleteSpace V] [CompleteSpace H] (i : V →L[ℝ] H) (hi : Function.Injective i)
    {R : ℝ} (x : ℕ → V) (hx : ∀ k, ‖x k‖ ≤ R) (h : H)
    (hh : Tendsto (fun k => i (x k)) atTop (𝓝 h)) :
    ∃ y : V, i y = h ∧ ‖y‖ ≤ R ∧ ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun k => ℓ (x k)) atTop (𝓝 (ℓ y)) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hx 0)
  let A := ContinuousLinearMap.adjoint i
  have hA : ∀ η v, ⟪A η, v⟫ = ⟪η, i v⟫ := fun η v => ContinuousLinearMap.adjoint_inner_left i v η
  have hdense : Dense (LinearMap.range (A : H →ₗ[ℝ] V) : Set V) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have h1 : ⟪i v, i v⟫ = 0 := by rw [← hA]; exact hv _ ⟨i v, rfl⟩
    have h2 : i v = 0 := inner_self_eq_zero.1 h1
    exact hi (by simpa using h2)
  have hA' : ∀ η, Tendsto (fun k => ⟪A η, x k⟫) atTop (𝓝 ⟪η, h⟫) := fun η => by
    simp only [hA]; exact tendsto_const_nhds.inner hh
  have hC : ∀ v, CauchySeq (fun k => ⟪v, x k⟫) := by
    intro v
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨z, hη, η, hz⟩ := Metric.dense_iff.1 hdense v (ε / (4 * (R + 1))) (by positivity)
    have hz : A η = z := hz
    subst hz
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hA' η).cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1 ⊢
    have h3 : ‖v - A η‖ < ε / (4 * (R + 1)) := by
      rw [← dist_eq_norm, dist_comm]; exact hη
    have h2 : ∀ k, |⟪v - A η, x k⟫| ≤ ε / 4 := fun k => by
      calc _ ≤ ‖v - A η‖ * ‖x k‖ := abs_real_inner_le_norm _ _
        _ ≤ ε / (4 * (R + 1)) * (R + 1) := by gcongr; linarith [hx k]
        _ = ε / 4 := by field_simp
    have h4 : ⟪v, x n⟫ - ⟪v, x N⟫ = ⟪v - A η, x n⟫ - ⟪v - A η, x N⟫ + (⟪A η, x n⟫ - ⟪A η, x N⟫) := by
      simp only [inner_sub_left]; ring
    rw [h4]
    have a1 := abs_le.1 (h2 n)
    have a2 := abs_le.1 (h2 N)
    have a3 := abs_lt.1 h1
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  choose φ hφ using fun v => cauchySeq_tendsto_of_complete (hC v)
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := φ
      map_add' := fun u v => tendsto_nhds_unique (hφ (u + v)) (by
        simpa only [inner_add_left] using (hφ u).add (hφ v))
      map_smul' := fun c v => tendsto_nhds_unique (hφ (c • v)) (by
        simpa only [real_inner_smul_left, smul_eq_mul, RingHom.id_apply] using (hφ v).const_mul c) }
  have hL : ∀ v, ‖L v‖ ≤ R * ‖v‖ := fun v => by
    refine le_of_tendsto (hφ v).norm (Eventually.of_forall fun k => ?_)
    calc ‖⟪v, x k⟫‖ ≤ ‖v‖ * ‖x k‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * R := by gcongr; exact hx k
      _ = _ := mul_comm _ _
  let y := (InnerProductSpace.toDual ℝ V).symm (L.mkContinuous R hL)
  have hy : ∀ v, ⟪v, y⟫ = φ v := fun v => by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  refine ⟨y, ?_, ?_, ?_⟩
  · refine ext_inner_left ℝ fun η => ?_
    rw [← hA, hy]
    exact tendsto_nhds_unique (hφ _) (hA' η)
  · calc ‖y‖ = ‖L.mkContinuous R hL‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ R := L.mkContinuous_norm_le hR hL
  · intro ℓ
    have h1 : ∀ v, ℓ v = ⟪(InnerProductSpace.toDual ℝ V).symm ℓ, v⟫ := fun v =>
      InnerProductSpace.toDual_symm_apply.symm
    simp only [h1, hy]
    exact hφ _

theorem extract [CompleteSpace V] [CompleteSpace H] (i : V →L[ℝ] H) (hi : Function.Injective i)
    {R K T : ℝ} (hcomp : IsCompact (closure (i '' Metric.closedBall 0 R))) (U : ℕ → ℝ → V)
    (hU : ∀ m, ∀ t ∈ Icc 0 T, ‖U m t‖ ≤ R)
    (hc : ∀ m, ContinuousOn (U m) (Icc 0 T))
    (hH : ∀ m, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖i (U m t) - i (U m s)‖ ≤ K * |√t - √s|) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℝ → V,
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R ∧
        ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun k => ℓ (U (σ k) t)) atTop (𝓝 (ℓ (u t)))) ∧
      TendstoUniformlyOn (fun k t => i (U (σ k) t)) (fun t => i (u t)) atTop (Icc 0 T) ∧
      ContinuousOn (fun t => i (u t)) (Icc 0 T) := by
  let f : ℕ → BoundedContinuousFunction (Icc 0 T) H := fun m =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => i (U m t),
      i.continuous.comp (continuousOn_iff_continuous_domRestrict.1 (hc m))⟩
  let S := closure (i '' Metric.closedBall (0 : V) R)
  let A : Set (BoundedContinuousFunction (Icc 0 T) H) :=
    {f | (∀ t, f t ∈ S) ∧ ∀ s t : Icc 0 T, dist (f s) (f t) ≤ K * |√(t : ℝ) - √(s : ℝ)|}
  have hev : ∀ t : Icc 0 T, Continuous fun f : BoundedContinuousFunction (Icc 0 T) H => f t :=
    fun t => continuous_eval_const t
  have hAc : IsClosed A := by
    have hA : A = (⋂ t : Icc 0 T, (fun f : BoundedContinuousFunction (Icc 0 T) H => f t) ⁻¹' S) ∩
        ⋂ s : Icc 0 T, ⋂ t : Icc 0 T, {f : BoundedContinuousFunction (Icc 0 T) H |
          dist (f s) (f t) ≤ K * |√(t : ℝ) - √(s : ℝ)|} := by
      ext f
      simp only [mem_inter_iff, mem_iInter, mem_preimage]
      exact Iff.rfl
    rw [hA]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun t => isClosed_closure.preimage (hev t)
    · exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((hev s).dist (hev t)) continuous_const
  have hAK : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ S hcomp A hAc (fun f x hf => hf.1 x) ?_
    intro t0
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun t : Icc 0 T => K * |√(t : ℝ) - √(t0 : ℝ)|) ?_ _
      (Eventually.of_forall fun t f => f.2.2 t0 t)
    have : Continuous fun t : Icc 0 T => K * |√(t : ℝ) - √(t0 : ℝ)| := by fun_prop
    simpa using this.tendsto t0
  have hfA : ∀ m, f m ∈ A := fun m =>
    ⟨fun t => subset_closure ⟨U m t, by simpa using hU m t t.2, rfl⟩, fun s t => by
      rw [dist_comm, dist_eq_norm]; exact hH m s s.2 t t.2⟩
  obtain ⟨F, hF, σ, hσ, hlim⟩ := hAK.tendsto_subseq hfA
  have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  have hex : ∀ t : Icc 0 T, ∃ y : V, i y = F t ∧ ‖y‖ ≤ R ∧
      ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun k => ℓ (U (σ k) t)) atTop (𝓝 (ℓ y)) := fun t =>
    weak_lim i hi (fun k => U (σ k) t) (fun k => hU _ t t.2) (F t) (hunif.tendsto_at t)
  choose y hy1 hy2 hy3 using hex
  let u : ℝ → V := fun t => if h : t ∈ Icc 0 T then y ⟨t, h⟩ else 0
  have hu : ∀ t (h : t ∈ Icc 0 T), u t = y ⟨t, h⟩ := fun t h => dif_pos h
  refine ⟨σ, hσ, u, fun t ht => ?_, ?_, ?_⟩
  · rw [hu t ht]; exact ⟨hy2 _, hy3 _⟩
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have : (fun t => i (u t)) ∘ ((↑) : Icc 0 T → ℝ) = F := by
      funext t; simp only [Function.comp]; rw [hu t t.2]; exact hy1 t
    rw [this]; exact hunif
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc 0 T).domRestrict (fun t => i (u t)) = F := by
      funext t; simp only [Set.domRestrict_apply]; rw [hu t t.2]; exact hy1 t
    rw [this]; exact F.continuous

theorem mem_gal {w : ℕ → V} {v : V} (hv : v ∈ Submodule.span ℝ (range w)) :
    ∃ m, ∀ n, m ≤ n → v ∈ Submodule.span ℝ (w '' {j | j < n}) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨j + 1, fun n hn => Submodule.subset_span ⟨j, by simp only [mem_ofPred_eq]; omega, rfl⟩⟩
  | zero => exact ⟨0, fun n _ => Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨max m m', fun n hn => Submodule.add_mem _ (hm n (by omega)) (hm' n (by omega))⟩
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, fun n hn => Submodule.smul_mem _ _ (hm n hn)⟩

set_option maxHeartbeats 1600000 in
theorem abstract_main [CompleteSpace V] [CompleteSpace H] [SecondCountableTopology V]
    [SecondCountableTopology H]
    (i : V →L[ℝ] H) (g : V →L[ℝ] G) (b : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hn : ∀ v, ‖v‖ ^ 2 = ‖i v‖ ^ 2 + ‖g v‖ ^ 2) (hi : Function.Injective i)
    (hcomp : ∀ R : ℝ, IsCompact (closure (i '' Metric.closedBall 0 R)))
    (b0 : ∀ u v, b u v v = 0) {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (B1 : ∀ u v w, |b u v w| ≤ C * ‖g u‖ * ‖g v‖ * (√‖i w‖ * √‖g w‖))
    (B2 : ∀ u v w, |b u v w| ≤ C * (√‖i u‖ * √‖g u‖) * ‖g v‖ * ‖g w‖)
    (w : ℕ → V) (hdense : Dense (Submodule.span ℝ (range w) : Set V)) (u₀ : V) (a : ℕ → V)
    (ha : ∀ m, a m ∈ Submodule.span ℝ (w '' {j | j < m})) (hlim : Tendsto a atTop (𝓝 u₀)) :
    ∃ T : ℝ, 0 < T ∧ ∃ U U' U'' : ℕ → ℝ → V,
      (∀ m, GalSol i g b ν T (Submodule.span ℝ (w '' {j | j < m})) (U m) (U' m) (U'' m) ∧
        U m 0 = a m) ∧
      ∃ R : ℝ, (∀ m, ∀ t ∈ Icc 0 T, ‖U m t‖ ≤ R) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℝ → V, u 0 = u₀ ∧
        TendstoUniformlyOn (fun k t => i (U (σ k) t)) (fun t => i (u t)) atTop (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R) ∧
        AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) ∧
        ContinuousOn (fun t => i (u t)) (Icc 0 T) ∧
        (∀ v, IntegrableOn (fun s => ν * ⟪g (u s), g v⟫ + b (u s) (u s) v) (Ioc 0 T)) ∧
        (∀ v, ∀ t ∈ Icc 0 T, ⟪i (u t), i v⟫ +
          ∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v) = ⟪i u₀, i v⟫) ∧
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
          ‖i (u t)‖ ^ 2 / 2 + ν * ∫ r in s..t, ‖g (u r)‖ ^ 2 ≤ ‖i (u s)‖ ^ 2 / 2) := by
  have hin : ∀ v, ‖i v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [hn v]; nlinarith [sq_nonneg ‖g v‖]) (norm_nonneg _)
  have hgn : ∀ v, ‖g v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [hn v]; nlinarith [sq_nonneg ‖i v‖]) (norm_nonneg _)
  have Bn : ∀ u v z, |b u v z| ≤ C * ‖z‖ * ‖u‖ * ‖v‖ := fun u v z => by
    have h1 : √‖i z‖ * √‖g z‖ ≤ ‖z‖ := by
      calc _ ≤ √‖z‖ * √‖z‖ := by gcongr <;> [exact hin z; exact hgn z]
        _ = ‖z‖ := Real.mul_self_sqrt (norm_nonneg _)
    calc _ ≤ C * ‖g u‖ * ‖g v‖ * (√‖i z‖ * √‖g z‖) := B1 u v z
      _ ≤ C * ‖u‖ * ‖v‖ * ‖z‖ := by gcongr <;> [exact hgn u; exact hgn v]
      _ = _ := by ring
  -- continuity of `x ↦ b x x v`
  have hbc : ∀ v, Continuous fun x => b x x v := fun v => by
    let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => b x y v)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    let βc := β.mkContinuous₂ (C * ‖v‖) (fun x y => Bn x y v)
    have : Continuous fun x => βc x x := by fun_prop
    exact this
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ m, ‖a m‖ ≤ Z := by
    obtain ⟨Z, hZ⟩ := (Metric.isBounded_range_of_tendsto a hlim).exists_norm_le
    exact ⟨Z, fun m => hZ _ ⟨m, rfl⟩⟩
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
  obtain ⟨T, M, hT, hM, hap⟩ := apriori i g b b0 hν hC B1 B2 Z
  have hex : ∀ m, ∃ U U' U'' : ℝ → V,
      GalSol i g b ν T (Submodule.span ℝ (w '' {j | j < m})) U U' U'' ∧ U 0 = a m := by
    intro m
    have : FiniteDimensional ℝ (Submodule.span ℝ (w '' {j | j < m})) :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_lt_nat m).image w)
    obtain ⟨U, U', U'', h0, h⟩ := galerkin_exists i g b hi b0 ν hν.le _ (a m) (ha m) T hT.le
    exact ⟨U, U', U'', ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2.1,
      fun t ht => (h t ht).2.2.1, fun t ht => (h t ht).2.2.2.1, fun t ht => (h t ht).2.2.2.2.1,
      fun t ht => (h t ht).2.2.2.2.2⟩, h0⟩
  choose U U' U'' hG hU0 using hex
  have hap' : ∀ m, ∀ t ∈ Icc 0 T, ν * ‖g (U m t)‖ ^ 2 + t * ‖i (U' m t)‖ ^ 2 ≤ M := fun m =>
    hap _ _ _ _ (hG m) (by rw [hU0]; exact (hgn _).trans (hZ m))
  let R : ℝ := √(Z ^ 2 + M / ν)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR : ∀ m, ∀ t ∈ Icc 0 T, ‖U m t‖ ≤ R := by
    intro m t ht
    refine Real.le_sqrt_of_sq_le ?_
    rw [hn]
    have h1 : ‖g (U m t)‖ ^ 2 ≤ M / ν := by
      rw [le_div_iff₀ hν]
      have := hap' m t ht
      have : 0 ≤ t * ‖i (U' m t)‖ ^ 2 := by have := ht.1; positivity
      linarith
    have h2 : ‖i (U m t)‖ ^ 2 ≤ Z ^ 2 := by
      have h3 := (hG m).energy b0 le_rfl ht.1 ht.2
      have h4 : 0 ≤ ∫ r in (0:ℝ)..t, ‖g (U m r)‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun r _ => by positivity
      have h5 : ‖i (U m 0)‖ ^ 2 ≤ Z ^ 2 := by
        rw [hU0]; gcongr; exact (hin _).trans (hZ m)
      nlinarith [mul_nonneg hν.le h4]
    linarith
  obtain ⟨σ, hσ, u, hu, hunif, hcont⟩ := extract i hi (hcomp R) U hR (fun m => (hG m).contU)
    (fun m => (hG m).holder hT hν (hap' m))
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hiu : ∀ t ∈ Icc 0 T, Tendsto (fun k => i (U (σ k) t)) atTop (𝓝 (i (u t))) :=
    fun t ht => hunif.tendsto_at ht
  have hu0 : u 0 = u₀ := by
    refine hi (tendsto_nhds_unique (hiu 0 h0T) ?_)
    simp only [hU0]
    exact (i.continuous.tendsto _).comp (hlim.comp hσ.tendsto_atTop)
  have hmeas : AEStronglyMeasurable u (volume.restrict (Ioc 0 T)) := by
    borelize V
    borelize H
    have h1 : AEMeasurable (fun t => i (u t)) (volume.restrict (Ioc 0 T)) :=
      (hcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have h2 : MeasurableEmbedding i := i.continuous.measurableEmbedding hi
    exact (h2.aemeasurable_comp_iff.1 h1).aestronglyMeasurable
  have hbdF : ∀ v x, ‖x‖ ≤ R → |ν * ⟪g x, g v⟫ + b x x v| ≤ (ν * R + C * R * R) * ‖v‖ := by
    intro v x hx
    have h1 : |⟪g x, g v⟫| ≤ R * ‖v‖ := by
      calc _ ≤ ‖g x‖ * ‖g v‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖v‖ := by gcongr <;> [exact (hgn x).trans hx; exact hgn v]
    have h2 : |b x x v| ≤ C * ‖v‖ * R * R := by
      calc _ ≤ C * ‖v‖ * ‖x‖ * ‖x‖ := Bn x x v
        _ ≤ _ := by gcongr
    calc _ ≤ |ν * ⟪g x, g v⟫| + |b x x v| := abs_add_le _ _
      _ = ν * |⟪g x, g v⟫| + |b x x v| := by rw [abs_mul, abs_of_pos hν]
      _ ≤ ν * (R * ‖v‖) + C * ‖v‖ * R * R := by gcongr
      _ = _ := by ring
  have hFc : ∀ v, Continuous fun x => ν * ⟪g x, g v⟫ + b x x v := fun v =>
    ((g.continuous.inner continuous_const).const_smul ν).add (hbc v)
  have hInt : ∀ v, IntegrableOn (fun s => ν * ⟪g (u s), g v⟫ + b (u s) (u s) v) (Ioc 0 T) := by
    intro v
    refine Integrable.of_bound ((hFc v).comp_aestronglyMeasurable hmeas)
      ((ν * R + C * R * R) * ‖v‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    exact hbdF v _ (hu s (Ioc_subset_Icc_self hs)).1
  have hII : ∀ v, ∀ t ∈ Icc 0 T, IntervalIntegrable
      (fun s => ν * ⟪g (u s), g v⟫ + b (u s) (u s) v) volume 0 t := fun v t ht => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact (hInt v).mono_set (Ioc_subset_Ioc_right ht.2)
  -- pointwise convergence of the nonlinear term
  have hblim : ∀ v, ∀ t ∈ Icc 0 T, Tendsto (fun k => b (U (σ k) t) (U (σ k) t) v) atTop
      (𝓝 (b (u t) (u t) v)) := by
    intro v t ht
    let ℓ₀ : V →ₗ[ℝ] ℝ := (b (u t)).flip v
    let ℓ : V →L[ℝ] ℝ := ℓ₀.mkContinuous (C * ‖v‖ * ‖u t‖) (fun x => Bn (u t) x v)
    have h1 : Tendsto (fun k => b (u t) (U (σ k) t) v) atTop (𝓝 (b (u t) (u t) v)) :=
      (hu t ht).2 ℓ
    have h2 : Tendsto (fun k => b (U (σ k) t - u t) (U (σ k) t) v) atTop (𝓝 0) := by
      have h3 : Tendsto (fun k => C * (√‖i (U (σ k) t) - i (u t)‖ * √(2 * R)) * R * ‖v‖) atTop
          (𝓝 0) := by
        have h4 : Tendsto (fun k => √‖i (U (σ k) t) - i (u t)‖) atTop (𝓝 0) := by
          have := ((tendsto_iff_norm_sub_tendsto_zero.1 (hiu t ht)).sqrt)
          simpa using this
        have := (((h4.mul_const √(2 * R)).const_mul C).mul_const R).mul_const ‖v‖
        simpa using this
      refine squeeze_zero_norm (fun k => ?_) h3
      have h5 : ‖g (U (σ k) t - u t)‖ ≤ 2 * R := by
        calc _ ≤ ‖U (σ k) t - u t‖ := hgn _
          _ ≤ ‖U (σ k) t‖ + ‖u t‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith [hR (σ k) t ht, (hu t ht).1]
      calc _ ≤ _ := B2 (U (σ k) t - u t) (U (σ k) t) v
        _ ≤ C * (√‖i (U (σ k) t) - i (u t)‖ * √(2 * R)) * R * ‖v‖ := by
          rw [map_sub]
          gcongr
          · exact (hgn _).trans (hR _ t ht)
          · exact hgn v
    have h6 := h2.add h1
    rw [zero_add] at h6
    refine h6.congr fun k => ?_
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply]; ring
  have hglim : ∀ z : G, ∀ t ∈ Icc 0 T, Tendsto (fun k => ⟪g (U (σ k) t), z⟫) atTop
      (𝓝 ⟪g (u t), z⟫) := by
    intro z t ht
    have := (hu t ht).2 ((innerSL ℝ z).comp g)
    simpa [real_inner_comm] using this
  have heqW : ∀ v ∈ Submodule.span ℝ (range w), ∀ t ∈ Icc 0 T, ⟪i (u t), i v⟫ +
      ∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v) = ⟪i u₀, i v⟫ := by
    intro v hv t ht
    obtain ⟨m, hm⟩ := mem_gal hv
    have hsub : ∀ s ∈ Ι 0 t, s ∈ Icc 0 T := fun s hs => by
      rw [uIoc_of_le ht.1] at hs; exact ⟨hs.1.le, hs.2.trans ht.2⟩
    have hev : ∀ᶠ k in atTop, v ∈ Submodule.span ℝ (w '' {j | j < σ k}) :=
      (eventually_ge_atTop m).mono fun k hk => hm _ (hk.trans (hσ.id_le k))
    have h1 : Tendsto (fun k => ∫ s in (0 : ℝ)..t,
        (ν * ⟪g (U (σ k) s), g v⟫ + b (U (σ k) s) (U (σ k) s) v)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (ν * R + C * R * R) * ‖v‖) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun k => ?_
        have : ContinuousOn (fun s => ν * ⟪g (U (σ k) s), g v⟫ + b (U (σ k) s) (U (σ k) s) v)
            (Ι 0 t) := (hFc v).comp_continuousOn ((hG (σ k)).contU.mono hsub)
        exact this.aestronglyMeasurable measurableSet_uIoc
      · exact Eventually.of_forall fun k => Eventually.of_forall fun s hs =>
          hbdF v _ (hR _ s (hsub s hs))
      · exact Eventually.of_forall fun s hs =>
          ((hglim (g v) s (hsub s hs)).const_mul ν).add (hblim v s (hsub s hs))
    have h2 := ((hiu t ht).inner (tendsto_const_nhds (x := i v)) (𝕜 := ℝ)).add h1
    have h3 : Tendsto (fun k => ⟪i (U (σ k) 0), i v⟫) atTop (𝓝 ⟪i u₀, i v⟫) := by
      have := (hiu 0 h0T).inner (tendsto_const_nhds (x := i v)) (𝕜 := ℝ)
      rwa [hu0] at this
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [hev] with k hk
    exact (((hG (σ k)).weak hk).2 t ht).symm
  refine ⟨T, hT, U, U', U'', fun m => ⟨hG m, hU0 m⟩, R, hR, σ, hσ, u, hu0, hunif,
    fun t ht => (hu t ht).1, hmeas, hcont, hInt, ?_, ?_⟩
  · intro v t ht
    let Λ : V →ₗ[ℝ] ℝ :=
      { toFun := fun v => ⟪i (u t), i v⟫ +
          (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)) - ⟪i u₀, i v⟫
        map_add' := fun v z => by
          have h1 : ∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g (v + z)⟫ + b (u s) (u s) (v + z)) =
              (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)) +
              ∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g z⟫ + b (u s) (u s) z) := by
            rw [← intervalIntegral.integral_add (hII v t ht) (hII z t ht)]
            refine intervalIntegral.integral_congr fun s _ => ?_
            simp only [map_add, inner_add_right]; ring
          rw [h1]; simp only [map_add, inner_add_right]; ring
        map_smul' := fun c v => by
          have h1 : ∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g (c • v)⟫ + b (u s) (u s) (c • v)) =
              c * (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ => ?_
            simp only [map_smul, inner_smul_right, smul_eq_mul]; ring
          rw [h1]; simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
    have hΛ : ∀ v, ‖Λ v‖ ≤ (R + (ν * R + C * R * R) * T + ‖u₀‖) * ‖v‖ := by
      intro v
      have h1 : |⟪i (u t), i v⟫| ≤ R * ‖v‖ := by
        calc _ ≤ ‖i (u t)‖ * ‖i v‖ := abs_real_inner_le_norm _ _
          _ ≤ R * ‖v‖ := by gcongr <;> [exact (hin _).trans (hu t ht).1; exact hin v]
      have h2 : |⟪i u₀, i v⟫| ≤ ‖u₀‖ * ‖v‖ := by
        calc _ ≤ ‖i u₀‖ * ‖i v‖ := abs_real_inner_le_norm _ _
          _ ≤ _ := by gcongr <;> [exact hin _; exact hin v]
      have h3 : ‖∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)‖ ≤
          (ν * R + C * R * R) * ‖v‖ * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [uIoc_of_le ht.1] at hs
        exact hbdF v _ (hu s ⟨hs.1.le, hs.2.trans ht.2⟩).1
      have h4 : (ν * R + C * R * R) * ‖v‖ * |t - 0| ≤ (ν * R + C * R * R) * ‖v‖ * T := by
        gcongr; rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      change |⟪i (u t), i v⟫ +
          (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)) - ⟪i u₀, i v⟫| ≤ _
      rw [Real.norm_eq_abs] at h3
      calc _ ≤ |⟪i (u t), i v⟫ +
          (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v))| + |⟪i u₀, i v⟫| :=
            abs_sub _ _
        _ ≤ |⟪i (u t), i v⟫| + |∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)|
            + |⟪i u₀, i v⟫| := by gcongr; exact abs_add_le _ _
        _ ≤ R * ‖v‖ + (ν * R + C * R * R) * ‖v‖ * T + ‖u₀‖ * ‖v‖ := by linarith
        _ = _ := by ring
    let Λc := Λ.mkContinuous _ hΛ
    have h1 : (Λc : V → ℝ) = fun _ => 0 := by
      refine Continuous.ext_on hdense Λc.continuous continuous_const fun z hz => ?_
      change ⟪i (u t), i z⟫ +
          (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g z⟫ + b (u s) (u s) z)) - ⟪i u₀, i z⟫ = 0
      rw [heqW z hz t ht, sub_self]
    have h2 : ⟪i (u t), i v⟫ +
          (∫ s in (0 : ℝ)..t, (ν * ⟪g (u s), g v⟫ + b (u s) (u s) v)) - ⟪i u₀, i v⟫ = 0 :=
      congrFun h1 v
    linarith
  · intro s hs t ht
    have hsT : ∀ r ∈ Ι s t, r ∈ Icc 0 T := fun r hr => by
      rw [uIoc_of_le ht.1] at hr; exact ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs.1 ht.2
    have hmst : AEStronglyMeasurable u (volume.restrict (Ι s t)) := by
      rw [uIoc_of_le ht.1]; exact hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmk : ∀ k, AEStronglyMeasurable (U (σ k)) (volume.restrict (Ι s t)) := fun k =>
      ((hG (σ k)).contU.mono hsT).aestronglyMeasurable measurableSet_uIoc
    have hgi : ∀ x y : V, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖⟪g x, g y⟫‖ ≤ R * R := fun x y hx hy => by
      calc _ ≤ ‖g x‖ * ‖g y‖ := norm_inner_le_norm _ _
        _ ≤ _ := by gcongr <;> [exact (hgn _).trans hx; exact (hgn _).trans hy]
    have hint : ∀ f h : ℝ → V, AEStronglyMeasurable f (volume.restrict (Ι s t)) →
        AEStronglyMeasurable h (volume.restrict (Ι s t)) → (∀ r ∈ Ι s t, ‖f r‖ ≤ R) →
        (∀ r ∈ Ι s t, ‖h r‖ ≤ R) →
        IntervalIntegrable (fun r => ⟪g (f r), g (h r)⟫) volume s t := by
      intro f h hf hh hfb hhb
      rw [intervalIntegrable_iff]
      have : IsFiniteMeasure (volume.restrict (Ι s t)) := by
        rw [uIoc_of_le ht.1]; infer_instance
      refine Integrable.of_bound ((g.continuous.comp_aestronglyMeasurable hf).inner
          (g.continuous.comp_aestronglyMeasurable hh)) (R * R) ?_
      exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun r hr =>
        hgi _ _ (hfb r hr) (hhb r hr))
    have hub : ∀ r ∈ Ι s t, ‖u r‖ ≤ R := fun r hr => (hu r (hsT r hr)).1
    have hUb : ∀ k, ∀ r ∈ Ι s t, ‖U (σ k) r‖ ≤ R := fun k r hr => hR _ r (hsT r hr)
    have hJ : Tendsto (fun k => ∫ r in s..t, ⟪g (U (σ k) r), g (u r)⟫) atTop
        (𝓝 (∫ r in s..t, ⟪g (u r), g (u r)⟫)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => R * R) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun k => (g.continuous.comp_aestronglyMeasurable (hmk k)).inner
          (g.continuous.comp_aestronglyMeasurable hmst)
      · exact Eventually.of_forall fun k => Eventually.of_forall fun r hr =>
          hgi _ _ (hUb k r hr) (hub r hr)
      · exact Eventually.of_forall fun r hr => hglim _ r (hsT r hr)
    have hineq : ∀ k, ‖i (U (σ k) t)‖ ^ 2 / 2 + ν * (2 * (∫ r in s..t, ⟪g (U (σ k) r), g (u r)⟫) -
        ∫ r in s..t, ⟪g (u r), g (u r)⟫) ≤ ‖i (U (σ k) s)‖ ^ 2 / 2 := by
      intro k
      have h1 := (hG (σ k)).energy b0 hs.1 ht.1 ht.2
      have h2 : 2 * (∫ r in s..t, ⟪g (U (σ k) r), g (u r)⟫) - ∫ r in s..t, ⟪g (u r), g (u r)⟫ ≤
          ∫ r in s..t, ‖g (U (σ k) r)‖ ^ 2 := by
        have i1 := hint _ _ (hmk k) hmst (hUb k) hub
        have i2 := hint _ _ hmst hmst hub hub
        have i3 := hint _ _ (hmk k) (hmk k) (hUb k) (hUb k)
        simp only [real_inner_self_eq_norm_sq] at i3
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (i1.const_mul 2) i2]
        refine intervalIntegral.integral_mono_on ht.1 ((i1.const_mul 2).sub i2) i3 fun r _ => ?_
        have h3 := norm_sub_sq_real (g (U (σ k) r)) (g (u r))
        rw [real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖g (U (σ k) r) - g (u r)‖]
      rw [← h1]
      gcongr
    have l1 := (((hiu t ⟨hs.1.trans ht.1, ht.2⟩).norm.pow 2).div_const 2).add
      (((hJ.const_mul 2).sub_const (∫ r in s..t, ⟪g (u r), g (u r)⟫)).const_mul ν)
    have l2 := ((hiu s hs).norm.pow 2).div_const 2
    have h3 := le_of_tendsto_of_tendsto' l1 l2 hineq
    simp only [← real_inner_self_eq_norm_sq (g _)]
    linarith

end
end NSGal
open MeasureTheory Filter Topology Set OMA.S_mo_419733
open scoped ContDiff RealInnerProductSpace NNReal ENNReal

namespace NSGal
variable {Ω : Set E}

theorem grad_apply (φ : E → E) (x : E) (i : Fin 3) :
    grad φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := rfl

theorem test_zero (Ω : Set E) : IsTest Ω (0 : E → E) where
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  supp := by simp
  div_free := fun x => by simp

theorem _root_.OMA.S_mo_419733.IsTest.diff {φ : E → E} (h : IsTest Ω φ) : Differentiable ℝ φ :=
  h.smooth.differentiable (by simp)

theorem test_add {φ ψ : E → E} (h : IsTest Ω φ) (h' : IsTest Ω ψ) : IsTest Ω (φ + ψ) where
  smooth := h.smooth.add h'.smooth
  compact := h.compact.add h'.compact
  supp := (tsupport_add φ ψ).trans (union_subset h.supp h'.supp)
  div_free := fun x => by
    have := h.div_free x
    have := h'.div_free x
    rw [fderiv_add (h.diff x) (h'.diff x)]
    simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
    linarith

theorem test_smul {φ : E → E} (c : ℝ) (h : IsTest Ω φ) : IsTest Ω (c • φ) where
  smooth := h.smooth.const_smul c
  compact := h.compact.smul_left (f := fun _ => c)
  supp := (closure_mono (Function.support_const_smul_subset c φ)).trans h.supp
  div_free := fun x => by
    rw [fderiv_const_smul (h.diff x)]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [h.div_free x, mul_zero]

theorem grad_add {φ ψ : E → E} (h : Differentiable ℝ φ) (h' : Differentiable ℝ ψ) :
    grad (φ + ψ) = grad φ + grad ψ := by
  funext x
  ext i : 1
  simp [grad, fderiv_add (h x) (h' x)]

theorem grad_smul {φ : E → E} (c : ℝ) (h : Differentiable ℝ φ) :
    grad (c • φ) = c • grad φ := by
  funext x
  ext i : 1
  simp [grad, fderiv_const_smul (h x)]

theorem grad_zero : grad (0 : E → E) = 0 := by
  funext x
  ext i : 1
  simp [grad]

/-- `x` is represented by the test field `φ`. -/
def Rep (x : V Ω) (φ : E → E) : Prop :=
  IsTest Ω φ ∧ vel x =ᵐ[volume.restrict Ω] φ ∧ nabla x =ᵐ[volume.restrict Ω] grad φ

theorem approx (v : V Ω) : ∃ (φ : ℕ → E → E) (x : ℕ → V Ω),
    (∀ n, Rep (x n) (φ n)) ∧ Tendsto x atTop (𝓝 v) := by
  let D : Submodule ℝ (Pairs Ω) :=
    { carrier := {x : Pairs Ω | ∃ φ : E → E, IsTest Ω φ ∧
        x.fst =ᵐ[volume.restrict Ω] φ ∧ x.snd =ᵐ[volume.restrict Ω] grad φ}
      zero_mem' := ⟨0, test_zero Ω, Lp.coeFn_zero _ _ _, by
        rw [grad_zero]; exact Lp.coeFn_zero _ _ _⟩
      add_mem' := by
        rintro x y ⟨φ, h1, h2, h3⟩ ⟨ψ, h1', h2', h3'⟩
        refine ⟨φ + ψ, test_add h1 h1', ?_, ?_⟩
        · exact (Lp.coeFn_add x.fst y.fst).trans (h2.add h2')
        · rw [grad_add h1.diff h1'.diff]
          exact (Lp.coeFn_add x.snd y.snd).trans (h3.add h3')
      smul_mem' := by
        rintro c x ⟨φ, h1, h2, h3⟩
        refine ⟨c • φ, test_smul c h1, ?_, ?_⟩
        · exact (Lp.coeFn_smul c x.fst).trans (h2.const_smul c)
        · rw [grad_smul c h1.diff]
          exact (Lp.coeFn_smul c x.snd).trans (h3.const_smul c) }
  have hV : V Ω = D.topologicalClosure := by
    have : Submodule.span ℝ (D : Set (Pairs Ω)) = D := Submodule.span_eq D
    exact congrArg Submodule.topologicalClosure this
  have hmV : ∀ z : Pairs Ω, z ∈ V Ω ↔ z ∈ closure (D : Set (Pairs Ω)) := fun z => by
    rw [hV]; exact Iff.rfl
  have hv : (v : Pairs Ω) ∈ closure (D : Set (Pairs Ω)) := (hmV _).1 v.2
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  have hmem : ∀ n, x n ∈ V Ω := fun n => (hmV _).2 (subset_closure (hx n))
  choose φ hφ using hx
  exact ⟨φ, fun n => ⟨x n, hmem n⟩, fun n => hφ n, tendsto_subtype_rng.2 hlim⟩

theorem rep_induction {P : V Ω → Prop} (hP : IsClosed {v | P v})
    (h : ∀ x φ, Rep x φ → P x) (v : V Ω) : P v := by
  obtain ⟨φ, x, hx, hlim⟩ := approx v
  exact hP.mem_of_tendsto hlim (Eventually.of_forall fun n => h _ _ (hx n))

/-- Velocity as a continuous linear map. -/
noncomputable def velL (Ω : Set E) : V Ω →L[ℝ] Lp E 2 (volume.restrict Ω) :=
  (WithLp.fstL 2 ℝ _ _).comp (V Ω).subtypeL

/-- Gradient as a continuous linear map. -/
noncomputable def nablaL (Ω : Set E) : V Ω →L[ℝ] Lp Grad 2 (volume.restrict Ω) :=
  (WithLp.sndL 2 ℝ _ _).comp (V Ω).subtypeL

theorem velL_apply (v : V Ω) : velL Ω v = vel v := rfl
theorem nablaL_apply (v : V Ω) : nablaL Ω v = nabla v := rfl

theorem norm_sq_V (v : V Ω) : ‖v‖ ^ 2 = ‖velL Ω v‖ ^ 2 + ‖nablaL Ω v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (v : Pairs Ω)

theorem fderiv_le_grad (φ : E → E) (x : E) : ‖fderiv ℝ φ x‖ ≤ 3 * ‖grad φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hy : y = ∑ i, y i • (EuclideanSpace.single i 1 : E) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : fderiv ℝ φ x y = ∑ i, y i • grad φ x i := by
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, grad_apply]
  rw [h1]
  calc _ ≤ ∑ i, ‖y i • grad φ x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖y‖ * ‖grad φ x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      gcongr
      · exact PiLp.norm_apply_le y i
      · exact PiLp.norm_apply_le (grad φ x) i
    _ = 3 * ‖grad φ x‖ * ‖y‖ := by simp; ring

theorem grad_support {φ : E → E} (h : IsTest Ω φ) : Function.support (grad φ) ⊆ Ω := by
  refine Subset.trans ?_ h.supp
  refine Subset.trans ?_ (support_fderiv_subset ℝ)
  intro x hx hx'
  refine hx ?_
  ext i : 1
  have hx' : fderiv ℝ φ x = 0 := hx'
  simp [grad, hx']

theorem grad_cont {φ : E → E} (h : IsTest Ω φ) : Continuous (grad φ) := by
  have h1 : Continuous (fderiv ℝ φ) := h.smooth.continuous_fderiv (by simp)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact h1.clm_apply continuous_const

theorem rep_grad_vol {x : V Ω} {φ : E → E} (h : Rep x φ) :
    eLpNorm (grad φ) 2 volume = ‖nabla x‖ₑ := by
  rw [Lp.enorm_def, eLpNorm_congr_ae h.2.2, eLpNorm_restrict_eq_of_support_subset (grad_support h.1)]

theorem rep_fderiv_vol {x : V Ω} {φ : E → E} (h : Rep x φ) :
    eLpNorm (fderiv ℝ φ) 2 volume ≤ 3 * ‖nabla x‖ₑ := by
  rw [← rep_grad_vol h]
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := (volume : Measure E))
    (Eventually.of_forall (fderiv_le_grad φ)) 2
  simpa using this

theorem gns : ∃ S : ℝ≥0, ∀ (Ω : Set E) (v : V Ω),
    eLpNorm (vel v) 6 (volume.restrict Ω) ≤ S * ‖nabla v‖ₑ := by
  let C0 : ℝ≥0 := SNormLESNormFDerivOfEqConst E (volume : Measure E) (2 : ℝ≥0)
  refine ⟨C0 * 3, fun Ω v => ?_⟩
  have hrep : ∀ (x : V Ω) φ, Rep x φ →
      eLpNorm (vel x) 6 (volume.restrict Ω) ≤ (C0 * 3 : ℝ≥0) * ‖nabla x‖ₑ := by
    intro x φ h
    have h1 : eLpNorm φ (6 : ℝ≥0) volume ≤ C0 * eLpNorm (fderiv ℝ φ) (2 : ℝ≥0) volume :=
      eLpNorm_le_eLpNorm_fderiv_of_eq (F := E) (volume : Measure E) (h.1.smooth.of_le (by simp))
        h.1.compact (by norm_num) (by simp) (by simp; norm_num)
    calc eLpNorm (vel x) 6 (volume.restrict Ω) = eLpNorm φ 6 (volume.restrict Ω) :=
          eLpNorm_congr_ae h.2.1
      _ ≤ eLpNorm φ 6 volume := eLpNorm_restrict_le _ _ _ _
      _ ≤ C0 * eLpNorm (fderiv ℝ φ) 2 volume := by exact_mod_cast h1
      _ ≤ C0 * (3 * ‖nabla x‖ₑ) := by gcongr; exact rep_fderiv_vol h
      _ = _ := by push_cast; ring
  obtain ⟨φ, x, hx, hlim⟩ := approx v
  have h1 : Tendsto (fun n => vel (x n)) atTop (𝓝 (vel v)) :=
    ((velL Ω).continuous.tendsto v).comp hlim
  have h2 : Tendsto (fun n => nabla (x n)) atTop (𝓝 (nabla v)) :=
    ((nablaL Ω).continuous.tendsto v).comp hlim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h3 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6)
    (fun n => Lp.aestronglyMeasurable (vel (x (ns n)))) _ hae
  have h4 : Tendsto (fun n => ((C0 * 3 : ℝ≥0) : ℝ≥0∞) * ‖nabla (x (ns n))‖ₑ) atTop
      (𝓝 ((C0 * 3 : ℝ≥0) * ‖nabla v‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((h2.comp hns.tendsto_atTop).enorm) (Or.inr ENNReal.coe_ne_top)
  refine h3.trans ?_
  rw [← h4.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => hrep _ _ (hx _))

theorem holder4 {μ : Measure E} {f h : E → E} {G : E → Grad} (hf : AEStronglyMeasurable f μ)
    (hG : AEStronglyMeasurable G μ) (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖G x‖ₑ * ‖h x‖ₑ ∂μ ≤ eLpNorm f 6 μ * eLpNorm G 2 μ *
      (eLpNorm h 2 μ ^ (1 / 2 : ℝ) * eLpNorm h 6 μ ^ (1 / 2 : ℝ)) := by
  have key := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 4))
    (f := ![fun x => ‖f x‖ₑ ^ (6 : ℝ), fun x => ‖G x‖ₑ ^ (2 : ℝ), fun x => ‖h x‖ₑ ^ (2 : ℝ),
      fun x => ‖h x‖ₑ ^ (6 : ℝ)]) (p := ![1 / 6, 1 / 2, 1 / 4, 1 / 12])
    (by
      intro i _
      fin_cases i
      · exact hf.enorm.pow_const _
      · exact hG.enorm.pow_const _
      · exact hh.enorm.pow_const _
      · exact hh.enorm.pow_const _)
    (by simp [Fin.sum_univ_four]; norm_num)
    (by intro i _; fin_cases i <;> simp)
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  have e6 : ∀ {F : Type} [NormedAddCommGroup F] (f : E → F),
      eLpNorm f 6 μ = (∫⁻ x, ‖f x‖ₑ ^ (6 : ℝ) ∂μ) ^ (1 / 6 : ℝ) := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; norm_num
  have e2 : ∀ {F : Type} [NormedAddCommGroup F] (f : E → F),
      eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; norm_num
  rw [e6, e2, e2, e6, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num at key ⊢
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul,
    ← ENNReal.rpow_natCast_mul, mul_assoc (_ * _), ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

end NSGal

namespace NSGal
variable {Ω : Set E}

theorem conv_meas (u v w : V Ω) :
    AEStronglyMeasurable (convIntegrand u v w) (volume.restrict Ω) := by
  have hu := Lp.aestronglyMeasurable (vel u)
  have hv := Lp.aestronglyMeasurable (nabla v)
  have hw := Lp.aestronglyMeasurable (vel w)
  have h1 : Continuous fun p : E × Grad × E => ∑ i, p.1 i * ⟪p.2.1 i, p.2.2⟫ := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul (by fun_prop) (Continuous.inner ?_ (by fun_prop))
    exact (PiLp.continuous_apply 2 _ i).comp (continuous_fst.comp continuous_snd)
  exact h1.comp_aestronglyMeasurable (hu.prodMk (hv.prodMk hw))

theorem conv_pt (a : E) (G : Grad) (c : E) :
    ‖∑ i, a i * ⟪G i, c⟫‖ ≤ 3 * (‖a‖ * ‖G‖ * ‖c‖) := by
  calc _ ≤ ∑ i, ‖a i * ⟪G i, c⟫‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖a‖ * ‖G‖ * ‖c‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      have h1 := PiLp.norm_apply_le a i
      have h2 := PiLp.norm_apply_le G i
      have h3 : ‖⟪G i, c⟫‖ ≤ ‖G‖ * ‖c‖ := (norm_inner_le_norm _ _).trans (by gcongr)
      calc _ ≤ ‖a‖ * (‖G‖ * ‖c‖) := by gcongr
        _ = _ := by ring
    _ = _ := by simp

theorem conv_enorm (u v w : V Ω) (x : E) : ‖convIntegrand u v w x‖ₑ ≤
    3 * (‖vel u x‖ₑ * ‖nabla v x‖ₑ * ‖vel w x‖ₑ) := by
  have h := conv_pt (vel u x) (nabla v x) (vel w x)
  have h2 := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)] at h2
  simp only [ofReal_norm, ENNReal.ofReal_ofNat] at h2
  exact h2

/-- The two trilinear estimates. -/
theorem conv_lint {S : ℝ≥0} (hS : ∀ v : V Ω,
    eLpNorm (vel v) 6 (volume.restrict Ω) ≤ S * ‖nabla v‖ₑ) (u v w : V Ω) :
    ∫⁻ x in Ω, ‖convIntegrand u v w x‖ₑ ≤
      ENNReal.ofReal ((3 * S * √S) * ‖nabla u‖ * ‖nabla v‖ * (√‖vel w‖ * √‖nabla w‖)) ∧
    ∫⁻ x in Ω, ‖convIntegrand u v w x‖ₑ ≤
      ENNReal.ofReal ((3 * S * √S) * (√‖vel u‖ * √‖nabla u‖) * ‖nabla v‖ * ‖nabla w‖) := by
  have hS0 : (0 : ℝ) ≤ S := S.coe_nonneg
  have h0 : ∫⁻ x in Ω, ‖convIntegrand u v w x‖ₑ ≤
      3 * ∫⁻ x in Ω, ‖vel u x‖ₑ * ‖nabla v x‖ₑ * ‖vel w x‖ₑ := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono fun x => conv_enorm u v w x
  have hu := Lp.aestronglyMeasurable (vel u)
  have hv := Lp.aestronglyMeasurable (nabla v)
  have hw := Lp.aestronglyMeasurable (vel w)
  have e2 : ∀ z : V Ω, eLpNorm (vel z) 2 (volume.restrict Ω) = ENNReal.ofReal ‖vel z‖ :=
    fun z => by rw [ofReal_norm, Lp.enorm_def]
  have e2' : ∀ z : V Ω, eLpNorm (nabla z) 2 (volume.restrict Ω) = ENNReal.ofReal ‖nabla z‖ :=
    fun z => by rw [ofReal_norm, Lp.enorm_def]
  have e6 : ∀ z : V Ω, eLpNorm (vel z) 6 (volume.restrict Ω) ≤ ENNReal.ofReal (S * ‖nabla z‖) :=
    fun z => by
      rw [ENNReal.ofReal_mul hS0, ofReal_norm, ENNReal.ofReal_coe_nnreal]; exact hS z
  have half : ∀ {a : ℝ}, 0 ≤ a → ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal √a := fun ha => by
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.sqrt_eq_rpow]
  have trilin : ∀ (a c : V Ω), ∫⁻ x in Ω, ‖vel a x‖ₑ * ‖nabla v x‖ₑ * ‖vel c x‖ₑ ≤
      ENNReal.ofReal ((S * ‖nabla a‖) * ‖nabla v‖ * (√‖vel c‖ * √(S * ‖nabla c‖))) := by
    intro a c
    refine (holder4 (Lp.aestronglyMeasurable (vel a)) hv (Lp.aestronglyMeasurable (vel c))).trans ?_
    have hr : ENNReal.ofReal ((S * ‖nabla a‖) * ‖nabla v‖ * (√‖vel c‖ * √(S * ‖nabla c‖))) =
        ENNReal.ofReal (S * ‖nabla a‖) * ENNReal.ofReal ‖nabla v‖ *
          (ENNReal.ofReal ‖vel c‖ ^ (1 / 2 : ℝ) * ENNReal.ofReal (S * ‖nabla c‖) ^ (1 / 2 : ℝ)) := by
      rw [half (norm_nonneg _), half (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [hr, e2, e2']
    gcongr
    · exact e6 a
    · exact e6 c
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  constructor
  · refine h0.trans ((mul_le_mul_right (trilin u w) 3).trans (le_of_eq ?_))
    rw [h3, ← ENNReal.ofReal_mul (by norm_num), Real.sqrt_mul hS0]
    congr 1; ring
  · refine h0.trans ?_
    have : ∫⁻ x in Ω, ‖vel u x‖ₑ * ‖nabla v x‖ₑ * ‖vel w x‖ₑ =
        ∫⁻ x in Ω, ‖vel w x‖ₑ * ‖nabla v x‖ₑ * ‖vel u x‖ₑ :=
      lintegral_congr fun x => by ring
    rw [this]
    refine (mul_le_mul_right (trilin w u) 3).trans (le_of_eq ?_)
    rw [h3, ← ENNReal.ofReal_mul (by norm_num), Real.sqrt_mul hS0]
    congr 1; ring

theorem conv_integrable (u v w : V Ω) : IntegrableOn (convIntegrand u v w) Ω := by
  obtain ⟨S, hS⟩ := gns
  exact ⟨conv_meas u v w, ((conv_lint (hS Ω) u v w).1).trans_lt ENNReal.ofReal_lt_top⟩

theorem conv_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set E) (u v w : V Ω),
    |conv u v w| ≤ C * ‖nabla u‖ * ‖nabla v‖ * (√‖vel w‖ * √‖nabla w‖) ∧
    |conv u v w| ≤ C * (√‖vel u‖ * √‖nabla u‖) * ‖nabla v‖ * ‖nabla w‖ := by
  obtain ⟨S, hS⟩ := gns
  have hS0 : (0 : ℝ) ≤ S := S.2
  refine ⟨3 * S * √S, by positivity, fun Ω u v w => ?_⟩
  have h := conv_lint (hS Ω) u v w
  have h1 : ENNReal.ofReal |conv u v w| ≤ ∫⁻ x in Ω, ‖convIntegrand u v w x‖ₑ := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    exact enorm_integral_le_lintegral_enorm _
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h.1),
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h.2)⟩

theorem conv_congr {u v w u' v' w' : V Ω} {c d : ℝ} {p q r p' q' r' : V Ω}
    (h : ∀ᵐ x ∂volume.restrict Ω, convIntegrand u v w x =
      c * convIntegrand p q r x + d * convIntegrand p' q' r' x)
    (_ : u' = u') (_ : v' = v') (_ : w' = w') :
    conv u v w = c * conv p q r + d * conv p' q' r' := by
  unfold conv
  rw [integral_congr_ae h, integral_add ((conv_integrable p q r).const_mul c)
    ((conv_integrable p' q' r').const_mul d), integral_const_mul, integral_const_mul]

theorem vel_comb (c d : ℝ) (u v : V Ω) : ∀ᵐ x ∂volume.restrict Ω,
    vel (c • u + d • v) x = c • vel u x + d • vel v x := by
  have h : vel (c • u + d • v) = c • vel u + d • vel v := rfl
  rw [h]
  filter_upwards [Lp.coeFn_add (c • vel u) (d • vel v), Lp.coeFn_smul c (vel u),
    Lp.coeFn_smul d (vel v)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl

theorem nabla_comb (c d : ℝ) (u v : V Ω) : ∀ᵐ x ∂volume.restrict Ω,
    nabla (c • u + d • v) x = c • nabla u x + d • nabla v x := by
  have h : nabla (c • u + d • v) = c • nabla u + d • nabla v := rfl
  rw [h]
  filter_upwards [Lp.coeFn_add (c • nabla u) (d • nabla v), Lp.coeFn_smul c (nabla u),
    Lp.coeFn_smul d (nabla v)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl

theorem conv_comb1 (c d : ℝ) (u u' v w : V Ω) :
    conv (c • u + d • u') v w = c * conv u v w + d * conv u' v w := by
  refine conv_congr ?_ (rfl : u = u) (rfl : u = u) (rfl : u = u)
  filter_upwards [vel_comb c d u u'] with x hx
  simp only [convIntegrand, hx, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem conv_comb2 (c d : ℝ) (u v v' w : V Ω) :
    conv u (c • v + d • v') w = c * conv u v w + d * conv u v' w := by
  refine conv_congr ?_ (rfl : u = u) (rfl : u = u) (rfl : u = u)
  filter_upwards [nabla_comb c d v v'] with x hx
  simp only [convIntegrand, hx, PiLp.add_apply, PiLp.smul_apply, inner_add_left,
    real_inner_smul_left, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem conv_comb3 (c d : ℝ) (u v w w' : V Ω) :
    conv u v (c • w + d • w') = c * conv u v w + d * conv u v w' := by
  refine conv_congr ?_ (rfl : u = u) (rfl : u = u) (rfl : u = u)
  filter_upwards [vel_comb c d w w'] with x hx
  simp only [convIntegrand, hx, inner_add_right, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem of_comb {F : V Ω → ℝ}
    (h : ∀ (c d : ℝ) (x y : V Ω), F (c • x + d • y) = c * F x + d * F y) :
    (∀ x y, F (x + y) = F x + F y) ∧ ∀ (c : ℝ) x, F (c • x) = c * F x :=
  ⟨fun x y => by simpa using h 1 1 x y, fun c x => by simpa using h c 0 x 0⟩

/-- The convection form as a trilinear map. -/
noncomputable def convL (Ω : Set E) : V Ω →ₗ[ℝ] V Ω →ₗ[ℝ] V Ω →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v =>
      { toFun := fun w => conv u v w
        map_add' := (of_comb (F := fun w => conv u v w) fun c d x y => conv_comb3 c d u v x y).1
        map_smul' := (of_comb (F := fun w => conv u v w) fun c d x y => conv_comb3 c d u v x y).2 })
    (fun u u' v => LinearMap.ext fun w =>
      (of_comb (F := fun u => conv u v w) fun c d x y => conv_comb1 c d x y v w).1 u u')
    (fun c u v => LinearMap.ext fun w =>
      (of_comb (F := fun u => conv u v w) fun c d x y => conv_comb1 c d x y v w).2 c u)
    (fun u v v' => LinearMap.ext fun w =>
      (of_comb (F := fun v => conv u v w) fun c d x y => conv_comb2 c d u x y w).1 v v')
    (fun c u v => LinearMap.ext fun w =>
      (of_comb (F := fun v => conv u v w) fun c d x y => conv_comb2 c d u x y w).2 c v)

theorem convL_apply (u v w : V Ω) : convL Ω u v w = conv u v w := rfl

theorem conv_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set E) (u v w : V Ω),
    |conv u v w| ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, h⟩ := conv_bounds
  refine ⟨C, hC, fun Ω u v w => (h Ω u v w).1.trans ?_⟩
  have hin : ∀ v : V Ω, ‖vel v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [norm_sq_V v]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have hgn : ∀ v : V Ω, ‖nabla v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [norm_sq_V v]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  have h1 : √‖vel w‖ * √‖nabla w‖ ≤ ‖w‖ := by
    calc _ ≤ √‖w‖ * √‖w‖ := by gcongr <;> [exact hin w; exact hgn w]
      _ = ‖w‖ := Real.mul_self_sqrt (norm_nonneg _)
  gcongr <;> [exact hgn u; exact hgn v]

/-- Antisymmetry for test fields. -/
theorem conv_test {x y : V Ω} {φ ψ : E → E} (hx : Rep x φ) (hy : Rep y ψ) : conv x y y = 0 := by
  have hφc : Continuous φ := hx.1.smooth.continuous
  have hψc : Continuous ψ := hy.1.smooth.continuous
  let q : E → ℝ := fun z => ‖ψ z‖ ^ 2 * 2⁻¹
  have hq : ∀ z i, fderiv ℝ q z (EuclideanSpace.single i 1) = ⟪grad ψ z i, ψ z⟫ := by
    intro z i
    have h1 := ((hy.1.diff z).hasFDerivAt.norm_sq).mul_const (2⁻¹ : ℝ)
    have h2 : HasFDerivAt q _ z := h1
    rw [h2.fderiv, grad_apply, real_inner_comm]
    simp
  have hqs : ContDiff ℝ 1 q := ((hy.1.smooth.of_le (by simp)).norm_sq ℝ).mul contDiff_const
  let φi : Fin 3 → E → ℝ := fun i z => φ z i
  have hφi : ∀ i z v, fderiv ℝ (φi i) z v = (fderiv ℝ φ z v) i := by
    intro i z v
    have := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp z (hx.1.diff z).hasFDerivAt)
    have h2 : HasFDerivAt (φi i) _ z := this
    rw [h2.fderiv]; rfl
  have hφis : ∀ i, ContDiff ℝ 1 (φi i) := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp (hx.1.smooth.of_le (by simp))
  have hφic : ∀ i, HasCompactSupport (φi i) := fun i =>
    hx.1.compact.comp_left (g := fun v : E => v i) (by simp)
  have hdc : ∀ i, Continuous fun z => fderiv ℝ (φi i) z (EuclideanSpace.single i 1) := fun i =>
    ((hφis i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdq : ∀ i : Fin 3, Continuous fun z => fderiv ℝ q z (EuclideanSpace.single i 1) := fun i =>
    (hqs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcs : ∀ i, HasCompactSupport fun z => fderiv ℝ (φi i) z (EuclideanSpace.single i 1) :=
    fun i => (hφic i).fderiv_apply (𝕜 := ℝ) _
  have i1 : ∀ i, Integrable (fun z => fderiv ℝ (φi i) z (EuclideanSpace.single i 1) * q z) :=
    fun i => ((hdc i).mul hqs.continuous).integrable_of_hasCompactSupport (hdcs i).mul_right
  have i2 : ∀ i, Integrable (fun z => φi i z * fderiv ℝ q z (EuclideanSpace.single i 1)) :=
    fun i => ((hφis i).continuous.mul (hdq i)).integrable_of_hasCompactSupport (hφic i).mul_right
  have i3 : ∀ i, Integrable (fun z => φi i z * q z) :=
    fun i => ((hφis i).continuous.mul hqs.continuous).integrable_of_hasCompactSupport
      (hφic i).mul_right
  have h1 : conv x y y = ∫ z in Ω, ∑ i, φi i z * fderiv ℝ q z (EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [hx.2.1, hy.2.1, hy.2.2] with z h1 h2 h3
    simp only [convIntegrand, h1, h2, h3, hq, φi]
  have h2 : ∫ z in Ω, ∑ i, φi i z * fderiv ℝ q z (EuclideanSpace.single i 1) =
      ∫ z, ∑ i, φi i z * fderiv ℝ q z (EuclideanSpace.single i 1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : φ z = 0 := by
      by_contra h
      exact hz (hx.1.supp (subset_tsupport _ h))
    simp [φi, this]
  rw [h1, h2, integral_finsetSum _ fun i _ => i2 i]
  have h3 : ∀ i, ∫ z, φi i z * fderiv ℝ q z (EuclideanSpace.single i 1) =
      - ∫ z, fderiv ℝ (φi i) z (EuclideanSpace.single i 1) * q z := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 i) (i2 i) (i3 i)
      (fun z _ => ((hφis i).differentiable (by simp)) z)
      (fun z _ => (hqs.differentiable (by simp)) z)
  simp only [h3]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i1 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  simp only [hφi, ← Finset.sum_mul]
  rw [hx.1.div_free z]; simp

theorem conv_self (u v : V Ω) : conv u v v = 0 := by
  obtain ⟨C, hC, hb⟩ := conv_norm
  have h1 : ∀ (y : V Ω) ψ, Rep y ψ → ∀ u, conv u y y = 0 := by
    intro y ψ hy u
    let ℓ : V Ω →L[ℝ] ℝ := (((convL Ω).flip y).flip y).mkContinuous (C * ‖y‖ * ‖y‖) (fun x => by
      refine (hb Ω x y y).trans (le_of_eq ?_); ring)
    have hcl : IsClosed {u : V Ω | conv u y y = 0} := isClosed_eq ℓ.continuous continuous_const
    exact rep_induction hcl (fun x φ hx => conv_test hx hy) u
  let β : V Ω →L[ℝ] V Ω →L[ℝ] ℝ := (convL Ω u).mkContinuous₂ (C * ‖u‖) (fun x y => hb Ω u x y)
  have hβ : Continuous fun v => conv u v v := by
    have : Continuous fun v => β v v := by fun_prop
    exact this
  exact rep_induction (P := fun v => conv u v v = 0) (isClosed_eq hβ continuous_const)
    (fun y ψ hy => h1 y ψ hy u) v

end NSGal

namespace NSGal
variable {Ω : Set E}

theorem vel_inj (hΩ : IsOpen Ω) : Function.Injective (velL Ω) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv0 : vel v = 0 := hv
  have key : ∀ (η : E → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      ∀ i j : Fin 3, ∫ x in Ω, η x * nabla v x i j = 0 := by
    intro η hη hηc hηs i j
    let g0 : Grad := WithLp.toLp 2 (Pi.single i (EuclideanSpace.single j 1 : E))
    have hg0 : ∀ G : Grad, ⟪g0, G⟫ = G i j := by
      intro G
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [g0, EuclideanSpace.inner_single_left]
      · intro k _ hk
        simp [g0, hk]
      · simp
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
    have hdη : Continuous fun x => fderiv ℝ η x (EuclideanSpace.single i 1) :=
      (hη1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdηc : HasCompactSupport fun x => fderiv ℝ η x (EuclideanSpace.single i 1) :=
      hηc.fderiv_apply (𝕜 := ℝ) _
    have m1 : MemLp (fun x => η x • g0) 2 (volume.restrict Ω) :=
      (hη.continuous.smul continuous_const).memLp_of_hasCompactSupport hηc.smul_right
    have m2 : MemLp (fun x => fderiv ℝ η x (EuclideanSpace.single i 1) •
        (EuclideanSpace.single j 1 : E)) 2 (volume.restrict Ω) :=
      (hdη.smul continuous_const).memLp_of_hasCompactSupport hdηc.smul_right
    have i1 : ∀ z : V Ω, ⟪m1.toLp, nabla z⟫ = ∫ x in Ω, η x * nabla z x i j := fun z => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [m1.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_left, hg0]
    have i2 : ∀ z : V Ω, ⟪m2.toLp, vel z⟫ =
        ∫ x in Ω, fderiv ℝ η x (EuclideanSpace.single i 1) * vel z x j := fun z => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [m2.coeFn_toLp] with x hx
      rw [hx, real_inner_smul_left]
      simp [EuclideanSpace.inner_single_left]
    have hparts : ∀ z : V Ω, ⟪m1.toLp, nabla z⟫ + ⟪m2.toLp, vel z⟫ = 0 := by
      refine rep_induction (isClosed_eq ?_ continuous_const) ?_
      · exact (continuous_const.inner (nablaL Ω).continuous).add
          (continuous_const.inner (velL Ω).continuous)
      · intro x φ hx
        rw [i1, i2]
        let φj : E → ℝ := fun z => φ z j
        have hφj : ∀ z v, fderiv ℝ φj z v = (fderiv ℝ φ z v) j := by
          intro z v
          have := ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp z
            (hx.1.diff z).hasFDerivAt)
          have h2 : HasFDerivAt φj _ z := this
          rw [h2.fderiv]; rfl
        have hφs : ContDiff ℝ 1 φj :=
          (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.comp (hx.1.smooth.of_le (by simp))
        have hdφ : Continuous fun x => fderiv ℝ φj x (EuclideanSpace.single i 1) :=
          (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
        have h1 : ∫ z in Ω, η z * nabla x z i j =
            ∫ z, η z * fderiv ℝ φj z (EuclideanSpace.single i 1) := by
          refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) ?_)
          · refine integral_congr_ae ?_
            filter_upwards [hx.2.2] with z hz
            rw [hz, hφj]; rfl
          · intro z hz
            rw [image_eq_zero_of_notMem_tsupport fun h => hz (hηs h), zero_mul]
        have h2 : ∫ z in Ω, fderiv ℝ η z (EuclideanSpace.single i 1) * vel x z j =
            ∫ z, fderiv ℝ η z (EuclideanSpace.single i 1) * φj z := by
          refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) ?_)
          · refine integral_congr_ae ?_
            filter_upwards [hx.2.1] with z hz
            rw [hz]
          · intro z hz
            have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hx.1.supp h)
            simp [φj, this]
        rw [h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          ((hdη.mul hφs.continuous).integrable_of_hasCompactSupport hdηc.mul_right)
          ((hη.continuous.mul hdφ).integrable_of_hasCompactSupport hηc.mul_right)
          ((hη.continuous.mul hφs.continuous).integrable_of_hasCompactSupport hηc.mul_right)
          (fun z _ => (hη1.differentiable (by simp)) z)
          (fun z _ => (hφs.differentiable (by simp)) z)]
        ring
    have := hparts v
    rw [hv0, inner_zero_right, add_zero, i1] at this
    exact this
  have hz : ∀ i j : Fin 3, ∀ᵐ x ∂volume.restrict Ω, nabla v x i j = 0 := by
    intro i j
    have hm : MemLp (fun x => nabla v x i j) 2 (volume.restrict Ω) := by
      refine (Lp.memLp (nabla v)).mono ?_ (Eventually.of_forall fun x => ?_)
      · have : Continuous fun G : Grad => G i j :=
          (PiLp.continuous_apply 2 _ j).comp (PiLp.continuous_apply 2 _ i)
        exact this.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (nabla v))
      · exact (PiLp.norm_apply_le (nabla v x i) j).trans (PiLp.norm_apply_le (nabla v x) i)
    have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
      ((hm.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω)
      (fun η h1 h2 h3 => by simpa using key η h1 h2 h3 i j)
    filter_upwards [this, ae_restrict_mem hΩ.measurableSet] with x h1 h2
    exact h1 h2
  have hn0 : nabla v = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hz i j
    filter_upwards [this] with x hx
    ext i j
    simpa using hx i j
  have h1 := norm_sq_V v
  rw [velL_apply, nablaL_apply, hv0, hn0] at h1
  simpa using h1

theorem jensen_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc _ ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ a, f a ^ (2 : ℝ) ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ = _ := by simp

theorem sq_eLp {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    (f : α → F) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

theorem translate {φ : E → E} (hφ : ContDiff ℝ 1 φ) (k : E) :
    ∫⁻ x, ‖φ (x + k) - φ x‖ₑ ^ 2 ≤ ‖k‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hP : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) := ⟨by simp⟩
  have h1 : ∀ x, ‖φ (x + k) - φ x‖ₑ ^ 2 ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, (‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ) ^ 2 := by
    intro x
    have hcs : Continuous fun s : ℝ => fderiv ℝ φ (x + s • k) := hc.comp (by fun_prop)
    have h2 : ∫ s in (0 : ℝ)..1, fderiv ℝ φ (x + s • k) k = φ (x + k) - φ x := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (f := fun s : ℝ => φ (x + s • k)) (f' := fun s => fderiv ℝ φ (x + s • k) k)
        (fun s _ => by
          have hl : HasDerivAt (fun s : ℝ => x + s • k) k s := by
            simpa using ((hasDerivAt_id s).smul_const k).const_add x
          exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hl)
        ((hcs.clm_apply continuous_const).intervalIntegrable _ _)
      simpa using this
    have h3 : ‖φ (x + k) - φ x‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ := by
      rw [← h2, intervalIntegral.integral_of_le zero_le_one]
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun s => ContinuousLinearMap.le_opENorm _ _)
    calc _ ≤ (∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ) ^ 2 := by gcongr
      _ ≤ _ := jensen_sq (hcs.enorm.measurable.mul_const _).aemeasurable
  have hmeas : Measurable (Function.uncurry fun (x : E) (s : ℝ) =>
      (‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ) ^ 2) := by
    have : Continuous fun p : E × ℝ => fderiv ℝ φ (p.1 + p.2 • k) := hc.comp (by fun_prop)
    exact (this.enorm.measurable.mul_const _).pow_const 2
  calc _ ≤ ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, (‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ) ^ 2 :=
        lintegral_mono h1
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, (‖fderiv ℝ φ (x + s • k)‖ₑ * ‖k‖ₑ) ^ 2 :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ‖k‖ₑ ^ 2 * ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_add_right_eq_self (fun x => (‖fderiv ℝ φ x‖ₑ * ‖k‖ₑ) ^ 2) (s • k),
          ← lintegral_const_mul _ (hc.enorm.measurable.pow_const 2)]
        exact lintegral_congr fun x => by ring
    _ = _ := by simp

/-- Averages over balls. -/
theorem averages {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 ≤ c ∧ ∀ φ : E → E, ContDiff ℝ 1 φ →
    HasCompactSupport φ → ∀ D N : ℝ, 0 ≤ D → 0 ≤ N →
    eLpNorm (fderiv ℝ φ) 2 volume ≤ ENNReal.ofReal D → eLpNorm φ 2 volume ≤ ENNReal.ofReal N →
    ∃ A : E → E, eLpNorm (φ - A) 2 volume ≤ ENNReal.ofReal (ε * D) ∧
      (∀ x y, ‖A x - A y‖ ≤ c * D * ‖x - y‖) ∧ ∀ x, ‖A x‖ ≤ c * N := by
  let B : Set E := Metric.ball 0 ε
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume 0 hε).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let π : Measure E := (volume B)⁻¹ • volume.restrict B
  have hπ : IsProbabilityMeasure π := ⟨by
    simp only [π, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hB0 hBt⟩
  have hπle : ∀ f : E → ℝ≥0∞, ∫⁻ k, f k ∂π ≤ (volume B)⁻¹ * ∫⁻ k, f k := fun f => by
    simp only [π, lintegral_smul_measure, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have hπB : ∀ᵐ k ∂π, k ∈ B :=
    Measure.ae_smul_measure (ae_restrict_mem Metric.isOpen_ball.measurableSet) _
  let c : ℝ := √((volume B)⁻¹).toReal
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : (volume B)⁻¹ = ENNReal.ofReal c ^ 2 := by
    rw [← ENNReal.ofReal_pow hc0, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hB0)]
  refine ⟨c, hc0, fun φ hφ hφc D N hD hN hφD hφN => ?_⟩
  have hφcont := hφ.continuous
  have hD2 : ∫⁻ x, ‖fderiv ℝ φ x‖ₑ ^ 2 ≤ ENNReal.ofReal D ^ 2 := by
    rw [← sq_eLp]; gcongr
  have hN2 : ∫⁻ x, ‖φ x‖ₑ ^ 2 ≤ ENNReal.ofReal N ^ 2 := by
    rw [← sq_eLp]; gcongr
  have hint : ∀ x, Integrable (fun k => φ (x + k)) π := by
    intro x
    obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφcont
    exact Integrable.of_bound (hφcont.comp (by fun_prop)).aestronglyMeasurable M
      (Eventually.of_forall fun k => hM _)
  have hle : ∀ {a b : ℝ≥0∞}, a ^ 2 ≤ b ^ 2 → a ≤ b := fun h =>
    (ENNReal.pow_le_pow_left_iff (by norm_num)).1 h
  refine ⟨fun x => ∫ k, φ (x + k) ∂π, ?_, ?_, ?_⟩
  · refine hle ?_
    rw [sq_eLp]
    have h1 : ∀ x, ‖(φ - fun x => ∫ k, φ (x + k) ∂π) x‖ₑ ^ 2 ≤
        ∫⁻ k, ‖φ (x + k) - φ x‖ₑ ^ 2 ∂π := by
      intro x
      have h2 : (φ - fun x => ∫ k, φ (x + k) ∂π) x = ∫ k, (φ x - φ (x + k)) ∂π := by
        rw [integral_sub (integrable_const _) (hint x)]; simp
      rw [h2]
      calc _ ≤ (∫⁻ k, ‖φ x - φ (x + k)‖ₑ ∂π) ^ 2 := by
            gcongr; exact enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ k, ‖φ x - φ (x + k)‖ₑ ^ 2 ∂π := by
            refine jensen_sq (Continuous.aemeasurable ?_)
            exact (continuous_const.sub (hφcont.comp (by fun_prop))).enorm
        _ = _ := lintegral_congr fun k => by rw [enorm_sub_rev]
    have hmeas : Measurable (Function.uncurry fun (x k : E) => ‖φ (x + k) - φ x‖ₑ ^ 2) := by
      have : Continuous fun p : E × E => φ (p.1 + p.2) - φ p.1 :=
        (hφcont.comp (by fun_prop)).sub (hφcont.comp (by fun_prop))
      exact this.enorm.measurable.pow_const 2
    calc _ ≤ ∫⁻ x, ∫⁻ k, ‖φ (x + k) - φ x‖ₑ ^ 2 ∂π := lintegral_mono h1
      _ = ∫⁻ k, (∫⁻ x, ‖φ (x + k) - φ x‖ₑ ^ 2) ∂π :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ _k, ENNReal.ofReal ε ^ 2 * ENNReal.ofReal D ^ 2 ∂π := by
          refine lintegral_mono_ae ?_
          filter_upwards [hπB] with k hk
          refine (translate hφ k).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hk).le
      _ = _ := by
          rw [ENNReal.ofReal_mul hε.le, mul_pow]; simp
  · intro x y
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine hle ?_
    rw [← integral_sub (hint x) (hint y)]
    calc _ ≤ (∫⁻ k, ‖φ (x + k) - φ (y + k)‖ₑ ∂π) ^ 2 := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ k, ‖φ (x + k) - φ (y + k)‖ₑ ^ 2 ∂π := by
          refine jensen_sq (Continuous.aemeasurable ?_)
          exact ((hφcont.comp (by fun_prop)).sub (hφcont.comp (by fun_prop))).enorm
      _ ≤ (volume B)⁻¹ * ∫⁻ k, ‖φ (x + k) - φ (y + k)‖ₑ ^ 2 := hπle _
      _ = (volume B)⁻¹ * ∫⁻ z, ‖φ (z + (x - y)) - φ z‖ₑ ^ 2 := by
          rw [← lintegral_add_left_eq_self (fun z => ‖φ (z + (x - y)) - φ z‖ₑ ^ 2) y]
          congr 1
          refine lintegral_congr fun k => ?_
          rw [show y + k + (x - y) = x + k by abel]
      _ ≤ (volume B)⁻¹ * (‖x - y‖ₑ ^ 2 * ENNReal.ofReal D ^ 2) := by
          gcongr
          exact (translate hφ _).trans (by gcongr)
      _ = _ := by
          rw [hc2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc0, ofReal_norm]; ring
  · intro x
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine hle ?_
    calc _ ≤ (∫⁻ k, ‖φ (x + k)‖ₑ ∂π) ^ 2 := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ k, ‖φ (x + k)‖ₑ ^ 2 ∂π := by
          refine jensen_sq (Continuous.aemeasurable ?_)
          exact (hφcont.comp (by fun_prop)).enorm
      _ ≤ (volume B)⁻¹ * ∫⁻ k, ‖φ (x + k)‖ₑ ^ 2 := hπle _
      _ = (volume B)⁻¹ * ∫⁻ z, ‖φ z‖ₑ ^ 2 := by
          rw [lintegral_add_left_eq_self (fun z => ‖φ z‖ₑ ^ 2) x]
      _ ≤ (volume B)⁻¹ * ENNReal.ofReal N ^ 2 := by gcongr
      _ = _ := by rw [hc2, ENNReal.ofReal_mul hc0]; ring

theorem rellich (hbdd : Bornology.IsBounded Ω) (R : ℝ) :
    IsCompact (closure (velL Ω '' Metric.closedBall 0 R)) := by
  let R' : ℝ := |R| + 1
  have hR' : 0 < R' := by positivity
  let S0 : Set (Lp E 2 (volume.restrict Ω)) :=
    {f | ∃ x : V Ω, ∃ φ, Rep x φ ∧ ‖x‖ ≤ R' ∧ vel x = f}
  have hsub : velL Ω '' Metric.closedBall 0 R ⊆ closure S0 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨φ, x, hx, hlim⟩ := approx v
    have hv' : ‖v‖ < R' := by
      have : ‖v‖ ≤ R := by simpa using hv
      exact (this.trans (le_abs_self R)).trans_lt (lt_add_one _)
    refine mem_closure_of_tendsto (((velL Ω).continuous.tendsto v).comp hlim) ?_
    filter_upwards [hlim.norm.eventually (gt_mem_nhds hv')] with n hn
    exact ⟨x n, φ n, hx n, hn.le, rfl⟩
  have hTB : TotallyBounded S0 := by
    refine Metric.totallyBounded_of_finite_discretization fun δ hδ => ?_
    let D : ℝ := 3 * R'
    have hD : 0 < D := by positivity
    let ε : ℝ := δ / (4 * D)
    have hε : 0 < ε := by positivity
    have hεD : ε * D = δ / 4 := by simp only [ε]; field_simp
    obtain ⟨c, hc, hA⟩ := averages hε
    have hvol : volume Ω ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hbdd.measure_lt_top.ne
    let m : ℝ := (volume Ω ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    let τ : ℝ := δ / (4 * (m + 1))
    have hτ : 0 < τ := by positivity
    have hmτ : m * τ ≤ δ / 4 := by
      have : (m + 1) * τ = δ / 4 := by simp only [τ]; field_simp
      nlinarith
    let r : ℝ := τ / (4 * (c * D + 1))
    have hr : 0 < r := by positivity
    have hLr : c * D * r ≤ τ / 4 := by
      have : (c * D + 1) * r = τ / 4 := by simp only [r]; field_simp
      nlinarith
    obtain ⟨P, hPf, hP⟩ := Metric.totallyBounded_iff.1
      (hbdd.isCompact_closure.totallyBounded.subset subset_closure) r hr
    obtain ⟨Q, hQf, hQ⟩ := Metric.totallyBounded_iff.1
      (isCompact_closedBall (0 : E) (c * R')).totallyBounded (τ / 4)
      (by positivity)
    have hPfin : Finite P := hPf.to_subtype
    have hQfin : Finite Q := hQf.to_subtype
    have hdata : ∀ f : S0, ∃ (φ A : E → E), IsTest Ω φ ∧
        (f : Lp E 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω] φ ∧
        eLpNorm (φ - A) 2 volume ≤ ENNReal.ofReal (δ / 4) ∧
        (∀ x y, ‖A x - A y‖ ≤ c * D * ‖x - y‖) ∧ ∀ x, ‖A x‖ ≤ c * R' := by
      rintro ⟨f, x, φ, hx, hxR, rfl⟩
      have h1 : ‖vel x‖ ≤ R' := (le_of_sq_le_sq (by
        rw [norm_sq_V x]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _) :
          ‖velL Ω x‖ ≤ ‖x‖).trans hxR
      have h2 : ‖nabla x‖ ≤ R' := (le_of_sq_le_sq (by
        rw [norm_sq_V x]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _) :
          ‖nablaL Ω x‖ ≤ ‖x‖).trans hxR
      have h3 : eLpNorm (fderiv ℝ φ) 2 volume ≤ ENNReal.ofReal D := by
        refine (rep_fderiv_vol hx).trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← ofReal_norm]
        gcongr
      have h4 : eLpNorm φ 2 volume ≤ ENNReal.ofReal R' := by
        rw [← eLpNorm_restrict_eq_of_support_subset ((subset_tsupport φ).trans hx.1.supp),
          ← eLpNorm_congr_ae hx.2.1, ← Lp.enorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal h1
      obtain ⟨A, a1, a2, a3⟩ := hA φ (hx.1.smooth.of_le (by simp)) hx.1.compact D R' hD.le hR'.le
        h3 h4
      exact ⟨φ, A, hx.1, hx.2.1, by rwa [hεD] at a1, a2, a3⟩
    choose φ A hφ hφf hφA hAL hAb using hdata
    have hq : ∀ (f : S0) (p : P), ∃ q : Q, A f p ∈ Metric.ball (q : E) (τ / 4) := by
      intro f p
      have := hQ (show A f p ∈ Metric.closedBall (0 : E) (c * R') by simpa using hAb f p)
      simp only [mem_iUnion] at this
      obtain ⟨q, hq, h⟩ := this
      exact ⟨⟨q, hq⟩, h⟩
    choose F hF using hq
    refine ⟨P → Q, Fintype.ofFinite _, F, fun f f' hff => ?_⟩
    have hAA : ∀ x ∈ Ω, ‖A f x - A f' x‖ ≤ τ := by
      intro x hx
      have := hP hx
      simp only [mem_iUnion] at this
      obtain ⟨p, hp, hxp⟩ := this
      have hxp' : ‖x - p‖ ≤ r := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hxp).le
      have b1 : ‖A f x - A f p‖ ≤ τ / 4 := (hAL f x p).trans (le_trans (by gcongr) hLr)
      have b2 : ‖A f' x - A f' p‖ ≤ τ / 4 := (hAL f' x p).trans (le_trans (by gcongr) hLr)
      have b3 := hF f ⟨p, hp⟩
      have b4 := hF f' ⟨p, hp⟩
      rw [← hff, Metric.mem_ball, dist_eq_norm] at b4
      rw [Metric.mem_ball, dist_eq_norm] at b3
      have e : A f x - A f' x = (A f x - A f p) - (A f' x - A f' p) +
          ((A f p - (F f ⟨p, hp⟩ : E)) - (A f' p - (F f ⟨p, hp⟩ : E))) := by abel
      rw [e]
      calc _ ≤ ‖(A f x - A f p) - (A f' x - A f' p)‖ +
            ‖(A f p - (F f ⟨p, hp⟩ : E)) - (A f' p - (F f ⟨p, hp⟩ : E))‖ := norm_add_le _ _
        _ ≤ (‖A f x - A f p‖ + ‖A f' x - A f' p‖) +
            (‖A f p - (F f ⟨p, hp⟩ : E)‖ + ‖A f' p - (F f ⟨p, hp⟩ : E)‖) := by
            gcongr <;> exact norm_sub_le _ _
        _ ≤ τ := by linarith
    have hAc : ∀ f, Continuous (A f) := fun f =>
      (LipschitzWith.of_dist_le_mul (K := (c * D).toNNReal) fun x y => by
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
        exact hAL f x y).continuous
    have hφc : ∀ f, Continuous (φ f) := fun f => (hφ f).smooth.continuous
    have hfin : ENNReal.ofReal (dist (f : Lp E 2 (volume.restrict Ω)) f') ≤
        ENNReal.ofReal (δ / 4 + δ / 4 + δ / 4) := by
      rw [dist_eq_norm, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
        eLpNorm_congr_ae ((hφf f).sub (hφf f'))]
      have e : φ f - φ f' = (φ f - A f) + (A f - A f') + (A f' - φ f') := by abel
      rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (eLpNorm_add_le (((hφc f).sub (hAc f)).add ((hAc f).sub (hAc f'))).aestronglyMeasurable
        ((hAc f').sub (hφc f')).aestronglyMeasurable (by norm_num)).trans ?_
      refine add_le_add ((eLpNorm_add_le ((hφc f).sub (hAc f)).aestronglyMeasurable
        ((hAc f).sub (hAc f')).aestronglyMeasurable (by norm_num)).trans (add_le_add ?_ ?_)) ?_
      · exact (eLpNorm_restrict_le _ _ _ _).trans (hφA f)
      · have h1 : ∀ᵐ x ∂volume.restrict Ω, ‖(A f - A f') x‖ ≤ τ := by
          have hcl : IsClosed {x | ‖(A f - A f') x‖ ≤ τ} :=
            isClosed_le ((hAc f).sub (hAc f')).norm continuous_const
          have h2 : Ω ⊆ {x | ‖(A f - A f') x‖ ≤ τ} := fun x hx => hAA x hx
          exact ae_mono (Measure.restrict_mono h2 le_rfl) (ae_restrict_mem hcl.measurableSet)
        refine (eLpNorm_le_of_ae_bound h1).trans ?_
        rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hvol,
          ← ENNReal.ofReal_mul hm]
        exact ENNReal.ofReal_le_ofReal hmτ
      · rw [← eLpNorm_neg, neg_sub]
        exact (eLpNorm_restrict_le _ _ _ _).trans (hφA f')
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
    linarith
  exact (hTB.closure.subset (closure_minimal hsub isClosed_closure)).isCompact_of_isClosed
    isClosed_closure

end NSGal

namespace NSGal

theorem lp_secondCountable (Ω : Set E) : SecondCountableTopology (Lp E 2 (volume.restrict Ω)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

theorem lp_secondCountable' (Ω : Set E) :
    SecondCountableTopology (Lp Grad 2 (volume.restrict Ω)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : ProperSpace Grad := FiniteDimensional.proper ℝ Grad
  have h2 : SecondCountableTopology Grad := secondCountable_of_proper
  have h3 : TopologicalSpace.SeparableSpace Grad := inferInstance
  exact Lp.SecondCountableTopology

theorem pairs_secondCountable (Ω : Set E) : SecondCountableTopology (Pairs Ω) := by
  have h1 := lp_secondCountable Ω
  have h2 := lp_secondCountable' Ω
  have h3 : SecondCountableTopology
    (Lp E 2 (volume.restrict Ω) × Lp Grad 2 (volume.restrict Ω)) := inferInstance
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp E 2 (volume.restrict Ω))
    (Lp Grad 2 (volume.restrict Ω))).toHomeomorph.secondCountableTopology

end NSGal

namespace NSGal
variable {Ω : Set E}

theorem memLp_test {φ : E → E} (h : IsTest Ω φ) : MemLp φ 2 (volume.restrict Ω) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict Ω

theorem grad_compact {φ : E → E} (h : IsTest Ω φ) : HasCompactSupport (grad φ) := by
  have h1 : HasCompactSupport (fderiv ℝ φ) := h.compact.fderiv (𝕜 := ℝ)
  exact h1.comp_left (g := fun L : E →L[ℝ] E =>
    (WithLp.toLp 2 fun i => L (EuclideanSpace.single i 1) : Grad)) (by ext i : 1; simp)

theorem memLp_grad {φ : E → E} (h : IsTest Ω φ) : MemLp (grad φ) 2 (volume.restrict Ω) :=
  ((grad_cont h).memLp_of_hasCompactSupport (grad_compact h)).restrict Ω

/-- Every test field defines an element of `V`. -/
theorem exists_rep {φ : E → E} (h : IsTest Ω φ) : ∃ x : V Ω, Rep x φ := by
  have h1 := memLp_test h
  have h2 := memLp_grad h
  let z : Pairs Ω := WithLp.toLp 2 (h1.toLp φ, h2.toLp (grad φ))
  have hz : z ∈ V Ω := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, h, h1.coeFn_toLp, h2.coeFn_toLp⟩)
  exact ⟨⟨z, hz⟩, h, h1.coeFn_toLp, h2.coeFn_toLp⟩

theorem inner_vel {x y : V Ω} {φ ψ : E → E} (hx : Rep x φ) (hy : Rep y ψ) :
    ⟪vel x, vel y⟫ = ∫ z, ⟪φ z, ψ z⟫ := by
  have h1 : ⟪vel x, vel y⟫ = ∫ z in Ω, ⟪φ z, ψ z⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.2.1, hy.2.1] with z h1 h2
    rw [h1, h2]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have : φ z = 0 := by_contra fun h => hz (hx.1.supp (subset_tsupport _ h))
  simp [this]

theorem inner_nabla {x y : V Ω} {φ ψ : E → E} (hx : Rep x φ) (hy : Rep y ψ) :
    ⟪nabla x, nabla y⟫ = ∫ z, ⟪grad φ z, grad ψ z⟫ := by
  have h1 : ⟪nabla x, nabla y⟫ = ∫ z in Ω, ⟪grad φ z, grad ψ z⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.2.2, hy.2.2] with z h1 h2
    rw [h1, h2]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have : grad φ z = 0 := by_contra fun h => hz (grad_support hx.1 h)
  rw [this, inner_zero_left]

theorem grad_dil (φ : E → E) (t : ℝ) (x : E) :
    grad (fun y => φ (t • y)) x = t • grad φ (t • x) := by
  ext i : 1
  simp [grad, fderiv_comp_smul]

theorem test_dil {φ : E → E} (h : IsTest Ω φ) {t : ℝ} (ht : t ≠ 0)
    (hs : ∀ y ∈ tsupport φ, t⁻¹ • y ∈ Ω) : IsTest Ω (fun y => φ (t • y)) where
  smooth := h.smooth.comp (contDiff_const_smul t)
  compact := h.compact.comp_smul ht
  supp := by
    have h1 : tsupport (fun y => φ (t • y)) ⊆ (fun y : E => t • y) ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport _ hy)
        ((isClosed_tsupport φ).preimage (continuous_const_smul t))
    intro y hy
    simpa [inv_smul_smul₀ ht] using hs _ (h1 hy)
  div_free := fun x => by
    have := h.div_free (t • x)
    simp only [fderiv_comp_smul, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [this, mul_zero]

theorem dil_symm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) {t : ℝ}
    (ht : 0 < t) : ∫ x, ⟪f x, f (t • x)⟫ = (t ^ 3)⁻¹ * ∫ x, ⟪f x, f (t⁻¹ • x)⟫ := by
  have h := Measure.integral_comp_smul (volume : Measure E) (fun x => ⟪f x, f (t⁻¹ • x)⟫) t
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [inv_smul_smul₀ ht.ne']
  exact real_inner_comm _ _

/-- A test field is never a Stokes eigenfunction. Test the eigenvalue equation with the dilations
`φ (t • ·)`, `t` near `1`, and change variables. -/
theorem no_eigen (hΩ : IsOpen Ω) {x : V Ω} {φ : E → E} (h : Rep x φ) :
    ¬ IsStokesEigenfunction x := by
  rintro ⟨hx, μ, hμ⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝 1, ∀ y ∈ tsupport φ, t⁻¹ • y ∈ Ω := by
    refine IsCompact.eventually_forall_of_forall_eventually h.1.compact fun y hy => ?_
    have hc : ContinuousAt (fun p : ℝ × E => p.1⁻¹ • p.2) (1, y) :=
      (continuousAt_fst.inv₀ (by simp)).smul continuousAt_snd
    exact hc.eventually (hΩ.mem_nhds (by simpa using h.1.supp hy))
  have h2 : ∀ᶠ t : ℝ in 𝓝 1, ∀ y ∈ tsupport φ, (t⁻¹)⁻¹ • y ∈ Ω := by
    have : Tendsto (fun t : ℝ => t⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using tendsto_inv₀ (one_ne_zero (α := ℝ))
    exact this.eventually h1
  let f : ℝ → ℝ := fun t => ∫ z, ⟪φ z, φ (t • z)⟫
  let g : ℝ → ℝ := fun t => ∫ z, ⟪grad φ z, grad φ (t • z)⟫
  have key : ∀ t : ℝ, t ≠ 0 → (∀ y ∈ tsupport φ, t⁻¹ • y ∈ Ω) → t * g t = μ * f t := by
    intro t ht hs
    obtain ⟨y, hy⟩ := exists_rep (test_dil h.1 ht hs)
    have h3 := hμ y
    rw [inner_nabla h hy, inner_vel h hy] at h3
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [grad_dil, inner_smul_right]
  have h3 : ∀ᶠ t in 𝓝[≠] (1 : ℝ), g t = 0 := by
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds (lt_mem_nhds (one_pos (α := ℝ))), self_mem_nhdsWithin] with t a b c d
    have e1 := key t c.ne' a
    have e2 := key t⁻¹ (inv_ne_zero c.ne') b
    have e3 : f t = (t ^ 3)⁻¹ * f t⁻¹ := dil_symm φ c
    have e4 : g t = (t ^ 3)⁻¹ * g t⁻¹ := dil_symm (grad φ) c
    have e5 : t⁻¹ * g t = μ * f t := by
      rw [e4, e3]
      linear_combination (t ^ 3)⁻¹ * e2
    have e6 : (t - t⁻¹) * g t = 0 := by linarith
    refine (mul_eq_zero.1 e6).resolve_left fun e7 => d ?_
    have e8 : t * t = 1 := by
      have : t * t⁻¹ = 1 := mul_inv_cancel₀ c.ne'
      nlinarith
    have : t = 1 := by nlinarith
    exact this
  have h4 : Continuous g := by
    have e : g = fun t => ∫ z in tsupport φ, ⟪grad φ z, grad φ (t • z)⟫ := by
      funext t
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      have : grad φ z = 0 := by
        have h0 : fderiv ℝ φ z = 0 := by_contra fun h0 => hz (support_fderiv_subset ℝ h0)
        ext i : 1
        simp [grad, h0]
      rw [this, inner_zero_left]
    rw [e]
    have hg := grad_cont h.1
    refine continuous_parametric_integral_of_continuous
      (f := fun (t : ℝ) (z : E) => ⟪grad φ z, grad φ (t • z)⟫) ?_ h.1.compact
    exact (hg.comp continuous_snd).inner (hg.comp (continuous_fst.smul continuous_snd))
  have h5 : g 1 = 0 := by
    have e1 : Tendsto g (𝓝[≠] 1) (𝓝 (g 1)) := (h4.tendsto 1).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique e1 (tendsto_const_nhds.congr' (h3.mono fun t ht => ht.symm))
  have h6 : nabla x = 0 := by
    have : ⟪nabla x, nabla x⟫ = 0 := by
      rw [inner_nabla h h]
      simpa [g] using h5
    exact inner_self_eq_zero.1 this
  have h7 : vel x = 0 := by
    obtain ⟨S, hS⟩ := gns
    have h8 := hS Ω x
    rw [h6, enorm_zero, mul_zero] at h8
    have h9 := (eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable (vel x)) (by norm_num)).1
      (le_antisymm h8 bot_le)
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h9
  apply hx
  have h8 := norm_sq_V x
  rw [velL_apply, nablaL_apply, h6, h7] at h8
  exact norm_eq_zero.1 (by simpa using h8)

end NSGal

namespace NSGal
variable {Ω : Set E}

/-- A nonempty open set carries a nonzero test field: the curl of `(0, 0, χ)`, `χ` a bump. -/
theorem exists_test (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ φ : E → E, IsTest Ω φ ∧ φ ≠ 0 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨χ, hsub, hcomp, hsm, -, hχc⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hΩ.mem_nhds hc)
  let e : Fin 3 → E := fun i => EuclideanSpace.single i 1
  let d : Fin 3 → E → ℝ := fun i x => fderiv ℝ χ x (e i)
  have hsm' : ContDiff ℝ ∞ (fderiv ℝ χ) := hsm.fderiv_right (by simp)
  have hd : ∀ i, ContDiff ℝ ∞ (d i) := fun i => hsm'.clm_apply contDiff_const
  have hdd : ∀ i, Differentiable ℝ (d i) := fun i => (hd i).differentiable (by simp)
  have hdf : ∀ i x v, fderiv ℝ (d i) x v = fderiv ℝ (fderiv ℝ χ) x v (e i) := by
    intro i x v
    have h1 : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) x) x :=
      ((hsm'.differentiable (by simp)) x).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_const (e i) x)
    have h3 : fderiv ℝ (d i) x = _ := h2.fderiv
    rw [h3]
    simp
  let φ : E → E := fun x => d 1 x • e 0 - d 0 x • e 1
  have hφ : ∀ x v, fderiv ℝ φ x v = fderiv ℝ (d 1) x v • e 0 - fderiv ℝ (d 0) x v • e 1 := by
    intro x v
    have h1 := ((hdd 1 x).hasFDerivAt.smul_const (e 0)).sub
      ((hdd 0 x).hasFDerivAt.smul_const (e 1))
    have h2 : fderiv ℝ φ x = _ := h1.fderiv
    rw [h2]
    simp
  have hsupp : tsupport φ ⊆ tsupport χ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
    by_contra h
    have h0 : fderiv ℝ χ x = 0 := by_contra fun h0 => h (support_fderiv_subset ℝ h0)
    exact hx (by simp [φ, d, h0])
  refine ⟨φ, ⟨((hd 1).smul contDiff_const).sub ((hd 0).smul contDiff_const),
    hcomp.of_isClosed_subset (isClosed_tsupport φ) hsupp, hsupp.trans hsub, ?_⟩, ?_⟩
  · intro x
    have hs : fderiv ℝ (fderiv ℝ χ) x (e 0) (e 1) = fderiv ℝ (fderiv ℝ χ) x (e 1) (e 0) :=
      (hsm.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (e 0) (e 1)
    simp only [Fin.sum_univ_three]
    change (fderiv ℝ φ x (e 0)) 0 + (fderiv ℝ φ x (e 1)) 1 + (fderiv ℝ φ x (e 2)) 2 = 0
    rw [hφ, hφ, hφ, hdf, hdf, hdf, hdf, hdf, hdf]
    simp [e] at hs ⊢
    linarith
  · intro h0
    have h1 : ∀ x, d 1 x = 0 := by
      intro x
      have h2 : φ x 0 = 0 := by rw [h0]; rfl
      simpa [φ, e] using h2
    let γ : ℝ → ℝ := fun s => χ (c + s • e 1)
    have hγ : ∀ s, HasDerivAt γ 0 s := by
      intro s
      have h2 : HasDerivAt (fun s : ℝ => c + s • e 1) (e 1) s := by
        simpa using ((hasDerivAt_id s).smul_const (e 1)).const_add c
      have h3 := ((hsm.differentiable (by simp)) (c + s • e 1)).hasFDerivAt.comp_hasDerivAt s h2
      exact h3.congr_deriv (h1 _)
    have hconst : ∀ s, γ s = 1 := by
      intro s
      have := is_const_of_deriv_eq_zero (fun s => (hγ s).differentiableAt)
        (fun s => (hγ s).deriv) s 0
      rw [this]
      simpa [γ] using hχc
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    let s : ℝ := ‖c‖ + |R| + 1
    have h4 : c + s • e 1 ∈ tsupport χ := subset_tsupport _ (by
      rw [Function.mem_support]
      have := hconst s
      simp only [γ] at this
      rw [this]
      exact one_ne_zero)
    have h5 : ‖c + s • e 1‖ ≤ R := by simpa using hR h4
    have h6 : ‖s • e 1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      simp [e]
    have h7 : ‖s • e 1‖ ≤ ‖c + s • e 1‖ + ‖c‖ := by
      have := norm_sub_le (c + s • e 1) c
      simpa using this
    have h8 := le_abs_self R
    simp only [s] at h6 h7
    linarith

/-- The space of test fields, as a subspace of `V`. -/
def testSub (Ω : Set E) : Submodule ℝ (V Ω) where
  carrier := {x | ∃ φ, Rep x φ}
  zero_mem' := ⟨0, test_zero Ω, Lp.coeFn_zero _ _ _, by
    rw [grad_zero]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro x y ⟨φ, h1, h2, h3⟩ ⟨ψ, h1', h2', h3'⟩
    refine ⟨φ + ψ, test_add h1 h1', ?_, ?_⟩
    · exact (Lp.coeFn_add (vel x) (vel y)).trans (h2.add h2')
    · rw [grad_add h1.diff h1'.diff]
      exact (Lp.coeFn_add (nabla x) (nabla y)).trans (h3.add h3')
  smul_mem' := by
    rintro c x ⟨φ, h1, h2, h3⟩
    refine ⟨c • φ, test_smul c h1, ?_, ?_⟩
    · exact (Lp.coeFn_smul c (vel x)).trans (h2.const_smul c)
    · rw [grad_smul c h1.diff]
      exact (Lp.coeFn_smul c (nabla x)).trans (h3.const_smul c)

theorem testSub_dense (Ω : Set E) : Dense (testSub Ω : Set (V Ω)) := fun v => by
  obtain ⟨φ, x, hx, hlim⟩ := approx v
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨φ n, hx n⟩)

theorem exists_eigen {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (B : W →ₗ[ℝ] W) (hB : B.IsSymmetric) :
    ∃ (v : W) (κ : ℝ), v ≠ 0 ∧ B v = κ • v := by
  obtain ⟨v, hv⟩ := hB.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  exact ⟨v, _, hv.2, hv.apply_eq_smul⟩

/-- `V` is infinite dimensional: otherwise all of `V` would consist of test fields, and the Stokes
form would have an eigenvector among them. -/
theorem V_infinite (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ¬ FiniteDimensional ℝ (V Ω) := by
  intro hfin
  have htop : ∀ v : V Ω, v ∈ testSub Ω := fun v => by
    have hcl : IsClosed (testSub Ω : Set (V Ω)) := (testSub Ω).closed_of_finiteDimensional
    have := testSub_dense Ω v
    rwa [hcl.closure_eq] at this
  have hnt : Nontrivial (V Ω) := by
    obtain ⟨φ, hφ, hφ0⟩ := exists_test hΩ hne
    obtain ⟨x, hx⟩ := exists_rep hφ
    refine ⟨x, 0, fun h0 => hφ0 ?_⟩
    have h1 : ⟪vel x, vel x⟫ = 0 := by
      rw [h0]
      have : vel (0 : V Ω) = 0 := rfl
      rw [this, inner_zero_left]
    rw [inner_vel hx hx] at h1
    have hc : Continuous fun z => ⟪φ z, φ z⟫ := hφ.smooth.continuous.inner hφ.smooth.continuous
    have h3 := (integral_eq_zero_iff_of_nonneg (fun z => real_inner_self_nonneg)
      (hc.integrable_of_hasCompactSupport
        (hφ.compact.comp_left (g := fun v : E => ⟪v, v⟫) (by simp)))).1 h1
    have h2 := (Continuous.ae_eq_iff_eq (volume : Measure E) hc continuous_const).1 h3
    funext z
    exact inner_self_eq_zero.1 (congrFun h2 z)
  have cs : CompleteSpace (V Ω) := FiniteDimensional.complete ℝ (V Ω)
  let B : V Ω →ₗ[ℝ] V Ω :=
    ((ContinuousLinearMap.adjoint (velL Ω)).comp (velL Ω) : V Ω →L[ℝ] V Ω)
  have hB : ∀ v y : V Ω, ⟪B v, y⟫ = ⟪vel v, vel y⟫ := fun v y =>
    ContinuousLinearMap.adjoint_inner_left (velL Ω) y (velL Ω v)
  have hsym : B.IsSymmetric := fun v y =>
    (hB v y).trans ((real_inner_comm _ _).trans ((hB y v).symm.trans (real_inner_comm _ _)))
  obtain ⟨v, κ, hv0, hBv⟩ := exists_eigen B hsym
  have hin : ∀ y : V Ω, ⟪vel v, vel y⟫ = κ * (⟪vel v, vel y⟫ + ⟪nabla v, nabla y⟫) := by
    intro y
    have h1 : ⟪v, y⟫ = ⟪vel v, vel y⟫ + ⟪nabla v, nabla y⟫ :=
      WithLp.prod_inner_apply (v : Pairs Ω) (y : Pairs Ω)
    rw [← h1, ← hB, hBv, real_inner_smul_left]
  have hκ : κ ≠ 0 := by
    rintro rfl
    have h1 := hin v
    rw [zero_mul] at h1
    have h2 : velL Ω v = velL Ω 0 := by
      rw [map_zero]; exact inner_self_eq_zero.1 h1
    exact hv0 (vel_inj hΩ h2)
  obtain ⟨φ, hφ⟩ := htop v
  refine no_eigen hΩ hφ ⟨hv0, κ⁻¹ - 1, fun y => ?_⟩
  have h1 := hin y
  field_simp
  linarith

/-- A Galerkin basis of test fields. -/
theorem exists_basis (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ w : ℕ → V Ω, LinearIndependent ℝ w ∧
    Dense (Submodule.span ℝ (range w) : Set (V Ω)) ∧ ∀ j, w j ∈ testSub Ω := by
  have sc1 : SecondCountableTopology (Pairs Ω) := pairs_secondCountable Ω
  have sc3 : SecondCountableTopology (V Ω) := inferInstance
  obtain ⟨s, hsc, hsD⟩ := TopologicalSpace.exists_countable_dense (testSub Ω)
  let t : Set (V Ω) := (fun x : testSub Ω => (x : V Ω)) '' s
  have htd : Dense t := by
    have h1 : DenseRange (fun x : testSub Ω => (x : V Ω)) := by
      have : range (fun x : testSub Ω => (x : V Ω)) = (testSub Ω : Set (V Ω)) := Subtype.range_coe
      rw [DenseRange, this]
      exact testSub_dense Ω
    exact h1.dense_image continuous_subtype_val hsD
  obtain ⟨b, hbt, hsp, hli⟩ := exists_linearIndependent ℝ t
  have hbd : Dense (Submodule.span ℝ b : Set (V Ω)) := by
    rw [hsp]
    exact htd.mono Submodule.subset_span
  have hbi : b.Infinite := by
    intro hf
    refine V_infinite hΩ hne ?_
    have h1 : FiniteDimensional ℝ (Submodule.span ℝ b) := FiniteDimensional.span_of_finite ℝ hf
    have h2 : Submodule.span ℝ b = ⊤ := by
      rw [← SetLike.coe_set_eq, Submodule.top_coe,
        ← (Submodule.closed_of_finiteDimensional (Submodule.span ℝ b)).closure_eq]
      exact hbd.closure_eq
    rw [h2] at h1
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := V Ω))
  have hbc : Countable b := ((hsc.image _).mono hbt).to_subtype
  have hbi' : Infinite b := hbi.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ b) := nonempty_equiv_of_countable
  refine ⟨fun n => (e n : V Ω), hli.comp e e.injective, ?_, fun j => ?_⟩
  · have : range (fun n => (e n : V Ω)) = b := by
      have h1 : range (fun n => (e n : V Ω)) = Subtype.val '' range e := range_comp _ _
      rw [h1, e.surjective.range_eq, image_univ, Subtype.range_coe]
    rw [this]
    exact hbd
  · obtain ⟨x, -, hx⟩ := hbt (e j).2
    change (e j : V Ω) ∈ testSub Ω
    rw [← hx]
    exact x.2

/-- Best approximations in the Galerkin spaces of a dense sequence converge. -/
theorem exists_data_abs {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : ℕ → W)
    (hdense : Dense (Submodule.span ℝ (range w) : Set W)) (u₀ : W) :
    ∃ a : ℕ → W, (∀ m, a m ∈ Submodule.span ℝ (w '' {j | j < m})) ∧ Tendsto a atTop (𝓝 u₀) := by
  have hfin : ∀ m : ℕ, FiniteDimensional ℝ (Submodule.span ℝ (w '' {j | j < m})) := fun m =>
    FiniteDimensional.span_of_finite ℝ ((finite_lt_nat m).image w)
  refine ⟨fun m => (Submodule.span ℝ (w '' {j | j < m})).starProjection u₀,
    fun m => Submodule.starProjection_apply_mem _ _, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hd⟩ := Metric.dense_iff.1 hdense u₀ ε hε
  obtain ⟨m, hm⟩ := mem_gal hd
  refine ⟨m, fun n hn => ?_⟩
  have h1 : ‖u₀ - (Submodule.span ℝ (w '' {j | j < n})).starProjection u₀‖ ≤ ‖u₀ - v‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f := fun x : Submodule.span ℝ (w '' {j | j < n}) => ‖u₀ - x‖)
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ ⟨v, hm n hn⟩
  rw [dist_comm, dist_eq_norm]
  refine h1.trans_lt ?_
  rw [← dist_eq_norm, dist_comm]
  exact hv

/-- Approximate initial data exist for every Galerkin basis. -/
theorem exists_data (w : ℕ → V Ω) (hdense : Dense (Submodule.span ℝ (range w) : Set (V Ω)))
    (u₀ : V Ω) : ∃ a : ℕ → V Ω, (∀ m, a m ∈ galerkinSpace w m) ∧ Tendsto a atTop (𝓝 u₀) :=
  exists_data_abs w hdense u₀

end NSGal

namespace NSGal
variable {Ω : Set E}

/-- Leray-Hopf weak solutions of the Navier-Stokes equations in `Ω × (0, T)` with viscosity `ν`,
no-slip boundary condition and initial value `u₀`, in a stronger form: all conditions hold at every
time and `u` is strongly continuous. -/
private structure LerayHopfAll (ν T : ℝ) (u₀ : V Ω) (u : ℝ → V Ω) : Prop where
  /-- `u` is a strongly measurable `V`-valued function. -/
  meas : AEStronglyMeasurable u (volume.restrict (Ioc 0 T))
  /-- `u ∈ L^∞(0, T; H)`. -/
  bdd : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ‖vel (u t)‖ ≤ K
  /-- `u ∈ L²(0, T; V)`. -/
  sq_int : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioc 0 T)
  /-- `u` is continuous with values in `L²`. -/
  cont : ContinuousOn (fun t => vel (u t)) (Icc 0 T)
  init : u 0 = u₀
  /-- The convection term is given by convergent integrals. -/
  conv_int : ∀ v : V Ω, ∀ t ∈ Icc 0 T, IntegrableOn (convIntegrand (u t) (u t) v) Ω
  rhs_int : ∀ v : V Ω, IntegrableOn
    (fun s => ν * ⟪nabla (u s), nabla v⟫ + conv (u s) (u s) v) (Ioc 0 T)
  /-- The weak formulation, integrated in time. -/
  eqn : ∀ v : V Ω, ∀ t ∈ Icc 0 T, ⟪vel (u t), vel v⟫ +
    ∫ s in (0 : ℝ)..t, (ν * ⟪nabla (u s), nabla v⟫ + conv (u s) (u s) v) = ⟪vel u₀, vel v⟫
  /-- The strong energy inequality. -/
  energy : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T,
    ‖vel (u t)‖ ^ 2 / 2 + ν * ∫ r in s..t, ‖nabla (u r)‖ ^ 2 ≤ ‖vel (u s)‖ ^ 2 / 2

/-- Strong solutions, stronger form: as above, and `∇u ∈ L^∞(0, T; L²)`. -/
private structure StrongAll (ν T : ℝ) (u₀ : V Ω) (u : ℝ → V Ω) : Prop extends LerayHopfAll ν T u₀ u where
  grad_bdd : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ‖nabla (u t)‖ ≤ K

end NSGal

/-- Every Galerkin basis of `V` produces local strong solutions, on every bounded open set. -/
private theorem NSGal.all_bases (Ω : Set E) (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (ν : ℝ)
    (hν : 0 < ν) (w : ℕ → V Ω) (_hw : LinearIndependent ℝ w)
    (hdense : Dense (Submodule.span ℝ (range w) : Set (V Ω)))
    (u₀ : V Ω) (a : ℕ → V Ω) (ha : ∀ m, a m ∈ galerkinSpace w m)
    (hlim : Tendsto a atTop (𝓝 u₀)) :
    ∃ T : ℝ, 0 < T ∧ ∃ U : ℕ → ℝ → V Ω,
      (∀ m, IsGalerkin ν T w m (a m) (U m)) ∧
      (∃ K : ℝ, ∀ m, ∀ t ∈ Icc 0 T, ‖nabla (U m t)‖ ≤ K) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℝ → V Ω, NSGal.StrongAll ν T u₀ u ∧
        TendstoUniformlyOn (fun k t => vel (U (σ k) t)) (fun t => vel (u t)) atTop (Icc 0 T) := by
  obtain ⟨C, hC, hb⟩ := NSGal.conv_bounds
  have sc1 : SecondCountableTopology (Pairs Ω) := NSGal.pairs_secondCountable Ω
  have sc2 : SecondCountableTopology (Lp E 2 (volume.restrict Ω)) := NSGal.lp_secondCountable Ω
  have sc3 : SecondCountableTopology (V Ω) := inferInstance
  have cs : CompleteSpace (V Ω) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hgn : ∀ v : V Ω, ‖nabla v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [NSGal.norm_sq_V v]; exact le_add_of_nonneg_left (sq_nonneg _))
      (norm_nonneg _)
  have hin : ∀ v : V Ω, ‖vel v‖ ≤ ‖v‖ := fun v =>
    le_of_sq_le_sq (by rw [NSGal.norm_sq_V v]; exact le_add_of_nonneg_right (sq_nonneg _))
      (norm_nonneg _)
  obtain ⟨T, hT, U, U', U'', hG, R, hR, σ, hσ, u, hu0, hunif, hub, hmeas, hcont, hint, heqn, hen⟩ :=
    NSGal.abstract_main (NSGal.velL Ω) (NSGal.nablaL Ω) (NSGal.convL Ω) NSGal.norm_sq_V
      (NSGal.vel_inj hΩ) (NSGal.rellich hbdd) NSGal.conv_self hν hC
      (fun u v w => (hb Ω u v w).1) (fun u v w => (hb Ω u v w).2) w hdense u₀ a ha hlim
  refine ⟨T, hT, U, fun m => ⟨fun t ht => (hG m).1.mem t ht, (hG m).2,
    fun v t _ => NSGal.conv_integrable _ _ _, ?_⟩,
    ⟨R, fun m t ht => (hgn _).trans (hR m t ht)⟩, σ, hσ, u, ?_, hunif⟩
  · intro v hv t ht
    have h1 := ((NSGal.velL Ω).hasFDerivAt.comp_hasDerivWithinAt t ((hG m).1.d1 t ht)).inner ℝ
      (hasDerivWithinAt_const t (Icc 0 T) (NSGal.velL Ω v))
    refine HasDerivWithinAt.congr_deriv h1 ?_
    have h2 : ⟪NSGal.velL Ω (U' m t), NSGal.velL Ω v⟫ + ν * ⟪nabla (U m t), nabla v⟫ +
      conv (U m t) (U m t) v = 0 := (hG m).1.e1 t ht v hv
    rw [inner_zero_right, zero_add]
    linarith
  · exact
      { meas := hmeas
        bdd := ⟨R, fun t ht => (hin _).trans (hub t ht)⟩
        sq_int := by
          refine Integrable.of_bound (hmeas.norm.pow 2) (R ^ 2) ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have := hub s (Ioc_subset_Icc_self hs)
          gcongr
        cont := hcont
        init := hu0
        conv_int := fun v t _ => NSGal.conv_integrable _ _ _
        rhs_int := hint
        eqn := heqn
        energy := hen
        grad_bdd := ⟨R, fun t ht => (hgn _).trans (hub t ht)⟩ }

/-- The stronger theorem: one basis of compactly supported smooth fields, depending only on `Ω`, whose
Galerkin spaces contain no Stokes eigenfunction, works for all viscosities, all initial values and all
approximate data, with uniform estimates and uniform convergence. -/
private theorem NSGal.strong_main : ∀ Ω : Set E, IsSmoothDomain Ω →
    ∃ w : ℕ → V Ω, LinearIndependent ℝ w ∧
      Dense (Submodule.span ℝ (range w) : Set (V Ω)) ∧
      (∀ j, ∃ φ : E → E, IsTest Ω φ ∧ vel (w j) =ᵐ[volume.restrict Ω] φ ∧
        nabla (w j) =ᵐ[volume.restrict Ω] grad φ) ∧
      (∀ j, ¬ IsStokesEigenfunction (w j)) ∧
      (∀ m, ∀ v ∈ galerkinSpace w m, ¬ IsStokesEigenfunction v) ∧
      ∀ ν : ℝ, 0 < ν → ∀ u₀ : V Ω,
        (∃ a : ℕ → V Ω, (∀ m, a m ∈ galerkinSpace w m) ∧ Tendsto a atTop (𝓝 u₀)) ∧
        ∀ a : ℕ → V Ω, (∀ m, a m ∈ galerkinSpace w m) → Tendsto a atTop (𝓝 u₀) →
          ∃ T : ℝ, 0 < T ∧ ∃ U : ℕ → ℝ → V Ω,
            (∀ m, IsGalerkin ν T w m (a m) (U m)) ∧
            (∃ K : ℝ, ∀ m, ∀ t ∈ Icc 0 T, ‖nabla (U m t)‖ ≤ K) ∧
            ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : ℝ → V Ω, NSGal.StrongAll ν T u₀ u ∧
              TendstoUniformlyOn (fun k t => vel (U (σ k) t)) (fun t => vel (u t)) atTop
                (Icc 0 T) := by
  intro Ω hΩ
  obtain ⟨w, hw, hdense, htest⟩ := NSGal.exists_basis hΩ.isOpen hΩ.connected.nonempty
  have hgal : ∀ m, ∀ v ∈ galerkinSpace w m, ¬ IsStokesEigenfunction v := by
    intro m v hv
    have h1 : galerkinSpace w m ≤ NSGal.testSub Ω := Submodule.span_le.2 (by
      rintro _ ⟨j, -, rfl⟩
      exact htest j)
    obtain ⟨φ, hφ⟩ := h1 hv
    exact NSGal.no_eigen hΩ.isOpen hφ
  refine ⟨w, hw, hdense, htest, fun j => ?_, hgal, fun ν hν u₀ =>
    ⟨NSGal.exists_data w hdense u₀, fun a ha hlim =>
      NSGal.all_bases Ω hΩ.isOpen hΩ.bounded ν hν w hw hdense u₀ a ha hlim⟩⟩
  obtain ⟨φ, hφ⟩ := htest j
  exact NSGal.no_eigen hΩ.isOpen hφ

/-- The velocity of an element of `V` lies in `H`. -/
private theorem NSGal.vel_mem_H {Ω : Set E} (v : V Ω) : vel v ∈ H Ω := by
  obtain ⟨φ, x, hx, hlim⟩ := NSGal.approx v
  exact mem_closure_of_tendsto (((NSGal.velL Ω).continuous.tendsto v).comp hlim)
    (Eventually.of_forall fun n => Submodule.subset_span ⟨φ n, (hx n).1, (hx n).2.1⟩)

/-- The stronger form of strong solutions implies the usual one. -/
private theorem NSGal.StrongAll.isStrong {Ω : Set E} {ν T : ℝ} (hT : 0 < T) {u₀ : V Ω}
    {u : ℝ → V Ω} (h : NSGal.StrongAll ν T u₀ u) : IsStrong ν T u₀ (fun t => vel (u t)) u := by
  have hae : ∀ {p : ℝ → Prop}, (∀ t ∈ Icc 0 T, p t) → ∀ᵐ t ∂volume.restrict (Ioo 0 T), p t :=
    fun hp => (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht => hp t (Ioo_subset_Icc_self ht))
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨K, hK⟩ := h.bdd
  obtain ⟨K', hK'⟩ := h.grad_bdd
  exact
    { mem := fun t _ => NSGal.vel_mem_H (u t)
      version := Eventually.of_forall fun _ => rfl
      meas := h.meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      bdd := ⟨K, hae hK⟩
      sq_int := h.sq_int.mono_set Ioo_subset_Ioc_self
      weak_cont := fun f => h.cont.inner continuousOn_const
      init := congrArg vel h.init
      conv_int := fun v => hae (h.conv_int v)
      rhs_int := fun v => (h.rhs_int v).mono_set Ioo_subset_Ioc_self
      eqn := h.eqn
      energy_zero := fun t ht => by
        have := h.energy 0 h0 t ht
        rwa [h.init] at this
      energy := hae h.energy
      grad_bdd := ⟨K', hae hK'⟩ }

/-- Uniform convergence on `[0, T]` implies convergence in `L²(0, T)`. -/
private theorem NSGal.tendsto_L2 {F : Type*} [NormedAddCommGroup F] {T : ℝ} {f : ℕ → ℝ → F}
    {g : ℝ → F} (h : TendstoUniformlyOn f g atTop (Icc 0 T)) :
    Tendsto (fun k => eLpNorm (fun t => f k t - g t) 2 (volume.restrict (Ioo 0 T))) atTop
      (𝓝 0) := by
  let c : ℝ≥0∞ := (volume.restrict (Ioo 0 T)) univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (measure_ne_top _ _)
  have hlim : Tendsto (fun ε : ℝ => c * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => c * ENNReal.ofReal ε) (𝓝 0) (𝓝 (c * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hc)
    rw [ENNReal.ofReal_zero, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨ε, h1, h2⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ).and self_mem_nhdsWithin).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε h2] with k hk
  refine le_trans (eLpNorm_le_of_ae_bound (C := ε) ?_) h1
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
  rw [← dist_eq_norm, dist_comm]
  exact (hk t (Ioo_subset_Icc_self ht)).le

theorem OMA.solution : type_of% @OMA.S_mo_419733.main := by
  intro Ω hΩ ν hν u₀
  obtain ⟨w, hw, hdense, -, -, hgal, hall⟩ := NSGal.strong_main Ω hΩ
  obtain ⟨⟨a, ha, hlim⟩, hsol⟩ := hall ν hν u₀
  obtain ⟨T, hT, U, hU, -, σ, hσ, u, hu, hunif⟩ := hsol a ha hlim
  exact ⟨w, hw, hdense, hgal, a, ha, hlim, T, hT, U, hU, σ, hσ,
    fun t => vel (u t), u, hu.isStrong hT, NSGal.tendsto_L2 hunif⟩
