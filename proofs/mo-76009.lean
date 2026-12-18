import OMAStatements.S_mo_76009
import Mathlib

namespace OMA.W249

open Filter Topology

abbrev L1 : Type := lp (fun _ : ℕ => ℂ) 1
abbrev Li : Type := lp (fun _ : ℕ => ℂ) (⊤ : ENNReal)

theorem sum_norm (y : L1) : HasSum (fun n => ‖y n‖) ‖y‖ := by
  have := lp.hasSum_norm (p := 1) (by simp) y
  simpa using this

theorem nle (x : Li) (y : L1) (n : ℕ) : ‖x n * y n‖ ≤ ‖x‖ * ‖y n‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) x n) (norm_nonneg _)

theorem summ (x : Li) (y : L1) : Summable (fun n => x n * y n) :=
  Summable.of_norm_bounded ((sum_norm y).summable.mul_left ‖x‖) (nle x y)

theorem bd (x : Li) (y : L1) : ‖∑' n, x n * y n‖ ≤ ‖x‖ * ‖y‖ := by
  refine (norm_tsum_le_tsum_norm (summ x y).norm).trans ?_
  rw [← (sum_norm y).tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (nle x y) (summ x y).norm ((sum_norm y).summable.mul_left _)

noncomputable def pair (x : Li) : StrongDual ℂ L1 :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' n, x n * y n
      map_add' := fun y z => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summ x y).tsum_add (summ x z)
      map_smul' := fun c y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        congr 1; funext n; ring }
    ‖x‖ (fun y => bd x y)

theorem pair_apply (x : Li) (y : L1) : pair x y = ∑' n, x n * y n := rfl

theorem pair_single (x : Li) (n : ℕ) (c : ℂ) : pair x (lp.single 1 n c) = x n * c := by
  rw [pair_apply, tsum_eq_single n]
  · rw [lp.single_apply_self]
  · intro m hm
    rw [lp.single_apply_ne _ _ _ hm, mul_zero]

noncomputable def pairL : Li →ₗᵢ[ℂ] StrongDual ℂ L1 where
  toFun := pair
  map_add' := fun x x' => by
    ext y
    simp only [add_apply, pair_apply, lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summ x y).tsum_add (summ x' y)
  map_smul' := fun c x => by
    ext y
    simp only [smul_apply, pair_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    rw [← tsum_mul_left]
    congr 1; funext n; ring
  norm_map' := fun x => by
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => bd x y)
    · apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro n
      have h := (pair x).le_opNorm (lp.single 1 n (1 : ℂ))
      rw [pair_single, lp.norm_single (by simp), norm_one, mul_one, mul_one] at h
      exact h

theorem pairL_surj : Function.Surjective pairL := by
  intro ψ
  have hb : ∀ n : ℕ, ‖ψ (lp.single 1 n (1 : ℂ) : L1)‖ ≤ ‖ψ‖ := fun n => by
    have h := ψ.le_opNorm (lp.single 1 n (1 : ℂ) : L1)
    rwa [lp.norm_single (by simp), norm_one, mul_one] at h
  have hmem : Memℓp (fun n : ℕ => ψ (lp.single 1 n (1 : ℂ) : L1)) ⊤ :=
    memℓp_infty_iff.mpr ⟨‖ψ‖, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  refine ⟨⟨fun n : ℕ => ψ (lp.single 1 n (1 : ℂ) : L1), hmem⟩, ?_⟩
  ext y
  have h1 := (lp.hasSum_single (p := 1) (by simp) y).mapL ψ
  show ∑' n : ℕ, ψ (lp.single 1 n (1 : ℂ) : L1) * y n = ψ y
  rw [← h1.tsum_eq]
  congr 1; funext n
  have h2 : (lp.single 1 n (y n) : L1) = (y n) • (lp.single 1 n (1 : ℂ) : L1) := by
    rw [← lp.single_smul]; simp
  rw [h2, map_smul, smul_eq_mul, mul_comm]

noncomputable def eD : StrongDual ℂ L1 ≃ₗᵢ[ℂ] Li :=
  (LinearIsometryEquiv.ofSurjective pairL pairL_surj).symm

theorem eD_pair (x : Li) : eD (pairL x) = x :=
  (LinearIsometryEquiv.ofSurjective pairL pairL_surj).symm_apply_apply x

theorem eD_symm (x : Li) : eD.symm x = pairL x := rfl

theorem ex_lim (x : Li) : ∃ c : ℂ, Tendsto (fun n => x n) (hyperfilter ℕ : Filter ℕ) (𝓝 c) := by
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
    ((hyperfilter ℕ).map (fun n => x n)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      refine mem_map.mpr (Filter.univ_mem' (fun n => ?_))
      simpa using lp.norm_apply_le_norm (by simp) x n)
  exact ⟨c, hc⟩

noncomputable def ulim (x : Li) : ℂ := (ex_lim x).choose

theorem ulim_spec (x : Li) : Tendsto (fun n => x n) (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim x)) :=
  (ex_lim x).choose_spec

theorem ulim_eq (x : Li) (c : ℂ) (h : Tendsto (fun n => x n) (hyperfilter ℕ : Filter ℕ) (𝓝 c)) :
    ulim x = c := tendsto_nhds_unique (ulim_spec x) h

noncomputable def chi : Li →⋆ₐ[ℂ] ℂ where
  toFun := ulim
  map_one' := ulim_eq _ _ (by
    simp only [lp.infty_coeFn_one, Pi.one_apply]; exact tendsto_const_nhds)
  map_mul' := fun x y => ulim_eq _ _ (by
    simp only [lp.infty_coeFn_mul, Pi.mul_apply]; exact (ulim_spec x).mul (ulim_spec y))
  map_zero' := ulim_eq _ _ (by
    simp only [lp.coeFn_zero, Pi.zero_apply]; exact tendsto_const_nhds)
  map_add' := fun x y => ulim_eq _ _ (by
    simp only [lp.coeFn_add, Pi.add_apply]; exact (ulim_spec x).add (ulim_spec y))
  commutes' := fun r => ulim_eq _ _ (by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact tendsto_const_nhds)
  map_star' := fun x => ulim_eq _ _ (by
    simp only [lp.coeFn_star, Pi.star_apply]; exact (ulim_spec x).star)

noncomputable def phi : Li →⋆ₐ[ℂ] Li := (StarAlgHom.ofId ℂ Li).comp chi

theorem phi_apply (x : Li) : phi x = algebraMap ℂ Li (ulim x) := rfl

noncomputable def ind (n : ℕ) : Li :=
  ⟨fun k => if n ≤ k then 1 else 0, memℓp_infty_iff.mpr ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> simp⟩⟩

theorem ind_apply (n k : ℕ) : ind n k = if n ≤ k then 1 else 0 := rfl

theorem ulim_ind (n : ℕ) : ulim (ind n) = 1 := by
  apply ulim_eq
  have h1 : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), (1 : ℂ) = ind n k := by
    apply (hyperfilter_le_cofinite (α := ℕ))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [ind_apply, if_pos hk]
  exact Tendsto.congr' h1 tendsto_const_nhds

theorem not_w : ¬ OMA.S_mo_76009.IsWStarHom eD eD phi := by
  intro hc
  unfold OMA.S_mo_76009.IsWStarHom at hc
  have hw : Tendsto (fun n => StrongDual.toWeakDual (pairL (ind n))) atTop
      (𝓝 (0 : WeakDual ℂ L1)) := by
    rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro y
    have h0 : (topDualPairing ℂ L1 (0 : WeakDual ℂ L1)) y = ∑' k : ℕ, (0 : ℂ) := by
      rw [tsum_zero]; rfl
    rw [h0]
    show Tendsto (fun n => ∑' k, ind n k * y k) atTop (𝓝 (∑' k : ℕ, (0 : ℂ)))
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖y k‖) (sum_norm y).summable
      (fun k => ?_) (Eventually.of_forall (fun n k => ?_))
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [ind_apply, if_neg (not_le.mpr hn), zero_mul]
    · rw [ind_apply]
      split_ifs <;> simp
  have h2 := (hc.tendsto 0).comp hw
  have h3 : ((fun x : WeakDual ℂ L1 =>
      StrongDual.toWeakDual (eD.symm (phi (eD (WeakDual.toStrongDual x))))) ∘
      fun n => StrongDual.toWeakDual (pairL (ind n))) = fun _ => StrongDual.toWeakDual (pairL 1) := by
    funext n
    show StrongDual.toWeakDual (eD.symm (phi (eD (pairL (ind n))))) = _
    rw [eD_pair, phi_apply, ulim_ind, map_one, eD_symm]
  rw [h3] at h2
  have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
  have h5 : StrongDual.toWeakDual (pairL 1) = StrongDual.toWeakDual (pairL 0) := by
    rw [← h4]
    show StrongDual.toWeakDual (eD.symm (phi (eD (0 : StrongDual ℂ L1)))) = _
    rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
  have h6 : (1 : Li) = 0 := pairL.injective (StrongDual.toWeakDual.injective h5)
  have h7 := congrArg (fun x : Li => x 0) h6
  simp at h7

end OMA.W249

theorem OMA.solution : type_of% @OMA.S_mo_76009.main := by
  intro h
  exact OMA.W249.not_w (h OMA.W249.Li OMA.W249.Li OMA.W249.L1 OMA.W249.L1
    OMA.W249.eD OMA.W249.eD OMA.W249.phi)
