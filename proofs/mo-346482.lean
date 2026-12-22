import OMAStatements.S_mo_346482
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Contracting

namespace MO346482

open Filter Function Metric Set Topology
open OMA.S_mo_346482

/-! ### Section 1: Continuous homomorphisms into Hausdorff abelian groups -/

noncomputable def toCMap {d : ℕ} (h : Space d ≃ₜ Space d) : C(Space d, Space d) :=
  ⟨h, h.continuous⟩

noncomputable def scaleHomeo (d : ℕ) (c : ℝ) (hc : 0 < c) : Space d ≃ₜ Space d where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by simp [inv_smul_smul₀ hc.ne']
  right_inv x := by simp [smul_inv_smul₀ hc.ne']
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹

noncomputable def transHomeo (d : ℕ) (p : Space d) : Space d ≃ₜ Space d :=
  Homeomorph.addRight p

section HomLemmas

variable {d : ℕ} {V : Type} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
variable {f : (Space d ≃ₜ Space d) → V}

omit [TopologicalSpace V] [T2Space V] in
lemma hom_refl (hf : ∀ h k, f (h.trans k) = f h + f k) :
    f (Homeomorph.refl (Space d)) = 0 := by
  have h : f (.refl _) = f (.refl _) + f (.refl _) := hf (.refl _) (.refl _)
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

omit [TopologicalSpace V] [T2Space V] in
lemma hom_conj (hf : ∀ h k, f (h.trans k) = f h + f k) (s h : Space d ≃ₜ Space d) :
    f (s.symm.trans (h.trans s)) = f h := by
  have hs : f s.symm + f s = 0 := by
    rw [← hf, Homeomorph.symm_trans_self, hom_refl hf]
  rw [hf, hf, add_comm (f h) (f s), ← add_assoc, hs, zero_add]

lemma hom_eq_zero_of_tendsto_id
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (g : ℕ → Space d ≃ₜ Space d) (h : Space d ≃ₜ Space d)
    (hfg : ∀ n, f (g n) = f h)
    (hlim : ∀ K : Set (Space d), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ K, dist (g n x) x < ε) :
    f h = 0 := by
  have hct : Tendsto (fun n => toCMap (g n)) atTop (𝓝 (toCMap (.refl (Space d)))) := by
    rw [ContinuousMap.tendsto_compactOpen_iff_forall]
    intro K hK
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlim K hK ε hε] with n hn x
    simpa [toCMap, dist_comm] using hn x.1 x.2
  let : TopologicalSpace (Space d ≃ₜ Space d) := TopologicalSpace.induced toCMap inferInstance
  have hni : Tendsto g atTop (𝓝 (.refl (Space d))) := by
    rw [nhds_induced, tendsto_comap_iff]; exact hct
  have htf : Tendsto (f ∘ g) atTop (𝓝 (f (.refl (Space d)))) :=
    (hfc.tendsto (.refl (Space d))).comp hni
  have htf' : Tendsto (fun _ : ℕ => f h) atTop (𝓝 0) := by
    simpa [Function.comp_def, hfg, hom_refl hf] using htf
  exact tendsto_nhds_unique tendsto_const_nhds htf'

lemma hom_fix_ball
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (h : Space d ≃ₜ Space d) (p : Space d) (r : ℝ) (hr : 0 < r)
    (hfix : ∀ x ∈ ball p r, h x = x) : f h = 0 := by
  let h0 := (transHomeo d p).trans (h.trans (transHomeo d p).symm)
  have hf0 : f h0 = f h := by
    simpa [h0] using hom_conj hf (transHomeo d p).symm h
  have h0fix : ∀ x : Space d, ‖x‖ < r → h0 x = x := by
    intro x hx
    have hxp : x + p ∈ ball p r := by simpa [mem_ball, dist_eq_norm] using hx
    change h (x + p) - p = x
    rw [hfix _ hxp, add_sub_cancel_right]
  let g : ℕ → Space d ≃ₜ Space d := fun n =>
    let s := scaleHomeo d (n + 1 : ℝ) (by positivity)
    s.symm.trans (h0.trans s)
  refine hom_eq_zero_of_tendsto_id hfc hf g h (fun n => (hom_conj hf _ h0).trans hf0) ?_
  intro K hK ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_gt (R / r)
  refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  have hc : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hnr : R < (n + 1 : ℝ) * r := by
    have : R / r < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    rwa [div_lt_iff₀ hr] at this
  have hxn : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR hx
  have hsmall : ‖(n + 1 : ℝ)⁻¹ • x‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_lt_iff₀ hc]
    exact lt_of_le_of_lt hxn hnr
  have hgx : g n x = x := by
    have hg : g n x = (n + 1 : ℝ) • h0 ((n + 1 : ℝ)⁻¹ • x) := by simp [g, scaleHomeo]
    rw [hg, h0fix _ hsmall, smul_inv_smul₀ hc.ne']
  simpa [hgx] using hε

lemma hom_bounded
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (h : Space d ≃ₜ Space d) (M : ℝ) (hM : ∀ x : Space d, ‖h x - x‖ ≤ M) : f h = 0 := by
  let g : ℕ → Space d ≃ₜ Space d := fun n =>
    let s := scaleHomeo d ((n + 1 : ℝ)⁻¹) (by positivity)
    s.symm.trans (h.trans s)
  refine hom_eq_zero_of_tendsto_id hfc hf g h (fun n => hom_conj hf _ h) ?_
  intro K _ ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn x _ => ?_⟩
  have hc : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hd : dist (g n x) x = (n + 1 : ℝ)⁻¹ * ‖h ((n + 1 : ℝ) • x) - (n + 1 : ℝ) • x‖ := by
    have : g n x - x = (n + 1 : ℝ)⁻¹ • (h ((n + 1 : ℝ) • x) - (n + 1 : ℝ) • x) := by
      have hg : g n x = (n + 1 : ℝ)⁻¹ • h ((n + 1 : ℝ) • x) := by
        simp [g, scaleHomeo]
      rw [hg, smul_sub, inv_smul_smul₀ hc.ne']
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  rw [hd, inv_mul_eq_div]
  have h1 : ‖h ((n + 1 : ℝ) • x) - (n + 1 : ℝ) • x‖ ≤ max M 0 :=
    (hM _).trans (le_max_left _ _)
  have h2 : max M 0 < (n + 1 : ℝ) * ε := by
    have : max M 0 / ε < (n + 1 : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    rwa [div_lt_iff₀ hε] at this
  rw [div_lt_iff₀ hc]
  exact lt_of_le_of_lt h1 (by linarith)

lemma hom_agree_ball
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (h g : Space d ≃ₜ Space d) (p : Space d) (r : ℝ) (hr : 0 < r)
    (hag : ∀ x ∈ ball p r, h x = g x) : f h = f g := by
  have hop : IsOpen (g '' ball p r) := g.isOpenMap _ isOpen_ball
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hop (g p) ⟨p, mem_ball_self hr, rfl⟩
  have hz : f (g.symm.trans h) = 0 := by
    refine hom_fix_ball hfc hf _ (g p) δ hδ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hsub hy
    change h (g.symm (g x)) = g x
    rw [g.symm_apply_apply, hag x hx]
  have hgs : f g.symm + f g = 0 := by
    rw [← hf, Homeomorph.symm_trans_self, hom_refl hf]
  rw [hf] at hz
  calc f h = (f g + f g.symm) + f h := by rw [add_comm (f g), hgs, zero_add]
    _ = f g + (f g.symm + f h) := add_assoc _ _ _
    _ = f g := by rw [hz, add_zero]

lemma isOpen_compact_close (K : Set (Space d)) (hK : IsCompact K) (ε : ℝ) (_hε : 0 < ε) :
    IsOpen {φ : C(Space d, Space d) | ∀ x ∈ K, dist (φ x) x < ε} := by
  rw [isOpen_iff_forall_mem_open]
  intro φ₀ hφ₀
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun x => dist (φ₀ x) x) K :=
      (φ₀.continuous.dist continuous_id).continuousOn
    obtain ⟨xm, hxm, hmax⟩ := hK.exists_isMaxOn hne hcont
    set δ := (ε - dist (φ₀ xm) xm) / 2
    have hδ : 0 < δ := by
      have := hφ₀ xm hxm
      dsimp [δ]; linarith
    choose rx hrx hsubx using fun x : Space d =>
      Metric.continuousAt_iff.mp φ₀.continuous.continuousAt (δ / 3) (by positivity)
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x => ball x (rx x))
      (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hrx x)⟩)
    let U : Set C(Space d, Space d) :=
      ⋂ x ∈ F, {φ : C(Space d, Space d) |
        MapsTo φ (K ∩ closedBall x (rx x)) (ball (φ₀ x) (2 * δ / 3))}
    refine ⟨U, ?_, ?_, ?_⟩
    · intro φ hφ y hy
      have hyF := hF hy
      simp only [mem_iUnion, exists_prop] at hyF
      obtain ⟨x, hxF, hyx⟩ := hyF
      have hφx : MapsTo φ (K ∩ closedBall x (rx x)) (ball (φ₀ x) (2 * δ / 3)) :=
        (mem_iInter₂.mp hφ) x hxF
      have h1 : dist (φ y) (φ₀ x) < 2 * δ / 3 :=
        mem_ball.mp (hφx ⟨hy, ball_subset_closedBall hyx⟩)
      have h2 : dist (φ₀ y) (φ₀ x) < δ / 3 := hsubx x (mem_ball.mp hyx)
      have h3 : dist (φ y) (φ₀ y) < δ :=
        calc dist (φ y) (φ₀ y) ≤ dist (φ y) (φ₀ x) + dist (φ₀ x) (φ₀ y) := dist_triangle _ _ _
          _ = dist (φ y) (φ₀ x) + dist (φ₀ y) (φ₀ x) := by rw [dist_comm (φ₀ x)]
          _ < δ := by linarith
      have h4 : dist (φ₀ y) y ≤ dist (φ₀ xm) xm := hmax hy
      calc dist (φ y) y ≤ dist (φ y) (φ₀ y) + dist (φ₀ y) y := dist_triangle _ _ _
        _ < δ + dist (φ₀ xm) xm := by linarith
        _ < ε := by dsimp [δ]; linarith [hφ₀ xm hxm]
    · exact isOpen_biInter_finset fun x _ =>
        ContinuousMap.isOpen_setOfPred_mapsTo (hK.inter_right isClosed_closedBall) isOpen_ball
    · refine mem_iInter₂.mpr fun x _ y hy => mem_ball.mpr ?_
      rcases lt_or_eq_of_le (mem_closedBall.mp hy.2) with hlt | heq
      · linarith [hsubx x hlt]
      · have h2 : ∀ z ∈ ball x (rx x), dist (φ₀ z) (φ₀ x) ≤ δ / 3 :=
          fun z hz => (hsubx x hz).le
        have hycl : y ∈ closure (ball x (rx x)) := by
          rw [closure_ball x (hrx x).ne']; exact mem_closedBall.mpr heq.le
        have hle : dist (φ₀ y) (φ₀ x) ≤ δ / 3 :=
          isClosed_le (φ₀.continuous.dist continuous_const) continuous_const
            |>.closure_subset_iff.mpr h2 hycl
        linarith
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact ⟨univ, fun _ _ x hx => hx.elim, isOpen_univ, mem_univ _⟩

omit [TopologicalSpace V] [T2Space V] in
lemma countable_range_of_local_zero
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (K₀ : Set (Space d)) (hK₀ : IsCompact K₀) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hzero : ∀ h : Space d ≃ₜ Space d, (∀ x ∈ K₀, dist (h x) x < ε₀) → f h = 0) :
    (range f).Countable := by
  have hop0 := isOpen_compact_close K₀ hK₀ ε₀ hε₀
  let W : (Space d ≃ₜ Space d) → Set C(Space d, Space d) := fun g =>
    (ContinuousMap.comp (toCMap g.symm)) ⁻¹' {φ | ∀ x ∈ K₀, dist (φ x) x < ε₀}
  have hWop : ∀ g, IsOpen (W g) := fun g =>
    hop0.preimage (ContinuousMap.continuous_postcomp (toCMap g.symm))
  have hWself : ∀ g, toCMap g ∈ W g := fun g x _ => by
    change dist (g.symm (g x)) x < ε₀
    simpa using hε₀
  have hWeq : ∀ g h, toCMap h ∈ W g → f h = f g := by
    intro g h hmem
    have hz : f (h.trans g.symm) = 0 := hzero _ fun x hx => hmem x hx
    have hgs : f g.symm + f g = 0 := by
      rw [← hf, Homeomorph.symm_trans_self, hom_refl hf]
    rw [hf] at hz
    calc f h = f h + (f g.symm + f g) := by rw [hgs, add_zero]
      _ = (f h + f g.symm) + f g := (add_assoc _ _ _).symm
      _ = f g := by rw [hz, zero_add]
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWop
  refine (hSc.image f).mono ?_
  rintro _ ⟨h, rfl⟩
  have : toCMap h ∈ ⋃ g ∈ S, W g := hSU.symm ▸ mem_iUnion.mpr ⟨h, hWself h⟩
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨g, hgS, hhg⟩ := this
  exact ⟨g, hgS, (hWeq g h hhg).symm⟩

/-! ### Dimension 1 case -/

lemma local_zero_dim1
    {V : Type} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    {f : (Space 1 ≃ₜ Space 1) → V}
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k)
    (h : Space 1 ≃ₜ Space 1)
    (hclose : ∀ x ∈ closedBall (0 : Space 1) 2, dist (h x) x < 1 / 4) :
    f h = 0 := by
  let e : Space 1 ≃ᵢ ℝ :=
    { toFun x := x.ofLp 0
      invFun r := EuclideanSpace.single 0 r
      left_inv x := by ext i; fin_cases i; simp
      right_inv r := by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        simp [dist_eq_norm, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs] }
  have he0 : e 0 = 0 := rfl
  let γ : ℝ → ℝ := fun t => e (h (e.symm t))
  have hγc : Continuous γ := e.continuous.comp (h.continuous.comp e.symm.continuous)
  have hγinj : Injective γ := e.injective.comp (h.injective.comp e.symm.injective)
  have hγd : ∀ t : ℝ, |t| ≤ 2 → |γ t - t| < 1 / 4 := by
    intro t ht
    have hmem : e.symm t ∈ closedBall (0 : Space 1) 2 := by
      rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply, he0, Real.dist_eq, sub_zero]
      exact ht
    have := hclose (e.symm t) hmem
    rwa [← e.dist_eq, e.apply_symm_apply, Real.dist_eq] at this
  have hγ0 : |γ 0| < 1 / 4 := by simpa using hγd 0 (by norm_num)
  have hγ1 : |γ 1 - 1| < 1 / 4 := hγd 1 (by norm_num)
  have h01 : γ 0 < γ 1 := by linarith [abs_lt.mp hγ0, abs_lt.mp hγ1]
  have h12 : γ 1 < γ 0 + 2 := by linarith [abs_lt.mp hγ0, abs_lt.mp hγ1]
  have hmono01 : StrictMonoOn γ (Icc 0 1) := by
    have hgt0 : ∀ t ∈ Ioc (0 : ℝ) 1, γ 0 < γ t := by
      intro t ht
      by_contra hle
      push Not at hle
      have hlt : γ t < γ 0 := lt_of_le_of_ne hle fun heq => ht.1.ne' (hγinj heq)
      have hmem : γ 0 ∈ Icc (γ t) (γ 1) := ⟨hlt.le, h01.le⟩
      obtain ⟨s, hs, hγs⟩ := intermediate_value_Icc ht.2 hγc.continuousOn hmem
      have : s = 0 := hγinj hγs
      linarith [hs.1, ht.1]
    intro a ha b hb hab
    by_contra hle
    push Not at hle
    have hlt : γ b < γ a := lt_of_le_of_ne hle fun heq => hab.ne' (hγinj heq)
    have ha0 : 0 < a := by
      rcases eq_or_lt_of_le ha.1 with rfl | hpos
      · exact absurd (hgt0 b ⟨hab, hb.2⟩) (not_lt.mpr hlt.le)
      · exact hpos
    have hγb0 : γ 0 < γ b := hgt0 b ⟨ha0.trans hab, hb.2⟩
    obtain ⟨s, hs, hγs⟩ := intermediate_value_Icc ha.1 hγc.continuousOn ⟨hγb0.le, hlt.le⟩
    have : s = b := hγinj hγs
    linarith [hs.2]
  let base : ℝ → ℝ := fun u =>
    if u ≤ 1 then γ u else γ 1 + (u - 1) * (γ 0 + 2 - γ 1)
  let Γ : ℝ → ℝ := fun t =>
    let k : ℤ := ⌊t / 2⌋
    2 * (k : ℝ) + base (t - 2 * (k : ℝ))
  have hΓ_step : ∀ t : ℝ, Γ (t + 2) = Γ t + 2 := by
    intro t
    have hdiv : (t + 2) / 2 = t / 2 + 1 := by ring
    simp only [Γ, hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    have hsub : t + 2 - 2 * ((⌊t / 2⌋ : ℝ) + 1) = t - 2 * (⌊t / 2⌋ : ℝ) := by ring
    rw [hsub]; ring
  have hΓ_Ico : ∀ t ∈ Ico (0 : ℝ) 2, Γ t = base t := by
    intro t ht
    have hfl : ⌊t / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [Γ, hfl]
  have hΓ_Icc : ∀ t ∈ Icc (0 : ℝ) 2, Γ t = base t := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hΓ_Ico t ⟨ht.1, hlt⟩
    · have : Γ 2 = Γ 0 + 2 := by simpa using hΓ_step 0
      rw [this, hΓ_Ico 0 ⟨le_rfl, by norm_num⟩]
      simp only [base, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
        show ¬((2 : ℝ) ≤ 1) by norm_num]
      ring
  have hbase_cont : Continuous base := by
    refine Continuous.if_le hγc (by continuity) continuous_id continuous_const fun u hu => ?_
    subst hu; ring
  have hΓ_shift : ∀ (k : ℤ) (t : ℝ), Γ (t + 2 * (k : ℝ)) = Γ t + 2 * (k : ℝ) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have : t + 2 * (((n : ℤ) + 1 : ℤ) : ℝ) = (t + 2 * ((n : ℤ) : ℝ)) + 2 := by push_cast; ring
      rw [this, hΓ_step, ih]; push_cast; ring
    | pred n ih =>
      intro t
      have h1 := hΓ_step (t + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
      have h2 : t + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = t + 2 * ((-(n : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h2, ih] at h1; push_cast at h1 ⊢; linarith
  have hΓ_cont : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let k : ℤ := ⌊t₀ / 2⌋
    have hu0 : t₀ - 2 * (k : ℝ) ∈ Ico (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le (t₀ / 2)], by linarith [Int.lt_floor_add_one (t₀ / 2)]⟩
    rcases eq_or_lt_of_le hu0.1 with heq | hpos
    · have hfn : ∀ᶠ t in 𝓝 t₀, Γ t =
          if t ≤ t₀ then 2 * ((k - 1 : ℤ) : ℝ) + base (t - 2 * ((k - 1 : ℤ) : ℝ))
          else 2 * (k : ℝ) + base (t - 2 * (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith)
          (show t₀ < t₀ + 1 by linarith)] with t ht
        split_ifs with hle
        · have hm : t - 2 * ((k - 1 : ℤ) : ℝ) ∈ Icc (0 : ℝ) 2 := by
            push_cast; constructor <;> linarith [ht.1]
          have := hΓ_shift (k - 1) (t - 2 * ((k - 1 : ℤ) : ℝ))
          rw [sub_add_cancel, hΓ_Icc _ hm] at this; linarith
        · have hm : t - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 2 := by
            constructor <;> linarith [ht.2]
          have := hΓ_shift k (t - 2 * (k : ℝ))
          rw [sub_add_cancel, hΓ_Icc _ hm] at this; linarith
      refine ContinuousAt.congr ?_ (hfn.mono fun _ h => h.symm)
      refine (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_).continuousAt
      intro t ht
      have ht' : t = t₀ := ht
      rw [ht']
      have h2 : t₀ - 2 * ((k - 1 : ℤ) : ℝ) = 2 := by push_cast; linarith
      have h0 : t₀ - 2 * (k : ℝ) = 0 := by linarith
      rw [h2, h0]
      simp only [base, show ¬((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte,
        show (0 : ℝ) ≤ 1 by norm_num]
      push_cast; ring
    · have hfn : ∀ᶠ t in 𝓝 t₀, Γ t = 2 * (k : ℝ) + base (t - 2 * (k : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (show 2 * (k : ℝ) < t₀ by linarith)
          (show t₀ < 2 * (k : ℝ) + 2 by linarith [hu0.2])] with t ht
        have hm : t - 2 * (k : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have := hΓ_shift k (t - 2 * (k : ℝ))
        rw [sub_add_cancel, hΓ_Ico _ hm] at this; linarith
      exact ((continuous_const.add (hbase_cont.comp (continuous_id.sub continuous_const))).continuousAt).congr
        (hfn.mono fun _ h => h.symm)
  have hbase_mono : StrictMonoOn base (Icc 0 2) := by
    intro a ha b hb hab
    simp only [base]
    split_ifs with ha1 hb1 hb1
    · exact hmono01 ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab
    · have h1 : γ a ≤ γ 1 :=
        (eq_or_lt_of_le ha1).elim (fun h => by rw [h]) fun h => (hmono01 ⟨ha.1, ha1⟩ ⟨by norm_num, le_rfl⟩ h).le
      have h2 : 0 < (b - 1) * (γ 0 + 2 - γ 1) := mul_pos (by linarith) (by linarith)
      linarith
    · linarith
    · have : (a - 1) * (γ 0 + 2 - γ 1) < (b - 1) * (γ 0 + 2 - γ 1) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
  have hΓ_mono : StrictMono Γ := by
    intro a b hab
    let ka : ℤ := ⌊a / 2⌋
    let kb : ℤ := ⌊b / 2⌋
    have hua : a - 2 * (ka : ℝ) ∈ Ico (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le (a / 2)], by linarith [Int.lt_floor_add_one (a / 2)]⟩
    have hub : b - 2 * (kb : ℝ) ∈ Ico (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le (b / 2)], by linarith [Int.lt_floor_add_one (b / 2)]⟩
    have hkakb : ka ≤ kb := Int.floor_mono (by linarith)
    have hGa : Γ a = 2 * (ka : ℝ) + base (a - 2 * (ka : ℝ)) := rfl
    have hGb : Γ b = 2 * (kb : ℝ) + base (b - 2 * (kb : ℝ)) := rfl
    rw [hGa, hGb]
    rcases eq_or_lt_of_le hkakb with heq | hlt
    · have hk' : (ka : ℝ) = (kb : ℝ) := by exact_mod_cast heq
      have hlt' : a - 2 * (ka : ℝ) < b - 2 * (kb : ℝ) := by linarith
      linarith [hbase_mono ⟨hua.1, hua.2.le⟩ ⟨hub.1, hub.2.le⟩ hlt']
    · have h1 : base (a - 2 * (ka : ℝ)) < base 2 :=
        hbase_mono ⟨hua.1, hua.2.le⟩ ⟨by norm_num, le_rfl⟩ hua.2
      have h2 : base 0 ≤ base (b - 2 * (kb : ℝ)) :=
        (eq_or_lt_of_le hub.1).elim (fun h => by rw [← h]) fun h =>
          (hbase_mono ⟨le_rfl, by norm_num⟩ ⟨hub.1, hub.2.le⟩ h).le
      have hb2 : base 2 = base 0 + 2 := by
        simp only [base, show ¬((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte,
          show (0 : ℝ) ≤ 1 by norm_num]; ring
      have hk1 : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast hlt
      linarith
  have hΓ_bdd : ∀ t : ℝ, |Γ t - t| ≤ 4 := by
    intro t
    let k : ℤ := ⌊t / 2⌋
    let u := t - 2 * (k : ℝ)
    have hu : u ∈ Ico (0 : ℝ) 2 :=
      ⟨by linarith [Int.floor_le (t / 2)], by linarith [Int.lt_floor_add_one (t / 2)]⟩
    have hGt : Γ t - t = base u - u := by
      have := hΓ_shift k u
      dsimp [u] at this ⊢
      rw [sub_add_cancel, hΓ_Ico _ hu] at this; linarith
    rw [hGt]
    have hlo : base 0 ≤ base u :=
      (eq_or_lt_of_le hu.1).elim (fun h => by rw [← h]) fun h =>
        (hbase_mono ⟨le_rfl, by norm_num⟩ ⟨hu.1, hu.2.le⟩ h).le
    have hhi : base u ≤ base 2 :=
      (hbase_mono ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2).le
    have hb0 : base 0 = γ 0 := by simp [base]
    have hb2 : base 2 = γ 0 + 2 := by
      simp only [base, show ¬((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte]; ring
    rw [abs_le]; constructor <;> linarith [abs_lt.mp hγ0, hu.1, hu.2]
  have hΓ_surj : Surjective Γ := by
    intro y
    have ha : Γ (y - 5) ≤ y := by linarith [(abs_le.mp (hΓ_bdd (y - 5))).2]
    have hb : y ≤ Γ (y + 5) := by linarith [(abs_le.mp (hΓ_bdd (y + 5))).1]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : y - 5 ≤ y + 5) hΓ_cont.continuousOn ⟨ha, hb⟩
    exact ⟨t, ht⟩
  let gR : ℝ ≃ₜ ℝ := (hΓ_mono.orderIsoOfSurjective Γ hΓ_surj).toHomeomorph
  let g : Space 1 ≃ₜ Space 1 := e.toHomeomorph.trans (gR.trans e.symm.toHomeomorph)
  have hfg0 : f g = 0 := by
    refine hom_bounded hfc hf g 4 fun x => ?_
    rw [← dist_eq_norm, ← e.dist_eq]
    change dist (e (e.symm (Γ (e x)))) (e x) ≤ 4
    rw [e.apply_symm_apply, Real.dist_eq]
    exact hΓ_bdd (e x)
  have hfg : f h = f g := by
    refine hom_agree_ball hfc hf h g (e.symm (1 / 2)) (1 / 4) (by norm_num) fun x hx => ?_
    have htx : |e x - 1 / 2| < 1 / 4 := by
      have := mem_ball.mp hx
      rwa [← e.dist_eq, e.apply_symm_apply, Real.dist_eq] at this
    have hu : e x ∈ Ico (0 : ℝ) 2 := ⟨by linarith [abs_lt.mp htx], by linarith [abs_lt.mp htx]⟩
    have h1 : e x ≤ 1 := by linarith [abs_lt.mp htx]
    change h x = e.symm (Γ (e x))
    rw [hΓ_Ico _ hu]
    simp only [base, h1, ↓reduceIte, γ, e.symm_apply_apply]
  exact hfg.trans hfg0

end HomLemmas

/-! ### Section 2: Explicit all-dimension punctured n-torus immersion -/

noncomputable def ferryG (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  - ∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j), Real.sin (θ j)

noncomputable def ferryR (d : ℕ) (θ : Fin d → ℝ) : ℕ → ℝ
  | 0 => 2 + ferryG d θ
  | k + 1 =>
    if hk : k < d then ferryR d θ k * Real.sin (θ ⟨k, hk⟩) + (4 : ℝ) ^ (k + 1)
    else ferryR d θ k

noncomputable def ferryMap (d : ℕ) (θ : Fin d → ℝ) : Space d :=
  WithLp.toLp 2 fun k : Fin d => ferryR d θ k.1 * Real.cos (θ k)

lemma abs_ferryG_le (d : ℕ) (θ : Fin d → ℝ) : |ferryG d θ| ≤ 1 / 3 := by
  unfold ferryG
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k : Fin d,
      |(4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j), Real.sin (θ j)| ≤
      (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) := by
    intro k
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  have hsum : ∀ m : ℕ, 3 * ∑ i ∈ Finset.range m, (4 : ℝ) ^ ((i : ℤ) - (m : ℤ)) =
      1 - (1 / 4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 : ∑ i ∈ Finset.range m, (4 : ℝ) ^ ((i : ℤ) - ((m + 1 : ℕ) : ℤ)) =
          (1 / 4 : ℝ) * ∑ i ∈ Finset.range m, (4 : ℝ) ^ ((i : ℤ) - (m : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (i : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 + ((i : ℤ) - (m : ℤ)) := by omega
        rw [this, zpow_add₀ (by norm_num)]
        norm_num
      have h2 : (4 : ℝ) ^ ((m : ℤ) - ((m + 1 : ℕ) : ℤ)) = 1 / 4 := by
        have : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by omega
        rw [this]; norm_num
      rw [h1, h2]
      have : 3 * ((1 / 4 : ℝ) * ∑ i ∈ Finset.range m, (4 : ℝ) ^ ((i : ℤ) - (m : ℤ))) =
          (1 / 4 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) := by linarith
      rw [this, pow_succ]; ring
  have hfin : ∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) =
      ∑ i ∈ Finset.range d, (4 : ℝ) ^ ((i : ℤ) - (d : ℤ)) :=
    Finset.sum_bij (fun (k : Fin d) _ => k.1) (fun k _ => Finset.mem_range.mpr k.2)
      (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hfin]
  have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ d := by positivity
  linarith [hsum d]

lemma ferryR_bounds (d : ℕ) (θ : Fin d → ℝ) :
    ∀ k : ℕ, 1 ≤ ferryR d θ k ∧ ferryR d θ k ≤ 2 * (4 : ℝ) ^ k + 1 := by
  intro k
  induction k with
  | zero =>
    simp only [ferryR, pow_zero, mul_one]
    have := abs_le.mp (abs_ferryG_le d θ)
    constructor <;> linarith
  | succ k ih =>
    simp only [ferryR]
    split_ifs with hk
    · have hs := Real.abs_sin_le_one (θ ⟨k, hk⟩)
      have hmul : |ferryR d θ k * Real.sin (θ ⟨k, hk⟩)| ≤ 2 * (4 : ℝ) ^ k + 1 := by
        rw [abs_mul, abs_of_pos (by linarith [ih.1])]
        exact (mul_le_of_le_one_right (by linarith [ih.1]) hs).trans ih.2
      have habs := abs_le.mp hmul
      have hk1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      constructor <;> linarith
    · refine ⟨ih.1, ih.2.trans ?_⟩
      have : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      linarith

lemma hasFDerivAt_sin_coord {d : ℕ} (m : Fin d) (θ : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ => Real.sin (x m))
      (Real.cos (θ m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m) θ := by
  exact (Real.hasDerivAt_sin (θ m)).comp_hasFDerivAt θ
    (f := fun x : Fin d → ℝ => x m)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m).hasFDerivAt

lemma hasFDerivAt_cos_coord {d : ℕ} (m : Fin d) (θ : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ => Real.cos (x m))
      ((-Real.sin (θ m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m) θ := by
  exact (Real.hasDerivAt_cos (θ m)).comp_hasFDerivAt θ
    (f := fun x : Fin d → ℝ => x m)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m).hasFDerivAt

lemma hasFDerivAt_ferryG (d : ℕ) (θ : Fin d → ℝ) :
    HasFDerivAt (ferryG d)
      (- ∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) •
        ∑ m ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
          ((∏ j ∈ (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m, Real.sin (θ j)) *
            Real.cos (θ m)) • ContinuousLinearMap.proj (R := ℝ) m) θ := by
  have hsum : HasFDerivAt
      (fun x : Fin d → ℝ => ∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j), Real.sin (x j))
      (∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) •
        ∑ m ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
          ((∏ j ∈ (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m, Real.sin (θ j)) *
            Real.cos (θ m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m) θ := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have hp : HasFDerivAt (fun x : Fin d → ℝ =>
          ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j), Real.sin (x j))
        (∑ m ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
          (∏ j ∈ (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m, Real.sin (θ j)) •
            (Real.cos (θ m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m)) θ :=
      HasFDerivAt.finsetProd (fun m _ => hasFDerivAt_sin_coord m θ)
    simpa only [smul_smul, Finset.smul_sum, smul_eq_mul] using
      hp.const_mul ((4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)))
  exact hsum.neg

lemma ferryMap_fderiv_injective (d : ℕ) (θ : Fin d → ℝ)
    (hS : ∃ i : Fin d, Real.sin (θ i) = 0) :
    Injective (fderiv ℝ (ferryMap d) θ) := by
  have hG := hasFDerivAt_ferryG d θ
  have hR : ∀ k : ℕ, DifferentiableAt ℝ (fun x => ferryR d x k) θ := by
    intro k
    induction k with
    | zero => exact (differentiableAt_const 2).add hG.differentiableAt
    | succ k ih =>
      change DifferentiableAt ℝ (fun x => if hk : k < d then _ else _) θ
      split_ifs with hk
      · exact (ih.mul (Real.differentiable_sin.differentiableAt.comp θ
          (differentiableAt_apply (𝕜 := ℝ) (⟨k, hk⟩ : Fin d) θ))).add (differentiableAt_const _)
      · exact ih
  intro v u hvu
  suffices ∀ w : Fin d → ℝ, fderiv ℝ (ferryMap d) θ w = 0 → w = 0 by
    exact sub_eq_zero.mp (this (v - u) (by rw [map_sub, hvu, sub_self]))
  intro w hw
  let dr : ℕ → ℝ := fun k => fderiv ℝ (fun x => ferryR d x k) θ w
  have hdr0 : dr 0 = fderiv ℝ (ferryG d) θ w := by
    have : HasFDerivAt (fun x => ferryR d x 0) _ θ := (hasFDerivAt_const (2 : ℝ) θ).add hG
    simp [dr, this.fderiv, hG.fderiv]
  have hdr_succ : ∀ k : Fin d, dr (k.1 + 1) =
      dr k.1 * Real.sin (θ k) + ferryR d θ k.1 * Real.cos (θ k) * w k := by
    intro k
    have h1 := (hR k.1).hasFDerivAt
    have h2 := hasFDerivAt_sin_coord k θ
    have h3 : HasFDerivAt (fun x => ferryR d x (k.1 + 1)) _ θ :=
      ((h1.mul h2).add (hasFDerivAt_const ((4 : ℝ) ^ (k.1 + 1)) θ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [ferryR, k.2])
    simp only [dr, h3.fderiv, add_apply, add_zero, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hfk : ∀ k : Fin d, dr k.1 * Real.cos (θ k) - ferryR d θ k.1 * Real.sin (θ k) * w k = 0 := by
    intro k
    have h1 := (hR k.1).hasFDerivAt
    have h2 := hasFDerivAt_cos_coord k θ
    have h3 := h1.mul h2
    let hclm : Space d →L[ℝ] ℝ := EuclideanSpace.proj k
    have hfm : DifferentiableAt ℝ (ferryMap d) θ :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.differentiableAt.comp θ
        (differentiableAt_pi.mpr fun j => (hR j.1).mul (hasFDerivAt_cos_coord j θ).differentiableAt)
    have hproj : HasFDerivAt (hclm ∘ ferryMap d)
        (hclm.comp (fderiv ℝ (ferryMap d) θ)) θ :=
      hclm.hasFDerivAt.comp θ hfm.hasFDerivAt
    have heq := h3.unique (hproj.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [hclm, ferryMap]))
    have hwk : hclm (fderiv ℝ (ferryMap d) θ w) = 0 := by rw [hw, map_zero]
    have hval := DFunLike.congr_fun heq w
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hwk] at hval
    change dr k.1 * Real.cos (θ k) - _ = 0
    dsimp only [dr]; linarith
  set c := dr d
  have hdr_eq : ∀ k : ℕ, k ≤ d →
      dr k = c * ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j.1), Real.sin (θ j) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      have : Finset.univ.filter (fun j : Fin d => d ≤ j.1) = ∅ := by
        ext j; simp [Nat.not_le.mpr j.2]
      simp [this, c]
    | of_succ m hm ih =>
      let km : Fin d := ⟨m, hm⟩
      have hsc := Real.sin_sq_add_cos_sq (θ km)
      have hstep : dr m = dr (m + 1) * Real.sin (θ km) := by
        have h1 := hdr_succ km
        have h2 := hfk km
        calc dr m = dr m * (Real.sin (θ km) ^ 2 + Real.cos (θ km) ^ 2) := by rw [hsc, mul_one]
          _ = dr (m + 1) * Real.sin (θ km) +
              (dr m * Real.cos (θ km) - ferryR d θ m * Real.sin (θ km) * w km) * Real.cos (θ km) := by
            rw [h1]; ring
          _ = dr (m + 1) * Real.sin (θ km) := by rw [h2, zero_mul, add_zero]
      have hfil : Finset.univ.filter (fun j : Fin d => m ≤ j.1) =
          insert km (Finset.univ.filter (fun j : Fin d => m + 1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, km]; omega
      have hnmem : km ∉ Finset.univ.filter (fun j : Fin d => m + 1 ≤ j.1) := by simp [km]
      rw [hstep, ih, hfil, Finset.prod_insert hnmem]; ring
  have hw_eq : ∀ k : Fin d, w k = (c / ferryR d θ k.1) *
      (Real.cos (θ k) * ∏ j ∈ Finset.univ.filter (fun j : Fin d => k < j), Real.sin (θ j)) := by
    intro k
    have hrpos : 0 < ferryR d θ k.1 := lt_of_lt_of_le zero_lt_one (ferryR_bounds d θ k.1).1
    have hsc := Real.sin_sq_add_cos_sq (θ k)
    have hrw : ferryR d θ k.1 * w k = dr (k.1 + 1) * Real.cos (θ k) := by
      have h1 := hdr_succ k
      have h2 := hfk k
      calc ferryR d θ k.1 * w k
          = ferryR d θ k.1 * w k * (Real.sin (θ k) ^ 2 + Real.cos (θ k) ^ 2) := by rw [hsc, mul_one]
        _ = dr (k.1 + 1) * Real.cos (θ k) -
            (dr k.1 * Real.cos (θ k) - ferryR d θ k.1 * Real.sin (θ k) * w k) * Real.sin (θ k) := by
          rw [h1]; ring
        _ = dr (k.1 + 1) * Real.cos (θ k) := by rw [h2, zero_mul, sub_zero]
    have hfil : Finset.univ.filter (fun j : Fin d => k.1 + 1 ≤ j.1) =
        Finset.univ.filter (fun j : Fin d => k < j) := by
      ext j; simp [← Fin.val_fin_lt]
    rw [div_mul_eq_mul_div, eq_div_iff hrpos.ne']
    calc w k * ferryR d θ k.1 = ferryR d θ k.1 * w k := mul_comm _ _
      _ = dr (k.1 + 1) * Real.cos (θ k) := hrw
      _ = _ := by rw [hdr_eq (k.1 + 1) k.2, hfil]; ring
  -- Pick largest M with sin (θ M) = 0
  let Z := Finset.univ.filter (fun i : Fin d => Real.sin (θ i) = 0)
  have hZne : Z.Nonempty := by obtain ⟨i, hi⟩ := hS; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let M := Z.max' hZne
  have hM0 : Real.sin (θ M) = 0 := (Finset.mem_filter.mp (Finset.max'_mem Z hZne)).2
  have hMgt : ∀ j : Fin d, M < j → Real.sin (θ j) ≠ 0 := by
    intro j hj h0
    exact not_le.mpr hj (Finset.le_max' Z j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
  have hdr0_zero : dr 0 = 0 := by
    rw [hdr_eq 0 (Nat.zero_le d)]
    refine mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero ?_ hM0))
    simp
  let Q : Fin d → ℝ := fun m =>
    Real.cos (θ m) * ∏ j ∈ Finset.univ.filter (fun j : Fin d => m < j), Real.sin (θ j)
  let B : Fin d → ℝ := fun m =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => k ≤ m),
      (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)
  have hB_pos : ∀ m : Fin d, 0 < B m := by
    intro m
    have hmem : m ∈ Finset.univ.filter (fun k : Fin d => k ≤ m) := by simp
    dsimp only [B]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hm_term : (4 : ℝ) ^ ((m.1 : ℤ) - (d : ℤ)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin d => m ≤ j ∧ j < m), Real.sin (θ j) =
        (4 : ℝ) ^ ((m.1 : ℤ) - (d : ℤ)) := by
      have : Finset.univ.filter (fun j : Fin d => m ≤ j ∧ j < m) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_lt]; exact id
      simp [this]
    rw [hm_term]
    have hrest : |∑ k ∈ (Finset.univ.filter (fun k : Fin d => k ≤ m)).erase m,
        (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)| ≤
        (1 / 3 : ℝ) * (4 : ℝ) ^ ((m.1 : ℤ) - (d : ℤ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ k ∈ (Finset.univ.filter (fun k : Fin d => k ≤ m)).erase m,
          |(4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)| ≤
          (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) := by
        intro k _
        rw [abs_mul, abs_of_pos (by positivity)]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [Finset.abs_prod]
        exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_sin_le_one _)
      refine (Finset.sum_le_sum h1).trans ?_
      have h2 : ∑ k ∈ (Finset.univ.filter (fun k : Fin d => k ≤ m)).erase m,
          (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) ≤
          ∑ i ∈ Finset.range m.1, (4 : ℝ) ^ ((i : ℤ) - (d : ℤ)) := by
        have hinj : ∀ k ∈ (Finset.univ.filter (fun k : Fin d => k ≤ m)).erase m,
            k.1 ∈ Finset.range m.1 := by
          intro k hk
          exact Finset.mem_range.mpr (lt_of_le_of_ne
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
            (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)))
        calc _ = ∑ i ∈ ((Finset.univ.filter (fun k : Fin d => k ≤ m)).erase m).image Fin.val,
              (4 : ℝ) ^ ((i : ℤ) - (d : ℤ)) :=
              (Finset.sum_image fun a _ b _ h => Fin.ext h).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hinj) (fun _ _ _ => by positivity)
      refine h2.trans ?_
      have h3 : ∑ i ∈ Finset.range m.1, (4 : ℝ) ^ ((i : ℤ) - (d : ℤ)) =
          (4 : ℝ) ^ ((m.1 : ℤ) - (d : ℤ)) *
            ∑ i ∈ Finset.range m.1, (4 : ℝ) ^ ((i : ℤ) - (m.1 : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [h3, mul_comm (1 / 3 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (4 : ℝ) ^ ((i : ℤ) - (n : ℤ)) ≤ 1 / 3 := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [Finset.sum_range_succ]
          have hs1 : ∑ i ∈ Finset.range n, (4 : ℝ) ^ ((i : ℤ) - ((n + 1 : ℕ) : ℤ)) =
              (1 / 4 : ℝ) * ∑ i ∈ Finset.range n, (4 : ℝ) ^ ((i : ℤ) - (n : ℤ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            have : (i : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 + ((i : ℤ) - (n : ℤ)) := by omega
            rw [this, zpow_add₀ (by norm_num)]; norm_num
          have hs2 : (4 : ℝ) ^ ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 / 4 := by
            have : (n : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 := by omega
            rw [this]; norm_num
          rw [hs1, hs2]; linarith
      exact hgeom m.1
    have hpm : (0 : ℝ) < (4 : ℝ) ^ ((m.1 : ℤ) - (d : ℤ)) := by positivity
    linarith [(abs_le.mp hrest).1]
  have hsum_eq : fderiv ℝ (ferryG d) θ w = - c * ∑ m : Fin d, (B m / ferryR d θ m.1) * Q m ^ 2 := by
    rw [hG.fderiv]
    simp only [neg_apply, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [neg_mul, neg_inj, Finset.mul_sum]
    have hterm : ∀ k m : Fin d, k ≤ m →
        (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
          ((∏ j ∈ (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m, Real.sin (θ j)) *
            Real.cos (θ m) * w m) =
        c * (((4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)) /
          ferryR d θ m.1 * Q m ^ 2) := by
      intro k m hkm
      have herase : (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m =
          Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m) ∪
          Finset.univ.filter (fun j : Fin d => m < j) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        exact ⟨fun ⟨hne, hkj⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨hkj, h⟩) id,
          fun h => h.elim (fun ⟨hkj, hjm⟩ => ⟨hjm.ne, hkj⟩) fun hmj => ⟨hmj.ne', hkm.trans hmj.le⟩⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m))
          (Finset.univ.filter (fun j : Fin d => m < j)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; exact not_lt.mpr h1.2.le h2
      rw [herase, Finset.prod_union hdisj, hw_eq m]
      dsimp only [Q]; ring
    calc ∑ k : Fin d, (4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
            ∑ m ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
              (∏ j ∈ (Finset.univ.filter (fun j : Fin d => k ≤ j)).erase m, Real.sin (θ j)) *
                Real.cos (θ m) * w m
        = ∑ k : Fin d, ∑ m : Fin d, if k ≤ m then
            c * (((4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)) /
              ferryR d θ m.1 * Q m ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_congr rfl fun m hm => hterm k m (Finset.mem_filter.mp hm).2
      _ = ∑ m : Fin d, ∑ k : Fin d, if k ≤ m then
            c * (((4 : ℝ) ^ ((k.1 : ℤ) - (d : ℤ)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j ∧ j < m), Real.sin (θ j)) /
              ferryR d θ m.1 * Q m ^ 2) else 0 := Finset.sum_comm
      _ = ∑ m : Fin d, c * (B m / ferryR d θ m.1 * Q m ^ 2) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          dsimp only [B]
          rw [Finset.sum_div, Finset.sum_mul]
  have hS_pos : 0 < ∑ m : Fin d, (B m / ferryR d θ m.1) * Q m ^ 2 := by
    refine Finset.sum_pos' (fun m _ => ?_) ⟨M, Finset.mem_univ M, ?_⟩
    · have hr : 0 < ferryR d θ m.1 := lt_of_lt_of_le zero_lt_one (ferryR_bounds d θ m.1).1
      exact mul_nonneg (div_nonneg (hB_pos m).le hr.le) (sq_nonneg _)
    · have hr : 0 < ferryR d θ M.1 := lt_of_lt_of_le zero_lt_one (ferryR_bounds d θ M.1).1
      have hcos : Real.cos (θ M) ≠ 0 := by
        intro hc0
        have := Real.sin_sq_add_cos_sq (θ M)
        rw [hM0, hc0] at this; norm_num at this
      have hQM : Q M ≠ 0 := mul_ne_zero hcos
        (Finset.prod_ne_zero_iff.mpr fun j hj => hMgt j (Finset.mem_filter.mp hj).2)
      exact mul_pos (div_pos (hB_pos M) hr) (sq_pos_of_ne_zero hQM)
  have hc0 : c = 0 := by
    rw [hdr0_zero, hsum_eq, neg_mul] at hdr0
    exact (mul_eq_zero.mp (neg_eq_zero.mp hdr0.symm)).resolve_right hS_pos.ne'
  ext k; simp [hw_eq k, hc0]

/-! ### Punctured torus immersion α, global chart at 0, and pullback -/

noncomputable def latVec (d : ℕ) (m : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 fun i => 2 * Real.pi * (m i : ℝ)

noncomputable def pStar (d : ℕ) : Space d :=
  WithLp.toLp 2 fun _ => Real.pi

lemma latVec_zero (d : ℕ) : latVec d 0 = 0 := by
  ext i; simp [latVec]

lemma latVec_add (d : ℕ) (m₁ m₂ : Fin d → ℤ) :
    latVec d (m₁ + m₂) = latVec d m₁ + latVec d m₂ := by
  ext i; simp [latVec]; ring

lemma latVec_sub (d : ℕ) (m₁ m₂ : Fin d → ℤ) :
    latVec d (m₁ - m₂) = latVec d m₁ - latVec d m₂ := by
  ext i; simp [latVec]; ring

lemma norm_latVec_ge_two_pi {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) :
    2 * Real.pi ≤ ‖latVec d m‖ := by
  have ⟨i, hi⟩ : ∃ i, m i ≠ 0 := Function.ne_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 : 2 * Real.pi ≤ ‖(latVec d m).ofLp i‖ := by
    simp only [latVec, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_right Real.two_pi_pos.le h1
  exact h2.trans (PiLp.norm_apply_le (latVec d m) i)

lemma pi_le_norm_sub_pStar {d : ℕ} (hd : 0 < d) (m : Fin d → ℤ) :
    Real.pi ≤ ‖(0 : Space d) - (pStar d + latVec d m)‖ := by
  let i₀ : Fin d := ⟨0, hd⟩
  have h1 : Real.pi ≤ ‖((0 : Space d) - (pStar d + latVec d m)).ofLp i₀‖ := by
    change Real.pi ≤ |0 - (Real.pi + 2 * Real.pi * (m i₀ : ℝ))|
    rw [zero_sub, abs_neg]
    rcases lt_or_ge (m i₀) 0 with hm | hm
    · have hle1 : (m i₀ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      have hnp : Real.pi + 2 * Real.pi * (m i₀ : ℝ) ≤ 0 := by nlinarith [Real.pi_pos, hle1]
      rw [abs_of_nonpos hnp]; nlinarith [Real.pi_pos, hle1]
    · have hge0 : (0 : ℝ) ≤ (m i₀ : ℝ) := Int.cast_nonneg_iff.mpr hm
      have hnn : 0 ≤ Real.pi + 2 * Real.pi * (m i₀ : ℝ) := by nlinarith [Real.pi_pos, hge0]
      rw [abs_of_nonneg hnn]; nlinarith [Real.pi_pos, hge0]
  exact h1.trans (PiLp.norm_apply_le _ i₀)

lemma norm_le_sum_ofLp {d : ℕ} (x : Space d) : ‖x‖ ≤ ∑ i : Fin d, ‖x.ofLp i‖ := by
  have hx : x = ∑ i : Fin d, EuclideanSpace.single i (x.ofLp i) := by ext j; simp
  calc ‖x‖ = ‖∑ i : Fin d, EuclideanSpace.single i (x.ofLp i)‖ := congr_arg norm hx
    _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (x.ofLp i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, ‖x.ofLp i‖ := Finset.sum_congr rfl fun i _ => by simp [PiLp.norm_single]

lemma contDiff_coord {d : ℕ} (j : Fin d) : ContDiff ℝ 1 (fun x : Fin d → ℝ => x j) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff

lemma continuous_ofLp {d : ℕ} (j : Fin d) : Continuous (fun x : Space d => x.ofLp j) :=
  continuous_apply j |>.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous

noncomputable def ferrySpace (d : ℕ) (θ : Space d) : Space d :=
  ferryMap d θ.ofLp

lemma contDiff_ferrySpace (d : ℕ) : ContDiff ℝ 1 (ferrySpace d) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ 1 (fun x : Fin d → ℝ => ∏ j ∈ s, Real.sin (x j)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ 1 fun _ : Fin d → ℝ => (1 : ℝ))
    | insert j s hj ih =>
      have : (fun x : Fin d → ℝ => ∏ i ∈ insert j s, Real.sin (x i)) =
          fun x => Real.sin (x j) * ∏ i ∈ s, Real.sin (x i) :=
        funext fun x => Finset.prod_insert hj
      rw [this]; exact (Real.contDiff_sin.comp (contDiff_coord j)).mul ih
  have hG : ContDiff ℝ 1 (ferryG d) :=
    ContDiff.neg <| ContDiff.sum fun k _ => contDiff_const.mul (hprod _)
  have hR : ∀ k : ℕ, ContDiff ℝ 1 (fun x : Fin d → ℝ => ferryR d x k) := fun k => by
    induction k with
    | zero => exact contDiff_const.add hG
    | succ k ih =>
      by_cases hk : k < d
      · have hfn : (fun x : Fin d → ℝ => ferryR d x (k + 1)) =
            fun x => ferryR d x k * Real.sin (x ⟨k, hk⟩) + (4 : ℝ) ^ (k + 1) :=
          funext fun x => dif_pos hk
        rw [hfn]; exact (ih.mul (Real.contDiff_sin.comp (contDiff_coord ⟨k, hk⟩))).add contDiff_const
      · have hfn : (fun x : Fin d → ℝ => ferryR d x (k + 1)) = fun x => ferryR d x k :=
          funext fun x => dif_neg hk
        rw [hfn]; exact ih
  have hM : ContDiff ℝ 1 (ferryMap d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp <|
      contDiff_pi.mpr fun k => (hR k.1).mul (Real.contDiff_cos.comp (contDiff_coord k))
  exact hM.comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff

lemma ferrySpace_periodic (d : ℕ) (θ : Space d) (m : Fin d → ℤ) :
    ferrySpace d (θ + latVec d m) = ferrySpace d θ := by
  have hsin : ∀ j : Fin d, Real.sin ((θ + latVec d m).ofLp j) = Real.sin (θ.ofLp j) := fun j => by
    change Real.sin (θ.ofLp j + 2 * Real.pi * (m j : ℝ)) = Real.sin (θ.ofLp j)
    rw [mul_comm (2 * Real.pi)]; exact Real.sin_add_int_mul_two_pi (θ.ofLp j) (m j)
  have hcos : ∀ j : Fin d, Real.cos ((θ + latVec d m).ofLp j) = Real.cos (θ.ofLp j) := fun j => by
    change Real.cos (θ.ofLp j + 2 * Real.pi * (m j : ℝ)) = Real.cos (θ.ofLp j)
    rw [mul_comm (2 * Real.pi)]; exact Real.cos_add_int_mul_two_pi (θ.ofLp j) (m j)
  have hG : ferryG d (θ + latVec d m).ofLp = ferryG d θ.ofLp := by
    unfold ferryG; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; exact Finset.prod_congr rfl fun j _ => hsin j
  have hR : ∀ k, ferryR d (θ + latVec d m).ofLp k = ferryR d θ.ofLp k := fun k => by
    induction k with
    | zero => exact congr_arg (2 + ·) hG
    | succ k ih =>
      simp only [ferryR]; split_ifs with hk
      · rw [ih, hsin ⟨k, hk⟩]
      · exact ih
  ext k; change ferryR d _ k.1 * Real.cos _ = ferryR d _ k.1 * Real.cos _
  rw [hR k.1, hcos k]

noncomputable def cleOfInjective {d : ℕ} (L : Space d →L[ℝ] Space d) (hL : Injective L) :
    Space d ≃L[ℝ] Space d :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv

lemma exists_ferry_collar (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : Space d,
      (∃ i : Fin d, ∃ m : ℤ, |θ.ofLp i - 2 * Real.pi * (m : ℝ)| < η) →
      Injective (fderiv ℝ (ferrySpace d) θ) := by
  have hopen : IsOpen {θ : Space d | Injective (fderiv ℝ (ferrySpace d) θ)} := by
    rw [Metric.isOpen_iff]
    intro θ₀ hθ₀
    let e := cleOfInjective (fderiv ℝ (ferrySpace d) θ₀) hθ₀
    have hcf : Continuous (fderiv ℝ (ferrySpace d)) :=
      (contDiff_ferrySpace d).continuous_fderiv one_ne_zero
    have hpos : (0 : ℝ) < 1 / (‖(e.symm : Space d →L[ℝ] Space d)‖ + 1) := by positivity
    obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hcf.continuousAt _ hpos
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    have hlt : ‖fderiv ℝ (ferrySpace d) θ - fderiv ℝ (ferrySpace d) θ₀‖ <
        1 / (‖(e.symm : Space d →L[ℝ] Space d)‖ + 1) := by
      simpa [dist_eq_norm] using hsub hθ
    intro u₁ u₂ hu
    suffices ∀ v : Space d, fderiv ℝ (ferrySpace d) θ v = 0 → v = 0 from
      sub_eq_zero.mp (this (u₁ - u₂) (by rw [map_sub, hu, sub_self]))
    intro v hv
    have hv0 : e.symm ((fderiv ℝ (ferrySpace d) θ₀ - fderiv ℝ (ferrySpace d) θ) v) = v := by
      have h1 : (fderiv ℝ (ferrySpace d) θ) v = 0 := hv
      simp only [sub_apply, h1, sub_zero]
      exact e.symm_apply_apply v
    have hnorm : ‖v‖ ≤ (‖(e.symm : Space d →L[ℝ] Space d)‖ /
        (‖(e.symm : Space d →L[ℝ] Space d)‖ + 1)) * ‖v‖ := by
      calc ‖v‖ = ‖e.symm ((fderiv ℝ (ferrySpace d) θ₀ - fderiv ℝ (ferrySpace d) θ) v)‖ := by
            rw [hv0]
        _ ≤ ‖(e.symm : Space d →L[ℝ] Space d)‖ *
            (‖fderiv ℝ (ferrySpace d) θ₀ - fderiv ℝ (ferrySpace d) θ‖ * ‖v‖) :=
            ((e.symm : Space d →L[ℝ] Space d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ _ := by
            rw [norm_sub_rev, ← mul_assoc, div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)) (norm_nonneg _)
    by_contra hne
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hfrac : ‖(e.symm : Space d →L[ℝ] Space d)‖ /
        (‖(e.symm : Space d →L[ℝ] Space d)‖ + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith [mul_lt_of_lt_one_left hvp hfrac]
  have hS_sub : ∀ θ : Space d, (∃ i : Fin d, θ.ofLp i = 0) →
      Injective (fderiv ℝ (ferrySpace d) θ) := by
    intro θ ⟨i, hi⟩
    let L := (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv
    have hd : DifferentiableAt ℝ (ferryMap d) θ.ofLp :=
      ((contDiff_ferrySpace d).differentiable one_ne_zero θ).comp θ.ofLp L.symm.differentiableAt
        |>.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    have hfd : fderiv ℝ (ferrySpace d) θ = (fderiv ℝ (ferryMap d) θ.ofLp).comp L.toContinuousLinearMap :=
      (hd.hasFDerivAt.comp θ L.hasFDerivAt).fderiv
    rw [hfd]
    exact (ferryMap_fderiv_injective d θ.ofLp ⟨i, by simp [hi]⟩).comp L.injective
  let Z : Set (Space d) :=
    {θ | (∀ j : Fin d, θ.ofLp j ∈ Icc (-Real.pi) Real.pi) ∧ ∃ i : Fin d, θ.ofLp i = 0}
  have hZc : IsCompact Z := by
    have hbdd : Bornology.IsBounded Z := isBounded_iff_forall_norm_le.mpr ⟨∑ _ : Fin d, Real.pi, fun θ hθ =>
      (norm_le_sum_ofLp θ).trans <| by
        simpa [abs_le] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          abs_le.mpr (hθ.1 j)⟩
    have hcl : IsClosed Z := by
      have : Z = (⋂ j : Fin d, (fun θ : Space d => θ.ofLp j) ⁻¹' Icc (-Real.pi) Real.pi) ∩
          ⋃ i : Fin d, {θ : Space d | θ.ofLp i = 0} := by ext θ; simp [Z]
      rw [this]
      exact (isClosed_iInter fun j => isClosed_Icc.preimage (continuous_ofLp j)).inter
        (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_ofLp i) continuous_const)
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  by_cases hZne : Z.Nonempty
  · choose rx hrx hsubx using fun θ : Z => Metric.isOpen_iff.mp hopen θ.1 (hS_sub θ.1 θ.2.2)
    obtain ⟨F, hF⟩ := hZc.elim_finite_subcover (fun θ : Z => ball θ.1 (rx θ / 2))
      (fun _ => isOpen_ball)
      (fun θ hθ => mem_iUnion.mpr ⟨⟨θ, hθ⟩, mem_ball_self (half_pos (hrx ⟨θ, hθ⟩))⟩)
    have hFne : F.Nonempty := by
      obtain ⟨θ, hθ⟩ := hZne
      have h1 := hF hθ; simp only [mem_iUnion, exists_prop] at h1
      obtain ⟨z, hz, _⟩ := h1; exact ⟨z, hz⟩
    refine ⟨F.inf' hFne fun z => rx z / 2, (Finset.lt_inf'_iff hFne).mpr fun z _ => half_pos (hrx z), ?_⟩
    intro θ ⟨i, mi, hmi⟩
    let m : Fin d → ℤ := fun j => if j = i then mi else ⌊(θ.ofLp j + Real.pi) / (2 * Real.pi)⌋
    let θ' : Space d := θ - latVec d m
    have hper : fderiv ℝ (ferrySpace d) θ' = fderiv ℝ (ferrySpace d) θ := by
      have hfn : (fun x => ferrySpace d (x + latVec d (-m))) = ferrySpace d :=
        funext fun x => ferrySpace_periodic d x (-m)
      have h1 : fderiv ℝ (fun x => ferrySpace d (x + latVec d (-m))) θ =
          fderiv ℝ (ferrySpace d) (θ + latVec d (-m)) :=
        fderiv_comp_add_right (latVec d (-m))
      have h2 : θ + latVec d (-m) = θ' := by
        ext j; simp [θ', latVec]; ring
      rw [← h2, ← h1, hfn]
    rw [← hper]
    let z₀ : Space d := WithLp.toLp 2 fun j => if j = i then 0 else θ'.ofLp j
    by_cases hz₀ : z₀ ∈ Z
    · have hzF := hF hz₀; simp only [mem_iUnion, exists_prop] at hzF
      obtain ⟨z, hz, hdz⟩ := hzF
      refine hsubx z ?_
      have hd1 : dist θ' z₀ = |θ.ofLp i - 2 * Real.pi * (mi : ℝ)| := by
        have : θ' - z₀ = EuclideanSpace.single i (θ.ofLp i - 2 * Real.pi * (mi : ℝ)) := by
          ext j; simp only [PiLp.sub_apply, z₀, θ', latVec, m, PiLp.single_apply]
          split_ifs with hji <;> [subst hji; skip] <;> simp
        rw [dist_eq_norm, this, PiLp.norm_single, Real.norm_eq_abs]
      have hd2 : dist θ' z₀ < rx z / 2 := lt_of_lt_of_le (hd1 ▸ hmi) (Finset.inf'_le _ hz)
      exact mem_ball.mpr ((dist_triangle θ' z₀ z.1).trans_lt (by linarith [mem_ball.mp hdz]))
    · exfalso; refine hz₀ ⟨fun j => ?_, i, by simp [z₀]⟩
      simp only [z₀]; split_ifs with hji
      · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      · simp only [θ', PiLp.sub_apply, latVec, m, hji, ↓reduceIte]
        set kj : ℤ := ⌊(θ.ofLp j + Real.pi) / (2 * Real.pi)⌋
        have h1 : (kj : ℝ) * (2 * Real.pi) ≤ θ.ofLp j + Real.pi :=
          (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
        have h2 : θ.ofLp j + Real.pi < ((kj : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
  · refine ⟨1, zero_lt_one, fun θ ⟨i, _, _⟩ => False.elim (hZne ⟨0, fun _ => ?_, i, rfl⟩)⟩
    change (0 : ℝ) ∈ Icc (-Real.pi) Real.pi
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

noncomputable def sqFun (t : ℝ) : ℝ := t - (1 / 2 : ℝ) * Real.sin t

lemma contDiff_sqIter (N : ℕ) : ContDiff ℝ 1 (sqFun^[N]) := by
  induction N with
  | zero => exact contDiff_id
  | succ N ih =>
    rw [Function.iterate_succ']
    exact (contDiff_id.sub (contDiff_const.mul Real.contDiff_sin)).comp ih

lemma deriv_sqIter_pos (N : ℕ) (t : ℝ) : 0 < deriv (sqFun^[N]) t := by
  have h1 : ∀ s, HasDerivAt sqFun (1 - (1 / 2 : ℝ) * Real.cos s) s := fun s =>
    (hasDerivAt_id s).sub ((Real.hasDerivAt_sin s).const_mul (1 / 2 : ℝ))
  have h1p : ∀ s, 0 < 1 - (1 / 2 : ℝ) * Real.cos s := fun s => by
    linarith [(abs_le.mp (Real.abs_cos_le_one s)).2]
  induction N generalizing t with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ']
    have hdN : HasDerivAt (sqFun^[N]) (deriv (sqFun^[N]) t) t :=
      ((contDiff_sqIter N).differentiable one_ne_zero t).hasDerivAt
    rw [((h1 _).comp t hdN).deriv]
    exact mul_pos (h1p _) (ih t)

lemma sqFun_strictMono : StrictMono sqFun := fun a b hab => by
  have h1 : |Real.sin b - Real.sin a| ≤ |b - a| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have hs : |Real.sin ((b - a) / 2)| ≤ |(b - a) / 2| := by
      set t := (b - a) / 2
      have ht : 0 < t := by dsimp [t]; linarith
      rw [abs_of_pos ht]
      rcases le_or_gt t Real.pi with hpi | hpi
      · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.le hpi)]
        exact Real.sin_le ht.le
      · exact (Real.abs_sin_le_one t).trans (by linarith [Real.two_le_pi])
    have hc : |Real.cos ((b + a) / 2)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : 2 * |(b - a) / 2| = |b - a| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
    nlinarith [abs_nonneg (Real.sin ((b - a) / 2)), abs_nonneg ((b - a) / 2)]
  rw [abs_of_pos (sub_pos.mpr hab)] at h1
  dsimp [sqFun]; linarith [(abs_le.mp h1).2]

lemma sqIter_strictMono (N : ℕ) : StrictMono (sqFun^[N]) :=
  sqFun_strictMono.iterate N

lemma sqIter_zero (N : ℕ) : sqFun^[N] 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ', Function.comp_apply, ih]; simp [sqFun]

lemma sqIter_pi (N : ℕ) : sqFun^[N] Real.pi = Real.pi := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ', Function.comp_apply, ih]; simp [sqFun]

lemma sqIter_periodic (N : ℕ) (t : ℝ) (m : ℤ) :
    sqFun^[N] (t + 2 * Real.pi * (m : ℝ)) = sqFun^[N] t + 2 * Real.pi * (m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Function.iterate_succ', Function.comp_apply, ih, sqFun]
    have : Real.sin (sqFun^[N] t + 2 * Real.pi * (m : ℝ)) = Real.sin (sqFun^[N] t) := by
      simp [mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]
    rw [this]; ring

lemma sqIter_neg (N : ℕ) (t : ℝ) : sqFun^[N] (-t) = -sqFun^[N] t := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Function.iterate_succ_apply', ih, sqFun, Real.sin_neg]; ring

lemma exists_sqIter_small (a η : ℝ) (ha : a ∈ Ioo 0 Real.pi) (hη : 0 < η) :
    ∃ N : ℕ, sqFun^[N] a < η := by
  have hnn : ∀ n : ℕ, 0 ≤ sqFun^[n] a := fun n =>
    sqIter_zero n ▸ (sqIter_strictMono n).monotone ha.1.le
  have hanti : Antitone fun n : ℕ => sqFun^[n] a :=
    antitone_nat_of_succ_le fun n => by
      have hle : sqFun^[n] a ≤ Real.pi :=
        sqIter_pi n ▸ (sqIter_strictMono n).monotone ha.2.le
      rw [Function.iterate_succ', Function.comp_apply, sqFun]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (hnn n) hle]
  have hbdd : BddBelow (range fun n : ℕ => sqFun^[n] a) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩; exact hnn n
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun n => sqFun^[n] a) atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciInf hanti hbdd⟩
  have hL0 : 0 ≤ L := ge_of_tendsto' hL hnn
  have hLa : L ≤ a := le_of_tendsto' hL fun n => by simpa using hanti (Nat.zero_le n)
  have hfix : sqFun L = L := by
    have h1 : Tendsto (fun n => sqFun^[n + 1] a) atTop (𝓝 (sqFun L)) :=
      (((continuous_id.sub (continuous_const.mul Real.continuous_sin)).tendsto L).comp hL).congr
        fun n => (Function.iterate_succ_apply' sqFun n a).symm
    have h2 : Tendsto (fun n => sqFun^[n + 1] a) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    exact tendsto_nhds_unique h1 h2
  have hsin : Real.sin L = 0 := by simp [sqFun] at hfix; linarith
  have hLz : L = 0 := by
    by_contra hne
    exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hL0 (Ne.symm hne))
      (lt_of_le_of_lt hLa ha.2)).ne'
  rw [hLz] at hL
  exact ((tendsto_order.mp hL).2 η hη).exists

noncomputable def alphaMap (d N : ℕ) (θ : Space d) : Space d :=
  ferrySpace d (WithLp.toLp 2 fun i => sqFun^[N] (θ.ofLp i))

lemma exists_alpha_immersion (d : ℕ) (hd : 0 < d) :
    ∃ α : Space d → Space d, ContDiff ℝ 1 α ∧
      (∀ θ m, α (θ + latVec d m) = α θ) ∧
      (∀ θ, (∀ m : Fin d → ℤ, (1 / 5 : ℝ) ≤ ‖θ - (pStar d + latVec d m)‖) →
        Injective (fderiv ℝ α θ)) := by
  obtain ⟨η, hη, hferry⟩ := exists_ferry_collar d
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmargin : 1 / (10 * (d : ℝ)) < Real.pi := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have h2 : 1 / (10 * (d : ℝ)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith [Real.two_le_pi]
  obtain ⟨N, hN⟩ := exists_sqIter_small (Real.pi - 1 / (10 * (d : ℝ))) η
    ⟨by linarith, by linarith [div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 10) hdpos)]⟩ hη
  let S : Space d → Space d := fun θ => WithLp.toLp 2 fun i => sqFun^[N] (θ.ofLp i)
  have hSc : ContDiff ℝ 1 S :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff.comp <|
      contDiff_pi.mpr fun i => (contDiff_sqIter N).comp ((contDiff_coord i).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff)
  refine ⟨alphaMap d N, (contDiff_ferrySpace d).comp hSc, ?_, ?_⟩
  · intro θ m
    have : S (θ + latVec d m) = S θ + latVec d m := by
      ext i; simp [S, latVec, sqIter_periodic]
    change ferrySpace d (S (θ + latVec d m)) = ferrySpace d (S θ)
    rw [this, ferrySpace_periodic]
  · intro θ hθ
    have hSinj : Injective (fderiv ℝ S θ) := by
      intro u v huv
      ext i
      have hdi : HasFDerivAt (fun x : Space d => (S x).ofLp i)
          (deriv (sqFun^[N]) (θ.ofLp i) • (EuclideanSpace.proj i : Space d →L[ℝ] ℝ)) θ :=
        ((contDiff_sqIter N).differentiable one_ne_zero (θ.ofLp i)).hasDerivAt.comp_hasFDerivAt θ
          ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ)).hasFDerivAt
      have hci : HasFDerivAt (fun x : Space d => (S x).ofLp i)
          ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ).comp (fderiv ℝ S θ)) θ :=
        ((EuclideanSpace.proj i : Space d →L[ℝ] ℝ)).hasFDerivAt.comp θ (hSc.differentiable one_ne_zero θ).hasFDerivAt
      have heq := hdi.unique hci
      have h1 : deriv (sqFun^[N]) (θ.ofLp i) * u.ofLp i = (fderiv ℝ S θ u).ofLp i :=
        DFunLike.congr_fun heq u
      have h2 : deriv (sqFun^[N]) (θ.ofLp i) * v.ofLp i = (fderiv ℝ S θ v).ofLp i :=
        DFunLike.congr_fun heq v
      rw [huv] at h1
      exact mul_left_cancel₀ (deriv_sqIter_pos N (θ.ofLp i)).ne' (h1.trans h2.symm)
    have hfd : fderiv ℝ (alphaMap d N) θ = (fderiv ℝ (ferrySpace d) (S θ)).comp (fderiv ℝ S θ) :=
      fderiv_comp θ ((contDiff_ferrySpace d).differentiable one_ne_zero (S θ))
        (hSc.differentiable one_ne_zero θ)
    rw [hfd]
    refine (hferry (S θ) ?_).comp hSinj
    let m₀ : Fin d → ℤ := fun j => ⌊θ.ofLp j / (2 * Real.pi)⌋
    have hex : ∃ i : Fin d, 1 / (10 * (d : ℝ)) ≤
        |θ.ofLp i - (Real.pi + 2 * Real.pi * (m₀ i : ℝ))| := by
      by_contra hall; push Not at hall
      have hlt : ‖θ - (pStar d + latVec d m₀)‖ ≤ 1 / 10 := by
        refine (norm_le_sum_ofLp _).trans ?_
        have hsum : ∑ i : Fin d, ‖(θ - (pStar d + latVec d m₀)).ofLp i‖ ≤
            ∑ _ : Fin d, 1 / (10 * (d : ℝ)) :=
          Finset.sum_le_sum fun i _ => by
            simpa [pStar, latVec, add_comm Real.pi, Real.norm_eq_abs] using (hall i).le
        refine hsum.trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdpos.ne']
      linarith [hθ m₀]
    obtain ⟨i, hi⟩ := hex
    have hu0 : 0 ≤ θ.ofLp i - 2 * Real.pi * (m₀ i : ℝ) := by
      have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ.ofLp i / (2 * Real.pi)))
      linarith
    have hu1 : θ.ofLp i - 2 * Real.pi * (m₀ i : ℝ) < 2 * Real.pi := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ.ofLp i / (2 * Real.pi)))
      linarith
    rcases le_total (θ.ofLp i - 2 * Real.pi * (m₀ i : ℝ)) Real.pi with hle | hge
    · refine ⟨i, m₀ i, ?_⟩
      set u := θ.ofLp i - 2 * Real.pi * (m₀ i : ℝ)
      have hu_hi : u ≤ Real.pi - 1 / (10 * (d : ℝ)) := by
        have : Real.pi - u ≥ 1 / (10 * (d : ℝ)) := by
          have hsub : θ.ofLp i - (Real.pi + 2 * Real.pi * (m₀ i : ℝ)) = -(Real.pi - u) := by
            dsimp [u]; ring
          rw [hsub, abs_neg, abs_of_nonneg (by linarith)] at hi; exact hi
        linarith
      have hsu : (S θ).ofLp i - 2 * Real.pi * (m₀ i : ℝ) = sqFun^[N] u := by
        have := sqIter_periodic N u (m₀ i)
        have heq : u + 2 * Real.pi * (m₀ i : ℝ) = θ.ofLp i := by dsimp [u]; ring
        rw [heq] at this; change sqFun^[N] (θ.ofLp i) - _ = _; linarith
      rw [hsu, abs_of_nonneg]
      · exact lt_of_le_of_lt ((sqIter_strictMono N).monotone hu_hi) hN
      · exact sqIter_zero N ▸ (sqIter_strictMono N).monotone hu0
    · refine ⟨i, m₀ i + 1, ?_⟩
      set v := θ.ofLp i - 2 * Real.pi * ((m₀ i + 1 : ℤ) : ℝ)
      have hv_neg : v < 0 := by dsimp [v]; push_cast; linarith
      have hv_lo : -(Real.pi - 1 / (10 * (d : ℝ))) ≤ v := by
        have hsub : θ.ofLp i - (Real.pi + 2 * Real.pi * (m₀ i : ℝ)) = v + Real.pi := by
          dsimp [v]; push_cast; ring
        have hnn : 0 ≤ v + Real.pi := by dsimp [v]; push_cast; linarith
        rw [hsub, abs_of_nonneg hnn] at hi; linarith
      have hsv : (S θ).ofLp i - 2 * Real.pi * ((m₀ i + 1 : ℤ) : ℝ) = sqFun^[N] v := by
        have := sqIter_periodic N v (m₀ i + 1)
        have heq : v + 2 * Real.pi * ((m₀ i + 1 : ℤ) : ℝ) = θ.ofLp i := by dsimp [v]; ring
        rw [heq] at this; change sqFun^[N] (θ.ofLp i) - _ = _; linarith
      rw [hsv, show v = -(-v) by ring, sqIter_neg, abs_neg, abs_of_pos]
      · exact lt_of_le_of_lt ((sqIter_strictMono N).monotone (by linarith)) hN
      · exact sqIter_zero N ▸ sqIter_strictMono N (show 0 < -v by linarith)

lemma global_chart_at_zero {d : ℕ} {α : Space d → Space d}
    (hα : ContDiff ℝ 1 α) (hinj : Injective (fderiv ℝ α 0)) :
    ∃ (Ψ : Space d ≃ₜ Space d) (δ : ℝ), 0 < δ ∧ ∀ x ∈ ball (0 : Space d) δ, Ψ x = α x := by
  let e₀ := cleOfInjective (fderiv ℝ α 0) hinj
  have hstrict : HasStrictFDerivAt α (fderiv ℝ α 0) 0 :=
    (hα.contDiffAt).hasStrictFDerivAt one_ne_zero
  let γ : Space d → Space d := fun x => e₀.symm (α x - α 0) - x
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγs : HasStrictFDerivAt γ (0 : Space d →L[ℝ] Space d) 0 := by
    have h1 : HasStrictFDerivAt (fun x => e₀.symm (α x - α 0))
        (ContinuousLinearMap.id ℝ (Space d)) 0 := by
      have hcomp : e₀.symm.toContinuousLinearMap.comp (fderiv ℝ α 0) = .id ℝ (Space d) :=
        ContinuousLinearMap.ext fun v => e₀.symm_apply_apply v
      rw [← hcomp]
      exact e₀.symm.hasStrictFDerivAt.comp 0 (hstrict.sub_const (α 0))
    have h2 := h1.sub (hasStrictFDerivAt_id 0)
    rw [sub_self] at h2; exact h2
  have hlo : (fun p : Space d × Space d => γ p.1 - γ p.2) =o[𝓝 (0, 0)]
      (fun p : Space d × Space d => p.1 - p.2) := by
    simpa using (hasStrictFDerivAt_iff_isLittleO.mp hγs)
  obtain ⟨r, hr, hlip⟩ := Metric.eventually_nhds_iff.mp (hlo.bound (show (0 : ℝ) < 1 / 8 by norm_num))
  set δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hγlip : ∀ x y, ‖x‖ ≤ δ → ‖y‖ ≤ δ → ‖γ x - γ y‖ ≤ (1 / 8 : ℝ) * ‖x - y‖ := by
    have hlip' : ∀ p : Space d × Space d, dist p (0, 0) < r → ‖γ p.1 - γ p.2‖ ≤ (1 / 8 : ℝ) * ‖p.1 - p.2‖ :=
      fun p hp => hlip hp
    intro x y hx hy
    refine hlip' (x, y) ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (lt_of_le_of_lt hx (half_lt_self hr)) (lt_of_le_of_lt hy (half_lt_self hr))
  have hγn : ∀ x, ‖x‖ ≤ δ → ‖γ x‖ ≤ (1 / 8 : ℝ) * ‖x‖ := fun x hx => by
    simpa [hγ0] using hγlip x 0 hx (by rw [norm_zero]; exact hδ.le)
  let cut : ℝ → ℝ := fun t => max 0 (min 1 (2 - 2 * t / δ))
  have hcut_bdd : ∀ t, 0 ≤ cut t ∧ cut t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcut_one : ∀ t, t ≤ δ / 2 → cut t = 1 := fun t ht => by
    have : 1 ≤ 2 - 2 * t / δ := by rw [le_sub_comm, div_le_iff₀ hδ]; linarith
    simp [cut, min_eq_left this]
  have hcut_zero : ∀ t, δ ≤ t → cut t = 0 := fun t ht => by
    have : 2 - 2 * t / δ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hδ]; linarith
    simp [cut, min_eq_right (this.trans zero_le_one), max_eq_left this]
  have hcut_lip : ∀ s t, |cut s - cut t| ≤ (2 / δ) * |s - t| := by
    intro s t
    have h1 : |min 1 (2 - 2 * s / δ) - min 1 (2 - 2 * t / δ)| ≤
        |(2 - 2 * s / δ) - (2 - 2 * t / δ)| := by
      simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self ((2 - 2 * s / δ) - (2 - 2 * t / δ)), neg_abs_le ((2 - 2 * s / δ) - (2 - 2 * t / δ))]
    have h2 : |cut s - cut t| ≤ |min 1 (2 - 2 * s / δ) - min 1 (2 - 2 * t / δ)| := by
      simp only [cut, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (min 1 (2 - 2 * s / δ) - min 1 (2 - 2 * t / δ)), neg_abs_le (min 1 (2 - 2 * s / δ) - min 1 (2 - 2 * t / δ))]
    refine (h2.trans h1).trans (le_of_eq ?_)
    have : (2 - 2 * s / δ) - (2 - 2 * t / δ) = -(2 / δ) * (s - t) := by ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
  let g : Space d → Space d := fun x => cut ‖x‖ • γ x
  have hg_lip_norm : ∀ x y : Space d, ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    have hcore : ∀ x y : Space d, ‖x‖ ≤ δ → ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x y hx
      by_cases hy : ‖y‖ ≤ δ
      · have hsplit : g x - g y = cut ‖x‖ • (γ x - γ y) + (cut ‖x‖ - cut ‖y‖) • γ y := by
          simp [g, sub_smul, smul_sub]
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hcut_bdd ‖x‖).1]
        have t1 : cut ‖x‖ * ‖γ x - γ y‖ ≤ (1 / 8 : ℝ) * ‖x - y‖ :=
          (mul_le_of_le_one_left (norm_nonneg _) (hcut_bdd ‖x‖).2).trans (hγlip x y hx hy)
        have t2 : |cut ‖x‖ - cut ‖y‖| * ‖γ y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
          calc |cut ‖x‖ - cut ‖y‖| * ‖γ y‖
              ≤ ((2 / δ) * |‖x‖ - ‖y‖|) * ((1 / 8 : ℝ) * δ) :=
                mul_le_mul (hcut_lip _ _) ((hγn y hy).trans (by linarith))
                  (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) * |‖x‖ - ‖y‖| := by field_simp [hδ.ne']; ring
            _ ≤ (1 / 4 : ℝ) * ‖x - y‖ :=
                mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by norm_num)
        linarith [norm_nonneg (x - y)]
      · push Not at hy
        have hgy : g y = 0 := by simp [g, hcut_zero ‖y‖ hy.le]
        rw [hgy, sub_zero]
        have hcuty : cut ‖y‖ = 0 := hcut_zero ‖y‖ hy.le
        calc ‖g x‖ = |cut ‖x‖ - cut ‖y‖| * ‖γ x‖ := by
              rw [hcuty, sub_zero, norm_smul, Real.norm_eq_abs]
          _ ≤ ((2 / δ) * |‖x‖ - ‖y‖|) * ((1 / 8 : ℝ) * δ) :=
              mul_le_mul (hcut_lip _ _) ((hγn x hx).trans (by linarith))
                (norm_nonneg _) (by positivity)
          _ = (1 / 4 : ℝ) * |‖x‖ - ‖y‖| := by field_simp [hδ.ne']; ring
          _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
              linarith [abs_norm_sub_norm_le x y, norm_nonneg (x - y)]
    intro x y
    by_cases hx : ‖x‖ ≤ δ
    · exact hcore x y hx
    · by_cases hy : ‖y‖ ≤ δ
      · rw [norm_sub_rev, norm_sub_rev x y]; exact hcore y x hy
      · push Not at hx hy
        simp [g, hcut_zero ‖x‖ hx.le, hcut_zero ‖y‖ hy.le, norm_nonneg]
  have hcon : ∀ y : Space d, ContractingWith (1 / 2 : NNReal) (fun x => y - g x) := fun y =>
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ => by
      have heq : dist (y - g x₁) (y - g x₂) = ‖g x₁ - g x₂‖ := by
        rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      rw [heq, dist_eq_norm]; exact hg_lip_norm x₁ x₂⟩
  let Hfun : Space d → Space d := fun x => x + g x
  let Hinv : Space d → Space d := fun y => (hcon y).fixedPoint (fun x => y - g x)
  have hright : ∀ y, Hfun (Hinv y) = y := fun y => by
    have hfp : y - g (Hinv y) = Hinv y := (hcon y).fixedPoint_isFixedPt
    change Hinv y + g (Hinv y) = y
    calc Hinv y + g (Hinv y) = (y - g (Hinv y)) + g (Hinv y) := by rw [hfp]
      _ = y := sub_add_cancel _ _
  have hleft : ∀ x, Hinv (Hfun x) = x := fun x =>
    ((hcon (Hfun x)).fixedPoint_unique (show Hfun x - g x = x from add_sub_cancel_right x (g x))).symm
  have hHcont : Continuous Hfun :=
    continuous_id.add (LipschitzWith.of_dist_le_mul (K := (1 / 2 : NNReal)) fun x y => by
      simpa [dist_eq_norm] using hg_lip_norm x y).continuous
  have hHinv_cont : Continuous Hinv := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun y₁ y₂ => ?_).continuous
    have h1 := hg_lip_norm (Hinv y₁) (Hinv y₂)
    have h2 : Hinv y₁ - Hinv y₂ = (y₁ - y₂) - (g (Hinv y₁) - g (Hinv y₂)) := by
      have e1 := hright y₁; have e2 := hright y₂
      dsimp [Hfun] at e1 e2
      calc Hinv y₁ - Hinv y₂ = (Hinv y₁ + g (Hinv y₁)) - (Hinv y₂ + g (Hinv y₂)) -
            (g (Hinv y₁) - g (Hinv y₂)) := by abel
        _ = _ := by rw [e1, e2]
    have h3 : ‖Hinv y₁ - Hinv y₂‖ ≤ ‖y₁ - y₂‖ + ‖g (Hinv y₁) - g (Hinv y₂)‖ := by
      rw [h2]; exact norm_sub_le _ _
    simp only [dist_eq_norm, NNReal.coe_ofNat]; linarith
  let H : Space d ≃ₜ Space d := ⟨⟨Hfun, Hinv, hleft, hright⟩, hHcont, hHinv_cont⟩
  refine ⟨H.trans (e₀.toHomeomorph.trans (transHomeo d (α 0))), δ / 2, half_pos hδ, fun x hx => ?_⟩
  have hxn : ‖x‖ ≤ δ / 2 := (by simpa using mem_ball.mp hx : ‖x‖ < δ / 2).le
  change e₀ (x + cut ‖x‖ • γ x) + α 0 = α x
  rw [hcut_one ‖x‖ hxn, one_smul]
  simp [γ, e₀.apply_symm_apply]

lemma pullback_punctured_torus {d : ℕ} (hd : 0 < d) {α : Space d → Space d}
    (hα : ContDiff ℝ 1 α) (hper : ∀ θ m, α (θ + latVec d m) = α θ)
    (himm : ∀ θ, (∀ m : Fin d → ℤ, (1 / 5 : ℝ) ≤ ‖θ - (pStar d + latVec d m)‖) →
      Injective (fderiv ℝ α θ))
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ (K₀ : Set (Space d)) (ε₀ : ℝ), IsCompact K₀ ∧ 0 < ε₀ ∧
      ∀ h : Space d ≃ₜ Space d, (∀ y ∈ K₀, dist (h y) y < ε₀) →
        let U := {θ : Space d | ∀ m : Fin d → ℤ, (1 / 5 : ℝ) < ‖θ - (pStar d + latVec d m)‖}
        ∃ φ : Space d → Space d,
          (∀ θ ∈ U, α (φ θ) = h (α θ)) ∧
          (∀ θ ∈ U, ‖φ θ - θ‖ < min τ (1 / 100)) ∧
          (∀ θ ∈ U, ∀ m, φ (θ + latVec d m) = φ θ + latVec d m) ∧
          ContinuousOn φ U ∧ InjOn φ U ∧
          (∀ W, IsOpen W → W ⊆ U → IsOpen (φ '' W)) := by
  classical
  let P : Set (Space d) :=
    {θ | ∀ m : Fin d → ℤ, (1 / 5 : ℝ) ≤ ‖θ - (pStar d + latVec d m)‖}
  let Q₀ : Set (Space d) :=
    {θ ∈ P | ∀ i : Fin d, θ.ofLp i ∈ Icc 0 (2 * Real.pi)}
  have hQ₀c : IsCompact Q₀ := by
    have hbdd : Bornology.IsBounded Q₀ := isBounded_iff_forall_norm_le.mpr
      ⟨∑ _ : Fin d, 2 * Real.pi, fun θ hθ => (norm_le_sum_ofLp θ).trans <|
        Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hθ.2 i).1]; exact (hθ.2 i).2⟩
    have hcl : IsClosed Q₀ := by
      have : Q₀ = (⋂ m : Fin d → ℤ, {θ : Space d | (1 / 5 : ℝ) ≤ ‖θ - (pStar d + latVec d m)‖}) ∩
          ⋂ i : Fin d, (fun θ : Space d => θ.ofLp i) ⁻¹' Icc 0 (2 * Real.pi) := by
        ext θ; simp [Q₀, P]
      rw [this]
      exact (isClosed_iInter fun m => isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm).inter
        (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_ofLp i))
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have h0Q : (0 : Space d) ∈ Q₀ :=
    ⟨fun m => (by linarith [Real.two_le_pi] : (1 / 5 : ℝ) ≤ Real.pi).trans (pi_le_norm_sub_pStar hd m),
     fun _ => ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  have hloc : ∀ θ : Q₀, ∃ (e : OpenPartialHomeomorph (Space d) (Space d)) (r : ℝ),
      0 < r ∧ closedBall θ.1 (2 * r) ⊆ e.source ∧ (∀ x ∈ e.source, e x = α x) := by
    intro θ
    let c := cleOfInjective (fderiv ℝ α θ.1) (himm θ.1 θ.2.1)
    have hs : HasStrictFDerivAt α (c : Space d →L[ℝ] Space d) θ.1 :=
      hα.contDiffAt.hasStrictFDerivAt one_ne_zero
    let e := hs.toOpenPartialHomeomorph α
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp e.open_source θ.1 (hs.mem_toOpenPartialHomeomorph_source)
    refine ⟨e, R / 3, by positivity, fun x hx => hsub ?_, fun x _ => rfl⟩
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))
  choose eloc rloc hrloc hsubloc heqloc using hloc
  obtain ⟨F, hF⟩ := hQ₀c.elim_finite_subcover (fun θ : Q₀ => ball θ.1 (rloc θ))
    (fun _ => isOpen_ball) (fun θ hθ => mem_iUnion.mpr ⟨⟨θ, hθ⟩, mem_ball_self (hrloc ⟨θ, hθ⟩)⟩)
  have hFne : F.Nonempty := by
    have := hF h0Q; simp only [mem_iUnion, exists_prop] at this
    obtain ⟨z, hz, _⟩ := this; exact ⟨z, hz⟩
  let ρ := F.inf' hFne rloc
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun z _ => hrloc z
  let mOf : Space d → (Fin d → ℤ) := fun z i => ⌊z.ofLp i / (2 * Real.pi)⌋
  have hPshift : ∀ z ∈ P, ∀ m, z + latVec d m ∈ P := fun z hz m m' => by
    have : z + latVec d m - (pStar d + latVec d m') =
        z - (pStar d + latVec d (m' - m)) := by rw [latVec_sub]; abel
    rw [this]; exact hz (m' - m)
  have hmodQ : ∀ z ∈ P, z - latVec d (mOf z) ∈ Q₀ := fun z hz => by
    have hneg : -latVec d (mOf z) = latVec d (-mOf z) := by ext i; simp [latVec]
    refine ⟨by simpa [sub_eq_add_neg, hneg] using hPshift z hz (-mOf z), fun i => ?_⟩
    simp only [PiLp.sub_apply, latVec, mOf]
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (z.ofLp i / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (z.ofLp i / (2 * Real.pi)))
    exact ⟨by linarith, by linarith⟩
  have hchart : ∀ z ∈ P, ∃ q ∈ F, ball (z - latVec d (mOf z)) ρ ⊆ (eloc q).source := by
    intro z hz
    have hq := hF (hmodQ z hz); simp only [mem_iUnion, exists_prop] at hq
    obtain ⟨q, hqF, hzq⟩ := hq
    refine ⟨q, hqF, fun w hw => hsubloc q (mem_closedBall.mpr ?_)⟩
    have hρq : ρ ≤ rloc q := Finset.inf'_le rloc hqF
    linarith [dist_triangle w (z - latVec d (mOf z)) q.1, mem_ball.mp hw, mem_ball.mp hzq]
  have hinj_ρ : ∀ z ∈ P, InjOn α (ball z ρ) := by
    intro z hz x₁ hx₁ x₂ hx₂ heq
    obtain ⟨q, _, hsub⟩ := hchart z hz
    have hm1 : x₁ - latVec d (mOf z) ∈ (eloc q).source :=
      hsub (by simpa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right] using hx₁)
    have hm2 : x₂ - latVec d (mOf z) ∈ (eloc q).source :=
      hsub (by simpa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right] using hx₂)
    have h1 : eloc q (x₁ - latVec d (mOf z)) = eloc q (x₂ - latVec d (mOf z)) := by
      have p1 := hper (x₁ - latVec d (mOf z)) (mOf z)
      have p2 := hper (x₂ - latVec d (mOf z)) (mOf z)
      rw [sub_add_cancel] at p1 p2
      rw [heqloc q _ hm1, heqloc q _ hm2, ← p1, ← p2, heq]
    exact sub_left_injective ((eloc q).injOn hm1 hm2 h1)
  have hopen_ball : ∀ z ∈ P, ∀ s, 0 < s → s ≤ ρ → IsOpen (α '' ball z s) := by
    intro z hz s _ hs
    obtain ⟨q, _, hsub⟩ := hchart z hz
    have hball_sub : ∀ w z v : Space d, ∀ s, w ∈ ball z s → w - v ∈ ball (z - v) s :=
      fun w z v s hw => by rw [mem_ball, dist_sub_right]; exact mem_ball.mp hw
    have himg : α '' ball z s = (eloc q) '' ball (z - latVec d (mOf z)) s := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' := hball_sub w z (latVec d (mOf z)) s hw
        refine ⟨w - latVec d (mOf z), hw', ?_⟩
        rw [heqloc q _ (hsub (ball_subset_ball hs hw')),
          ← hper (w - latVec d (mOf z)) (mOf z), sub_add_cancel]
      · rintro ⟨w, hw, rfl⟩
        have hw' : w + latVec d (mOf z) ∈ ball z s := by
          rw [mem_ball]; have := mem_ball.mp hw
          rwa [dist_eq_norm, show w - (z - latVec d (mOf z)) = w + latVec d (mOf z) - z by abel,
            ← dist_eq_norm] at this
        exact ⟨w + latVec d (mOf z), hw', by rw [hper, heqloc q _ (hsub (ball_subset_ball hs hw))]⟩
    rw [himg]
    exact (eloc q).isOpen_image_of_subset_source isOpen_ball (subset_trans (ball_subset_ball hs) hsub)
  let σ := min (ρ / 3) (min τ (1 / 100))
  have hσ : 0 < σ := lt_min (by positivity) (lt_min hτ (by norm_num))
  have hσρ : σ / 2 ≤ ρ := by
    have : σ ≤ ρ / 3 := min_le_left _ _; linarith
  have hex_eps : ∀ x : Q₀, ∃ (εx sx : ℝ), 0 < εx ∧ 0 < sx ∧ sx < σ / 2 ∧
      ball (α x.1) (2 * εx) ⊆ α '' ball x.1 (σ / 2) ∧
      ∀ z ∈ ball x.1 sx, dist (α z) (α x.1) < εx := by
    intro x
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp
      (hopen_ball x.1 x.2.1 (σ / 2) (half_pos hσ) hσρ) (α x.1)
      ⟨x.1, mem_ball_self (half_pos hσ), rfl⟩
    obtain ⟨sx, hsx, hsxsub⟩ := Metric.continuousAt_iff.mp hα.continuous.continuousAt (R / 2) (half_pos hR)
    exact ⟨R / 2, min sx (σ / 4), half_pos hR, lt_min hsx (by positivity),
      (min_le_right _ _).trans_lt (by linarith),
      by simpa [mul_div_cancel₀ R (two_ne_zero' ℝ)] using hRsub,
      fun z hz => hsxsub (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _))⟩
  choose εx sx hεx hsx hsxσ hballx hcontx using hex_eps
  obtain ⟨G, hG⟩ := hQ₀c.elim_finite_subcover (fun x : Q₀ => ball x.1 (sx x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hsx ⟨x, hx⟩)⟩)
  have hGne : G.Nonempty := by
    have := hG h0Q; simp only [mem_iUnion, exists_prop] at this
    obtain ⟨x, hx, _⟩ := this; exact ⟨x, hx⟩
  let ε₀ := G.inf' hGne εx
  refine ⟨α '' Q₀, ε₀, hQ₀c.image hα.continuous, (Finset.lt_inf'_iff hGne).mpr fun x _ => hεx x, ?_⟩
  intro h hclose U
  have hUP : U ⊆ P := fun z hz m => (hz m).le
  have hex_lift : ∀ z ∈ P, ∃ w ∈ ball z σ, α w = h (α z) := by
    intro z hz
    let z' := z - latVec d (mOf z)
    have hz'Q : z' ∈ Q₀ := hmodQ z hz
    have hαz : α z' = α z := by
      have hp := hper z' (mOf z)
      have hadd : z' + latVec d (mOf z) = z := sub_add_cancel z _
      rw [hadd] at hp; exact hp.symm
    have hzG := hG hz'Q; simp only [mem_iUnion, exists_prop] at hzG
    obtain ⟨x, hxG, hzx⟩ := hzG
    have hy : h (α z') ∈ ball (α x.1) (2 * εx x) := mem_ball.mpr <| by
      have h1 : dist (h (α z')) (α z') < εx x :=
        lt_of_lt_of_le (hclose _ ⟨z', hz'Q, rfl⟩) (Finset.inf'_le εx hxG)
      have h2 : dist (α z') (α x.1) < εx x := hcontx x z' hzx
      linarith [dist_triangle (h (α z')) (α z') (α x.1)]
    obtain ⟨w', hw', hαw'⟩ := hballx x hy
    refine ⟨w' + latVec d (mOf z), mem_ball.mpr ?_, ?_⟩
    · have : dist (w' + latVec d (mOf z)) z = dist w' z' := by
        simp [z', dist_eq_norm]; congr 1; abel
      rw [this]
      linarith [dist_triangle w' x.1 z', mem_ball.mp hw', dist_comm z' x.1 ▸ mem_ball.mp hzx, hsxσ x]
    · rw [hper, hαw', hαz]
  have hσ_le_ρ : σ ≤ ρ := (min_le_left _ _).trans (by linarith)
  let φ : Space d → Space d := fun z =>
    if hz : z ∈ P then Classical.choose (hex_lift z hz) else z
  have hφ_ball : ∀ z, z ∈ P → φ z ∈ ball z σ := fun z hz => by
    dsimp only [φ]; rw [dif_pos hz]; exact (Classical.choose_spec (hex_lift z hz)).1
  have hφ_eq : ∀ z, z ∈ P → α (φ z) = h (α z) := fun z hz => by
    dsimp only [φ]; rw [dif_pos hz]; exact (Classical.choose_spec (hex_lift z hz)).2
  have hφ_mem : ∀ z, z ∈ P → φ z ∈ ball z σ ∧ α (φ z) = h (α z) :=
    fun z hz => ⟨hφ_ball z hz, hφ_eq z hz⟩
  have hφ_uniq : ∀ z ∈ P, ∀ w ∈ ball z ρ, α w = h (α z) → w = φ z := fun z hz w hw hαw =>
    hinj_ρ z hz hw (ball_subset_ball hσ_le_ρ (hφ_mem z hz).1) (hαw.trans (hφ_mem z hz).2.symm)
  have hlocal_eq : ∀ z₀ ∈ U, ∃ (q : Q₀) (δ : ℝ), 0 < δ ∧ ball z₀ δ ⊆ U ∧
      (∀ z ∈ ball z₀ δ, z - latVec d (mOf z₀) ∈ (eloc q).source) ∧
      (∀ z ∈ ball z₀ δ, h (α z) ∈ (eloc q).target) ∧
      (∀ z ∈ ball z₀ δ, φ z = (eloc q).symm (h (α z)) + latVec d (mOf z₀)) := by
    intro z₀ hz₀
    have hUopen : IsOpen U := by
      rw [Metric.isOpen_iff]; intro z hz
      let m₁ : Fin d → ℤ := fun i => round ((z.ofLp i - Real.pi) / (2 * Real.pi))
      have hd1 : (1 / 5 : ℝ) < ‖z - (pStar d + latVec d m₁)‖ := hz m₁
      set η := min ((‖z - (pStar d + latVec d m₁)‖ - 1 / 5) / 2) (1 / 2)
      refine ⟨η, lt_min (by linarith) (by norm_num), fun w hw m => ?_⟩
      have hwz : ‖w - z‖ < η := by simpa [dist_eq_norm] using mem_ball.mp hw
      by_cases hm : m = m₁
      · rw [hm]
        have := norm_sub_norm_le (z - (pStar d + latVec d m₁)) (z - w)
        have h1 : (z - (pStar d + latVec d m₁)) - (z - w) = w - (pStar d + latVec d m₁) := by abel
        rw [h1, norm_sub_rev z w] at this
        have : η ≤ (‖z - (pStar d + latVec d m₁)‖ - 1 / 5) / 2 := min_le_left _ _
        linarith
      · have ⟨i, hi⟩ : ∃ i, m i ≠ m₁ i := Function.ne_iff.mp hm
        have hhalf : |(z.ofLp i - Real.pi) / (2 * Real.pi) - (m₁ i : ℝ)| ≤ 1 / 2 :=
          abs_sub_round _
        have hmi : (1 : ℝ) ≤ |(m₁ i : ℝ) - (m i : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi.symm)
        have hzi : Real.pi ≤ |(z - (pStar d + latVec d m)).ofLp i| := by
          have heq : (z - (pStar d + latVec d m)).ofLp i =
              2 * Real.pi * (((z.ofLp i - Real.pi) / (2 * Real.pi) - (m₁ i : ℝ)) +
                ((m₁ i : ℝ) - (m i : ℝ))) := by
            simp only [PiLp.sub_apply, PiLp.add_apply, pStar, latVec]
            field_simp [Real.two_pi_pos.ne']; ring
          have hge : (1 / 2 : ℝ) ≤ |((z.ofLp i - Real.pi) / (2 * Real.pi) - (m₁ i : ℝ)) +
              ((m₁ i : ℝ) - (m i : ℝ))| := by
            rcases abs_cases ((m₁ i : ℝ) - (m i : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
              rw [le_abs] <;> [left; right] <;> linarith [abs_le.mp hhalf, hmi]
          rw [heq, abs_mul, abs_of_pos Real.two_pi_pos]
          nlinarith [Real.pi_pos]
        have hzn : Real.pi ≤ ‖z - (pStar d + latVec d m)‖ :=
          hzi.trans (by simpa [Real.norm_eq_abs] using
            PiLp.norm_apply_le (z - (pStar d + latVec d m)) i)
        have := norm_sub_norm_le (z - (pStar d + latVec d m)) (z - w)
        have h1 : (z - (pStar d + latVec d m)) - (z - w) = w - (pStar d + latVec d m) := by abel
        rw [h1, norm_sub_rev z w] at this
        have : η ≤ 1 / 2 := min_le_right _ _
        linarith [Real.two_le_pi]
    obtain ⟨q, _, hsub⟩ := hchart z₀ (hUP hz₀)
    obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀
    let δ := min δ₁ (ρ / 3)
    refine ⟨q, δ, lt_min hδ₁ (by positivity), subset_trans (ball_subset_ball (min_le_left _ _)) hδ₁U,
      ?_, ?_, ?_⟩
    · intro z hz
      refine hsub (mem_ball.mpr ?_)
      have : dist z z₀ < ρ / 3 := lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using lt_trans this (by linarith)
    · intro z hz
      have hzP : z ∈ P := hUP (hδ₁U (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)))
      have hw : φ z - latVec d (mOf z₀) ∈ (eloc q).source := by
        refine hsub (mem_ball.mpr ?_)
        have h1 : dist (φ z) z < ρ / 3 :=
          lt_of_lt_of_le (mem_ball.mp (hφ_mem z hzP).1) (min_le_left _ _)
        have h2 : dist z z₀ < ρ / 3 := lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
        have h3 : dist (φ z - latVec d (mOf z₀)) (z₀ - latVec d (mOf z₀)) = dist (φ z) z₀ := by
          simp [dist_eq_norm, sub_sub_sub_cancel_right]
        rw [h3]; linarith [dist_triangle (φ z) z z₀]
      have hαw : eloc q (φ z - latVec d (mOf z₀)) = h (α z) := by
        rw [heqloc q _ hw]
        have hp := hper (φ z - latVec d (mOf z₀)) (mOf z₀)
        rw [sub_add_cancel] at hp
        rw [← hp, (hφ_mem z hzP).2]
      rw [← hαw]; exact (eloc q).map_source hw
    · intro z hz
      have hzP : z ∈ P := hUP (hδ₁U (lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)))
      have hw : φ z - latVec d (mOf z₀) ∈ (eloc q).source := by
        refine hsub (mem_ball.mpr ?_)
        have h1 : dist (φ z) z < ρ / 3 :=
          lt_of_lt_of_le (mem_ball.mp (hφ_mem z hzP).1) (min_le_left _ _)
        have h2 : dist z z₀ < ρ / 3 := lt_of_lt_of_le (mem_ball.mp hz) (min_le_right _ _)
        have h3 : dist (φ z - latVec d (mOf z₀)) (z₀ - latVec d (mOf z₀)) = dist (φ z) z₀ := by
          simp [dist_eq_norm, sub_sub_sub_cancel_right]
        rw [h3]; linarith [dist_triangle (φ z) z z₀]
      have hαw : eloc q (φ z - latVec d (mOf z₀)) = h (α z) := by
        rw [heqloc q _ hw]
        have hp := hper (φ z - latVec d (mOf z₀)) (mOf z₀)
        rw [sub_add_cancel] at hp
        rw [← hp, (hφ_mem z hzP).2]
      rw [← hαw, (eloc q).left_inv hw, sub_add_cancel]
  refine ⟨φ, fun z hz => (hφ_mem z (hUP hz)).2,
    fun z hz => lt_of_lt_of_le (by rw [← dist_eq_norm]; exact mem_ball.mp (hφ_mem z (hUP hz)).1)
      (min_le_right _ _), ?_, ?_, ?_, ?_⟩
  · intro z hz m
    have hzP := hUP hz
    have hzmP := hPshift z hzP m
    symm; refine hφ_uniq (z + latVec d m) hzmP (φ z + latVec d m) ?_ ?_
    · rw [mem_ball, dist_add_right]
      exact lt_of_lt_of_le (mem_ball.mp (hφ_mem z hzP).1) hσ_le_ρ
    · rw [hper, (hφ_mem z hzP).2, hper]
  · intro z₀ hz₀
    obtain ⟨q, δ, hδ, _, _, htgt, heq⟩ := hlocal_eq z₀ hz₀
    have hc : ContinuousAt (fun z => (eloc q).symm (h (α z)) + latVec d (mOf z₀)) z₀ :=
      (((eloc q).continuousAt_symm (htgt z₀ (mem_ball_self hδ))).comp
        (f := fun z => h (α z)) (h.continuous.comp hα.continuous).continuousAt).add continuousAt_const
    exact (hc.congr (eventually_of_mem (ball_mem_nhds z₀ hδ) fun z hz => (heq z hz).symm)).continuousWithinAt
  · intro z₁ hz₁ z₂ hz₂ heq
    have s1 : dist (φ z₁) z₁ < ρ / 3 :=
      lt_of_lt_of_le (mem_ball.mp (hφ_mem z₁ (hUP hz₁)).1) (min_le_left _ _)
    have s2 : dist (φ z₂) z₂ < ρ / 3 :=
      lt_of_lt_of_le (mem_ball.mp (hφ_mem z₂ (hUP hz₂)).1) (min_le_left _ _)
    have hd12 : z₂ ∈ ball z₁ ρ := mem_ball.mpr <| by
      have htr := dist_triangle z₂ (φ z₂) z₁
      rw [dist_comm z₂ (φ z₂)] at htr
      have h21 : dist (φ z₂) z₁ < ρ / 3 := heq ▸ s1
      linarith
    have hαeq : α z₁ = α z₂ := h.injective <| by
      rw [← (hφ_mem z₁ (hUP hz₁)).2, ← (hφ_mem z₂ (hUP hz₂)).2, heq]
    exact hinj_ρ z₁ (hUP hz₁) (mem_ball_self hρ) hd12 hαeq
  · intro W hW hWU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z₀, hz₀W, rfl⟩
    obtain ⟨q, δ, hδ, _, hsrc, htgt, heq⟩ := hlocal_eq z₀ (hWU hz₀W)
    let V := W ∩ ball z₀ δ
    have hVop : IsOpen V := hW.inter isOpen_ball
    have hαV : IsOpen (α '' V) := by
      have : α '' V = (eloc q) '' ((fun z => z - latVec d (mOf z₀)) '' V) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨z - latVec d (mOf z₀), ⟨z, hz, rfl⟩, ?_⟩
          rw [heqloc q _ (hsrc z hz.2)]
          simpa using (hper (z - latVec d (mOf z₀)) (mOf z₀)).symm
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨z, hz, ?_⟩
          rw [heqloc q _ (hsrc z hz.2)]
          simpa using (hper (z - latVec d (mOf z₀)) (mOf z₀))
      rw [this]
      exact (eloc q).isOpen_image_of_subset_source
        ((Homeomorph.subRight (latVec d (mOf z₀))).isOpenMap V hVop)
        (by rintro _ ⟨z, hz, rfl⟩; exact hsrc z hz.2)
    have hhαV : IsOpen (h '' (α '' V)) := h.isOpenMap _ hαV
    have hsub_tgt : h '' (α '' V) ⊆ (eloc q).target := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact htgt z hz.2
    have hsymm_op : IsOpen ((eloc q).symm '' (h '' (α '' V))) :=
      (eloc q).symm.isOpen_image_of_subset_source hhαV hsub_tgt
    have hφV : φ '' V = (Homeomorph.addRight (latVec d (mOf z₀))) ''
        ((eloc q).symm '' (h '' (α '' V))) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨h (α z), ⟨α z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, (heq z hz.2).symm⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨z, hz, heq z hz.2⟩
    refine ⟨φ '' V, image_mono inter_subset_left, ?_, ⟨z₀, ⟨hz₀W, mem_ball_self hδ⟩, rfl⟩⟩
    rw [hφV]; exact (Homeomorph.addRight _).isOpenMap _ hsymm_op

/-! ### Section 3: Elementary collared Schoenflies cap (all d ≥ 2) -/

lemma isPreconnected_annulus {d : ℕ} (hd : 2 ≤ d) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    IsPreconnected {y : Space d | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂} := by
  let S := {y : Space d | r₁ ≤ ‖y‖ ∧ ‖y‖ ≤ r₂}
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Space d := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hjoin_sph : ∀ u v : Space d, ‖u‖ = r₁ → ‖v‖ = r₁ → (∀ c : ℝ, 0 < c → u ≠ -(c • v)) →
      r₁ ≤ r₂ → JoinedIn S u v := by
    intro u v hu hv hnot hr12
    let seg : ℝ → Space d := fun t => (1 - t) • u + t • v
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, seg t ≠ 0 := by
      intro t ht h0
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [seg] at h0; rw [h0, norm_zero] at hu; linarith
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp [seg] at h0; rw [h0, norm_zero] at hv; linarith
        · have : u = -((t / (1 - t)) • v) := by
            have h1t : 1 - t ≠ 0 := by linarith
            have : (1 - t) • u = -(t • v) := eq_neg_of_add_eq_zero_left h0
            calc u = (1 - t)⁻¹ • ((1 - t) • u) := (inv_smul_smul₀ h1t u).symm
              _ = -((t / (1 - t)) • v) := by rw [this, smul_neg, smul_smul, div_eq_inv_mul]
          exact hnot (t / (1 - t)) (div_pos ht0 (by linarith)) this
    let f : unitInterval → Space d := fun t => (r₁ / ‖seg t.1‖) • seg t.1
    have hfc : Continuous f := by
      have hsc : Continuous fun t : unitInterval => seg t.1 := by fun_prop
      exact (continuous_const.div hsc.norm fun t => norm_ne_zero_iff.mpr (hne t.1 t.2)).smul hsc
    let P : Path u v :=
      { toContinuousMap := ⟨f, hfc⟩
        source' := by change (r₁ / ‖seg 0‖) • seg 0 = u; simp [seg, hu, div_self hr₁.ne']
        target' := by change (r₁ / ‖seg 1‖) • seg 1 = v; simp [seg, hv, div_self hr₁.ne'] }
    refine ⟨P, fun t => ?_⟩
    have hn : ‖f t‖ = r₁ := by
      have hsp : 0 < ‖seg t.1‖ := norm_pos_iff.mpr (hne t.1 t.2)
      change ‖(r₁ / ‖seg t.1‖) • seg t.1‖ = r₁
      rw [norm_smul, Real.norm_of_nonneg (div_pos hr₁ hsp).le, div_mul_cancel₀ r₁ hsp.ne']
    exact ⟨hn.ge, hn.le.trans hr12⟩
  by_cases hr12 : r₁ ≤ r₂
  · have hp0 : r₁ • e₀ ∈ S := by
      have : ‖r₁ • e₀‖ = r₁ := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₁.le]
      exact ⟨this.ge, this.le.trans hr12⟩
    have hp1_n : ‖r₁ • e₁‖ = r₁ := by rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hr₁.le]
    have hp0_n : ‖r₁ • e₀‖ = r₁ := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr₁.le]
    have h10 : JoinedIn S (r₁ • e₁) (r₁ • e₀) := hjoin_sph _ _ hp1_n hp0_n (fun c _ h => by
      have := congr_arg (fun x : Space d => x.ofLp ⟨1, by omega⟩) h
      simp [e₀, e₁] at this; linarith) hr12
    have hpc : IsPathConnected S := ⟨r₁ • e₀, hp0, fun y hy => by
      have hyp : 0 < ‖y‖ := lt_of_lt_of_le hr₁ hy.1
      let u := (r₁ / ‖y‖) • y
      have hun : ‖u‖ = r₁ := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hr₁ hyp).le, div_mul_cancel₀ r₁ hyp.ne']
      have hyu : JoinedIn S y u := by
        let g : unitInterval → Space d := fun t => ((1 - t.1) + t.1 * (r₁ / ‖y‖)) • y
        let P : Path y u :=
          { toContinuousMap := ⟨g, by fun_prop⟩
            source' := by change ((1 - (0 : ℝ)) + 0 * (r₁ / ‖y‖)) • y = y; simp
            target' := by change ((1 - (1 : ℝ)) + 1 * (r₁ / ‖y‖)) • y = u; simp [u] }
        refine ⟨P, fun t => ?_⟩
        have hc_nn : 0 ≤ (1 - t.1) + t.1 * (r₁ / ‖y‖) :=
          add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 (by positivity))
        have hgn : ‖g t‖ = (1 - t.1) * ‖y‖ + t.1 * r₁ := by
          rw [norm_smul, Real.norm_of_nonneg hc_nn, add_mul, mul_assoc, div_mul_cancel₀ r₁ hyp.ne']
        show r₁ ≤ ‖g t‖ ∧ ‖g t‖ ≤ r₂
        rw [hgn]
        exact ⟨by nlinarith [t.2.1, t.2.2, hy.1], by nlinarith [t.2.1, t.2.2, hy.2, hr12]⟩
      have hu0 : JoinedIn S u (r₁ • e₀) := by
        by_cases hneg : ∃ c : ℝ, 0 < c ∧ u = -(c • (r₁ • e₀))
        · obtain ⟨c, hc, huc⟩ := hneg
          refine (hjoin_sph u (r₁ • e₁) hun hp1_n (fun c' _ h' => ?_) hr12).trans h10
          rw [huc] at h'
          have h0c := congr_arg (fun x : Space d => x.ofLp ⟨0, by omega⟩) h'
          simp [e₀, e₁] at h0c
          rcases h0c with rfl | rfl <;> linarith
        · push Not at hneg; exact hjoin_sph u (r₁ • e₀) hun hp0_n hneg hr12
      exact (hyu.trans hu0).symm⟩
    exact hpc.isConnected.isPreconnected
  · convert isPreconnected_empty
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith

noncomputable def radialPL (a b c a' b' : ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then (a' / a) * t
  else if t ≤ b then a' + ((b' - a') / (b - a)) * (t - a)
  else if t ≤ c then b' + ((c - b') / (c - b)) * (t - b)
  else t

lemma radialPL_homeo {d : ℕ} {a b c a' b' : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (ha' : 0 < a') (ha'b' : a' < b') (hb'c : b' < c) :
    ∃ H : Space d ≃ₜ Space d,
      (∀ x, ‖H x‖ = radialPL a b c a' b' ‖x‖) ∧
      (∀ x, a = a' → ‖x‖ ≤ a → H x = x) ∧
      (∀ x, c ≤ ‖x‖ → H x = x) := by
  let f := radialPL a b c a' b'
  let g := radialPL a' b' c a b
  have hfc : ∀ x : Space d, f ‖x‖ =
      (if ‖x‖ ≤ a then a' / a
       else if ‖x‖ ≤ b then (a' + ((b' - a') / (b - a)) * (‖x‖ - a)) / ‖x‖
       else if ‖x‖ ≤ c then (b' + ((c - b') / (c - b)) * (‖x‖ - b)) / ‖x‖
       else 1) * ‖x‖ := fun x => by
    dsimp [f, radialPL]
    split_ifs with h1 h2 h3
    · rfl
    · push Not at h1; exact (div_mul_cancel₀ _ (by linarith)).symm
    · push Not at h1; exact (div_mul_cancel₀ _ (by linarith)).symm
    · exact (one_mul _).symm
  have hscale_cont : ∀ (u v w u' v' : ℝ), 0 < u → u < v → v < w →
      Continuous (fun x : Space d =>
        (if ‖x‖ ≤ u then u' / u
         else if ‖x‖ ≤ v then (u' + ((v' - u') / (v - u)) * (‖x‖ - u)) / ‖x‖
         else if ‖x‖ ≤ w then (v' + ((w - v') / (w - v)) * (‖x‖ - v)) / ‖x‖
         else 1) • x) := by
    intro u v w u' v' hu huv hvw
    have hs : Continuous (fun t : ℝ =>
        if t ≤ u then u' / u
        else if t ≤ v then (u' + ((v' - u') / (v - u)) * (t - u)) / max t (u / 2)
        else if t ≤ w then (v' + ((w - v') / (w - v)) * (t - v)) / max t (u / 2)
        else 1) := by
      have hm : ∀ t : ℝ, max t (u / 2) ≠ 0 := fun t => (lt_of_lt_of_le (half_pos hu) (le_max_right _ _)).ne'
      have hc3 : Continuous (fun t : ℝ =>
          if t ≤ w then (v' + ((w - v') / (w - v)) * (t - v)) / max t (u / 2) else 1) := by
        refine Continuous.if_le ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).div (continuous_id.max continuous_const) hm)
          continuous_const continuous_id continuous_const fun t ht => by
            rw [ht, max_eq_left (by linarith : u / 2 ≤ w),
              div_mul_cancel₀ _ (by linarith : w - v ≠ 0),
              add_sub_cancel, div_self (by linarith : w ≠ 0)]
      have hc2 : Continuous (fun t : ℝ =>
          if t ≤ v then (u' + ((v' - u') / (v - u)) * (t - u)) / max t (u / 2)
          else if t ≤ w then (v' + ((w - v') / (w - v)) * (t - v)) / max t (u / 2) else 1) := by
        refine Continuous.if_le ((continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).div (continuous_id.max continuous_const) hm)
          hc3 continuous_id continuous_const fun t ht => by
            rw [ht]; simp only [hvw.le, ↓reduceIte, sub_self, mul_zero, add_zero,
              div_mul_cancel₀ _ (by linarith : v - u ≠ 0), add_sub_cancel]
      refine Continuous.if_le continuous_const hc2 continuous_id continuous_const fun t ht => by
        rw [ht]; simp only [huv.le, ↓reduceIte, sub_self, mul_zero, add_zero,
          max_eq_left (half_le_self hu.le)]
    have heq : (fun x : Space d =>
        (if ‖x‖ ≤ u then u' / u
         else if ‖x‖ ≤ v then (u' + ((v' - u') / (v - u)) * (‖x‖ - u)) / ‖x‖
         else if ‖x‖ ≤ w then (v' + ((w - v') / (w - v)) * (‖x‖ - v)) / ‖x‖
         else 1) • x) =
      (fun x : Space d =>
        (if ‖x‖ ≤ u then u' / u
         else if ‖x‖ ≤ v then (u' + ((v' - u') / (v - u)) * (‖x‖ - u)) / max ‖x‖ (u / 2)
         else if ‖x‖ ≤ w then (v' + ((w - v') / (w - v)) * (‖x‖ - v)) / max ‖x‖ (u / 2)
         else 1) • x) := by
      ext x i; split_ifs with h1 h2 h3
      · rfl
      · push Not at h1; rw [max_eq_left (by linarith)]
      · push Not at h1; rw [max_eq_left (by linarith)]
      · rfl
    rw [heq]; exact (hs.comp continuous_norm).smul continuous_id
  have hpos : ∀ (u v w u' v' : ℝ), 0 < u → u < v → v < w → 0 < u' → u' < v' → v' < w →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ (if t ≤ u then u' / u
        else if t ≤ v then (u' + ((v' - u') / (v - u)) * (t - u)) / t
        else if t ≤ w then (v' + ((w - v') / (w - v)) * (t - v)) / t
        else 1) := by
    intro u v w u' v' hu huv hvw hu' hu'v' hv'w t ht
    split_ifs with h1 h2 h3
    · positivity
    · push Not at h1
      exact div_nonneg (add_nonneg hu'.le (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (by linarith))) (by linarith)
    · push Not at h1 h2
      exact div_nonneg (add_nonneg (by linarith) (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (by linarith))) (by linarith)
    · norm_num
  have hinv : ∀ (u v w u' v' : ℝ), 0 < u → u < v → v < w → 0 < u' → u' < v' → v' < w →
      ∀ t : ℝ, 0 ≤ t → radialPL u' v' w u v (radialPL u v w u' v' t) = t := by
    intro u v w u' v' hu huv hvw hu' hu'v' hv'w t ht
    by_cases h1 : t ≤ u
    · have hL : radialPL u v w u' v' t = (u' / u) * t := if_pos h1
      have hs : (u' / u) * t ≤ u' := by rw [div_mul_eq_mul_div, div_le_iff₀ hu]; nlinarith
      rw [hL, radialPL, if_pos hs]; field_simp [hu.ne', hu'.ne']
    · push Not at h1
      by_cases h2 : t ≤ v
      · have hL : radialPL u v w u' v' t = u' + (v' - u') / (v - u) * (t - u) := by
          simp [radialPL, not_le.mpr h1, h2]
        have hgt : u' < u' + (v' - u') / (v - u) * (t - u) := by
          have : 0 < (v' - u') / (v - u) * (t - u) :=
            mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
          linarith
        have hle : u' + (v' - u') / (v - u) * (t - u) ≤ v' := by
          have : (v' - u') / (v - u) * (t - u) ≤ v' - u' := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
          linarith
        rw [hL, radialPL, if_neg (not_le.mpr hgt), if_pos hle]
        have hvu : v - u ≠ 0 := by linarith
        have hvu' : v' - u' ≠ 0 := by linarith
        field_simp [hvu, hvu']; ring
      · push Not at h2
        by_cases h3 : t ≤ w
        · have hL : radialPL u v w u' v' t = v' + (w - v') / (w - v) * (t - v) := by
            simp [radialPL, not_le.mpr h1, not_le.mpr h2, h3]
          have hgt2 : v' < v' + (w - v') / (w - v) * (t - v) := by
            have : 0 < (w - v') / (w - v) * (t - v) :=
              mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
            linarith
          have hle3 : v' + (w - v') / (w - v) * (t - v) ≤ w := by
            have : (w - v') / (w - v) * (t - v) ≤ w - v' := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
            linarith
          rw [hL, radialPL, if_neg (by linarith), if_neg (not_le.mpr hgt2), if_pos hle3]
          have hwv : w - v ≠ 0 := by linarith
          have hwv' : w - v' ≠ 0 := by linarith
          field_simp [hwv, hwv']; ring
        · push Not at h3
          have hL : radialPL u v w u' v' t = t := by
            simp [radialPL, not_le.mpr h1, not_le.mpr h2, not_le.mpr h3]
          rw [hL, radialPL, if_neg (by linarith), if_neg (by linarith), if_neg (not_le.mpr h3)]
  let sc (u v w u' v' t : ℝ) : ℝ :=
    if t ≤ u then u' / u
    else if t ≤ v then (u' + ((v' - u') / (v - u)) * (t - u)) / t
    else if t ≤ w then (v' + ((w - v') / (w - v)) * (t - v)) / t
    else 1
  have hsc_mul : ∀ u v w u' v' t, 0 < u → 0 ≤ t →
      sc u v w u' v' t * t = radialPL u v w u' v' t := by
    intro u v w u' v' t hu _; dsimp [sc, radialPL]
    split_ifs with h1 h2 h3
    · rfl
    · push Not at h1; exact div_mul_cancel₀ _ (by linarith)
    · push Not at h1; exact div_mul_cancel₀ _ (by linarith)
    · exact one_mul _
  let F : Space d → Space d := fun x => sc a b c a' b' ‖x‖ • x
  let G : Space d → Space d := fun x => sc a' b' c a b ‖x‖ • x
  have hFn : ∀ x, ‖F x‖ = radialPL a b c a' b' ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (hpos a b c a' b' ha hab hbc ha' ha'b' hb'c ‖x‖ (norm_nonneg x)),
      hsc_mul _ _ _ _ _ _ ha (norm_nonneg x)]
  have hGn : ∀ x, ‖G x‖ = radialPL a' b' c a b ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (hpos a' b' c a b ha' ha'b' hb'c ha hab hbc ‖x‖ (norm_nonneg x)),
      hsc_mul _ _ _ _ _ _ ha' (norm_nonneg x)]
  have hGF : ∀ x, G (F x) = x := fun x => by
    by_cases hx : x = 0
    · simp [F, G, hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      change sc a' b' c a b ‖F x‖ • (sc a b c a' b' ‖x‖ • x) = x
      rw [smul_smul]
      suffices sc a' b' c a b ‖F x‖ * sc a b c a' b' ‖x‖ = 1 by rw [this, one_smul]
      refine mul_right_cancel₀ hxp.ne' ?_
      rw [mul_assoc, hsc_mul _ _ _ _ _ _ ha hxp.le, ← hFn x, hsc_mul _ _ _ _ _ _ ha' (norm_nonneg _),
        hFn x, hinv a b c a' b' ha hab hbc ha' ha'b' hb'c ‖x‖ hxp.le, one_mul]
  have hFG : ∀ x, F (G x) = x := fun x => by
    by_cases hx : x = 0
    · simp [F, G, hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      change sc a b c a' b' ‖G x‖ • (sc a' b' c a b ‖x‖ • x) = x
      rw [smul_smul]
      suffices sc a b c a' b' ‖G x‖ * sc a' b' c a b ‖x‖ = 1 by rw [this, one_smul]
      refine mul_right_cancel₀ hxp.ne' ?_
      rw [mul_assoc, hsc_mul _ _ _ _ _ _ ha' hxp.le, ← hGn x, hsc_mul _ _ _ _ _ _ ha (norm_nonneg _),
        hGn x, hinv a' b' c a b ha' ha'b' hb'c ha hab hbc ‖x‖ hxp.le, one_mul]
  refine ⟨⟨⟨F, G, hGF, hFG⟩, hscale_cont a b c a' b' ha hab hbc,
    hscale_cont a' b' c a b ha' ha'b' hb'c⟩, hFn, ?_, ?_⟩
  · intro x haa hx; dsimp [F, sc]; rw [if_pos hx, haa, div_self ha'.ne', one_smul]
  · intro x hx
    rcases eq_or_lt_of_le hx with heq | hlt
    · dsimp [F, sc]
      rw [← heq, if_neg (not_le.mpr (hab.trans hbc)), if_neg (not_le.mpr hbc), if_pos le_rfl,
        div_mul_cancel₀ _ (by linarith : c - b ≠ 0), add_sub_cancel,
        div_self (by linarith : c ≠ 0), one_smul]
    · simp [F, sc, not_le.mpr ((hab.trans hbc).trans hlt), not_le.mpr (hbc.trans hlt),
        not_le.mpr hlt]

noncomputable def homeoOfCompact {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (e : X ≃ Y) (hc : Continuous e) : X ≃ₜ Y :=
  ⟨e, hc, continuous_iff_isClosed.mpr fun F hF => by
    have heq : e.invFun ⁻¹' F = e '' F := by
      ext y; simp only [Equiv.invFun_as_coe, mem_preimage, mem_image]
      exact ⟨fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ => by rw [← hxy, e.symm_apply_apply]; exact hx⟩
    rw [heq]; exact (hF.isCompact.image hc).isClosed⟩

lemma bing_shrink_homeo {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompleteSpace Y] (q : X → Y) (y₀ : Y) (S : Set X)
    (hqc : Continuous q) (hqsurj : Surjective q)
    (hqinj : ∀ x₁ x₂ : X, q x₁ ≠ y₀ → q x₁ = q x₂ → x₁ = x₂)
    (hone : ∀ η δ : ℝ, 0 < η → η < 2 / 5 → 0 < δ →
      ∃ σ : X ≃ₜ X,
        (∀ x : X, q x ∈ q '' S → σ x = x) ∧
        (∀ x : X, dist (q (σ x)) (q x) ≤ 2 * η) ∧
        (∀ x₁ x₂ : X, q (σ x₁) = y₀ → q (σ x₂) = y₀ → dist x₁ x₂ < δ)) :
    ∃ E : X ≃ₜ Y, ∀ x ∈ S, E x = q x := by
  have hsep : ∀ (H : X ≃ₜ X) (d₀ : ℝ), 0 < d₀ →
      (∀ x₁ x₂ : X, q (H x₁) = y₀ → q (H x₂) = y₀ → dist x₁ x₂ < d₀) →
      ∃ μ : ℝ, 0 < μ ∧ ∀ x₁ x₂ : X, d₀ ≤ dist x₁ x₂ → μ ≤ dist (q (H x₁)) (q (H x₂)) := by
    intro H d₀ hd₀ hdiam
    let P : Set (X × X) := {p | d₀ ≤ dist p.1 p.2}
    have hPc : IsCompact P := (isClosed_le continuous_const continuous_dist).isCompact
    have hpos : ∀ p ∈ P, 0 < dist (q (H p.1)) (q (H p.2)) := fun p hp => by
      rw [dist_pos]; intro heq
      by_cases hz : q (H p.1) = y₀
      · exact not_lt.mpr hp (hdiam p.1 p.2 hz (heq ▸ hz))
      · have he : p.1 = p.2 := H.injective (hqinj _ _ hz heq)
        have hp' : d₀ ≤ dist p.1 p.2 := hp
        rw [he, dist_self] at hp'; linarith
    by_cases hne : P.Nonempty
    · have hdc : Continuous (fun p : X × X => dist (q (H p.1)) (q (H p.2))) :=
        ((hqc.comp H.continuous).comp continuous_fst).dist
          ((hqc.comp H.continuous).comp continuous_snd)
      obtain ⟨pm, hpm, hmin⟩ := hPc.exists_isMinOn hne hdc.continuousOn
      have hmin' : ∀ p ∈ P, dist (q (H pm.1)) (q (H pm.2)) ≤ dist (q (H p.1)) (q (H p.2)) :=
        fun p hp => hmin hp
      exact ⟨_, hpos pm hpm, fun x₁ x₂ h => hmin' (x₁, x₂) h⟩
    · exact ⟨1, zero_lt_one, fun x₁ x₂ h => False.elim (hne ⟨(x₁, x₂), h⟩)⟩
  let State := {s : (X ≃ₜ X) × ℝ // 0 < s.2 ∧ s.2 ≤ 1 / 5}
  have hinit : ∃ s : State, (∀ x ∈ S, q (s.1.1 x) = q x) ∧
      (∀ x₁ x₂ : X, (1 : ℝ) ≤ dist x₁ x₂ → 6 * s.1.2 ≤ dist (q (s.1.1 x₁)) (q (s.1.1 x₂))) := by
    obtain ⟨σ₀, hfix₀, _, hdiam₀⟩ := hone (1 / 5) 1 (by norm_num) (by norm_num) zero_lt_one
    obtain ⟨μ₀, hμ₀, hsep₀⟩ := hsep σ₀ 1 zero_lt_one hdiam₀
    exact ⟨⟨(σ₀, min (1 / 5) (μ₀ / 6)), lt_min (by norm_num) (by positivity), min_le_left _ _⟩,
      fun x hx => by rw [hfix₀ x ⟨x, hx, rfl⟩],
      fun x₁ x₂ h => (by linarith [min_le_right (1 / 5) (μ₀ / 6)] :
        6 * min (1 / 5) (μ₀ / 6) ≤ μ₀).trans (hsep₀ x₁ x₂ h)⟩
  have hstep : ∀ (n : ℕ) (s : State), ∃ s' : State,
      s'.1.2 ≤ s.1.2 / 2 ∧
      (∀ x : X, dist (q (s'.1.1 x)) (q (s.1.1 x)) ≤ s.1.2 / 2) ∧
      (∀ x : X, q (s.1.1 x) ∈ q '' S → s'.1.1 x = s.1.1 x) ∧
      (∀ x₁ x₂ : X, 1 / ((n : ℝ) + 2) ≤ dist x₁ x₂ →
        6 * s'.1.2 ≤ dist (q (s'.1.1 x₁)) (q (s'.1.1 x₂))) := by
    intro n s
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous s.1.1.symm.continuous)
      (1 / ((n : ℝ) + 2)) (by positivity)
    obtain ⟨σ, hfix, hdist, hdiam⟩ := hone (s.1.2 / 4) δ
      (by linarith [s.2.1]) (by linarith [s.2.2]) hδ
    let H' := s.1.1.trans σ
    obtain ⟨μ, hμ, hsep'⟩ := hsep H' (1 / ((n : ℝ) + 2)) (by positivity) fun x₁ x₂ h1 h2 => by
      simpa using huc (hdiam (s.1.1 x₁) (s.1.1 x₂) h1 h2)
    exact ⟨⟨(H', min (s.1.2 / 2) (μ / 6)), lt_min (by linarith [s.2.1]) (by positivity),
        (min_le_left _ _).trans (by linarith [s.2.2])⟩,
      min_le_left _ _, fun x => (hdist (s.1.1 x)).trans (by linarith),
      fun x hx => hfix (s.1.1 x) hx,
      fun x₁ x₂ h => (by linarith [min_le_right (s.1.2 / 2) (μ / 6)] :
        6 * min (s.1.2 / 2) (μ / 6) ≤ μ).trans (hsep' x₁ x₂ h)⟩
  let seq : ℕ → State := Nat.rec (Classical.choose hinit) fun n s => Classical.choose (hstep n s)
  let g : ℕ → X → Y := fun n x => q ((seq n).1.1 x)
  let a : ℕ → ℝ := fun n => (seq n).1.2
  have ha_pow : ∀ n k, a (n + k) ≤ (1 / 2 : ℝ) ^ k * a n := fun n k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : a (n + k + 1) ≤ a (n + k) / 2 := (Classical.choose_spec (hstep (n + k) (seq (n + k)))).1
      rw [← Nat.add_assoc, pow_succ]; linarith
  have hg_tail : ∀ n k x, dist (g (n + k) x) (g n x) ≤ (1 - (1 / 2 : ℝ) ^ k) * a n := fun n k => by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : dist (g (n + k + 1) x) (g (n + k) x) ≤ a (n + k) / 2 :=
        (Classical.choose_spec (hstep (n + k) (seq (n + k)))).2.1 x
      have h2 := ha_pow n k
      calc dist (g (n + k + 1) x) (g n x)
          ≤ dist (g (n + k + 1) x) (g (n + k) x) + dist (g (n + k) x) (g n x) := dist_triangle _ _ _
        _ ≤ ((1 / 2 : ℝ) ^ k * a n) / 2 + (1 - (1 / 2 : ℝ) ^ k) * a n := by linarith [ih x]
        _ = (1 - (1 / 2 : ℝ) ^ (k + 1)) * a n := by rw [pow_succ]; ring
  have hg_le : ∀ n m, n ≤ m → ∀ x, dist (g m x) (g n x) ≤ a n := fun n m hnm x => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ k * a n := mul_nonneg (pow_nonneg (by norm_num) k) (seq n).2.1.le
    linarith [hg_tail n k x]
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hle : ∀ n, a n ≤ (1 / 2 : ℝ) ^ n * (1 / 5) := fun n =>
      (by simpa using ha_pow 0 n : a n ≤ (1 / 2 : ℝ) ^ n * a 0).trans
        (mul_le_mul_of_nonneg_left (seq 0).2.2 (pow_nonneg (by norm_num) n))
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 5)) atTop (𝓝 (0 * (1 / 5))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at hlim
    exact squeeze_zero (fun n => (seq n).2.1.le) hle hlim
  have hcauchy : ∀ x : X, CauchySeq (fun n => g n x) := fun x =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) (ε / 3) (by positivity)
      refine ⟨N, fun m hm k hk => ?_⟩
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (seq N).2.1] at h0
      linarith [dist_triangle (g m x) (g N x) (g k x), hg_le N m hm x,
        dist_comm (g N x) (g k x) ▸ hg_le N k hk x]
  choose gLim hg_tend using fun x : X => cauchySeq_tendsto_of_complete (hcauchy x)
  have hg_dist : ∀ n x, dist (gLim x) (g n x) ≤ a n := fun n x =>
    le_of_tendsto ((hg_tend x).dist tendsto_const_nhds)
      (eventually_atTop.mpr ⟨n, fun m hm => hg_le n m hm x⟩)
  have hg_unif : TendstoUniformly g gLim atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε => by
      filter_upwards [(tendsto_order.mp ha_tend).2 ε hε] with n hn x
      exact lt_of_le_of_lt (dist_comm (gLim x) (g n x) ▸ hg_dist n x) hn
  have hgLim_cont : Continuous gLim :=
    hg_unif.continuous (Frequently.of_forall fun n => hqc.comp (seq n).1.1.continuous)
  have hgLim_inj : Injective gLim := by
    intro x₁ x₂ heq; by_contra hne
    have hdp : 0 < dist x₁ x₂ := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist x₁ x₂)
    have h1 : 1 / ((n : ℝ) + 1) ≤ dist x₁ x₂ := by
      rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hdp]
      exact hn.le.trans (by exact_mod_cast Nat.le_succ n)
    have hs : 6 * a n ≤ dist (g n x₁) (g n x₂) := by
      cases n with
      | zero => exact (Classical.choose_spec hinit).2 x₁ x₂ (by simpa using h1)
      | succ n =>
        exact (Classical.choose_spec (hstep n (seq n))).2.2.2 x₁ x₂
          (by convert h1 using 2; push_cast; ring)
    have htr : dist (g n x₁) (g n x₂) ≤ dist (gLim x₁) (g n x₁) + dist (gLim x₂) (g n x₂) :=
      calc dist (g n x₁) (g n x₂)
          ≤ dist (g n x₁) (gLim x₁) + dist (gLim x₁) (g n x₂) := dist_triangle _ _ _
        _ = _ := by rw [dist_comm (g n x₁), heq]
    linarith [hg_dist n x₁, hg_dist n x₂, (seq n).2.1]
  have hgLim_surj : Surjective gLim := fun y => by
    choose xn hxn using fun n => hqsurj.comp (seq n).1.1.surjective y
    have ht : Tendsto (fun n => gLim (xn n)) atTop (𝓝 y) :=
      Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ha_tend).2 ε hε)
        exact ⟨N, fun n hn => by rw [← hxn n]; exact lt_of_le_of_lt (hg_dist n (xn n)) (hN n hn)⟩
    exact (isCompact_range hgLim_cont).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun _ => mem_range_self _)
  have hg_S : ∀ n, ∀ x ∈ S, g n x = q x := fun n x hx => by
    induction n with
    | zero => exact (Classical.choose_spec hinit).1 x hx
    | succ n ih =>
      have hfx := (Classical.choose_spec (hstep n (seq n))).2.2.1 x
        (by change g n x ∈ q '' S; rw [ih]; exact ⟨x, hx, rfl⟩)
      change q ((seq (n + 1)).1.1 x) = q x; rw [hfx]; exact ih
  refine ⟨homeoOfCompact (Equiv.ofBijective gLim ⟨hgLim_inj, hgLim_surj⟩) hgLim_cont, fun x hx => ?_⟩
  have hcst : (fun n => g n x) = fun _ => q x := funext fun n => hg_S n x hx
  exact tendsto_nhds_unique (hg_tend x) (hcst ▸ tendsto_const_nhds)

lemma schoenflies_finish {d : ℕ} {φ : Space d → Space d} {A C D K : Set (Space d)}
    (hDA : D ⊆ A) (hDdef : D = {x | (3 / 10 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 6 / 10})
    (hKdef : K = C ∪ φ '' D)
    (hCsub : C ⊆ closedBall 0 (35 / 100))
    (hCdisj : ∀ w : Space d, (3 / 10 : ℝ) < ‖w‖ ∧ ‖w‖ < 4 / 5 → φ w ∉ C)
    (hinj : InjOn φ A)
    (hAdef : A = {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5})
    (hopen : ∀ W, IsOpen W → W ⊆ A → IsOpen (φ '' W))
    (hnorm_φ : ∀ x ∈ A, ‖x‖ - 1 / 100 < ‖φ x‖ ∧ ‖φ x‖ < ‖x‖ + 1 / 100)
    (hann : {y : Space d | (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 4} ⊆ φ '' A)
    (hK_bdd : ∀ y ∈ K, ‖y‖ ≤ 62 / 100)
    (hball45_K : closedBall (0 : Space d) (45 / 100) ⊆ K)
    (E : K ≃ₜ closedBall (0 : Space d) (6 / 10))
    (hΦ_collar : ∀ x (hx : x ∈ closedBall (0 : Space d) (6 / 10)),
      (1 / 2 : ℝ) ≤ ‖x‖ → (E.symm ⟨x, hx⟩).1 = φ x) :
    ∃ Φ : closedBall (0 : Space d) (6 / 10) → Space d,
      Continuous Φ ∧ Injective Φ ∧
      (∀ x (hx : x ∈ closedBall (0 : Space d) (6 / 10)), (1 / 2 : ℝ) ≤ ‖x‖ → Φ ⟨x, hx⟩ = φ x) ∧
      (∀ x : closedBall (0 : Space d) (6 / 10), ‖Φ x‖ ≤ 62 / 100) ∧
      (∀ x : closedBall (0 : Space d) (6 / 10), ∀ z,
        (55 / 100 : ℝ) < ‖z‖ ∧ ‖z‖ < 4 / 5 → Φ x = φ z → ‖z‖ ≤ 6 / 10) ∧
      (∀ W : Set (Space d), IsOpen W → W ⊆ ball 0 (6 / 10) →
        IsOpen (Φ '' {x | x.1 ∈ W})) := by
  subst hDdef; subst hKdef; subst hAdef
  let B₆ : Set (Space d) := closedBall 0 (6 / 10)
  let Φ : B₆ → Space d := fun x => (E.symm x).1
  have hKint_eq : Φ '' {x : B₆ | x.1 ∈ ball 0 (6 / 10)} =
      ball 0 (35 / 100) ∪ φ '' {x | (3 / 10 : ℝ) < ‖x‖ ∧ ‖x‖ < 6 / 10} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hxn : ‖x.1‖ < 6 / 10 := by rw [← dist_zero_right]; exact mem_ball.mp hx
      rcases (E.symm x).2 with hyC | ⟨z, hzD, hzy⟩
      · left; rw [mem_ball, dist_zero_right]
        by_contra hge; push Not at hge
        have h35 : ‖Φ x‖ ≤ 35 / 100 := by
          rw [← dist_zero_right]; exact mem_closedBall.mp (hCsub hyC)
        have hS' : (1 / 4 : ℝ) ≤ ‖Φ x‖ ∧ ‖Φ x‖ ≤ 3 / 4 := ⟨by linarith, by linarith⟩
        obtain ⟨w, hwA, hw⟩ := hann hS'
        have hwn := (hnorm_φ w hwA).2; rw [show φ w = Φ x from hw] at hwn
        exact hCdisj w ⟨by linarith, hwA.2⟩ (hw.symm ▸ hyC)
      · rcases eq_or_lt_of_le hzD.1 with hz3 | hz3
        · left; rw [mem_ball, dist_zero_right, show ‖Φ x‖ = ‖φ z‖ from congr_arg norm hzy.symm]
          linarith [(hnorm_φ z (hDA hzD)).2]
        · rcases eq_or_lt_of_le hzD.2 with hz6 | hz6
          · exfalso
            have hzB : z ∈ B₆ := mem_closedBall.mpr (by rw [dist_zero_right, hz6])
            have h1 : Φ ⟨z, hzB⟩ = Φ x := (hΦ_collar z hzB (by linarith)).trans hzy
            have h2 : z = x.1 := congr_arg Subtype.val (E.symm.injective (Subtype.ext h1))
            rw [h2] at hz6; linarith
          · right; exact ⟨z, ⟨hz3, hz6⟩, hzy⟩
    · intro hy
      have hyK : y ∈ C ∪ φ '' {x | (3 / 10 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 6 / 10} := by
        rcases hy with hb | ⟨z, hz, rfl⟩
        · exact hball45_K (ball_subset_closedBall (ball_subset_ball (by norm_num) hb))
        · exact Or.inr ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
      let eY : B₆ := E ⟨y, hyK⟩
      have hΦeY : Φ eY = y := congr_arg Subtype.val (E.symm_apply_apply ⟨y, hyK⟩)
      refine ⟨eY, ?_, hΦeY⟩
      have hle : ‖eY.1‖ ≤ 6 / 10 := by rw [← dist_zero_right]; exact mem_closedBall.mp eY.2
      show eY.1 ∈ ball 0 (6 / 10)
      rw [mem_ball, dist_zero_right]
      refine lt_of_le_of_ne hle fun h6 => ?_
      have hzy : φ eY.1 = y := (hΦ_collar eY.1 eY.2 (by linarith)).symm.trans hΦeY
      have hzA : (1 / 5 : ℝ) < ‖eY.1‖ ∧ ‖eY.1‖ < 4 / 5 := ⟨by linarith, by linarith⟩
      rcases hy with hb | ⟨w, hw, hwy⟩
      · have h1 : ‖y‖ < 35 / 100 := by rw [← dist_zero_right]; exact mem_ball.mp hb
        have h2 := (hnorm_φ eY.1 hzA).1; rw [hzy] at h2; linarith
      · have hwA : (1 / 5 : ℝ) < ‖w‖ ∧ ‖w‖ < 4 / 5 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have he : eY.1 = w := hinj hzA hwA (hzy.trans hwy.symm)
        rw [he] at h6; linarith [hw.2]
  have hKint_open : IsOpen (Φ '' {x : B₆ | x.1 ∈ ball 0 (6 / 10)}) := by
    rw [hKint_eq]
    exact isOpen_ball.union (hopen _ ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨Φ, continuous_subtype_val.comp E.symm.continuous,
    fun x₁ x₂ h => E.symm.injective (Subtype.ext h), hΦ_collar,
    fun x => hK_bdd _ (E.symm x).2, ?_, ?_⟩
  · intro x z hz hxz
    have hzA : (1 / 5 : ℝ) < ‖z‖ ∧ ‖z‖ < 4 / 5 := ⟨by linarith [hz.1], hz.2⟩
    rcases (E.symm x).2 with hyC | ⟨w, hwD, hwy⟩
    · have h1 : ‖Φ x‖ ≤ 35 / 100 := by
        rw [← dist_zero_right]; exact mem_closedBall.mp (hCsub hyC)
      have h2 := (hnorm_φ z hzA).1; rw [hxz] at h1; linarith
    · have he : w = z := hinj (hDA hwD) hzA (hwy.trans hxz)
      exact he ▸ hwD.2
  · intro W hW hWB
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp
      (E.symm.isOpenMap _ (hW.preimage continuous_subtype_val))
    have himg : Φ '' {x : B₆ | x.1 ∈ W} = Φ '' {x : B₆ | x.1 ∈ ball 0 (6 / 10)} ∩ V := by
      ext y; constructor
      · rintro ⟨x, hxW, rfl⟩
        have hm : E.symm x ∈ Subtype.val ⁻¹' V := hVeq ▸ ⟨x, hxW, rfl⟩
        exact ⟨⟨x, hWB hxW, rfl⟩, hm⟩
      · rintro ⟨⟨x, _, rfl⟩, hyV⟩
        have hm : E.symm x ∈ E.symm '' {x : B₆ | x.1 ∈ W} := hVeq.symm ▸ hyV
        obtain ⟨x', hx', hxx'⟩ := hm
        exact ⟨x', hx', congr_arg Subtype.val hxx'⟩
    rw [himg]; exact hKint_open.inter hV

lemma collared_schoenflies {d : ℕ} (hd : 2 ≤ d) {φ : Space d → Space d}
    (hcont : ContinuousOn φ {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5})
    (hinj : InjOn φ {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5})
    (hopen : ∀ W, IsOpen W → W ⊆ {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5} → IsOpen (φ '' W))
    (hclose : ∀ x, (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5 → ‖φ x - x‖ < 1 / 100) :
    ∃ Φ : closedBall (0 : Space d) (6 / 10) → Space d,
      Continuous Φ ∧ Injective Φ ∧
      (∀ x (hx : x ∈ closedBall (0 : Space d) (6 / 10)), (1 / 2 : ℝ) ≤ ‖x‖ → Φ ⟨x, hx⟩ = φ x) ∧
      (∀ x : closedBall (0 : Space d) (6 / 10), ‖Φ x‖ ≤ 62 / 100) ∧
      (∀ x : closedBall (0 : Space d) (6 / 10), ∀ z,
        (55 / 100 : ℝ) < ‖z‖ ∧ ‖z‖ < 4 / 5 → Φ x = φ z → ‖z‖ ≤ 6 / 10) ∧
      (∀ W : Set (Space d), IsOpen W → W ⊆ ball 0 (6 / 10) →
        IsOpen (Φ '' {x | x.1 ∈ W})) := by
  classical
  let A : Set (Space d) := {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5}
  have hAop : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hnorm_φ : ∀ x ∈ A, ‖x‖ - 1 / 100 < ‖φ x‖ ∧ ‖φ x‖ < ‖x‖ + 1 / 100 := fun x hx => by
    have h := hclose x hx
    have h1 := norm_sub_norm_le (φ x) x
    have h2 := norm_sub_norm_le x (φ x); rw [norm_sub_rev] at h2
    exact ⟨by linarith, by linarith⟩
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  -- Step 1: Annulus {1/4 ≤ ‖y‖ ≤ 3/4} ⊆ φ '' A
  have hann : {y : Space d | (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 4} ⊆ φ '' A := by
    let S := {y : Space d | (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 4}
    let A' := {x : Space d | (22 / 100 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 78 / 100}
    have hA'A : A' ⊆ A := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hA'c : IsCompact A' := Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx => by linarith [hx.2]⟩)
    have hcl : IsClosed (φ '' A') := (hA'c.image_of_continuousOn (hcont.mono hA'A)).isClosed
    have heq : S ∩ (φ '' A) = S ∩ (φ '' A') := by
      refine Subset.antisymm (fun y ⟨hyS, x, hxA, hxy⟩ => ⟨hyS, x, ?_, hxy⟩)
        (inter_subset_inter_right S (image_mono hA'A))
      subst hxy; have := hnorm_φ x hxA
      exact ⟨by linarith [hyS.1], by linarith [hyS.2]⟩
    let x₀ : Space d := (1 / 2 : ℝ) • e₀
    have hx₀A : x₀ ∈ A := by
      have : ‖x₀‖ = 1 / 2 := by simp [x₀, norm_smul, he₀]
      exact ⟨by linarith, by linarith⟩
    have hx₀S : φ x₀ ∈ S := by
      have hn : ‖x₀‖ = 1 / 2 := by simp [x₀, norm_smul, he₀]
      have := hnorm_φ x₀ hx₀A
      exact ⟨by linarith, by linarith⟩
    have : PreconnectedSpace S :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_annulus hd (by norm_num))
    have hclS : IsClosed (Subtype.val ⁻¹' (φ '' A) : Set S) :=
      isClosed_induced_iff.mpr ⟨φ '' A', hcl, by
        ext ⟨y, hy⟩; simp only [mem_preimage]
        exact ⟨fun h => ((Set.ext_iff.mp heq y).mpr ⟨hy, h⟩).2,
               fun h => ((Set.ext_iff.mp heq y).mp ⟨hy, h⟩).2⟩⟩
    have hopS : IsOpen (Subtype.val ⁻¹' (φ '' A) : Set S) :=
      (hopen A hAop Subset.rfl).preimage continuous_subtype_val
    have hsub : (univ : Set S) ⊆ Subtype.val ⁻¹' (φ '' A) :=
      IsPreconnected.subset_isClopen isPreconnected_univ ⟨hclS, hopS⟩
        ⟨⟨φ x₀, hx₀S⟩, mem_univ _, ⟨x₀, hx₀A, rfl⟩⟩
    intro y hy; exact hsub (mem_univ (⟨y, hy⟩ : S))
  -- Step 2: Compact sets C, D, K
  let U₃ := {x : Space d | (3 / 10 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5}
  have hU₃op : IsOpen U₃ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hU₃A : U₃ ⊆ A := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  let C : Set (Space d) := closedBall 0 (35 / 100) \ (φ '' U₃)
  have hCcl : IsClosed C := isClosed_closedBall.sdiff (hopen U₃ hU₃op hU₃A)
  have hCc : IsCompact C := (isCompact_closedBall 0 (35 / 100)).of_isClosed_subset hCcl sdiff_subset
  have hCsph : ∀ x : Space d, ‖x‖ = 3 / 10 → φ x ∈ C := fun x hx => by
    have hxA : x ∈ A := ⟨by linarith, by linarith⟩
    refine ⟨mem_closedBall.mpr (by simpa using (by linarith [(hnorm_φ x hxA).2] : ‖φ x‖ ≤ 35 / 100)), ?_⟩
    rintro ⟨z, hz, hzx⟩
    have := hinj (hU₃A hz) hxA hzx; linarith [this ▸ hz.1]
  have hCne : C.Nonempty :=
    ⟨φ ((3 / 10 : ℝ) • e₀), hCsph _ (by simp [norm_smul, he₀])⟩
  let D : Set (Space d) := {x | (3 / 10 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 6 / 10}
  have hDA : D ⊆ A := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hDc : IsCompact D := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx => by linarith [hx.2]⟩)
  let K : Set (Space d) := C ∪ φ '' D
  have hKc : IsCompact K := hCc.union (hDc.image_of_continuousOn (hcont.mono hDA))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hCD_inter : ∀ x ∈ D, φ x ∈ C ↔ ‖x‖ = 3 / 10 := fun x hx =>
    ⟨fun hC => le_antisymm (by_contra fun h => hC.2 ⟨x, ⟨lt_of_not_ge h, by linarith [hx.2]⟩, rfl⟩) hx.1,
     hCsph x⟩
  have hK_bdd : ∀ y ∈ K, ‖y‖ ≤ 62 / 100 := by
    rintro y (hyC | ⟨x, hxD, rfl⟩)
    · have : ‖y‖ ≤ 35 / 100 := by simpa using mem_closedBall.mp hyC.1
      linarith
    · linarith [(hnorm_φ x (hDA hxD)).2, hxD.2]
  have hball45 : ∀ y : Space d, ‖y‖ ≤ 45 / 100 →
      y ∈ C ∪ φ '' {x | (3 / 10 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 2} := by
    intro y hy
    by_cases h35 : ‖y‖ ≤ 35 / 100
    · by_cases hyC : y ∈ C
      · exact Or.inl hyC
      · have hyU : y ∈ φ '' U₃ := by
          by_contra h; exact hyC ⟨by simpa using h35, h⟩
        obtain ⟨x, hxU, rfl⟩ := hyU
        exact Or.inr ⟨x, ⟨hxU.1.le, by linarith [(hnorm_φ x (hU₃A hxU)).1]⟩, rfl⟩
    · push Not at h35
      have hyS : (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 3 / 4 := ⟨by linarith, by linarith⟩
      obtain ⟨x, hxA, hxy⟩ := hann hyS
      rw [← hxy] at h35 hy ⊢
      exact Or.inr ⟨x, ⟨by linarith [(hnorm_φ x hxA).2], by linarith [(hnorm_φ x hxA).1]⟩, rfl⟩
  have hball45_K : closedBall (0 : Space d) (45 / 100) ⊆ K := fun y hy => by
    rcases hball45 y (by simpa using mem_closedBall.mp hy) with h | ⟨x, hx, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩
  -- Step 3: Quotient map q : K → B₆
  let B₆ : Set (Space d) := closedBall 0 (6 / 10)
  let radQ : ℝ → ℝ := fun t => if t ≤ 1 / 2 then (5 / 2 : ℝ) * (t - 3 / 10) else t
  let invQ : ℝ → ℝ := fun s => if s ≤ 1 / 2 then 3 / 10 + (2 / 5 : ℝ) * s else s
  have hradQ_cont : Continuous radQ :=
    Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const fun t ht => by
      subst ht; norm_num
  have hinvQ_cont : Continuous invQ :=
    Continuous.if_le (by fun_prop) continuous_id continuous_id continuous_const fun s hs => by
      subst hs; norm_num
  let sqD : Space d → Space d := fun x => (radQ ‖x‖ / ‖x‖) • x
  let unsq : Space d → Space d := fun z => (invQ ‖z‖ / ‖z‖) • z
  have hsqD_norm : ∀ x ∈ D, ‖sqD x‖ = radQ ‖x‖ := fun x hx => by
    have hnn : 0 ≤ radQ ‖x‖ := by dsimp [radQ]; split_ifs <;> linarith [hx.1]
    have hxp : 0 < ‖x‖ := by linarith [hx.1]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnn hxp.le), div_mul_cancel₀ _ hxp.ne']
  have hunsq_D : ∀ z : Space d, 0 < ‖z‖ → ‖z‖ ≤ 6 / 10 →
      unsq z ∈ D ∧ (3 / 10 : ℝ) < ‖unsq z‖ ∧ sqD (unsq z) = z := by
    intro z hz0 hz6
    have hi : (3 / 10 : ℝ) < invQ ‖z‖ ∧ invQ ‖z‖ ≤ 6 / 10 := by
      dsimp [invQ]; split_ifs <;> constructor <;> linarith
    have hn : ‖unsq z‖ = invQ ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hz0.le), div_mul_cancel₀ _ hz0.ne']
    refine ⟨⟨hn ▸ hi.1.le, hn ▸ hi.2⟩, hn ▸ hi.1, ?_⟩
    have hri : radQ (invQ ‖z‖) = ‖z‖ := by dsimp [radQ, invQ]; split_ifs <;> linarith
    dsimp [sqD, unsq]; rw [hn, hri, smul_smul]
    have hip : invQ ‖z‖ ≠ 0 := by linarith
    field_simp [hz0.ne', hip]; exact one_smul _ _
  have hunsq_sqD : ∀ x ∈ D, (3 / 10 : ℝ) < ‖x‖ → unsq (sqD x) = x := by
    intro x hx hx3
    have hrp : 0 < radQ ‖x‖ := by dsimp [radQ]; split_ifs <;> linarith
    have hir : invQ (radQ ‖x‖) = ‖x‖ := by dsimp [invQ, radQ]; split_ifs <;> linarith
    dsimp [unsq]; rw [hsqD_norm x hx, hir]; dsimp [sqD]; rw [smul_smul]
    field_simp [hrp.ne', (show ‖x‖ ≠ 0 by linarith)]; exact one_smul _ _
  -- Homeomorphism φD : D ≃ₜ φ '' D
  let φD_fun : D → φ '' D := fun x => ⟨φ x.1, x.1, x.2, rfl⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  let φD : D ≃ₜ φ '' D := homeoOfCompact
    (Equiv.ofBijective φD_fun
      ⟨fun x₁ x₂ h => Subtype.ext (hinj (hDA x₁.2) (hDA x₂.2) (congr_arg Subtype.val h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩)
    ((continuousOn_iff_continuous_domRestrict.mp (hcont.mono hDA)).subtype_mk _)
  let q : K → B₆ := fun y =>
    if hy : y.1 ∈ φ '' D then
      ⟨sqD (φD.symm ⟨y.1, hy⟩).1, mem_closedBall.mpr <| by
        have hx := (φD.symm ⟨y.1, hy⟩).2
        rw [dist_zero_right, hsqD_norm _ hx]
        dsimp [radQ]; split_ifs <;> linarith [hx.2]⟩
    else ⟨0, mem_closedBall_self (by norm_num)⟩
  have hq_φ : ∀ x (hx : x ∈ D), (q ⟨φ x, Or.inr ⟨x, hx, rfl⟩⟩).1 = sqD x := fun x hx => by
    have hy : φ x ∈ φ '' D := ⟨x, hx, rfl⟩
    simp only [q, dif_pos hy]
    have : φD.symm ⟨φ x, hy⟩ = ⟨x, hx⟩ := φD.symm_apply_eq.mpr rfl
    rw [this]
  have hq_C : ∀ y : K, y.1 ∈ C → (q y).1 = 0 := fun y hyC => by
    by_cases hy : y.1 ∈ φ '' D
    · obtain ⟨x, hx, hxy⟩ := hy
      have : y = ⟨φ x, Or.inr ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy.symm
      rw [this, hq_φ x hx]
      have h3 : ‖x‖ = 3 / 10 := (hCD_inter x hx).mp (hxy ▸ hyC)
      dsimp [sqD, radQ]; rw [h3]; norm_num
    · dsimp only [q]; rw [dif_neg hy]
  have hq_cont : Continuous q := by
    have hcl1 : IsClosed {y : K | y.1 ∈ C} := hCcl.preimage continuous_subtype_val
    have hcl2 : IsClosed {y : K | y.1 ∈ φ '' D} :=
      (hDc.image_of_continuousOn (hcont.mono hDA)).isClosed.preimage continuous_subtype_val
    have huniv : {y : K | y.1 ∈ C} ∪ {y : K | y.1 ∈ φ '' D} = univ :=
      eq_univ_of_forall fun y => y.2
    rw [continuous_iff_isClosed]
    intro T hT
    have h1 : q ⁻¹' T ∩ {y : K | y.1 ∈ C} =
        if (⟨0, mem_closedBall_self (by norm_num)⟩ : B₆) ∈ T then {y : K | y.1 ∈ C} else ∅ := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      split_ifs with h0
      · exact ⟨And.right, fun hyC => ⟨by rwa [show q y = ⟨0, _⟩ from Subtype.ext (hq_C y hyC)], hyC⟩⟩
      · exact ⟨fun ⟨hT', hyC⟩ => h0 (by rwa [show q y = ⟨0, _⟩ from Subtype.ext (hq_C y hyC)] at hT'),
          False.elim⟩
    have hsq_c : Continuous (fun z : φ '' D => sqD (φD.symm z).1) :=
      ((hradQ_cont.comp (continuous_subtype_val.comp φD.symm.continuous).norm).div
        (continuous_subtype_val.comp φD.symm.continuous).norm
        fun z => norm_ne_zero_iff.mpr fun h0 => by
          have h0' : (φD.symm z).1 = 0 := h0
          have h3 : (3 / 10 : ℝ) ≤ ‖(φD.symm z).1‖ := (φD.symm z).2.1
          rw [h0', norm_zero] at h3; linarith).smul
        (continuous_subtype_val.comp φD.symm.continuous)
    have h2c : ContinuousOn q {y : K | y.1 ∈ φ '' D} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsubB : ∀ z : {y : K | y.1 ∈ φ '' D}, sqD (φD.symm ⟨z.1.1, z.2⟩).1 ∈ B₆ := fun z => by
        have hqeq : (q z.1).1 = sqD (φD.symm ⟨z.1.1, z.2⟩).1 := by
          have hz2 : z.1.1 ∈ φ '' D := z.2
          dsimp only [q]; rw [dif_pos hz2]
        rw [← hqeq]; exact (q z.1).2
      have hf2c : Continuous (fun z : {y : K | y.1 ∈ φ '' D} =>
          (⟨sqD (φD.symm ⟨z.1.1, z.2⟩).1, hsubB z⟩ : B₆)) :=
        (hsq_c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      refine hf2c.congr fun z => Subtype.ext ?_
      have hz2 : z.1.1 ∈ φ '' D := z.2
      change sqD (φD.symm ⟨z.1.1, z.2⟩).1 = (q z.1).1
      dsimp only [q]; rw [dif_pos hz2]
    obtain ⟨F2, hF2, hF2eq⟩ := continuousOn_iff_isClosed.mp h2c T hT
    have : q ⁻¹' T = (q ⁻¹' T ∩ {y : K | y.1 ∈ C}) ∪ (q ⁻¹' T ∩ {y : K | y.1 ∈ φ '' D}) := by
      rw [← inter_union_distrib_left, huniv, inter_univ]
    rw [this, h1, hF2eq]
    have h1cl : IsClosed (if (⟨0, mem_closedBall_self (by norm_num)⟩ : B₆) ∈ T
        then {y : K | y.1 ∈ C} else ∅) := by
      split_ifs; exact hcl1; exact isClosed_empty
    exact h1cl.union (hF2.inter hcl2)
  have hq_zero_iff : ∀ y : K, (q y).1 = 0 ↔ y.1 ∈ C := fun y => by
    refine ⟨fun h0 => ?_, hq_C y⟩
    rcases y.2 with hC | ⟨x, hx, hxy⟩
    · exact hC
    · have : y = ⟨φ x, Or.inr ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy.symm
      rw [this, hq_φ x hx] at h0
      have hr0 : radQ ‖x‖ = 0 := by rw [← hsqD_norm x hx, h0, norm_zero]
      have hx3 : ‖x‖ = 3 / 10 := by
        dsimp [radQ] at hr0; split_ifs at hr0 <;> linarith [hx.1]
      exact hxy ▸ hCsph x hx3
  have hq_inv : ∀ y : K, y.1 ∉ C → y.1 = φ (unsq (q y).1) := fun y hyC => by
    obtain ⟨x, hx, hxy⟩ := y.2.resolve_left hyC
    have hx3 : (3 / 10 : ℝ) < ‖x‖ :=
      lt_of_le_of_ne hx.1 fun h => hyC (hxy ▸ hCsph x h.symm)
    have : (q y).1 = sqD x := by
      have : y = ⟨φ x, Or.inr ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy.symm
      rw [this, hq_φ x hx]
    rw [this, hunsq_sqD x hx hx3, hxy]
  have hq_surj : Surjective q := fun z => by
    by_cases hz : z.1 = 0
    · obtain ⟨y₀, hy₀⟩ := hCne
      exact ⟨⟨y₀, Or.inl hy₀⟩, Subtype.ext ((hq_C ⟨y₀, Or.inl hy₀⟩ hy₀).trans hz.symm)⟩
    · have hz0 : 0 < ‖z.1‖ := norm_pos_iff.mpr hz
      have hz6 : ‖z.1‖ ≤ 6 / 10 := by simpa using mem_closedBall.mp z.2
      obtain ⟨huD, _, hsu⟩ := hunsq_D z.1 hz0 hz6
      exact ⟨⟨φ (unsq z.1), Or.inr ⟨unsq z.1, huD, rfl⟩⟩,
        Subtype.ext ((hq_φ _ huD).trans hsu)⟩
  have hq_collar : ∀ (x : Space d) (h5 : (1 / 2 : ℝ) ≤ ‖x‖) (h6 : ‖x‖ ≤ 6 / 10),
      (q ⟨φ x, Or.inr ⟨x, ⟨by linarith, h6⟩, rfl⟩⟩).1 = x := fun x h5 h6 => by
    rw [hq_φ x ⟨by linarith, h6⟩]
    have hxp : ‖x‖ ≠ 0 := by linarith
    have hr : radQ ‖x‖ = ‖x‖ := by dsimp [radQ]; split_ifs <;> linarith
    simp [sqD, hr, div_self hxp]
  have hq_45 : ∀ y : K, ‖y.1‖ ≤ 45 / 100 → ‖(q y).1‖ ≤ 1 / 2 := fun y hy => by
    rcases hball45 y.1 hy with hC | ⟨x, hx, hxy⟩
    · rw [hq_C y hC, norm_zero]; norm_num
    · have : y = ⟨φ x, Or.inr ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩⟩ := Subtype.ext hxy.symm
      rw [this, hq_φ x ⟨hx.1, by linarith [hx.2]⟩, hsqD_norm x ⟨hx.1, by linarith [hx.2]⟩]
      dsimp [radQ]; rw [if_pos hx.2]; linarith [hx.2]
  -- Step 4: One-step Bing shrink
  have hone_step : ∀ η δ : ℝ, 0 < η → η < 2 / 5 → 0 < δ →
      ∃ σ : K ≃ₜ K,
        (∀ y : K, (1 / 2 : ℝ) ≤ ‖(q y).1‖ → σ y = y) ∧
        (∀ y : K, dist (q (σ y)) (q y) ≤ 2 * η) ∧
        (∀ y₁ y₂ : K, (q (σ y₁)).1 = 0 → (q (σ y₂)).1 = 0 → dist y₁ y₂ < δ) := by
    intro η δ hη hη2 hδ
    obtain ⟨τ, hτn, hτfix, hτout⟩ := radialPL_homeo (d := d)
      (a := η / 2) (b := 1 / 2) (c := 6 / 10) (a' := η / 2) (b' := η)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    have hτ_B6 : ∀ x, ‖x‖ ≤ 6 / 10 → ‖τ x‖ ≤ 6 / 10 := fun x hx => by
      rw [hτn]; dsimp [radialPL]
      split_ifs with h1 h2
      · rw [div_self (by linarith : η / 2 ≠ 0)]; linarith
      · push Not at h1
        have : (η - η / 2) / (1 / 2 - η / 2) * (‖x‖ - η / 2) ≤ η - η / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      · push Not at h1 h2
        have : (6 / 10 - η) / (6 / 10 - 1 / 2) * (‖x‖ - 1 / 2) ≤ 6 / 10 - η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
        linarith
    have hτ_pos : ∀ x, 0 < ‖x‖ → 0 < ‖τ x‖ := fun x hx => by
      rw [hτn]; dsimp [radialPL]
      split_ifs with h1 h2 h3
      · positivity
      · push Not at h1
        exact add_pos (by linarith) (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
      · push Not at h1 h2
        exact add_pos hη (mul_pos (div_pos (by linarith) (by linarith)) (by linarith))
      · exact hx
    have hτ_symm_B6 : ∀ x, ‖x‖ ≤ 6 / 10 → ‖τ.symm x‖ ≤ 6 / 10 := fun x hx => by
      by_contra hgt; push Not at hgt
      have heq : τ.symm x = x := by
        have h1 := hτout (τ.symm x) hgt.le; rw [τ.apply_symm_apply] at h1; exact h1.symm
      rw [heq] at hgt; linarith
    have hτ_symm_fix : ∀ x, ‖x‖ ≤ η / 2 → τ.symm x = x := fun x hx =>
      τ.injective (by rw [τ.apply_symm_apply, hτfix x rfl hx])
    have hτ_symm_pos : ∀ x, 0 < ‖x‖ → 0 < ‖τ.symm x‖ := fun x hx => by
      by_contra h0
      have : τ.symm x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      have : x = 0 := by rw [← τ.apply_symm_apply x, this, hτfix 0 rfl (by simp; linarith)]
      simp [this] at hx
    have hmk : ∀ T : Space d → Space d, Continuous T →
        (∀ x, ‖x‖ ≤ 6 / 10 → ‖T x‖ ≤ 6 / 10) →
        (∀ x, 0 < ‖x‖ → 0 < ‖T x‖) →
        (∀ x, ‖x‖ ≤ η / 2 → T x = x) →
        ∃ Ψ : K → K, Continuous Ψ ∧
          (∀ y : K, y.1 ∈ C → Ψ y = y) ∧
          (∀ y : K, (q (Ψ y)).1 = T (q y).1) := by
      intro T hTc hTB hTp hTf
      let Ψ : K → K := fun y =>
        if hy : y.1 ∈ C then y
        else
          have h0 : 0 < ‖(q y).1‖ :=
            norm_pos_iff.mpr fun h => hy ((hq_zero_iff y).mp h)
          have h6 : ‖(q y).1‖ ≤ 6 / 10 := by simpa using mem_closedBall.mp (q y).2
          ⟨φ (unsq (T (q y).1)),
            Or.inr ⟨_, (hunsq_D (T (q y).1) (hTp _ h0) (hTB _ h6)).1, rfl⟩⟩
      have hΨC : ∀ y : K, y.1 ∈ C → Ψ y = y := fun y hy => dif_pos hy
      have hΨfix : ∀ y : K, ‖(q y).1‖ ≤ η / 2 → Ψ y = y := fun y hle => by
        by_cases hy : y.1 ∈ C
        · exact dif_pos hy
        · apply Subtype.ext; simp only [Ψ, dif_neg hy, hTf _ hle]; exact (hq_inv y hy).symm
      have hΨq : ∀ y : K, (q (Ψ y)).1 = T (q y).1 := fun y => by
        by_cases hy : y.1 ∈ C
        · rw [hΨC y hy, hq_C y hy, hTf 0 (by simp; linarith)]
        · have h0 : 0 < ‖(q y).1‖ := norm_pos_iff.mpr fun h => hy ((hq_zero_iff y).mp h)
          have h6 : ‖(q y).1‖ ≤ 6 / 10 := by simpa using mem_closedBall.mp (q y).2
          have hd := hunsq_D (T (q y).1) (hTp _ h0) (hTB _ h6)
          simp only [Ψ, dif_neg hy]; rw [hq_φ _ hd.1, hd.2.2]
      have hΨc : Continuous Ψ := by
        let F₁ : Set K := {y | ‖(q y).1‖ ≤ η / 2}
        let F₂ : Set K := {y | η / 2 ≤ ‖(q y).1‖}
        have hF₁ : IsClosed F₁ := isClosed_le (continuous_subtype_val.comp hq_cont).norm continuous_const
        have hF₂ : IsClosed F₂ := isClosed_le continuous_const (continuous_subtype_val.comp hq_cont).norm
        have hc1 : ContinuousOn Ψ F₁ := continuousOn_id.congr fun y hy => hΨfix y hy
        have hc2 : ContinuousOn Ψ F₂ := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hTq : Continuous (fun z : F₂ => T (q z.1).1) :=
            hTc.comp (continuous_subtype_val.comp (hq_cont.comp continuous_subtype_val))
          have hTne : ∀ z : F₂, T (q z.1).1 ≠ 0 := fun z =>
            norm_pos_iff.mp (hTp (q z.1).1 (lt_of_lt_of_le (half_pos hη) z.2))
          have hun : Continuous (fun z : F₂ => unsq (T (q z.1).1)) :=
            ((hinvQ_cont.comp hTq.norm).div hTq.norm fun z => norm_ne_zero_iff.mpr (hTne z)).smul hTq
          have hunD : ∀ z : F₂, unsq (T (q z.1).1) ∈ D := fun z =>
            (hunsq_D _ (norm_pos_iff.mpr (hTne z))
              (hTB _ (by rw [← dist_zero_right]; exact mem_closedBall.mp (q z.1).2))).1
          have hbase : Continuous (fun z : F₂ =>
              (⟨φ (unsq (T (q z.1).1)), Or.inr ⟨_, hunD z, rfl⟩⟩ : K)) :=
            (hcont.comp_continuous hun fun z => hDA (hunD z)).subtype_mk _
          refine hbase.congr fun z => Subtype.ext ?_
          have hnC : z.1.1 ∉ C := fun hC => by
            have hz2 : η / 2 ≤ ‖(q z.1).1‖ := z.2
            rw [hq_C z.1 hC, norm_zero] at hz2; linarith
          change φ (unsq (T (q z.1).1)) = (Ψ z.1).1
          simp only [Ψ, dif_neg hnC]
        rw [continuous_iff_isClosed]; intro S hS
        obtain ⟨A₁, hA₁, h1⟩ := continuousOn_iff_isClosed.mp hc1 S hS
        obtain ⟨A₂, hA₂, h2⟩ := continuousOn_iff_isClosed.mp hc2 S hS
        have : Ψ ⁻¹' S = (Ψ ⁻¹' S ∩ F₁) ∪ (Ψ ⁻¹' S ∩ F₂) := by
          rw [← inter_union_distrib_left,
            show F₁ ∪ F₂ = univ from eq_univ_of_forall fun y => le_total ‖(q y).1‖ (η / 2), inter_univ]
        rw [this, h1, h2]; exact (hA₁.inter hF₁).union (hA₂.inter hF₂)
      exact ⟨Ψ, hΨc, hΨC, hΨq⟩
    obtain ⟨Ψf, hΨfc, hΨfC, hΨfq⟩ := hmk τ τ.continuous hτ_B6 hτ_pos (fun x => hτfix x rfl)
    obtain ⟨Ψg, hΨgc, hΨgC, hΨgq⟩ :=
      hmk τ.symm τ.symm.continuous hτ_symm_B6 hτ_symm_pos hτ_symm_fix
    have hlinv : ∀ y, Ψg (Ψf y) = y := fun y => by
      by_cases hy : y.1 ∈ C
      · rw [hΨfC y hy, hΨgC y hy]
      · have hqeq : (q (Ψg (Ψf y))).1 = (q y).1 := by rw [hΨgq, hΨfq, τ.symm_apply_apply]
        have hnC : (Ψg (Ψf y)).1 ∉ C := fun hC =>
          hy ((hq_zero_iff y).mp (hqeq.symm.trans (hq_C _ hC)))
        exact Subtype.ext ((hq_inv _ hnC).trans (hqeq ▸ (hq_inv y hy).symm))
    have hrinv : ∀ y, Ψf (Ψg y) = y := fun y => by
      by_cases hy : y.1 ∈ C
      · rw [hΨgC y hy, hΨfC y hy]
      · have hqeq : (q (Ψf (Ψg y))).1 = (q y).1 := by rw [hΨfq, hΨgq, τ.apply_symm_apply]
        have hnC : (Ψf (Ψg y)).1 ∉ C := fun hC =>
          hy ((hq_zero_iff y).mp (hqeq.symm.trans (hq_C _ hC)))
        exact Subtype.ext ((hq_inv _ hnC).trans (hqeq ▸ (hq_inv y hy).symm))
    let Ψ : K ≃ₜ K := ⟨⟨Ψf, Ψg, hlinv, hrinv⟩, hΨfc, hΨgc⟩
    obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous Ψ.continuous) δ hδ
    let r' := min (δ' / 3) (1 / 10)
    have hr' : 0 < r' := lt_min (by positivity) (by norm_num)
    obtain ⟨ρ, hρn, _, hρout⟩ := radialPL_homeo (d := d)
      (a := 35 / 100) (b := 40 / 100) (c := 45 / 100) (a' := r') (b' := 40 / 100)
      (by norm_num) (by norm_num) (by norm_num) hr'
      (by have : r' ≤ 1 / 10 := min_le_right _ _; linarith) (by norm_num)
    have hρ_K : ∀ x : Space d, x ∈ K → ρ x ∈ K := fun x hx => by
      by_cases h45 : ‖x‖ ≤ 45 / 100
      · refine hball45_K (mem_closedBall.mpr ?_); rw [dist_zero_right, hρn]
        have hr'1 : r' ≤ 1 / 10 := min_le_right _ _
        dsimp [radialPL]; split_ifs with h1 h2
        · have : r' / (35 / 100) * ‖x‖ ≤ r' := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
            exact mul_le_mul_of_nonneg_left h1 hr'.le
          linarith
        · push Not at h1
          have : (40 / 100 - r') / (40 / 100 - 35 / 100) * (‖x‖ - 35 / 100) ≤ 40 / 100 - r' := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
          linarith
        · push Not at h1 h2
          have : (45 / 100 - 40 / 100) / (45 / 100 - 40 / 100) * (‖x‖ - 40 / 100) ≤ 5 / 100 := by
            rw [div_self (by norm_num)]; linarith
          linarith
      · push Not at h45; rwa [hρout x h45.le]
    have hρs_K : ∀ x : Space d, x ∈ K → ρ.symm x ∈ K := fun x hx => by
      by_cases h45 : ‖ρ.symm x‖ ≤ 45 / 100
      · exact hball45_K (mem_closedBall.mpr (by rwa [dist_zero_right]))
      · push Not at h45
        have he : ρ.symm x = x := by
          have h1 := hρout (ρ.symm x) h45.le; rw [ρ.apply_symm_apply] at h1; exact h1.symm
        rwa [he]
    let ρK : K ≃ₜ K :=
      ⟨⟨fun y => ⟨ρ y.1, hρ_K y.1 y.2⟩, fun y => ⟨ρ.symm y.1, hρs_K y.1 y.2⟩,
        fun y => Subtype.ext (ρ.symm_apply_apply y.1),
        fun y => Subtype.ext (ρ.apply_symm_apply y.1)⟩,
       (ρ.continuous.comp continuous_subtype_val).subtype_mk _,
       (ρ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let σ : K ≃ₜ K := Ψ.symm.trans (ρK.symm.trans Ψ)
    have hσ_fix : ∀ y : K, η < ‖(q y).1‖ → σ y = y := fun y hgt => by
      have hgt45 : (45 / 100 : ℝ) < ‖(Ψ.symm y).1‖ := by
        by_contra hle; push Not at hle
        have h1 : ‖(q (Ψ.symm y)).1‖ ≤ 1 / 2 := hq_45 _ hle
        have h2 : ‖(q y).1‖ = ‖τ (q (Ψ.symm y)).1‖ := by
          have := hΨfq (Ψ.symm y); change (q (Ψ (Ψ.symm y))).1 = _ at this
          rw [Ψ.apply_symm_apply] at this; rw [this]
        have h3 : ‖τ (q (Ψ.symm y)).1‖ ≤ η := by
          rw [hτn]; dsimp [radialPL]; split_ifs with g1
          · rw [div_self (by linarith : η / 2 ≠ 0)]; linarith
          · push Not at g1
            have : (η - η / 2) / (1 / 2 - η / 2) * (‖(q (Ψ.symm y)).1‖ - η / 2) ≤ η - η / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
            linarith
        linarith
      have hρs_eq : ρ.symm (Ψ.symm y).1 = (Ψ.symm y).1 :=
        ρ.injective (by rw [ρ.apply_symm_apply, hρout _ hgt45.le])
      have hρK_eq : ρK.symm (Ψ.symm y) = Ψ.symm y := Subtype.ext hρs_eq
      change Ψ (ρK.symm (Ψ.symm y)) = y
      rw [hρK_eq, Ψ.apply_symm_apply]
    refine ⟨σ, fun y hy => hσ_fix y (by linarith), fun y => ?_, fun y₁ y₂ h1 h2 => ?_⟩
    · by_cases hgt : η < ‖(q y).1‖
      · rw [hσ_fix y hgt, dist_self]; linarith
      · push Not at hgt
        have hσ_le : ‖(q (σ y)).1‖ ≤ η := by
          by_contra hgt'; push Not at hgt'
          have : σ (σ y) = σ y := hσ_fix (σ y) hgt'
          exact absurd (σ.injective this ▸ hgt') (not_lt.mpr hgt)
        calc dist (q (σ y)) (q y) = ‖(q (σ y)).1 - (q y).1‖ := rfl
          _ ≤ ‖(q (σ y)).1‖ + ‖(q y).1‖ := norm_sub_le _ _
          _ ≤ 2 * η := by linarith
    · have hmem : ∀ y : K, (q (σ y)).1 = 0 → ‖(Ψ.symm y).1‖ ≤ r' := fun y hz => by
        have hC1 : (σ y).1 ∈ C := (hq_zero_iff _).mp hz
        have hC2 : (ρK.symm (Ψ.symm y)).1 ∈ C := by
          have hq1 : (q (σ y)).1 = τ (q (ρK.symm (Ψ.symm y))).1 := hΨfq _
          rw [hz] at hq1
          have : (q (ρK.symm (Ψ.symm y))).1 = 0 := by
            by_contra hne
            exact absurd hq1.symm
              (norm_pos_iff.mp (hτ_pos (q (ρK.symm (Ψ.symm y))).1 (norm_pos_iff.mpr hne)))
          exact (hq_zero_iff _).mp this
        have h35 : ‖ρ.symm (Ψ.symm y).1‖ ≤ 35 / 100 := by
          rw [← dist_zero_right]; exact mem_closedBall.mp hC2.1
        have : ‖(Ψ.symm y).1‖ = radialPL (35 / 100) (40 / 100) (45 / 100) r' (40 / 100)
            ‖ρ.symm (Ψ.symm y).1‖ := by
          conv_lhs => rw [← ρ.apply_symm_apply (Ψ.symm y).1]
          exact hρn _
        rw [this]; dsimp [radialPL]; rw [if_pos h35]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_left h35 hr'.le
      have hd12 : dist (Ψ.symm y₁) (Ψ.symm y₂) < δ' := by
        have n1 := hmem y₁ h1; have n2 := hmem y₂ h2
        have hr'd : r' ≤ δ' / 3 := min_le_left _ _
        calc dist (Ψ.symm y₁) (Ψ.symm y₂) = ‖(Ψ.symm y₁).1 - (Ψ.symm y₂).1‖ := rfl
          _ ≤ ‖(Ψ.symm y₁).1‖ + ‖(Ψ.symm y₂).1‖ := norm_sub_le _ _
          _ < δ' := by linarith
      simpa using huc hd12
  -- Step 5: Apply abstract Bing shrinking
  have : CompleteSpace B₆ := isClosed_closedBall.completeSpace_coe
  let Scol : Set K := {y | (1 / 2 : ℝ) ≤ ‖(q y).1‖}
  obtain ⟨E, hEcol⟩ := bing_shrink_homeo q ⟨0, mem_closedBall_self (by norm_num)⟩ Scol
    hq_cont hq_surj
    (fun y₁ y₂ hne heq => by
      have hz : (q y₁).1 ≠ 0 := fun h => hne (Subtype.ext h)
      have hv : (q y₁).1 = (q y₂).1 := congr_arg Subtype.val heq
      have n1 : y₁.1 ∉ C := fun h => hz (hq_C y₁ h)
      have n2 : y₂.1 ∉ C := fun h => hz (hv.trans (hq_C y₂ h))
      exact Subtype.ext ((hq_inv y₁ n1).trans (hv ▸ (hq_inv y₂ n2).symm)))
    (fun η δ hη hη2 hδ => by
      obtain ⟨σ, hfix, hdist, hdiam⟩ := hone_step η δ hη hη2 hδ
      exact ⟨σ, fun y ⟨w, hw, hwy⟩ => hfix y (by rw [← hwy]; exact hw), hdist,
        fun y₁ y₂ h1 h2 => hdiam y₁ y₂ (congr_arg Subtype.val h1) (congr_arg Subtype.val h2)⟩)
  exact schoenflies_finish hDA rfl rfl sdiff_subset
    (fun w hw (hC : φ w ∈ C) => hC.2 ⟨w, hw, rfl⟩)
    hinj rfl hopen hnorm_φ hann hK_bdd hball45_K E fun x hx h5 => by
      have h6 : ‖x‖ ≤ 6 / 10 := by rw [← dist_zero_right]; exact mem_closedBall.mp hx
      let y : K := ⟨φ x, Or.inr ⟨x, ⟨by linarith, h6⟩, rfl⟩⟩
      have hqy : q y = ⟨x, hx⟩ := Subtype.ext (hq_collar x h5 h6)
      have hyS : y ∈ Scol := by change (1 / 2 : ℝ) ≤ ‖(q y).1‖; rw [hqy]; exact h5
      exact congr_arg Subtype.val (E.symm_apply_eq.mpr ((hEcol y hyS).trans hqy).symm)

/-! ### Section 4: Periodic gluing, target uncountability, and main theorem -/

lemma local_zero_ge2 {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    {f : (Space d ≃ₜ Space d) → V}
    (hfc : @Continuous _ _ (TopologicalSpace.induced toCMap inferInstance) _ f)
    (hf : ∀ h k, f (h.trans k) = f h + f k) :
    ∃ (K₀ : Set (Space d)) (ε₀ : ℝ), IsCompact K₀ ∧ 0 < ε₀ ∧
      ∀ h : Space d ≃ₜ Space d, (∀ y ∈ K₀, dist (h y) y < ε₀) → f h = 0 := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨α, hα, hper, himm⟩ := exists_alpha_immersion d hd0
  have h0P : ∀ m : Fin d → ℤ, (1 / 5 : ℝ) ≤ ‖(0 : Space d) - (pStar d + latVec d m)‖ :=
    fun m => (by linarith [Real.two_le_pi] : (1 / 5 : ℝ) ≤ Real.pi).trans (pi_le_norm_sub_pStar hd0 m)
  obtain ⟨Ψ₀, δ₀, hδ₀, hΨ₀⟩ := global_chart_at_zero hα (himm 0 h0P)
  obtain ⟨K₀, ε₀, hK₀, hε₀, hpull⟩ :=
    pullback_punctured_torus hd0 hα hper himm (δ₀ / 2) (half_pos hδ₀)
  refine ⟨K₀, ε₀, hK₀, hε₀, fun h hclose => ?_⟩
  let U : Set (Space d) :=
    {θ | ∀ m : Fin d → ℤ, (1 / 5 : ℝ) < ‖θ - (pStar d + latVec d m)‖}
  obtain ⟨φ, hφα, hφd, hφeq, hφcont, hφinj, hφopen⟩ := hpull h hclose
  let A : Set (Space d) := {x | (1 / 5 : ℝ) < ‖x‖ ∧ ‖x‖ < 4 / 5}
  have hAU : ∀ x ∈ A, ∀ m : Fin d → ℤ, pStar d + latVec d m + x ∈ U := by
    intro x hx m m'
    by_cases hmm : m' = m
    · subst hmm; simpa using hx.1
    · have hlat : 2 * Real.pi ≤ ‖latVec d m - latVec d m'‖ := by
        rw [← latVec_sub]; exact norm_latVec_ge_two_pi (sub_ne_zero.mpr (Ne.symm hmm))
      have h1 := norm_sub_norm_le (latVec d m - latVec d m') (-x)
      have heq : (latVec d m - latVec d m') - (-x) =
          (pStar d + latVec d m + x) - (pStar d + latVec d m') := by abel
      rw [heq, norm_neg] at h1; linarith [Real.two_le_pi, hx.2]
  have hAU0 : ∀ x ∈ A, pStar d + x ∈ U := fun x hx => by
    simpa [latVec_zero] using hAU x hx 0
  let φ₀ : Space d → Space d := fun x => φ (pStar d + x) - pStar d
  have hφ₀_shift : ∀ x ∈ A, ∀ m, φ (pStar d + latVec d m + x) =
      pStar d + latVec d m + φ₀ x := fun x hx m => by
    have : pStar d + latVec d m + x = (pStar d + x) + latVec d m := by abel
    rw [this, hφeq _ (hAU0 x hx) m]; dsimp [φ₀]; abel
  obtain ⟨Φ, hΦc, hΦinj, hΦcol, hΦbdd, hΦcap, hΦopen⟩ := collared_schoenflies hd (φ := φ₀)
    ((hφcont.comp (continuous_const.add continuous_id).continuousOn hAU0).sub continuousOn_const)
    (fun x₁ hx₁ x₂ hx₂ heq => add_left_cancel (hφinj (hAU0 x₁ hx₁) (hAU0 x₂ hx₂) (sub_left_injective heq)))
    (fun W hW hWA => by
      have himg : φ₀ '' W = (Homeomorph.subRight (pStar d)) ''
          (φ '' ((Homeomorph.addLeft (pStar d)) '' W)) := by
        ext y; simp only [φ₀, mem_image, Homeomorph.coe_subRight, Homeomorph.coe_addLeft]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨pStar d + x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [himg]
      exact (Homeomorph.subRight _).isOpenMap _ (hφopen _
        ((Homeomorph.addLeft _).isOpenMap W hW) (by rintro _ ⟨x, hx, rfl⟩; exact hAU0 x (hWA hx))))
    (fun x hx => by
      have : φ₀ x - x = φ (pStar d + x) - (pStar d + x) := by dsimp [φ₀]; abel
      rw [this]; exact lt_of_lt_of_le (hφd _ (hAU0 x hx)) (min_le_right _ _))
  have huniq_m : ∀ (θ : Space d) (m₁ m₂ : Fin d → ℤ),
      ‖θ - (pStar d + latVec d m₁)‖ < 1 → ‖θ - (pStar d + latVec d m₂)‖ < 1 → m₁ = m₂ := by
    intro θ m₁ m₂ h1 h2
    by_contra hne
    have hlat : 2 * Real.pi ≤ ‖latVec d m₂ - latVec d m₁‖ := by
      rw [← latVec_sub]; exact norm_latVec_ge_two_pi (sub_ne_zero.mpr (Ne.symm hne))
    have heq : latVec d m₂ - latVec d m₁ =
        (θ - (pStar d + latVec d m₁)) - (θ - (pStar d + latVec d m₂)) := by abel
    have := heq ▸ norm_sub_le (θ - (pStar d + latVec d m₁)) (θ - (pStar d + latVec d m₂))
    linarith [Real.two_le_pi]
  let g : Space d → Space d := fun θ =>
    if hm : ∃ m : Fin d → ℤ, ‖θ - (pStar d + latVec d m)‖ ≤ 55 / 100 then
      pStar d + latVec d (Classical.choose hm) +
        Φ ⟨θ - (pStar d + latVec d (Classical.choose hm)), mem_closedBall.mpr (by
          rw [dist_zero_right]
          have hcm : ‖θ - (pStar d + latVec d (Classical.choose hm))‖ ≤ 55 / 100 :=
            Classical.choose_spec hm
          linarith)⟩
    else φ θ
  have hg_ball : ∀ (m : Fin d → ℤ) (θ : Space d) (hθ : ‖θ - (pStar d + latVec d m)‖ < 6 / 10),
      g θ = pStar d + latVec d m + Φ ⟨θ - (pStar d + latVec d m),
        mem_closedBall.mpr (by rw [dist_zero_right]; exact hθ.le)⟩ := by
    intro m θ hθ
    by_cases hm : ∃ m', ‖θ - (pStar d + latVec d m')‖ ≤ 55 / 100
    · have heqm : Classical.choose hm = m :=
        huniq_m θ _ m (by linarith [Classical.choose_spec hm]) (by linarith)
      simp only [g, dif_pos hm, heqm]
    · have hnot : ¬∃ m', ‖θ - (pStar d + latVec d m')‖ ≤ 55 / 100 := hm
      push Not at hm
      have h55 : (55 / 100 : ℝ) < ‖θ - (pStar d + latVec d m)‖ := hm m
      set u := θ - (pStar d + latVec d m)
      have huA : u ∈ A := ⟨by linarith, by linarith⟩
      simp only [g, dif_neg hnot]
      rw [hΦcol u (mem_closedBall.mpr (by rw [dist_zero_right]; exact hθ.le)) (by linarith)]
      have : θ = pStar d + latVec d m + u := by dsimp [u]; abel
      conv_lhs => rw [this]
      exact hφ₀_shift u huA m
  let U' : Set (Space d) :=
    {θ | ∀ m : Fin d → ℤ, (52 / 100 : ℝ) < ‖θ - (pStar d + latVec d m)‖}
  have hU'U : U' ⊆ U := fun θ hθ m => lt_trans (by norm_num) (hθ m)
  have hU'op : IsOpen U' := by
    rw [Metric.isOpen_iff]; intro z hz
    by_cases hex : ∃ m, ‖z - (pStar d + latVec d m)‖ < 1
    · obtain ⟨m₀, hm₀⟩ := hex
      set r := min ((‖z - (pStar d + latVec d m₀)‖ - 52 / 100) / 2) (1 / 10)
      refine ⟨r, lt_min (by linarith [hz m₀]) (by norm_num), fun w hw m => ?_⟩
      have hwz : ‖w - z‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hw
      have h1 := norm_sub_norm_le (z - (pStar d + latVec d m)) (z - w)
      have heq : (z - (pStar d + latVec d m)) - (z - w) = w - (pStar d + latVec d m) := by abel
      rw [heq, norm_sub_rev z w] at h1
      by_cases hmm : m = m₀
      · rw [hmm] at h1 ⊢
        have hr1 : r ≤ (‖z - (pStar d + latVec d m₀)‖ - 52 / 100) / 2 := min_le_left _ _
        linarith [hz m₀]
      · have hge1 : 1 ≤ ‖z - (pStar d + latVec d m)‖ :=
          not_lt.mp fun h => hmm (huniq_m z m m₀ h hm₀)
        have hr2 : r ≤ 1 / 10 := min_le_right _ _
        linarith
    · push Not at hex
      refine ⟨1 / 10, by norm_num, fun w hw m => ?_⟩
      have hwz : ‖w - z‖ < 1 / 10 := by simpa [dist_eq_norm] using mem_ball.mp hw
      have h1 := norm_sub_norm_le (z - (pStar d + latVec d m)) (z - w)
      have heq : (z - (pStar d + latVec d m)) - (z - w) = w - (pStar d + latVec d m) := by abel
      rw [heq, norm_sub_rev z w] at h1; linarith [hex m]
  have hg_U' : ∀ θ ∈ U', g θ = φ θ := fun θ hθ => by
    by_cases hm : ∃ m, ‖θ - (pStar d + latVec d m)‖ ≤ 55 / 100
    · set m := Classical.choose hm
      have h55 : ‖θ - (pStar d + latVec d m)‖ ≤ 55 / 100 := Classical.choose_spec hm
      have h52 : (52 / 100 : ℝ) < ‖θ - (pStar d + latVec d m)‖ := hθ m
      have hgm : g θ = pStar d + latVec d m + Φ ⟨θ - (pStar d + latVec d m),
          mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩ := dif_pos hm
      rw [hgm, hΦcol _ _ (by linarith)]
      have huA : θ - (pStar d + latVec d m) ∈ A := ⟨by linarith, by linarith⟩
      have hsh := hφ₀_shift _ huA m
      have hadd : pStar d + latVec d m + (θ - (pStar d + latVec d m)) = θ := by abel
      rw [hadd] at hsh; exact hsh.symm
    · simp [g, dif_neg hm]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro θ
    by_cases hex : ∃ m, ‖θ - (pStar d + latVec d m)‖ < 6 / 10
    · obtain ⟨m, hm⟩ := hex
      have hmem : ball (pStar d + latVec d m) (6 / 10) ∈ 𝓝 θ :=
        isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hm)
      let clamp : Space d → closedBall (0 : Space d) (6 / 10) := fun v =>
        if hv : ‖v‖ ≤ 6 / 10 then ⟨v, by rwa [mem_closedBall, dist_zero_right]⟩
        else ⟨0, mem_closedBall_self (by norm_num)⟩
      let locFun : Space d → Space d := fun z =>
        pStar d + latVec d m + Φ (clamp (z - (pStar d + latVec d m)))
      have hco : ContinuousOn locFun (ball (pStar d + latVec d m) (6 / 10)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hlc : Continuous (fun z : ball (pStar d + latVec d m) (6 / 10) =>
            pStar d + latVec d m + Φ ⟨z.1 - (pStar d + latVec d m),
              mem_closedBall.mpr (by rw [dist_zero_right]; exact (by simpa [dist_eq_norm] using mem_ball.mp z.2 : ‖z.1 - _‖ < 6 / 10).le)⟩) :=
          continuous_const.add (hΦc.comp ((continuous_subtype_val.sub continuous_const).subtype_mk _))
        refine hlc.congr fun z => ?_
        have hlt : ‖z.1 - (pStar d + latVec d m)‖ < 6 / 10 := by
          simpa [dist_eq_norm] using mem_ball.mp z.2
        simp only [Set.domRestrict_apply, locFun, clamp, dif_pos hlt.le]
      refine (hco.continuousAt hmem).congr (eventually_of_mem hmem fun z hz => ?_)
      have hlt : ‖z - (pStar d + latVec d m)‖ < 6 / 10 := by
        simpa [dist_eq_norm] using mem_ball.mp hz
      simp only [locFun, clamp, dif_pos hlt.le]
      exact (hg_ball m z hlt).symm
    · push Not at hex
      have hθU' : θ ∈ U' := fun m => lt_of_lt_of_le (by norm_num) (hex m)
      exact ((hφcont.mono hU'U).continuousAt (hU'op.mem_nhds hθU')).congr
        (eventually_of_mem (hU'op.mem_nhds hθU') fun z hz => (hg_U' z hz).symm)
  have hg_open : IsOpenMap g := fun W hW => by
    have hcov : W = (W ∩ U') ∪ ⋃ m : Fin d → ℤ, W ∩ ball (pStar d + latVec d m) (6 / 10) := by
      ext θ; simp only [mem_union, mem_inter_iff, mem_iUnion]
      refine ⟨fun hθ => ?_, fun h => h.elim And.left fun ⟨_, h, _⟩ => h⟩
      by_cases hex : ∃ m, ‖θ - (pStar d + latVec d m)‖ < 6 / 10
      · obtain ⟨m, hm⟩ := hex; exact Or.inr ⟨m, hθ, by simpa [dist_eq_norm] using hm⟩
      · push Not at hex; exact Or.inl ⟨hθ, fun m => lt_of_lt_of_le (by norm_num) (hex m)⟩
    rw [hcov, image_union, image_iUnion]
    refine IsOpen.union ?_ (isOpen_iUnion fun m => ?_)
    · have : g '' (W ∩ U') = φ '' (W ∩ U') := image_congr fun z hz => hg_U' z hz.2
      rw [this]; exact hφopen _ (hW.inter hU'op) (inter_subset_right.trans hU'U)
    · let V := (Homeomorph.subRight (pStar d + latVec d m)) ''
          (W ∩ ball (pStar d + latVec d m) (6 / 10))
      have hVop : IsOpen V :=
        (Homeomorph.subRight _).isOpenMap _ (hW.inter isOpen_ball)
      have hVB : V ⊆ ball 0 (6 / 10) := by
        rintro _ ⟨z, ⟨_, hz⟩, rfl⟩; simpa [dist_eq_norm] using mem_ball.mp hz
      have himg : g '' (W ∩ ball (pStar d + latVec d m) (6 / 10)) =
          (Homeomorph.addLeft (pStar d + latVec d m)) '' (Φ '' {x | x.1 ∈ V}) := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          have hzb : ‖z - (pStar d + latVec d m)‖ < 6 / 10 := by
            simpa [dist_eq_norm] using mem_ball.mp hz.2
          rw [hg_ball m z hzb]
          exact ⟨_, ⟨⟨z - (pStar d + latVec d m), mem_closedBall.mpr (by simpa using hzb.le)⟩,
            ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, ⟨z, hz, hzx⟩, rfl⟩, rfl⟩
          have hzb : ‖z - (pStar d + latVec d m)‖ < 6 / 10 := by
            simpa [dist_eq_norm] using mem_ball.mp hz.2
          refine ⟨z, hz, ?_⟩
          rw [hg_ball m z hzb]; congr 2; exact Subtype.ext hzx
      rw [himg]; exact (Homeomorph.addLeft _).isOpenMap _ (hΦopen V hVop hVB)
  have hg_inj : Injective g := by
    have hcase : ∀ θ₁ θ₂ (m : Fin d → ℤ),
        ‖θ₁ - (pStar d + latVec d m)‖ ≤ 55 / 100 →
        (∀ m', (55 / 100 : ℝ) < ‖θ₂ - (pStar d + latVec d m')‖) →
        g θ₁ ≠ g θ₂ := by
      intro θ₁ θ₂ m h1 h2 heq
      have hg1 := hg_ball m θ₁ (by linarith)
      have hg2 : g θ₂ = φ θ₂ := hg_U' θ₂ fun m' => lt_trans (by norm_num) (h2 m')
      rw [hg1, hg2] at heq
      by_cases h8 : ‖θ₂ - (pStar d + latVec d m)‖ < 4 / 5
      · set u₂ := θ₂ - (pStar d + latVec d m)
        have hu₂A : u₂ ∈ A := ⟨by linarith [h2 m], h8⟩
        have hφ2 : φ θ₂ = pStar d + latVec d m + φ₀ u₂ := by
          have := hφ₀_shift u₂ hu₂A m
          rwa [show pStar d + latVec d m + u₂ = θ₂ by dsimp [u₂]; abel] at this
        rw [hφ2] at heq
        have hΦeq := add_left_cancel heq
        have h6 : ‖u₂‖ ≤ 6 / 10 := hΦcap _ u₂ ⟨h2 m, h8⟩ hΦeq
        have hcol := hΦcol u₂ (mem_closedBall.mpr (by simpa using h6)) (by linarith [h2 m])
        have hin : θ₁ - (pStar d + latVec d m) = u₂ :=
          congr_arg Subtype.val (hΦinj (hΦeq.trans hcol.symm))
        rw [hin] at h1; linarith [h2 m]
      · push Not at h8
        have hθ₂U : θ₂ ∈ U := fun m' => lt_trans (by norm_num) (h2 m')
        have hd2 : ‖φ θ₂ - θ₂‖ < 1 / 100 := lt_of_lt_of_le (hφd θ₂ hθ₂U) (min_le_right _ _)
        have hlo : (79 / 100 : ℝ) < ‖φ θ₂ - (pStar d + latVec d m)‖ := by
          have htr := norm_add_le (φ θ₂ - (pStar d + latVec d m)) (θ₂ - φ θ₂)
          have hadd : (φ θ₂ - (pStar d + latVec d m)) + (θ₂ - φ θ₂) =
              θ₂ - (pStar d + latVec d m) := by abel
          have hd2' : ‖θ₂ - φ θ₂‖ < 1 / 100 := by rwa [norm_sub_rev]
          rw [hadd] at htr; linarith
        have hhi : ‖φ θ₂ - (pStar d + latVec d m)‖ ≤ 62 / 100 := by
          rw [← heq, add_sub_cancel_left]; exact hΦbdd _
        linarith
    intro θ₁ θ₂ heq
    by_cases h1 : ∃ m, ‖θ₁ - (pStar d + latVec d m)‖ ≤ 55 / 100
    · obtain ⟨m₁, hm₁⟩ := h1
      by_cases h2 : ∃ m, ‖θ₂ - (pStar d + latVec d m)‖ ≤ 55 / 100
      · obtain ⟨m₂, hm₂⟩ := h2
        rw [hg_ball m₁ θ₁ (by linarith), hg_ball m₂ θ₂ (by linarith)] at heq
        by_cases hmm : m₁ = m₂
        · subst hmm
          exact sub_left_injective (congr_arg Subtype.val (hΦinj (add_left_cancel heq)))
        · exfalso
          have hlat : 2 * Real.pi ≤ ‖latVec d m₁ - latVec d m₂‖ := by
            rw [← latVec_sub]; exact norm_latVec_ge_two_pi (sub_ne_zero.mpr hmm)
          set w₁ : Space d :=
            Φ ⟨θ₁ - (pStar d + latVec d m₁), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
          set w₂ : Space d :=
            Φ ⟨θ₂ - (pStar d + latVec d m₂), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩
          have hdiff : latVec d m₁ - latVec d m₂ = w₂ - w₁ := by
            calc latVec d m₁ - latVec d m₂
                = (pStar d + latVec d m₁ + w₁) - (pStar d + latVec d m₂ + w₁) := by abel
              _ = (pStar d + latVec d m₂ + w₂) - (pStar d + latVec d m₂ + w₁) := by rw [heq]
              _ = w₂ - w₁ := by abel
          have hnb : ‖latVec d m₁ - latVec d m₂‖ ≤ ‖w₂‖ + ‖w₁‖ :=
            hdiff ▸ norm_sub_le w₂ w₁
          linarith [hΦbdd ⟨θ₂ - (pStar d + latVec d m₂), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩,
            hΦbdd ⟨θ₁ - (pStar d + latVec d m₁), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩,
            Real.two_le_pi]
      · push Not at h2; exact False.elim (hcase θ₁ θ₂ m₁ hm₁ h2 heq)
    · push Not at h1
      by_cases h2 : ∃ m, ‖θ₂ - (pStar d + latVec d m)‖ ≤ 55 / 100
      · obtain ⟨m₂, hm₂⟩ := h2; exact False.elim (hcase θ₂ θ₁ m₂ hm₂ h1 heq.symm)
      · push Not at h2
        rw [hg_U' θ₁ (fun m => lt_trans (by norm_num) (h1 m)),
            hg_U' θ₂ (fun m => lt_trans (by norm_num) (h2 m))] at heq
        exact hφinj (fun m => lt_trans (by norm_num) (h1 m))
          (fun m => lt_trans (by norm_num) (h2 m)) heq
  have hg_bdd : ∀ θ : Space d, ‖g θ - θ‖ ≤ 2 := fun θ => by
    by_cases hm : ∃ m, ‖θ - (pStar d + latVec d m)‖ ≤ 55 / 100
    · obtain ⟨m, hm⟩ := hm
      rw [hg_ball m θ (by linarith)]
      have heq : pStar d + latVec d m +
          Φ ⟨θ - (pStar d + latVec d m), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩ - θ =
          Φ ⟨θ - (pStar d + latVec d m), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩ -
          (θ - (pStar d + latVec d m)) := by abel
      rw [heq]
      linarith [norm_sub_le
        (Φ ⟨θ - (pStar d + latVec d m), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩)
        (θ - (pStar d + latVec d m)),
        hΦbdd ⟨θ - (pStar d + latVec d m), mem_closedBall.mpr (by rw [dist_zero_right]; linarith)⟩]
    · push Not at hm
      rw [hg_U' θ fun m => lt_trans (by norm_num) (hm m)]
      linarith [lt_of_lt_of_le (hφd θ fun m => lt_trans (by norm_num) (hm m)) (min_le_right _ _)]
  have hg_surj : Surjective g := by
    have hcl : IsClosed (range g) := by
      rw [← isSeqClosed_iff_isClosed]
      intro yn y hyn hy
      choose xn hxn using hyn
      have hxb : ∀ᶠ n in atTop, xn n ∈ closedBall (0 : Space d) (‖y‖ + 3) := by
        filter_upwards [Metric.tendsto_atTop.mp hy 1 zero_lt_one |> eventually_atTop.mpr] with n hn
        rw [mem_closedBall, dist_zero_right]
        have h1 : ‖g (xn n) - y‖ < 1 := by simpa [hxn n, dist_eq_norm] using hn
        have h2 : ‖xn n - g (xn n)‖ ≤ 2 := by rw [norm_sub_rev]; exact hg_bdd (xn n)
        calc ‖xn n‖ = ‖(xn n - g (xn n)) + (g (xn n) - y) + y‖ := by congr 1; abel
          _ ≤ ‖(xn n - g (xn n)) + (g (xn n) - y)‖ + ‖y‖ := norm_add_le _ _
          _ ≤ ‖xn n - g (xn n)‖ + ‖g (xn n) - y‖ + ‖y‖ := by linarith [norm_add_le (xn n - g (xn n)) (g (xn n) - y)]
          _ ≤ ‖y‖ + 3 := by linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp hxb
      obtain ⟨x, _, φs, hφs, hxlim⟩ := (isCompact_closedBall (0 : Space d) (‖y‖ + 3)).tendsto_subseq
        (fun n => hN (n + N) (Nat.le_add_left N n))
      have hglim : Tendsto (fun n => yn (φs n + N)) atTop (𝓝 (g x)) :=
        ((hg_cont.tendsto x).comp hxlim).congr fun n => hxn (φs n + N)
      have hylim : Tendsto (fun n => yn (φs n + N)) atTop (𝓝 y) :=
        hy.comp (tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφs.tendsto_atTop)
      exact ⟨x, tendsto_nhds_unique hglim hylim⟩
    have huniv : range g = univ :=
      IsClopen.eq_univ ⟨hcl, hg_open.isOpen_range⟩ ⟨g 0, mem_range_self 0⟩
    exact fun y => by rw [← mem_range, huniv]; trivial
  let e : Space d ≃ Space d := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let gH : Space d ≃ₜ Space d :=
    ⟨e, hg_cont, continuous_def.mpr fun W hW => by
      have heq : e.invFun ⁻¹' W = g '' W := by
        ext y; simp only [Equiv.invFun_as_coe, mem_preimage, mem_image]
        exact ⟨fun h => ⟨e.symm y, h, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ => by
            rw [← hxy]; change e.symm (e x) ∈ W; rwa [e.symm_apply_apply]⟩
      rw [heq]; exact hg_open W hW⟩
  have hfgH : f gH = 0 := hom_bounded hfc hf gH 2 hg_bdd
  let η := min (δ₀ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hδ₀) (by norm_num)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (Ψ₀.isOpenMap _ (isOpen_ball (x := (0 : Space d)) (ε := η)))
    (Ψ₀ 0) ⟨0, mem_ball_self hη, rfl⟩
  have hag : f h = f (Ψ₀.symm.trans (gH.trans Ψ₀)) := by
    refine hom_agree_ball hfc hf h _ (Ψ₀ 0) r hr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hrsub hy
    have hxn : ‖x‖ < η := by simpa using mem_ball.mp hx
    have hxU' : x ∈ U' := fun m => by
      have h0m : Real.pi ≤ ‖(0 : Space d) - (pStar d + latVec d m)‖ := pi_le_norm_sub_pStar hd0 m
      have := norm_sub_norm_le (0 - (pStar d + latVec d m)) (-x)
      have heq : (0 - (pStar d + latVec d m)) - (-x) = x - (pStar d + latVec d m) := by abel
      rw [heq, norm_neg] at this
      have : η ≤ 1 / 2 := min_le_right _ _
      linarith [Real.two_le_pi]
    have hxδ : x ∈ ball (0 : Space d) δ₀ := mem_ball.mpr <| by
      rw [dist_zero_right]; linarith [show η ≤ δ₀ / 2 from min_le_left _ _]
    have hφxδ : φ x ∈ ball (0 : Space d) δ₀ := mem_ball.mpr <| by
      rw [dist_zero_right]
      have h1 : ‖φ x - x‖ < δ₀ / 2 := lt_of_lt_of_le (hφd x (hU'U hxU')) (min_le_left _ _)
      have h2 : ‖φ x‖ ≤ ‖φ x - x‖ + ‖x‖ := by simpa using norm_add_le (φ x - x) x
      linarith [show η ≤ δ₀ / 2 from min_le_left _ _]
    change h (Ψ₀ x) = Ψ₀ (g (Ψ₀.symm (Ψ₀ x)))
    rw [Ψ₀.symm_apply_apply, hg_U' x hxU', hΨ₀ _ hφxδ, hφα x (hU'U hxU'), hΨ₀ x hxδ]
  rw [hag, hom_conj hf Ψ₀ gH, hfgH]

lemma not_countable_univ_real : ¬ (univ : Set ℝ).Countable := by
  intro hc
  obtain ⟨s, hs⟩ := hc.exists_eq_range (⟨0, mem_univ 0⟩ : (univ : Set ℝ).Nonempty)
  let step (n : ℕ) (p : {q : ℝ × ℝ // q.1 < q.2}) : {q : ℝ × ℝ // q.1 < q.2} :=
    if s n ≤ p.1.1 + (p.1.2 - p.1.1) / 2 then
      ⟨(p.1.1 + 2 * (p.1.2 - p.1.1) / 3, p.1.2), by linarith [p.2]⟩
    else
      ⟨(p.1.1, p.1.1 + (p.1.2 - p.1.1) / 3), by linarith [p.2]⟩
  let iv : ℕ → {q : ℝ × ℝ // q.1 < q.2} := Nat.rec ⟨(0, 1), zero_lt_one⟩ step
  have hmono_a : Monotone fun n => (iv n).1.1 := monotone_nat_of_le_succ fun n => by
    change (iv n).1.1 ≤ (step n (iv n)).1.1; dsimp [step]; split_ifs <;> linarith [(iv n).2]
  have hanti_b : Antitone fun n => (iv n).1.2 := antitone_nat_of_succ_le fun n => by
    change (step n (iv n)).1.2 ≤ (iv n).1.2; dsimp [step]; split_ifs <;> linarith [(iv n).2]
  have hab : ∀ m n, (iv m).1.1 ≤ (iv n).1.2 := fun m n =>
    (hmono_a (Nat.le_max_left m n)).trans
      (((iv _).2.le).trans (hanti_b (Nat.le_max_right m n)))
  let x : ℝ := ⨆ n, (iv n).1.1
  have hbdd : BddAbove (range fun n => (iv n).1.1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; exact hab n 0
  have hx_ge : ∀ n, (iv n).1.1 ≤ x := fun n => le_ciSup hbdd n
  have hx_le : ∀ n, x ≤ (iv n).1.2 := fun n => ciSup_le fun m => hab m n
  obtain ⟨n, hn⟩ : x ∈ range s := hs ▸ mem_univ x
  have ha1 := hx_ge (n + 1); have hb1 := hx_le (n + 1)
  change (step n (iv n)).1.1 ≤ x at ha1; change x ≤ (step n (iv n)).1.2 at hb1
  dsimp [step] at ha1 hb1; split_ifs at ha1 hb1 <;> linarith [(iv n).2, hn]

lemma no_additive_quotient {d : ℕ} (hd : 0 < d) {V : Type}
    [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    (hunc : ∃ ι : ℝ → V, Injective ι) :
    ¬ HasAdditiveQuotient d V := by
  rintro ⟨f, hfc, hfsurj, hf⟩
  have hcnt : (range f).Countable := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
    · subst hd1
      exact countable_range_of_local_zero hf (closedBall 0 2) (isCompact_closedBall 0 2)
        (1 / 4) (by norm_num) (local_zero_dim1 hfc hf)
    · obtain ⟨K₀, ε₀, hK₀, hε₀, hz⟩ := local_zero_ge2 hd2 hfc hf
      exact countable_range_of_local_zero hf K₀ hK₀ ε₀ hε₀ hz
  obtain ⟨ι, hι⟩ := hunc
  have huniv : (univ : Set V).Countable := by rwa [← hfsurj.range_eq]
  exact not_countable_univ_real ((mapsTo_univ ι univ).countable_of_injOn hι.injOn huniv)

end MO346482

theorem OMA.solution : type_of% @OMA.S_mo_346482.main := by
  intro d hd
  refine ⟨MO346482.no_additive_quotient hd ?_, fun p hp hpt => ?_⟩
  · refine ⟨fun r => ContinuousMap.const _ (EuclideanSpace.single ⟨0, hd⟩ r), fun r₁ r₂ h => ?_⟩
    have := congr_arg (fun φ : C(OMA.S_mo_346482.Space d, OMA.S_mo_346482.Space d) =>
      (φ 0).ofLp ⟨0, hd⟩) h
    simpa using this
  · let : Fact (1 ≤ p) := ⟨hp⟩
    refine MO346482.no_additive_quotient hd ?_
    let v₀ : OMA.S_mo_346482.Space d := EuclideanSpace.single ⟨0, hd⟩ 1
    have hfin : (MeasureTheory.volume (Metric.ball (0 : OMA.S_mo_346482.Space d) 1)) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    let c₀ : MeasureTheory.Lp (OMA.S_mo_346482.Space d) p MeasureTheory.volume :=
      MeasureTheory.indicatorConstLp p measurableSet_ball hfin v₀
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    have hc₀ : ‖c₀‖ ≠ 0 := by
      rw [MeasureTheory.norm_indicatorConstLp hp0 hpt.ne]
      have hv : ‖v₀‖ = 1 := by simp [v₀]
      have hm : 0 < (MeasureTheory.volume (Metric.ball (0 : OMA.S_mo_346482.Space d) 1)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one).ne' hfin
      rw [hv, one_mul]
      exact (Real.rpow_pos_of_pos hm _).ne'
    refine ⟨fun r => r • c₀, fun r₁ r₂ h => ?_⟩
    have hr : r₁ • c₀ = r₂ • c₀ := h
    have h0 : ‖(r₁ - r₂) • c₀‖ = 0 := by rw [sub_smul, hr, sub_self, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, mul_eq_zero] at h0
    exact sub_eq_zero.mp (abs_eq_zero.mp (h0.resolve_right hc₀))
