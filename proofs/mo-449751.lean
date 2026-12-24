import OMAStatements.S_mo_449751
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

open scoped ContDiff Manifold Topology
open Filter Set Metric

namespace OMA.Mo449751

abbrev Alg (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

noncomputable def expA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (X : Alg H) : Alg H :=
  NormedSpace.exp X

/-! ### Step 1: Quotient group `Q := G ⧸ φ.ker` and continuous injection `ψ : Q →* Alg H` -/

section Step1

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def psi (φ : G →* unitary (Alg H)) : G ⧸ φ.ker →* Alg H :=
  (Submonoid.subtype (unitary (Alg H))).comp (QuotientGroup.lift φ.ker φ fun _ hx => hx)

omit [TopologicalSpace G] in
lemma psi_mk (φ : G →* unitary (Alg H)) (g : G) :
    psi φ (QuotientGroup.mk g) = (φ g : Alg H) := rfl

lemma psi_continuous (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    Continuous (psi φ) := by
  have h1 : Continuous (QuotientGroup.lift φ.ker φ fun _ hx => hx) :=
    continuous_quot_lift _ hφ
  exact continuous_subtype_val.comp h1

omit [TopologicalSpace G] in
lemma psi_injective (φ : G →* unitary (Alg H)) :
    Function.Injective (psi φ) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      have hab : φ a = φ b := Subtype.ext hxy
      rw [QuotientGroup.eq]
      change φ (a⁻¹ * b) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel]

lemma t2Space_quotient (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    T2Space (G ⧸ φ.ker) := by
  refine ⟨fun x y hxy => ?_⟩
  have hne : psi φ x ≠ psi φ y := fun h => hxy (psi_injective φ h)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
  exact ⟨psi φ ⁻¹' u, psi φ ⁻¹' v, hu.preimage (psi_continuous φ hφ),
    hv.preimage (psi_continuous φ hφ), hxu, hyv, huv.preimage (psi φ)⟩

lemma exists_compact_nhds_one_quotient [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) :
    ∃ K : Set (G ⧸ φ.ker), IsCompact K ∧ K ∈ 𝓝 (1 : G ⧸ φ.ker) := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  refine ⟨QuotientGroup.mk '' K₀, hK₀_comp.image continuous_quot_mk, ?_⟩
  have hopen := QuotientGroup.isOpenMap_coe (N := φ.ker)
  have hmem : QuotientGroup.mk (1 : G) = (1 : G ⧸ φ.ker) := rfl
  rw [← hmem]
  exact hopen.image_mem_nhds hK₀_nhds

end Step1

/-! ### Step 2: Compact neighborhood `K`, open symmetric `W`, trap threshold, and trapping lemmas -/

section Step2

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure TrapData (φ : G →* unitary (Alg H)) where
  K : Set (G ⧸ φ.ker)
  W : Set (G ⧸ φ.ker)
  rW : ℝ
  hK_comp : IsCompact K
  hK_nhds : K ∈ 𝓝 (1 : G ⧸ φ.ker)
  hW_open : IsOpen W
  hW_one : (1 : G ⧸ φ.ker) ∈ W
  hW_sub : W ⊆ K
  hW_inv : ∀ a ∈ W, a⁻¹ ∈ W
  hW_mul3 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a * b * c ∈ K
  hrW_pos : 0 < rW
  htrap : ∀ q ∈ K, ‖psi φ q - 1‖ < rW → q ∈ W

lemma exists_trapData [IsTopologicalGroup G] [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    Nonempty (TrapData φ) := by
  have : T2Space (G ⧸ φ.ker) := t2Space_quotient φ hφ
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_nhds_one_quotient φ
  have hmul3 : Continuous (fun p : (G ⧸ φ.ker) × (G ⧸ φ.ker) × (G ⧸ φ.ker) =>
      p.1 * p.2.1 * p.2.2) :=
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_snd.comp continuous_snd))
  have h1 : (1 : G ⧸ φ.ker) * 1 * 1 ∈ interior K := by
    simpa using mem_interior_iff_mem_nhds.mpr hK_nhds
  have hpre : (fun p : (G ⧸ φ.ker) × (G ⧸ φ.ker) × (G ⧸ φ.ker) =>
      p.1 * p.2.1 * p.2.2) ⁻¹' interior K ∈ 𝓝 ((1 : G ⧸ φ.ker), (1, 1)) :=
    hmul3.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h1)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  obtain ⟨U₁, hU₁, U₂₃, hU₂₃, hsub1⟩ := mem_prod_iff.mp hpre
  obtain ⟨U₂, hU₂, U₃, hU₃, hsub2⟩ := mem_prod_iff.mp hU₂₃
  let U : Set (G ⧸ φ.ker) := interior (U₁ ∩ U₂ ∩ U₃ ∩ K)
  have hU_open : IsOpen U := isOpen_interior
  have hU_one : (1 : G ⧸ φ.ker) ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (inter_mem (inter_mem hU₁ hU₂) hU₃) hK_nhds
  let W : Set (G ⧸ φ.ker) := U ∩ (Inv.inv ⁻¹' U)
  have hW_open : IsOpen W := hU_open.inter (hU_open.preimage continuous_inv)
  have hW_one : (1 : G ⧸ φ.ker) ∈ W := ⟨hU_one, by simpa using hU_one⟩
  have hW_sub : W ⊆ K := fun a ha => (interior_subset ha.1).2
  have hW_inv : ∀ a ∈ W, a⁻¹ ∈ W := fun a ha => ⟨ha.2, by simpa using ha.1⟩
  have hW_mul3 : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a * b * c ∈ K := by
    intro a ha b hb c hc
    have ha1 : a ∈ U₁ := (interior_subset ha.1).1.1.1
    have hb2 : b ∈ U₂ := (interior_subset hb.1).1.1.2
    have hc3 : c ∈ U₃ := (interior_subset hc.1).1.2
    have hmem : (a, (b, c)) ∈ U₁ ×ˢ U₂₃ := ⟨ha1, hsub2 ⟨hb2, hc3⟩⟩
    exact interior_subset (hsub1 hmem)
  have hdiff_comp : IsCompact (K \ W) := hK_comp.diff hW_open
  have himg_closed : IsClosed (psi φ '' (K \ W)) :=
    (hdiff_comp.image (psi_continuous φ hφ)).isClosed
  have h1_not_mem : (1 : Alg H) ∉ psi φ '' (K \ W) := by
    rintro ⟨q, ⟨_, hqW⟩, hq1⟩
    have hq_eq : q = 1 := psi_injective φ (hq1.trans (map_one (psi φ)).symm)
    exact hqW (hq_eq ▸ hW_one)
  obtain ⟨rW, hrW_pos, hrW_ball⟩ :=
    Metric.isOpen_iff.mp himg_closed.isOpen_compl 1 h1_not_mem
  refine ⟨⟨K, W, rW, hK_comp, hK_nhds, hW_open, hW_one, hW_sub, hW_inv, hW_mul3, hrW_pos, ?_⟩⟩
  intro q hqK hdist
  by_contra hqW
  have hmem : psi φ q ∈ Metric.ball (1 : Alg H) rW := by
    simpa [Metric.mem_ball, dist_eq_norm] using hdist
  exact hrW_ball hmem ⟨q, ⟨hqK, hqW⟩, rfl⟩

lemma TrapData.tendsto_of_psi_tendsto {φ : G →* unitary (Alg H)} (hφ : Continuous φ)
    (T : TrapData φ) {ι : Type*} {l : Filter ι} {f : ι → G ⧸ φ.ker} {x : G ⧸ φ.ker}
    (hfK : ∀ᶠ i in l, f i ∈ T.K) (_hxK : x ∈ T.K)
    (hlim : Tendsto (fun i => psi φ (f i)) l (𝓝 (psi φ x))) :
    Tendsto f l (𝓝 x) := by
  rw [_root_.tendsto_nhds]
  intro U hU hxU
  have hdiff : IsCompact (T.K \ U) := T.hK_comp.diff hU
  have hcl : IsClosed (psi φ '' (T.K \ U)) := (hdiff.image (psi_continuous φ hφ)).isClosed
  have hnot : psi φ x ∉ psi φ '' (T.K \ U) := by
    rintro ⟨q, ⟨_, hqU⟩, hqx⟩
    exact hqU ((psi_injective φ hqx) ▸ hxU)
  have hev : ∀ᶠ i in l, psi φ (f i) ∈ (psi φ '' (T.K \ U))ᶜ :=
    hlim.eventually (hcl.isOpen_compl.mem_nhds hnot)
  filter_upwards [hfK, hev] with i hiK hni
  by_contra hiU
  exact hni ⟨f i, ⟨hiK, hiU⟩, rfl⟩

lemma TrapData.trap_pow {φ : G →* unitary (Alg H)} (T : TrapData φ)
    {q : G ⧸ φ.ker} (hq : q ∈ T.W) {k : ℕ}
    (hbound : ∀ j ≤ k, ‖psi φ (q ^ j) - 1‖ < T.rW) :
    ∀ j ≤ k, q ^ j ∈ T.W := by
  intro j hj
  induction j with
  | zero => simpa using T.hW_one
  | succ m ih =>
    have hm : q ^ m ∈ T.W := ih (Nat.le_of_succ_le hj)
    have hK : q ^ (m + 1) ∈ T.K := by
      rw [pow_succ]
      simpa using T.hW_mul3 (q ^ m) hm q hq 1 T.hW_one
    exact T.htrap _ hK (hbound (m + 1) hj)

lemma TrapData.trap_mul_pow {φ : G →* unitary (Alg H)} (T : TrapData φ)
    {a b : G ⧸ φ.ker} (ha : a ∈ T.W) (hb : b ∈ T.W) {k : ℕ}
    (hbound : ∀ j ≤ k, ‖psi φ ((a * b) ^ j) - 1‖ < T.rW) :
    ∀ j ≤ k, (a * b) ^ j ∈ T.W := by
  intro j hj
  induction j with
  | zero => simpa using T.hW_one
  | succ m ih =>
    have hm : (a * b) ^ m ∈ T.W := ih (Nat.le_of_succ_le hj)
    have hK : (a * b) ^ (m + 1) ∈ T.K := by
      rw [pow_succ, ← mul_assoc]
      exact T.hW_mul3 ((a * b) ^ m) hm a ha b hb
    exact T.htrap _ hK (hbound (m + 1) hj)

end Step2

/-! ### Step 3: `expA` and its local `C^∞` inverse `opLog` via Banach IFT -/

section Step3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma analyticAt_expA (X : Alg H) : AnalyticAt ℝ (expA (H := H)) X :=
  NormedSpace.exp_analytic X

lemma contDiff_expA : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (expA (H := H)) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  exact (analyticAt_expA X).contDiffAt.of_le le_top

lemma contDiffAt_expA_zero_omega :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (expA (H := H)) 0 :=
  (analyticAt_expA 0).contDiffAt

lemma hasFDerivAt_expA_zero :
    HasFDerivAt (expA (H := H)) ((ContinuousLinearEquiv.refl ℝ (Alg H) : Alg H →L[ℝ] Alg H)) 0 := by
  change HasFDerivAt NormedSpace.exp (1 : Alg H →L[ℝ] Alg H) 0
  exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Alg H)

noncomputable def expHomeo (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    OpenPartialHomeomorph (Alg H) (Alg H) :=
  (contDiffAt_expA_zero_omega (H := H)).toOpenPartialHomeomorph
    (expA (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)

noncomputable def opLog (u : Alg H) : Alg H :=
  (contDiffAt_expA_zero_omega (H := H)).localInverse (hasFDerivAt_expA_zero (H := H)) (by simp) u

lemma opLog_eq_symm : (opLog (H := H)) = (expHomeo H).symm := rfl

lemma expHomeo_apply (X : Alg H) : (expHomeo H) X = expA X := rfl

lemma zero_mem_expHomeo_source : (0 : Alg H) ∈ (expHomeo H).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

lemma one_mem_expHomeo_target : (1 : Alg H) ∈ (expHomeo H).target := by
  have h := ContDiffAt.image_mem_toOpenPartialHomeomorph_target
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change expA (0 : Alg H) ∈ (expHomeo H).target at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma opLog_one : opLog (H := H) 1 = 0 := by
  have h := ContDiffAt.localInverse_apply_image
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change opLog (expA (0 : Alg H)) = 0 at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma contDiffAt_opLog_one_omega :
    ContDiffAt ℝ (⊤ : ℕ∞ω) (opLog (H := H)) 1 := by
  have h := ContDiffAt.to_localInverse
    (contDiffAt_expA_zero_omega (H := H)) (hasFDerivAt_expA_zero (H := H)) (by simp)
  change ContDiffAt ℝ (⊤ : ℕ∞ω) (opLog (H := H)) (expA (0 : Alg H)) at h
  simpa [expA, NormedSpace.exp_zero] using h

lemma opLog_expA {X : Alg H} (hX : X ∈ (expHomeo H).source) :
    opLog (expA X) = X :=
  (expHomeo H).left_inv hX

lemma expA_opLog {u : Alg H} (hu : u ∈ (expHomeo H).target) :
    expA (opLog u) = u :=
  (expHomeo H).right_inv hu

lemma exists_opLog_ball :
    ∃ rLog > 0, Metric.ball (1 : Alg H) rLog ⊆ (expHomeo H).target ∧
      ∀ u ∈ Metric.ball (1 : Alg H) rLog,
        ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H)) u := by
  have hana : AnalyticAt ℝ (opLog (H := H)) 1 :=
    (contDiffAt_opLog_one_omega (H := H)).analyticAt
  have hev1 : ∀ᶠ u in 𝓝 (1 : Alg H), u ∈ (expHomeo H).target :=
    (expHomeo H).open_target.mem_nhds (one_mem_expHomeo_target (H := H))
  have hev : ∀ᶠ u in 𝓝 (1 : Alg H),
      u ∈ (expHomeo H).target ∧ AnalyticAt ℝ (opLog (H := H)) u :=
    hev1.and hana.eventually_analyticAt
  obtain ⟨rLog, hrLog_pos, hrLog_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨rLog, hrLog_pos, fun u hu => (hrLog_sub u hu).1, fun u hu => ?_⟩
  exact (hrLog_sub u hu).2.contDiffAt.of_le le_top

lemma exists_exp_ball_into (r : ℝ) (hr : 0 < r) :
    ∃ δ > 0, Metric.closedBall (0 : Alg H) δ ⊆ (expHomeo H).source ∧
      ∀ X : Alg H, ‖X‖ ≤ δ → ‖expA X - 1‖ < r := by
  have hcont : Continuous (expA (H := H)) := (contDiff_expA (H := H)).continuous
  have hev1 : ∀ᶠ X in 𝓝 (0 : Alg H), X ∈ (expHomeo H).source :=
    (expHomeo H).open_source.mem_nhds (zero_mem_expHomeo_source (H := H))
  have hev2 : ∀ᶠ X in 𝓝 (0 : Alg H), ‖expA X - 1‖ < r := by
    have h0 : expA (0 : Alg H) = 1 := by simp [expA, NormedSpace.exp_zero]
    have hopen : IsOpen {X : Alg H | ‖expA X - 1‖ < r} :=
      isOpen_lt ((hcont.sub continuous_const).norm) continuous_const
    exact hopen.mem_nhds (by simpa [h0] using hr)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  refine ⟨ε / 2, half_pos hε_pos, fun X hX => ?_, fun X hX => ?_⟩
  · have hmem : X ∈ Metric.ball (0 : Alg H) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      linarith
    exact (hε X hmem).1
  · have hmem : X ∈ Metric.ball (0 : Alg H) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    exact (hε X hmem).2

end Step3

/-! ### Step 4: Quantitative Trotter formula, Lie algebra `𝔤`, finite-dimensionality, complement -/

section Step4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma norm_one_alg_le : ‖(1 : Alg H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

lemma expA_add_of_commute {X Y : Alg H} (h : Commute X Y) :
    expA (X + Y) = expA X * expA Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ (Alg H)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (Alg H)).symm ▸ edist_lt_top _ _)

lemma expA_nsmul (n : ℕ) (X : Alg H) : expA (n • X) = expA X ^ n := by
  induction n with
  | zero => simp [expA, NormedSpace.exp_zero]
  | succ m ih =>
    rw [succ_nsmul, pow_succ, expA_add_of_commute ((Commute.refl X).smul_left m), ih]

omit [CompleteSpace H] in
lemma norm_pow_alg_le (X : Alg H) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  induction n with
  | zero => simpa using norm_one_alg_le (H := H)
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg X))

lemma norm_expA_le (X : Alg H) : ‖expA X‖ ≤ Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • X ^ n) (expA X) :=
    NormedSpace.exp_series_hasSum_exp' X
  have hsumR : HasSum (fun n : ℕ => ‖X‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖)
  rw [← hsum.tsum_eq, ← hsumR.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖((Nat.factorial n : ℝ)⁻¹) • X ^ n‖) :=
    NormedSpace.norm_expSeries_summable' X
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine hnorm_sum.tsum_le_tsum (fun n => ?_) hsumR.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_alg_le X n)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma norm_expA_sub_one_sub_le (X : Alg H) :
    ‖expA X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • X ^ n) (expA X) :=
    NormedSpace.exp_series_hasSum_exp' X
  have hsplit := hsum.summable.sum_add_tsum_nat_add 2
  rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one] at hsplit
  have hdiff : expA X - 1 - X = ∑' n : ℕ, ((Nat.factorial (n + 2) : ℝ)⁻¹) • X ^ (n + 2) := by
    rw [← hsplit]; abel
  rw [hdiff]
  have hnorm_sum : Summable (fun n : ℕ => ‖((Nat.factorial (n + 2) : ℝ)⁻¹) • X ^ (n + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X).comp_injective (add_left_injective 2)
  have hsumR : HasSum (fun n : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ n / (Nat.factorial n : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have hR : HasSum (fun n : ℕ => ‖X‖ ^ n / (Nat.factorial n : ℝ)) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [div_eq_inv_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖)
    exact hR.mul_left (‖X‖ ^ 2)
  rw [← hsumR.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine hnorm_sum.tsum_le_tsum (fun n => ?_) hsumR.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ 2 * ‖X‖ ^ n := by
    calc ‖X ^ (n + 2)‖ ≤ ‖X‖ ^ (n + 2) := norm_pow_alg_le X (n + 2)
      _ = ‖X‖ ^ 2 * ‖X‖ ^ n := by ring
  have hfac : (Nat.factorial (n + 2) : ℝ)⁻¹ ≤ (Nat.factorial n : ℝ)⁻¹ := by
    apply inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
  calc (Nat.factorial (n + 2) : ℝ)⁻¹ * ‖X ^ (n + 2)‖
      ≤ (Nat.factorial n : ℝ)⁻¹ * (‖X‖ ^ 2 * ‖X‖ ^ n) :=
        mul_le_mul hfac hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ‖X‖ ^ 2 * (‖X‖ ^ n / (Nat.factorial n : ℝ)) := by ring

omit [CompleteSpace H] in
lemma norm_pow_sub_pow_le {U V : Alg H} {M : ℝ} (hM1 : 1 ≤ M)
    (hU : ‖U‖ ≤ M) (hV : ‖V‖ ≤ M) (k : ℕ) :
    ‖U ^ k - V ^ k‖ ≤ (k : ℝ) * M ^ k * ‖U - V‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : U ^ (m + 1) - V ^ (m + 1) = (U ^ m - V ^ m) * U + V ^ m * (U - V) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [hstep]
    have hM0 : 0 ≤ M := by linarith
    have h1 : ‖(U ^ m - V ^ m) * U‖ ≤ (m : ℝ) * M ^ (m + 1) * ‖U - V‖ := by
      calc ‖(U ^ m - V ^ m) * U‖
          ≤ ‖U ^ m - V ^ m‖ * ‖U‖ := norm_mul_le _ _
        _ ≤ ((m : ℝ) * M ^ m * ‖U - V‖) * M :=
            mul_le_mul ih hU (norm_nonneg _) (by positivity)
        _ = (m : ℝ) * M ^ (m + 1) * ‖U - V‖ := by rw [pow_succ]; ring
    have h2 : ‖V ^ m * (U - V)‖ ≤ M ^ (m + 1) * ‖U - V‖ := by
      have hVm : ‖V ^ m‖ ≤ M ^ m := (norm_pow_alg_le V m).trans (pow_le_pow_left₀ (norm_nonneg _) hV m)
      have hMm : M ^ m ≤ M ^ (m + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hM0 m) hM1
      calc ‖V ^ m * (U - V)‖
          ≤ ‖V ^ m‖ * ‖U - V‖ := norm_mul_le _ _
        _ ≤ M ^ (m + 1) * ‖U - V‖ :=
            mul_le_mul_of_nonneg_right (hVm.trans hMm) (norm_nonneg _)
    calc ‖(U ^ m - V ^ m) * U + V ^ m * (U - V)‖
        ≤ ‖(U ^ m - V ^ m) * U‖ + ‖V ^ m * (U - V)‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * M ^ (m + 1) * ‖U - V‖ + M ^ (m + 1) * ‖U - V‖ := add_le_add h1 h2
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖U - V‖ := by push_cast; ring

lemma exists_trotter_step_bound (X Y : Alg H) :
    ∃ C ≥ 0, ∀ s : ℝ, |s| ≤ 1 →
      ‖expA (s • X) * expA (s • Y) - expA (s • (X + Y))‖ ≤ C * s ^ 2 := by
  let RX := fun s : ℝ => expA (s • X) - 1 - s • X
  let RY := fun s : ℝ => expA (s • Y) - 1 - s • Y
  let RXY := fun s : ℝ => expA (s • (X + Y)) - 1 - s • (X + Y)
  let C : ℝ := ‖X‖ * ‖Y‖ +
    (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) +
    (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ +
    ‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖
  refine ⟨C, by positivity, fun s hs => ?_⟩
  have hid : expA (s • X) * expA (s • Y) - expA (s • (X + Y)) =
      (s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s := by
    dsimp only [RX, RY, RXY]
    simp only [smul_add, mul_sub, sub_mul, add_mul, one_mul, mul_one]
    abel
  rw [hid]
  have hRX : ‖RX s‖ ≤ s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • X)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖X‖) ≤ Real.exp ‖X‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg X])
    calc ‖RX s‖ ≤ (|s| * ‖X‖) ^ 2 * Real.exp (|s| * ‖X‖) := h1
      _ ≤ (|s| * ‖X‖) ^ 2 * Real.exp ‖X‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖) := by rw [mul_pow, sq_abs]; ring
  have hRY : ‖RY s‖ ≤ s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • Y)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖Y‖) ≤ Real.exp ‖Y‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg Y])
    calc ‖RY s‖ ≤ (|s| * ‖Y‖) ^ 2 * Real.exp (|s| * ‖Y‖) := h1
      _ ≤ (|s| * ‖Y‖) ^ 2 * Real.exp ‖Y‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖) := by rw [mul_pow, sq_abs]; ring
  have hRXY : ‖RXY s‖ ≤ s ^ 2 * (‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖) := by
    have h1 := norm_expA_sub_one_sub_le (s • (X + Y))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hexp : Real.exp (|s| * ‖X + Y‖) ≤ Real.exp ‖X + Y‖ :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (X + Y)])
    calc ‖RXY s‖ ≤ (|s| * ‖X + Y‖) ^ 2 * Real.exp (|s| * ‖X + Y‖) := h1
      _ ≤ (|s| * ‖X + Y‖) ^ 2 * Real.exp ‖X + Y‖ :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = s ^ 2 * (‖X + Y‖ ^ 2 * Real.exp ‖X + Y‖) := by rw [mul_pow, sq_abs]; ring
  have h1X : ‖(1 : Alg H) + s • X‖ ≤ 1 + ‖X‖ := by
    calc ‖(1 : Alg H) + s • X‖ ≤ ‖(1 : Alg H)‖ + ‖s • X‖ := norm_add_le _ _
      _ ≤ 1 + |s| * ‖X‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (norm_one_alg_le (H := H)) le_rfl
      _ ≤ 1 + ‖X‖ := by nlinarith [norm_nonneg X]
  have heY : ‖expA (s • Y)‖ ≤ Real.exp ‖Y‖ := by
    refine (norm_expA_le (s • Y)).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg Y])
  have ht1 : ‖(s • X) * (s • Y)‖ ≤ ‖X‖ * ‖Y‖ * s ^ 2 := by
    calc ‖(s • X) * (s • Y)‖ ≤ ‖s • X‖ * ‖s • Y‖ := norm_mul_le _ _
      _ = (|s| * ‖X‖) * (|s| * ‖Y‖) := by rw [norm_smul, norm_smul, Real.norm_eq_abs]
      _ = ‖X‖ * ‖Y‖ * (|s| * |s|) := by ring
      _ = ‖X‖ * ‖Y‖ * s ^ 2 := by rw [← sq, sq_abs]
  have ht2 : ‖(1 + s • X) * RY s‖ ≤ (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * s ^ 2 := by
    calc ‖(1 + s • X) * RY s‖ ≤ ‖(1 : Alg H) + s • X‖ * ‖RY s‖ := norm_mul_le _ _
      _ ≤ (1 + ‖X‖) * (s ^ 2 * (‖Y‖ ^ 2 * Real.exp ‖Y‖)) :=
          mul_le_mul h1X hRY (norm_nonneg _) (by positivity)
      _ = (1 + ‖X‖) * (‖Y‖ ^ 2 * Real.exp ‖Y‖) * s ^ 2 := by ring
  have ht3 : ‖RX s * expA (s • Y)‖ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ * s ^ 2 := by
    calc ‖RX s * expA (s • Y)‖ ≤ ‖RX s‖ * ‖expA (s • Y)‖ := norm_mul_le _ _
      _ ≤ (s ^ 2 * (‖X‖ ^ 2 * Real.exp ‖X‖)) * Real.exp ‖Y‖ :=
          mul_le_mul hRX heY (norm_nonneg _) (by positivity)
      _ = (‖X‖ ^ 2 * Real.exp ‖X‖) * Real.exp ‖Y‖ * s ^ 2 := by ring
  have hsub : ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s‖ ≤
      ‖(s • X) * (s • Y)‖ + ‖(1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
    calc ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y) - RXY s‖
        ≤ ‖(s • X) * (s • Y) + (1 + s • X) * RY s + RX s * expA (s • Y)‖ + ‖RXY s‖ :=
          norm_sub_le _ _
      _ ≤ ‖(s • X) * (s • Y) + (1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
          linarith [norm_add_le ((s • X) * (s • Y) + (1 + s • X) * RY s) (RX s * expA (s • Y))]
      _ ≤ ‖(s • X) * (s • Y)‖ + ‖(1 + s • X) * RY s‖ + ‖RX s * expA (s • Y)‖ + ‖RXY s‖ := by
          linarith [norm_add_le ((s • X) * (s • Y)) ((1 + s • X) * RY s)]
  dsimp only [C]
  linarith

lemma trotter_uniform_bound (X Y : Alg H) (t : ℝ) :
    ∃ B ≥ 0, ∀ n : ℕ, (n : ℝ) ≥ max 1 |t| → ∀ k ≤ n,
      ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - expA (((k : ℝ) * (t / n)) • (X + Y))‖ ≤
        B / n := by
  obtain ⟨C, hC0, hC⟩ := exists_trotter_step_bound X Y
  let B : ℝ := Real.exp (|t| * (‖X‖ + ‖Y‖)) * C * t ^ 2
  refine ⟨B, by positivity, fun n hn k hk => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_left _ _) hn
  have hnt : |t| ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  let s : ℝ := t / n
  have hs1 : |s| ≤ 1 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
    exact hnt
  let U : Alg H := expA (s • X) * expA (s • Y)
  let V : Alg H := expA (s • (X + Y))
  let M : ℝ := Real.exp (|s| * (‖X‖ + ‖Y‖))
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hU : ‖U‖ ≤ M := by
    calc ‖U‖ ≤ ‖expA (s • X)‖ * ‖expA (s • Y)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖s • X‖ * Real.exp ‖s • Y‖ :=
          mul_le_mul (norm_expA_le _) (norm_expA_le _) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (|s| * (‖X‖ + ‖Y‖)) := by
          rw [← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs]; ring_nf
  have hV : ‖V‖ ≤ M := by
    refine (norm_expA_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_add_le X Y) (abs_nonneg s)
  have hVk : V ^ k = expA (((k : ℝ) * s) • (X + Y)) := by
    dsimp only [V]
    rw [← expA_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [← hVk]
  have hMk : M ^ k ≤ Real.exp (|t| * (‖X‖ + ‖Y‖)) := by
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    have h1 : M ^ k = Real.exp ((k : ℝ) * (|s| * (‖X‖ + ‖Y‖))) := by
      dsimp only [M]; rw [← Real.exp_nat_mul]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * |s| ≤ |t| := by
      dsimp only [s]
      rw [abs_div, abs_of_pos hn_pos, mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith [hk_le, abs_nonneg t]
    nlinarith [norm_nonneg X, norm_nonneg Y]
  have htel := norm_pow_sub_pow_le hM1 hU hV k
  have hUV : ‖U - V‖ ≤ C * s ^ 2 := hC s hs1
  have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  calc ‖U ^ k - V ^ k‖
      ≤ (k : ℝ) * M ^ k * ‖U - V‖ := htel
    _ ≤ (n : ℝ) * Real.exp (|t| * (‖X‖ + ‖Y‖)) * (C * s ^ 2) := by
        apply mul_le_mul
        · exact mul_le_mul hk_le hMk (pow_nonneg (by linarith) k) (by positivity)
        · exact hUV
        · exact norm_nonneg _
        · positivity
    _ = B / n := by
        dsimp only [B, s]
        field_simp [hn_pos.ne']

variable {G : Type*} [Group G] [TopologicalSpace G]

def lieAlgSet (φ : G →* unitary (Alg H)) (T : TrapData φ) : Set (Alg H) :=
  {X : Alg H | ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → expA (t • X) ∈ psi φ '' T.K}

lemma mem_lieAlg_trap {φ : G →* unitary (Alg H)} (T : TrapData φ) {X : Alg H}
    (hX : X ∈ lieAlgSet φ T) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ s : ℝ, |s| ≤ δ → ‖expA (s • X) - 1‖ < T.rW) :
    ∀ t : ℝ, |t| ≤ δ → expA (t • X) ∈ psi φ '' T.W := by
  obtain ⟨ε, hε_pos, hε⟩ := hX
  intro t ht
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / ε)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hN_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hN1
  let s : ℝ := t / (N + 1 : ℕ)
  have hs_le_eps : |s| ≤ ε := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have hlt : |t| < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
    have : (N : ℝ) ≤ (N + 1 : ℕ) := by push_cast; linarith
    nlinarith
  have hs_le_delta : |s| ≤ δ := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    have h1 : (1 : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hN1
    nlinarith
  obtain ⟨q, hqK, hq_eq⟩ := hε s hs_le_eps
  have hqW : q ∈ T.W := T.htrap q hqK (by rw [hq_eq]; exact hbound s hs_le_delta)
  have hpow : ∀ j ≤ N + 1, ‖psi φ (q ^ j) - 1‖ < T.rW := by
    intro j hj
    have hjs : |(j : ℝ) * s| ≤ δ := by
      rw [abs_mul, Nat.abs_cast]
      dsimp only [s]
      rw [abs_div, abs_of_pos hN_pos, mul_div_assoc', div_le_iff₀ hN_pos]
      have hjN : (j : ℝ) ≤ (N + 1 : ℕ) := Nat.cast_le.mpr hj
      nlinarith [abs_nonneg t]
    have hpsi_j : psi φ (q ^ j) = expA (((j : ℝ) * s) • X) := by
      rw [map_pow, hq_eq, ← expA_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [hpsi_j]
    exact hbound ((j : ℝ) * s) hjs
  have hqNW : q ^ (N + 1) ∈ T.W := T.trap_pow hqW hpow (N + 1) le_rfl
  refine ⟨q ^ (N + 1), hqNW, ?_⟩
  rw [map_pow, hq_eq, ← expA_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  dsimp only [s]
  rw [mul_div_cancel₀ _ hN_pos.ne']

lemma zero_mem_lieAlgSet {φ : G →* unitary (Alg H)} (T : TrapData φ) :
    (0 : Alg H) ∈ lieAlgSet φ T := by
  refine ⟨1, one_pos, fun t _ => ?_⟩
  refine ⟨1, T.hW_sub T.hW_one, ?_⟩
  simp [expA, NormedSpace.exp_zero]

lemma smul_mem_lieAlgSet {φ : G →* unitary (Alg H)} (T : TrapData φ)
    (c : ℝ) {X : Alg H} (hX : X ∈ lieAlgSet φ T) :
    c • X ∈ lieAlgSet φ T := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_lieAlgSet T
  · obtain ⟨ε, hε_pos, hε⟩ := hX
    refine ⟨ε / |c|, div_pos hε_pos (abs_pos.mpr hc), fun t ht => ?_⟩
    rw [smul_smul]
    apply hε (t * c)
    rw [abs_mul]
    exact (le_div_iff₀ (abs_pos.mpr hc)).mp ht

lemma add_mem_lieAlgSet {φ : G →* unitary (Alg H)} (hφ : Continuous φ) (T : TrapData φ)
    {X Y : Alg H} (hX : X ∈ lieAlgSet φ T) (hY : Y ∈ lieAlgSet φ T) :
    X + Y ∈ lieAlgSet φ T := by
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_exp_ball_into (H := H) (T.rW / 2) (half_pos T.hrW_pos)
  let M : ℝ := ‖X‖ + ‖Y‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht => ?_⟩
  have htsub : ∀ s : ℝ, |s| ≤ |t| → ‖expA (s • (X + Y)) - 1‖ < T.rW / 2 := by
    intro s hs
    apply hδ
    rw [norm_smul, Real.norm_eq_abs]
    have hXY : ‖X + Y‖ ≤ M := (norm_add_le X Y).trans (by dsimp only [M]; linarith)
    have h1 : |s| * ‖X + Y‖ ≤ (δ / M) * M :=
      mul_le_mul (hs.trans ht) hXY (norm_nonneg _) (by positivity)
    rwa [div_mul_cancel₀ _ hM_pos.ne'] at h1
  obtain ⟨B, hB0, hB⟩ := trotter_uniform_bound X Y t
  have hX_trap : ∀ s : ℝ, |s| ≤ δ / M → expA (s • X) ∈ psi φ '' T.W := by
    apply mem_lieAlg_trap T hX (by positivity)
    intro s hs
    have h1 : ‖s • X‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hXM : ‖X‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg Y]
      calc |s| * ‖X‖ ≤ (δ / M) * M := mul_le_mul hs hXM (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne'
    exact (hδ (s • X) h1).trans (half_lt_self T.hrW_pos)
  have hY_trap : ∀ s : ℝ, |s| ≤ δ / M → expA (s • Y) ∈ psi φ '' T.W := by
    apply mem_lieAlg_trap T hY (by positivity)
    intro s hs
    have h1 : ‖s • Y‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hYM : ‖Y‖ ≤ M := by dsimp only [M]; linarith [norm_nonneg X]
      calc |s| * ‖Y‖ ≤ (δ / M) * M := mul_le_mul hs hYM (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne'
    exact (hδ (s • Y) h1).trans (half_lt_self T.hrW_pos)
  have himg_closed : IsClosed (psi φ '' T.K) :=
    (T.hK_comp.image (psi_continuous φ hφ)).isClosed
  -- Show expA (t • (X + Y)) is the limit of (expA ((t/n) • X) * expA ((t/n) • Y))^n ∈ psi φ '' T.K
  have hseq : ∀ᶠ n : ℕ in atTop,
      (expA ((t / n) • X) * expA ((t / n) • Y)) ^ n ∈ psi φ '' T.K := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (max 1 (max |t| (2 * B / T.rW))) + 1)] with n hn
    have hn_gt : max 1 (max |t| (2 * B / T.rW)) < (n : ℝ) := by
      have h1 : max 1 (max |t| (2 * B / T.rW)) ≤ Nat.ceil (max 1 (max |t| (2 * B / T.rW))) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (max 1 (max |t| (2 * B / T.rW))) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (1 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_gt)
    have hnt : |t| ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt)
    have hnB : 2 * B / T.rW < n :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
    have hn_pos : (0 : ℝ) < n := by linarith
    have hs_le : |t / n| ≤ δ / M := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      nlinarith [div_nonneg hδ_pos.le hM_pos.le]
    obtain ⟨a, haW, ha_eq⟩ := hX_trap (t / n) hs_le
    obtain ⟨b, hbW, hb_eq⟩ := hY_trap (t / n) hs_le
    have hbound_k : ∀ k ≤ n, ‖psi φ ((a * b) ^ k) - 1‖ < T.rW := by
      intro k hk
      have hpsi_k : psi φ ((a * b) ^ k) = (expA ((t / n) • X) * expA ((t / n) • Y)) ^ k := by
        rw [map_pow, map_mul, ha_eq, hb_eq]
      rw [hpsi_k]
      have hkt : |(k : ℝ) * (t / n)| ≤ |t| := by
        rw [abs_mul, Nat.abs_cast, abs_div, abs_of_pos hn_pos, mul_div_assoc', div_le_iff₀ hn_pos]
        have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
        nlinarith [hk_le, abs_nonneg t]
      have h1 := hB n (max_le hn1 hnt) k hk
      have h2 := htsub ((k : ℝ) * (t / n)) hkt
      have hBn : B / n < T.rW / 2 := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ T.hrW_pos).mp hnB
        linarith
      calc ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - 1‖
          ≤ ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ k - expA (((k : ℝ) * (t / n)) • (X + Y))‖ +
            ‖expA (((k : ℝ) * (t / n)) • (X + Y)) - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < T.rW / 2 + T.rW / 2 := add_lt_add (lt_of_le_of_lt h1 hBn) h2
        _ = T.rW := add_halves T.rW
    have habn : (a * b) ^ n ∈ T.W := T.trap_mul_pow haW hbW hbound_k n le_rfl
    refine ⟨(a * b) ^ n, T.hW_sub habn, ?_⟩
    rw [map_pow, map_mul, ha_eq, hb_eq]
  have htend : Tendsto (fun n : ℕ => (expA ((t / n) • X) * expA ((t / n) • Y)) ^ n)
      atTop (𝓝 (expA (t • (X + Y)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    refine ⟨Nat.ceil (max 1 (max |t| (B / ε))) + 1, fun n hn => ?_⟩
    have hn_gt : max 1 (max |t| (B / ε)) < (n : ℝ) := by
      have h1 : max 1 (max |t| (B / ε)) ≤ Nat.ceil (max 1 (max |t| (B / ε))) := Nat.le_ceil _
      have h2 : (Nat.ceil (max 1 (max |t| (B / ε))) : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (1 : ℝ) ≤ n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn_gt)
    have hnt : |t| ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_gt)
    have hnB : B / ε < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_gt
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1 := hB n (max_le hn1 hnt) n le_rfl
    rw [mul_div_cancel₀ _ hn_pos.ne'] at h1
    rw [dist_eq_norm]
    calc ‖(expA ((t / n) • X) * expA ((t / n) • Y)) ^ n - expA (t • (X + Y))‖
        ≤ B / n := h1
      _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε_pos).mp hnB
        linarith
  exact himg_closed.mem_of_tendsto htend hseq

def lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    Submodule ℝ (Alg H) where
  carrier := lieAlgSet φ T
  zero_mem' := zero_mem_lieAlgSet T
  add_mem' := fun hX hY => add_mem_lieAlgSet hφ T hX hY
  smul_mem' := fun c _ hX => smul_mem_lieAlgSet T c hX

lemma isClosed_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    IsClosed (lieAlg φ hφ T : Set (Alg H)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u X hu hlim
  obtain ⟨δ, hδ_pos, _, hδ⟩ := exists_exp_ball_into (H := H) T.rW T.hrW_pos
  have himg_closed : IsClosed (psi φ '' T.K) :=
    (T.hK_comp.image (psi_continuous φ hφ)).isClosed
  let M : ℝ := ‖X‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht => ?_⟩
  have hnorm_ev : ∀ᶠ n in atTop, ‖u n‖ ≤ M := by
    have h1 : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖X‖) := hlim.norm
    exact (h1.eventually (gt_mem_nhds (by dsimp only [M]; linarith))).mono fun _ h => le_of_lt h
  have hmem_ev : ∀ᶠ n in atTop, expA (t • u n) ∈ psi φ '' T.K := by
    filter_upwards [hnorm_ev] with n hnu
    have hW := mem_lieAlg_trap T (hu n) (div_nonneg hδ_pos.le hM_pos.le) (fun s hs => by
      apply hδ
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖u n‖ ≤ (δ / M) * M := mul_le_mul hs hnu (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ hM_pos.ne') t ht
    exact image_mono T.hW_sub hW
  have htend : Tendsto (fun n => expA (t • u n)) atTop (𝓝 (expA (t • X))) :=
    ((contDiff_expA (H := H)).continuous.tendsto _).comp (hlim.const_smul t)
  exact himg_closed.mem_of_tendsto htend hmem_ev

lemma finiteDimensional_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    FiniteDimensional ℝ (lieAlg φ hφ T) := by
  obtain ⟨rLog, hrLog_pos, hrLog_sub, _⟩ := exists_opLog_ball (H := H)
  let r' : ℝ := min (T.rW / 2) (rLog / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos T.hrW_pos) (half_pos hrLog_pos)
  obtain ⟨δ, hδ_pos, hδ_src, hδ_ball⟩ := exists_exp_ball_into (H := H) r' hr'_pos
  have hK_sub : (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' ⊆ (expHomeo H).target := by
    intro u hu
    apply hrLog_sub
    rw [Metric.mem_ball]
    have h1 : dist u 1 ≤ r' := Metric.mem_closedBall.mp hu.2
    have h2 : r' < rLog := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrLog_pos)
    linarith
  have hKA_comp : IsCompact ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (T.hK_comp.image (psi_continuous φ hφ)).inter_right isClosed_closedBall
  have hopLog_cont : ContinuousOn (opLog (H := H))
      ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (expHomeo H).continuousOn_symm.mono hK_sub
  have himg_comp : IsCompact (opLog '' ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r')) :=
    hKA_comp.image_of_continuousOn hopLog_cont
  -- Show closedBall (0 : lieAlg) δ is compact
  have hsub : Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ ⊆
      opLog '' ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') := by
    rintro _ ⟨X, hX, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have hX_norm : ‖(X : Alg H)‖ ≤ δ := hX
    have hX_src : (X : Alg H) ∈ (expHomeo H).source :=
      hδ_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hX_norm)
    have hexp_mem : expA (X : Alg H) ∈ psi φ '' T.K := by
      have hW := mem_lieAlg_trap T X.2 zero_le_one (fun s hs => by
        have hsn : ‖s • (X : Alg H)‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg (X : Alg H)]
        exact (hδ_ball _ hsn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le)))
        1 (by simp)
      rw [one_smul] at hW
      exact image_mono T.hW_sub hW
    have hexp_ball : expA (X : Alg H) ∈ Metric.closedBall (1 : Alg H) r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hδ_ball _ hX_norm).le
    exact ⟨expA (X : Alg H), ⟨hexp_mem, hexp_ball⟩, opLog_expA hX_src⟩
  have hcl_img : IsClosed (Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ) := by
    have heq : Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ =
        (lieAlg φ hφ T : Set (Alg H)) ∩ Metric.closedBall (0 : Alg H) δ := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, hxball, rfl⟩
        exact ⟨hx, hxball⟩
      · rintro ⟨hy, hyball⟩
        exact ⟨⟨y, hy⟩, hyball, rfl⟩
    rw [heq]
    exact (isClosed_lieAlg φ hφ T).inter isClosed_closedBall
  have hball_img_comp : IsCompact (Subtype.val '' Metric.closedBall (0 : lieAlg φ hφ T) δ) :=
    himg_comp.of_isClosed_subset hcl_img hsub
  have hball_comp : IsCompact (Metric.closedBall (0 : lieAlg φ hφ T) δ) :=
    (Topology.IsInducing.subtypeVal.isCompact_iff).mpr hball_img_comp
  exact FiniteDimensional.of_isCompact_closedBall ℝ hδ_pos hball_comp

lemma exists_proj_lieAlg (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ) :
    ∃ P : Alg H →L[ℝ] lieAlg φ hφ T, ∀ X : lieAlg φ hφ T, P (X : Alg H) = X := by
  have : FiniteDimensional ℝ (lieAlg φ hφ T) := finiteDimensional_lieAlg φ hφ T
  let b := Module.finBasis ℝ (lieAlg φ hφ T)
  have hext : ∀ i, ∃ f : StrongDual ℝ (Alg H), ∀ X : lieAlg φ hφ T, f X = b.coord i X := by
    intro i
    let fi : StrongDual ℝ (lieAlg φ hφ T) :=
      (b.coord i).toContinuousLinearMap
    obtain ⟨f, hf, _⟩ := exists_extension_norm_eq (lieAlg φ hφ T) fi
    exact ⟨f, hf⟩
  choose f hf using hext
  refine ⟨∑ i, (f i).smulRight (b i), fun X => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, hf]
  exact b.sum_repr X

end Step4

/-! ### Step 5: Banach IFT on `(X, Y) ↦ exp X * exp Y` and scaling-compactness -/

section AbstractMulIFT

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma hasStrictFDerivAt_exp_mul_exp (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    let M : Submodule ℝ A := LinearMap.ker P.toLinearMap
    ∃ (eSum : (𝔤 × M) ≃L[ℝ] A),
      (∀ p : 𝔤 × M, eSum p = (p.1 : A) + (p.2 : A)) ∧
      HasStrictFDerivAt (fun p : 𝔤 × M => NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A))
        (eSum : (𝔤 × M) →L[ℝ] A) ((0 : 𝔤), (0 : M)) := by
  intro M
  let eSumLin : (𝔤 × M) ≃ₗ[ℝ] A :=
    { toFun := fun p => (p.1 : A) + (p.2 : A)
      map_add' := fun p q => by simp [add_assoc, add_left_comm]
      map_smul' := fun c p => by simp [smul_add]
      invFun := fun Z => (P Z, ⟨Z - (P Z : A), by
        change P (Z - (P Z : A)) = 0
        rw [map_sub, hP, sub_self]⟩)
      left_inv := fun ⟨X, Y⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change P ((X : A) + (Y : A)) = X
          rw [map_add, hP, show P (Y : A) = 0 from Y.2, add_zero]
        · change ((X : A) + (Y : A)) - (P ((X : A) + (Y : A)) : A) = (Y : A)
          rw [map_add, hP, show P (Y : A) = 0 from Y.2, add_zero, add_sub_cancel_left]
      right_inv := fun Z => by
        change (P Z : A) + (Z - (P Z : A)) = Z
        abel }
  let eSum : (𝔤 × M) ≃L[ℝ] A :=
    { toLinearEquiv := eSumLin
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
      continuous_invFun :=
        P.continuous.prodMk ((continuous_id.sub (continuous_subtype_val.comp P.continuous)).subtype_mk _) }
  refine ⟨eSum, fun _ => rfl, ?_⟩
  have hexp0 : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
  let π₁ : (𝔤 × M) →L[ℝ] A := 𝔤.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔤 M)
  let π₂ : (𝔤 × M) →L[ℝ] A := M.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔤 M)
  have hf₁ :=
    (show HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (π₁ ((0 : 𝔤), (0 : M))) by
      simpa [π₁] using hexp0).comp ((0 : 𝔤), (0 : M)) (π₁.hasStrictFDerivAt (x := ((0 : 𝔤), (0 : M))))
  have hf₂ :=
    (show HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (π₂ ((0 : 𝔤), (0 : M))) by
      simpa [π₂] using hexp0).comp ((0 : 𝔤), (0 : M)) (π₂.hasStrictFDerivAt (x := ((0 : 𝔤), (0 : M))))
  have hmul := (ContinuousLinearMap.mul ℝ A).hasStrictFDerivAt_of_bilinear hf₁ hf₂
  have hderiv :
      (((ContinuousLinearMap.precompR (𝔤 × M) (ContinuousLinearMap.mul ℝ A))
        (NormedSpace.exp (π₁ ((0 : 𝔤), (0 : M))))) ((1 : A →L[ℝ] A).comp π₂) +
      ((ContinuousLinearMap.precompL (𝔤 × M) (ContinuousLinearMap.mul ℝ A))
        ((1 : A →L[ℝ] A).comp π₁)) (NormedSpace.exp (π₂ ((0 : 𝔤), (0 : M))))) =
      (eSum : (𝔤 × M) →L[ℝ] A) := by
    apply ContinuousLinearMap.ext
    rintro ⟨X, Y⟩
    simp [eSum, eSumLin, π₁, π₂, NormedSpace.exp_zero, add_comm]
  rw [hderiv] at hmul
  exact hmul

noncomputable def mulExpHomeo (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    OpenPartialHomeomorph (𝔤 × LinearMap.ker P.toLinearMap) A := by
  have hM_closed : IsClosed (LinearMap.ker P.toLinearMap : Set A) :=
    isClosed_singleton.preimage P.continuous
  have : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  have : CompleteSpace (LinearMap.ker P.toLinearMap) := hM_closed.completeSpace_coe
  have h := hasStrictFDerivAt_exp_mul_exp 𝔤 P hP
  exact (Classical.choose_spec h).2.toOpenPartialHomeomorph _

lemma mulExpHomeo_apply (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X)
    (p : 𝔤 × LinearMap.ker P.toLinearMap) :
    mulExpHomeo 𝔤 P hP p = NormedSpace.exp (p.1 : A) * NormedSpace.exp (p.2 : A) := rfl

lemma zero_mem_mulExpHomeo_source (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    ((0 : 𝔤), (0 : LinearMap.ker P.toLinearMap)) ∈ (mulExpHomeo 𝔤 P hP).source := by
  unfold mulExpHomeo
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

lemma one_mem_mulExpHomeo_target (𝔤 : Submodule ℝ A) [FiniteDimensional ℝ 𝔤]
    (P : A →L[ℝ] 𝔤) (hP : ∀ X : 𝔤, P (X : A) = X) :
    (1 : A) ∈ (mulExpHomeo 𝔤 P hP).target := by
  have h : mulExpHomeo 𝔤 P hP ((0 : 𝔤), (0 : LinearMap.ker P.toLinearMap)) ∈
      (mulExpHomeo 𝔤 P hP).target :=
    (mulExpHomeo 𝔤 P hP).map_source (zero_mem_mulExpHomeo_source 𝔤 P hP)
  simpa [mulExpHomeo_apply, NormedSpace.exp_zero] using h

end AbstractMulIFT

section Step5

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma expA_neg_mul_self (X : Alg H) : expA (-X) * expA X = 1 := by
  rw [← expA_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, expA, NormedSpace.exp_zero]

lemma expA_mul_neg_self (X : Alg H) : expA X * expA (-X) = 1 := by
  rw [← expA_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, expA, NormedSpace.exp_zero]

lemma exists_exp_lieAlg_mem_nhds_one
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) (T : TrapData φ)
    (P : Alg H →L[ℝ] lieAlg φ hφ T) (hP : ∀ X : lieAlg φ hφ T, P (X : Alg H) = X) :
    ∃ rLog > 0, ∃ δ > 0,
      Metric.ball (1 : Alg H) rLog ⊆ (expHomeo H).target ∧
      (∀ u ∈ Metric.ball (1 : Alg H) rLog, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H)) u) ∧
      Metric.closedBall (0 : Alg H) δ ⊆ (expHomeo H).source ∧
      (∀ X : Alg H, ‖X‖ ≤ δ → ‖expA X - 1‖ < min (T.rW / 2) (rLog / 2)) ∧
      {q ∈ T.W | ∃ X : lieAlg φ hφ T, ‖X‖ < δ ∧ psi φ q = expA (X : Alg H)} ∈
        𝓝 (1 : G ⧸ φ.ker) := by
  have : FiniteDimensional ℝ (lieAlg φ hφ T) := finiteDimensional_lieAlg φ hφ T
  let 𝔤 := lieAlg φ hφ T
  let M : Submodule ℝ (Alg H) := LinearMap.ker P.toLinearMap
  have hM_closed : IsClosed (M : Set (Alg H)) :=
    isClosed_singleton.preimage P.continuous
  let ΦHomeo : OpenPartialHomeomorph (𝔤 × M) (Alg H) := mulExpHomeo 𝔤 P hP
  have h0_src : ((0 : 𝔤), (0 : M)) ∈ ΦHomeo.source := zero_mem_mulExpHomeo_source 𝔤 P hP
  have h1_tgt : (1 : Alg H) ∈ ΦHomeo.target := one_mem_mulExpHomeo_target 𝔤 P hP
  have hΦ_symm_1 : ΦHomeo.symm 1 = ((0 : 𝔤), (0 : M)) := by
    have h00 : ΦHomeo ((0 : 𝔤), (0 : M)) = 1 := by
      dsimp only [ΦHomeo]
      rw [mulExpHomeo_apply]
      simp [NormedSpace.exp_zero]
    have h := ΦHomeo.left_inv h0_src
    rwa [h00] at h
  -- Choose rLog and δ₁
  obtain ⟨rLog, hrLog_pos, hrLog_sub, hrLog_diff⟩ := exists_opLog_ball (H := H)
  let r' : ℝ := min (T.rW / 2) (rLog / 2)
  have hr'_pos : 0 < r' := lt_min (half_pos T.hrW_pos) (half_pos hrLog_pos)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_src, hδ₁_ball⟩ := exists_exp_ball_into (H := H) r' hr'_pos
  refine ⟨rLog, hrLog_pos, δ₁, hδ₁_pos, hrLog_sub, hrLog_diff, hδ₁_src, hδ₁_ball, ?_⟩
  -- Prove S := {q ∈ T.W | ∃ X : 𝔤, ‖X‖ < δ₁ ∧ psi φ q = expA X} ∈ 𝓝 1 by contradiction
  let S : Set (G ⧸ φ.ker) :=
    {q ∈ T.W | ∃ X : 𝔤, ‖X‖ < δ₁ ∧ psi φ q = expA (X : Alg H)}
  by_contra hS_not_nhds
  -- Extract a sequence q n ∈ T.W \ S with ‖psi φ (q n) - 1‖ < 1 / (n + 1)
  have hex_q : ∀ n : ℕ, ∃ q ∈ T.W, ‖psi φ q - 1‖ < 1 / ((n : ℝ) + 1) ∧ q ∉ S := by
    intro n
    let U : Set (G ⧸ φ.ker) :=
      T.W ∩ (psi φ ⁻¹' Metric.ball (1 : Alg H) (1 / ((n : ℝ) + 1)))
    have hU_open : IsOpen U :=
      T.hW_open.inter (Metric.isOpen_ball.preimage (psi_continuous φ hφ))
    have hU_one : (1 : G ⧸ φ.ker) ∈ U := by
      refine ⟨T.hW_one, ?_⟩
      rw [mem_preimage, map_one, Metric.mem_ball, dist_self]
      positivity
    have hnot_sub : ¬ (U ⊆ S) := fun hsub => hS_not_nhds (mem_of_superset (hU_open.mem_nhds hU_one) hsub)
    rw [not_subset] at hnot_sub
    obtain ⟨q, ⟨hqW, hqball⟩, hqS⟩ := hnot_sub
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hqball
    exact ⟨q, hqW, hqball, hqS⟩
  choose q hqW hqdist hqnotS using hex_q
  have hpsi_q_lim : Tendsto (fun n => psi φ (q n)) atTop (𝓝 (1 : Alg H)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : 1 / ((n : ℝ) + 1) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
      have h3 : (N : ℝ) ≤ (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      nlinarith
    exact (hqdist n).trans h1
  have hq_lim : Tendsto q atTop (𝓝 (1 : G ⧸ φ.ker)) :=
    T.tendsto_of_psi_tendsto hφ (Eventually.of_forall fun n => T.hW_sub (hqW n))
      (T.hW_sub T.hW_one) (by simpa using hpsi_q_lim)
  -- Apply ΦHomeo.symm to psi φ (q n)
  let X : ℕ → 𝔤 := fun n => (ΦHomeo.symm (psi φ (q n))).1
  let Y : ℕ → M := fun n => (ΦHomeo.symm (psi φ (q n))).2
  have hXY_lim : Tendsto (fun n => ΦHomeo.symm (psi φ (q n))) atTop (𝓝 ((0 : 𝔤), (0 : M))) := by
    rw [← hΦ_symm_1]
    exact (ΦHomeo.continuousAt_symm h1_tgt).tendsto.comp hpsi_q_lim
  have hX_lim : Tendsto X atTop (𝓝 (0 : 𝔤)) := continuous_fst.continuousAt.tendsto.comp hXY_lim
  have hY_lim : Tendsto Y atTop (𝓝 (0 : M)) := continuous_snd.continuousAt.tendsto.comp hXY_lim
  have hpsi_tgt : ∀ᶠ n in atTop, psi φ (q n) ∈ ΦHomeo.target :=
    hpsi_q_lim.eventually (ΦHomeo.open_target.mem_nhds h1_tgt)
  have hX_small : ∀ᶠ n in atTop, ‖X n‖ < δ₁ := by
    have h1 : Tendsto (fun n => ‖X n‖) atTop (𝓝 0) := by simpa using hX_lim.norm
    exact h1.eventually (gt_mem_nhds hδ₁_pos)
  -- Helper: for any X₀ : 𝔤 with ‖X₀‖ ≤ δ₁, expA X₀ ∈ psi φ '' T.W
  have hexp_𝔤 : ∀ X₀ : 𝔤, ‖X₀‖ ≤ δ₁ → ∃ g ∈ T.W, psi φ g = expA (X₀ : Alg H) := by
    intro X₀ hX₀
    have hW := mem_lieAlg_trap T X₀.2 zero_le_one (fun s hs => by
      have hsn : ‖s • (X₀ : Alg H)‖ ≤ δ₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : ‖(X₀ : Alg H)‖ ≤ δ₁ := hX₀
        nlinarith [norm_nonneg (X₀ : Alg H)]
      exact (hδ₁_ball _ hsn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le)))
      1 (by simp)
    rw [one_smul] at hW
    exact hW
  -- Choose g n ∈ T.W with psi φ (g n) = expA (X n) when ‖X n‖ ≤ δ₁ (else 1)
  have hex_g : ∀ n : ℕ, ∃ g ∈ T.W, ‖X n‖ ≤ δ₁ → psi φ g = expA (X n : Alg H) := by
    intro n
    by_cases h : ‖X n‖ ≤ δ₁
    · obtain ⟨g, hgW, hg_eq⟩ := hexp_𝔤 (X n) h
      exact ⟨g, hgW, fun _ => hg_eq⟩
    · exact ⟨1, T.hW_one, fun h' => (h h').elim⟩
  choose g hgW hg_eq using hex_g
  have hg_lim : Tendsto g atTop (𝓝 (1 : G ⧸ φ.ker)) := by
    apply T.tendsto_of_psi_tendsto hφ (Eventually.of_forall fun n => T.hW_sub (hgW n))
      (T.hW_sub T.hW_one)
    have hexpX_lim : Tendsto (fun n => expA (X n : Alg H)) atTop (𝓝 (1 : Alg H)) := by
      have h1 : Tendsto (fun n => (X n : Alg H)) atTop (𝓝 (0 : Alg H)) :=
        continuous_subtype_val.continuousAt.tendsto.comp hX_lim
      have h2 : Tendsto (fun n => expA (X n : Alg H)) atTop (𝓝 (expA (0 : Alg H))) :=
        ((contDiff_expA (H := H)).continuous.tendsto 0).comp h1
      rwa [show expA (0 : Alg H) = 1 by simp [expA, NormedSpace.exp_zero]] at h2
    rw [map_one]
    refine hexpX_lim.congr' ?_
    filter_upwards [hX_small] with n hn
    exact (hg_eq n hn.le).symm
  -- Define q' n := (g n)⁻¹ * q n
  let q' : ℕ → G ⧸ φ.ker := fun n => (g n)⁻¹ * q n
  have hq'_lim : Tendsto q' atTop (𝓝 (1 : G ⧸ φ.ker)) := by
    simpa using (hg_lim.inv).mul hq_lim
  have hq'_W : ∀ᶠ n in atTop, q' n ∈ T.W :=
    hq'_lim.eventually (T.hW_open.mem_nhds T.hW_one)
  have hq'_psi : ∀ᶠ n in atTop, psi φ (q' n) = expA (Y n : Alg H) := by
    filter_upwards [hpsi_tgt, hX_small] with n htgt hXs
    have hfac : psi φ (q n) = expA (X n : Alg H) * expA (Y n : Alg H) :=
      (ΦHomeo.right_inv htgt).symm
    have hgn : psi φ (g n) = expA (X n : Alg H) := hg_eq n hXs.le
    dsimp only [q']
    rw [map_mul, hfac, ← hgn, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hY_ne : ∀ᶠ n in atTop, Y n ≠ 0 := by
    filter_upwards [hpsi_tgt, hX_small] with n htgt hXs
    intro hY0
    have hfac : psi φ (q n) = expA (X n : Alg H) * expA (Y n : Alg H) :=
      (ΦHomeo.right_inv htgt).symm
    rw [hY0] at hfac
    have hqeq : psi φ (q n) = expA (X n : Alg H) := by
      simpa [expA, NormedSpace.exp_zero] using hfac
    exact hqnotS n ⟨hqW n, X n, hXs, hqeq⟩
  -- Scaling with ε := δ₁ / 2
  let ε : ℝ := δ₁ / 2
  have hε_pos : 0 < ε := half_pos hδ₁_pos
  have hY_small : ∀ᶠ n in atTop, ‖(Y n : Alg H)‖ < ε := by
    have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
      simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
    exact h1.eventually (gt_mem_nhds hε_pos)
  let m : ℕ → ℕ := fun n => Nat.floor (ε / ‖(Y n : Alg H)‖)
  -- Eventual properties of m n
  have hm_ev : ∀ᶠ n in atTop,
      q' n ∈ T.W ∧ psi φ (q' n) = expA (Y n : Alg H) ∧
      0 < ‖(Y n : Alg H)‖ ∧ ‖(Y n : Alg H)‖ < ε ∧
      1 ≤ m n ∧ (m n : ℝ) * ‖(Y n : Alg H)‖ ≤ ε ∧
      ε - ‖(Y n : Alg H)‖ < (m n : ℝ) * ‖(Y n : Alg H)‖ := by
    filter_upwards [hq'_W, hq'_psi, hY_ne, hY_small] with n hW hpsi hne hsm
    have hpos : 0 < ‖(Y n : Alg H)‖ := norm_pos_iff.mpr (by
      intro h0; exact hne (Subtype.ext h0))
    have hge1 : 1 ≤ ε / ‖(Y n : Alg H)‖ := (one_le_div hpos).mpr hsm.le
    have hm1 : 1 ≤ m n := Nat.le_floor (by exact_mod_cast hge1)
    have hm_le : (m n : ℝ) * ‖(Y n : Alg H)‖ ≤ ε := by
      have := Nat.floor_le (div_nonneg hε_pos.le hpos.le)
      exact (le_div_iff₀ hpos).mp this
    have hm_gt : ε - ‖(Y n : Alg H)‖ < (m n : ℝ) * ‖(Y n : Alg H)‖ := by
      have := Nat.lt_floor_add_one (ε / ‖(Y n : Alg H)‖)
      have h1 : ε < ((m n : ℝ) + 1) * ‖(Y n : Alg H)‖ := (div_lt_iff₀ hpos).mp this
      linarith
    exact ⟨hW, hpsi, hpos, hsm, hm1, hm_le, hm_gt⟩
  -- For eventually all n, expA ((m n : ℝ) • Y n) ∈ psi φ '' T.K ∩ closedBall 1 r'
  have hmem_comp : ∀ᶠ n in atTop,
      expA ((m n : ℝ) • (Y n : Alg H)) ∈ (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' := by
    filter_upwards [hm_ev] with n ⟨hW, hpsi, _, _, _, hm_le, _⟩
    have hpow_bound : ∀ k ≤ m n, ‖psi φ ((q' n) ^ k) - 1‖ < T.rW := by
      intro k hk
      have hpsi_k : psi φ ((q' n) ^ k) = expA ((k : ℝ) • (Y n : Alg H)) := by
        rw [map_pow, hpsi, ← expA_nsmul]
        congr 1; rw [Nat.cast_smul_eq_nsmul]
      rw [hpsi_k]
      have hkn : ‖(k : ℝ) • (Y n : Alg H)‖ ≤ δ₁ := by
        rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        have hk_le : (k : ℝ) ≤ m n := Nat.cast_le.mpr hk
        have : (k : ℝ) * ‖(Y n : Alg H)‖ ≤ (m n : ℝ) * ‖(Y n : Alg H)‖ :=
          mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
        dsimp only [ε] at hm_le
        linarith
      exact (hδ₁_ball _ hkn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
    have hqmW : (q' n) ^ (m n) ∈ T.W := T.trap_pow hW hpow_bound (m n) le_rfl
    have hpsi_m : psi φ ((q' n) ^ (m n)) = expA ((m n : ℝ) • (Y n : Alg H)) := by
      rw [map_pow, hpsi, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
    refine ⟨⟨(q' n) ^ (m n), T.hW_sub hqmW, hpsi_m⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hmn : ‖(m n : ℝ) • (Y n : Alg H)‖ ≤ δ₁ := by
      rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
      dsimp only [ε] at hm_le; linarith
    exact (hδ₁_ball _ hmn).le
  -- Extract a convergent subsequence from the compact set (psi φ '' T.K) ∩ closedBall 1 r'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm_ev.and hmem_comp)
  have hKA_comp : IsCompact ((psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r') :=
    (T.hK_comp.image (psi_continuous φ hφ)).inter_right isClosed_closedBall
  have hseq_in : ∀ k : ℕ,
      expA ((m (k + N₀) : ℝ) • (Y (k + N₀) : Alg H)) ∈
        (psi φ '' T.K) ∩ Metric.closedBall (1 : Alg H) r' :=
    fun k => (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2
  obtain ⟨uStar, huStar_mem, σ₀, hσ₀_mono, huStar_lim⟩ :=
    hKA_comp.tendsto_subseq hseq_in
  let σ : ℕ → ℕ := fun k => σ₀ k + N₀
  have hσ_tend : Tendsto σ atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hσ₀_mono.tendsto_atTop
  -- Apply opLog to get (m (σ k) : ℝ) • Y (σ k) → YStar := opLog uStar
  have huStar_tgt : uStar ∈ (expHomeo H).target := by
    apply hrLog_sub
    rw [Metric.mem_ball]
    have h1 : dist uStar 1 ≤ r' := Metric.mem_closedBall.mp huStar_mem.2
    have h2 : r' < rLog := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrLog_pos)
    linarith
  let YStar : Alg H := opLog uStar
  have hYStar_lim : Tendsto (fun k => (m (σ k) : ℝ) • (Y (σ k) : Alg H)) atTop (𝓝 YStar) := by
    have h1 : Tendsto (fun k => opLog (expA ((m (σ k) : ℝ) • (Y (σ k) : Alg H)))) atTop (𝓝 YStar) :=
      ((expHomeo H).continuousAt_symm huStar_tgt).tendsto.comp huStar_lim
    refine h1.congr fun k => ?_
    have hmk : ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖ ≤ δ₁ := by
      rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
      have hle := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.1
      dsimp only [ε] at hle; linarith
    exact opLog_expA (hδ₁_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hmk))
  -- Property 1: YStar ∈ M
  have hYStar_M : YStar ∈ M := by
    refine hM_closed.mem_of_tendsto hYStar_lim (Eventually.of_forall fun k => ?_)
    exact M.smul_mem (m (σ k) : ℝ) (Y (σ k)).2
  -- Property 2: ‖YStar‖ = ε
  have hYStar_norm : ‖YStar‖ = ε := by
    have hnorm_lim : Tendsto (fun k => ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖) atTop (𝓝 ‖YStar‖) :=
      hYStar_lim.norm
    have hnorm_eps : Tendsto (fun k => ‖(m (σ k) : ℝ) • (Y (σ k) : Alg H)‖) atTop (𝓝 ε) := by
      have hY0 : Tendsto (fun k => ‖(Y (σ k) : Alg H)‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
          simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
        exact h1.comp hσ_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hY0) tendsto_const_nhds (fun k => ?_) (fun k => ?_)
      · rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        exact (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.2.le
      · rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        exact (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1.2.2.2.2.2.1
    exact tendsto_nhds_unique hnorm_lim hnorm_eps
  -- Property 3: YStar ∈ 𝔤 (for every |t| ≤ 1, expA (t • YStar) ∈ psi φ '' T.K)
  have hYStar_𝔤 : YStar ∈ (𝔤 : Set (Alg H)) := by
    refine ⟨1, one_pos, fun t ht => ?_⟩
    have himg_closed : IsClosed (psi φ '' T.K) :=
      (T.hK_comp.image (psi_continuous φ hφ)).isClosed
    have habs_le : |t| ≤ 1 := ht
    -- Define j k := Nat.floor (|t| * m (σ k)) ≤ m (σ k)
    let j : ℕ → ℕ := fun k => Nat.floor (|t| * (m (σ k) : ℝ))
    have hj_le : ∀ k, j k ≤ m (σ k) := fun k => by
      apply Nat.floor_le_of_le
      nlinarith [abs_nonneg t, (Nat.cast_nonneg (m (σ k)) : (0 : ℝ) ≤ m (σ k))]
    have hj_lim : Tendsto (fun k => (j k : ℝ) • (Y (σ k) : Alg H)) atTop (𝓝 (|t| • YStar)) := by
      have hdiff_lim : Tendsto (fun k => (j k : ℝ) • (Y (σ k) : Alg H) -
          |t| • ((m (σ k) : ℝ) • (Y (σ k) : Alg H))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hY0 : Tendsto (fun k => ‖(Y (σ k) : Alg H)‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => ‖(Y n : Alg H)‖) atTop (𝓝 0) := by
            simpa using (continuous_subtype_val.continuousAt.tendsto.comp hY_lim).norm
          exact h1.comp hσ_tend
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hY0
        rw [smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have h1 : (j k : ℝ) ≤ |t| * (m (σ k) : ℝ) :=
          Nat.floor_le (mul_nonneg (abs_nonneg t) (Nat.cast_nonneg _))
        have h2 : |t| * (m (σ k) : ℝ) < (j k : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have habs : |(j k : ℝ) - |t| * (m (σ k) : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [norm_nonneg (Y (σ k) : Alg H)]
      have hmul_lim : Tendsto (fun k => |t| • ((m (σ k) : ℝ) • (Y (σ k) : Alg H)))
          atTop (𝓝 (|t| • YStar)) := hYStar_lim.const_smul |t|
      simpa using hdiff_lim.add hmul_lim
    by_cases ht0 : 0 ≤ t
    · have ht_eq : |t| = t := abs_of_nonneg ht0
      rw [ht_eq] at hj_lim
      have hexp_lim : Tendsto (fun k => expA ((j k : ℝ) • (Y (σ k) : Alg H)))
          atTop (𝓝 (expA (t • YStar))) :=
        ((contDiff_expA (H := H)).continuous.tendsto _).comp hj_lim
      refine himg_closed.mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
      have hdata := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1
      have hpow_bound : ∀ l ≤ m (σ k), ‖psi φ ((q' (σ k)) ^ l) - 1‖ < T.rW := by
        intro l hl
        have hpsi_l : psi φ ((q' (σ k)) ^ l) = expA ((l : ℝ) • (Y (σ k) : Alg H)) := by
          rw [map_pow, hdata.2.1, ← expA_nsmul]
          congr 1; rw [Nat.cast_smul_eq_nsmul]
        rw [hpsi_l]
        have hln : ‖(l : ℝ) • (Y (σ k) : Alg H)‖ ≤ δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
          have hl_le : (l : ℝ) ≤ m (σ k) := Nat.cast_le.mpr hl
          have hle := hdata.2.2.2.2.2.1
          have : (l : ℝ) * ‖(Y (σ k) : Alg H)‖ ≤ (m (σ k) : ℝ) * ‖(Y (σ k) : Alg H)‖ :=
            mul_le_mul_of_nonneg_right hl_le (norm_nonneg _)
          dsimp only [ε] at hle; linarith
        exact (hδ₁_ball _ hln).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
      have hqW_j : (q' (σ k)) ^ (j k) ∈ T.W := T.trap_pow hdata.1 hpow_bound (j k) (hj_le k)
      refine ⟨(q' (σ k)) ^ (j k), T.hW_sub hqW_j, ?_⟩
      rw [map_pow, hdata.2.1, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
    · have ht_eq : |t| = -t := abs_of_neg (lt_of_not_ge ht0)
      have hj_neg_lim : Tendsto (fun k => (j k : ℝ) • (-(Y (σ k) : Alg H)))
          atTop (𝓝 (t • YStar)) := by
        have h1 : Tendsto (fun k => -((j k : ℝ) • (Y (σ k) : Alg H)))
            atTop (𝓝 (-(|t| • YStar))) := hj_lim.neg
        rw [ht_eq, neg_smul, neg_neg] at h1
        simpa [smul_neg] using h1
      have hexp_lim : Tendsto (fun k => expA ((j k : ℝ) • (-(Y (σ k) : Alg H))))
          atTop (𝓝 (expA (t • YStar))) :=
        ((contDiff_expA (H := H)).continuous.tendsto _).comp hj_neg_lim
      refine himg_closed.mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
      have hdata := (hN₀ (σ k) (Nat.le_add_left N₀ (σ₀ k))).1
      have hinv_psi : psi φ ((q' (σ k))⁻¹) = expA (-(Y (σ k) : Alg H)) := by
        have h1 : psi φ ((q' (σ k))⁻¹) * psi φ (q' (σ k)) = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        calc psi φ ((q' (σ k))⁻¹)
            = psi φ ((q' (σ k))⁻¹) * (expA (Y (σ k) : Alg H) * expA (-(Y (σ k) : Alg H))) := by
                rw [expA_mul_neg_self, mul_one]
          _ = (psi φ ((q' (σ k))⁻¹) * psi φ (q' (σ k))) * expA (-(Y (σ k) : Alg H)) := by
                rw [← hdata.2.1, mul_assoc]
          _ = expA (-(Y (σ k) : Alg H)) := by rw [h1, one_mul]
      have hpow_bound : ∀ l ≤ m (σ k), ‖psi φ (((q' (σ k))⁻¹) ^ l) - 1‖ < T.rW := by
        intro l hl
        have hpsi_l : psi φ (((q' (σ k))⁻¹) ^ l) = expA ((l : ℝ) • (-(Y (σ k) : Alg H))) := by
          rw [map_pow, hinv_psi, ← expA_nsmul]
          congr 1; rw [Nat.cast_smul_eq_nsmul]
        rw [hpsi_l]
        have hln : ‖(l : ℝ) • (-(Y (σ k) : Alg H))‖ ≤ δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast, norm_neg]
          have hl_le : (l : ℝ) ≤ m (σ k) := Nat.cast_le.mpr hl
          have hle := hdata.2.2.2.2.2.1
          have : (l : ℝ) * ‖(Y (σ k) : Alg H)‖ ≤ (m (σ k) : ℝ) * ‖(Y (σ k) : Alg H)‖ :=
            mul_le_mul_of_nonneg_right hl_le (norm_nonneg _)
          dsimp only [ε] at hle; linarith
        exact (hδ₁_ball _ hln).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le))
      have hqW_j : ((q' (σ k))⁻¹) ^ (j k) ∈ T.W :=
        T.trap_pow (T.hW_inv _ hdata.1) hpow_bound (j k) (hj_le k)
      refine ⟨((q' (σ k))⁻¹) ^ (j k), T.hW_sub hqW_j, ?_⟩
      rw [map_pow, hinv_psi, ← expA_nsmul]
      congr 1; rw [Nat.cast_smul_eq_nsmul]
  -- Contradiction: YStar ∈ 𝔤 ∩ M = {0}, but ‖YStar‖ = ε > 0
  have hYStar_zero : YStar = 0 := by
    have hP0 : P YStar = 0 := hYStar_M
    have hP1 : P (⟨YStar, hYStar_𝔤⟩ : 𝔤) = ⟨YStar, hYStar_𝔤⟩ := hP ⟨YStar, hYStar_𝔤⟩
    have h0 : (⟨YStar, hYStar_𝔤⟩ : 𝔤) = 0 := hP1.symm.trans hP0
    exact congrArg Subtype.val h0
  rw [hYStar_zero, norm_zero] at hYStar_norm
  linarith

end Step5

/-! ### Step 6: Left-translated `ChartedSpace (Model d) Q`, `IsManifold`, and `LieGroup` -/

section Step6

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure BaseChartData (φ : G →* unitary (Alg H)) where
  d : ℕ
  rLog : ℝ
  ρ : ℝ
  P : Alg H →L[ℝ] OMA.S_mo_449751.Model d
  E : OMA.S_mo_449751.Model d →L[ℝ] Alg H
  baseChart : OpenPartialHomeomorph (G ⧸ φ.ker) (OMA.S_mo_449751.Model d)
  hrLog_pos : 0 < rLog
  hrLog_diff : ∀ u ∈ Metric.ball (1 : Alg H) rLog, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H)) u
  hρ_pos : 0 < ρ
  h1_src : (1 : G ⧸ φ.ker) ∈ baseChart.source
  htarget : baseChart.target = Metric.ball (0 : OMA.S_mo_449751.Model d) ρ
  htoFun : ∀ q, baseChart q = P (opLog (psi φ q))
  hpsi_src : ∀ q ∈ baseChart.source, psi φ q ∈ Metric.ball (1 : Alg H) rLog
  hpsi_symm : ∀ v ∈ Metric.ball (0 : OMA.S_mo_449751.Model d) ρ,
    psi φ (baseChart.symm v) = expA (E v)
  hsymm_zero : baseChart.symm 0 = 1

noncomputable def leftChart {φ : G →* unitary (Alg H)} (D : BaseChartData φ) (g : G ⧸ φ.ker) :
    OpenPartialHomeomorph (G ⧸ φ.ker) (OMA.S_mo_449751.Model D.d) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans D.baseChart

lemma leftChart_apply {φ : G →* unitary (Alg H)} (D : BaseChartData φ) (g q : G ⧸ φ.ker) :
    leftChart D g q = D.P (opLog (psi φ (g⁻¹ * q))) := by
  simp [leftChart, D.htoFun]

lemma leftChart_symm_apply {φ : G →* unitary (Alg H)} (D : BaseChartData φ) (g : G ⧸ φ.ker)
    (v : OMA.S_mo_449751.Model D.d) :
    (leftChart D g).symm v = g * D.baseChart.symm v := by
  simp [leftChart]
  show (g⁻¹)⁻¹ * D.baseChart.symm v = g * D.baseChart.symm v
  rw [inv_inv]

lemma leftChart_target {φ : G →* unitary (Alg H)} (D : BaseChartData φ) (g : G ⧸ φ.ker) :
    (leftChart D g).target = Metric.ball (0 : OMA.S_mo_449751.Model D.d) D.ρ := by
  simp [leftChart, D.htarget]

lemma leftChart_self {φ : G →* unitary (Alg H)} (D : BaseChartData φ) (g : G ⧸ φ.ker) :
    leftChart D g g = 0 := by
  rw [leftChart_apply, inv_mul_cancel, map_one, opLog_one, map_zero]

noncomputable abbrev chartedSpaceOfBase {φ : G →* unitary (Alg H)} (D : BaseChartData φ) :
    ChartedSpace (OMA.S_mo_449751.Model D.d) (G ⧸ φ.ker) where
  atlas := Set.range (leftChart D)
  chartAt := leftChart D
  mem_chart_source g := by
    show g ∈ (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.source ∧
      g⁻¹ * g ∈ D.baseChart.source
    exact ⟨trivial, by simpa using D.h1_src⟩
  chart_mem_atlas g := ⟨g, rfl⟩

lemma trans_smooth_of_base {φ : G →* unitary (Alg H)} (D : BaseChartData φ)
    (g₁ g₂ : G ⧸ φ.ker) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) ((leftChart D g₁).symm.trans (leftChart D g₂))
      ((leftChart D g₁).symm.trans (leftChart D g₂)).source := by
  intro v hv
  apply ContDiffAt.contDiffWithinAt
  let M := OMA.S_mo_449751.Model D.d
  let C : Alg H := psi φ (g₂⁻¹ * g₁)
  let F : M → M := fun w => D.P (opLog (C * expA (D.E w)))
  have hv_eq : ((leftChart D g₁).symm.trans (leftChart D g₂)) =ᶠ[𝓝 v] F := by
    filter_upwards [((leftChart D g₁).symm.trans (leftChart D g₂)).open_source.mem_nhds hv] with w hw
    have hwB : w ∈ Metric.ball (0 : M) D.ρ := by
      have h1 : w ∈ (leftChart D g₁).target := hw.1
      rwa [leftChart_target] at h1
    rw [OpenPartialHomeomorph.trans_apply, leftChart_symm_apply, leftChart_apply]
    dsimp only [F, C]
    rw [← mul_assoc, map_mul, D.hpsi_symm w hwB]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hv_eq
  have hvB : v ∈ Metric.ball (0 : M) D.ρ := by
    have h1 : v ∈ (leftChart D g₁).target := hv.1
    rwa [leftChart_target] at h1
  have hv_src2 : g₂⁻¹ * (g₁ * D.baseChart.symm v) ∈ D.baseChart.source := by
    have h1 : (leftChart D g₁).symm v ∈ (leftChart D g₂).source := hv.2
    rw [leftChart_symm_apply] at h1
    exact h1.2
  have hu_ball : C * expA (D.E v) ∈ Metric.ball (1 : Alg H) D.rLog := by
    have h1 := D.hpsi_src _ hv_src2
    rwa [← mul_assoc, map_mul, D.hpsi_symm v hvB] at h1
  have h_inner : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun w : M => C * expA (D.E w)) v := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun w : M => expA (D.E w)) v :=
      (contDiff_expA (H := H)).contDiffAt.comp v D.E.contDiff.contDiffAt
    exact (ContinuousLinearMap.mul ℝ (Alg H) C).contDiff.contDiffAt.comp v h1
  have h_log : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun w : M => opLog (C * expA (D.E w))) v :=
    (D.hrLog_diff _ hu_ball).comp v h_inner
  exact D.P.contDiff.contDiffAt.comp v h_log

lemma isManifold_of_base {φ : G →* unitary (Alg H)} (D : BaseChartData φ) :
    letI := chartedSpaceOfBase D
    IsManifold (𝓘(ℝ, OMA.S_mo_449751.Model D.d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) := by
  let _ := chartedSpaceOfBase D
  have : HasGroupoid (G ⧸ φ.ker)
      (contDiffGroupoid ((⊤ : ℕ∞) : ℕ∞ω) (𝓘(ℝ, OMA.S_mo_449751.Model D.d))) := by
    refine ⟨?_⟩
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using trans_smooth_of_base D g₁ g₂
    · simpa [contDiffPregroupoid] using trans_smooth_of_base D g₂ g₁
  exact ⟨⟩

lemma contMDiffMul_of_base {φ : G →* unitary (Alg H)} (D : BaseChartData φ) :
    letI := chartedSpaceOfBase D
    ContMDiffMul (𝓘(ℝ, OMA.S_mo_449751.Model D.d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) := by
  let _ := chartedSpaceOfBase D
  have : IsManifold (𝓘(ℝ, OMA.S_mo_449751.Model D.d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) :=
    isManifold_of_base D
  refine ⟨?_⟩
  intro ⟨g₁, g₂⟩
  let M := OMA.S_mo_449751.Model D.d
  rw [contMDiffAt_iff]
  refine ⟨continuous_mul.continuousAt, ?_⟩
  simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, extChartAt_prod]
  let C₁ : Alg H := psi φ g₂⁻¹
  let C₂ : Alg H := psi φ g₂
  let Fmul : M × M → M := fun p => D.P (opLog (C₁ * expA (D.E p.1) * C₂ * expA (D.E p.2)))
  have hpt : ((extChartAt (𝓘(ℝ, M)) g₁).prod (extChartAt (𝓘(ℝ, M)) g₂)) (g₁, g₂) =
      ((0 : M), (0 : M)) :=
    Prod.ext (leftChart_self D g₁) (leftChart_self D g₂)
  have hev_mul : (extChartAt (𝓘(ℝ, M)) (g₁ * g₂) ∘
      (fun p : (G ⧸ φ.ker) × (G ⧸ φ.ker) => p.1 * p.2) ∘
      ((extChartAt (𝓘(ℝ, M)) g₁).prod (extChartAt (𝓘(ℝ, M)) g₂)).symm)
      =ᶠ[𝓝 ((0 : M), (0 : M))] Fmul := by
    have hnbhd : (Metric.ball (0 : M) D.ρ) ×ˢ (Metric.ball (0 : M) D.ρ) ∈ 𝓝 ((0 : M), (0 : M)) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self D.hρ_pos, Metric.mem_ball_self D.hρ_pos⟩
    filter_upwards [hnbhd] with p ⟨hp1, hp2⟩
    simp only [Function.comp_apply, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
      extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq]
    change leftChart D (g₁ * g₂) ((leftChart D g₁).symm p.1 * (leftChart D g₂).symm p.2) = Fmul p
    rw [leftChart_apply, leftChart_symm_apply, leftChart_symm_apply]
    have hgrp : (g₁ * g₂)⁻¹ * (g₁ * D.baseChart.symm p.1 * (g₂ * D.baseChart.symm p.2)) =
        g₂⁻¹ * D.baseChart.symm p.1 * g₂ * D.baseChart.symm p.2 := by group
    dsimp only [Fmul, C₁, C₂]
    rw [hgrp, map_mul, map_mul, map_mul, D.hpsi_symm p.1 hp1, D.hpsi_symm p.2 hp2]
  rw [hpt]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_mul
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun p : M × M => expA (D.E p.1)) ((0 : M), (0 : M)) :=
    (contDiff_expA (H := H)).contDiffAt.comp ((0 : M), (0 : M))
      (D.E.comp (ContinuousLinearMap.fst ℝ M M)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun p : M × M => expA (D.E p.2)) ((0 : M), (0 : M)) :=
    (contDiff_expA (H := H)).contDiffAt.comp ((0 : M), (0 : M))
      (D.E.comp (ContinuousLinearMap.snd ℝ M M)).contDiff.contDiffAt
  have h_inner : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun p : M × M => C₁ * expA (D.E p.1) * C₂ * expA (D.E p.2)) ((0 : M), (0 : M)) :=
    (((ContinuousLinearMap.mul ℝ (Alg H) C₁).contDiff.contDiffAt.comp ((0 : M), (0 : M)) h1).mul
      contDiffAt_const).mul h2
  have hval1 : C₁ * expA (D.E (0 : M)) * C₂ * expA (D.E (0 : M)) = 1 := by
    dsimp only [C₁, C₂]
    simp [expA, NormedSpace.exp_zero, ← map_mul]
  have h_log : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun p : M × M => opLog (C₁ * expA (D.E p.1) * C₂ * expA (D.E p.2))) ((0 : M), (0 : M)) := by
    have hdiff1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H))
        (C₁ * expA (D.E (0 : M)) * C₂ * expA (D.E (0 : M))) := by
      rw [hval1]
      exact D.hrLog_diff 1 (Metric.mem_ball_self D.hrLog_pos)
    exact hdiff1.comp ((0 : M), (0 : M)) h_inner
  exact D.P.contDiff.contDiffAt.comp ((0 : M), (0 : M)) h_log

lemma lieGroup_of_base {φ : G →* unitary (Alg H)} (D : BaseChartData φ) :
    letI := chartedSpaceOfBase D
    LieGroup (𝓘(ℝ, OMA.S_mo_449751.Model D.d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) := by
  let _ := chartedSpaceOfBase D
  have : ContMDiffMul (𝓘(ℝ, OMA.S_mo_449751.Model D.d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) :=
    contMDiffMul_of_base D
  refine ⟨?_⟩
  intro g
  let M := OMA.S_mo_449751.Model D.d
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  let C₁ : Alg H := psi φ g
  let C₂ : Alg H := psi φ g⁻¹
  let Finv : M → M := fun v => D.P (opLog (C₁ * expA (-(D.E v)) * C₂))
  have hpt : extChartAt (𝓘(ℝ, M)) g g = (0 : M) := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    exact leftChart_self D g
  have hev_inv : (extChartAt (𝓘(ℝ, M)) g⁻¹ ∘ (fun q : G ⧸ φ.ker => q⁻¹) ∘
      (extChartAt (𝓘(ℝ, M)) g).symm)
      =ᶠ[𝓝 (0 : M)] Finv := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self D.hρ_pos)] with v hv
    simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq]
    change leftChart D g⁻¹ (((leftChart D g).symm v)⁻¹) = Finv v
    rw [leftChart_apply, leftChart_symm_apply]
    have hgrp : (g⁻¹)⁻¹ * (g * D.baseChart.symm v)⁻¹ = g * (D.baseChart.symm v)⁻¹ * g⁻¹ := by
      group
    have he_inv : psi φ ((D.baseChart.symm v)⁻¹) = expA (-(D.E v)) := by
      have h1 : psi φ ((D.baseChart.symm v)⁻¹) * psi φ (D.baseChart.symm v) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      calc psi φ ((D.baseChart.symm v)⁻¹)
          = psi φ ((D.baseChart.symm v)⁻¹) * (expA (D.E v) * expA (-(D.E v))) := by
              rw [expA_mul_neg_self, mul_one]
        _ = (psi φ ((D.baseChart.symm v)⁻¹) * psi φ (D.baseChart.symm v)) * expA (-(D.E v)) := by
              rw [← D.hpsi_symm v hv, mul_assoc]
        _ = expA (-(D.E v)) := by rw [h1, one_mul]
    dsimp only [Finv, C₁, C₂]
    rw [hgrp, map_mul, map_mul, he_inv]
  rw [hpt]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev_inv
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun v : M => expA (-(D.E v))) (0 : M) :=
    (contDiff_expA (H := H)).contDiffAt.comp (0 : M) (-D.E).contDiff.contDiffAt
  have h_inner : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun v : M => C₁ * expA (-(D.E v)) * C₂) (0 : M) :=
    ((ContinuousLinearMap.mul ℝ (Alg H) C₁).contDiff.contDiffAt.comp (0 : M) h1).mul
      contDiffAt_const
  have hval1 : C₁ * expA (-(D.E (0 : M))) * C₂ = 1 := by
    dsimp only [C₁, C₂]
    simp [expA, NormedSpace.exp_zero, ← map_mul]
  have h_log : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun v : M => opLog (C₁ * expA (-(D.E v)) * C₂)) (0 : M) := by
    have hdiff1 : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (opLog (H := H))
        (C₁ * expA (-(D.E (0 : M))) * C₂) := by
      rw [hval1]
      exact D.hrLog_diff 1 (Metric.mem_ball_self D.hrLog_pos)
    exact hdiff1.comp (0 : M) h_inner
  exact D.P.contDiff.contDiffAt.comp (0 : M) h_log

lemma exists_baseChartData [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    Nonempty (BaseChartData φ) := by
  have : T2Space (G ⧸ φ.ker) := t2Space_quotient φ hφ
  obtain ⟨T⟩ := exists_trapData φ hφ
  obtain ⟨P, hP⟩ := exists_proj_lieAlg φ hφ T
  obtain ⟨rLog, hrLog_pos, δ₁, hδ₁_pos, hrLog_sub, hrLog_diff, hδ₁_src, hδ₁_ball, hS_nhds⟩ :=
    exists_exp_lieAlg_mem_nhds_one φ hφ T P hP
  have : FiniteDimensional ℝ (lieAlg φ hφ T) := finiteDimensional_lieAlg φ hφ T
  let Q := G ⧸ φ.ker
  let 𝔤 := lieAlg φ hφ T
  let d : ℕ := Module.finrank ℝ 𝔤
  let M := OMA.S_mo_449751.Model d
  let L : 𝔤 ≃L[ℝ] M :=
    (Module.finBasis ℝ 𝔤).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hexp_𝔤 : ∀ X : 𝔤, ‖X‖ ≤ δ₁ → ∃ q ∈ T.W, psi φ q = expA (X : Alg H) := by
    intro X hX
    have hW := mem_lieAlg_trap T X.2 zero_le_one (fun s hs => by
      have hsn : ‖s • (X : Alg H)‖ ≤ δ₁ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : ‖(X : Alg H)‖ ≤ δ₁ := hX
        nlinarith [norm_nonneg (X : Alg H)]
      exact (hδ₁_ball _ hsn).trans_le (le_trans (min_le_left _ _) (half_le_self T.hrW_pos.le)))
      1 (by simp)
    rw [one_smul] at hW
    exact hW
  have hex_e : ∀ v : M, ∃ q ∈ T.W, ‖L.symm v‖ < δ₁ → psi φ q = expA (L.symm v : Alg H) := by
    intro v
    by_cases hv : ‖L.symm v‖ < δ₁
    · obtain ⟨q, hqW, hq_eq⟩ := hexp_𝔤 (L.symm v) hv.le
      exact ⟨q, hqW, fun _ => hq_eq⟩
    · exact ⟨1, T.hW_one, fun h => (hv h).elim⟩
  choose e heW he_eq using hex_e
  let S : Set Q := {q ∈ T.W | ∃ X : 𝔤, ‖X‖ < δ₁ ∧ psi φ q = expA (X : Alg H)}
  let U₀ : Set Q := interior S
  have hU₀_open : IsOpen U₀ := isOpen_interior
  have hU₀_sub : U₀ ⊆ S := interior_subset
  have hU₀_one : (1 : Q) ∈ U₀ := mem_interior_iff_mem_nhds.mpr hS_nhds
  have he_contOn : ContinuousOn e {v : M | ‖L.symm v‖ < δ₁} := by
    intro v hv
    have hev : ∀ᶠ w in 𝓝[ {w : M | ‖L.symm w‖ < δ₁} ] v, w ∈ {w : M | ‖L.symm w‖ < δ₁} :=
      eventually_nhdsWithin_of_forall fun _ hw => hw
    apply T.tendsto_of_psi_tendsto hφ
      (Eventually.of_forall fun w => T.hW_sub (heW w))
      (T.hW_sub (heW v))
    have hlim : Tendsto (fun w : M => expA (L.symm w : Alg H))
        (𝓝[ {w : M | ‖L.symm w‖ < δ₁} ] v) (𝓝 (expA (L.symm v : Alg H))) :=
      ((contDiff_expA (H := H)).continuous.comp
        (continuous_subtype_val.comp L.symm.continuous)).continuousWithinAt
    rw [he_eq v hv]
    exact hlim.congr' (hev.mono fun w hw => (he_eq w hw).symm)
  have h0_mem_dom : (0 : M) ∈ {v : M | ‖L.symm v‖ < δ₁} := by simp [hδ₁_pos]
  have he0 : e 0 = 1 := by
    apply psi_injective φ
    rw [he_eq 0 h0_mem_dom, map_zero, ZeroMemClass.coe_zero, expA, NormedSpace.exp_zero, map_one]
  have hopen_dom : IsOpen {v : M | ‖L.symm v‖ < δ₁} :=
    isOpen_lt (L.symm.continuous.norm) continuous_const
  have he_nhds : e ⁻¹' U₀ ∈ 𝓝 (0 : M) := by
    have h1 := (he_contOn 0 h0_mem_dom).continuousAt (hopen_dom.mem_nhds h0_mem_dom)
    exact h1.preimage_mem_nhds (hU₀_open.mem_nhds (by rwa [he0]))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (Filter.inter_mem he_nhds (hopen_dom.mem_nhds h0_mem_dom))
  let B₀ : Set M := Metric.ball (0 : M) ρ
  let f : Q → M := fun q => L (P (opLog (psi φ q)))
  let V₀ : Set Q := U₀ ∩ f ⁻¹' B₀
  have hpsi_U₀_ball : ∀ q ∈ U₀, psi φ q ∈ Metric.ball (1 : Alg H) rLog := by
    intro q hq
    obtain ⟨_, X, hX, hq_eq⟩ := hU₀_sub hq
    rw [hq_eq, Metric.mem_ball, dist_eq_norm]
    exact (hδ₁_ball (X : Alg H) hX.le).trans
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrLog_pos))
  have hf_contOn_U₀ : ContinuousOn f U₀ := by
    have h1 : ContinuousOn (fun q => opLog (psi φ q)) U₀ :=
      ((expHomeo H).continuousOn_symm.mono hrLog_sub).comp
        (psi_continuous φ hφ).continuousOn (fun q hq => hpsi_U₀_ball q hq)
    exact (L.continuous.comp P.continuous).comp_continuousOn h1
  have hV₀_open : IsOpen V₀ :=
    hf_contOn_U₀.isOpen_inter_preimage hU₀_open Metric.isOpen_ball
  have hV₀_one : (1 : Q) ∈ V₀ := by
    refine ⟨hU₀_one, ?_⟩
    show f 1 ∈ B₀
    simp [f, opLog_one, B₀, hρ_pos]
  let baseChart : OpenPartialHomeomorph Q M :=
    { toFun := f
      invFun := e
      source := V₀
      target := B₀
      map_source' := fun _ hq => hq.2
      map_target' := fun v hv => by
        refine ⟨(hρ_sub v hv).1, ?_⟩
        show f (e v) ∈ B₀
        have hv_lt : ‖L.symm v‖ < δ₁ := (hρ_sub v hv).2
        have hsrc : (L.symm v : Alg H) ∈ (expHomeo H).source :=
          hδ₁_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le)
        have hfe : f (e v) = v := by
          dsimp only [f]
          rw [he_eq v hv_lt, opLog_expA hsrc, hP, L.apply_symm_apply]
        rwa [hfe]
      left_inv' := fun q hq => by
        obtain ⟨_, X, hX, hq_eq⟩ := hU₀_sub hq.1
        have hsrc : (X : Alg H) ∈ (expHomeo H).source :=
          hδ₁_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hX.le)
        have hfq : f q = L X := by
          dsimp only [f]
          rw [hq_eq, opLog_expA hsrc, hP]
        have hv_lt : ‖L.symm (f q)‖ < δ₁ := (hρ_sub (f q) hq.2).2
        apply psi_injective φ
        rw [he_eq (f q) hv_lt, hfq, L.symm_apply_apply, hq_eq]
      right_inv' := fun v hv => by
        have hv_lt : ‖L.symm v‖ < δ₁ := (hρ_sub v hv).2
        have hsrc : (L.symm v : Alg H) ∈ (expHomeo H).source :=
          hδ₁_src (by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le)
        dsimp only [f]
        rw [he_eq v hv_lt, opLog_expA hsrc, hP, L.apply_symm_apply]
      open_source := hV₀_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := hf_contOn_U₀.mono inter_subset_left
      continuousOn_invFun := he_contOn.mono fun v hv => (hρ_sub v hv).2 }
  exact ⟨⟨d, rLog, ρ, L.toContinuousLinearMap.comp P,
    𝔤.subtypeL.comp L.symm.toContinuousLinearMap, baseChart,
    hrLog_pos, hrLog_diff, hρ_pos, hV₀_one, rfl, fun _ => rfl,
    fun q hq => hpsi_U₀_ball q hq.1,
    fun v hv => he_eq v (hρ_sub v hv).2, he0⟩⟩

lemma exists_lieGroup_structure [LocallyCompactSpace G]
    (φ : G →* unitary (Alg H)) (hφ : Continuous φ) :
    ∃ (d : ℕ) (atlas : ChartedSpace (OMA.S_mo_449751.Model d) (G ⧸ φ.ker)),
      letI := atlas
      LieGroup (𝓘(ℝ, OMA.S_mo_449751.Model d)) ((⊤ : ℕ∞) : ℕ∞ω) (G ⧸ φ.ker) := by
  obtain ⟨D⟩ := exists_baseChartData φ hφ
  exact ⟨D.d, chartedSpaceOfBase D, lieGroup_of_base D⟩

end Step6

end OMA.Mo449751

theorem OMA.solution : type_of% @OMA.S_mo_449751.main := by
  intro G H _ _ _ _ _ _ _ _ φ hφ
  exact ⟨OMA.Mo449751.t2Space_quotient φ hφ, OMA.Mo449751.exists_lieGroup_structure φ hφ⟩

