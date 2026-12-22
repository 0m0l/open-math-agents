/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mjkang-estrella (upstream commit 8d4b46b2bf41d619423a3c18580cf9e3710c4162).
Proof from @evnsnclr (PR #185138, commit 9c78156b9a30a5eb6237340bdeffe2e39c19497c).
Source: https://github.com/evnsnclr/open-math-agents/blob/9c78156b9a30a5eb6237340bdeffe2e39c19497c/proofs/mo-346830.lean
Changes: tracked polynomial coefficients and retained a common holomorphic generator level.
-/

import OMAStatements.S_mo_346830

/-
Crux. For every positive integer N, there is a finite family of matrices γᵢ in
SL(2, ℤ) representing the right cosets of Γ₀(N) in SL(2, ℤ) such that for
every integer w and every holomorphic modular form F of level Γ₀(N) and
weight w, F / Δ is holomorphic at all cusps if and only if for every i and
every integer n with 0 ≤ n < N, the n-th Taylor coefficient at zero of
cuspFunction N (F ∣[w] γᵢ) is zero. Here Δ is the level-one discriminant.
-/

open OMA.S_mo_346830 UpperHalfPlane ModularForm Filter Function
open CongruenceSubgroup
open scoped BigOperators MatrixGroups Manifold ModularForm Topology

namespace OMA.Mo346830

noncomputable section

def IsWeaklyHolomorphic (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → f ∣[k] γ = f) ∧
  MDiff f ∧
  ∀ γ : SL(2, ℤ), MeromorphicAt (cuspFunction (N : ℝ) (f ∣[k] γ)) 0


private lemma qParam_pow_width {N : ℕ} (hN : 0 < N) (z : ℂ) :
    Periodic.qParam (N : ℝ) z ^ N = Periodic.qParam 1 z := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  push_cast
  field_simp

private lemma cusp_eval {h : ℝ} (hh : 0 < h) {q : ℂ} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (f : ℍ → ℂ) :
    cuspFunction h f q =
      f ⟨Periodic.invQParam h q, Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq₀⟩ := by
  simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero h _ hq₀,
    ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq₀)]

private lemma cusp_width_pow {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) (1 : ℝ)) :
    cuspFunction (N : ℝ) f =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ cuspFunction 1 f (q ^ N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with q hq' hq₀
  have hq : ‖q‖ < 1 := by simpa [Metric.mem_ball] using hq'
  have hne : q ≠ 0 := hq₀
  rw [cusp_eval hNr hq hne]
  let z : ℍ := ⟨Periodic.invQParam (N : ℝ) q,
    Periodic.im_invQParam_pos_of_norm_lt_one hNr hq hne⟩
  change f z = cuspFunction 1 f (q ^ N)
  have hz : Periodic.qParam (N : ℝ) z = q := Periodic.qParam_right_inv hNr.ne' hne
  rw [← hz, qParam_pow_width hN, eq_cuspFunction z one_ne_zero hper]

private lemma cusp_pullback_tendsto {h : ℝ} (hh : 0 < h) :
    Tendsto (fun z : ℍ ↦ Periodic.qParam h z) atImInfty (𝓝[≠] (0 : ℂ)) :=
  (Periodic.qParam_tendsto hh).comp tendsto_coe_atImInfty

private lemma cusp_order_bound {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) h) (hm : MeromorphicAt (cuspFunction h f) 0)
    (ho : 0 ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    IsBoundedAtImInfty f := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho
  have ht : Tendsto f atImInfty (𝓝 c) := by
    simpa only [Function.comp_def, eq_cuspFunction _ hh.ne' hper] using
      hc.comp (cusp_pullback_tendsto hh)
  exact ht.isBigO_one (F := ℝ)

private lemma per_slash {N : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[k] γ = f) (γ : SL(2, ℤ)) :
    Periodic ((f ∣[k] γ) ∘ ofComplex) (N : ℝ) := by
  let H : SlashInvariantForm (Gamma N : Subgroup (GL (Fin 2) ℝ)) k :=
    { toFun := f ∣[k] γ
      slash_action_eq' := by
        intro g hg
        obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
        change (f ∣[k] γ) ∣[k] a = f ∣[k] γ
        rw [← SlashAction.slash_mul]
        have hconj : γ * a * γ⁻¹ ∈ Gamma N :=
          (Gamma_normal (N := N)).conj_mem a ha γ
        have hg0 : γ * a * γ⁻¹ ∈ Gamma0 N :=
          Gamma0_mem.mpr (Gamma_mem.mp hconj).2.2.1
        have hre := congrArg (fun F : ℍ → ℂ ↦ F ∣[k] γ) (hf _ hg0)
        simpa [← SlashAction.slash_mul] using hre }
  exact SlashInvariantFormClass.periodic_comp_ofComplex H (by
    rw [strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _)

private lemma analytic_delta_one : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma delta_order_width {N : ℕ} (hN : 0 < N) :
    meromorphicOrderAt (cuspFunction (N : ℝ) ModularForm.discriminant) 0 =
      ((N : ℤ) : WithTop ℤ) := by
  have hper : Periodic (ModularForm.discriminant ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL
  have hz : cuspFunction 1 ModularForm.discriminant 0 = 0 := by
    apply Periodic.cuspFunction_zero_of_zero_at_inf one_pos
    exact Tendsto.comp discriminant_isZeroAtImInfty tendsto_comap_im_ofComplex
  have hd : deriv (cuspFunction 1 ModularForm.discriminant) 0 = 1 := by
    simpa [qExpansion_coeff] using discriminant_qExpansion_coeff_one
  have ho : analyticOrderAt (cuspFunction 1 ModularForm.discriminant) 0 = 1 :=
    analytic_delta_one.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (hd ▸ one_ne_zero)
  have hp : AnalyticAt ℂ (fun q : ℂ ↦ q ^ N) 0 := by fun_prop
  have hpow : (0 : ℂ) ^ N = 0 := zero_pow hN.ne'
  have hcomp : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) ((0 : ℂ) ^ N) :=
    hpow.symm ▸ analytic_delta_one
  have hc : AnalyticAt ℂ
      (cuspFunction 1 ModularForm.discriminant ∘ (fun q : ℂ ↦ q ^ N)) 0 :=
    AnalyticAt.comp (f := fun q : ℂ ↦ q ^ N) hcomp hp
  rw [meromorphicOrderAt_congr (cusp_width_pow hN hper)]
  change meromorphicOrderAt
    (cuspFunction 1 ModularForm.discriminant ∘ (fun q : ℂ ↦ q ^ N)) 0 = _
  rw [hc.meromorphicOrderAt_eq]
  have hoc := AnalyticAt.analyticOrderAt_comp (g := fun q : ℂ ↦ q ^ N) hcomp hp
  rw [hoc]
  simp [hpow, ho, analyticOrderAt_pow (analyticAt_id : AnalyticAt ℂ id (0 : ℂ)),
    show (fun q : ℂ ↦ q ^ N) = id ^ N from rfl]

private lemma cusp_binary {h : ℝ} (hh : 0 < h) (op : ℂ → ℂ → ℂ) (f g : ℍ → ℂ) :
    cuspFunction h (fun z ↦ op (f z) (g z)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q ↦ op (cuspFunction h f q) (cuspFunction h g q) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with q hq' hq₀
  have hq : ‖q‖ < 1 := by simpa [Metric.mem_ball] using hq'
  simp only [cusp_eval hh hq hq₀]

private lemma cusp_unary {h : ℝ} (hh : 0 < h) (op : ℂ → ℂ) (f : ℍ → ℂ) :
    cuspFunction h (fun z ↦ op (f z)) =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ op (cuspFunction h f q) := by
  simpa using cusp_binary hh (fun a _ ↦ op a) f f

private lemma delta_invariant (γ : SL(2, ℤ)) :
    (ModularForm.discriminant ∣[(12 : ℤ)] γ) = ModularForm.discriminant := by
  exact SlashInvariantForm.slash_action_generators_SL2Z
    discriminant_S_invariant discriminant_T_invariant γ

private lemma delta_analytic {N : ℕ} (hN : 0 < N) :
    AnalyticAt ℂ (cuspFunction (N : ℝ) ModularForm.discriminant) 0 := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
    one_mem_strictPeriods_SL
  exact analyticAt_cuspFunction_zero (by exact_mod_cast hN)
    (by simpa using hper.nsmul N) (ModularFormClass.holo CuspForm.discriminant)
    (ModularFormClass.bdd_at_infty CuspForm.discriminant)

private lemma coefficient_vanish_iff {h : ℝ} {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (n : ℕ) :
    (∀ i : Fin n, (qExpansion h f).coeff i = 0) ↔
      ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 := by
  have hjet : (∀ i : Fin n, (qExpansion h f).coeff i = 0) ↔
      (n : ℕ∞) ≤ analyticOrderAt (cuspFunction h f) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
    simp only [qExpansion_coeff, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
      Nat.factorial_ne_zero, false_or]
    exact ⟨fun H i hi ↦ H ⟨i, hi⟩, fun H i ↦ H i i.isLt⟩
  rw [hjet, hf.meromorphicOrderAt_eq]
  cases analyticOrderAt (cuspFunction h f) 0 with
  | top => simp
  | coe a =>
    rw [show (↑a : ℕ∞) = (a : ℕ∞) from rfl, ENat.map_natCast]
    norm_cast

private lemma nonneg_sub_int_iff (a : WithTop ℤ) (b : ℤ) :
    0 ≤ a - (b : WithTop ℤ) ↔ (b : WithTop ℤ) ≤ a := by
  cases a with
  | top => simp
  | coe a =>
    change (0 : WithTop ℤ) ≤ ((a - b : ℤ) : WithTop ℤ) ↔ _
    norm_cast
    omega

private lemma local_div_delta_iff_jet {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) (N : ℝ)) (hb : IsBoundedAtImInfty f)
    (hdivper : Periodic ((f / ModularForm.discriminant) ∘ ofComplex) (N : ℝ)) :
    IsBoundedAtImInfty (f / ModularForm.discriminant) ↔
      ∀ i : Fin N, (qExpansion (N : ℝ) f).coeff i = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := analyticAt_cuspFunction_zero hNr hper hf hb
  have hd := delta_analytic hN
  have heq : cuspFunction (N : ℝ) (f / ModularForm.discriminant) =ᶠ[𝓝[≠] (0 : ℂ)]
      cuspFunction (N : ℝ) f / cuspFunction (N : ℝ) ModularForm.discriminant :=
    cusp_binary hNr (· / ·) f ModularForm.discriminant
  have hm := (ha.meromorphicAt.div hd.meromorphicAt).congr heq.symm
  have hθ : MDiff (f / ModularForm.discriminant) :=
    hf.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero
  rw [coefficient_vanish_iff ha]
  have hord : meromorphicOrderAt (cuspFunction (N : ℝ) (f / ModularForm.discriminant)) 0 =
      meromorphicOrderAt (cuspFunction (N : ℝ) f) 0 - ((N : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_div ha.meromorphicAt hd.meromorphicAt,
      delta_order_width hN]
  constructor
  · intro H
    have ho := (analyticAt_cuspFunction_zero hNr hdivper hθ H).meromorphicOrderAt_nonneg
    rw [hord] at ho
    exact (nonneg_sub_int_iff _ _).mp ho
  · intro H
    apply cusp_order_bound hNr hdivper hm
    rw [hord]
    exact (nonneg_sub_int_iff _ _).mpr H

private abbrev Cosets (N : ℕ) := SL(2, ℤ) ⧸ Gamma0 N

private def cuspRep {N : ℕ} (x : Cosets N) : SL(2, ℤ) :=
  x.out⁻¹

private lemma slash_eq_cuspRep {N : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[k] γ = f) (γ : SL(2, ℤ)) :
    ∃ x : Cosets N, f ∣[k] γ = f ∣[k] cuspRep x := by
  let x : Cosets N := QuotientGroup.mk γ⁻¹
  have hx : γ * x.out ∈ Gamma0 N := by
    simpa only [inv_inv] using
      (QuotientGroup.eq.mp x.out_eq'.symm : (γ⁻¹)⁻¹ * x.out ∈ Gamma0 N)
  refine ⟨x, ?_⟩
  simpa [cuspRep, ← SlashAction.slash_mul, mul_assoc] using
    congrArg (fun F : ℍ → ℂ ↦ F ∣[k] cuspRep x) (hf _ hx)

private abbrev Hol (N : ℕ) (k : ℤ) :=
  ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k

private lemma hol_invariant {N : ℕ} {k : ℤ} (F : Hol N k) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 N) : (F : ℍ → ℂ) ∣[k] γ = F :=
  F.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ)

private def hol_of_bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ℍ → ℂ)
    (hs : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[k] γ = f)
    (hh : MDiff f)
    (hb : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)) : Hol N k where
  toFun := f
  slash_action_eq' := by
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
    exact hs g hg
  holo' := hh
  bdd_at_cusps' {c} hc := by
    have h1 : IsCusp c 𝒮ℒ := by
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z h1).mpr fun g _ ↦ hb g

private lemma hol_analytic_slash {N : ℕ} [NeZero N] {k : ℤ} (F : Hol N k)
    (γ : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (N : ℝ) ((F : ℍ → ℂ) ∣[k] γ)) 0 :=
  analyticAt_cuspFunction_zero (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    (per_slash (hol_invariant F) γ) (F.holo'.slash k (γ : GL (Fin 2) ℝ))
    (ModularFormClass.bdd_at_infty_slash F γ)

private def cuspJet {N : ℕ} [NeZero N] (k : ℤ) :
    Hol N k →ₗ[ℂ] (Cosets N → Fin N → ℂ) where
  toFun F x i := (qExpansion (N : ℝ) ((F : ℍ → ℂ) ∣[k] cuspRep x)).coeff i
  map_add' F G := by
    funext x i
    simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply,
      qExpansion_add (hol_analytic_slash F (cuspRep x)) (hol_analytic_slash G (cuspRep x)),
      map_add]
  map_smul' c F := by
    funext x i
    simp only [FunLike.coe_smul, SL_smul_slash, Pi.smul_apply,
      qExpansion_smul (hol_analytic_slash F (cuspRep x)), RingHom.id_apply,
      PowerSeries.coeff_smul]

private lemma div_delta_jet {N : ℕ} [NeZero N] {k : ℤ} (F : Hol N k) :
    cuspJet k F = 0 ↔
      ∃ G : Hol N (k - 12), (G : ℍ → ℂ) = (F : ℍ → ℂ) / ModularForm.discriminant := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let f : ℍ → ℂ := F
  let g := f / ModularForm.discriminant
  have hslash (γ : SL(2, ℤ)) : g ∣[k - 12] γ = (f ∣[k] γ) / ModularForm.discriminant := by
    simp only [g, div_slash_SL2, delta_invariant]
  have hs (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : g ∣[k - 12] γ = g := by
    rw [hslash, hol_invariant F γ hγ]
  have hc (γ : SL(2, ℤ)) :
      IsBoundedAtImInfty (g ∣[k - 12] γ) ↔
      ∀ i : Fin N, (qExpansion (N : ℝ) (f ∣[k] γ)).coeff i = 0 := by
    rw [hslash]
    apply local_div_delta_iff_jet hN (F.holo'.slash k (γ : GL (Fin 2) ℝ))
      (per_slash (hol_invariant F) γ) (ModularFormClass.bdd_at_infty_slash F γ)
    change Periodic (((f ∣[k] γ) / ModularForm.discriminant) ∘ ofComplex) _
    rw [← hslash]
    exact per_slash hs γ
  constructor
  · intro hj
    refine ⟨hol_of_bounded g hs
      (F.holo'.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero) ?_, rfl⟩
    intro γ
    obtain ⟨x, hx⟩ := slash_eq_cuspRep hs γ
    rw [hx]
    exact (hc (cuspRep x)).mpr fun i ↦ congr_fun (congr_fun hj x) i
  · rintro ⟨G, hG⟩
    funext x i
    have hb := ModularFormClass.bdd_at_infty_slash G (cuspRep x)
    change IsBoundedAtImInfty ((G : ℍ → ℂ) ∣[k - 12] cuspRep x) at hb
    rw [hG] at hb
    exact (hc (cuspRep x)).mp hb i

private lemma weak_of_hol {N : ℕ} [NeZero N] {k : ℤ} (F : Hol N k) :
    IsWeaklyHolomorphic N k F :=
  ⟨hol_invariant F, F.holo', fun γ ↦ (hol_analytic_slash F γ).meromorphicAt⟩

private lemma weak_add {N : ℕ} (hN : 0 < N) {k : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeaklyHolomorphic N k f) (hg : IsWeaklyHolomorphic N k g) :
    IsWeaklyHolomorphic N k (f + g) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun γ hγ ↦ by rw [SlashAction.add_slash, hf.1 γ hγ, hg.1 γ hγ],
    hf.2.1.add hg.2.1, fun γ ↦ ?_⟩
  rw [SlashAction.add_slash]
  exact ((hf.2.2 γ).add (hg.2.2 γ)).congr
    (cusp_binary hNr (· + ·) (f ∣[k] γ) (g ∣[k] γ)).symm

private lemma weak_mul {N : ℕ} (hN : 0 < N) {k l : ℤ} {f g : ℍ → ℂ}
    (hf : IsWeaklyHolomorphic N k f) (hg : IsWeaklyHolomorphic N l g) :
    IsWeaklyHolomorphic N (k + l) (f * g) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun γ hγ ↦ by rw [mul_slash_SL2, hf.1 γ hγ, hg.1 γ hγ],
    hf.2.1.mul hg.2.1, fun γ ↦ ?_⟩
  rw [mul_slash_SL2]
  exact ((hf.2.2 γ).mul (hg.2.2 γ)).congr
    (cusp_binary hNr (· * ·) (f ∣[k] γ) (g ∣[l] γ)).symm

private lemma weak_const {N : ℕ} [NeZero N] (c : ℂ) :
    IsWeaklyHolomorphic N 0 (Function.const ℍ c) :=
  weak_of_hol (ModularForm.const c : Hol N 0)

private lemma delta_zpow_slash (m : ℤ) (γ : SL(2, ℤ)) :
    ((ModularForm.discriminant ^ m) ∣[m * 12] γ) = ModularForm.discriminant ^ m := by
  funext z
  have hz := congr_fun (delta_invariant γ) z
  simp only [SL_slash_apply] at hz
  calc
    _ = ModularForm.discriminant (γ • z) ^ m *
          (denom γ z ^ (-(12 : ℤ))) ^ m := by
      rw [SL_slash_apply]
      change ModularForm.discriminant (γ • z) ^ m * _ = _
      rw [← zpow_mul]
      congr 2
      ring
    _ = _ := by rw [← mul_zpow, hz]; rfl

private lemma weak_delta_zpow {N : ℕ} (hN : 0 < N) (m : ℤ) :
    IsWeaklyHolomorphic N (m * 12) (ModularForm.discriminant ^ m) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : MDiff ModularForm.discriminant := ModularFormClass.holo CuspForm.discriminant
  refine ⟨fun γ _ ↦ delta_zpow_slash m γ, ?_, fun γ ↦ ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff] at hd ⊢
    intro z hz
    have hdz := hd z hz
    have hz' := discriminant_ne_zero (ofComplex z)
    exact hdz.zpow (m := m) (Or.inl hz')
  · rw [delta_zpow_slash]
    exact ((delta_analytic hN).meromorphicAt.zpow m).congr
      (cusp_unary hNr (· ^ m) ModularForm.discriminant).symm

private lemma order_eventually_nonneg {N : ℕ} (hN : 0 < N) (a : WithTop ℤ) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ a + (((m : ℤ) * N : ℤ) : WithTop ℤ) := by
  cases a with
  | top => simp
  | coe a =>
    filter_upwards [eventually_ge_atTop (-a).toNat] with m hm
    have hm' : -a ≤ (m : ℤ) := by omega
    have hmul : (m : ℤ) ≤ (m : ℤ) * N := by
      exact_mod_cast Nat.le_mul_of_pos_right m hN
    change (0 : WithTop ℤ) ≤ ((a + (m : ℤ) * N : ℤ) : WithTop ℤ)
    exact_mod_cast (by omega : 0 ≤ a + (m : ℤ) * N)

private lemma clear_poles {N : ℕ} [NeZero N] {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeaklyHolomorphic N k f) :
    ∀ᶠ m : ℕ in atTop, ∃ F : Hol N (k + (m : ℤ) * 12),
      (F : ℍ → ℂ) = f * ModularForm.discriminant ^ m := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let C := cuspFunction (N : ℝ)
  have hEventually : ∀ᶠ m : ℕ in atTop, ∀ x : Cosets N,
      0 ≤ meromorphicOrderAt (C (f ∣[k] cuspRep x)) 0 +
        (((m : ℤ) * N : ℤ) : WithTop ℤ) :=
    eventually_all.mpr fun x ↦ order_eventually_nonneg hN _
  filter_upwards [hEventually] with m hm
  have hF : IsWeaklyHolomorphic N (k + (m : ℤ) * 12)
      (f * ModularForm.discriminant ^ m) := by
    simpa only [zpow_natCast] using weak_mul hN hf (weak_delta_zpow hN (m : ℤ))
  refine ⟨hol_of_bounded _ hF.1 hF.2.1 ?_, rfl⟩
  intro γ
  obtain ⟨x, hx⟩ := slash_eq_cuspRep hF.1 γ
  rw [hx]
  apply cusp_order_bound hNr (per_slash hF.1 (cuspRep x)) (hF.2.2 (cuspRep x))
  have hslash : (ModularForm.discriminant ^ m) ∣[(m : ℤ) * 12] cuspRep x =
      ModularForm.discriminant ^ m := by
    simpa only [zpow_natCast] using delta_zpow_slash (m : ℤ) (cuspRep x)
  change 0 ≤ meromorphicOrderAt (C
    ((f * ModularForm.discriminant ^ m) ∣[k + (m : ℤ) * 12] cuspRep x)) 0
  rw [mul_slash_SL2, hslash]
  let fs := f ∣[k] cuspRep x
  let d := ModularForm.discriminant
  have hpow : cuspFunction (N : ℝ) (d ^ m) =ᶠ[𝓝[≠] (0 : ℂ)]
      cuspFunction (N : ℝ) d ^ m := cusp_unary hNr (· ^ m) d
  have hmul : cuspFunction (N : ℝ) (fs * d ^ m) =ᶠ[𝓝[≠] (0 : ℂ)]
      cuspFunction (N : ℝ) fs * cuspFunction (N : ℝ) (d ^ m) :=
    cusp_binary hNr (· * ·) fs (d ^ m)
  have hp := ((delta_analytic hN).meromorphicAt.pow m).congr hpow.symm
  change 0 ≤ meromorphicOrderAt (cuspFunction (N : ℝ) (fs * d ^ m)) 0
  rw [meromorphicOrderAt_congr hmul, meromorphicOrderAt_mul (hf.2.2 (cuspRep x)) hp,
    meromorphicOrderAt_congr hpow, meromorphicOrderAt_pow (delta_analytic hN).meromorphicAt,
    delta_order_width hN]
  exact_mod_cast hm x

private lemma full_invariant {k : ℤ} (P : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    (P : ℍ → ℂ) ∣[k] γ = P :=
  P.slash_action_eq' _ ⟨γ, rfl⟩

private def full_at_level {N : ℕ} [NeZero N] {k : ℤ} (P : ModularForm 𝒮ℒ k) :
    Hol N k :=
  hol_of_bounded P (fun γ _ ↦ full_invariant P γ) P.holo'
    (fun γ ↦ ModularFormClass.bdd_at_infty_slash P γ)

private def e12 : ModularForm 𝒮ℒ 12 :=
  (E₄.pow 3).mcast (by norm_num)

private lemma e12_cusp_one : cuspFunction 1 (e12 : ℍ → ℂ) 0 = 1 := by
  have hcoeff : (qExpansion 1 (E₄ : ℍ → ℂ)).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) (by decide)
  have he : qExpansion 1 (e12 : ℍ → ℂ) = (qExpansion 1 (E₄ : ℍ → ℂ)) ^ 3 :=
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ 3
  have hc : (qExpansion 1 (e12 : ℍ → ℂ)).coeff 0 = 1 := by
    rw [he, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hcoeff, one_pow]
  simpa [qExpansion_coeff] using hc

private lemma e12_factor {N : ℕ} (hN : 0 < N) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧
      cuspFunction (N : ℝ) (e12 : ℍ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun q ↦ 1 + q ^ N * U q := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero e12 one_pos one_mem_strictPeriods_SL
  let C := cuspFunction 1 (e12 : ℍ → ℂ)
  obtain ⟨U, hUa, hU⟩ := ha.exists_eventuallyEq_sum_add_pow_mul 1
  have hU' : C =ᶠ[𝓝 (0 : ℂ)] fun q ↦ 1 + q * U q := by
    change ∀ᶠ q : ℂ in 𝓝 0, C q = 1 + q * U q
    simpa [C, e12_cusp_one, smul_eq_mul] using hU
  have hp : AnalyticAt ℂ (fun q : ℂ ↦ q ^ N) 0 := by fun_prop
  have hpow : (0 : ℂ) ^ N = 0 := zero_pow hN.ne'
  have hU0 : AnalyticAt ℂ U ((0 : ℂ) ^ N) := hpow.symm ▸ hUa
  have hT : Tendsto (fun q : ℂ ↦ q ^ N) (𝓝 0) (𝓝 0) := by
    have ht := hp.continuousAt
    change Tendsto (fun q : ℂ ↦ q ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) at ht
    rwa [hpow] at ht
  refine ⟨U ∘ (fun q : ℂ ↦ q ^ N), hU0.comp (f := fun q : ℂ ↦ q ^ N) hp, ?_⟩
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex e12 one_mem_strictPeriods_SL
  exact (cusp_width_pow hN hper).trans
    ((hU'.comp_tendsto hT).filter_mono nhdsWithin_le_nhds)

private lemma e12_preserves_jet {N : ℕ} [NeZero N] {k : ℤ} (F : Hol N k) :
    cuspJet (k + 12) (F.mul (full_at_level e12)) = cuspJet k F := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨U, hU, hEe⟩ := e12_factor hN
  funext x i
  let f := (F : ℍ → ℂ) ∣[k] cuspRep x
  let C := cuspFunction (N : ℝ)
  let e : ℍ → ℂ := e12
  have heq : ((F.mul (full_at_level e12) : Hol N (k + 12)) : ℍ → ℂ)
      ∣[k + 12] cuspRep x = f * e := by
    change ((F : ℍ → ℂ) * e) ∣[k + 12] cuspRep x = _
    rw [mul_slash_SL2, full_invariant e12]
  have hFa : AnalyticAt ℂ (C f) 0 := hol_analytic_slash F (cuspRep x)
  have hGa := hol_analytic_slash (F.mul (full_at_level e12)) (cuspRep x)
  rw [heq] at hGa
  have hGa' : AnalyticAt ℂ (C (f * e)) 0 := hGa
  have hDiff : AnalyticAt ℂ (fun q ↦ C (f * e) q - C f q) 0 := hGa'.fun_sub hFa
  have hU' : AnalyticAt ℂ (fun q ↦ C f q * U q) 0 := hFa.fun_mul hU
  have hp : AnalyticAt ℂ (fun q : ℂ ↦ q ^ N * (C f q * U q)) 0 :=
    (analyticAt_id.pow N).fun_mul hU'
  have hEq : (fun q ↦ C (f * e) q - C f q) =ᶠ[𝓝 (0 : ℂ)]
      fun q ↦ q ^ N * (C f q * U q) := by
    apply (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hDiff.continuousAt hp.continuousAt).mp
    filter_upwards [cusp_binary hNr (· * ·) f e, hEe] with q hq hEq
    rw [show C (f * e) q = C f q * C e q from hq, show C e q = _ from hEq]
    ring
  have hOrder : (N : ℕ∞) ≤ analyticOrderAt (fun q ↦ C (f * e) q - C f q) 0 := by
    apply (natCast_le_analyticOrderAt hDiff).mpr
    refine ⟨_, hU', ?_⟩
    change ∀ᶠ q : ℂ in 𝓝 0, C (f * e) q - C f q = q ^ N * (C f q * U q) at hEq
    simpa only [sub_zero, smul_eq_mul] using hEq
  have hDer := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hDiff).mp hOrder i i.isLt
  rw [iteratedDeriv_fun_sub hGa'.contDiffAt hFa.contDiffAt, sub_eq_zero] at hDer
  change (qExpansion (N : ℝ) (((F.mul (full_at_level e12) : Hol N (k + 12)) : ℍ → ℂ)
    ∣[k + 12] cuspRep x)).coeff i = (qExpansion (N : ℝ) f).coeff i
  rw [heq, qExpansion_coeff, qExpansion_coeff]
  exact congrArg ((↑(i : ℕ).factorial : ℂ)⁻¹ * ·) hDer

private abbrev weightAt (w : ℤ) (m : ℕ) : ℤ := w + (m : ℤ) * 12

private lemma weightAt_succ (w : ℤ) (m : ℕ) : weightAt w m + 12 = weightAt w (m + 1) := by
  simp only [weightAt, Nat.cast_add, Nat.cast_one]
  ring

private def mul_by {N : ℕ} {a b : ℤ} (P : Hol N 12) (h : a + 12 = b) :
    Hol N a →ₗ[ℂ] Hol N b where
  toFun F := (F.mul P).mcast h
  map_add' F G := by
    ext z
    change (F z + G z) * P z = F z * P z + G z * P z
    exact add_mul _ _ _
  map_smul' c F := by
    ext z
    change (c * F z) * P z = c * (F z * P z)
    exact mul_assoc _ _ _

private lemma jet_mcast {N : ℕ} [NeZero N] {a b : ℤ} (h : a = b) (F : Hol N a) :
    cuspJet b (F.mcast h) = cuspJet a F := by
  subst b
  rfl

private def deltaAt {N : ℕ} [NeZero N] : Hol N 12 :=
  full_at_level (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private lemma jet_ker_succ {N : ℕ} [NeZero N] (w : ℤ) (m : ℕ) :
    LinearMap.ker (cuspJet (N := N) (weightAt w (m + 1))) =
      LinearMap.range (mul_by (deltaAt (N := N)) (weightAt_succ w m)) := by
  have he : weightAt w (m + 1) - 12 = weightAt w m := by
    rw [← weightAt_succ, add_sub_cancel_right]
  ext F
  rw [LinearMap.mem_ker, LinearMap.mem_range, div_delta_jet]
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G.mcast he, ?_⟩
    ext z
    change G z * ModularForm.discriminant z = F z
    have hz := congr_fun hG z
    change G z = F z / ModularForm.discriminant z at hz
    rw [hz, div_mul_cancel₀ _ (discriminant_ne_zero z)]
  · rintro ⟨G, rfl⟩
    refine ⟨G.mcast he.symm, ?_⟩
    funext z
    change G z = (G z * ModularForm.discriminant z) / ModularForm.discriminant z
    rw [mul_div_cancel_right₀ _ (discriminant_ne_zero z)]

private lemma finite_hol_at {N : ℕ} [NeZero N] {w : ℤ} (hw : w < 0) (m : ℕ) :
    FiniteDimensional ℂ (Hol N (weightAt w m)) := by
  induction m with
  | zero =>
    have hw' : weightAt w 0 < 0 := by simpa [weightAt] using hw
    let : Subsingleton (Hol N (weightAt w 0)) :=
      ⟨fun F G ↦ (ModularForm.isZero_of_neg_weight hw' F).trans
        (ModularForm.isZero_of_neg_weight hw' G).symm⟩
    infer_instance
  | succ m ih =>
    let : FiniteDimensional ℂ (Hol N (weightAt w m)) := ih
    let J := cuspJet (N := N) (weightAt w (m + 1))
    let : FiniteDimensional ℂ J.ker := by
      dsimp [J]
      rw [jet_ker_succ]
      infer_instance
    have h : FiniteDimensional ℂ ((⊤ : Submodule ℂ (Cosets N → Fin N → ℂ)).comap J) :=
      inferInstance
    rw [Submodule.comap_top] at h
    let : FiniteDimensional ℂ (⊤ : Submodule ℂ (Hol N (weightAt w (m + 1)))) := h
    exact Module.Finite.equiv Submodule.topEquiv

private def jetRanges {N : ℕ} [NeZero N] (w : ℤ) :
    ℕ →o Submodule ℂ (Cosets N → Fin N → ℂ) where
  toFun m := LinearMap.range (cuspJet (weightAt w m))
  monotone' := by
    apply monotone_nat_of_le_succ
    intro m y hy
    obtain ⟨F, rfl⟩ := LinearMap.mem_range.mp hy
    refine LinearMap.mem_range.mpr ⟨mul_by (full_at_level e12) (weightAt_succ w m) F, ?_⟩
    exact (jet_mcast (weightAt_succ w m) _).trans (e12_preserves_jet F)

private def jFunction : ℍ → ℂ := (e12 : ℍ → ℂ) * ModularForm.discriminant ^ (-1 : ℤ)

private lemma weak_j {N : ℕ} [NeZero N] (hN : 0 < N) : IsWeaklyHolomorphic N 0 jFunction := by
  have he : (12 + (-1) * 12 : ℤ) = 0 := by norm_num
  rw [← he]
  exact weak_mul hN (weak_of_hol (full_at_level e12)) (weak_delta_zpow hN (-1))

private def normalizeAt {N : ℕ} {w : ℤ} {m : ℕ} (F : Hol N (weightAt w m)) : ℍ → ℂ :=
  (F : ℍ → ℂ) * ModularForm.discriminant ^ (-(m : ℤ))

private lemma normalizeAt_apply {N : ℕ} {w : ℤ} {m : ℕ}
    (F : Hol N (weightAt w m)) (z : ℍ) :
    normalizeAt F z = F z / ModularForm.discriminant z ^ m := by
  change F z * ModularForm.discriminant z ^ (-(m : ℤ)) = _
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

private lemma weak_normalizeAt {N : ℕ} [NeZero N] (hN : 0 < N) {w : ℤ} {m : ℕ}
    (F : Hol N (weightAt w m)) : IsWeaklyHolomorphic N w (normalizeAt F) := by
  have he : weightAt w m + (-(m : ℤ)) * 12 = w := by dsimp [weightAt]; ring
  exact (congrArg (fun l : ℤ ↦ IsWeaklyHolomorphic N l (normalizeAt F)) he).mp
    (weak_mul hN (weak_of_hol F) (weak_delta_zpow hN (-(m : ℤ))))

set_option maxHeartbeats 600000 in
private lemma generate_negative {N : ℕ} [NeZero N] {w : ℤ} (hw : w < 0)
    (p : ℕ) :
    ∃ (n r : ℕ) (b : Fin r → Hol N (weightAt w n)), p ≤ n ∧
      ∀ f : ℍ → ℂ, IsWeaklyHolomorphic N w f →
        ∃ a : Fin r → Polynomial ℂ,
          ∀ z : ℍ, f z = ∑ i, (a i).eval (jFunction z) * normalizeAt (b i) z := by
  let J := jetRanges (N := N) w
  obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance J
  let n := max n₀ p
  have hn (m : ℕ) (hm : n ≤ m) : J n = J m :=
    (hn₀ n (le_max_left _ _)).symm.trans (hn₀ m ((le_max_left _ _).trans hm))
  let := finite_hol_at (N := N) hw n
  let r := Module.finrank ℂ (Hol N (weightAt w n))
  let b : Module.Basis (Fin r) ℂ (Hol N (weightAt w n)) := Module.finBasis ℂ _
  let g : Fin r → ℍ → ℂ := fun i ↦ normalizeAt (w := w) (m := n) (b i)
  refine ⟨n, r, b, le_max_right _ _, ?_⟩
  have hGen (m : ℕ) (hm : n ≤ m) (F : Hol N (weightAt w m)) :
      ∃ a : Fin r → Polynomial ℂ,
        ∀ z, normalizeAt (w := w) (m := m) F z =
          ∑ i, (a i).eval (jFunction z) * g i z := by
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨fun i ↦ Polynomial.C (b.repr F i), fun z ↦ ?_⟩
      let ev : Hol N (weightAt w n) →+ ℂ :=
        { toFun := fun P ↦ P z
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hz := congrArg ev (b.sum_repr F)
      rw [map_sum] at hz
      change (∑ i, b.repr F i * b i z) = F z at hz
      simp only [g, normalizeAt_apply, Polynomial.eval_C]
      rw [← hz, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv, mul_assoc]
    | succ m hm ih =>
      have heq : J m = J (m + 1) := (hn m hm).symm.trans (hn _ (Nat.le_succ_of_le hm))
      have hmem : cuspJet (weightAt w (m + 1)) F ∈ J (m + 1) :=
        LinearMap.mem_range_self _ _
      rw [← heq] at hmem
      obtain ⟨G, hG⟩ := LinearMap.mem_range.mp hmem
      let P := mul_by (full_at_level e12) (weightAt_succ w m) G
      have hP : cuspJet (weightAt w (m + 1)) P = cuspJet (weightAt w m) G :=
        (jet_mcast (weightAt_succ w m) _).trans (e12_preserves_jet G)
      let D := F - P
      have hD : D ∈ LinearMap.ker (cuspJet (weightAt w (m + 1))) := by
        rw [LinearMap.mem_ker]
        change cuspJet _ (F - P) = 0
        rw [map_sub, hP, hG, sub_self]
      rw [jet_ker_succ] at hD
      obtain ⟨H, hH⟩ := LinearMap.mem_range.mp hD
      obtain ⟨a, ha⟩ := ih G
      obtain ⟨c, hc⟩ := ih H
      refine ⟨fun i ↦ Polynomial.X * a i + c i, fun z ↦ ?_⟩
      have hv := congrArg (fun Q : Hol N (weightAt w (m + 1)) ↦ Q z) hH
      change H z * ModularForm.discriminant z = F z - G z * e12 z at hv
      have hFz : F z = G z * e12 z + H z * ModularForm.discriminant z := by linear_combination -hv
      have hstep : normalizeAt (w := w) (m := m + 1) F z =
          jFunction z * normalizeAt (w := w) (m := m) G z +
            normalizeAt (w := w) (m := m) H z := by
        have hJ : jFunction z = e12 z / ModularForm.discriminant z := by
          change e12 z * ModularForm.discriminant z ^ (-1 : ℤ) = _
          rw [zpow_neg_one, div_eq_mul_inv]
        rw [normalizeAt_apply, normalizeAt_apply, normalizeAt_apply, hJ, hFz, pow_succ]
        field_simp [discriminant_ne_zero z]
      rw [hstep, ha, hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      apply Finset.sum_congr rfl
      intro i _
      change jFunction z * ((a i).eval (jFunction z) * g i z) + (c i).eval (jFunction z) * g i z =
        (jFunction z * (a i).eval (jFunction z) + (c i).eval (jFunction z)) * g i z
      ring
  intro f hf
  obtain ⟨m, ⟨F, hF⟩, hm⟩ := ((clear_poles hf).and (eventually_ge_atTop n)).exists
  obtain ⟨a, hEq⟩ := hGen m hm F
  refine ⟨a, fun z ↦ ?_⟩
  rw [← hEq, normalizeAt_apply]
  have hz := congr_fun hF z
  change F z = f z * ModularForm.discriminant z ^ m at hz
  rw [hz, mul_div_cancel_right₀ _ (pow_ne_zero _ (discriminant_ne_zero z))]

private lemma jFunction_eq (z : ℍ) : jFunction z = j z := by
  have hp := congrFun (ModularForm.coe_pow E₄ 3) z
  change (E₄.pow 3) z = E₄ z ^ 3 at hp
  change (E₄.pow 3) z * ModularForm.discriminant z ^ (-1 : ℤ) = _
  rw [hp, zpow_neg_one]
  rfl

end

end OMA.Mo346830

open OMA.Mo346830 in
theorem OMA.solution : type_of% @OMA.S_mo_346830.main := by
  intro N hN k
  have : NeZero N := ⟨hN.ne'⟩
  let p : ℕ := k.natAbs + 1
  let w : ℤ := k + (-(p : ℤ)) * 12
  have hw : w < 0 := by
    have h : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
    change k + (-(p : ℤ)) * 12 < 0
    dsimp [p]
    omega
  obtain ⟨n, r, b, hpn, hgen⟩ := generate_negative (N := N) hw p
  let m : ℕ := n - p
  have hn : m + p = n := Nat.sub_add_cancel hpn
  have hwgt : weightAt w n = k + 12 * (m : ℤ) := by
    have hcast := congrArg (fun t : ℕ => (t : ℤ)) hn
    simp only [Nat.cast_add] at hcast
    unfold w weightAt
    linarith
  let g : Fin r → Hol N (k + 12 * (m : ℤ)) := fun i => (b i).mcast hwgt
  have hg (i : Fin r) (z : ℍ) : g i z = b i z := rfl
  refine ⟨m, r, g, ?_⟩
  intro F hF
  obtain ⟨q, Q, hQ⟩ := hF
  have hQwt : k + 12 * (q : ℤ) = weightAt k q := by unfold weightAt; ring
  have hweak : IsWeaklyHolomorphic N k F := by
    have hEq : F = normalizeAt (Q.mcast hQwt) := by
      funext z
      rw [normalizeAt_apply]
      exact hQ z
    rw [hEq]
    exact weak_normalizeAt hN _
  let D : ℍ → ℂ := ModularForm.discriminant
  have hshift : IsWeaklyHolomorphic N w (F * D ^ (-(p : ℤ))) :=
    weak_mul hN hweak (weak_delta_zpow hN (-(p : ℤ)))
  obtain ⟨a, ha⟩ := hgen _ hshift
  refine ⟨a, fun z => ?_⟩
  have hz : F z * D z ^ (-(p : ℤ)) =
      ∑ i, (a i).eval (j z) * (b i z / D z ^ n) := by
    have hz := ha z
    change F z * D z ^ (-(p : ℤ)) = _ at hz
    simpa only [jFunction_eq, normalizeAt_apply] using hz
  have hD : D z ≠ 0 := discriminant_ne_zero z
  calc
    F z = (F z * D z ^ (-(p : ℤ))) * D z ^ p := by
      rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hD), mul_one]
    _ = ∑ i, (a i).eval (j z) * (g i z / D z ^ m) := by
      rw [hz, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hp : D z ^ n = D z ^ m * D z ^ p := by rw [← pow_add, hn]
      rw [hg, hp]
      field_simp [hD]
