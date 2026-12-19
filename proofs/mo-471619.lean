import OMAStatements.S_mo_471619
import Mathlib

/-!
# Proof of MO 471619: Dualizable topological vector spaces are finite-dimensional

Source: https://mathoverflow.net/questions/471619
Credit: @Andyi955

We prove all three parts of `OMA.S_mo_471619.main` via a unified functional-analytic argument:
1. From continuity of the evaluation map `ev : W ⊗ V → ℂ`, extract continuous seminorms `p` on `V`
   and `q` on `W` with `‖ev w v‖ ≤ q w * p v` for all `w : W`, `v : V`. For the completed
   projective and injective tensor products this follows directly from `WithSeminorms`; for the
   completed inductive tensor product on Fréchet spaces, separate continuity of `ev` plus the
   Baire category theorem (`BaireSpace`) upgrades `ev` to joint continuity.
2. Since `p v = 0` forces `ev · v = 0`, density of algebraic tensors in the completion and the
   left zig-zag identity force `v = 0`, so `p` is a norm on `V`.
3. By complex Hahn-Banach (`Module.Dual.exists_continuous_extension_of_le_seminorm`), for every
   `v : V` and `z : V ⊗[ℂ] W`, `p (leftContract ev v z) ≤ p v * injSeminorm p q z`.
4. Since `injSeminorm p q ≤ P i₀` for an index `i₀` of the tensor seminorm family `P`, density of
   algebraic tensors in `Completion (V ⊗[ℂ] W)` yields a single algebraic tensor `t : V ⊗[ℂ] W`
   such that the finite-rank linear map `F v := leftContract ev v t` satisfies
   `p (v - F v) ≤ (1 / 2) * p v` for every `v : V`.
5. Hence `ker F = {0}`, so `F` is an injective linear map with finite-dimensional range, forcing
   `FiniteDimensional ℂ V`.
-/

open scoped TensorProduct Uniformity NNReal ComplexOrder
open Filter Set OMA.S_mo_471619

namespace OMA.P_mo_471619

private lemma polynormableSpace_complex_of_real {V : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V] :
    PolynormableSpace ℂ V := by
  have hLC : LocallyConvexSpace ℂ V := by
    refine ⟨fun x => ?_⟩
    have hR := LocallyConvexSpace.convex_basis (𝕜 := ℝ) x
    refine hR.to_hasBasis (fun s hs => ⟨s, ⟨hs.1, ?_⟩, Subset.rfl⟩)
      (fun s hs => ⟨s, ⟨hs.1, ?_⟩, Subset.rfl⟩)
    · intro a ha b hb u v hu hv hab
      have hu_re : 0 ≤ u.re := (Complex.le_def.mp hu).1
      have hv_re : 0 ≤ v.re := (Complex.le_def.mp hv).1
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using (Complex.le_def.mp hu).2.symm)
      have hv_eq : v = (v.re : ℂ) := Complex.ext rfl (by simpa using (Complex.le_def.mp hv).2.symm)
      have hsum : u.re + v.re = 1 := by
        have := congr_arg Complex.re hab
        simpa using this
      rw [hu_eq, hv_eq, Complex.coe_smul, Complex.coe_smul]
      exact hs.2 ha hb hu_re hv_re hsum
    · intro a ha b hb u v hu hv hab
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact hs.2 ha hb (Complex.le_def.mpr ⟨hu, rfl⟩) (Complex.le_def.mpr ⟨hv, rfl⟩)
        (by exact_mod_cast hab)
  have _ : ContinuousSMul ℝ V := ⟨by
    have h := (continuous_smul (M := ℂ) (X := V)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
    simpa [Function.comp_def, Complex.coe_smul] using h⟩
  let _ : LocallyConvexSpace ℂ V := hLC
  exact LocallyConvexSpace.toPolynormableSpace

private lemma projSeminorm_bddAbove {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    BddAbove { s : Seminorm ℂ (V ⊗[ℂ] W) | ∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w } := by
  rw [Seminorm.bddAbove_iff]
  have hpt : ∀ z : V ⊗[ℂ] W, ∃ M : ℝ,
      ∀ s : Seminorm ℂ (V ⊗[ℂ] W), (∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w) → s z ≤ M := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun s _ => by simp⟩
    | tmul v w => exact ⟨p v * q w, fun s hs => hs v w⟩
    | add x y hx hy =>
      rcases hx with ⟨Mx, hMx⟩
      rcases hy with ⟨My, hMy⟩
      exact ⟨Mx + My, fun s hs => (map_add_le_add s x y).trans (add_le_add (hMx s hs) (hMy s hs))⟩
  choose M hM using hpt
  refine ⟨M, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ z
  exact hM z s hs

private lemma projSeminorm_tmul_le {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (p : Seminorm ℂ V) (q : Seminorm ℂ W) (v : V) (w : W) :
    projSeminorm p q (v ⊗ₜ[ℂ] w) ≤ p v * q w := by
  unfold projSeminorm
  rw [Seminorm.sSup_apply (projSeminorm_bddAbove p q)]
  have hne : Nonempty { s : Seminorm ℂ (V ⊗[ℂ] W) | ∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w } :=
    ⟨⟨0, fun a b => by simp [mul_nonneg (apply_nonneg p a) (apply_nonneg q b)]⟩⟩
  refine ciSup_le ?_
  intro ⟨s, hs⟩
  exact hs v w

private lemma injSeminorm_subset_proj {V W : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    { s : Seminorm ℂ (V ⊗[ℂ] W) |
      ∃ (φ : V →L[ℂ] ℂ) (ψ : W →L[ℂ] ℂ),
        (∀ v, ‖φ v‖ ≤ p v) ∧ (∀ w, ‖ψ w‖ ≤ q w) ∧
        s = (normSeminorm ℂ ℂ).comp
          (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ.toLinearMap ψ.toLinearMap)) } ⊆
    { s : Seminorm ℂ (V ⊗[ℂ] W) | ∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w } := by
  rintro s ⟨φ, ψ, hφ, hψ, rfl⟩ v w
  change ‖φ v * ψ w‖ ≤ p v * q w
  rw [norm_mul]
  exact mul_le_mul (hφ v) (hψ w) (norm_nonneg _) (apply_nonneg p v)

private lemma injSeminorm_bddAbove {V W : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    BddAbove { s : Seminorm ℂ (V ⊗[ℂ] W) |
      ∃ (φ : V →L[ℂ] ℂ) (ψ : W →L[ℂ] ℂ),
        (∀ v, ‖φ v‖ ≤ p v) ∧ (∀ w, ‖ψ w‖ ≤ q w) ∧
        s = (normSeminorm ℂ ℂ).comp
          (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ.toLinearMap ψ.toLinearMap)) } :=
  (projSeminorm_bddAbove p q).mono (injSeminorm_subset_proj p q)

private lemma injSeminorm_le_projSeminorm {V W : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (p : Seminorm ℂ V) (q : Seminorm ℂ W) :
    injSeminorm p q ≤ projSeminorm p q := by
  intro z
  unfold injSeminorm
  rw [Seminorm.sSup_apply (injSeminorm_bddAbove p q)]
  have hne : Nonempty { s : Seminorm ℂ (V ⊗[ℂ] W) |
      ∃ (φ : V →L[ℂ] ℂ) (ψ : W →L[ℂ] ℂ),
        (∀ v, ‖φ v‖ ≤ p v) ∧ (∀ w, ‖ψ w‖ ≤ q w) ∧
        s = (normSeminorm ℂ ℂ).comp
          (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ.toLinearMap ψ.toLinearMap)) } :=
    ⟨⟨0, 0, 0, fun v => by simp [apply_nonneg], fun w => by simp [apply_nonneg], by
      have hzero : TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂ (0 : V →L[ℂ] ℂ).toLinearMap (0 : W →L[ℂ] ℂ).toLinearMap) = 0 := by
        ext a b
        simp
      rw [hzero]
      ext x
      simp⟩⟩
  refine ciSup_le ?_
  intro ⟨s, hs⟩
  have hmem : s ∈ { s : Seminorm ℂ (V ⊗[ℂ] W) | ∀ v w, s (v ⊗ₜ[ℂ] w) ≤ p v * q w } :=
    injSeminorm_subset_proj p q hs
  exact le_csSup (projSeminorm_bddAbove p q) hmem z

private lemma injSeminorm_tmul_le {V W : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (p : Seminorm ℂ V) (q : Seminorm ℂ W) (v : V) (w : W) :
    injSeminorm p q (v ⊗ₜ[ℂ] w) ≤ p v * q w :=
  (injSeminorm_le_projSeminorm p q (v ⊗ₜ[ℂ] w)).trans (projSeminorm_tmul_le p q v w)

private lemma seminormUniformSpace_isUniformAddGroup {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (P : SeminormFamily ℂ E ι) :
    @IsUniformAddGroup E (seminormUniformSpace P) _ := by
  let _ : UniformSpace E := seminormUniformSpace P
  refine ⟨?_⟩
  change UniformContinuous (fun x : E × E => x.1 - x.2)
  rw [uniformContinuous_iInf_rng]
  intro i
  have hle : seminormUniformSpace P ≤ (P i).toSeminormedAddCommGroup.toUniformSpace :=
    iInf_le _ i
  have hsub : @UniformContinuous (E × E) E
      (@instUniformSpaceProd E E (P i).toSeminormedAddCommGroup.toUniformSpace
        (P i).toSeminormedAddCommGroup.toUniformSpace)
      (P i).toSeminormedAddCommGroup.toUniformSpace
      (fun x : E × E => x.1 - x.2) :=
    @uniformContinuous_sub E (P i).toSeminormedAddCommGroup.toUniformSpace _
      (letI : SeminormedAddCommGroup E := (P i).toSeminormedAddCommGroup; inferInstance)
  have hprod : @UniformSpace.uniformity (E × E)
      (@instUniformSpaceProd E E (seminormUniformSpace P) (seminormUniformSpace P)) ≤
      @UniformSpace.uniformity (E × E)
      (@instUniformSpaceProd E E (P i).toSeminormedAddCommGroup.toUniformSpace
        (P i).toSeminormedAddCommGroup.toUniformSpace) :=
    inf_le_inf (Filter.comap_mono hle) (Filter.comap_mono hle)
  exact hsub.mono_left hprod

private lemma seminormUniformSpace_withSeminorms {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (P : SeminormFamily ℂ E ι) :
    @WithSeminorms ℂ E ι _ _ _ P (seminormUniformSpace P).toTopologicalSpace := by
  let _ : UniformSpace E := seminormUniformSpace P
  have _ : IsUniformAddGroup E := seminormUniformSpace_isUniformAddGroup P
  exact (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf P).mpr rfl

private lemma exists_finset_bound_of_continuousFor {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (P : SeminormFamily ℂ E ι) (f : E →ₗ[ℂ] ℂ)
    (hf : ContinuousFor P f) :
    ∃ (S : Finset ι) (C : ℝ≥0), ∀ x : E, ‖f x‖ ≤ (C • S.sup P) x := by
  let _ : UniformSpace E := seminormUniformSpace P
  have _ : IsUniformAddGroup E := seminormUniformSpace_isUniformAddGroup P
  have hP : WithSeminorms P := seminormUniformSpace_withSeminorms P
  have hcont0 : ContinuousAt f 0 := hf.continuousAt
  have hmem : f ⁻¹' Metric.ball 0 1 ∈ nhds (0 : E) := by
    apply hcont0.preimage_mem_nhds
    simpa [map_zero] using Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
  rcases hP.hasBasis_zero_ball.mem_iff.mp hmem with ⟨⟨S, r⟩, hr, hsub⟩
  refine ⟨S, ⟨1 / r, div_nonneg zero_le_one hr.le⟩, ?_⟩
  intro x
  change ‖f x‖ ≤ (1 / r) * (S.sup P) x
  by_cases hx : (S.sup P) x = 0
  · rw [hx, mul_zero]
    by_contra hpos
    push Not at hpos
    let c : ℂ := ((‖f x‖)⁻¹ : ℝ)
    have hball : c • x ∈ (S.sup P).ball 0 r := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hx, mul_zero]
      exact hr
    have hlt : ‖f (c • x)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub hball
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt hpos)] at hlt
    exact lt_irrefl 1 hlt
  · have hpos : 0 < (S.sup P) x := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hx)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := (S.sup P) x + ε * r
    have hδ_pos : 0 < δ := by positivity
    let c : ℂ := ((r / δ) : ℝ)
    have hball : c • x ∈ (S.sup P).ball 0 r := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr.le hδ_pos.le)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hδ_pos]
      have : r * (S.sup P) x < r * δ := by
        apply mul_lt_mul_of_pos_left _ hr
        linarith [mul_pos hε hr]
      linarith
    have hlt : ‖f (c • x)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub hball
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hr.le hδ_pos.le)] at hlt
    have hlt' : r * ‖f x‖ / δ < 1 := by
      rwa [div_mul_eq_mul_div] at hlt
    have h1 : ‖f x‖ ≤ δ / r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact ((div_lt_one hδ_pos).mp hlt').le
    calc ‖f x‖ ≤ δ / r := h1
      _ = (1 / r) * (S.sup P) x + ε := by
        dsimp [δ]
        field_simp [ne_of_gt hr]

private lemma exists_dual_eq_seminorm {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [PolynormableSpace ℂ V]
    (p : Seminorm ℂ V) (hp : Continuous p) (x : V) :
    ∃ φ : V →L[ℂ] ℂ, φ x = (p x : ℂ) ∧ ∀ v : V, ‖φ v‖ ≤ p v := by
  by_cases hpx : p x = 0
  · refine ⟨0, ?_, fun v => by simp [apply_nonneg]⟩
    simp [hpx]
  · have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpx
      exact hpx rfl
    let S : Submodule ℂ V := Submodule.span ℂ {x}
    have hcoord : ∀ y : S, ∃! c : ℂ, c • x = (y : V) := by
      intro y
      rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
      refine ⟨c, hc, fun c' hc' => ?_⟩
      have hsub : (c' - c) • x = 0 := by rw [sub_smul, hc', hc, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hx_ne
    choose coord hcoord_eq hcoord_uniq using hcoord
    let f : Module.Dual ℂ S :=
      { toFun := fun y => coord y * (p x : ℂ)
        map_add' := fun y₁ y₂ => by
          have hc : coord (y₁ + y₂) = coord y₁ + coord y₂ :=
            (hcoord_uniq (y₁ + y₂) (coord y₁ + coord y₂) (by
              change (coord y₁ + coord y₂) • x = (y₁ : V) + (y₂ : V)
              rw [add_smul, hcoord_eq y₁, hcoord_eq y₂])).symm
          rw [hc, add_mul]
        map_smul' := fun a y => by
          have hc : coord (a • y) = a * coord y :=
            (hcoord_uniq (a • y) (a * coord y) (by
              change (a * coord y) • x = a • (y : V)
              rw [mul_smul, hcoord_eq y])).symm
          simp only [RingHom.id_apply, smul_eq_mul, hc, mul_assoc] }
    have hf_le : ∀ y : S, ‖f y‖ ≤ p y := by
      intro y
      change ‖coord y * (p x : ℂ)‖ ≤ p (y : V)
      rw [← hcoord_eq y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg p x),
        map_smul_eq_mul]
    obtain ⟨g, hg_ext, hg_le⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm S f hp hf_le
    refine ⟨g, ?_, hg_le⟩
    let xS : S := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
    have hc1 : coord xS = 1 := (hcoord_uniq xS 1 (one_smul ℂ x)).symm
    have hgx := hg_ext xS
    change g x = coord xS * (p x : ℂ) at hgx
    rw [hgx, hc1, one_mul]

private lemma seminorm_leftContract_le {V W : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [PolynormableSpace ℂ V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [PolynormableSpace ℂ W]
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (p : Seminorm ℂ V) (hp : Continuous p)
    (q : Seminorm ℂ W) (hq : Continuous q)
    (hev : ∀ w v, ‖ev w v‖ ≤ q w * p v) (v : V) (z : V ⊗[ℂ] W) :
    p (leftContract ev v z) ≤ p v * injSeminorm p q z := by
  by_cases hpv : p v = 0
  · have hzero : leftContract ev v z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change ev b v • a = 0
        have hb : ‖ev b v‖ ≤ 0 := by simpa [hpv] using hev b v
        have h0 : ev b v = 0 := norm_le_zero_iff.mp hb
        simp [h0]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    rw [hzero, map_zero, hpv, zero_mul]
  · have hpv_pos : 0 < p v := lt_of_le_of_ne (apply_nonneg p v) (Ne.symm hpv)
    obtain ⟨φ, hφ_eq, hφ_le⟩ := exists_dual_eq_seminorm p hp (leftContract ev v z)
    let ψ_lin : W →ₗ[ℂ] ℂ := ((p v : ℂ)⁻¹) • ev.flip v
    have hψ_le : ∀ w : W, ‖ψ_lin w‖ ≤ q w := by
      intro w
      change ‖((p v : ℂ)⁻¹) * ev w v‖ ≤ q w
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpv_pos.le]
      calc (p v)⁻¹ * ‖ev w v‖ ≤ (p v)⁻¹ * (q w * p v) :=
            mul_le_mul_of_nonneg_left (hev w v) (inv_nonneg.mpr hpv_pos.le)
        _ = q w := by field_simp [ne_of_gt hpv_pos]
    have hψ_cont : Continuous ψ_lin :=
      (PolynormableSpace.withSeminorms ℂ W).continuous_normedSpace_rng ℂ ψ_lin
        ⟨{⟨q, hq⟩}, 1, fun w => by simpa using hψ_le w⟩
    let ψ : W →L[ℂ] ℂ := ⟨ψ_lin, hψ_cont⟩
    let L : V ⊗[ℂ] W →ₗ[ℂ] ℂ :=
      TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ.toLinearMap ψ.toLinearMap)
    have hL_eq : ∀ u : V ⊗[ℂ] W, L u = ((p v : ℂ)⁻¹) * φ (leftContract ev v u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change φ a * (((p v : ℂ)⁻¹) * ev b v) = ((p v : ℂ)⁻¹) * φ (ev b v • a)
        rw [map_smul, smul_eq_mul]
        ring
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add]
    have hmem : (normSeminorm ℂ ℂ).comp L ∈
        { s : Seminorm ℂ (V ⊗[ℂ] W) |
          ∃ (φ' : V →L[ℂ] ℂ) (ψ' : W →L[ℂ] ℂ),
            (∀ a, ‖φ' a‖ ≤ p a) ∧ (∀ b, ‖ψ' b‖ ≤ q b) ∧
            s = (normSeminorm ℂ ℂ).comp
              (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ φ'.toLinearMap ψ'.toLinearMap)) } :=
      ⟨φ, ψ, hφ_le, hψ_le, rfl⟩
    have hle : ((normSeminorm ℂ ℂ).comp L) z ≤ injSeminorm p q z :=
      le_csSup (injSeminorm_bddAbove p q) hmem z
    change ‖L z‖ ≤ injSeminorm p q z at hle
    rw [hL_eq z, hφ_eq, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpv_pos.le, Real.norm_of_nonneg (apply_nonneg p _)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpv_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpv_pos), one_mul] at hmul

private def leftContractEndo {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) : V →ₗ[ℂ] V where
  toFun v := leftContract ev v t
  map_add' v₁ v₂ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change ev b (v₁ + v₂) • a = ev b v₁ • a + ev b v₂ • a
      rw [map_add, add_smul]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
  map_smul' c v := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change ev b (c • v) • a = c • (ev b v • a)
      rw [map_smul, smul_eq_mul, mul_smul]
    | add x y hx hy =>
      simp only [map_add, RingHom.id_apply, hx, hy, smul_add]

private lemma range_leftContractEndo_finiteDimensional {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) :
    FiniteDimensional ℂ (LinearMap.range (leftContractEndo ev t)) := by
  have hsub : ∃ M : Submodule ℂ V, FiniteDimensional ℂ M ∧
      ∀ v : V, leftContract ev v t ∈ M := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, fun v => by simp⟩
    | tmul a b =>
      refine ⟨Submodule.span ℂ {a}, inferInstance, fun v => ?_⟩
      change ev b v • a ∈ Submodule.span ℂ {a}
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))
    | add x y hx hy =>
      rcases hx with ⟨Mx, hMx, hx_mem⟩
      rcases hy with ⟨My, hMy, hy_mem⟩
      refine ⟨Mx ⊔ My, inferInstance, fun v => ?_⟩
      rw [map_add]
      exact Submodule.add_mem _ ((le_sup_left : Mx ≤ Mx ⊔ My) (hx_mem v))
        ((le_sup_right : My ≤ Mx ⊔ My) (hy_mem v))
  rcases hsub with ⟨M, hM, hmem⟩
  have hle : LinearMap.range (leftContractEndo ev t) ≤ M := by
    rintro _ ⟨v, rfl⟩
    exact hmem v
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def SeminormWrap (E : Type) : Type := E

private lemma completion_approx_of_uniformContinuous {A B : Type}
    [UniformSpace A] [SeminormedAddCommGroup B]
    (f : A → B) (hf : UniformContinuous f) (coev : UniformSpace.Completion A) :
    ∃ t : A, ∃ d : UniformSpace.Completion A → ℝ,
      Continuous d ∧
      (∀ z : A, d (z : UniformSpace.Completion A) = ‖f z - f t‖) ∧
      d coev < 1 / 2 := by
  let g : UniformSpace.Completion A → UniformSpace.Completion B := UniformSpace.Completion.map f
  have hg_cont : Continuous g := UniformSpace.Completion.continuous_map
  have hg_coe : ∀ z : A, g (z : UniformSpace.Completion A) = (f z : UniformSpace.Completion B) :=
    fun z => UniformSpace.Completion.map_coe hf z
  have hmem_clos : g coev ∈ closure (Set.range (fun z : A => g (z : UniformSpace.Completion A))) := by
    have hdense : DenseRange (fun z : A => (z : UniformSpace.Completion A)) :=
      UniformSpace.Completion.denseRange_coe
    have hsub : g '' Set.range (fun z : A => (z : UniformSpace.Completion A)) =
        Set.range (fun z : A => g (z : UniformSpace.Completion A)) := by
      ext y; simp
    rw [← hsub]
    exact image_closure_subset_closure_image hg_cont ⟨coev, hdense.closure_eq ▸ Set.mem_univ _, rfl⟩
  rcases Metric.mem_closure_iff.mp hmem_clos (1 / 2) (by norm_num) with ⟨_, ⟨t, rfl⟩, ht_dist⟩
  refine ⟨t, fun x => dist (g x) (g (t : UniformSpace.Completion A)),
    hg_cont.dist continuous_const, ?_, ht_dist⟩
  intro z
  dsimp only
  rw [hg_coe z, hg_coe t, UniformSpace.Completion.dist_eq, dist_eq_norm]

private lemma finiteDimensional_of_dualizable_bound {V W ι : Type}
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [T2Space V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [T2Space W]
    [IsUniformAddGroup W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W]
    (P : SeminormFamily ℂ (V ⊗[ℂ] W) ι)
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (coev : @UniformSpace.Completion (V ⊗[ℂ] W) (seminormUniformSpace P))
    (hΦ :
      letI : UniformSpace (V ⊗[ℂ] W) := seminormUniformSpace P
      ∀ v : V, ∃ Φ : UniformSpace.Completion (V ⊗[ℂ] W) → V,
        Continuous Φ ∧
        (∀ t : V ⊗[ℂ] W, Φ (t : UniformSpace.Completion (V ⊗[ℂ] W)) = leftContract ev v t) ∧
        Φ coev = v)
    (p : Seminorm ℂ V) (hp : Continuous p)
    (q : Seminorm ℂ W) (hq : Continuous q)
    (hev : ∀ w v, ‖ev w v‖ ≤ q w * p v)
    (i₀ : ι) (hi₀ : injSeminorm p q ≤ P i₀) :
    FiniteDimensional ℂ V := by
  have _ : PolynormableSpace ℂ V := polynormableSpace_complex_of_real
  have _ : PolynormableSpace ℂ W := polynormableSpace_complex_of_real
  let _ : UniformSpace (V ⊗[ℂ] W) := seminormUniformSpace P
  let _ : SeminormedAddCommGroup (SeminormWrap (V ⊗[ℂ] W)) := (P i₀).toSeminormedAddCommGroup
  let wrap : V ⊗[ℂ] W → SeminormWrap (V ⊗[ℂ] W) := id
  have huc : UniformContinuous wrap := by
    have hle : seminormUniformSpace P ≤ (P i₀).toSeminormedAddCommGroup.toUniformSpace :=
      iInf_le _ i₀
    intro s hs
    exact hle hs
  obtain ⟨t, d, hd_cont, hd_coe, hd_coev⟩ :=
    completion_approx_of_uniformContinuous wrap huc coev
  -- For every v : V, show p (v - leftContract ev v t) ≤ (1 / 2) * p v
  have happrox : ∀ v : V, p (v - leftContract ev v t) ≤ (1 / 2) * p v := by
    intro v
    rcases hΦ v with ⟨Φ, hΦ_cont, hΦ_coe, hΦ_coev⟩
    let lhs : UniformSpace.Completion (V ⊗[ℂ] W) → ℝ := fun x => p (Φ x - leftContract ev v t)
    let rhs : UniformSpace.Completion (V ⊗[ℂ] W) → ℝ := fun x => p v * d x
    have hlhs_cont : Continuous lhs := hp.comp (hΦ_cont.sub continuous_const)
    have hrhs_cont : Continuous rhs := continuous_const.mul hd_cont
    have hle_coe : ∀ z : V ⊗[ℂ] W,
        lhs (z : UniformSpace.Completion (V ⊗[ℂ] W)) ≤
          rhs (z : UniformSpace.Completion (V ⊗[ℂ] W)) := by
      intro z
      dsimp [lhs, rhs]
      rw [hΦ_coe z, ← map_sub, hd_coe z]
      change p (leftContract ev v (z - t)) ≤ p v * P i₀ (z - t)
      calc p (leftContract ev v (z - t))
          ≤ p v * injSeminorm p q (z - t) :=
            seminorm_leftContract_le ev p hp q hq hev v (z - t)
        _ ≤ p v * P i₀ (z - t) :=
            mul_le_mul_of_nonneg_left (hi₀ (z - t)) (apply_nonneg p v)
    have hle_coev : lhs coev ≤ rhs coev := by
      have hclosed : IsClosed { x : UniformSpace.Completion (V ⊗[ℂ] W) | lhs x ≤ rhs x } :=
        isClosed_le hlhs_cont hrhs_cont
      have hsub : Set.range (fun z : V ⊗[ℂ] W => (z : UniformSpace.Completion (V ⊗[ℂ] W))) ⊆
          { x | lhs x ≤ rhs x } := by
        rintro _ ⟨z, rfl⟩
        exact hle_coe z
      have hcl := hclosed.closure_subset_iff.mpr hsub
      rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
      exact hcl (Set.mem_univ coev)
    dsimp [lhs, rhs] at hle_coev
    rw [hΦ_coev] at hle_coev
    calc p (v - leftContract ev v t)
        ≤ p v * d coev := hle_coev
      _ ≤ p v * (1 / 2) := mul_le_mul_of_nonneg_left hd_coev.le (apply_nonneg p v)
      _ = (1 / 2) * p v := mul_comm _ _
  -- Step 1: p v = 0 → v = 0
  have hp_norm : ∀ v : V, p v = 0 → v = 0 := by
    intro v hpv
    rcases hΦ v with ⟨Φ, hΦ_cont, hΦ_coe, hΦ_coev⟩
    have hzero : ∀ z : V ⊗[ℂ] W,
        Φ (z : UniformSpace.Completion (V ⊗[ℂ] W)) = 0 := by
      intro z
      rw [hΦ_coe z]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change ev b v • a = 0
        have hb : ‖ev b v‖ ≤ 0 := by simpa [hpv] using hev b v
        have h0 : ev b v = 0 := norm_le_zero_iff.mp hb
        simp [h0]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    have heq : Φ = fun _ => 0 :=
      UniformSpace.Completion.denseRange_coe.equalizer hΦ_cont continuous_const (funext hzero)
    rw [← hΦ_coev, heq]
  -- F := leftContractEndo ev t is injective with finite-dimensional range
  let F : V →ₗ[ℂ] V := leftContractEndo ev t
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := happrox v
    change p (v - F v) ≤ (1 / 2) * p v at h1
    rw [hv, sub_zero] at h1
    have hpv_le : p v ≤ 0 := by linarith
    exact hp_norm v (le_antisymm hpv_le (apply_nonneg p v))
  have _ : FiniteDimensional ℂ (LinearMap.range F) :=
    range_leftContractEndo_finiteDimensional ev t
  exact Module.Finite.equiv (LinearEquiv.ofInjective F hF_inj).symm

private lemma projSeminorm_isInductive {V W : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (p : Seminorm ℂ V) (hp : Continuous p) (q : Seminorm ℂ W) (hq : Continuous q) :
    IsInductiveSeminorm (projSeminorm p q) := by
  constructor
  · intro v
    let s : Seminorm ℂ W := (projSeminorm p q).comp (TensorProduct.mk ℂ V W v)
    change Continuous s
    let c : ℝ≥0 := ⟨p v, apply_nonneg p v⟩
    have hle : s ≤ c • q := fun w => projSeminorm_tmul_le p q v w
    exact Seminorm.continuous_of_le (hq.const_smul c) hle
  · intro w
    let s : Seminorm ℂ V := (projSeminorm p q).comp ((TensorProduct.mk ℂ V W).flip w)
    change Continuous s
    let c : ℝ≥0 := ⟨q w, apply_nonneg q w⟩
    have hle : s ≤ c • p := fun v => by
      change (projSeminorm p q) (v ⊗ₜ[ℂ] w) ≤ q w * p v
      rw [mul_comm]
      exact projSeminorm_tmul_le p q v w
    exact Seminorm.continuous_of_le (hp.const_smul c) hle

private lemma joint_bound_of_proj_or_inj {V W : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (Q : SeminormFamily ℂ (W ⊗[ℂ] V) (ContSeminorm W × ContSeminorm V))
    (hQ : ∀ pq w v, Q pq (w ⊗ₜ[ℂ] v) ≤ pq.1.1 w * pq.2.1 v)
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hev : ContinuousFor Q (TensorProduct.lift ev)) :
    ∃ (p : Seminorm ℂ V) (_ : Continuous p) (q : Seminorm ℂ W) (_ : Continuous q),
      ∀ w v, ‖ev w v‖ ≤ q w * p v := by
  obtain ⟨S, C, hSC⟩ := exists_finset_bound_of_continuousFor Q (TensorProduct.lift ev) hev
  let p : Seminorm ℂ V := S.sup (fun pq => pq.2.1)
  let q : Seminorm ℂ W := C • S.sup (fun pq => pq.1.1)
  have hp : Continuous p := Seminorm.continuous_finsetSup (fun pq _ => pq.2.2)
  have hq : Continuous q := (Seminorm.continuous_finsetSup (fun pq _ => pq.1.2)).const_smul C
  refine ⟨p, hp, q, hq, fun w v => ?_⟩
  have h1 := hSC (w ⊗ₜ[ℂ] v)
  change ‖ev w v‖ ≤ (C : ℝ) * (S.sup Q) (w ⊗ₜ[ℂ] v) at h1
  have hsup : (S.sup Q) (w ⊗ₜ[ℂ] v) ≤ (S.sup (fun pq => pq.1.1)) w * p v := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    intro pq hpq
    calc Q pq (w ⊗ₜ[ℂ] v) ≤ pq.1.1 w * pq.2.1 v := hQ pq w v
      _ ≤ (S.sup (fun pq => pq.1.1)) w * p v :=
        mul_le_mul (Seminorm.le_finset_sup_apply (p := fun pq => pq.1.1) hpq)
          (Seminorm.le_finset_sup_apply (p := fun pq => pq.2.1) hpq)
          (apply_nonneg _ _) (apply_nonneg _ _)
  calc ‖ev w v‖ ≤ (C : ℝ) * (S.sup Q) (w ⊗ₜ[ℂ] v) := h1
    _ ≤ (C : ℝ) * ((S.sup (fun pq => pq.1.1)) w * p v) :=
      mul_le_mul_of_nonneg_left hsup C.coe_nonneg
    _ = q w * p v := by
      change (C : ℝ) * ((S.sup (fun pq => pq.1.1)) w * p v) =
        ((C : ℝ) * (S.sup (fun pq => pq.1.1)) w) * p v
      ring

private lemma joint_bound_of_ind_frechet {V W : Type}
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [CompleteSpace V] [T2Space V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V] [FirstCountableTopology V]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [CompleteSpace W] [T2Space W]
    [IsUniformAddGroup W] [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] [FirstCountableTopology W]
    (ev : W →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hev : ContinuousFor (indFamily W V) (TensorProduct.lift ev)) :
    ∃ (p : Seminorm ℂ V) (_ : Continuous p) (q : Seminorm ℂ W) (_ : Continuous q),
      ∀ w v, ‖ev w v‖ ≤ q w * p v := by
  have _ : PolynormableSpace ℂ V := polynormableSpace_complex_of_real
  have _ : PolynormableSpace ℂ W := polynormableSpace_complex_of_real
  obtain ⟨S, C, hSC⟩ :=
    exists_finset_bound_of_continuousFor (indFamily W V) (TensorProduct.lift ev) hev
  -- Separate continuity of ev
  have hcont_right : ∀ w : W, Continuous (fun v : V => ev w v) := by
    intro w
    have hs_cont : Continuous (fun v : V => (C • S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) := by
      have hsup : Continuous (fun v : V => (S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) := by
        have hfin : (S.sup (indFamily W V)).comp (TensorProduct.mk ℂ W V w) =
            S.sup (fun s => s.1.comp (TensorProduct.mk ℂ W V w)) := by
          ext v
          simp only [Seminorm.comp_apply, Seminorm.finset_sup_apply]
          rfl
        change Continuous ((S.sup (indFamily W V)).comp (TensorProduct.mk ℂ W V w))
        rw [hfin]
        exact Seminorm.continuous_finsetSup (fun s _ => s.2.1 w)
      exact continuous_const.mul hsup
    refine continuous_of_continuousAt_zero (ev w) ?_
    change Tendsto (fun v : V => ev w v) (nhds 0) (nhds (ev w 0))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 : (C • S.sup (indFamily W V)) (w ⊗ₜ[ℂ] (0 : V)) = 0 := by
      simp [TensorProduct.tmul_zero]
    have hmem : (fun v : V => (C • S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) ⁻¹' Set.Iio ε ∈ nhds (0 : V) := by
      apply hs_cont.continuousAt.preimage_mem_nhds
      rw [h0]
      exact Iio_mem_nhds hε
    refine Filter.mem_of_superset hmem ?_
    intro v hv
    simp only [map_zero, dist_zero_right]
    exact (hSC (w ⊗ₜ[ℂ] v)).trans_lt hv
  have hcont_left : ∀ v : V, Continuous (fun w : W => ev w v) := by
    intro v
    have hs_cont : Continuous (fun w : W => (C • S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) := by
      have hsup : Continuous (fun w : W => (S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) := by
        have hfin : (S.sup (indFamily W V)).comp ((TensorProduct.mk ℂ W V).flip v) =
            S.sup (fun s => s.1.comp ((TensorProduct.mk ℂ W V).flip v)) := by
          ext w
          simp only [Seminorm.comp_apply, Seminorm.finset_sup_apply]
          rfl
        change Continuous ((S.sup (indFamily W V)).comp ((TensorProduct.mk ℂ W V).flip v))
        rw [hfin]
        exact Seminorm.continuous_finsetSup (fun s _ => s.2.2 v)
      exact continuous_const.mul hsup
    refine continuous_of_continuousAt_zero (ev.flip v) ?_
    change Tendsto (fun w : W => ev w v) (nhds 0) (nhds (ev 0 v))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 : (C • S.sup (indFamily W V)) ((0 : W) ⊗ₜ[ℂ] v) = 0 := by
      simp [TensorProduct.zero_tmul]
    have hmem : (fun w : W => (C • S.sup (indFamily W V)) (w ⊗ₜ[ℂ] v)) ⁻¹' Set.Iio ε ∈ nhds (0 : W) := by
      apply hs_cont.continuousAt.preimage_mem_nhds
      rw [h0]
      exact Iio_mem_nhds hε
    refine Filter.mem_of_superset hmem ?_
    intro w hw
    simp only [map_zero, LinearMap.zero_apply, dist_zero_right]
    exact (hSC (w ⊗ₜ[ℂ] v)).trans_lt hw
  -- V is a BaireSpace since it is a complete first-countable uniform add group
  have _ : (𝓤 V).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero V]
    infer_instance
  have _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace V :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  have _ : BaireSpace V := BaireSpace.of_completelyPseudoMetrizable
  -- Countable neighborhood basis of 0 in W
  obtain ⟨U, hU_basis, _⟩ := Filter.exists_antitone_basis (nhds (0 : W))
  let F : ℕ → Set V := fun n => { v : V | ∀ w ∈ U n, ‖ev w v‖ ≤ 1 }
  have hF_closed : ∀ n, IsClosed (F n) := by
    intro n
    have hEq : F n = ⋂ w ∈ U n, (fun v : V => ‖ev w v‖) ⁻¹' Set.Iic 1 := by
      ext v; simp [F]
    rw [hEq]
    exact isClosed_biInter fun w _ => isClosed_Iic.preimage (hcont_right w).norm
  have hF_cover : ⋃ n, F n = Set.univ := by
    ext v
    simp only [mem_iUnion, mem_univ, iff_true]
    have hmem : (fun w : W => ev w v) ⁻¹' Metric.closedBall 0 1 ∈ nhds (0 : W) := by
      apply (hcont_left v).continuousAt.preimage_mem_nhds
      simpa [map_zero] using Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one
    rcases hU_basis.mem_iff.mp hmem with ⟨n, -, hn⟩
    refine ⟨n, fun w hw => ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn hw
  obtain ⟨n, hne⟩ : ∃ n, (interior (F n)).Nonempty := by
    have hdense := dense_iUnion_interior_of_closed hF_closed hF_cover
    rcases hdense.nonempty with ⟨v, hv⟩
    rcases mem_iUnion.mp hv with ⟨n, hn⟩
    exact ⟨n, v, hn⟩
  rcases hne with ⟨v₀, hv₀⟩
  have hO_nhds : (fun v : V => v₀ + v) ⁻¹' interior (F n) ∈ nhds (0 : V) := by
    have hcont_add : Continuous (fun v : V => v₀ + v) := continuous_const.add continuous_id
    apply hcont_add.continuousAt.preimage_mem_nhds
    simpa using isOpen_interior.mem_nhds hv₀
  have hU'_nhds : U n ∩ (fun w : W => ev w v₀) ⁻¹' Metric.closedBall 0 1 ∈ nhds (0 : W) := by
    refine Filter.inter_mem (hU_basis.mem_of_mem (i := n) trivial) ?_
    apply (hcont_left v₀).continuousAt.preimage_mem_nhds
    simpa [map_zero] using Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one
  have hbound2 : ∀ w ∈ U n ∩ (fun w : W => ev w v₀) ⁻¹' Metric.closedBall 0 1,
      ∀ v ∈ (fun v : V => v₀ + v) ⁻¹' interior (F n), ‖ev w v‖ ≤ 2 := by
    intro w ⟨hwU, hw0⟩ v hv
    have hv' : v₀ + v ∈ F n := interior_subset hv
    have h1 : ‖ev w (v₀ + v)‖ ≤ 1 := hv' w hwU
    have h2 : ‖ev w v₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw0
    have hsub : ev w v = ev w (v₀ + v) - ev w v₀ := by rw [map_add]; ring
    rw [hsub]
    calc ‖ev w (v₀ + v) - ev w v₀‖ ≤ ‖ev w (v₀ + v)‖ + ‖ev w v₀‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  -- Extract continuous seminorms p₀ on V and q₀ on W from neighborhoods of 0
  have hV_sem := PolynormableSpace.withSeminorms ℂ V
  have hW_sem := PolynormableSpace.withSeminorms ℂ W
  rcases hV_sem.hasBasis_zero_ball.mem_iff.mp hO_nhds with ⟨⟨SV, rV⟩, hrV, hsubV⟩
  rcases hW_sem.hasBasis_zero_ball.mem_iff.mp hU'_nhds with ⟨⟨SW, rW⟩, hrW, hsubW⟩
  let p₀ : Seminorm ℂ V := SV.sup (fun s => s.1)
  let q₀ : Seminorm ℂ W := SW.sup (fun s => s.1)
  have hp₀ : Continuous p₀ := Seminorm.continuous_finsetSup (fun s _ => s.2)
  have hq₀ : Continuous q₀ := Seminorm.continuous_finsetSup (fun s _ => s.2)
  let K : ℝ≥0 := ⟨2 / (rW * rV), div_nonneg (by norm_num) (mul_pos hrW hrV).le⟩
  refine ⟨p₀, hp₀, K • q₀, hq₀.const_smul K, fun w v => ?_⟩
  change ‖ev w v‖ ≤ (2 / (rW * rV)) * q₀ w * p₀ v
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hstep : ∀ δW > q₀ w, ∀ δV > p₀ v, ‖ev w v‖ ≤ 2 / (rW * rV) * δW * δV := by
    intro δW hδW δV hδV
    have hδW_pos : 0 < δW := lt_of_le_of_lt (apply_nonneg q₀ w) hδW
    have hδV_pos : 0 < δV := lt_of_le_of_lt (apply_nonneg p₀ v) hδV
    let cW : ℂ := ((rW / δW) : ℝ)
    let cV : ℂ := ((rV / δV) : ℝ)
    have hw_ball : cW • w ∈ q₀.ball 0 rW := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hrW.le hδW_pos.le), div_mul_eq_mul_div,
        div_lt_iff₀ hδW_pos]
      exact mul_lt_mul_of_pos_left hδW hrW
    have hv_ball : cV • v ∈ p₀.ball 0 rV := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hrV.le hδV_pos.le), div_mul_eq_mul_div,
        div_lt_iff₀ hδV_pos]
      exact mul_lt_mul_of_pos_left hδV hrV
    have h2 := hbound2 (cW • w) (hsubW hw_ball) (cV • v) (hsubV hv_ball)
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hrW.le hδW_pos.le),
      Real.norm_of_nonneg (div_nonneg hrV.le hδV_pos.le)] at h2
    have hmul_pos : 0 < (rW / δW) * (rV / δV) := mul_pos (div_pos hrW hδW_pos) (div_pos hrV hδV_pos)
    have h2' : (rW / δW) * (rV / δV) * ‖ev w v‖ ≤ 2 := by linarith
    have h3 : ‖ev w v‖ ≤ 2 / ((rW / δW) * (rV / δV)) := (le_div_iff₀' hmul_pos).mpr h2'
    calc ‖ev w v‖ ≤ 2 / ((rW / δW) * (rV / δV)) := h3
      _ = 2 / (rW * rV) * δW * δV := by
        field_simp [ne_of_gt hrW, ne_of_gt hrV, ne_of_gt hδW_pos, ne_of_gt hδV_pos]
  let c : ℝ := 2 / (rW * rV)
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hrW hrV)
  let M : ℝ := q₀ w + p₀ v + 1
  have hM_pos : 0 < M := by linarith [apply_nonneg q₀ w, apply_nonneg p₀ v]
  let η : ℝ := min 1 (ε / (c * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos hc_pos hM_pos))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le2 : η ≤ ε / (c * M) := min_le_right _ _
  have hres := hstep (q₀ w + η) (by linarith) (p₀ v + η) (by linarith)
  have hquad : c * (q₀ w + η) * (p₀ v + η) ≤ c * q₀ w * p₀ v + ε := by
    have hη_sq : η * η ≤ η := by nlinarith
    have hexp : c * (q₀ w + η) * (p₀ v + η) - c * q₀ w * p₀ v =
        c * (η * (q₀ w + p₀ v) + η * η) := by ring
    have hleM : η * (q₀ w + p₀ v) + η * η ≤ η * M := by
      dsimp [M]
      nlinarith
    have hleε : c * (η * M) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hη_le2 (mul_pos hc_pos hM_pos).le
      calc c * (η * M) = (c * M) * η := by ring
        _ ≤ (c * M) * (ε / (c * M)) := this
        _ = ε := mul_div_cancel₀ ε (ne_of_gt (mul_pos hc_pos hM_pos))
    have := mul_le_mul_of_nonneg_left hleM hc_pos.le
    linarith
  exact hres.trans hquad

end OMA.P_mo_471619

theorem OMA.solution : type_of% @OMA.S_mo_471619.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Completed projective tensor product
    intro V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdual
    rcases hdual with ⟨ev, coev, hev, hΦ, _⟩
    obtain ⟨p, hp, q, hq, hbound⟩ :=
      OMA.P_mo_471619.joint_bound_of_proj_or_inj (projFamily W V)
        (fun pq w v => OMA.P_mo_471619.projSeminorm_tmul_le pq.1.1 pq.2.1 w v) ev hev
    exact OMA.P_mo_471619.finiteDimensional_of_dualizable_bound (projFamily V W) ev coev hΦ
      p hp q hq hbound (⟨p, hp⟩, ⟨q, hq⟩) (OMA.P_mo_471619.injSeminorm_le_projSeminorm p q)
  · -- Part 2: Completed injective tensor product
    intro V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdual
    rcases hdual with ⟨ev, coev, hev, hΦ, _⟩
    obtain ⟨p, hp, q, hq, hbound⟩ :=
      OMA.P_mo_471619.joint_bound_of_proj_or_inj (injFamily W V)
        (fun pq w v => OMA.P_mo_471619.injSeminorm_tmul_le pq.1.1 pq.2.1 w v) ev hev
    exact OMA.P_mo_471619.finiteDimensional_of_dualizable_bound (injFamily V W) ev coev hΦ
      p hp q hq hbound (⟨p, hp⟩, ⟨q, hq⟩) le_rfl
  · -- Part 3: Completed inductive tensor product on Fréchet spaces
    intro V W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdual
    rcases hdual with ⟨ev, coev, hev, hΦ, _⟩
    obtain ⟨p, hp, q, hq, hbound⟩ := OMA.P_mo_471619.joint_bound_of_ind_frechet ev hev
    exact OMA.P_mo_471619.finiteDimensional_of_dualizable_bound (indFamily V W) ev coev hΦ
      p hp q hq hbound ⟨projSeminorm p q, OMA.P_mo_471619.projSeminorm_isInductive p hp q hq⟩
      (OMA.P_mo_471619.injSeminorm_le_projSeminorm p q)
