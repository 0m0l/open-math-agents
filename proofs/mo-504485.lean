import OMAStatements.S_mo_504485
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.Positivity

open Filter Finset
open scoped Topology BigOperators InnerProductSpace ComplexOrder

namespace OMA.S_mo_504485

noncomputable section

section Averages

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_pow_contract (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) (n : ℕ) :
    ‖T ^ n‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)
  | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) hT)

private lemma cesaro_apply (T : X →L[ℂ] X) (n : ℕ) (x : X) :
    cesaro T n x = (n : ℝ)⁻¹ • ∑ k ∈ range n, (T ^ k) x := by
  simp only [cesaro, smul_apply, _root_.sum_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma norm_cesaro_le (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) (n : ℕ) :
    ‖cesaro T n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, cesaro]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [cesaro, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ range n, ‖T ^ k‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ range n, (1 : ℝ) := by
      gcongr with k
      exact norm_pow_contract T hT k
    _ = 1 := by simp [hn']

private lemma cesaro_of_fixed (T : X →L[ℂ] X) {x : X} (hx : T x = x)
    {n : ℕ} (hn : 0 < n) : cesaro T n x = x := by
  have hp (k : ℕ) : (T ^ k) x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]
  rw [cesaro_apply]
  simp only [hp, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

private lemma cesaro_sub (T : X →L[ℂ] X) (n : ℕ) (x : X) :
    cesaro T n (T x) - cesaro T n x = (n : ℝ)⁻¹ • ((T ^ n) x - x) := by
  have h := congrArg (fun S : X →L[ℂ] X => S x) (geom_sum_mul T n)
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self, _root_.sum_apply, map_sub] at h
  rw [cesaro_apply, cesaro_apply, ← smul_sub, ← h]

private lemma commute_cesaro (T : X →L[ℂ] X) (n : ℕ) (x : X) :
    T (cesaro T n x) = cesaro T n (T x) := by
  simp only [cesaro, smul_apply, _root_.sum_apply, map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', pow_succ]

private lemma norm_cesaro_sub_le (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) (n : ℕ) (x : X) :
    ‖cesaro T n (T x) - cesaro T n x‖ ≤ (n : ℝ)⁻¹ * (2 * ‖x‖) := by
  rw [cesaro_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  calc
    ‖(T ^ n) x - x‖ ≤ ‖(T ^ n) x‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ 1 * ‖x‖ + ‖x‖ := by
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_contract T hT n) (norm_nonneg _))
    _ = 2 * ‖x‖ := by rw [one_mul, two_mul]

private lemma tendsto_cesaro_sub (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1)
    (x : X) : Tendsto (fun n => cesaro T n (T x) - cesaro T n x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2 * ‖x‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 * ‖x‖)
  exact squeeze_zero_norm (fun n => norm_cesaro_sub_le T hT n x) h

end Averages

section Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma transpose_apply (T : X →L[ℂ] X) (f : StrongDual ℂ X) (x : X) :
    transpose T f x = f (T x) := rfl

private lemma transpose_contract (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) :
    ‖transpose T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖f.comp T‖ ≤ _
  simpa using (ContinuousLinearMap.opNorm_comp_le f T).trans
    (mul_le_mul_of_nonneg_left hT (norm_nonneg f))

private lemma weakDual_limit {ι : Type*} (ω : Ultrafilter ι) (f : ι → StrongDual ℂ X)
    (r : ℝ) (hf : ∀ᶠ i : ι in (ω : Filter ι), ‖f i‖ ≤ r) :
    ∃ g : StrongDual ℂ X, ‖g‖ ≤ r ∧ ∀ x, Tendsto (fun i => f i x) (ω : Filter ι) (𝓝 (g x)) := by
  let F := fun i => (f i).toWeakDual
  have hmem : (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) r)
      ∈ ω.map F := by
    change ∀ᶠ i in (ω : Filter ι), (F i).toStrongDual ∈ Metric.closedBall (0 : StrongDual ℂ X) r
    simpa [Metric.mem_closedBall, dist_zero_right, F] using hf
  obtain ⟨g, hg, ht⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) r)
    |>.ultrafilter_le_nhds' (ω.map F) hmem
  refine ⟨g.toStrongDual, ?_, fun x => ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hg
  · exact (WeakDual.eval_continuous x).continuousAt.tendsto.comp
      (show Tendsto F (ω : Filter ι) (𝓝 g) from ht)

private lemma transpose_weakStarContinuous (T : X →L[ℂ] X) :
    IsWeakStarContinuous (transpose T) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  exact WeakDual.eval_continuous (T x)

private lemma weakStarMean (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) (ω : Ultrafilter ℕ)
    (hω : (ω : Filter ℕ) ≤ atTop) :
    ∃ P, IsWeakStarCesaroLimit (transpose T) P ω ∧ IsFixedProjection (transpose T) P ∧
      ∀ f, P (transpose T f) = P f := by
  let S := transpose T
  have hS : ‖S‖ ≤ 1 := transpose_contract T hT
  have hlim (f : StrongDual ℂ X) := weakDual_limit ω (fun n => cesaro S n f) ‖f‖
    (.of_forall fun n => by
      simpa using (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_cesaro_le S hS n) (norm_nonneg f)))
  choose p hp hconv using hlim
  have hadd (f g : StrongDual ℂ X) : p (f + g) = p f + p g := by
    ext x
    apply tendsto_nhds_unique (hconv (f + g) x)
    simpa only [map_add, add_apply] using (hconv f x).add (hconv g x)
  have hsmul (c : ℂ) (f : StrongDual ℂ X) : p (c • f) = c • p f := by
    ext x
    apply tendsto_nhds_unique (hconv (c • f) x)
    simpa only [map_smul, smul_apply] using (hconv f x).const_smul c
  let P := LinearMap.mkContinuous (⟨⟨p, hadd⟩, hsmul⟩ : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X)
    1 (fun f => by simpa using hp f)
  have hright (f : StrongDual ℂ X) : p (S f) = p f := by
    ext x
    have h0 : Tendsto (fun n => (cesaro S n (S f) - cesaro S n f) x)
        (ω : Filter ℕ) (𝓝 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, map_zero] using (ContinuousLinearMap.apply ℂ ℂ x).continuous.continuousAt.tendsto.comp
        ((tendsto_cesaro_sub S hS f).mono_left hω)
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (by simpa only [sub_apply] using (hconv (S f) x).sub (hconv f x)) h0)
  refine ⟨P, hconv, ⟨fun f => ?_, fun f hf => ?_⟩, hright⟩
  · change S (p f) = p f
    ext x
    change p f (T x) = p f x
    have h : Tendsto (fun n => cesaro S n (S f) x) (ω : Filter ℕ) (𝓝 (p f (T x))) := by
      simpa only [← commute_cesaro S, transpose_apply, S] using hconv f (T x)
    exact (tendsto_nhds_unique h (hconv (S f) x)).trans (congrArg (fun q : StrongDual ℂ X => q x) (hright f))
  · change p f = f
    ext x
    apply tendsto_nhds_unique (hconv f x)
    apply tendsto_const_nhds.congr'
    filter_upwards [hω (eventually_gt_atTop 0)] with n hn
    rw [cesaro_of_fixed S hf hn]

end Dual

section Concrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Riesz representation transfers weak-* compactness of dual balls to weak compactness. -/
private lemma hilbert_limit (ω : Ultrafilter ℕ) (f : ℕ → H) (r : ℝ)
    (hf : ∀ n, ‖f n‖ ≤ r) :
    ∃ g : H, ‖g‖ ≤ r ∧ ∀ y : H, Tendsto (fun n => ⟪y, f n⟫_ℂ) (ω : Filter ℕ) (𝓝 ⟪y, g⟫_ℂ) := by
  let D := InnerProductSpace.toDual ℂ H
  obtain ⟨g, hg, h⟩ := weakDual_limit ω (fun n => D (f n)) r
    (.of_forall fun n => by simpa only [LinearIsometryEquiv.norm_map] using hf n)
  refine ⟨D.symm g, ?_, fun y => ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using hg
  · have hc := Complex.continuous_conj.continuousAt.tendsto.comp (h y)
    simpa only [Function.comp_def, D, InnerProductSpace.toDual_apply_apply,
      ← InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.symm_apply_apply, inner_conj_symm] using hc

private lemma wot_limit (ω : Ultrafilter ℕ) (a : ℕ → H →L[ℂ] H) {R : ℝ}
    (hR : 0 ≤ R) (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ b : H →L[ℂ] H, ‖b‖ ≤ R ∧
      Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (a n)) (ω : Filter ℕ)
        (𝓝 (ContinuousLinearMapWOT.ofCLM b)) := by
  have h (x : H) := hilbert_limit ω (fun n => a n x) (R * ‖x‖) (fun n =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)))
  choose b hb ht using h
  have hadd (x y : H) : b (x + y) = b x + b y := by
    apply ext_inner_left ℂ
    intro z
    apply tendsto_nhds_unique (ht (x + y) z)
    simpa only [map_add, inner_add_right] using (ht x z).add (ht y z)
  have hsmul (c : ℂ) (x : H) : b (c • x) = c • b x := by
    apply ext_inner_left ℂ
    intro z
    apply tendsto_nhds_unique (ht (c • x) z)
    simpa only [map_smul, inner_smul_right_eq_smul] using (ht x z).const_smul c
  let B := LinearMap.mkContinuous (⟨⟨b, hadd⟩, hsmul⟩ : H →ₗ[ℂ] H) R hb
  exact ⟨B, ContinuousLinearMap.opNorm_le_bound _ hR hb,
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr ht⟩

variable (M : VonNeumannAlgebra H)

private lemma wot_injective : Function.Injective (operatorWOT M) :=
  ContinuousLinearMapWOT.ofCLM_injective.comp Subtype.val_injective

private lemma wot_continuous : Continuous (operatorWOT M) :=
  ContinuousLinearMapWOT.continuous_ofCLM.comp continuous_subtype_val

private lemma wot_add (x y : M.toStarSubalgebra) :
    operatorWOT M (x + y) = operatorWOT M x + operatorWOT M y := rfl

private lemma wot_sub (x y : M.toStarSubalgebra) :
    operatorWOT M (x - y) = operatorWOT M x - operatorWOT M y := rfl

private lemma wot_smul (c : ℂ) (x : M.toStarSubalgebra) :
    operatorWOT M (c • x) = c • operatorWOT M x := rfl

private lemma wot_zero : operatorWOT M 0 = 0 := rfl

private lemma vna_limit (ω : Ultrafilter ℕ) (a : ℕ → M.toStarSubalgebra) {R : ℝ}
    (hR : 0 ≤ R) (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ b : M.toStarSubalgebra, ‖b‖ ≤ R ∧
      Tendsto (fun n => operatorWOT M (a n)) (ω : Filter ℕ) (𝓝 (operatorWOT M b)) := by
  obtain ⟨b, hnorm, ht⟩ := wot_limit ω (fun n => (a n).val) hR ha
  -- Commutation with each operator in the commutant passes to the weak operator limit.
  have hb : b ∈ M := by
    change b ∈ (M : Set (H →L[ℂ] H))
    rw [← M.centralizer_centralizer]
    intro c hc
    have hcomm (n : ℕ) : c * (a n).val = (a n).val * c := by
      have han : (a n).val ∈ Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) := by
        rw [M.centralizer_centralizer]
        exact (a n).property
      exact han c hc
    let d := ContinuousLinearMapWOT.ofCLM c
    have hl := (ContinuousLinearMapWOT.continuous_postcomp d).continuousAt.tendsto.comp ht
    have hr := (ContinuousLinearMapWOT.continuous_precomp d).continuousAt.tendsto.comp ht
    have heq : d * ContinuousLinearMapWOT.ofCLM b = ContinuousLinearMapWOT.ofCLM b * d := by
      apply tendsto_nhds_unique hl
      apply hr.congr'
      exact .of_forall fun n => ContinuousLinearMapWOT.toCLM_injective ((hcomm n).symm)
    exact congrArg ContinuousLinearMapWOT.toCLM heq
  exact ⟨⟨b, hb⟩, hnorm, ht⟩

private def blockCoeff {k : ℕ} (a : Matrix (Fin k) (Fin k) M.toStarSubalgebra)
    (ξ : Fin k → H) : (M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, ((innerSL ℂ (ξ i)).toLinearMap.comp
    (((ContinuousLinearMap.apply ℂ H (ξ j)).toLinearMap.comp
      M.toStarSubalgebra.subtype.toLinearMap).comp
        (ContinuousLinearMap.apply ℂ M.toStarSubalgebra (a i j)).toLinearMap))

private lemma blockCoeff_apply {k : ℕ} (a : Matrix (Fin k) (Fin k) M.toStarSubalgebra)
    (ξ : Fin k → H) (T : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra) :
    blockCoeff M a ξ T = ∑ i, ∑ j, ⟪ξ i, (T (a i j)).val (ξ j)⟫_ℂ := by
  simp [blockCoeff]

set_option synthInstance.maxHeartbeats 100000 in
private lemma cesaro_block_nonneg (T : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra)
    (hT : IsConcreteUCP M T) {k : ℕ} (a : Matrix (Fin k) (Fin k) M.toStarSubalgebra)
    (ha : ∀ ξ : Fin k → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, (a i j).val (ξ j)⟫_ℂ)
    (ξ : Fin k → H) (n : ℕ) : 0 ≤ blockCoeff M a ξ (cesaro T n) := by
  have hp (j : ℕ) (ζ : Fin k → H) : 0 ≤ blockCoeff M a ζ (T ^ j) := by
    induction j generalizing ζ with
    | zero => simpa only [blockCoeff_apply, pow_zero, one_apply_eq_self] using ha ζ
    | succ j ih =>
        simpa only [blockCoeff_apply, pow_succ', mul_apply_eq_comp, Matrix.map_apply] using
          hT.2.2 k (a.map (fun b => (T ^ j) b)) (fun η => by simpa only [blockCoeff_apply, Matrix.map_apply] using ih η) ζ
  rw [cesaro, map_smul, map_sum, smul_eq_mul]
  exact mul_nonneg (by exact_mod_cast (inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)))
    (sum_nonneg fun j _ => hp j ξ)

private lemma concreteMean (T : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra)
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (hN : IsNormal M T) (hT : IsConcreteUCP M T) :
    ∃ P : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
      IsConcreteUCP M P ∧ IsFixedProjection T P ∧
      ∀ x, Tendsto (fun n => operatorWOT M (cesaro T n x)) (ω : Filter ℕ) (𝓝 (operatorWOT M (P x))) := by
  have hbound (x : M.toStarSubalgebra) (n : ℕ) : ‖cesaro T n x‖ ≤ ‖x‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_cesaro_le T hT.2.1 n) (norm_nonneg x))
  choose p hp hconv using fun x => vna_limit M ω (fun n => cesaro T n x) (norm_nonneg x) (hbound x)
  have hadd (x y : M.toStarSubalgebra) : p (x + y) = p x + p y := by
    apply wot_injective M
    apply tendsto_nhds_unique (hconv (x + y))
    simpa only [Function.comp_def, map_add, wot_add]
      using (hconv x).add (hconv y)
  have hsmul (c : ℂ) (x : M.toStarSubalgebra) : p (c • x) = c • p x := by
    apply wot_injective M
    apply tendsto_nhds_unique (hconv (c • x))
    simpa only [Function.comp_def, map_smul, wot_smul]
      using (hconv x).const_smul c
  let P := LinearMap.mkContinuous (⟨⟨p, hadd⟩, hsmul⟩ : M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    1 (fun x => by simpa using hp x)
  have hfix (x : M.toStarSubalgebra) (hx : T x = x) : p x = x := by
    apply wot_injective M
    apply tendsto_nhds_unique (hconv x)
    apply tendsto_const_nhds.congr'
    filter_upwards [hω (eventually_gt_atTop 0)] with n hn
    simp [cesaro_of_fixed T hx hn]
  have hright (x : M.toStarSubalgebra) : p (T x) = p x := by
    have h0 := (wot_continuous M).continuousAt.tendsto.comp
      ((tendsto_cesaro_sub T hT.2.1 x).mono_left hω)
    have heq : operatorWOT M (p (T x)) - operatorWOT M (p x) = 0 := by
      apply tendsto_nhds_unique ((hconv (T x)).sub (hconv x))
      simpa only [Function.comp_def, wot_sub, wot_zero] using h0
    exact wot_injective M (sub_eq_zero.mp heq)
  have hleft (x : M.toStarSubalgebra) : T (p x) = p x := by
    have ht : Tendsto (fun n => operatorWOT M (T (cesaro T n x))) (ω : Filter ℕ)
        (𝓝 (operatorWOT M (T (p x)))) := hN ((ω : Filter ℕ).map (fun n => cesaro T n x)) (p x) ‖x‖
          (Filter.eventually_map.mpr (.of_forall (hbound x))) (hconv x)
    exact wot_injective M (tendsto_nhds_unique ht (by
      simpa only [Function.comp_def, commute_cesaro T, hright x] using hconv (T x)))
  refine ⟨P, ⟨hfix 1 hT.1, ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    change ‖p x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact hp x), ?_⟩,
    ⟨hleft, hfix⟩, hconv⟩
  intro k a ha ξ
  have hc (i j : Fin k) := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
    (hconv (a i j))) (ξ j) (ξ i)
  have ht : Tendsto (fun n => blockCoeff M a ξ (cesaro T n)) (ω : Filter ℕ)
      (𝓝 (blockCoeff M a ξ P)) := by
    simp only [blockCoeff_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hc i j
  have hclosed : IsClosed {z : ℂ | 0 ≤ z} := by
    change IsClosed ({z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im})
    exact (isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_eq continuous_const Complex.continuous_im)
  rw [← blockCoeff_apply]
  exact hclosed.mem_of_tendsto ht (.of_forall (cesaro_block_nonneg M T hT a ha ξ))

end Concrete

section Bidual

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

private lemma transpose_cesaro_pair (T : A →L[ℂ] A) (n : ℕ) (f : StrongDual ℂ A) (a : A) :
    cesaro (transpose T) n f a = f (cesaro T n a) := by
  have hp (k : ℕ) (g : StrongDual ℂ A) (b : A) :
      ((transpose T) ^ k) g b = g ((T ^ k) b) := by
    induction k generalizing g b with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ih, transpose_apply, pow_succ', mul_apply_eq_comp]
  simp only [cesaro, smul_apply, _root_.sum_apply, map_smul, map_sum, hp]

private lemma bidual_range_subset (T : A →L[ℂ] A) (E : StrongDual ℂ A →L[ℂ] StrongDual ℂ A)
    (hE : ∀ f, E (transpose T f) = E f) :
    Set.range (transpose E) ⊆ {f | transpose (transpose T) f = f} := by
  rintro _ ⟨g, rfl⟩
  ext f
  change g (E (transpose T f)) = g (E f)
  rw [hE]

private lemma transpose_projection (T : A →L[ℂ] A) (P : StrongDual ℂ A →L[ℂ] StrongDual ℂ A)
    (hP : IsFixedProjection (transpose T) P) :
    IsFixedProjection (transpose P) (transpose P) := by
  refine ⟨fun g => ?_, fun _ hg => hg⟩
  ext f
  change g (P (P f)) = g (P f)
  rw [hP.2 (P f) (hP.1 f)]

end Bidual

section Counterexample

open NormedSpace

private abbrev SequenceAlgebra := C(OnePoint ℕ, ℂ)

private def shiftPoint : C(OnePoint ℕ, OnePoint ℕ) :=
  ⟨OnePoint.map Nat.succ, (OnePoint.continuous_iff_from_nat _).mpr (by
    have h := (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).mp continuous_id
    exact h.comp (tendsto_add_atTop_nat 1))⟩

private def shift : SequenceAlgebra →L[ℂ] SequenceAlgebra :=
  ContinuousMap.compCLM ℂ ℂ shiftPoint

private lemma shift_ucp : IsUCP shift := by
  refine ⟨rfl, ?_, fun n B => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg a)).mpr (fun x => a.norm_coe_le_norm (shiftPoint x))
  · let s := ContinuousMap.compStarAlgHom' ℂ ℂ shiftPoint
    refine ⟨B.map s, ?_⟩
    change (star B * B).map s = star (B.map s) * B.map s
    rw [Matrix.map_mul]
    congr 1

private lemma shift_pow_nat (k j : ℕ) (a : SequenceAlgebra) :
    ((shift ^ k) a) (j : OnePoint ℕ) = a ((j + k : ℕ) : OnePoint ℕ) := by
  induction k generalizing a with
  | zero => rw [pow_zero, one_apply_eq_self, Nat.add_zero]
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih]
      rfl

private lemma shift_pow_infty (k : ℕ) (a : SequenceAlgebra) :
    ((shift ^ k) a) OnePoint.infty = a OnePoint.infty := by
  induction k generalizing a with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih]
      rfl

private def evalDifference : StrongDual ℂ SequenceAlgebra :=
  ContinuousMap.evalCLM ℂ ((0 : ℕ) : OnePoint ℕ) - ContinuousMap.evalCLM ℂ OnePoint.infty

private lemma evalDifference_apply (a : SequenceAlgebra) :
    evalDifference a = a ((0 : ℕ) : OnePoint ℕ) - a OnePoint.infty := rfl

private lemma dualMean_kills_difference {ω : Ultrafilter ℕ}
    (hω : (ω : Filter ℕ) ≤ atTop) {E : StrongDual ℂ SequenceAlgebra →L[ℂ] StrongDual ℂ SequenceAlgebra}
    (hE : IsWeakStarCesaroLimit (transpose shift) E ω) :
    E evalDifference = 0 := by
  ext a
  have h : Tendsto (fun k : ℕ => evalDifference ((shift ^ k) a)) atTop (𝓝 0) := by
    simpa only [evalDifference_apply, shift_pow_nat, shift_pow_infty, Nat.zero_add, sub_self] using
      ((OnePoint.continuous_iff_from_nat a).mp a.continuous).sub
        (tendsto_const_nhds (x := a OnePoint.infty))
  have hm : Tendsto (fun n => evalDifference (cesaro shift n a)) atTop (𝓝 0) := by
    change Tendsto (fun n => (evalDifference.restrictScalars ℝ) (cesaro shift n a)) atTop (𝓝 0)
    convert h.cesaro_smul using 1
    funext n
    simp only [cesaro_apply, map_sum, map_smul]
    rfl
  change E evalDifference a = 0
  exact tendsto_nhds_unique (hE evalDifference a)
    (by simpa only [transpose_cesaro_pair] using hm.mono_left hω)

private def cutoff (m : ℕ) : SequenceAlgebra :=
  OnePoint.continuousMapMkNat (fun k => if k < m then 1 else 0) 0
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop m] with k hk
      simp [not_lt_of_ge hk]))

private lemma cutoff_nat (m k : ℕ) :
    cutoff m (k : OnePoint ℕ) = if k < m then 1 else 0 := rfl

private lemma cutoff_infty (m : ℕ) : cutoff m OnePoint.infty = 0 := rfl

private lemma cutoff_norm (m : ℕ) : ‖cutoff m‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  refine OnePoint.rec ?_ (fun k => ?_) x
  · simp [cutoff_infty]
  · by_cases hk : k < m <;> simp [cutoff_nat, hk]

/-- These functions take values one at zero and zero at infinity. Their shift differences tend to zero in norm. -/
private def averagedCutoff (n : ℕ) : SequenceAlgebra :=
  cesaro shift (n + 1) (cutoff (n + 1))

private lemma averagedCutoff_norm (n : ℕ) : ‖averagedCutoff n‖ ≤ 1 := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_one₀ (norm_cesaro_le shift shift_ucp.2.1 (n + 1)) (norm_nonneg _) (cutoff_norm _))

private lemma average_eval (a : SequenceAlgebra) (n : ℕ) (x : OnePoint ℕ) :
    (cesaro shift n a) x = (n : ℝ)⁻¹ • ∑ k ∈ range n, ((shift ^ k) a) x := by
  rw [cesaro_apply]
  change ContinuousMap.evalCLM ℝ x ((n : ℝ)⁻¹ • ∑ k ∈ range n, (shift ^ k) a) = _
  rw [map_smul, map_sum]
  rfl

private lemma averagedCutoff_infty (n : ℕ) : averagedCutoff n OnePoint.infty = 0 := by
  simp only [averagedCutoff, average_eval, shift_pow_infty, cutoff_infty, sum_const_zero, smul_zero]

private lemma averagedCutoff_support (n j : ℕ) (hj : n + 1 ≤ j) :
    averagedCutoff n (j : OnePoint ℕ) = 0 := by
  have h (k : ℕ) : ¬j + k < n + 1 := by omega
  simp only [averagedCutoff, average_eval, shift_pow_nat, cutoff_nat, h, if_false, sum_const_zero, smul_zero]

private lemma averagedCutoff_zero (n : ℕ) :
    averagedCutoff n ((0 : ℕ) : OnePoint ℕ) = 1 := by
  simp only [averagedCutoff, average_eval, shift_pow_nat, Nat.zero_add, cutoff_nat]
  have h : (∑ k ∈ range (n + 1), if k < n + 1 then (1 : ℂ) else 0) = (n + 1 : ℕ) := by
    rw [sum_congr rfl (fun k hk => if_pos (mem_range.mp hk))]
    simp
  rw [h, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)

private lemma averagedCutoff_difference (n : ℕ) : evalDifference (averagedCutoff n) = 1 := by
  simp [evalDifference_apply, averagedCutoff_zero, averagedCutoff_infty]

private lemma averagedCutoff_asymptotic :
    Tendsto (fun n => shift (averagedCutoff n) - averagedCutoff n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_add_atTop_nat 1))).mul_const 2
  apply squeeze_zero_norm (fun n => ?_) h
  dsimp only [averagedCutoff]
  rw [commute_cesaro]
  exact (norm_cesaro_sub_le shift shift_ucp.2.1 (n + 1) (cutoff (n + 1))).trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cutoff_norm (n + 1)) (by positivity : 0 ≤ (2 : ℝ)))
        (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹))

private lemma finite_support_cesaro (n : ℕ) :
    Tendsto (fun j => cesaro shift j (averagedCutoff n)) atTop (𝓝 0) := by
  have hp : Tendsto (fun k => (shift ^ k) (averagedCutoff n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    symm
    apply ContinuousMap.ext
    intro x
    refine OnePoint.rec ?_ (fun j => ?_) x
    · rw [shift_pow_infty, averagedCutoff_infty, ContinuousMap.zero_apply]
    · rw [shift_pow_nat, averagedCutoff_support n (j + k) (by omega), ContinuousMap.zero_apply]
  simpa only [cesaro_apply] using hp.cesaro_smul

private lemma counterexample :
    ∃ (A : Type) (_ : CStarAlgebra A) (ψ : A →L[ℂ] A) (ω : Ultrafilter ℕ)
      (E : StrongDual ℂ A →L[ℂ] StrongDual ℂ A)
      (Q : StrongDual ℂ (StrongDual ℂ A) →L[ℂ] StrongDual ℂ (StrongDual ℂ A)),
      (ω : Filter ℕ) ≤ atTop ∧ IsUCP ψ ∧
      IsWeakStarCesaroLimit (transpose ψ) E ω ∧ IsFixedProjection (transpose ψ) E ∧
      IsWeakStarCesaroLimit (transpose (transpose ψ)) Q ω ∧
      IsFixedProjection (transpose (transpose ψ)) Q ∧
      Set.range (transpose E) ⊂ {f | transpose (transpose ψ) f = f} ∧
      Q ≠ transpose E ∧ ¬ IsWeakStarContinuous Q := by
  let ω := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨E, hEc, hE, hEr⟩ := weakStarMean shift shift_ucp.2.1 ω hω
  obtain ⟨Q, hQc, hQ, _⟩ := weakStarMean (transpose shift) (transpose_contract shift shift_ucp.2.1) ω hω
  have hkill : E evalDifference = 0 := dualMean_kills_difference hω hEc
  let J := inclusionInDoubleDual ℂ SequenceAlgebra
  obtain ⟨F, _, hF⟩ := weakDual_limit ω (fun n => J (averagedCutoff n)) 1
    (.of_forall fun n => (double_dual_bound ℂ SequenceAlgebra _).trans (averagedCutoff_norm n))
  have hF₁ : F evalDifference = 1 := by
    apply tendsto_nhds_unique (hF evalDifference)
    simpa only [J, dual_def, averagedCutoff_difference] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) (ω : Filter ℕ) (𝓝 1))
  have hFfix : transpose (transpose shift) F = F := by
    ext f
    change F (transpose shift f) = F f
    have hdiff := (f.continuous.continuousAt.tendsto.comp averagedCutoff_asymptotic).mono_left hω
    have h := (hF (transpose shift f)).sub (hF f)
    exact sub_eq_zero.mp (tendsto_nhds_unique h (by
      simpa only [J, Function.comp_def, dual_def, transpose_apply, map_sub, map_zero] using hdiff))
  have hFrange : F ∉ Set.range (transpose E) := by
    rintro ⟨g, hg⟩
    have hg' : g (E evalDifference) = F evalDifference :=
      congrArg (fun z : StrongDual ℂ (StrongDual ℂ SequenceAlgebra) => z evalDifference) hg
    rw [hkill, map_zero, hF₁] at hg'
    exact zero_ne_one hg'
  have hFQ : Q F = F := hQ.2 F hFfix
  refine ⟨SequenceAlgebra, inferInstance, shift, ω, E, Q, hω, shift_ucp, hEc, hE, hQc, hQ, ?_, ?_, ?_⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨bidual_range_subset shift E hEr, fun heq => hFrange ?_⟩
    rw [heq]
    exact hFfix
  · intro heq
    exact hFrange ⟨F, heq ▸ hFQ⟩
  · intro hnormal
    have himages (n : ℕ) : Q (J (averagedCutoff n)) = 0 := by
      ext g
      change Q (J (averagedCutoff n)) g = 0
      have ht : Tendsto (fun j => g (cesaro shift j (averagedCutoff n))) (ω : Filter ℕ) (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          (g.continuous.continuousAt.tendsto.comp (finite_support_cesaro n)).mono_left hω
      exact tendsto_nhds_unique (hQc (J (averagedCutoff n)) g)
        (by simpa only [transpose_cesaro_pair, J, dual_def] using ht)
    have hweak : Tendsto (fun n => (J (averagedCutoff n)).toWeakDual) (ω : Filter ℕ) (𝓝 F.toWeakDual) :=
      tendsto_iff_forall_eval_tendsto_topDualPairing.mpr hF
    have hcont := (WeakDual.eval_continuous evalDifference).comp hnormal
    have hlim := hcont.continuousAt.tendsto.comp hweak
    have hz : Tendsto (fun _ : ℕ => (0 : ℂ)) (ω : Filter ℕ) (𝓝 1) := by
      simpa only [Function.comp_def, WeakDual.toStrongDual_apply, StrongDual.toStrongDual_toWeakDual,
        hFQ, hF₁, himages, StrongDual.toWeakDual_apply, zero_apply] using hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hz)

end Counterexample

end

end OMA.S_mo_504485

open OMA.S_mo_504485 in
theorem OMA.solution : type_of% @OMA.S_mo_504485.main := by
  refine ⟨fun H _ _ _ M T ω hω hN hT => concreteMean M T ω hω hN hT, ?_, counterexample⟩
  intro A _ ψ ω hω hψ
  obtain ⟨E, hEc, hE, hEr⟩ := weakStarMean ψ hψ.2.1 ω hω
  obtain ⟨Q, hQc, hQ, _⟩ := weakStarMean (transpose ψ) (transpose_contract ψ hψ.2.1) ω hω
  exact ⟨E, Q, hEc, hE, hQc, hQ, transpose_weakStarContinuous E, transpose_projection ψ E hE,
    bidual_range_subset ψ E hEr⟩
