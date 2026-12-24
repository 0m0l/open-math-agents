import OMAStatements.S_mo_75991
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.WithDensity

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Topology

/-!
# Disproof of MathOverflow 75991

No such operator `P` exists on `H = L²(M, Λ• T*M ⊗ E)` for any smooth compact Riemannian manifold
`M` of positive dimension `n ≥ 1` and any smooth Hermitian complex vector bundle `E → M` of
positive rank `r ≥ 1`.

## Proof outline
1. Fix a local chart `e₀` and bundle trivialization `Z₀` around a point `p₀ ∈ M`, concentric smooth
   bump functions `ψ, χ` supported in `e₀.target ∩ e₀.symm ⁻¹' Z₀.baseSet` with `χ ≡ 1` on
   `closedBall u₀ δ` and `supp ψ ⊆ closedBall u₀ δ`, and oscillatory smooth functions
   `f_m(x) = (m + 1)⁻¹ χ(e₀ x) sin((m + 1) (e₀ x)₀)` (`m : ℕ`).
2. The `1`-forms `d f_m` have uniformly bounded pointwise Hodge norms, so the exterior
   multiplication operators `T_m = act 1 (d f_m) : H →L[ℂ] H` satisfy `sup_m ‖T_m‖ ≤ C < ∞`.
3. For a nonzero smooth `0`-form `s₀` built from `ψ` and a local basis section of `E`, `d f_m`
   reduces to `cos((m + 1) u₀) d u₀` on `supp s₀`, so
   `‖T_p (ι s₀) - T_q (ι s₀)‖² = ∫ (cos((p + 1) u₀) - cos((q + 1) u₀))² W(u) du` with continuous
   compactly supported `W ≥ 0` and `I₀ = ∫ W > 0`. By the Riemann-Lebesgue lemma in `ℝⁿ`, for any
   fixed `q` and any strictly increasing `p_j → ∞`, the right-hand side converges to
   `∫ (1/2 + cos²((q + 1) u₀)) W(u) du ≥ I₀ / 2 > I₀ / 3`.
4. Choose `u ∈ dom` close to `ι s₀` by density of `dom`, and let `R = (P - z I)⁻¹` be a compact
   resolvent. The graded anticommutation `P (T_m u) = -T_m (P u)` gives
   `T_m u = R (-T_m (P u + z • u))`. Since `{-T_m (P u + z • u)}_m` is bounded and `R` is compact,
   `{T_m u}_m` has a norm-convergent subsequence `{T_{φ k} u}_k`, forcing
   `‖T_{φ (K + j)} (ι s₀) - T_{φ K} (ι s₀)‖² < I₀ / 3` for all `j`, contradiction.
-/

namespace MO75991Proof

open OMA.S_mo_75991

/-! ### 1. Oscillatory integral lower bound via Riemann–Lebesgue in `ℝⁿ` -/

private lemma tendsto_integral_cos_coord_mul {n : ℕ} (i₀ : Fin n)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : Integrable W volume)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun m => ∫ u : EuclideanSpace ℝ (Fin n), Real.cos (a m * u i₀) * W u)
      atTop (𝓝 0) := by
  have hRL := tendsto_integral_exp_inner_smul_cocompact (V := EuclideanSpace ℝ (Fin n))
    (f := fun u => (W u : ℂ))
  have hcocomp : Tendsto (fun m : ℕ => (-(a m / (2 * Real.pi))) •
      (EuclideanSpace.single i₀ (1 : ℝ))) atTop (cocompact (EuclideanSpace ℝ (Fin n))) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : EuclideanSpace ℝ (Fin n)) ?_
    simp only [dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
      norm_neg, Real.norm_eq_abs]
    have hpos : 0 < 2 * Real.pi := by positivity
    exact tendsto_abs_atTop_atTop.comp (ha.atTop_div_const hpos)
  have hcomp := (Complex.continuous_re.tendsto 0).comp (hRL.comp hcocomp)
  simp only [Complex.zero_re, Function.comp_def] at hcomp
  refine hcomp.congr' ?_
  filter_upwards with m
  have hWc : Integrable (fun u => (W u : ℂ)) volume := Complex.ofRealCLM.integrable_comp hW
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin n) =>
      Real.fourierChar (-(inner ℝ u ((-(a m / (2 * Real.pi))) •
        EuclideanSpace.single i₀ (1 : ℝ)))) • (W u : ℂ)) volume := by
    refine hW.norm.mono' ?_ ?_
    · exact ((Real.continuous_fourierChar.comp
        ((continuous_id.inner continuous_const).neg)).aestronglyMeasurable).smul
        hWc.aestronglyMeasurable
    · filter_upwards with u
      simp
  have hre_eq : (∫ v : EuclideanSpace ℝ (Fin n),
      Real.fourierChar (-(inner ℝ v ((-(a m / (2 * Real.pi))) •
        EuclideanSpace.single i₀ (1 : ℝ)))) • (W v : ℂ)).re =
      ∫ v : EuclideanSpace ℝ (Fin n),
        (Real.fourierChar (-(inner ℝ v ((-(a m / (2 * Real.pi))) •
          EuclideanSpace.single i₀ (1 : ℝ)))) • (W v : ℂ)).re :=
    (integral_re hint).symm
  rw [hre_eq]
  congr 1 with u
  have hinner : -(inner ℝ u ((-(a m / (2 * Real.pi))) • EuclideanSpace.single i₀ (1 : ℝ))) =
      a m * u i₀ / (2 * Real.pi) := by
    rw [inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    ring
  rw [hinner, Circle.smul_def, Real.fourierChar_apply]
  have hexp : 2 * Real.pi * (a m * u i₀ / (2 * Real.pi)) = a m * u i₀ := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hexp, smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma exists_cos_sub_sq_integral_ge {n : ℕ} (i₀ : Fin n)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : Integrable W volume)
    (hW_nn : ∀ u, 0 ≤ W u) (hW_pos : 0 < ∫ u, W u)
    {p : ℕ → ℕ} (hp : StrictMono p) (q : ℕ) :
    ∃ j : ℕ, (1 / 3 : ℝ) * (∫ u, W u) ≤
      ∫ u, (Real.cos ((p j + 1 : ℝ) * u i₀) - Real.cos ((q + 1 : ℝ) * u i₀)) ^ 2 * W u := by
  have hp_top : Tendsto (fun j : ℕ => (p j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop
  have h1 := tendsto_integral_cos_coord_mul i₀ hW
    (a := fun j => 2 * ((p j : ℝ) + 1))
    ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (hp_top.atTop_add tendsto_const_nhds))
  have h2 := tendsto_integral_cos_coord_mul i₀ hW
    (a := fun j => ((p j : ℝ) + 1) + ((q : ℝ) + 1))
    ((hp_top.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have h3 := tendsto_integral_cos_coord_mul i₀ hW
    (a := fun j => ((p j : ℝ) + 1) - ((q : ℝ) + 1))
    ((hp_top.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hint_cos : ∀ c : ℝ, Integrable (fun u : EuclideanSpace ℝ (Fin n) =>
      Real.cos (c * u i₀) * W u) volume := fun c => by
    refine hW.norm.mono' ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul
        (PiLp.continuous_apply 2 _ i₀))).aestronglyMeasurable).mul hW.aestronglyMeasurable
    · filter_upwards with u
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans (one_mul _).le
  have hint_base : Integrable (fun u : EuclideanSpace ℝ (Fin n) =>
      (1 / 2 + Real.cos (((q : ℝ) + 1) * u i₀) ^ 2) * W u) volume := by
    refine (hW.const_mul (3 / 2 : ℝ)).mono' ?_ ?_
    · exact ((continuous_const.add ((Real.continuous_cos.comp (continuous_const.mul
        (PiLp.continuous_apply 2 _ i₀))).pow 2)).aestronglyMeasurable).mul hW.aestronglyMeasurable
    · filter_upwards with u
      have hcs : Real.cos (((q : ℝ) + 1) * u i₀) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hu := hW_nn u
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hu)]
      nlinarith
  set L : ℝ := ∫ u, (1 / 2 + Real.cos (((q : ℝ) + 1) * u i₀) ^ 2) * W u
  have hL_ge : (1 / 2 : ℝ) * ∫ u, W u ≤ L := by
    rw [← integral_const_mul]
    refine integral_mono (hW.const_mul _) hint_base fun u => ?_
    have := sq_nonneg (Real.cos (((q : ℝ) + 1) * u i₀))
    have := hW_nn u
    nlinarith
  have hlim : Tendsto (fun j : ℕ =>
      ∫ u, (Real.cos (((p j : ℝ) + 1) * u i₀) - Real.cos (((q : ℝ) + 1) * u i₀)) ^ 2 * W u)
      atTop (𝓝 L) := by
    have hcomb : Tendsto (fun j : ℕ =>
        L + (1 / 2 : ℝ) * (∫ u, Real.cos (2 * ((p j : ℝ) + 1) * u i₀) * W u) -
          (∫ u, Real.cos ((((p j : ℝ) + 1) + ((q : ℝ) + 1)) * u i₀) * W u) -
          (∫ u, Real.cos ((((p j : ℝ) + 1) - ((q : ℝ) + 1)) * u i₀) * W u))
        atTop (𝓝 (L + (1 / 2 : ℝ) * 0 - 0 - 0)) :=
      (((tendsto_const_nhds.add (h1.const_mul _)).sub h2).sub h3)
    rw [mul_zero, add_zero, sub_zero, sub_zero] at hcomb
    refine hcomb.congr fun j => ?_
    set g0 : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (1 / 2 + Real.cos (((q : ℝ) + 1) * u i₀) ^ 2) * W u
    set g1 : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => (1 / 2 : ℝ) * (Real.cos (2 * ((p j : ℝ) + 1) * u i₀) * W u)
    set g2 : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => Real.cos ((((p j : ℝ) + 1) + ((q : ℝ) + 1)) * u i₀) * W u
    set g3 : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun u => Real.cos ((((p j : ℝ) + 1) - ((q : ℝ) + 1)) * u i₀) * W u
    have hg1 : Integrable g1 volume := (hint_cos _).const_mul _
    have hg2 : Integrable g2 volume := hint_cos _
    have hg3 : Integrable g3 volume := hint_cos _
    change ((∫ u, g0 u) + (1 / 2 : ℝ) * (∫ u, Real.cos (2 * ((p j : ℝ) + 1) * u i₀) * W u) -
        (∫ u, g2 u) - (∫ u, g3 u)) = _
    rw [← integral_const_mul]
    change ((∫ u, g0 u) + (∫ u, g1 u) - (∫ u, g2 u) - (∫ u, g3 u)) = _
    have ha1 : (∫ u, g0 u) + (∫ u, g1 u) = ∫ u, (g0 u + g1 u) := (integral_add hint_base hg1).symm
    have ha2 : (∫ u, (g0 u + g1 u)) - (∫ u, g2 u) = ∫ u, (g0 u + g1 u - g2 u) :=
      (integral_sub (hint_base.add hg1) hg2).symm
    have ha3 : (∫ u, (g0 u + g1 u - g2 u)) - (∫ u, g3 u) = ∫ u, (g0 u + g1 u - g2 u - g3 u) :=
      (integral_sub ((hint_base.add hg1).sub hg2) hg3).symm
    rw [ha1, ha2, ha3]
    congr 1 with u
    dsimp only [g0, g1, g2, g3]
    set a := ((p j : ℝ) + 1) * u i₀
    set b := ((q : ℝ) + 1) * u i₀
    have h2a : 2 * ((p j : ℝ) + 1) * u i₀ = 2 * a := by ring
    have hab1 : (((p j : ℝ) + 1) + ((q : ℝ) + 1)) * u i₀ = a + b := by ring
    have hab2 : (((p j : ℝ) + 1) - ((q : ℝ) + 1)) * u i₀ = a - b := by ring
    rw [h2a, hab1, hab2, Real.cos_two_mul, Real.cos_add, Real.cos_sub]
    ring
  have hlt : (1 / 3 : ℝ) * ∫ u, W u < L := by linarith
  exact ((tendsto_order.1 hlim).1 _ hlt).exists.imp fun j hj => hj.le

/-! ### 2. Exterior wedge with `1`-forms and Hodge–Hermitian inner product bounds -/

private lemma wedgeAt_one_apply {q : ℕ} {V W : Type}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (α : V [⋀^Fin q]→ₗ[ℝ] W) (v : Fin (1 + q) → V) :
    wedgeAt η α v =
      ∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) •
        (η (fun _ => v (finCongr (Nat.add_comm q 1) a)) •
          α (fun j => v (finCongr (Nat.add_comm q 1) (a.succAbove j)))) := by
  have heq : (finCongr (Nat.add_comm 1 q)) = (finCongr (Nat.add_comm q 1)).symm := rfl
  -- Decompose `Perm.ModSumCongr (Fin 1) (Fin q)` using the unique element `a : Fin (q + 1)`
  -- to which `Sum.inl 0` is mapped under `finSumFinEquiv`.
  let eS : Fin 1 ⊕ Fin q ≃ Fin (q + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 q))
  let rep : Fin (q + 1) → Equiv.Perm (Fin 1 ⊕ Fin q) := fun a =>
    eS.trans ((Fin.cycleRange a).symm.trans eS.symm)
  have hbij : Function.Bijective (fun a : Fin (q + 1) =>
      (Quotient.mk'' (rep a) : Equiv.Perm.ModSumCongr (Fin 1) (Fin q))) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro a₁ a₂ h
      have hrel : (rep a₁)⁻¹ * rep a₂ ∈ (Equiv.Perm.sumCongrHom (Fin 1) (Fin q)).range :=
        QuotientGroup.leftRel_apply.mp (Quotient.eq''.mp h)
      obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := hrel
      have hval : (rep a₁) (Sum.inl 0) = (rep a₂) (Sum.inl 0) := by
        have h0 : σ₁ 0 = 0 := Subsingleton.elim _ _
        have hpt := Equiv.Perm.ext_iff.1 hσ (Sum.inl 0)
        simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, h0,
          Equiv.Perm.mul_apply] at hpt
        have := congrArg (rep a₁) hpt
        simpa using this
      have heS0 : eS (Sum.inl 0) = 0 := by
        ext; simp [eS]
      have hrep0 : ∀ a : Fin (q + 1), eS (rep a (Sum.inl 0)) = a := fun a => by
        have hself : Fin.cycleRange a a = 0 := Fin.cycleRange_self a
        have hsym : (Fin.cycleRange a).symm 0 = a := (Equiv.symm_apply_eq _).2 hself.symm
        simp [rep, Equiv.trans_apply, heS0, hsym]
      rw [← hrep0 a₁, ← hrep0 a₂, hval]
    · let Hsub := (Equiv.Perm.sumCongrHom (Fin 1) (Fin q)).range
      have hmul : Fintype.card Hsub * Fintype.card (Equiv.Perm.ModSumCongr (Fin 1) (Fin q)) =
          Fintype.card (Equiv.Perm (Fin 1 ⊕ Fin q)) := by
        simpa [Hsub, Subgroup.index, Nat.card_eq_fintype_card] using Subgroup.card_mul_index Hsub
      have hHcard : Fintype.card Hsub =
          Fintype.card (Equiv.Perm (Fin 1) × Equiv.Perm (Fin q)) :=
        Fintype.card_congr (Equiv.ofInjective _ Equiv.Perm.sumCongrHom_injective).symm
      have hc1 : Fintype.card (Equiv.Perm (Fin 1 ⊕ Fin q)) = (q + 1).factorial := by
        rw [Fintype.card_perm, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]
      have hc2 : Fintype.card (Equiv.Perm (Fin 1) × Equiv.Perm (Fin q)) = q.factorial := by
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
          Fintype.card_fin, Nat.factorial_one, one_mul]
      rw [hHcard, hc1, hc2, Nat.factorial_succ, mul_comm (q + 1)] at hmul
      rw [Fintype.card_fin]
      exact (Nat.mul_left_cancel (Nat.factorial_pos q) hmul).symm
  unfold wedgeAt
  change (TensorProduct.lid ℝ W)
      ((η.toAlternatingMap.domCoprod α) (v ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine (Fintype.sum_bijective _ hbij _ _ fun a => ?_).symm
  symm
  rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  have hsign : Equiv.Perm.sign (rep a) = (-1 : ℤˣ) ^ (a : ℕ) := by
    have h1 : Equiv.Perm.sign (rep a) = Equiv.Perm.sign ((Fin.cycleRange a)⁻¹) :=
      Equiv.Perm.sign_symm_trans_trans (Fin.cycleRange a).symm eS.symm
    rw [h1, map_inv, Fin.sign_cycleRange, ← inv_pow, inv_neg, inv_one]
  rw [hsign, Units.smul_def, map_zsmul, TensorProduct.lid_tmul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  congr 1
  have harg1 : (fun i : Fin 1 => v (finSumFinEquiv (rep a (Sum.inl i)))) =
      (fun _ : Fin 1 => v (finCongr (Nat.add_comm q 1) a)) := by
    funext i
    fin_cases i
    have hsym0 : (Fin.cycleRange a).symm 0 = a :=
      (Equiv.symm_apply_eq _).2 (Fin.cycleRange_self a).symm
    have heS0 : eS (Sum.inl 0) = 0 := by ext; simp [eS]
    change v (finSumFinEquiv (rep a (Sum.inl 0))) = v (finCongr (Nat.add_comm q 1) a)
    have hrep_inl : rep a (Sum.inl 0) = eS.symm a := by
      simp [rep, Equiv.trans_apply, heS0, hsym0]
    rw [hrep_inl]
    simp [eS, Equiv.trans_apply]
  have harg2 : (fun j : Fin q => v (finSumFinEquiv (rep a (Sum.inr j)))) =
      (fun j : Fin q => v (finCongr (Nat.add_comm q 1) (a.succAbove j))) := by
    funext j
    have heSj : eS (Sum.inr j) = j.succ := by
      ext; simp [eS, finSumFinEquiv_apply_right]
    have hcyc : (Fin.cycleRange a).symm j.succ = a.succAbove j := by
      rw [Equiv.symm_apply_eq]
      rcases lt_or_ge (j : ℕ) (a : ℕ) with hja | hja
      · have hjlt : j.castSucc < a := hja
        rw [Fin.succAbove_of_castSucc_lt _ _ hjlt, Fin.cycleRange_of_lt hjlt]
        have ha_lt : (a : ℕ) < q + 1 := a.2
        ext; simp
      · have hjs : a < j.succ := Nat.lt_succ_of_le hja
        have hjge : a ≤ j.castSucc := hja
        rw [Fin.succAbove_of_le_castSucc _ _ hjge, Fin.cycleRange_of_gt hjs]
    change v (finSumFinEquiv (rep a (Sum.inr j))) = v (finCongr (Nat.add_comm q 1) (a.succAbove j))
    have hrep_inr : rep a (Sum.inr j) = eS.symm (a.succAbove j) := by
      simp [rep, Equiv.trans_apply, heSj, hcyc]
    rw [hrep_inr]
    simp [eS, Equiv.trans_apply]
  exact congrArg₂ (· • ·) (congrArg η harg1) (congrArg α harg2)

private lemma wedgeAt_one_zero {V W : Type}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (η : V [⋀^Fin 1]→L[ℝ] ℝ) (α : V [⋀^Fin 0]→ₗ[ℝ] W) (v : Fin (1 + 0) → V) :
    wedgeAt η α v = η (fun _ => v 0) • α Fin.elim0 := by
  rw [wedgeAt_one_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  congr 2
  exact Subsingleton.elim _ _

private noncomputable def normSq1 (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    (x : M) (η : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ) : ℝ :=
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  ∑ i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)), (η (fun _ => b i)) ^ 2

private lemma fiberInner_self_eq (n : ℕ) {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (x : M) (α : TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] E x) :
    fiberInner n x α α =
      (((k.factorial : ℝ)⁻¹ *
        (let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
          inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
         let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
         ∑ i : Fin k → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
           ‖α (fun j => b (i j))‖ ^ 2) : ℝ) : ℂ) := by
  unfold fiberInner
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  simp

private lemma fiberInner_self_re_nonneg (n : ℕ) {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (x : M) (α : TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] E x) :
    0 ≤ (fiberInner n x α α).re := by
  rw [fiberInner_self_eq, Complex.ofReal_re]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma fiberInner_wedge_one_zero (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (x : M) (η : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ)
    (α : TangentSpace (𝓡 n) x [⋀^Fin 0]→ₗ[ℝ] E x) (hk : 1 + 0 = 1) :
    (fiberInner n x ((wedgeAt η α).domDomCongr (finCongr hk))
      ((wedgeAt η α).domDomCongr (finCongr hk))).re =
      normSq1 n x η * ‖α Fin.elim0‖ ^ 2 := by
  rw [fiberInner_self_eq, Complex.ofReal_re, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  unfold normSq1
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  set m := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun i => ?_
  simp only [AlternatingMap.domDomCongr_apply, wedgeAt_one_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Equiv.funUnique_apply]
  rfl

private lemma fiberInner_wedge_one_le (n : ℕ) {q k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (x : M) (η : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ)
    (α : TangentSpace (𝓡 n) x [⋀^Fin q]→ₗ[ℝ] E x) (hk : 1 + q = k) :
    (fiberInner n x ((wedgeAt η α).domDomCongr (finCongr hk))
      ((wedgeAt η α).domDomCongr (finCongr hk))).re ≤
      (k : ℝ) * normSq1 n x η * (fiberInner n x α α).re := by
  subst hk
  rw [fiberInner_self_eq, fiberInner_self_eq, Complex.ofReal_re, Complex.ofReal_re]
  unfold normSq1
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  set m := Module.finrank ℝ (TangentSpace (𝓡 n) x)
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  set Sη : ℝ := ∑ t : Fin m, (η (fun _ => b t)) ^ 2
  set Sα : ℝ := ∑ g : Fin q → Fin m, ‖α (fun j => b (g j))‖ ^ 2
  have hmain : (∑ i : Fin (1 + q) → Fin m,
      ‖((wedgeAt η α).domDomCongr (finCongr rfl)) (fun j => b (i j))‖ ^ 2) ≤
      ((q + 1 : ℝ) ^ 2) * Sη * Sα := by
    have hpt : ∀ i : Fin (1 + q) → Fin m,
        ‖((wedgeAt η α).domDomCongr (finCongr rfl)) (fun j => b (i j))‖ ^ 2 ≤
        (q + 1 : ℝ) * ∑ a : Fin (q + 1),
          (η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))) ^ 2 *
          ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖ ^ 2 := fun i => by
      simp only [AlternatingMap.domDomCongr_apply, finCongr_refl]
      rw [wedgeAt_one_apply]
      have htri : ‖∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) •
          (η (fun _ => b (i (finCongr (Nat.add_comm q 1) a))) •
            α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j)))))‖ ≤
          ∑ a : Fin (q + 1),
            |η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))| *
            ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        have h1 : |((-1 : ℤ) ^ (a : ℕ) : ℤ)| = 1 := abs_neg_one_pow a
        rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1' : |(((-1 : ℤ) ^ (a : ℕ) : ℤ) : ℝ)| = 1 := by exact_mod_cast h1
        rw [h1', one_mul]
      have hsq1 : ‖∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) •
          (η (fun _ => b (i (finCongr (Nat.add_comm q 1) a))) •
            α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j)))))‖ ^ 2 ≤
          (∑ a : Fin (q + 1),
            |η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))| *
            ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      refine hsq1.trans ?_
      set term : Fin (q + 1) → ℝ := fun a =>
        |η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))| *
          ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖
      have hdiff_nn : 0 ≤ ∑ a : Fin (q + 1), ∑ c : Fin (q + 1), (term a - term c) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_cs : (∑ a : Fin (q + 1), ∑ c : Fin (q + 1), (term a - term c) ^ 2) =
          2 * ((q + 1 : ℝ) * (∑ a : Fin (q + 1), term a ^ 2) - (∑ a : Fin (q + 1), term a) ^ 2) := by
        have hsub : ∀ a : Fin (q + 1), (∑ c : Fin (q + 1), (term a - term c) ^ 2) =
            (q + 1 : ℝ) * term a ^ 2 - 2 * term a * (∑ c : Fin (q + 1), term c) +
              (∑ c : Fin (q + 1), term c ^ 2) := fun a => by
          have : ∀ c : Fin (q + 1), (term a - term c) ^ 2 =
              term a ^ 2 - (2 * term a) * term c + term c ^ 2 := fun c => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have hsub' : ∀ a : Fin (q + 1), (∑ c : Fin (q + 1), (term a - term c) ^ 2) =
            (q + 1 : ℝ) * term a ^ 2 - (2 * ∑ c : Fin (q + 1), term c) * term a +
              (∑ c : Fin (q + 1), term c ^ 2) := fun a => by rw [hsub a]; ring
        simp_rw [hsub', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hle_cs : (∑ a : Fin (q + 1), term a) ^ 2 ≤
          (q + 1 : ℝ) * ∑ a : Fin (q + 1), term a ^ 2 := by linarith
      simpa [term, mul_pow, sq_abs] using hle_cs
    calc (∑ i : Fin (1 + q) → Fin m,
            ‖((wedgeAt η α).domDomCongr (finCongr rfl)) (fun j => b (i j))‖ ^ 2)
        ≤ ∑ i : Fin (1 + q) → Fin m, (q + 1 : ℝ) * ∑ a : Fin (q + 1),
            (η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))) ^ 2 *
            ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (q + 1 : ℝ) * ∑ a : Fin (q + 1), ∑ i : Fin (1 + q) → Fin m,
            (η (fun _ => b (i (finCongr (Nat.add_comm q 1) a)))) ^ 2 *
            ‖α (fun j => b (i (finCongr (Nat.add_comm q 1) (a.succAbove j))))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (q + 1 : ℝ) * ∑ _a : Fin (q + 1), Sη * Sα := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          let splitEq : (Fin (1 + q) → Fin m) ≃ Fin m × (Fin q → Fin m) :=
            (Equiv.arrowCongr (finCongr (Nat.add_comm 1 q)) (Equiv.refl (Fin m))).trans
              (Fin.insertNthEquiv (fun _ : Fin (q + 1) => Fin m) a).symm
          rw [← Equiv.sum_comp splitEq.symm, Fintype.sum_prod_type]
          dsimp [Sη, Sα]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          have h0 : splitEq.symm (t, g) (finCongr (Nat.add_comm q 1) a) = t := by
            simp [splitEq]
          have h1 : (fun j => b (splitEq.symm (t, g) (finCongr (Nat.add_comm q 1) (a.succAbove j)))) =
              (fun j => b (g j)) := by
            ext j
            simp [splitEq]
          rw [h0, h1]
      _ = ((q + 1 : ℝ) ^ 2) * Sη * Sα := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have hfac : ((1 + q).factorial : ℝ) = ((q + 1 : ℝ)) * (q.factorial : ℝ) := by
    rw [Nat.add_comm 1 q, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    rfl
  have hq1 : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  have hqf : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  rw [hfac, mul_inv]
  calc ((q + 1 : ℝ)⁻¹ * (q.factorial : ℝ)⁻¹) *
        (∑ i : Fin (1 + q) → Fin m,
          ‖((wedgeAt η α).domDomCongr (finCongr rfl)) (fun j => b (i j))‖ ^ 2)
      ≤ ((q + 1 : ℝ)⁻¹ * (q.factorial : ℝ)⁻¹) * (((q + 1 : ℝ) ^ 2) * Sη * Sα) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ((1 + q : ℕ) : ℝ) * Sη * ((q.factorial : ℝ)⁻¹ * Sα) := by
        have hq1' : ((q : ℝ) + 1) ≠ 0 := hq1.ne'
        have hqf' : (q.factorial : ℝ) ≠ 0 := hqf.ne'
        push_cast
        field_simp
        ring

/-! ### 3. Local Riemannian geometry, volume finiteness, and continuity of fiber norms -/

private lemma contMDiffOn_atlas {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source :=
  contMDiffOn_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)

private lemma contMDiffOn_atlas_symm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target :=
  contMDiffOn_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)

private lemma coordBasis_bijective {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ e.target) :
    (mfderiv (𝓡 n) (𝓡 n) e.symm u).comp (mfderiv (𝓡 n) (𝓡 n) e (e.symm u)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) (e.symm u)) ∧
    (mfderiv (𝓡 n) (𝓡 n) e (e.symm u)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm u) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) u) := by
  have hx : e.symm u ∈ e.source := e.map_target hu
  have hde : MDifferentiableAt (𝓡 n) (𝓡 n) e (e.symm u) :=
    (contMDiffOn_atlas he).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) _ hx |>.mdifferentiableAt
      (e.open_source.mem_nhds hx)
  have hds : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm u :=
    (contMDiffOn_atlas_symm he).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) _ hu
      |>.mdifferentiableAt (e.open_target.mem_nhds hu)
  constructor
  · have h1 : mfderiv (𝓡 n) (𝓡 n) (e.symm ∘ e) (e.symm u) =
        (mfderiv (𝓡 n) (𝓡 n) e.symm u).comp (mfderiv (𝓡 n) (𝓡 n) e (e.symm u)) := by
      have hds' : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e (e.symm u)) := by
        rwa [e.right_inv hu]
      have hc := mfderiv_comp (e.symm u) hds' hde
      rwa [e.right_inv hu] at hc
    have h2 : e.symm ∘ e =ᶠ[𝓝 (e.symm u)] id := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact e.left_inv hy
    rw [← h1, h2.mfderiv_eq, mfderiv_id]
  · have h1 : mfderiv (𝓡 n) (𝓡 n) (e ∘ e.symm) u =
        (mfderiv (𝓡 n) (𝓡 n) e (e.symm u)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm u) :=
      mfderiv_comp u hde hds
    have h2 : e ∘ e.symm =ᶠ[𝓝 u] id := by
      filter_upwards [e.open_target.mem_nhds hu] with w hw
      exact e.right_inv hw
    rw [← h1, h2.mfderiv_eq, mfderiv_id]

private lemma metricMatrix_posDef {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ e.target) :
    (metricMatrix e u).PosDef := by
  have hinv := (coordBasis_bijective he hu).2
  have hherm : (metricMatrix e u).IsHermitian := by
    show (metricMatrix e u).conjTranspose = metricMatrix e u
    funext i j
    exact @real_inner_comm (TangentSpace (𝓡 n) (e.symm u)) _ _
      (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single j 1))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun c hc => ?_
  · set w : TangentSpace (𝓡 n) (e.symm u) :=
      ∑ i : Fin n, c i • mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single i 1)
    have hdot : dotProduct (star c) ((metricMatrix e u).mulVec c) =
        @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _ w w := by
      simp only [w, star_trivial, dotProduct, Matrix.mulVec, metricMatrix, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [@real_inner_comm (TangentSpace (𝓡 n) (e.symm u)) _ _
        (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single j 1))]
      ring
    rw [hdot, real_inner_self_pos]
    intro hw
    set zc : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, c i • EuclideanSpace.single i (1 : ℝ)
    set Ls : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) (e.symm u) :=
      mfderiv (𝓡 n) (𝓡 n) e.symm u
    set Le : TangentSpace (𝓡 n) (e.symm u) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) e (e.symm u)
    have hsum : w = Ls zc := by
      have hm := map_sum Ls (fun i : Fin n => c i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
      rw [hm]
      exact Finset.sum_congr rfl fun i _ => (Ls.map_smul (c i) _).symm
    rw [hsum] at hw
    have happ : Le (Ls zc) = 0 := by rw [hw, map_zero]
    have hid : Le (Ls zc) = zc := congrArg (fun F => F zc) hinv
    rw [hid] at happ
    apply hc
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) happ
    have hval : zc.ofLp i = c i := by
      simp [zc, PiLp.ofLp_single, Pi.single_apply]
    simpa [hval] using hi

private lemma continuousOn_metricMatrix {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContinuousOn (metricMatrix e) e.target := by
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target :=
    contMDiffOn_atlas_symm he
  have hvec : ∀ a : Fin n, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun u : EuclideanSpace ℝ (Fin n) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm u)
          (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single a 1))) e.target := fun a u hu => by
    have hcs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm u :=
      (hs u hu).contMDiffAt (e.open_target.mem_nhds hu)
    have hsec_at : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
        (fun w => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm w)
          (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1))) u := by
      set x₀ := e.symm u
      set e' := chartAt (EuclideanSpace ℝ (Fin n)) x₀
      have he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x₀
      have hx₀ : x₀ ∈ e'.source := mem_chart_source _ x₀
      have hW : e.target ∩ e.symm ⁻¹' e'.source ∈ 𝓝 u :=
        (e.continuousOn_invFun.isOpen_inter_preimage e.open_target e'.open_source).mem_nhds
          ⟨hu, hx₀⟩
      have hloc : ContDiffAt ℝ ∞ (e' ∘ e.symm) u :=
        contMDiffAt_iff_contDiffAt.1
          (((contMDiffOn_atlas he' x₀ hx₀).contMDiffAt (e'.open_source.mem_nhds hx₀)).comp u hcs)
      have hfd : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun w => fderiv ℝ (e' ∘ e.symm) w (EuclideanSpace.single a 1)) u :=
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace.single a 1)).contDiff.contDiffAt.comp u
            (hloc.fderiv_right (by simp))).contMDiffAt)
      have htriv : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun w => (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
            (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm w)
              (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)))).2) u := by
        refine hfd.congr_of_eventuallyEq ?_
        filter_upwards [hW] with w ⟨hwt, hws⟩
        have hde' : MDifferentiableAt (𝓡 n) (𝓡 n) e' (e.symm w) :=
          ((contMDiffOn_atlas he' (e.symm w) hws).contMDiffAt
            (e'.open_source.mem_nhds hws)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
        have hds' : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm w :=
          ((hs w hwt).contMDiffAt (e.open_target.mem_nhds hwt)).mdifferentiableAt
            (by simp : (∞ : ℕ∞ω) ≠ 0)
        have hch := congrArg (fun F => F (EuclideanSpace.single a 1)) (mfderiv_comp w hde' hds')
        rw [mfderiv_eq_fderiv] at hch
        have htr : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
            (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm w)
              (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)))).2 =
            mfderiv (𝓡 n) (𝓡 n) e' (e.symm w)
              (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)) := by
          have h1 : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀
              (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (e.symm w)
                (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)))).2 =
              fderiv ℝ (e' ∘ (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm w)).symm)
                (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm w) (e.symm w))
                (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)) := by
            simp only [TangentBundle.trivializationAt_apply, OpenPartialHomeomorph.extend_coe,
              modelWithCornersSelf_coe, range_id, fderivWithin_univ]
            rfl
          have h2 : mfderiv (𝓡 n) (𝓡 n) e' (e.symm w)
              (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)) =
              fderiv ℝ (e' ∘ (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm w)).symm)
                (chartAt (EuclideanSpace ℝ (Fin n)) (e.symm w) (e.symm w))
                (mfderiv (𝓡 n) (𝓡 n) e.symm w (EuclideanSpace.single a 1)) := by
            simp only [mfderiv, hde', ↓reduceIte, writtenInExtChartAt, range_id,
              fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend_coe,
              modelWithCornersSelf_coe]
            rfl
          exact h1.trans h2.symm
        exact htr.trans hch.symm
      exact Bundle.contMDiffAt_totalSpace.2 ⟨hcs, htriv⟩
    exact hsec_at.contMDiffWithinAt
  have hinn : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
      (fun u => @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _
        (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single i 1))
        (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single j 1))) e.target :=
    ContMDiffOn.inner_bundle (F := EuclideanSpace ℝ (Fin n))
      (E := fun x : M => TangentSpace (𝓡 n) x) (hvec i) (hvec j)
  exact hinn.continuousOn

private lemma continuousOn_det {n : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {A : X → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun x => (A x).det) s := by
  have hentry : ∀ i j : Fin n, ContinuousOn (fun x => A x i j) s := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)
  simp_rw [Matrix.det_apply']
  refine continuousOn_finsetSum _ fun σ _ => ?_
  exact continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hentry (σ i) i)

private lemma continuousOn_metricMatrix_inv {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContinuousOn (fun u => (metricMatrix e u)⁻¹) e.target := by
  have hG := continuousOn_metricMatrix he
  have hdet : ContinuousOn (fun u => ((metricMatrix e u).det)⁻¹) e.target :=
    (continuousOn_det hG).inv₀ fun u hu => (metricMatrix_posDef he hu).det_pos.ne'
  have hadj : ContinuousOn (fun u => (metricMatrix e u).adjugate) e.target := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp_rw [Matrix.adjugate_apply]
    refine continuousOn_det (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_)
    simp_rw [Matrix.updateRow_apply]
    by_cases haj : a = j
    · subst haj; simp only [↓reduceIte]; exact continuousOn_const
    · simp only [if_neg haj]
      exact (continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hG)
  refine (hdet.smul hadj).congr fun u _ => ?_
  simp [Matrix.inv_def]

private lemma fiberInner_coord_eq {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ e.target)
    (α : TangentSpace (𝓡 n) (e.symm u) [⋀^Fin k]→ₗ[ℝ] E (e.symm u)) :
    fiberInner n (e.symm u) α α =
      ((k.factorial : ℂ)⁻¹) *
        ∑ a : Fin k → Fin n, ∑ a' : Fin k → Fin n,
          (((∏ j : Fin k, ((metricMatrix e u)⁻¹) (a j) (a' j) : ℝ) : ℂ) *
            @inner ℂ (E (e.symm u)) _
              (α (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1)))
              (α (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1)))) := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) (e.symm u)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hfr : Module.finrank ℝ (TangentSpace (𝓡 n) (e.symm u)) = n :=
    finrank_euclideanSpace_fin
  set b0 := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (e.symm u))
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (e.symm u)) :=
    b0.reindex (finCongr hfr)
  have hbij := coordBasis_bijective he hu
  set L := mfderiv (𝓡 n) (𝓡 n) e.symm u
  set Linv := mfderiv (𝓡 n) (𝓡 n) e (e.symm u)
  set v : Fin n → TangentSpace (𝓡 n) (e.symm u) := fun a => L (EuclideanSpace.single a 1)
  let tf : Fin n → Fin n → ℝ := fun ℓ a =>
    (Linv (b ℓ) : EuclideanSpace ℝ (Fin n)).ofLp a
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of tf
  have hb_exp : ∀ ℓ : Fin n, b ℓ = ∑ a : Fin n, tf ℓ a • v a := fun ℓ => by
    have hsum : (Linv (b ℓ) : EuclideanSpace ℝ (Fin n)) =
        ∑ a : Fin n, tf ℓ a • EuclideanSpace.single a (1 : ℝ) := by
      refine PiLp.ext fun a => ?_
      simp [tf, PiLp.ofLp_single, Pi.single_apply]
    calc b ℓ = L (Linv (b ℓ)) := (congrArg (fun F => F (b ℓ)) hbij.1).symm
      _ = L (∑ a : Fin n, tf ℓ a • EuclideanSpace.single a (1 : ℝ)) := congrArg L hsum
      _ = ∑ a : Fin n, L (tf ℓ a • EuclideanSpace.single a (1 : ℝ)) :=
          map_sum L (fun a : Fin n => tf ℓ a • EuclideanSpace.single a (1 : ℝ)) Finset.univ
      _ = ∑ a : Fin n, tf ℓ a • v a :=
          Finset.sum_congr rfl fun a _ => L.map_smul (tf ℓ a) _
  have hTGT : T * metricMatrix e u * T.transpose = 1 := by
    ext ℓ₁ ℓ₂
    have h2 : @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _ (b ℓ₁) (b ℓ₂) =
        if ℓ₁ = ℓ₂ then (1 : ℝ) else 0 := by
      by_cases h : ℓ₁ = ℓ₂
      · subst h; simp [b.orthonormal.1 ℓ₁]
      · simp [h, b.orthonormal.2 h]
    rw [hb_exp ℓ₁, hb_exp ℓ₂] at h2
    rw [sum_inner] at h2
    have h2' : ∑ a₁ : Fin n, tf ℓ₁ a₁ * ∑ a₂ : Fin n, tf ℓ₂ a₂ *
        @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _ (v a₁) (v a₂) =
        if ℓ₁ = ℓ₂ then (1 : ℝ) else 0 := by
      rw [← h2]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc]
    rw [Matrix.one_apply, ← h2']
    calc ∑ a₂ : Fin n, (∑ a₁ : Fin n, T ℓ₁ a₁ * metricMatrix e u a₁ a₂) * T ℓ₂ a₂
        = ∑ a₂ : Fin n, ∑ a₁ : Fin n, (T ℓ₁ a₁ * metricMatrix e u a₁ a₂) * T ℓ₂ a₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ a₁ : Fin n, ∑ a₂ : Fin n, (T ℓ₁ a₁ * metricMatrix e u a₁ a₂) * T ℓ₂ a₂ :=
          Finset.sum_comm
      _ = ∑ a₁ : Fin n, tf ℓ₁ a₁ * ∑ a₂ : Fin n, tf ℓ₂ a₂ *
            @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _ (v a₁) (v a₂) := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          simp only [T, Matrix.of_apply, metricMatrix, v, L]
          ring
  have hTT : T.transpose * T = (metricMatrix e u)⁻¹ := by
    have hGpos := metricMatrix_posDef he hu
    have hGunit : IsUnit (metricMatrix e u).det := hGpos.det_pos.ne'.isUnit
    have hTinv : T.transpose * (T * metricMatrix e u) = 1 :=
      mul_eq_one_comm.mp hTGT
    calc T.transpose * T
        = (T.transpose * T) * (metricMatrix e u * (metricMatrix e u)⁻¹) := by
          rw [Matrix.mul_nonsing_inv (metricMatrix e u) hGunit, Matrix.mul_one]
      _ = (T.transpose * (T * metricMatrix e u)) * (metricMatrix e u)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (metricMatrix e u)⁻¹ := by rw [hTinv, Matrix.one_mul]
  have hα_exp : ∀ i : Fin k → Fin n,
      α (fun j => b (i j)) =
        ∑ a : Fin k → Fin n, (∏ j : Fin k, tf (i j) (a j)) • α (fun j => v (a j)) := fun i => by
    have hfun : (fun j : Fin k => b (i j)) = (fun j => ∑ a : Fin n, tf (i j) a • v a) := by
      ext j; exact hb_exp (i j)
    change α.toMultilinearMap (fun j => b (i j)) = _
    rw [hfun, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact α.map_smul_univ (fun j => tf (i j) (a j)) (fun j => v (a j))
  unfold fiberInner
  dsimp only
  congr 1
  have hsum_b : (∑ i : Fin k → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) (e.symm u))),
      @inner ℂ (E (e.symm u)) _ (α (fun j => b0 (i j))) (α (fun j => b0 (i j)))) =
      ∑ i : Fin k → Fin n,
        @inner ℂ (E (e.symm u)) _ (α (fun j => b (i j))) (α (fun j => b (i j))) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr hfr)) _ _ fun i => ?_
    simp [b, OrthonormalBasis.reindex_apply]
  rw [hsum_b]
  have hexp2 : ∀ i : Fin k → Fin n,
      @inner ℂ (E (e.symm u)) _ (α (fun j => b (i j))) (α (fun j => b (i j))) =
        ∑ a : Fin k → Fin n, ∑ a' : Fin k → Fin n,
          (((∏ j : Fin k, (tf (i j) (a j) * tf (i j) (a' j)) : ℝ) : ℂ) *
            @inner ℂ (E (e.symm u)) _ (α (fun j => v (a j))) (α (fun j => v (a' j)))) := fun i => by
    rw [hα_exp i, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hrsmul : ∀ (c : ℝ) (w : E (e.symm u)), c • w = (c : ℂ) • w := fun c w =>
      (algebraMap_smul ℂ c w).symm
    rw [hrsmul, hrsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  simp_rw [hexp2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  let Fp : Fin k → Fin n → ℝ := fun j ℓ => tf ℓ (a j) * tf ℓ (a' j)
  change (∑ i : Fin k → Fin n, ∏ j : Fin k, Fp j (i j)) = _
  rw [← Fintype.prod_sum Fp]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hentry := congrFun (congrFun hTT (a j)) (a' j)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, T] using hentry

private lemma normSq1_coord_eq {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ e.target)
    (η : TangentSpace (𝓡 n) (e.symm u) [⋀^Fin 1]→L[ℝ] ℝ) :
    normSq1 n (e.symm u) η =
      ∑ a : Fin n, ∑ a' : Fin n,
        ((metricMatrix e u)⁻¹) a a' *
          η (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single a 1)) *
          η (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single a' 1)) := by
  let Econst : M → Type := fun _ => ℂ
  let α : TangentSpace (𝓡 n) (e.symm u) [⋀^Fin 1]→ₗ[ℝ] Econst (e.symm u) :=
    (Algebra.linearMap ℝ ℂ).compAlternatingMap η.toAlternatingMap
  have h1 := congrArg Complex.re (fiberInner_coord_eq (E := Econst) he hu α)
  have h2 : (fiberInner n (E := Econst) (e.symm u) α α).re = normSq1 n (e.symm u) η := by
    rw [fiberInner_self_eq, Complex.ofReal_re, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    unfold normSq1
    let : FiniteDimensional ℝ (TangentSpace (𝓡 n) (e.symm u)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun i => ?_
    set b0 := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (e.symm u))
    have hv : α (fun j => b0 (i j)) = ((η (fun _ => b0 (i 0)) : ℝ) : ℂ) := by
      have hf : (fun j : Fin 1 => b0 (i j)) = (fun _ : Fin 1 => b0 (i 0)) :=
        funext fun j => congrArg (b0 ∘ i) (Subsingleton.elim j 0)
      change Algebra.linearMap ℝ ℂ (η (fun j => b0 (i j))) = _
      rw [hf]; rfl
    change ‖α (fun j => b0 (i j))‖ ^ 2 = (η (fun _ => b0 (i 0))) ^ 2
    rw [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← h2, h1, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Complex.re_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun a => ?_
  rw [Complex.re_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun a' => ?_
  simp only [Fin.prod_univ_one, Equiv.funUnique_apply]
  set r1 : ℝ := η (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a 0) 1))
  set r2 : ℝ := η (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' 0) 1))
  set gij : ℝ := (metricMatrix e u)⁻¹ (a 0) (a' 0)
  have h1c : α (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a 0) 1)) = (r1 : ℂ) := by
    change Algebra.linearMap ℝ ℂ r1 = (r1 : ℂ); rfl
  have h2c : α (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' 0) 1)) = (r2 : ℂ) := by
    change Algebra.linearMap ℝ ℂ r2 = (r2 : ℂ); rfl
  have hic : @inner ℂ ℂ _ (r1 : ℂ) (r2 : ℂ) = ((r1 * r2 : ℝ) : ℂ) := by simp [mul_comm]
  have hfa : (fun j : Fin 1 => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1)) =
      (fun _ : Fin 1 => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a 0) 1)) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  have hfa' : (fun j : Fin 1 => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1)) =
      (fun _ : Fin 1 => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' 0) 1)) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  rw [hfa, hfa', h1c, h2c, hic, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact (mul_assoc gij r1 r2).symm

private lemma continuous_fiberInner_self {n r k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (hHerm : IsSmoothHermitianBundle n r E)
    {s : BundleForm n E k} (hs : IsSmoothBundleForm n r s) :
    Continuous (fun x : M => fiberInner n x (s x) (s x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source _ x₀
  have hu₀ : e x₀ ∈ e.target := e.map_source hx₀
  set Z := trivializationAt (EuclideanSpace ℂ (Fin r)) E x₀
  have hZ₀ : x₀ ∈ Z.baseSet := mem_baseSet_trivializationAt _ _ x₀
  set U : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' Z.baseSet
  have hU_open : IsOpen U :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target Z.open_baseSet
  have huU : e x₀ ∈ U := ⟨hu₀, by simpa [e.left_inv hx₀] using hZ₀⟩
  have hGinv : ContinuousOn (fun u => (metricMatrix e u)⁻¹) U :=
    (continuousOn_metricMatrix_inv he).mono inter_subset_left
  have hcomp_cont : ContinuousOn (fun u => fiberInner n (e.symm u) (s (e.symm u)) (s (e.symm u)))
      U := by
    have hinner_pair : ∀ a a' : Fin k → Fin n, ContinuousOn
        (fun u => @inner ℂ (E (e.symm u)) _
          (s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1)))
          (s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1))))
        U := fun a a' => by
      set fa := fun u => Z.continuousLinearMapAt ℂ (e.symm u)
        (s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1)))
      set fb := fun u => Z.continuousLinearMapAt ℂ (e.symm u)
        (s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1)))
      have hfa : ContinuousOn fa U := (hs e he x₀ (fun j => EuclideanSpace.single (a j) 1)).continuousOn
      have hfb : ContinuousOn fb U := (hs e he x₀ (fun j => EuclideanSpace.single (a' j) 1)).continuousOn
      have hbasis : ∀ p q : Fin r, ContinuousOn
          (fun u => @inner ℂ (E (e.symm u)) _
            (Z.symmL ℂ (e.symm u) (EuclideanSpace.single p 1))
            (Z.symmL ℂ (e.symm u) (EuclideanSpace.single q 1))) U := fun p q =>
        (hHerm Z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)).continuousOn.comp
          (e.continuousOn_invFun.mono inter_subset_left) (fun _ hu => hu.2)
      have hsum_cont : ContinuousOn (fun u =>
          ∑ p : Fin r, ∑ q : Fin r, starRingEnd ℂ (fa u p) * (fb u q) *
            @inner ℂ (E (e.symm u)) _
              (Z.symmL ℂ (e.symm u) (EuclideanSpace.single p 1))
              (Z.symmL ℂ (e.symm u) (EuclideanSpace.single q 1))) U := by
        refine continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ => ?_
        have hpa : ContinuousOn (fun u => starRingEnd ℂ (fa u p)) U :=
          Complex.continuous_conj.comp_continuousOn
            ((PiLp.continuous_apply 2 _ p).comp_continuousOn hfa)
        have hqb : ContinuousOn (fun u => fb u q) U :=
          (PiLp.continuous_apply 2 _ q).comp_continuousOn hfb
        exact (hpa.mul hqb).mul (hbasis p q)
      refine hsum_cont.congr fun u hu => ?_
      have hrec : ∀ w : E (e.symm u),
          w = ∑ p : Fin r, (Z.continuousLinearMapAt ℂ (e.symm u) w p) •
            Z.symmL ℂ (e.symm u) (EuclideanSpace.single p 1) := fun w => by
        have h1 : Z.symmL ℂ (e.symm u) (Z.continuousLinearMapAt ℂ (e.symm u) w) = w :=
          Z.symmL_continuousLinearMapAt hu.2 w
        have h2 : Z.continuousLinearMapAt ℂ (e.symm u) w =
            ∑ p : Fin r, (Z.continuousLinearMapAt ℂ (e.symm u) w p) •
              EuclideanSpace.single p (1 : ℂ) := by
          refine PiLp.ext fun p => ?_
          simp [PiLp.ofLp_single, Pi.single_apply]
        conv_lhs => rw [← h1, h2]
        simp [map_sum, map_smul]
      set wa : E (e.symm u) :=
        s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1))
      set wb : E (e.symm u) :=
        s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1))
      change @inner ℂ (E (e.symm u)) _ wa wb = _
      rw [hrec wa, hrec wb, sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    have hrhs : ContinuousOn (fun u =>
        ((k.factorial : ℂ)⁻¹) *
          ∑ a : Fin k → Fin n, ∑ a' : Fin k → Fin n,
            (((∏ j : Fin k, ((metricMatrix e u)⁻¹) (a j) (a' j) : ℝ) : ℂ) *
              @inner ℂ (E (e.symm u)) _
                (s (e.symm u) (fun j =>
                  mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a j) 1)))
                (s (e.symm u) (fun j =>
                  mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single (a' j) 1))))) U := by
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun a' _ => ?_)
      have hprod : ContinuousOn
          (fun u => ((∏ j : Fin k, ((metricMatrix e u)⁻¹) (a j) (a' j) : ℝ) : ℂ)) U :=
        Complex.continuous_ofReal.comp_continuousOn (continuousOn_finsetProd _ fun j _ =>
          (continuous_apply (a' j)).comp_continuousOn ((continuous_apply (a j)).comp_continuousOn hGinv))
      exact hprod.mul (hinner_pair a a')
    exact hrhs.congr fun u hu => fiberInner_coord_eq he hu.1 (s (e.symm u))
  have hat : ContinuousAt (fun u => fiberInner n (e.symm u) (s (e.symm u)) (s (e.symm u))) (e x₀) :=
    hcomp_cont.continuousAt (hU_open.mem_nhds huU)
  have he_at : ContinuousAt e x₀ := e.continuousOn.continuousAt (e.open_source.mem_nhds hx₀)
  refine (hat.comp he_at).congr ?_
  filter_upwards [e.open_source.mem_nhds hx₀] with x hx
  exact congrArg (fun y => fiberInner n y (s y) (s y)) (e.left_inv hx)

private lemma isFiniteMeasure_of_riemannianVolume {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {μ : Measure M} (hμ : IsRiemannianVolume n μ) :
    IsFiniteMeasure μ := by
  constructor
  have hball : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ μ V < ⊤ := fun x => by
    set e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
    have hx : x ∈ e.source := mem_chart_source _ x
    have hu : e x ∈ e.target := e.map_source hx
    obtain ⟨r, hr, hcb⟩ := Metric.isOpen_iff.1 e.open_target (e x) hu
    have hr2 : 0 < r / 2 := half_pos hr
    have hK_sub : Metric.closedBall (e x) (r / 2) ⊆ e.target :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hcb
    set B := Metric.ball (e x) (r / 2)
    have hB_sub : B ⊆ e.target := Metric.ball_subset_closedBall.trans hK_sub
    set V := e.source ∩ e ⁻¹' B
    have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxV : x ∈ V := ⟨hx, Metric.mem_ball_self hr2⟩
    refine ⟨V, hV_open, hxV, ?_⟩
    have hV_sub : V ⊆ e.source := inter_subset_left
    have hμV : μ V = (μ.restrict e.source) V := by
      rw [Measure.restrict_apply hV_open.measurableSet, inter_eq_self_of_subset_left hV_sub]
    have haem_e : AEMeasurable e.symm
        ((volume.restrict e.target).withDensity
          (fun u => ENNReal.ofReal (Real.sqrt (metricMatrix e u).det))) :=
      (e.continuousOn_invFun.aemeasurable e.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [hμV, hμ e he, Measure.map_apply_of_aemeasurable haem_e hV_open.measurableSet]
    have hpre : e.symm ⁻¹' V ∩ e.target = B := by
      ext u
      constructor
      · rintro ⟨⟨_, huB⟩, hut⟩
        simpa [e.right_inv hut] using huB
      · intro huB
        have hut := hB_sub huB
        refine ⟨⟨e.map_target hut, ?_⟩, hut⟩
        simpa [e.right_inv hut] using huB
    set ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun u => Real.sqrt (metricMatrix e u).det
    have hρ_cont : ContinuousOn ρ (Metric.closedBall (e x) (r / 2)) :=
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_det (continuousOn_metricMatrix he))).mono hK_sub
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) (r / 2)).exists_bound_of_continuousOn hρ_cont
    have hpre_meas : MeasurableSet (e.symm ⁻¹' V ∩ e.target) := by
      rw [hpre]; exact Metric.isOpen_ball.measurableSet
    have hwd : ((volume.restrict e.target).withDensity (fun u => ENNReal.ofReal (ρ u)))
        (e.symm ⁻¹' V) = ∫⁻ u in B, ENNReal.ofReal (ρ u) ∂volume := by
      calc ((volume.restrict e.target).withDensity (fun u => ENNReal.ofReal (ρ u))) (e.symm ⁻¹' V)
          = ((volume.restrict e.target).withDensity (fun u => ENNReal.ofReal (ρ u)))
              (e.symm ⁻¹' V ∩ e.target) := by
            refine measure_congr ?_
            have hae : ∀ᵐ u ∂(volume.restrict e.target), u ∈ e.target :=
              ae_restrict_mem e.open_target.measurableSet
            filter_upwards [(withDensity_absolutelyContinuous _ _) hae] with u hut
            exact propext ⟨fun h => ⟨h, hut⟩, fun h => h.1⟩
        _ = ∫⁻ u in e.symm ⁻¹' V ∩ e.target, ENNReal.ofReal (ρ u) ∂(volume.restrict e.target) :=
            withDensity_apply _ hpre_meas
        _ = ∫⁻ u in B, ENNReal.ofReal (ρ u) ∂volume := by
            rw [Measure.restrict_restrict hpre_meas, inter_assoc, inter_self, hpre]
    rw [hwd]
    calc ∫⁻ u in B, ENNReal.ofReal (ρ u) ∂volume
        ≤ ∫⁻ _u in B, ENNReal.ofReal (max C 0) ∂volume := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u huB => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have := hC u (Metric.ball_subset_closedBall huB)
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans (this.trans (le_max_left _ _))
      _ = ENNReal.ofReal (max C 0) * volume B := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  choose V hV_open hxV hμV using hball
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  calc μ univ ≤ μ (⋃ x ∈ F, V x) := measure_mono hF
    _ ≤ ∑ x ∈ F, μ (V x) := measure_biUnion_finset_le F V
    _ < ⊤ := ENNReal.sum_lt_top.2 fun x _ => hμV x

/-! ### 4. Scalar `0`-forms, exterior derivatives, and uniform operator-norm bound -/

private noncomputable def zeroForm (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) : ScalarForm n M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x)

private lemma isSmoothForm_zeroForm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    IsSmoothForm (zeroForm n f) := by
  intro e he
  let L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin 0)).toLinearIsometry.toContinuousLinearMap
  have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
    have hm : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f ∘ e.symm) e.target :=
      hf.comp_contMDiffOn (contMDiffOn_atlas_symm he)
    exact contMDiffOn_iff_contDiffOn.1 hm
  exact (L.contDiff.comp_contDiffOn hfe).congr fun u _ => by ext w; rfl

private lemma extDerivForm_zeroForm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (x : M)
    (v : Fin 1 → TangentSpace (𝓡 n) x) :
    extDerivForm (zeroForm n f) x v = mfderiv (𝓡 n) 𝓘(ℝ) f x (v 0) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hu : e x ∈ e.target := e.map_source hx
  let L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin 0)).toLinearIsometry.toContinuousLinearMap
  have hfe_diff : DifferentiableAt ℝ (f ∘ e.symm) (e x) := by
    have hm : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (f ∘ e.symm) (e x) :=
      (hf (e.symm (e x))).comp (e x)
        ((contMDiffOn_atlas_symm he (e x) hu).contMDiffAt (e.open_target.mem_nhds hu))
    exact (contMDiffAt_iff_contDiffAt.1 hm).differentiableAt (by simp)
  have hpb : chartPullback e (zeroForm n f) = L ∘ (f ∘ e.symm) := by
    ext u w; rfl
  have hfd_comp : fderiv ℝ (chartPullback e (zeroForm n f)) (e x) =
      L.comp (fderiv ℝ (f ∘ e.symm) (e x)) := by
    rw [hpb]
    exact (L.hasFDerivAt.comp (e x) hfe_diff.hasFDerivAt).fderiv
  let wv : Fin (0 + 1) → EuclideanSpace ℝ (Fin n) := fun j => mfderiv (𝓡 n) (𝓡 n) e x (v j)
  have happ : extDerivForm (zeroForm n f) x v =
      extDeriv (chartPullback e (zeroForm n f)) (e x) wv := rfl
  have hex : extDeriv (chartPullback e (zeroForm n f)) (e x) wv =
      fderiv ℝ (f ∘ e.symm) (e x) (wv 0) := by
    unfold extDeriv
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one,
      Fin.val_zero, pow_zero, one_smul, hfd_comp]
    rfl
  rw [happ, hex]
  have hmd1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (f ∘ e.symm) (e x) := hfe_diff.mdifferentiableAt
  have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
    ((contMDiffOn_atlas he).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) x hx).mdifferentiableAt
      (e.open_source.mem_nhds hx)
  have hchain : mfderiv (𝓡 n) 𝓘(ℝ) ((f ∘ e.symm) ∘ e) x =
      (mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ e.symm) (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
    mfderiv_comp x hmd1 hmd2
  have hev : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [Function.comp_def, e.left_inv hy]
  rw [hev.mfderiv_eq] at hchain
  have hcv := congrArg (fun F => F (v 0)) hchain
  have hmf : (mfderiv (𝓡 n) 𝓘(ℝ) (f ∘ e.symm) (e x)) (wv 0) =
      fderiv ℝ (f ∘ e.symm) (e x) (wv 0) := by rw [mfderiv_eq_fderiv]; rfl
  exact hmf.symm.trans hcv.symm

private lemma isSmoothGradedForm_wedge_one {n r : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    {s : ∀ k : Fin (n + 1), BundleForm n E k} (hs : IsSmoothGradedForm n r s) :
    IsSmoothGradedForm n r (wedgeGraded (extDerivForm (zeroForm n f)) s) := by
  intro k e he x₀
  dsimp only
  set Z := trivializationAt (EuclideanSpace ℂ (Fin r)) E x₀
  intro v
  set U := e.target ∩ e.symm ⁻¹' Z.baseSet
  by_cases hk : 1 ≤ k.1
  · set q : ℕ := k.1 - 1
    have hkq : 1 + q = k.1 := Nat.add_sub_of_le hk
    have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_atlas_symm he))
    have hdf_dir : ∀ w : EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ ∞ (fun u => fderiv ℝ (f ∘ e.symm) u w) U := fun w => by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ e.symm)) e.target :=
        hfe.fderiv_of_isOpen e.open_target (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp_contDiffOn hfd).mono inter_subset_left
    have hsum : ContDiffOn ℝ ∞
        (fun u => ∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) •
          ((fderiv ℝ (f ∘ e.symm) u (v (finCongr (by omega : q + 1 = k.1) a)) : ℂ) •
            Z.continuousLinearMapAt ℂ (e.symm u)
              (s ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ (e.symm u)
                (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u
                  (v (finCongr (by omega : q + 1 = k.1) (a.succAbove j))))))) U := by
      refine ContDiffOn.sum fun a _ => ?_
      have h1 : ContDiffOn ℝ ∞ (fun u =>
          (fderiv ℝ (f ∘ e.symm) u (v (finCongr (by omega : q + 1 = k.1) a)) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (hdf_dir _)
      have h2 := hs ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ e he x₀
        (fun j => v (finCongr (by omega : q + 1 = k.1) (a.succAbove j)))
      have hmul : ContDiffOn ℝ ∞ (fun u =>
          (fderiv ℝ (f ∘ e.symm) u (v (finCongr (by omega : q + 1 = k.1) a)) : ℂ) •
            Z.continuousLinearMapAt ℂ (e.symm u)
              (s ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ (e.symm u)
                (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u
                  (v (finCongr (by omega : q + 1 = k.1) (a.succAbove j)))))) U :=
        h1.smul h2
      exact ((contDiffOn_const (c := (((-1 : ℤ) ^ (a : ℕ) : ℤ) : ℝ))).smul hmul).congr
        fun u _ => (Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (a : ℕ)) _).symm
    refine hsum.congr fun u hu => ?_
    have hw_eq : wedgeGraded (extDerivForm (zeroForm n f)) s k (e.symm u)
        (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v j)) =
        wedgeAt (extDerivForm (zeroForm n f) (e.symm u))
          (s ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ (e.symm u))
          (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v (finCongr hkq j))) := by
      simp [wedgeGraded, dif_pos hk]; rfl
    have hwa := wedgeAt_one_apply (extDerivForm (zeroForm n f) (e.symm u))
      (s ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ (e.symm u))
      (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v (finCongr hkq j)))
    have hsum_eq : Z.continuousLinearMapAt ℂ (e.symm u)
        (wedgeGraded (extDerivForm (zeroForm n f)) s k (e.symm u)
          (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v j))) =
        ∑ a : Fin (q + 1), (-1 : ℤ) ^ (a : ℕ) •
          Z.continuousLinearMapAt ℂ (e.symm u)
            (extDerivForm (zeroForm n f) (e.symm u)
              (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u (v (finCongr hkq (finCongr (Nat.add_comm q 1) a)))) •
              s ⟨q, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ (e.symm u)
                (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u
                  (v (finCongr hkq (finCongr (Nat.add_comm q 1) (a.succAbove j)))))) := by
      rw [hw_eq, hwa, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul _ _ _
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hds : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm u :=
      ((contMDiffOn_atlas_symm he).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) u hu.1).mdifferentiableAt
        (e.open_target.mem_nhds hu.1)
    set va := v (finCongr (by omega : q + 1 = k.1) a)
    have hsc : extDerivForm (zeroForm n f) (e.symm u)
        (fun _ => mfderiv (𝓡 n) (𝓡 n) e.symm u va) = fderiv ℝ (f ∘ e.symm) u va := by
      rw [extDerivForm_zeroForm hf]
      have hch := congrArg (fun F => F va)
        (mfderiv_comp u ((hf (e.symm u)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hds)
      rw [mfderiv_eq_fderiv] at hch
      exact hch.symm
    have hfc1 : finCongr hkq (finCongr (Nat.add_comm q 1) a) =
        finCongr (by omega : q + 1 = k.1) a := rfl
    have hfc2 : ∀ j : Fin q, finCongr hkq (finCongr (Nat.add_comm q 1) (a.succAbove j)) =
        finCongr (by omega : q + 1 = k.1) (a.succAbove j) := fun _ => rfl
    simp only [hfc1, hfc2]
    rw [hsc, ← algebraMap_smul ℂ (fderiv ℝ (f ∘ e.symm) u va),
      (Z.continuousLinearMapAt ℂ (e.symm u)).map_smul]
    rfl
  · refine (contDiffOn_const (c := (0 : EuclideanSpace ℂ (Fin r)))).congr fun u _ => ?_
    simp [wedgeGraded, dif_neg hk]

private lemma isSmoothForm_extDeriv_zeroForm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    IsSmoothForm (extDerivForm (zeroForm n f)) := by
  intro e he
  have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_atlas_symm he))
  let toAlt : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := ℝ) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  refine (toAlt.contDiff.comp_contDiffOn (hfe.fderiv_of_isOpen e.open_target (by simp))).congr
    fun u hu => ?_
  ext v
  have hlhs : chartPullback e (extDerivForm (zeroForm n f)) u v =
      mfderiv (𝓡 n) 𝓘(ℝ) f (e.symm u) (mfderiv (𝓡 n) (𝓡 n) e.symm u (v 0)) :=
    extDerivForm_zeroForm hf (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v j))
  have hrhs : (toAlt ∘ fderiv ℝ (f ∘ e.symm)) u v = fderiv ℝ (f ∘ e.symm) u (v 0) := rfl
  have hds : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm u :=
    ((contMDiffOn_atlas_symm he).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) u hu).mdifferentiableAt
      (e.open_target.mem_nhds hu)
  have hchain := congrArg (fun F => F (v 0))
    (mfderiv_comp u ((hf (e.symm u)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hds)
  rw [mfderiv_eq_fderiv] at hchain
  exact hlhs.trans (hchain.symm.trans hrhs.symm)

private lemma opNorm_act_extDeriv_zeroForm_le {n r : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {μ : Measure M} (hμ : IsRiemannianVolume n μ)
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (hHerm : IsSmoothHermitianBundle n r E)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : (∀ k : Fin (n + 1), BundleForm n E k) → H}
    {γ : H →L[ℂ] H} {act : ∀ p : ℕ, ScalarForm n M p → (H →L[ℂ] H)}
    (hH : IsL2FormHilbertSpace n r μ ι γ act)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ x : M, normSq1 n x (extDerivForm (zeroForm n f) x) ≤ B) :
    ‖act 1 (extDerivForm (zeroForm n f))‖ ≤ Real.sqrt ((n : ℝ) * B) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_riemannianVolume hμ
  obtain ⟨_, _, _, hdense, hiso, _, hact⟩ := hH
  set T := act 1 (extDerivForm (zeroForm n f))
  have hC_nn : 0 ≤ Real.sqrt ((n : ℝ) * B) := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound T hC_nn fun h => ?_
  have hsmooth : ∀ s, IsSmoothGradedForm n r s →
      ‖T (ι s)‖ ≤ Real.sqrt ((n : ℝ) * B) * ‖ι s‖ := fun s hs => by
    have hη : IsSmoothForm (extDerivForm (zeroForm n f)) := isSmoothForm_extDeriv_zeroForm hf
    have hws : IsSmoothGradedForm n r (wedgeGraded (extDerivForm (zeroForm n f)) s) :=
      isSmoothGradedForm_wedge_one hf hs
    rw [hact 1 _ s hη hs]
    have hnorm_sq : ∀ t, IsSmoothGradedForm n r t →
        ‖ι t‖ ^ 2 = ∑ k : Fin (n + 1), ∫ x : M, (fiberInner n x (t k x) (t k x)).re ∂μ :=
      fun t ht => by
        have hi := congrArg Complex.re (hiso t t ht ht)
        rw [inner_self_eq_norm_sq_to_K] at hi
        have hre : (((‖ι t‖ : ℂ) ^ 2)).re = ‖ι t‖ ^ 2 := by
          simp [sq]
        change ((‖ι t‖ : ℂ) ^ 2).re = _ at hi
        rw [hre, l2Inner, Complex.re_sum] at hi
        rw [hi]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcont : Continuous (fun x => fiberInner n x (t k x) (t k x)) :=
          continuous_fiberInner_self hHerm (ht k)
        exact (integral_re (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    have hint_re : ∀ t, IsSmoothGradedForm n r t → ∀ k : Fin (n + 1),
        Integrable (fun x : M => (fiberInner n x (t k x) (t k x)).re) μ := fun t ht k =>
      (Complex.continuous_re.comp (continuous_fiberInner_self hHerm (ht k)))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsq_le : ‖ι (wedgeGraded (extDerivForm (zeroForm n f)) s)‖ ^ 2 ≤
        ((n : ℝ) * B) * ‖ι s‖ ^ 2 := by
      rw [hnorm_sq _ hws, hnorm_sq s hs, Finset.mul_sum]
      calc ∑ k : Fin (n + 1),
              ∫ x : M, (fiberInner n x (wedgeGraded (extDerivForm (zeroForm n f)) s k x)
                (wedgeGraded (extDerivForm (zeroForm n f)) s k x)).re ∂μ
          ≤ ∑ k : Fin (n + 1),
              if h1 : 1 ≤ k.1 then
                ((n : ℝ) * B) * ∫ x : M,
                  (fiberInner n x (s ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ x)
                    (s ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ x)).re ∂μ
              else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases h1 : 1 ≤ k.1
            · rw [dif_pos h1, ← integral_const_mul]
              let jk : Fin (n + 1) := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩
              refine integral_mono (hint_re _ hws k)
                ((hint_re s hs jk).const_mul _) fun x => ?_
              simp only [wedgeGraded, dif_pos h1]
              have hle1 := fiberInner_wedge_one_le (q := k.1 - 1) (k := k.1) n x
                (extDerivForm (zeroForm n f) x) (s jk x) (Nat.add_sub_of_le h1)
              have hkn : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 k.2
              have hnn1 : 0 ≤ (fiberInner n x (s jk x) (s jk x)).re :=
                fiberInner_self_re_nonneg n x _
              have hnn2 : 0 ≤ normSq1 n x (extDerivForm (zeroForm n f) x) :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              refine hle1.trans ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hkn (hbd x) hnn2 (Nat.cast_nonneg n)) hnn1
            · rw [dif_neg h1]
              have : ∀ x : M, (fiberInner n x
                  (wedgeGraded (extDerivForm (zeroForm n f)) s k x)
                  (wedgeGraded (extDerivForm (zeroForm n f)) s k x)).re = 0 := fun x => by
                simp [wedgeGraded, dif_neg h1, fiberInner]
              simp [this]
        _ ≤ ∑ j : Fin (n + 1),
              ((n : ℝ) * B) * ∫ x : M, (fiberInner n x (s j x) (s j x)).re ∂μ := by
            have hterm_nn : ∀ j : Fin (n + 1),
                0 ≤ ((n : ℝ) * B) * ∫ x : M, (fiberInner n x (s j x) (s j x)).re ∂μ := fun j =>
              mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB)
                (integral_nonneg fun x => fiberInner_self_re_nonneg n x _)
            set termS : Fin (n + 1) → ℝ := fun j =>
              ((n : ℝ) * B) * ∫ x : M, (fiberInner n x (s j x) (s j x)).re ∂μ
            let fS : Fin (n + 1) → ℝ := fun k =>
              if 1 ≤ k.1 then termS ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ else 0
            have hlhs_eq : (∑ k : Fin (n + 1),
                if h1 : 1 ≤ k.1 then
                  ((n : ℝ) * B) * ∫ x : M,
                    (fiberInner n x (s ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ x)
                      (s ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ x)).re ∂μ
                else 0) = ∑ k : Fin (n + 1), fS k :=
              Finset.sum_congr rfl fun k _ => by by_cases h1 : 1 ≤ k.1 <;> simp [fS, termS, h1]
            rw [hlhs_eq, Fin.sum_univ_succ fS]
            have hf0 : fS 0 = 0 := if_neg (by simp)
            have hfs : ∀ i : Fin n, fS i.succ = termS i.castSucc := fun i =>
              if_pos (Nat.succ_pos i.1)
            rw [hf0, zero_add, Finset.sum_congr rfl (fun i _ => hfs i)]
            have hcs_sum : (∑ j : Fin (n + 1), termS j) =
                (∑ i : Fin n, termS i.castSucc) + termS (Fin.last n) :=
              Fin.sum_univ_castSucc termS
            have hlast : 0 ≤ termS (Fin.last n) := hterm_nn (Fin.last n)
            change (∑ i : Fin n, termS i.castSucc) ≤ ∑ j : Fin (n + 1), termS j
            linarith
    have hrhs : ((n : ℝ) * B) * ‖ι s‖ ^ 2 = (Real.sqrt ((n : ℝ) * B) * ‖ι s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hB)]
    rw [hrhs] at hsq_le
    exact le_of_sq_le_sq hsq_le (mul_nonneg hC_nn (norm_nonneg _))
  have hclosed : IsClosed {x : H | ‖T x‖ ≤ Real.sqrt ((n : ℝ) * B) * ‖x‖} :=
    isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hclosed (hdense h)
  rintro _ ⟨s, hs, rfl⟩
  exact hsmooth s hs

/-! ### 5. Main disproof: no operator with `[P, dη] = 0` has compact resolvent -/

private lemma l2_norm_sub_act_one_sq {n r : ℕ} (hn : 1 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)]
    {μ : Measure M} (hμ : IsRiemannianVolume n μ)
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (hHermE : IsSmoothHermitianBundle n r E)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : (∀ k : Fin (n + 1), BundleForm n E k) → H}
    {γ : H →L[ℂ] H} {act : ∀ p : ℕ, ScalarForm n M p → (H →L[ℂ] H)}
    (hL2 : IsL2FormHilbertSpace n r μ ι γ act)
    {e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he₀ : e₀ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {fp fq : M → ℝ} (hfp : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fp) (hfq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fq)
    {s₀ : ∀ k : Fin (n + 1), BundleForm n E k} (hs₀ : IsSmoothGradedForm n r s₀)
    (hs₀_deg : ∀ k : Fin (n + 1), k.1 ≠ 0 → ∀ x, s₀ k x = 0)
    (hs₀_out : ∀ x ∉ e₀.source, s₀ 0 x = 0)
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG_out : ∀ u ∉ e₀.target, G u = 0)
    (hG_in : ∀ u ∈ e₀.target,
      Real.sqrt (metricMatrix e₀ u).det *
        (normSq1 n (e₀.symm u) (extDerivForm (zeroForm n fp) (e₀.symm u) -
          extDerivForm (zeroForm n fq) (e₀.symm u)) *
          ‖s₀ 0 (e₀.symm u) Fin.elim0‖ ^ 2) = G u) :
    ‖act 1 (extDerivForm (zeroForm n fp)) (ι s₀) -
      act 1 (extDerivForm (zeroForm n fq)) (ι s₀)‖ ^ 2 = ∫ u, G u := by
  obtain ⟨_, hadd, hsmul, _, hiso, _, hact⟩ := hL2
  let k₁ : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn⟩
  set wp := wedgeGraded (extDerivForm (zeroForm n fp)) s₀
  set wq := wedgeGraded (extDerivForm (zeroForm n fq)) s₀
  have hwp : IsSmoothGradedForm n r wp := isSmoothGradedForm_wedge_one hfp hs₀
  have hwq : IsSmoothGradedForm n r wq := isSmoothGradedForm_wedge_one hfq hs₀
  have hnwq : IsSmoothGradedForm n r ((-1 : ℂ) • wq) := fun k e he x₁ v => by
    simpa using (hwq k e he x₁ v).neg
  set wd := wp + (-1 : ℂ) • wq
  have hwd : IsSmoothGradedForm n r wd := fun k e he x₁ v => by
    simpa [wd, Pi.add_apply, map_add] using (hwp k e he x₁ v).add (hnwq k e he x₁ v)
  have hsub : act 1 (extDerivForm (zeroForm n fp)) (ι s₀) -
      act 1 (extDerivForm (zeroForm n fq)) (ι s₀) = ι wd := by
    rw [hact 1 _ s₀ (isSmoothForm_extDeriv_zeroForm hfp) hs₀,
      hact 1 _ s₀ (isSmoothForm_extDeriv_zeroForm hfq) hs₀,
      hadd wp ((-1 : ℂ) • wq) hwp hnwq, hsmul (-1 : ℂ) wq hwq, neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  have hi := congrArg Complex.re (hiso wd wd hwd hwd)
  rw [inner_self_eq_norm_sq_to_K] at hi
  have hre : ((‖ι wd‖ : ℂ) ^ 2).re = ‖ι wd‖ ^ 2 := by simp [sq]
  change ((‖ι wd‖ : ℂ) ^ 2).re = _ at hi
  rw [hre, l2Inner, Complex.re_sum] at hi
  have hwd_k₁ : ∀ x : M, wd k₁ x =
      (wedgeAt (extDerivForm (zeroForm n fp) x - extDerivForm (zeroForm n fq) x)
        (s₀ 0 x)).domDomCongr (finCongr rfl) := fun x => by
    ext v
    have hp1 := wedgeAt_one_zero (extDerivForm (zeroForm n fp) x) (s₀ 0 x)
      (v ∘ finCongr (rfl : 1 + 0 = 1))
    have hq1 := wedgeAt_one_zero (extDerivForm (zeroForm n fq) x) (s₀ 0 x)
      (v ∘ finCongr (rfl : 1 + 0 = 1))
    have hd1 := wedgeAt_one_zero (extDerivForm (zeroForm n fp) x - extDerivForm (zeroForm n fq) x)
      (s₀ 0 x) (v ∘ finCongr (rfl : 1 + 0 = 1))
    have hlin : (extDerivForm (zeroForm n fp) x (fun _ => v 0) -
        extDerivForm (zeroForm n fq) x (fun _ => v 0)) • s₀ 0 x Fin.elim0 =
        extDerivForm (zeroForm n fp) x (fun _ => v 0) • s₀ 0 x Fin.elim0 +
          (-1 : ℂ) • (extDerivForm (zeroForm n fq) x (fun _ => v 0) • s₀ 0 x Fin.elim0) := by
      rw [sub_smul, neg_one_smul, sub_eq_add_neg]
    exact (congrArg₂ (fun a b => a + (-1 : ℂ) • b) hp1 hq1).trans (hlin.symm.trans hd1.symm)
  rw [hi, Finset.sum_eq_single k₁]
  · have : IsFiniteMeasure μ := isFiniteMeasure_of_riemannianVolume hμ
    have hcont : Continuous (fun x => fiberInner n x (wd k₁ x) (wd k₁ x)) :=
      continuous_fiberInner_self hHermE (hwd k₁)
    have hre_i : (∫ x : M, fiberInner n x (wd k₁ x) (wd k₁ x) ∂μ).re =
        ∫ x : M, (fiberInner n x (wd k₁ x) (wd k₁ x)).re ∂μ :=
      (integral_re (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    rw [hre_i]
    set ϕ : M → ℝ := fun x => (fiberInner n x (wd k₁ x) (wd k₁ x)).re
    have hϕ_val : ∀ x : M, ϕ x =
        normSq1 n x (extDerivForm (zeroForm n fp) x - extDerivForm (zeroForm n fq) x) *
          ‖s₀ 0 x Fin.elim0‖ ^ 2 := fun x => by
      dsimp only [ϕ]; rw [hwd_k₁ x]; exact fiberInner_wedge_one_zero n x _ _ rfl
    have hrestr : ∫ x, ϕ x ∂μ = ∫ x in e₀.source, ϕ x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxs => by
        rw [hϕ_val x, hs₀_out x hxs]; simp; right; rfl).symm
    rw [hrestr, hμ e₀ he₀]
    set ν := (volume.restrict e₀.target).withDensity
      (fun u => ENNReal.ofReal (Real.sqrt (metricMatrix e₀ u).det))
    have haem : AEMeasurable e₀.symm ν :=
      (e₀.continuousOn_invFun.aemeasurable e₀.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hϕ_m : AEStronglyMeasurable ϕ (Measure.map e₀.symm ν) :=
      (Complex.continuous_re.comp hcont).aestronglyMeasurable
    rw [integral_map haem hϕ_m]
    have hρ : AEMeasurable (fun u => ENNReal.ofReal (Real.sqrt (metricMatrix e₀ u).det))
        (volume.restrict e₀.target) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_det (continuousOn_metricMatrix he₀)))).aemeasurable
        e₀.open_target.measurableSet
    have hwd_i : ∫ u, ϕ (e₀.symm u) ∂ν = ∫ u in e₀.target,
        (ENNReal.ofReal (Real.sqrt (metricMatrix e₀ u).det)).toReal • ϕ (e₀.symm u) ∂volume :=
      integral_withDensity_eq_integral_toReal_smul₀ hρ
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun u => ϕ (e₀.symm u))
    rw [hwd_i]
    refine (setIntegral_congr_fun e₀.open_target.measurableSet fun u hut => ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hG_out)
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, hϕ_val (e₀.symm u)]
    exact hG_in u hut
  · intro k _ hk
    have h0k : ∀ x : M, wd k x = 0 := fun x => by
      by_cases h1 : 1 ≤ k.1
      · have hne0 : k.1 - 1 ≠ 0 := fun h0 => hk (Fin.ext (by dsimp [k₁]; omega))
        have hsk : s₀ ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ x = 0 :=
          hs₀_deg _ hne0 x
        have hw0 : ∀ η : TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ,
            wedgeAt η (0 : TangentSpace (𝓡 n) x [⋀^Fin (k.1 - 1)]→ₗ[ℝ] E x) = 0 := fun η => by
          ext w; simp [wedgeAt_one_apply]
        simp [wd, wp, wq, wedgeGraded, dif_pos h1, hsk, hw0]
      · simp [wd, wp, wq, wedgeGraded, dif_neg h1]
    simp [h0k, fiberInner]
  · intro h; exact (h (Finset.mem_univ k₁)).elim

private lemma no_compact_resolvent_of_oscillatory
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {dom : Submodule ℂ H} {P : dom →ₗ[ℂ] H} (hdom_dense : Dense (dom : Set H))
    (hRes : HasCompactResolvent P)
    {T : ℕ → (H →L[ℂ] H)} (hanti : ∀ m : ℕ, ∀ u : dom, ∃ hu : T m u.1 ∈ dom,
      P ⟨T m u.1, hu⟩ = -(T m (P u)))
    {C : ℝ} (hC_pos : 0 < C) (hT_norm : ∀ m : ℕ, ‖T m‖ ≤ C)
    (h₀ : H) {n : ℕ} (i₀ : Fin n) {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_int : Integrable W volume) (hW_nn : ∀ u, 0 ≤ W u) (hW_pos : 0 < ∫ u, W u)
    (hL2_diff : ∀ p q : ℕ, ‖T p h₀ - T q h₀‖ ^ 2 =
      ∫ u, (Real.cos (((p : ℝ) + 1) * u i₀) - Real.cos (((q : ℝ) + 1) * u i₀)) ^ 2 * W u) :
    False := by
  set I₀ : ℝ := ∫ u, W u
  set ε : ℝ := Real.sqrt (I₀ / 3) / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.1
    (hdom_dense.closure_eq ▸ mem_univ h₀) (ε / C) (div_pos hε_pos hC_pos)
  have hu_lt : ‖u - h₀‖ < ε / C := by rwa [dist_comm, dist_eq_norm] at hu_dist
  let uD : dom := ⟨u, hu_mem⟩
  obtain ⟨z, R, hR_comp, hR_left, _⟩ := hRes
  let v : H := P uD + z • u
  have hTu_eq : ∀ m : ℕ, T m u = R (-(T m v)) := fun m => by
    obtain ⟨hTu, hP⟩ := hanti m uD
    have harg : P ⟨T m u, hTu⟩ - z • T m u = -(T m v) := by
      have hTv : T m v = T m (P uD) + z • T m u := by
        dsimp only [v]; rw [map_add, map_smul]
      rw [hP, hTv]; abel
    rw [← harg]
    exact (hR_left ⟨T m u, hTu⟩).symm
  set rad : ℝ := C * ‖v‖ + 1
  have hK_comp : IsCompact (closure (R '' Metric.closedBall (0 : H) rad)) :=
    hR_comp.isCompact_closure_image_closedBall rad
  have hTu_in : ∀ m : ℕ, T m u ∈ closure (R '' Metric.closedBall (0 : H) rad) := fun m => by
    rw [hTu_eq m]
    refine subset_closure ⟨-(T m v), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    have hle : ‖T m v‖ ≤ C * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (T m) v).trans
        (mul_le_mul_of_nonneg_right (hT_norm m) (norm_nonneg _))
    linarith
  obtain ⟨hlim, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hTu_in
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hφ_lim ε hε_pos
  have hclose : ∀ j : ℕ, ‖T (φ (K + j)) h₀ - T (φ K) h₀‖ ^ 2 < (1 / 3 : ℝ) * I₀ := fun j => by
    have h1 : ‖T (φ (K + j)) u - hlim‖ < ε := by
      simpa [dist_eq_norm] using hK (K + j) (Nat.le_add_right K j)
    have h2 : ‖T (φ K) u - hlim‖ < ε := by
      simpa [dist_eq_norm] using hK K le_rfl
    have hTu_diff : ‖T (φ (K + j)) u - T (φ K) u‖ < 2 * ε := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (T (φ (K + j)) u) hlim (T (φ K) u)
      rw [norm_sub_rev hlim] at htri
      linarith
    have herr : ∀ m : ℕ, ‖T m (u - h₀)‖ < ε := fun m =>
      calc ‖T m (u - h₀)‖ ≤ ‖T m‖ * ‖u - h₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖u - h₀‖ := mul_le_mul_of_nonneg_right (hT_norm m) (norm_nonneg _)
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hu_lt hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have hdecomp : T (φ (K + j)) h₀ - T (φ K) h₀ =
        (T (φ (K + j)) u - T (φ K) u) - T (φ (K + j)) (u - h₀) + T (φ K) (u - h₀) := by
      rw [map_sub, map_sub]; abel
    have htot : ‖T (φ (K + j)) h₀ - T (φ K) h₀‖ < 4 * ε := by
      rw [hdecomp]
      have ha := norm_add_le ((T (φ (K + j)) u - T (φ K) u) - T (φ (K + j)) (u - h₀))
        (T (φ K) (u - h₀))
      have hb := norm_sub_le (T (φ (K + j)) u - T (φ K) u) (T (φ (K + j)) (u - h₀))
      linarith [herr (φ (K + j)), herr (φ K)]
    have h4ε : 4 * ε = Real.sqrt (I₀ / 3) := by dsimp [ε]; ring
    rw [h4ε] at htot
    calc ‖T (φ (K + j)) h₀ - T (φ K) h₀‖ ^ 2
        < (Real.sqrt (I₀ / 3)) ^ 2 := pow_lt_pow_left₀ htot (norm_nonneg _) (by norm_num)
      _ = (1 / 3 : ℝ) * I₀ := by rw [Real.sq_sqrt (by positivity : 0 ≤ I₀ / 3)]; ring
  have hp_mono : StrictMono (fun j : ℕ => φ (K + j)) := fun a b hab =>
    hφ_mono (Nat.add_lt_add_left hab K)
  obtain ⟨j, hj⟩ := exists_cos_sub_sq_integral_ge i₀ hW_int hW_nn hW_pos hp_mono (φ K)
  rw [← hL2_diff (φ (K + j)) (φ K)] at hj
  linarith [hclose j]

end MO75991Proof

open MO75991Proof OMA.S_mo_75991 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75991.main) := by
  rintro ⟨n, r, hn, hr, M, tM, hT2, hSC, hComp, hNE, mM, hBorel, cM, hMan, hRiem, hSmoothRiem,
    μ, E, hEnorm, hEinner, tE, hFB, hVB, H, hHnorm, hHinner, hHcomp, ι, γ, act, dom, P,
    hμ, hSmoothE, hHermE, hL2, hOdd, hComm, hRes⟩
  classical
  obtain ⟨p₀⟩ := hNE
  set e₀ := chartAt (EuclideanSpace ℝ (Fin n)) p₀
  have he₀ : e₀ ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ p₀
  have hp₀ : p₀ ∈ e₀.source := mem_chart_source _ p₀
  set u₀ := e₀ p₀
  have hu₀ : u₀ ∈ e₀.target := e₀.map_source hp₀
  set Z₀ := trivializationAt (EuclideanSpace ℂ (Fin r)) E p₀
  have hpZ₀ : p₀ ∈ Z₀.baseSet := mem_baseSet_trivializationAt _ _ p₀
  set U₀ : Set (EuclideanSpace ℝ (Fin n)) := e₀.target ∩ e₀.symm ⁻¹' Z₀.baseSet
  have hU₀_open : IsOpen U₀ :=
    e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target Z₀.open_baseSet
  have hu₀U : u₀ ∈ U₀ := ⟨hu₀, by simpa [u₀, e₀.left_inv hp₀] using hpZ₀⟩
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 hU₀_open u₀ hu₀U
  set δ : ℝ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  have hcb2 : Metric.closedBall u₀ (2 * δ) ⊆ U₀ :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball₀
  have hcb1 : Metric.closedBall u₀ δ ⊆ Metric.closedBall u₀ (2 * δ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  let χ : ContDiffBump u₀ := ⟨δ, 2 * δ, hδ, by linarith [hδ]⟩
  let ψ : ContDiffBump u₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  let j₀ : Fin r := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩
  -- Helper to extend compactly supported smooth functions on `e₀.target` to `M`.
  have hK2_closed : IsClosed (e₀.symm '' Metric.closedBall u₀ (2 * δ)) :=
    ((isCompact_closedBall u₀ (2 * δ)).image_of_continuousOn
      (e₀.continuousOn_invFun.mono (hcb2.trans inter_subset_left))).isClosed
  have hK1_closed : IsClosed (e₀.symm '' Metric.closedBall u₀ δ) :=
    ((isCompact_closedBall u₀ δ).image_of_continuousOn
      (e₀.continuousOn_invFun.mono ((hcb1.trans hcb2).trans inter_subset_left))).isClosed
  -- Oscillatory smooth real functions `f m : M → ℝ`.
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m u =>
    ((m + 1 : ℝ)⁻¹) * χ u * Real.sin (((m + 1 : ℝ)) * u i₀)
  let f : ℕ → M → ℝ := fun m x =>
    if x ∈ e₀.source then g m (e₀ x) else 0
  have hg_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (g m) := fun m => by
    refine (contDiff_const.mul χ.contDiff).mul ?_
    exact Real.contDiff_sin.comp (contDiff_const.mul (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
  have hg_zero : ∀ m : ℕ, ∀ u ∉ Metric.closedBall u₀ (2 * δ), g m u = 0 := fun m u hu => by
    have hχ0 : χ u = 0 := by
      by_contra hne
      exact hu (χ.tsupport_eq ▸ subset_tsupport χ hne)
    simp [g, hχ0]
  have hf_smooth : ∀ m : ℕ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f m) := fun m x => by
    by_cases hx : x ∈ e₀.source
    · have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (g m ∘ e₀) x :=
        ((hg_smooth m).contDiffAt.contMDiffAt).comp x
          ((contMDiffOn_atlas he₀ x hx).contMDiffAt (e₀.open_source.mem_nhds hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e₀.open_source.mem_nhds hx] with y hy
      simp [f, hy]
    · have hxK : x ∉ e₀.symm '' Metric.closedBall u₀ (2 * δ) := by
        rintro ⟨u, hu, rfl⟩
        exact hx (e₀.map_target (hcb2 hu).1)
      refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK2_closed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ e₀.source
      · have hyu : e₀ y ∉ Metric.closedBall u₀ (2 * δ) := fun hmem =>
          hy ⟨e₀ y, hmem, e₀.left_inv hys⟩
        simp [f, hys, hg_zero m (e₀ y) hyu]
      · simp [f, hys]
  -- Compute `extDerivForm (zeroForm n (f m))` everywhere and get a uniform bound on `normSq1`.
  have hdf_outside : ∀ m : ℕ, ∀ x ∉ e₀.symm '' Metric.closedBall u₀ (2 * δ),
      extDerivForm (zeroForm n (f m)) x = 0 := fun m x hxK => by
    ext v
    rw [extDerivForm_zeroForm (hf_smooth m)]
    change _ = (0 : ℝ)
    have hev : f m =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hK2_closed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ e₀.source
      · have hyu : e₀ y ∉ Metric.closedBall u₀ (2 * δ) := fun hmem =>
          hy ⟨e₀ y, hmem, e₀.left_inv hys⟩
        simp [f, hys, hg_zero m (e₀ y) hyu]
      · simp [f, hys]
    rw [hev.mfderiv_eq, mfderiv_const]; rfl
  have hdf_chart : ∀ m : ℕ, ∀ u ∈ e₀.target, ∀ w : EuclideanSpace ℝ (Fin n),
      extDerivForm (zeroForm n (f m)) (e₀.symm u) (fun _ => mfderiv (𝓡 n) (𝓡 n) e₀.symm u w) =
        fderiv ℝ (g m) u w := fun m u hu w => by
    rw [extDerivForm_zeroForm (hf_smooth m)]
    have hds : MDifferentiableAt (𝓡 n) (𝓡 n) e₀.symm u :=
      ((contMDiffOn_atlas_symm he₀).mdifferentiableOn (by simp : (∞ : ℕ∞ω) ≠ 0) u hu).mdifferentiableAt
        (e₀.open_target.mem_nhds hu)
    have hchain : mfderiv (𝓡 n) 𝓘(ℝ) (f m ∘ e₀.symm) u =
        (mfderiv (𝓡 n) 𝓘(ℝ) (f m) (e₀.symm u)).comp (mfderiv (𝓡 n) (𝓡 n) e₀.symm u) :=
      mfderiv_comp u ((hf_smooth m (e₀.symm u)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hds
    have hev : f m ∘ e₀.symm =ᶠ[𝓝 u] g m := by
      filter_upwards [e₀.open_target.mem_nhds hu] with z hz
      simp [f, e₀.map_target hz, e₀.right_inv hz]
    have hcw := congrArg (fun F => F w) hchain
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at hcw
    exact hcw.symm
  have hfderiv_g : ∀ m : ℕ, ∀ u : EuclideanSpace ℝ (Fin n), ∀ a : Fin n,
      fderiv ℝ (g m) u (EuclideanSpace.single a 1) =
        ((m + 1 : ℝ)⁻¹) * (fderiv ℝ χ u (EuclideanSpace.single a 1)) *
          Real.sin (((m + 1 : ℝ)) * u i₀) +
        χ u * Real.cos (((m + 1 : ℝ)) * u i₀) * (if a = i₀ then 1 else 0) := fun m u a => by
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i₀
    have h1 : HasFDerivAt (fun z => ((m + 1 : ℝ)⁻¹) * χ z)
        (((m + 1 : ℝ)⁻¹) • fderiv ℝ χ u) u :=
      ((χ.contDiff : ContDiff ℝ ∞ χ).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) u).hasFDerivAt.const_mul _
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.sin (((m + 1 : ℝ)) * proj z))
        ((((m + 1 : ℝ)) * Real.cos (((m + 1 : ℝ)) * proj u)) • proj) u := by
      have hlin : HasFDerivAt (fun z => ((m + 1 : ℝ)) * proj z) (((m + 1 : ℝ)) • proj) u :=
        proj.hasFDerivAt.const_mul _
      have hc := (Real.hasDerivAt_sin (((m + 1 : ℝ)) * proj u)).comp_hasFDerivAt u hlin
      have hsm : Real.cos (((m + 1 : ℝ)) * proj u) • (((m + 1 : ℝ)) • proj) =
          (((m + 1 : ℝ)) * Real.cos (((m + 1 : ℝ)) * proj u)) • proj := by
        rw [smul_smul, mul_comm]
      rwa [hsm] at hc
    have h2' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.sin (((m + 1 : ℝ)) * z i₀))
        ((((m + 1 : ℝ)) * Real.cos (((m + 1 : ℝ)) * proj u)) • proj) u := h2
    have hmul : HasFDerivAt (g m) _ u := h1.mul h2'
    rw [hmul.fderiv]
    have hproj : proj (EuclideanSpace.single a 1) = if a = i₀ then 1 else 0 := by
      change (EuclideanSpace.single a (1 : ℝ)).ofLp i₀ = _
      by_cases ha : a = i₀
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hpu : proj u = u i₀ := rfl
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hproj, hpu]
    field_simp
    ring
  -- Uniform bound `B ≥ 0` on `normSq1 n x (extDerivForm (zeroForm n (f m)) x)`.
  have hbound_exists : ∃ B : ℝ, 0 ≤ B ∧
      ∀ m : ℕ, ∀ x : M, normSq1 n x (extDerivForm (zeroForm n (f m)) x) ≤ B := by
    let Mfun : EuclideanSpace ℝ (Fin n) → ℝ := fun u =>
      (∑ a : Fin n, (|fderiv ℝ χ u (EuclideanSpace.single a 1)| + |χ u|)) ^ 2 *
        (∑ a : Fin n, ∑ a' : Fin n, |((metricMatrix e₀ u)⁻¹) a a'|)
    have hM_cont : ContinuousOn Mfun (Metric.closedBall u₀ (2 * δ)) := by
      have hdχ : ∀ a : Fin n, Continuous (fun u => |fderiv ℝ χ u (EuclideanSpace.single a 1)|) :=
        fun a => continuous_abs.comp (((ContinuousLinearMap.apply ℝ ℝ _).continuous).comp
          ((χ.contDiff : ContDiff ℝ ∞ χ).continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)))
      have h1 : ContinuousOn
          (fun u => (∑ a : Fin n, (|fderiv ℝ χ u (EuclideanSpace.single a 1)| + |χ u|)) ^ 2)
          (Metric.closedBall u₀ (2 * δ)) :=
        ((continuous_finsetSum _ fun a _ =>
          (hdχ a).add (continuous_abs.comp χ.continuous)).pow 2).continuousOn
      have hGinv : ContinuousOn (fun u => (metricMatrix e₀ u)⁻¹) (Metric.closedBall u₀ (2 * δ)) :=
        (continuousOn_metricMatrix_inv he₀).mono (hcb2.trans inter_subset_left)
      have h2 : ContinuousOn
          (fun u => ∑ a : Fin n, ∑ a' : Fin n, |((metricMatrix e₀ u)⁻¹) a a'|)
          (Metric.closedBall u₀ (2 * δ)) :=
        continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun a' _ =>
          continuous_abs.comp_continuousOn
            ((continuous_apply a').comp_continuousOn ((continuous_apply a).comp_continuousOn hGinv))
      exact h1.mul h2
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall u₀ (2 * δ)).exists_bound_of_continuousOn hM_cont
    refine ⟨max B₀ 0, le_max_right _ _, fun m x => ?_⟩
    by_cases hxK : x ∈ e₀.symm '' Metric.closedBall u₀ (2 * δ)
    · rcases hxK with ⟨u, huK, rfl⟩
      have hut : u ∈ e₀.target := (hcb2 huK).1
      rw [normSq1_coord_eq he₀ hut]
      have hcoef : ∀ a : Fin n,
          |extDerivForm (zeroForm n (f m)) (e₀.symm u)
            (fun _ => mfderiv (𝓡 n) (𝓡 n) e₀.symm u (EuclideanSpace.single a 1))| ≤
          |fderiv ℝ χ u (EuclideanSpace.single a 1)| + |χ u| := fun a => by
        rw [hdf_chart m u hut, hfderiv_g m u a]
        have hminv : |((m : ℝ) + 1)⁻¹| ≤ 1 := by
          rw [abs_of_pos (by positivity)]
          exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        have hif : |(if a = i₀ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul]
          calc |((m : ℝ) + 1)⁻¹| * |fderiv ℝ χ u (EuclideanSpace.single a 1)| *
                |Real.sin (((m : ℝ) + 1) * u i₀)|
              ≤ 1 * |fderiv ℝ χ u (EuclideanSpace.single a 1)| * 1 := by
                gcongr
                exact Real.abs_sin_le_one _
            _ = |fderiv ℝ χ u (EuclideanSpace.single a 1)| := by ring
        · rw [abs_mul, abs_mul]
          calc |χ u| * |Real.cos (((m : ℝ) + 1) * u i₀)| * |(if a = i₀ then (1 : ℝ) else 0)|
              ≤ |χ u| * 1 * 1 := by
                gcongr
                exact Real.abs_cos_le_one _
            _ = |χ u| := by ring
      set S : ℝ := ∑ a : Fin n, (|fderiv ℝ χ u (EuclideanSpace.single a 1)| + |χ u|)
      have hS_each : ∀ a : Fin n, |fderiv ℝ χ u (EuclideanSpace.single a 1)| + |χ u| ≤ S :=
        fun a => Finset.single_le_sum
          (f := fun b : Fin n => |fderiv ℝ χ u (EuclideanSpace.single b 1)| + |χ u|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
      calc ∑ a : Fin n, ∑ a' : Fin n,
              ((metricMatrix e₀ u)⁻¹) a a' *
                extDerivForm (zeroForm n (f m)) (e₀.symm u)
                  (fun _ => mfderiv (𝓡 n) (𝓡 n) e₀.symm u (EuclideanSpace.single a 1)) *
                extDerivForm (zeroForm n (f m)) (e₀.symm u)
                  (fun _ => mfderiv (𝓡 n) (𝓡 n) e₀.symm u (EuclideanSpace.single a' 1))
          ≤ ∑ a : Fin n, ∑ a' : Fin n, |((metricMatrix e₀ u)⁻¹) a a'| * S ^ 2 := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, sq, ← mul_assoc]
            have hca := (hcoef a).trans (hS_each a)
            have hca' := (hcoef a').trans (hS_each a')
            gcongr
        _ = Mfun u := by
            change (∑ a : Fin n, ∑ a' : Fin n, |((metricMatrix e₀ u)⁻¹) a a'| * S ^ 2) =
              S ^ 2 * ∑ a : Fin n, ∑ a' : Fin n, |((metricMatrix e₀ u)⁻¹) a a'|
            simp_rw [← Finset.sum_mul, mul_comm]
        _ ≤ max B₀ 0 := by
            have := hB₀ u huK
            rw [Real.norm_eq_abs] at this
            exact ((le_abs_self _).trans this).trans (le_max_left _ _)
    · rw [hdf_outside m x hxK]
      have hz0 : normSq1 n x 0 = 0 := Finset.sum_eq_zero fun _ _ => by change (0 : ℝ) ^ 2 = 0; norm_num
      rw [hz0]
      exact le_max_right _ _
  obtain ⟨B, hB_nn, hB_bd⟩ := hbound_exists
  let T : ℕ → (H →L[ℂ] H) := fun m => act 1 (extDerivForm (zeroForm n (f m)))
  let C : ℝ := Real.sqrt ((n : ℝ) * B) + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hT_norm : ∀ m : ℕ, ‖T m‖ ≤ C := fun m =>
    (opNorm_act_extDeriv_zeroForm_le hμ hHermE hL2 (hf_smooth m) hB_nn (hB_bd m)).trans
      (by linarith)
  -- Construct smooth `0`-form `s₀` supported in `e₀.symm '' closedBall u₀ δ` (where `χ = 1`).
  let v₀ : EuclideanSpace ℂ (Fin r) := EuclideanSpace.single j₀ 1
  let s₀ : ∀ k : Fin (n + 1), BundleForm n E k := fun k x =>
    if hk : k.1 = 0 then
      haveI : IsEmpty (Fin k) := hk ▸ Fin.isEmpty
      AlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin k)
        (if x ∈ e₀.source then (ψ (e₀ x) : ℂ) • Z₀.symmL ℂ x v₀ else 0)
    else 0
  have hψ_zero : ∀ u ∉ Metric.closedBall u₀ δ, ψ u = 0 := fun u hu => by
    by_contra hne
    exact hu (ψ.tsupport_eq ▸ subset_tsupport ψ hne)
  have hs₀_smooth : IsSmoothGradedForm n r s₀ := by
    intro k e he x₁
    dsimp only
    set Z₁ := trivializationAt (EuclideanSpace ℂ (Fin r)) E x₁
    intro v
    set U := e.target ∩ e.symm ⁻¹' Z₁.baseSet
    by_cases hk : k.1 = 0
    · intro u hu
      by_cases hxK : e.symm u ∈ e₀.symm '' Metric.closedBall u₀ δ
      · rcases hxK with ⟨w, hwK, hweq⟩
        have hxs : e.symm u ∈ e₀.source := hweq ▸ e₀.map_target (hcb2 (hcb1 hwK)).1
        have hxZ₀ : e.symm u ∈ Z₀.baseSet := hweq ▸ (hcb2 (hcb1 hwK)).2
        have htrans : ContDiffAt ℝ ∞
            (fun z => (ψ (e₀ (e.symm z)) : ℂ) •
              (Z₀.coordChangeL ℂ Z₁ (e.symm z) v₀)) u := by
          have he_symm : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm u :=
            (contMDiffOn_atlas_symm he u hu.1).contMDiffAt (e.open_target.mem_nhds hu.1)
          have he₀_at : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e₀ (e.symm u) :=
            (contMDiffOn_atlas he₀ (e.symm u) hxs).contMDiffAt (e₀.open_source.mem_nhds hxs)
          have hψ_at : ContDiffAt ℝ ∞ (fun z => (ψ (e₀ (e.symm z)) : ℂ)) u :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp u
              ((ψ.contDiff : ContDiff ℝ ∞ ψ).contDiffAt.comp u
                (contMDiffAt_iff_contDiffAt.1 (he₀_at.comp u he_symm)))
          have hcc_on := hSmoothE Z₀ Z₁
          have hcc_at : ContMDiffAt (𝓡 n)
              𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) ∞
              (fun y => (Z₀.coordChangeL ℂ Z₁ y :
                EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))) (e.symm u) :=
            (hcc_on (e.symm u) ⟨hxZ₀, hu.2⟩).contMDiffAt
              ((Z₀.open_baseSet.inter Z₁.open_baseSet).mem_nhds ⟨hxZ₀, hu.2⟩)
          have hcc_u : ContDiffAt ℝ ∞ (fun z => Z₀.coordChangeL ℂ Z₁ (e.symm z) v₀) u :=
            ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin r)) v₀).restrictScalars ℝ)
              |>.contDiff.contDiffAt.comp u (contMDiffAt_iff_contDiffAt.1 (hcc_at.comp u he_symm))
          exact hψ_at.smul hcc_u
        have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' (e₀.source ∩ (Z₀.baseSet ∩ Z₁.baseSet))) :=
          e.continuousOn_invFun.isOpen_inter_preimage e.open_target
            (e₀.open_source.inter (Z₀.open_baseSet.inter Z₁.open_baseSet))
        have huV : u ∈ e.target ∩ e.symm ⁻¹' (e₀.source ∩ (Z₀.baseSet ∩ Z₁.baseSet)) :=
          ⟨hu.1, hxs, hxZ₀, hu.2⟩
        refine (htrans.congr_of_eventuallyEq ?_).contDiffWithinAt
        filter_upwards [hV_open.mem_nhds huV] with z ⟨_, hzs, hzZ₀, hzZ₁⟩
        have hsz : s₀ k (e.symm z) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm z (v j)) =
            (ψ (e₀ (e.symm z)) : ℂ) • Z₀.symmL ℂ (e.symm z) v₀ := by
          simp only [s₀, dif_pos hk]
          change (if e.symm z ∈ e₀.source then _ else 0) = _
          exact if_pos hzs
        have hmap : Z₁.continuousLinearMapAt ℂ (e.symm z)
            (s₀ k (e.symm z) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm z (v j))) =
            (ψ (e₀ (e.symm z)) : ℂ) • (Z₀.coordChangeL ℂ Z₁ (e.symm z) v₀) := by
          rw [hsz, (Z₁.continuousLinearMapAt ℂ (e.symm z)).map_smul]
          have hcc : Z₁.continuousLinearMapAt ℂ (e.symm z) (Z₀.symmL ℂ (e.symm z) v₀) =
              Z₀.coordChangeL ℂ Z₁ (e.symm z) v₀ := by
            rw [Z₀.coordChangeL_apply Z₁ ⟨hzZ₀, hzZ₁⟩ v₀,
              Z₁.continuousLinearMapAt_apply ℂ, Z₁.coe_linearMapAt_of_mem (R := ℂ) hzZ₁,
              Z₀.symmL_apply (R := ℂ) hzZ₀]
          exact congrArg _ hcc
        exact hmap
      · have hW_open : IsOpen (e.target ∩ e.symm ⁻¹' (e₀.symm '' Metric.closedBall u₀ δ)ᶜ) :=
          e.continuousOn_invFun.isOpen_inter_preimage e.open_target hK1_closed.isOpen_compl
        have huW : u ∈ e.target ∩ e.symm ⁻¹' (e₀.symm '' Metric.closedBall u₀ δ)ᶜ := ⟨hu.1, hxK⟩
        refine ((contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin r)))).congr_of_eventuallyEq ?_)
          |>.contDiffWithinAt
        filter_upwards [hW_open.mem_nhds huW] with z ⟨_, hzK⟩
        have hs0z : s₀ k (e.symm z) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm z (v j)) = 0 := by
          simp only [s₀, dif_pos hk]
          change (if e.symm z ∈ e₀.source then (ψ (e₀ (e.symm z)) : ℂ) • _ else 0) = 0
          by_cases hzs : e.symm z ∈ e₀.source
          · have hzw : e₀ (e.symm z) ∉ Metric.closedBall u₀ δ := fun hm =>
              hzK ⟨e₀ (e.symm z), hm, e₀.left_inv hzs⟩
            rw [if_pos hzs, hψ_zero _ hzw, Complex.ofReal_zero, zero_smul]
          · exact if_neg hzs
        exact (congrArg (Z₁.continuousLinearMapAt ℂ (e.symm z)) hs0z).trans (map_zero _)
    · refine (contDiffOn_const (c := (0 : EuclideanSpace ℂ (Fin r)))).congr fun u _ => ?_
      have h0 : s₀ k (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v j)) = 0 := by
        have hk0 : s₀ k (e.symm u) = 0 := dif_neg hk
        rw [hk0]; rfl
      exact (congrArg (Z₁.continuousLinearMapAt ℂ (e.symm u)) h0).trans (map_zero _)
  -- Define weight `W : EuclideanSpace ℝ (Fin n) → ℝ` and verify `W ≥ 0`, `Integrable W`, `∫ W > 0`,
  -- and the exact `L²` distance formula `‖T p (ι s₀) - T q (ι s₀)‖² = ∫ (cos - cos)² * W`.
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun u =>
    if u ∈ e₀.target then
      (ψ u) ^ 2 * ((metricMatrix e₀ u)⁻¹ i₀ i₀) *
        ‖Z₀.symmL ℂ (e₀.symm u) v₀‖ ^ 2 * Real.sqrt (metricMatrix e₀ u).det
    else 0
  have hW_cont : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hut : u ∈ Metric.closedBall u₀ δ
    · have huU : u ∈ U₀ := hcb2 (hcb1 hut)
      have h1 : ContinuousOn (fun z => (ψ z) ^ 2) U₀ := (ψ.continuous.pow 2).continuousOn
      have h2 : ContinuousOn (fun z => (metricMatrix e₀ z)⁻¹ i₀ i₀) U₀ :=
        (continuous_apply i₀).comp_continuousOn ((continuous_apply i₀).comp_continuousOn
          ((continuousOn_metricMatrix_inv he₀).mono inter_subset_left))
      have h3 : ContinuousOn (fun z => ‖Z₀.symmL ℂ (e₀.symm z) v₀‖ ^ 2) U₀ := by
        have hinn : ContinuousOn
            (fun z => (@inner ℂ (E (e₀.symm z)) _
              (Z₀.symmL ℂ (e₀.symm z) v₀) (Z₀.symmL ℂ (e₀.symm z) v₀)).re) U₀ :=
          Complex.continuous_re.comp_continuousOn
            ((hHermE Z₀ v₀ v₀).continuousOn.comp
              (e₀.continuousOn_invFun.mono inter_subset_left) fun _ hz => hz.2)
        refine hinn.congr fun z _ => ?_
        have hiz := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (Z₀.symmL ℂ (e₀.symm z) v₀))
        have hsq : (((‖Z₀.symmL ℂ (e₀.symm z) v₀‖ : ℂ) ^ 2)).re =
            ‖Z₀.symmL ℂ (e₀.symm z) v₀‖ ^ 2 := by simp [sq]
        exact (hiz.trans hsq).symm
      have h4 : ContinuousOn (fun z => Real.sqrt (metricMatrix e₀ z).det) U₀ :=
        Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_det (continuousOn_metricMatrix he₀)).mono inter_subset_left)
      have hall : ContinuousAt (fun z =>
          (ψ z) ^ 2 * ((metricMatrix e₀ z)⁻¹ i₀ i₀) *
            ‖Z₀.symmL ℂ (e₀.symm z) v₀‖ ^ 2 * Real.sqrt (metricMatrix e₀ z).det) u :=
        (((h1.mul h2).mul h3).mul h4).continuousAt (hU₀_open.mem_nhds huU)
      refine hall.congr ?_
      filter_upwards [e₀.open_target.mem_nhds huU.1] with z hz
      simp [W, if_pos hz]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hut] with z hz
      by_cases hzt : z ∈ e₀.target
      · simp [W, if_pos hzt, hψ_zero z hz]
      · simp [W, if_neg hzt]
  have hW_supp : HasCompactSupport W := by
    refine HasCompactSupport.intro (isCompact_closedBall u₀ δ) fun u hu => ?_
    by_cases hut : u ∈ e₀.target
    · simp [W, if_pos hut, hψ_zero u hu]
    · simp [W, if_neg hut]
  have hW_int : Integrable W volume := hW_cont.integrable_of_hasCompactSupport hW_supp
  have hGinv_pos : ∀ u ∈ e₀.target, 0 < (metricMatrix e₀ u)⁻¹ i₀ i₀ := fun u hut => by
    have hpd := (metricMatrix_posDef he₀ hut).inv
    have hpos := hpd.dotProduct_mulVec_pos (x := Pi.single i₀ (1 : ℝ))
      (Pi.single_ne_zero_iff.2 one_ne_zero)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hpos
  have hW_nn : ∀ u, 0 ≤ W u := fun u => by
    by_cases hut : u ∈ e₀.target
    · simp only [W, if_pos hut]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hGinv_pos u hut).le) (sq_nonneg _))
        (Real.sqrt_nonneg _)
    · simp [W, if_neg hut]
  have hW_u₀ : 0 < W u₀ := by
    simp only [W, if_pos hu₀]
    have hψ1 : ψ u₀ = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le)
    have hv_ne : Z₀.symmL ℂ (e₀.symm u₀) v₀ ≠ 0 := by
      intro h0
      have hv0 : v₀ ≠ 0 := by
        intro hc
        have := congrArg (fun w : EuclideanSpace ℂ (Fin r) => w j₀) hc
        simp [v₀] at this
      apply hv0
      have hlin : Z₀.continuousLinearMapAt ℂ (e₀.symm u₀) (Z₀.symmL ℂ (e₀.symm u₀) v₀) = v₀ :=
        Z₀.continuousLinearMapAt_symmL hu₀U.2 v₀
      rw [h0, map_zero] at hlin
      exact hlin.symm
    have hdet : 0 < Real.sqrt (metricMatrix e₀ u₀).det :=
      Real.sqrt_pos.2 (metricMatrix_posDef he₀ hu₀).det_pos
    rw [hψ1, one_pow, one_mul]
    exact mul_pos (mul_pos (hGinv_pos u₀ hu₀) (sq_pos_of_pos (norm_pos_iff.2 hv_ne))) hdet
  have hW_pos : 0 < ∫ u, W u :=
    (integral_pos_iff_support_of_nonneg hW_nn hW_int).2
      (hW_cont.isOpen_support.measure_pos volume ⟨u₀, Function.mem_support.2 hW_u₀.ne'⟩)
  have hL2_diff : ∀ p q : ℕ,
      ‖T p (ι s₀) - T q (ι s₀)‖ ^ 2 =
        ∫ u, (Real.cos (((p : ℝ) + 1) * u i₀) - Real.cos (((q : ℝ) + 1) * u i₀)) ^ 2 * W u := by
    intro p q
    refine l2_norm_sub_act_one_sq hn hμ hHermE hL2 he₀ (hf_smooth p) (hf_smooth q) hs₀_smooth
      (fun k hk x => dif_neg hk)
      (fun x hxs => by ext v; change (if x ∈ e₀.source then _ else 0) = 0; exact if_neg hxs)
      (fun u hut => by simp [W, if_neg hut])
      (fun u hut => ?_)
    have hsv : s₀ 0 (e₀.symm u) Fin.elim0 = (ψ u : ℂ) • Z₀.symmL ℂ (e₀.symm u) v₀ := by
      change (if e₀.symm u ∈ e₀.source then (ψ (e₀ (e₀.symm u)) : ℂ) • _ else 0) = _
      rw [if_pos (e₀.map_target hut), e₀.right_inv hut]
    have hsn : ‖s₀ 0 (e₀.symm u) Fin.elim0‖ ^ 2 = (ψ u) ^ 2 * ‖Z₀.symmL ℂ (e₀.symm u) v₀‖ ^ 2 := by
      rw [hsv, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hWu : W u = (ψ u) ^ 2 * ((metricMatrix e₀ u)⁻¹ i₀ i₀) *
        ‖Z₀.symmL ℂ (e₀.symm u) v₀‖ ^ 2 * Real.sqrt (metricMatrix e₀ u).det := if_pos hut
    rw [hsn, hWu]
    by_cases hub : u ∈ Metric.ball u₀ δ
    · have hχ1 : χ u = 1 :=
        χ.one_of_mem_closedBall (le_of_lt (Metric.mem_ball.1 hub))
      have hdχ0 : fderiv ℝ χ u = 0 := by
        have hev : (χ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 u] (fun _ => (1 : ℝ)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hub] with z hz
          exact χ.one_of_mem_closedBall (le_of_lt (Metric.mem_ball.1 hz))
        rw [hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
      set ηd := extDerivForm (zeroForm n (f p)) (e₀.symm u) -
        extDerivForm (zeroForm n (f q)) (e₀.symm u)
      have hcoord : ∀ a : Fin n,
          ηd (fun _ => mfderiv (𝓡 n) (𝓡 n) e₀.symm u (EuclideanSpace.single a 1)) =
            (Real.cos (((p : ℝ) + 1) * u i₀) - Real.cos (((q : ℝ) + 1) * u i₀)) *
              (if a = i₀ then 1 else 0) := fun a => by
        change extDerivForm (zeroForm n (f p)) (e₀.symm u) _ -
          extDerivForm (zeroForm n (f q)) (e₀.symm u) _ = _
        rw [hdf_chart p u hut, hdf_chart q u hut, hfderiv_g p u a, hfderiv_g q u a, hdχ0]
        simp only [zero_apply, mul_zero, zero_mul, zero_add, hχ1, one_mul]
        ring
      have hnsq : normSq1 n (e₀.symm u) ηd =
          (Real.cos (((p : ℝ) + 1) * u i₀) - Real.cos (((q : ℝ) + 1) * u i₀)) ^ 2 *
            ((metricMatrix e₀ u)⁻¹ i₀ i₀) := by
        rw [normSq1_coord_eq he₀ hut]
        simp_rw [hcoord]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · simp; ring
          · intro a' _ ha'; simp [ha']
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [hnsq]; ring
    · have hψ0 : ψ u = 0 := ψ.zero_of_le_dist (not_lt.1 (mt Metric.mem_ball.2 hub))
      rw [hψ0]; ring
  refine no_compact_resolvent_of_oscillatory hOdd.1 hRes (T := T) ?_ hC_pos hT_norm
    (ι s₀) i₀ hW_int hW_nn hW_pos hL2_diff
  intro m uD
  obtain ⟨hTu, hP⟩ := hComm 0 (zeroForm n (f m)) (isSmoothForm_zeroForm (hf_smooth m)) uD
  have hne : ¬ Even (0 + 1) := by decide
  rw [if_neg hne] at hP
  exact ⟨hTu, hP⟩
