import OMAStatements.S_mo_132609

/-!
# Complex almost metrically projective Banach spaces are isometric to `ℓ¹(Γ)`

Complete elementary proof of MathOverflow 132609 (Grothendieck 1955 for complex scalars):
every complex Banach space `E` satisfying `AlmostMetricallyProjective E` is isometrically
isomorphic to `lp (fun _ : Γ => ℂ) 1` for some index type `Γ`.

The proof proceeds in five self-contained steps without Hasumi's theorem, measure theory,
or Radon-Nikodym theory:
1. Canonical quotient lifting `Q : ℓ¹(B_E) →L[ℂ] E` yields for every `ε > 0` a bounded linear
   section `S_ε : E →L[ℂ] ℓ¹(B_E)` with `Q ∘ S_ε = id_E` and `‖S_ε‖ ≤ 1 + ε`.
2. Direct `ℓ¹`-perturbation shows that for every `n : ℕ`, the open set `U_n ⊆ StrongDual ℂ E`
   of nonzero functionals admitting a slice of `B_E` of diameter `< 1 / (n + 1)` is dense.
3. Baire category yields a dense set of strongly exposing functionals in `StrongDual ℂ E`,
   and Hahn-Banach shows every closed `ℂ`-submodule containing all strongly exposed points
   of `B_E` equals `⊤`.
4. For each strongly exposed point `u ∈ B_E`, an ultrafilter limit of localized coordinate
   sums of `S_ε` produces `ψ_u : StrongDual ℂ E` with `ψ_u u = 1` and the exact `L¹`-summand
   identity `‖y‖ = ‖ψ_u y‖ + ‖y - ψ_u y • u‖` for all `y : E`.
5. Quotienting the strongly exposed points by the unit circle gives `Γ`; extremality forces
   biorthogonality `ψ_γ (u_δ) = δ_{γδ}`, yielding a surjective complex linear isometry
   `lp (fun _ : Γ => ℂ) 1 ≃ₗᵢ[ℂ] E`.
-/

namespace OMA.P_mo_132609

open Filter Topology
open scoped BigOperators ENNReal Classical

noncomputable section

section Lp1Helpers

variable {α : Type*}

private lemma lp1_hasSum_norm (a : lp (fun _ : α => ℂ) 1) :
    HasSum (fun i : α => ‖a i‖) ‖a‖ := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have h := lp.hasSum_norm hp a
  simpa using h

private lemma lp1_summable_norm (a : lp (fun _ : α => ℂ) 1) :
    Summable (fun i : α => ‖a i‖) :=
  (lp1_hasSum_norm a).summable

private lemma lp1_norm_eq_tsum (a : lp (fun _ : α => ℂ) 1) :
    ‖a‖ = ∑' i : α, ‖a i‖ :=
  (lp1_hasSum_norm a).tsum_eq.symm

private lemma lp1_sum_norm_le (a : lp (fun _ : α => ℂ) 1) (F : Finset α) :
    ∑ i ∈ F, ‖a i‖ ≤ ‖a‖ := by
  rw [lp1_norm_eq_tsum]
  exact (lp1_summable_norm a).sum_le_tsum F (fun _ _ => norm_nonneg _)

private lemma lp1_eval_norm_le (a : lp (fun _ : α => ℂ) 1) (i : α) :
    ‖a i‖ ≤ ‖a‖ := by
  simpa using lp1_sum_norm_le a {i}

private lemma lp1_norm_le_of_forall_sum_le (a : lp (fun _ : α => ℂ) 1) {C : ℝ}
    (hC : ∀ F : Finset α, ∑ i ∈ F, ‖a i‖ ≤ C) : ‖a‖ ≤ C := by
  rw [lp1_norm_eq_tsum]
  exact (lp1_summable_norm a).tsum_le_of_sum_le hC

private lemma lp1_tail_eq (a : lp (fun _ : α => ℂ) 1) (F : Finset α) :
    ‖a‖ - ∑ i ∈ F, ‖a i‖ = ∑' i : α, if i ∈ F then 0 else ‖a i‖ := by
  have ha := lp1_summable_norm a
  have h1 : ∑' i : α, (if i ∈ F then ‖a i‖ else 0) = ∑ i ∈ F, ‖a i‖ := by
    rw [tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
    refine Finset.sum_congr rfl (fun i hi => by simp [hi])
  have hs1 : Summable (fun i : α => if i ∈ F then ‖a i‖ else 0) :=
    summable_of_ne_finset_zero (s := F) (fun i hi => by simp [hi])
  have hs2 : Summable (fun i : α => if i ∈ F then 0 else ‖a i‖) :=
    ha.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have htot : ‖a‖ = (∑ i ∈ F, ‖a i‖) + ∑' i : α, if i ∈ F then 0 else ‖a i‖ := by
    calc ‖a‖ = ∑' i : α, ‖a i‖ := lp1_norm_eq_tsum a
      _ = ∑' i : α, ((if i ∈ F then ‖a i‖ else 0) + (if i ∈ F then 0 else ‖a i‖)) := by
            congr 1; ext i; split_ifs <;> simp
      _ = (∑' i : α, if i ∈ F then ‖a i‖ else 0) +
          (∑' i : α, if i ∈ F then 0 else ‖a i‖) := hs1.tsum_add hs2
      _ = (∑ i ∈ F, ‖a i‖) + ∑' i : α, if i ∈ F then 0 else ‖a i‖ := by rw [h1]
  linarith

private lemma lp1_tail_sub_le (a b : lp (fun _ : α => ℂ) 1) (F : Finset α) :
    ‖a - b‖ - ∑ i ∈ F, ‖a i - b i‖ ≤ (‖a‖ - ∑ i ∈ F, ‖a i‖) + (‖b‖ - ∑ i ∈ F, ‖b i‖) := by
  have hab : ‖a - b‖ - ∑ i ∈ F, ‖a i - b i‖ = ∑' i : α, if i ∈ F then 0 else ‖a i - b i‖ := by
    simpa [lp.coeFn_sub, Pi.sub_apply] using lp1_tail_eq (a - b) F
  rw [hab, lp1_tail_eq a F, lp1_tail_eq b F]
  have hsa : Summable (fun i : α => if i ∈ F then 0 else ‖a i‖) :=
    (lp1_summable_norm a).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hsb : Summable (fun i : α => if i ∈ F then 0 else ‖b i‖) :=
    (lp1_summable_norm b).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hsab : Summable (fun i : α => if i ∈ F then 0 else ‖a i - b i‖) := by
    have hdiff : Summable (fun i : α => ‖a i - b i‖) := by
      simpa [lp.coeFn_sub, Pi.sub_apply] using lp1_summable_norm (a - b)
    exact hdiff.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  rw [← hsa.tsum_add hsb]
  refine Summable.tsum_le_tsum (fun i => ?_) hsab (hsa.add hsb)
  split_ifs
  · simp
  · exact norm_sub_le _ _

private lemma clm_map_tsum {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →L[ℂ] Y) {g : α → X} (hg : Summable g) :
    f (∑' i : α, g i) = ∑' i : α, f (g i) :=
  (hg.hasSum.map f.toLinearMap.toAddMonoidHom f.continuous).tsum_eq.symm

private lemma tsum_const_smul_c {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ℂ) {g : α → X} (hg : Summable g) :
    (∑' i : α, c • g i) = c • ∑' i : α, g i :=
  (clm_map_tsum (c • ContinuousLinearMap.id ℂ X) hg).symm

private lemma tsum_smul_const_c {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : X) {g : α → ℂ} (hg : Summable g) :
    (∑' i : α, g i • u) = (∑' i : α, g i) • u :=
  (clm_map_tsum ((ContinuousLinearMap.id ℂ ℂ).smulRight u) hg).symm

end Lp1Helpers

/-! ## Section 1: Canonical quotient `ℓ¹(B_E) ↠ E` and `(1 + ε)`-sections -/

section CanonicalQuotient

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private abbrev BallIdx (E : Type) [NormedAddCommGroup E] :=
  { x : E // ‖x‖ ≤ 1 }

private abbrev L1Ball (E : Type) [NormedAddCommGroup E] :=
  lp (fun _ : BallIdx E => ℂ) 1

private lemma summable_ball_smul_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : L1Ball E) :
    Summable (fun i : BallIdx E => ‖a i • i.1‖) := by
  refine (lp1_summable_norm a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
  rw [norm_smul]
  calc ‖a i‖ * ‖i.1‖ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
    _ = ‖a i‖ := mul_one _

private lemma summable_ball_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (a : L1Ball E) :
    Summable (fun i : BallIdx E => a i • i.1) :=
  Summable.of_norm (summable_ball_smul_norm a)

private def canonQuotLin : L1Ball E →ₗ[ℂ] E where
  toFun a := ∑' i : BallIdx E, a i • i.1
  map_add' a b := by
    have ha := summable_ball_smul a
    have hb := summable_ball_smul b
    have hpt : (fun i : BallIdx E => (a + b) i • i.1) =
        (fun i => a i • i.1 + b i • i.1) := by
      ext i
      simp [add_smul]
    rw [hpt, ha.tsum_add hb]
  map_smul' c a := by
    have ha := summable_ball_smul a
    have hpt : (fun i : BallIdx E => (c • a) i • i.1) =
        (fun i => c • (a i • i.1)) := by
      ext i
      simp [smul_smul]
    rw [hpt, RingHom.id_apply, tsum_const_smul_c c ha]

private def canonQuot : L1Ball E →L[ℂ] E :=
  (canonQuotLin E).mkContinuous 1 (fun a => by
    rw [one_mul]
    calc ‖∑' i : BallIdx E, a i • i.1‖
        ≤ ∑' i : BallIdx E, ‖a i • i.1‖ := norm_tsum_le_tsum_norm (summable_ball_smul_norm a)
      _ ≤ ∑' i : BallIdx E, ‖a i‖ := by
          refine Summable.tsum_le_tsum (fun i => ?_) (summable_ball_smul_norm a)
            (lp1_summable_norm a)
          rw [norm_smul]
          calc ‖a i‖ * ‖i.1‖ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
            _ = ‖a i‖ := mul_one _
      _ = ‖a‖ := (lp1_norm_eq_tsum a).symm)

private lemma canonQuot_apply (a : L1Ball E) :
    canonQuot E a = ∑' i : BallIdx E, a i • i.1 := rfl

private lemma norm_canonQuot_apply_le (a : L1Ball E) :
    ‖canonQuot E a‖ ≤ ‖a‖ := by
  have h := (canonQuot E).le_opNorm a
  have h1 : ‖canonQuot E‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  calc ‖canonQuot E a‖ ≤ ‖canonQuot E‖ * ‖a‖ := h
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg a)
    _ = ‖a‖ := one_mul _

private lemma canonQuot_single (i : BallIdx E) (c : ℂ) :
    canonQuot E (lp.single (E := fun _ : BallIdx E => ℂ) 1 i c) = c • i.1 := by
  rw [canonQuot_apply]
  refine (tsum_eq_single i (fun j hj => ?_)).trans ?_
  · simp [lp.single_apply, Pi.single_eq_of_ne hj]
  · simp [lp.single_apply]

private def unitLiftVec (e : E) : L1Ball E :=
  if h : e = 0 then 0
  else
    let u : BallIdx E := ⟨((‖e‖ : ℂ)⁻¹) • e, by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg e),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    lp.single (E := fun _ : BallIdx E => ℂ) 1 u (‖e‖ : ℂ)

private lemma canonQuot_unitLiftVec (e : E) :
    canonQuot E (unitLiftVec E e) = e := by
  unfold unitLiftVec
  split_ifs with h
  · simp [h]
  · dsimp only
    rw [canonQuot_single, smul_smul, mul_inv_cancel₀, one_smul]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)

omit [CompleteSpace E] in
private lemma norm_unitLiftVec (e : E) :
    ‖unitLiftVec E e‖ = ‖e‖ := by
  unfold unitLiftVec
  split_ifs with h
  · simp [h]
  · dsimp only
    let u : BallIdx E := ⟨((‖e‖ : ℂ)⁻¹) • e, by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg e),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    change ‖lp.single (E := fun _ : BallIdx E => ℂ) 1 u (‖e‖ : ℂ)‖ = ‖e‖
    rw [lp1_norm_eq_tsum]
    refine (tsum_eq_single u (fun j hj => ?_)).trans ?_
    · simp [lp.single_apply, Pi.single_eq_of_ne hj]
    · simp [lp.single_apply, Complex.norm_real]

/-- Lifting section from `AlmostMetricallyProjective E`: for every `ε > 0`, there exists
`S : E →L[ℂ] ℓ¹(B_E)` with `canonQuot E ∘ S = id` and `‖S‖ ≤ 1 + ε`. -/
private lemma exists_lifting_of_amp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hE : OMA.S_mo_132609.AlmostMetricallyProjective E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : E →L[ℂ] L1Ball E, (∀ e : E, canonQuot E (S e) = e) ∧ ‖S‖ ≤ 1 + ε := by
  let Y : Submodule ℂ (L1Ball E) := LinearMap.ker (canonQuot E).toLinearMap
  have hY_closed : IsClosed (Y : Set (L1Ball E)) :=
    isClosed_singleton.preimage (canonQuot E).continuous
  have : IsClosed (Y : Set (L1Ball E)) := hY_closed
  let qbar : L1Ball E ⧸ Y →ₗ[ℂ] E := Y.liftQ (canonQuot E).toLinearMap le_rfl
  have hqbar_mk : ∀ a : L1Ball E, qbar (Y.mkQ a) = canonQuot E a := fun _ => rfl
  have hqbar_inj : Function.Injective qbar :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hqbar_surj : Function.Surjective qbar := fun e =>
    ⟨Y.mkQ (unitLiftVec E e), canonQuot_unitLiftVec E e⟩
  let qEquiv : (L1Ball E ⧸ Y) ≃ₗ[ℂ] E := LinearEquiv.ofBijective qbar ⟨hqbar_inj, hqbar_surj⟩
  let eEquiv : E ≃ₗ[ℂ] L1Ball E ⧸ Y := qEquiv.symm
  have heEquiv_apply : ∀ e : E, eEquiv e = Y.mkQ (unitLiftVec E e) := by
    intro e
    apply hqbar_inj
    have h1 : qbar (eEquiv e) = e := qEquiv.apply_symm_apply e
    rw [h1, hqbar_mk, canonQuot_unitLiftVec E e]
  let T : E →L[ℂ] L1Ball E ⧸ Y :=
    eEquiv.toLinearMap.mkContinuous 1 (fun e => by
      rw [one_mul]
      change ‖eEquiv e‖ ≤ ‖e‖
      rw [heEquiv_apply e]
      calc ‖Y.mkQ (unitLiftVec E e)‖ ≤ ‖unitLiftVec E e‖ := Submodule.Quotient.norm_mk_le Y _
        _ = ‖e‖ := norm_unitLiftVec E e)
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  rcases hE (L1Ball E) Y hY_closed T ε hε with ⟨S, hS_lift, hS_norm⟩
  refine ⟨S, ?_, ?_⟩
  · intro e
    have h1 : qbar (Y.mkQ (S e)) = qbar (T e) := congrArg qbar (hS_lift e)
    rw [hqbar_mk] at h1
    have h2 : qbar (T e) = e := qEquiv.apply_symm_apply e
    exact h1.trans h2
  · calc ‖S‖ ≤ (1 + ε) * ‖T‖ := hS_norm
      _ ≤ (1 + ε) * 1 := mul_le_mul_of_nonneg_left hT_norm (by linarith)
      _ = 1 + ε := mul_one _

end CanonicalQuotient

/-! ## Section 2: Strong dual norm, open-dense small-slice sets via direct `ℓ¹`-perturbation -/

section Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma strongDual_re_le_norm (φ : StrongDual ℂ E) {x : E} (hx : ‖x‖ ≤ 1) :
    (φ x).re ≤ ‖φ‖ := by
  calc (φ x).re ≤ ‖φ x‖ := Complex.re_le_norm (φ x)
    _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg φ)
    _ = ‖φ‖ := mul_one _

omit [CompleteSpace E] in
private lemma exists_ball_re_gt_of_lt_norm (φ : StrongDual ℂ E) {c : ℝ} (hc : c < ‖φ‖) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ c < (φ x).re := by
  have hc' : c < ‖φ‖ := hc
  by_cases hφ : φ = 0
  · subst hφ
    simp only [norm_zero] at hc'
    exact ⟨0, by simp, by simpa using hc'⟩
  · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    let r : ℝ := max c 0
    have hr_lt : r < ‖φ‖ := max_lt hc' hpos
    have hnot : ¬ ∀ x : E, ‖φ x‖ ≤ r * ‖x‖ := by
      intro hle
      have hnorm : ‖φ‖ ≤ r := ContinuousLinearMap.opNorm_le_bound φ (le_max_right c 0) hle
      linarith
    push Not at hnot
    rcases hnot with ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      simp at hx
    have hφx0 : φ x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      have : 0 ≤ r * ‖x‖ := mul_nonneg (le_max_right c 0) (norm_nonneg x)
      linarith
    let y : E := ((‖x‖ : ℂ)⁻¹ * (star (φ x) / (‖φ x‖ : ℂ))) • x
    have hy_norm : ‖y‖ ≤ 1 := by
      dsimp [y]
      rw [norm_smul, norm_mul, norm_inv, norm_div, RCLike.norm_conj, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
        Real.norm_of_nonneg (norm_nonneg (φ x))]
      have hxpos : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      have hφxpos : ‖φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hφx0
      field_simp
      exact le_rfl
    have hφy : (φ y).re = ‖φ x‖ / ‖x‖ := by
      dsimp [y]
      rw [map_smul, smul_eq_mul]
      have hmul : (star (φ x)) * (φ x) = ((‖φ x‖ : ℂ) ^ 2) := by
        rw [RCLike.star_def, Complex.conj_mul']
      have hcalc : ((‖x‖ : ℂ)⁻¹ * (star (φ x) / (‖φ x‖ : ℂ))) * φ x =
          ((‖φ x‖ / ‖x‖ : ℝ) : ℂ) := by
        have hφx_ne : (‖φ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφx0)
        calc ((‖x‖ : ℂ)⁻¹ * (star (φ x) / (‖φ x‖ : ℂ))) * φ x
            = (‖x‖ : ℂ)⁻¹ * ((star (φ x) * φ x) / (‖φ x‖ : ℂ)) := by ring
          _ = (‖x‖ : ℂ)⁻¹ * (((‖φ x‖ : ℂ) ^ 2) / (‖φ x‖ : ℂ)) := by rw [hmul]
          _ = (‖x‖ : ℂ)⁻¹ * (‖φ x‖ : ℂ) := by
                rw [sq, mul_div_cancel_right₀ _ hφx_ne]
          _ = ((‖φ x‖ / ‖x‖ : ℝ) : ℂ) := by
                push_cast
                ring
      rw [RCLike.star_def] at hcalc
      rw [hcalc, Complex.ofReal_re]
    refine ⟨y, hy_norm, ?_⟩
    rw [hφy]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr_lt_div : r < ‖φ x‖ / ‖x‖ := (lt_div_iff₀ hxpos).mpr hx
    exact lt_of_le_of_lt (le_max_left c 0) hr_lt_div

/-- The set of nonzero functionals in `StrongDual ℂ E` admitting a slice of the closed unit ball
of diameter strictly less than `1 / (n + 1)`. -/
private def smallSliceSet (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :
    Set (StrongDual ℂ E) :=
  { φ | φ ≠ 0 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ‖φ‖ - α < (φ x).re → ‖φ‖ - α < (φ y).re → ‖x - y‖ < 1 / ((n : ℝ) + 1) }

omit [CompleteSpace E] in
private lemma isOpen_smallSliceSet (n : ℕ) : IsOpen (smallSliceSet E n) := by
  rw [Metric.isOpen_iff]
  intro φ hφ
  rcases hφ with ⟨hφ_ne, α, hα_pos, hslice⟩
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  let r : ℝ := min (‖φ‖ / 2) (α / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, hr_pos, fun ψ hψ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hψ
  have hψ_lt1 : ‖ψ - φ‖ < ‖φ‖ / 2 := lt_of_lt_of_le hψ (min_le_left _ _)
  have hψ_lt2 : ‖ψ - φ‖ < α / 4 := lt_of_lt_of_le hψ (min_le_right _ _)
  have hnorm_diff : ‖φ‖ - ‖ψ‖ ≤ ‖ψ - φ‖ := by
    have h1 := norm_sub_norm_le φ ψ
    rwa [norm_sub_rev] at h1
  have hψ_pos : 0 < ‖ψ‖ := by linarith
  refine ⟨norm_ne_zero_iff.mp hψ_pos.ne', α / 2, by positivity, ?_⟩
  intro x y hx hy hxψ hyψ
  have hre_lift : ∀ z : E, ‖z‖ ≤ 1 → ‖ψ‖ - α / 2 < (ψ z).re → ‖φ‖ - α < (φ z).re := by
    intro z hz hzψ
    have hdiff : ((ψ - φ) z).re ≤ ‖ψ - φ‖ := strongDual_re_le_norm (ψ - φ) hz
    have hsub : ((ψ - φ) z).re = (ψ z).re - (φ z).re := by simp
    linarith
  exact hslice x y hx hy (hre_lift x hx hxψ) (hre_lift y hy hyψ)

private lemma norm_sub_sq_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ((star b) * a).re := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq (a - b), hsq a, hsq b]
  simp only [Complex.sub_re, Complex.sub_im, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma finset_sum_abs_sq_le {ι : Type*} (F : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ F, f i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ F, ∑ j ∈ F, (f i - f j) ^ 2 =
      2 * (F.card : ℝ) * ∑ i ∈ F, (f i) ^ 2 - 2 * (∑ i ∈ F, f i) ^ 2 := by
    have h1 : ∀ i ∈ F, ∑ j ∈ F, (f i - f j) ^ 2 =
        (F.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ F, f j) + ∑ j ∈ F, (f j) ^ 2 := by
      intro i _
      have : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Direct `ℓ¹`-perturbation: given any bounded linear embedding `S₁ : E →L[ℂ] ℓ¹(B_E)` with
`canonQuot E ∘ S₁ = id` and `‖S₁‖ ≤ 2`, every `smallSliceSet E n` is dense in `StrongDual ℂ E`. -/
private lemma dense_smallSliceSet [Nontrivial E]
    (S₁ : E →L[ℂ] L1Ball E) (hS₁_sec : ∀ e : E, canonQuot E (S₁ e) = e)
    (hS₁_norm : ‖S₁‖ ≤ 2) (n : ℕ) :
    Dense (smallSliceSet E n) := by
  rw [Metric.dense_iff]
  intro φ₀ r hr
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hS₁_le : ∀ e : E, ‖S₁ e‖ ≤ 2 * ‖e‖ := fun e => by
    calc ‖S₁ e‖ ≤ ‖S₁‖ * ‖e‖ := S₁.le_opNorm e
      _ ≤ 2 * ‖e‖ := mul_le_mul_of_nonneg_right hS₁_norm (norm_nonneg e)
  have h_le_S₁ : ∀ e : E, ‖e‖ ≤ ‖S₁ e‖ := fun e => by
    have h := norm_canonQuot_apply_le E (S₁ e)
    rwa [hS₁_sec e] at h
  let δ : ℝ := r / 8
  have hδ_pos : 0 < δ := by positivity
  let B : Set E := { x : E | ‖x‖ ≤ 1 }
  let g : E → ℝ := fun x => (φ₀ x).re + δ * ‖S₁ x‖
  have hB_ne : (g '' B).Nonempty := ⟨g 0, 0, by simp [B], rfl⟩
  have hB_bdd : BddAbove (g '' B) := by
    refine ⟨‖φ₀‖ + 2 * δ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (φ₀ x).re ≤ ‖φ₀‖ := strongDual_re_le_norm φ₀ hx
    have h2 : ‖S₁ x‖ ≤ 2 := by
      calc ‖S₁ x‖ ≤ 2 * ‖x‖ := hS₁_le x
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = 2 := mul_one 2
    dsimp [g]
    nlinarith
  let Mg : ℝ := sSup (g '' B)
  have hg_le_Mg : ∀ x : E, ‖x‖ ≤ 1 → g x ≤ Mg := fun x hx =>
    le_csSup hB_bdd ⟨x, hx, rfl⟩
  let η : ℝ := δ * ε / 64
  have hη_pos : 0 < η := by positivity
  have hlt_Mg : Mg - η < Mg := by linarith
  rcases exists_lt_of_lt_csSup hB_ne hlt_Mg with ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩
  -- Pick finite `F` capturing almost all `ℓ¹`-mass of `S₁ x₀`.
  have hhas : HasSum (fun i : BallIdx E => ‖S₁ x₀ i‖) ‖S₁ x₀‖ := lp1_hasSum_norm (S₁ x₀)
  have hmem : Set.Ioi (‖S₁ x₀‖ - ε / 64) ∈ 𝓝 ‖S₁ x₀‖ := Ioi_mem_nhds (by linarith)
  rcases Filter.mem_atTop_sets.mp (hhas hmem) with ⟨F, hF⟩
  have hF_x₀ : ‖S₁ x₀‖ - ∑ i ∈ F, ‖S₁ x₀ i‖ < ε / 64 := by
    have h1 : ‖S₁ x₀‖ - ε / 64 < ∑ i ∈ F, ‖S₁ x₀ i‖ := hF F (Finset.Subset.refl F)
    linarith
  -- Step 1: linear perturbation `φ₁` aligned with `S₁ x₀` on `F`.
  let σ₀ : BallIdx E → ℂ := fun i =>
    if S₁ x₀ i = 0 then 0 else star (S₁ x₀ i) / (‖S₁ x₀ i‖ : ℂ)
  have hσ₀_norm : ∀ i, ‖σ₀ i‖ ≤ 1 := by
    intro i
    dsimp [σ₀]
    split_ifs with h0
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hσ₀_re : ∀ i, (σ₀ i * S₁ x₀ i).re = ‖S₁ x₀ i‖ := by
    intro i
    dsimp [σ₀]
    split_ifs with h0
    · simp [h0]
    · have hne : (‖S₁ x₀ i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hmul : star (S₁ x₀ i) * S₁ x₀ i = (‖S₁ x₀ i‖ : ℂ) ^ 2 := by
        rw [RCLike.star_def, Complex.conj_mul']
      have hcalc : star (S₁ x₀ i) / (‖S₁ x₀ i‖ : ℂ) * S₁ x₀ i = (‖S₁ x₀ i‖ : ℂ) := by
        calc star (S₁ x₀ i) / (‖S₁ x₀ i‖ : ℂ) * S₁ x₀ i
            = (star (S₁ x₀ i) * S₁ x₀ i) / (‖S₁ x₀ i‖ : ℂ) := by ring
          _ = (‖S₁ x₀ i‖ : ℂ) ^ 2 / (‖S₁ x₀ i‖ : ℂ) := by rw [hmul]
          _ = (‖S₁ x₀ i‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hne]
      rw [RCLike.star_def] at hcalc
      rw [hcalc, Complex.ofReal_re]
  let Δ₁Lin : E →ₗ[ℂ] ℂ :=
    { toFun := fun x => (δ : ℂ) * ∑ i ∈ F, σ₀ i * S₁ x i
      map_add' := fun x y => by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul]
        calc (δ : ℂ) * ∑ i ∈ F, σ₀ i * S₁ (c • x) i
            = (δ : ℂ) * ∑ i ∈ F, c * (σ₀ i * S₁ x i) := by
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
                ring
          _ = c * ((δ : ℂ) * ∑ i ∈ F, σ₀ i * S₁ x i) := by
                rw [← Finset.mul_sum]; ring }
  let Δ₁ : StrongDual ℂ E :=
    Δ₁Lin.mkContinuous (2 * δ) (fun x => by
      change ‖(δ : ℂ) * ∑ i ∈ F, σ₀ i * S₁ x i‖ ≤ 2 * δ * ‖x‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hsum : ‖∑ i ∈ F, σ₀ i * S₁ x i‖ ≤ ‖S₁ x‖ := by
        calc ‖∑ i ∈ F, σ₀ i * S₁ x i‖
            ≤ ∑ i ∈ F, ‖σ₀ i * S₁ x i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ F, ‖S₁ x i‖ := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [norm_mul]
                calc ‖σ₀ i‖ * ‖S₁ x i‖ ≤ 1 * ‖S₁ x i‖ :=
                      mul_le_mul_of_nonneg_right (hσ₀_norm i) (norm_nonneg _)
                  _ = ‖S₁ x i‖ := one_mul _
          _ ≤ ‖S₁ x‖ := lp1_sum_norm_le (S₁ x) F
      calc δ * ‖∑ i ∈ F, σ₀ i * S₁ x i‖
          ≤ δ * ‖S₁ x‖ := mul_le_mul_of_nonneg_left hsum hδ_pos.le
        _ ≤ δ * (2 * ‖x‖) := mul_le_mul_of_nonneg_left (hS₁_le x) hδ_pos.le
        _ = 2 * δ * ‖x‖ := by ring)
  have hΔ₁_norm : ‖Δ₁‖ ≤ 2 * δ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  let φ₁ : StrongDual ℂ E := φ₀ + Δ₁
  have hφ₁_apply : ∀ x : E, (φ₁ x).re = (φ₀ x).re + δ * ∑ i ∈ F, (σ₀ i * S₁ x i).re := by
    intro x
    change (φ₀ x + (δ : ℂ) * ∑ i ∈ F, σ₀ i * S₁ x i).re = _
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hφ₁_ub : ∀ x : E, ‖x‖ ≤ 1 →
      (φ₁ x).re ≤ Mg - δ * (‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖) := by
    intro x hx
    rw [hφ₁_apply x]
    have hsum : ∑ i ∈ F, (σ₀ i * S₁ x i).re ≤ ∑ i ∈ F, ‖S₁ x i‖ := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      calc (σ₀ i * S₁ x i).re ≤ ‖σ₀ i * S₁ x i‖ := Complex.re_le_norm _
        _ = ‖σ₀ i‖ * ‖S₁ x i‖ := norm_mul _ _
        _ ≤ 1 * ‖S₁ x i‖ := mul_le_mul_of_nonneg_right (hσ₀_norm i) (norm_nonneg _)
        _ = ‖S₁ x i‖ := one_mul _
    have hg := hg_le_Mg x hx
    dsimp [g] at hg
    nlinarith
  have hφ₁_lb : Mg - η - δ * (ε / 64) < ‖φ₁‖ := by
    have h1 : (φ₁ x₀).re ≤ ‖φ₁‖ := strongDual_re_le_norm φ₁ hx₀
    have h2 : (φ₁ x₀).re = g x₀ - δ * (‖S₁ x₀‖ - ∑ i ∈ F, ‖S₁ x₀ i‖) := by
      rw [hφ₁_apply x₀]
      simp_rw [hσ₀_re]
      dsimp [g]
      ring
    nlinarith
  -- Step 2: quadratic perturbation on the compact closure `K ⊆ ℝ × (F → ℂ)`.
  let proj : E → ℝ × (F → ℂ) := fun x => ((φ₁ x).re, fun i : F => S₁ x i.1)
  let K₀ : Set (ℝ × (F → ℂ)) := proj '' B
  let K : Set (ℝ × (F → ℂ)) := closure K₀
  have hK₀_bdd : Bornology.IsBounded K₀ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × (F → ℂ))]
    refine ⟨max ‖φ₁‖ 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖(φ₁ x).re‖ = |(φ₁ x).re| := rfl
        _ ≤ ‖φ₁ x‖ := Complex.abs_re_le_norm (φ₁ x)
        _ ≤ ‖φ₁‖ * ‖x‖ := φ₁.le_opNorm x
        _ ≤ ‖φ₁‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg φ₁)
        _ = ‖φ₁‖ := mul_one _
        _ ≤ max ‖φ₁‖ 2 := le_max_left _ _
    · rw [pi_norm_le_iff_of_nonneg (le_trans (by norm_num) (le_max_right ‖φ₁‖ 2))]
      intro i
      calc ‖S₁ x i.1‖ ≤ ‖S₁ x‖ := lp1_eval_norm_le (S₁ x) i.1
        _ ≤ 2 * ‖x‖ := hS₁_le x
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = 2 := mul_one _
        _ ≤ max ‖φ₁‖ 2 := le_max_right _ _
  have hK_compact : IsCompact K := hK₀_bdd.isCompact_closure
  have hK_ne : K.Nonempty := ⟨proj 0, subset_closure ⟨0, by simp [B], rfl⟩⟩
  let t : ℝ := min (r / 32) (δ * ε / 256)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let hfun : ℝ × (F → ℂ) → ℝ := fun q => q.1 + t * ∑ i : F, ‖q.2 i‖ ^ 2
  have hhfun_cont : Continuous hfun := by
    refine continuous_fst.add (continuous_const.mul ?_)
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_snd).norm.pow 2
  rcases hK_compact.exists_isMaxOn hK_ne hhfun_cont.continuousOn with ⟨⟨uStar, p⟩, hup_mem, hup_max⟩
  -- Every `(u, z) ∈ K` satisfies `∑ i : F, ‖z i‖ ≤ 2`, hence `‖p i‖ ≤ 2` and `∑ ‖p i‖^2 ≤ 4`.
  have hp_sum_le : ∑ i : F, ‖p i‖ ≤ 2 := by
    have hclosed : IsClosed { q : ℝ × (F → ℂ) | ∑ i : F, ‖q.2 i‖ ≤ 2 } :=
      isClosed_le (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_snd).norm))
        continuous_const
    have hsub : K₀ ⊆ { q : ℝ × (F → ℂ) | ∑ i : F, ‖q.2 i‖ ≤ 2 } := by
      rintro _ ⟨x, hx, rfl⟩
      change ∑ i : F, ‖S₁ x i.1‖ ≤ 2
      rw [Finset.sum_coe_sort F (fun i => ‖S₁ x i‖)]
      calc ∑ i ∈ F, ‖S₁ x i‖ ≤ ‖S₁ x‖ := lp1_sum_norm_le (S₁ x) F
        _ ≤ 2 * ‖x‖ := hS₁_le x
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hx (by norm_num)
        _ = 2 := mul_one 2
    exact (closure_minimal hsub hclosed) hup_mem
  have hp_coord_le : ∀ i : F, ‖p i‖ ≤ 2 := fun i => by
    calc ‖p i‖ ≤ ∑ j : F, ‖p j‖ :=
          Finset.single_le_sum (f := fun j : F => ‖p j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      _ ≤ 2 := hp_sum_le
  have hp_sq_le : ∑ i : F, ‖p i‖ ^ 2 ≤ 4 := by
    calc ∑ i : F, ‖p i‖ ^ 2 ≤ ∑ i : F, 2 * ‖p i‖ := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 : ‖p i‖ ≤ 2 := hp_coord_le i
          calc ‖p i‖ ^ 2 = ‖p i‖ * ‖p i‖ := sq _
            _ ≤ 2 * ‖p i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 2 * ∑ i : F, ‖p i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left hp_sum_le (by norm_num)
      _ = 4 := by norm_num
  have huStar_lb : ‖φ₁‖ - 4 * t ≤ uStar := by
    have hle : ‖φ₁‖ ≤ uStar + 4 * t := by
      by_contra hgt
      push Not at hgt
      rcases exists_ball_re_gt_of_lt_norm φ₁ hgt with ⟨x, hx, hx_gt⟩
      have hmemx : proj x ∈ K := subset_closure ⟨x, hx, rfl⟩
      have hmax : (φ₁ x).re + t * ∑ i : F, ‖S₁ x i.1‖ ^ 2 ≤
          uStar + t * ∑ i : F, ‖p i‖ ^ 2 := hup_max hmemx
      have hnonneg : 0 ≤ t * ∑ i : F, ‖S₁ x i.1‖ ^ 2 :=
        mul_nonneg ht_pos.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have ht4 : t * ∑ i : F, ‖p i‖ ^ 2 ≤ 4 * t := by
        calc t * ∑ i : F, ‖p i‖ ^ 2 ≤ t * 4 := mul_le_mul_of_nonneg_left hp_sq_le ht_pos.le
          _ = 4 * t := mul_comm _ _
      linarith
    linarith
  -- Construct `φ₂(x) = φ₁(x) + 2 t ∑_{i : F} star(p i) * S₁ x i.1`.
  let Δ₂Lin : E →ₗ[ℂ] ℂ :=
    { toFun := fun x => ((2 * t : ℝ) : ℂ) * ∑ i : F, (star (p i)) * S₁ x i.1
      map_add' := fun x y => by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul]
        calc ((2 * t : ℝ) : ℂ) * ∑ i : F, (star (p i)) * S₁ (c • x) i.1
            = ((2 * t : ℝ) : ℂ) * ∑ i : F, c * ((star (p i)) * S₁ x i.1) := by
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
                ring
          _ = c * (((2 * t : ℝ) : ℂ) * ∑ i : F, (star (p i)) * S₁ x i.1) := by
                rw [← Finset.mul_sum]; ring }
  let Δ₂ : StrongDual ℂ E :=
    Δ₂Lin.mkContinuous (8 * t) (fun x => by
      change ‖((2 * t : ℝ) : ℂ) * ∑ i : F, (star (p i)) * S₁ x i.1‖ ≤ 8 * t * ‖x‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ i : F, (star (p i)) * S₁ x i.1‖ ≤ 2 * ‖S₁ x‖ := by
        calc ‖∑ i : F, (star (p i)) * S₁ x i.1‖
            ≤ ∑ i : F, ‖(star (p i)) * S₁ x i.1‖ := norm_sum_le _ _
          _ ≤ ∑ i : F, 2 * ‖S₁ x i.1‖ := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                rw [norm_mul, norm_star]
                exact mul_le_mul_of_nonneg_right (hp_coord_le i) (norm_nonneg _)
          _ = 2 * ∑ i : F, ‖S₁ x i.1‖ := (Finset.mul_sum _ _ _).symm
          _ = 2 * ∑ i ∈ F, ‖S₁ x i‖ := by rw [Finset.sum_coe_sort F (fun i => ‖S₁ x i‖)]
          _ ≤ 2 * ‖S₁ x‖ := mul_le_mul_of_nonneg_left (lp1_sum_norm_le (S₁ x) F) (by norm_num)
      calc 2 * t * ‖∑ i : F, (star (p i)) * S₁ x i.1‖
          ≤ 2 * t * (2 * ‖S₁ x‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 2 * t * (2 * (2 * ‖x‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS₁_le x) (by norm_num))
                (by positivity)
        _ = 8 * t * ‖x‖ := by ring)
  have hΔ₂_norm : ‖Δ₂‖ ≤ 8 * t := LinearMap.mkContinuous_norm_le _ (by positivity) _
  let φ₂ : StrongDual ℂ E := φ₁ + Δ₂
  have hφ₂_apply : ∀ x : E,
      (φ₂ x).re = (φ₁ x).re + 2 * t * ∑ i : F, ((star (p i)) * S₁ x i.1).re := by
    intro x
    change (φ₁ x + ((2 * t : ℝ) : ℂ) * ∑ i : F, (star (p i)) * S₁ x i.1).re = _
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  -- Core exact algebraic inequality from global maximality of `(uStar, p)` on `K`.
  have hquad_K : ∀ q ∈ K,
      q.1 + 2 * t * ∑ i : F, ((star (p i)) * q.2 i).re + t * ∑ i : F, ‖q.2 i - p i‖ ^ 2
        ≤ uStar + 2 * t * ∑ i : F, ‖p i‖ ^ 2 := by
    intro q hq
    have hmax : q.1 + t * ∑ i : F, ‖q.2 i‖ ^ 2 ≤ uStar + t * ∑ i : F, ‖p i‖ ^ 2 := hup_max hq
    have hid : ∑ i : F, ‖q.2 i - p i‖ ^ 2 =
        ∑ i : F, ‖q.2 i‖ ^ 2 + ∑ i : F, ‖p i‖ ^ 2 -
          2 * ∑ i : F, ((star (p i)) * q.2 i).re := by
      simp_rw [norm_sub_sq_complex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hmul : t * ∑ i : F, ‖q.2 i - p i‖ ^ 2 =
        t * ∑ i : F, ‖q.2 i‖ ^ 2 + t * ∑ i : F, ‖p i‖ ^ 2 -
          2 * t * ∑ i : F, ((star (p i)) * q.2 i).re := by
      rw [hid]; ring
    linarith
  let M₂ : ℝ := uStar + 2 * t * ∑ i : F, ‖p i‖ ^ 2
  have hφ₂_norm_eq : ‖φ₂‖ = M₂ := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      rcases exists_ball_re_gt_of_lt_norm φ₂ hgt with ⟨x, hx, hx_gt⟩
      have hq : (φ₁ x).re + 2 * t * ∑ i : F, ((star (p i)) * S₁ x i.1).re +
          t * ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 ≤ M₂ :=
        hquad_K (proj x) (subset_closure ⟨x, hx, rfl⟩)
      have hsq_nn : 0 ≤ t * ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 :=
        mul_nonneg ht_pos.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hre := hφ₂_apply x
      linarith
    · -- Since `(uStar, p) ∈ closure K₀`, continuous `q ↦ q.1 + 2t ∑ Re(star(p i) q.2 i)`
      -- takes values in `K₀` arbitrarily close to `M₂`.
      by_contra hlt
      push Not at hlt
      let Lfun : ℝ × (F → ℂ) → ℝ := fun q => q.1 + 2 * t * ∑ i : F, ((star (p i)) * q.2 i).re
      have hLcont : Continuous Lfun := by
        refine continuous_fst.add (continuous_const.mul ?_)
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact Complex.continuous_re.comp
          (continuous_const.mul ((continuous_apply i).comp continuous_snd))
      have hLp : Lfun (uStar, p) = M₂ := by
        show uStar + 2 * t * ∑ i : F, ((star (p i)) * p i).re = uStar + 2 * t * ∑ i : F, ‖p i‖ ^ 2
        congr 2
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hmem_nhds : { q | ‖φ₂‖ < Lfun q } ∈ 𝓝 (uStar, p) := by
        refine (isOpen_lt continuous_const hLcont).mem_nhds ?_
        change ‖φ₂‖ < Lfun (uStar, p)
        rw [hLp]
        exact hlt
      rcases mem_closure_iff_nhds.mp hup_mem _ hmem_nhds with ⟨q, hq_gt, x, hx, rfl⟩
      have h1 : (φ₂ x).re ≤ ‖φ₂‖ := strongDual_re_le_norm φ₂ hx
      have h2 : Lfun (proj x) = (φ₂ x).re := (hφ₂_apply x).symm
      have h3 : ‖φ₂‖ < Lfun (proj x) := hq_gt
      linarith
  -- Choose `α > 0` small enough to force both finite-part and tail errors `< ε / 4`.
  let α : ℝ := min (δ * ε / 64) (t * (ε / 32) ^ 2 / ((F.card : ℝ) + 1))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le1 : α ≤ δ * ε / 64 := min_le_left _ _
  have hα_le2 : α ≤ t * (ε / 32) ^ 2 / ((F.card : ℝ) + 1) := min_le_right _ _
  have hdist : dist φ₂ φ₀ < r := by
    rw [dist_eq_norm]
    have hdiff : φ₂ - φ₀ = Δ₁ + Δ₂ := by dsimp [φ₂, φ₁]; abel
    rw [hdiff]
    have ht_le : t ≤ r / 32 := min_le_left _ _
    have hδ_eq : δ = r / 8 := rfl
    calc ‖Δ₁ + Δ₂‖ ≤ ‖Δ₁‖ + ‖Δ₂‖ := norm_add_le _ _
      _ ≤ 2 * δ + 8 * t := add_le_add hΔ₁_norm hΔ₂_norm
      _ ≤ 2 * (r / 8) + 8 * (r / 32) := by linarith
      _ < r := by linarith
  have hslice_bound : ∀ x : E, ‖x‖ ≤ 1 → ‖φ₂‖ - α < (φ₂ x).re →
      (∑ i : F, ‖S₁ x i.1 - p i‖ < ε / 32) ∧ (‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖ < ε / 8) := by
    intro x hx hx_slice
    have hq : (φ₁ x).re + 2 * t * ∑ i : F, ((star (p i)) * S₁ x i.1).re +
        t * ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 ≤ M₂ :=
      hquad_K (proj x) (subset_closure ⟨x, hx, rfl⟩)
    have hre := hφ₂_apply x
    rw [hφ₂_norm_eq] at hx_slice
    have hsq_lt : t * ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 < α := by linarith
    have hsum_sq_lt : ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 < α / t := (lt_div_iff₀' ht_pos).mpr hsq_lt
    have hhead_lt : ∑ i : F, ‖S₁ x i.1 - p i‖ < ε / 32 := by
      have hcs := finset_sum_abs_sq_le (F := (Finset.univ : Finset F)) (fun i => ‖S₁ x i.1 - p i‖)
      simp only [Finset.card_univ, Fintype.card_coe] at hcs
      have hcard_le : (F.card : ℝ) * (α / t) ≤ (ε / 32) ^ 2 := by
        have h1 : α / t ≤ (ε / 32) ^ 2 / ((F.card : ℝ) + 1) := by
          rw [div_le_iff₀ ht_pos]
          calc α ≤ t * (ε / 32) ^ 2 / ((F.card : ℝ) + 1) := hα_le2
            _ = (ε / 32) ^ 2 / ((F.card : ℝ) + 1) * t := by ring
        calc (F.card : ℝ) * (α / t)
            ≤ (F.card : ℝ) * ((ε / 32) ^ 2 / ((F.card : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = ((F.card : ℝ) / ((F.card : ℝ) + 1)) * (ε / 32) ^ 2 := by ring
          _ ≤ 1 * (ε / 32) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [div_le_one (by positivity)]
                linarith
          _ = (ε / 32) ^ 2 := one_mul _
      have hsq_strict : (∑ i : F, ‖S₁ x i.1 - p i‖) ^ 2 < (ε / 32) ^ 2 := by
        by_cases hF0 : F.card = 0
        · have h0 : ∑ i : F, ‖S₁ x i.1 - p i‖ = 0 := by
            have : IsEmpty F := Fintype.card_eq_zero_iff.mp (by simpa using hF0)
            simp
          rw [h0, sq, mul_zero]
          positivity
        · have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
          calc (∑ i : F, ‖S₁ x i.1 - p i‖) ^ 2
              ≤ (F.card : ℝ) * ∑ i : F, ‖S₁ x i.1 - p i‖ ^ 2 := hcs
            _ < (F.card : ℝ) * (α / t) := mul_lt_mul_of_pos_left hsum_sq_lt hFpos
            _ ≤ (ε / 32) ^ 2 := hcard_le
      by_contra hge
      push Not at hge
      have hsq_ge : (ε / 32) ^ 2 ≤ (∑ i : F, ‖S₁ x i.1 - p i‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      linarith
    -- Now bound the tail `‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖`.
    have hinner_diff : ∑ i : F, ((star (p i)) * S₁ x i.1).re - ∑ i : F, ‖p i‖ ^ 2 ≤
        2 * ∑ i : F, ‖S₁ x i.1 - p i‖ := by
      have heq : ∑ i : F, ((star (p i)) * S₁ x i.1).re - ∑ i : F, ‖p i‖ ^ 2 =
          ∑ i : F, ((star (p i)) * (S₁ x i.1 - p i)).re := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hpp : ((star (p i)) * p i).re = ‖p i‖ ^ 2 := by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← hpp, ← Complex.sub_re, ← mul_sub]
      rw [heq, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      calc ((star (p i)) * (S₁ x i.1 - p i)).re
          ≤ ‖(star (p i)) * (S₁ x i.1 - p i)‖ := Complex.re_le_norm _
        _ = ‖p i‖ * ‖S₁ x i.1 - p i‖ := by rw [norm_mul, norm_star]
        _ ≤ 2 * ‖S₁ x i.1 - p i‖ := mul_le_mul_of_nonneg_right (hp_coord_le i) (norm_nonneg _)
    have h2t_diff : 2 * t * ∑ i : F, ((star (p i)) * S₁ x i.1).re -
        2 * t * ∑ i : F, ‖p i‖ ^ 2 ≤ 4 * t * (ε / 32) := by
      calc 2 * t * ∑ i : F, ((star (p i)) * S₁ x i.1).re - 2 * t * ∑ i : F, ‖p i‖ ^ 2
          = 2 * t * (∑ i : F, ((star (p i)) * S₁ x i.1).re - ∑ i : F, ‖p i‖ ^ 2) := by ring
        _ ≤ 2 * t * (2 * ∑ i : F, ‖S₁ x i.1 - p i‖) :=
              mul_le_mul_of_nonneg_left hinner_diff (by positivity)
        _ ≤ 2 * t * (2 * (ε / 32)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hhead_lt.le (by norm_num)) (by positivity)
        _ = 4 * t * (ε / 32) := by ring
    have hM₂_eq : M₂ = uStar + 2 * t * ∑ i : F, ‖p i‖ ^ 2 := rfl
    have hφ₁x_lb : uStar - α - 4 * t * (ε / 32) < (φ₁ x).re := by
      linarith
    have hφ₁x_ub := hφ₁_ub x hx
    have ht_le2 : t ≤ δ * ε / 256 := min_le_right _ _
    have htail_lt : ‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖ < ε / 8 := by
      have h4t : 4 * t * (ε / 32) ≤ 4 * t := by
        calc 4 * t * (ε / 32) ≤ 4 * t * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * t := mul_one _
      have hη_eq : η = δ * ε / 64 := rfl
      have hmul : δ * (‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖) < δ * (ε / 8) := by
        linarith
      exact lt_of_mul_lt_mul_left hmul hδ_pos.le
    exact ⟨hhead_lt, htail_lt⟩
  have hdiam : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖φ₂‖ - α < (φ₂ x).re → ‖φ₂‖ - α < (φ₂ y).re → ‖x - y‖ < ε := by
    intro x y hx hy hx_s hy_s
    rcases hslice_bound x hx hx_s with ⟨hx_head, hx_tail⟩
    rcases hslice_bound y hy hy_s with ⟨hy_head, hy_tail⟩
    have hsub : ‖x - y‖ ≤ ‖S₁ x - S₁ y‖ := by
      simpa [map_sub] using h_le_S₁ (x - y)
    have hsplit : ‖S₁ x - S₁ y‖ =
        (∑ i ∈ F, ‖S₁ x i - S₁ y i‖) + (‖S₁ x - S₁ y‖ - ∑ i ∈ F, ‖S₁ x i - S₁ y i‖) := by ring
    have htail_tri : ‖S₁ x - S₁ y‖ - ∑ i ∈ F, ‖S₁ x i - S₁ y i‖ ≤
        (‖S₁ x‖ - ∑ i ∈ F, ‖S₁ x i‖) + (‖S₁ y‖ - ∑ i ∈ F, ‖S₁ y i‖) :=
      lp1_tail_sub_le (S₁ x) (S₁ y) F
    have hhead_tri : ∑ i ∈ F, ‖S₁ x i - S₁ y i‖ ≤
        (∑ i : F, ‖S₁ x i.1 - p i‖) + (∑ i : F, ‖S₁ y i.1 - p i‖) := by
      rw [← Finset.sum_coe_sort F (fun i => ‖S₁ x i - S₁ y i‖), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have := norm_sub_le (S₁ x i.1 - p i) (S₁ y i.1 - p i)
      simpa [sub_sub_sub_cancel_right] using this
    linarith
  have hφ₂_ne : φ₂ ≠ 0 := by
    intro h0
    rcases exists_ne (0 : E) with ⟨e₀, he₀⟩
    let u : E := ((‖e₀‖ : ℂ)⁻¹) • e₀
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg e₀),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
    have h2 : ‖u - (-u)‖ < ε :=
      hdiam u (-u) hu.le (by rw [norm_neg]; exact hu.le) (by simp [h0, hα_pos])
        (by simp [h0, hα_pos])
    have hnorm2 : ‖u - (-u)‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, Real.norm_of_nonneg (by norm_num), hu,
        mul_one]
    linarith
  exact ⟨φ₂, hdist, ⟨hφ₂_ne, α, hα_pos, hdiam⟩⟩

end Perturbation

/-! ## Section 3: Strongly exposed points, Baire category, and Hahn-Banach closure -/

section StronglyExposed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A point `u` in the closed unit ball of `E` is strongly exposed if some unit functional `φ`
attains its maximum `1` at `u` and its slices form a norm neighborhood base at `u`. -/
private def IsStronglyExposed (u : E) : Prop :=
  ‖u‖ ≤ 1 ∧ ∃ φ : StrongDual ℂ E, ‖φ‖ = 1 ∧ (φ u).re = 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ α : ℝ, 0 < α ∧ ∀ x : E, ‖x‖ ≤ 1 → 1 - α < (φ x).re → ‖x - u‖ < δ

omit [CompleteSpace E] in
private lemma norm_eq_one_of_stronglyExposed {u : E} (hu : IsStronglyExposed u) :
    ‖u‖ = 1 := by
  rcases hu with ⟨hu_le, φ, hφ_norm, hφu, _⟩
  have h1 : 1 ≤ ‖u‖ := by
    calc (1 : ℝ) = (φ u).re := hφu.symm
      _ ≤ ‖φ u‖ := Complex.re_le_norm _
      _ ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
      _ = ‖u‖ := by rw [hφ_norm, one_mul]
  exact le_antisymm hu_le h1

omit [CompleteSpace E] in
private lemma isExtreme_of_stronglyExposed {u : E} (hu : IsStronglyExposed u)
    {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : u = t • v + (1 - t) • w) : v = u := by
  rcases hu with ⟨_, φ, hφ_norm, hφu, hslice⟩
  have hv_le : (φ v).re ≤ 1 := by simpa [hφ_norm] using strongDual_re_le_norm φ hv
  have hw_le : (φ w).re ≤ 1 := by simpa [hφ_norm] using strongDual_re_le_norm φ hw
  have hrsmul : ∀ (r : ℝ) (z : E), (φ (r • z)).re = r * (φ z).re := fun r z => by
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hlin : (φ u).re = t * (φ v).re + (1 - t) * (φ w).re := by
    rw [hcomb, map_add, Complex.add_re, hrsmul, hrsmul]
  have hφv : (φ v).re = 1 := by nlinarith
  apply eq_of_sub_eq_zero
  rw [← norm_eq_zero]
  by_contra hne
  have hpos : 0 < ‖v - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  rcases hslice ‖v - u‖ hpos with ⟨α, hα_pos, hα⟩
  have hlt := hα v hv (by linarith)
  exact lt_irrefl _ hlt

/-- Every functional in `⋂ n, smallSliceSet E n` strongly exposes a point of `B_E` at which
it attains its operator norm. -/
private lemma exists_stronglyExposed_of_mem_iInter {φ : StrongDual ℂ E}
    (hφ : φ ∈ ⋂ n : ℕ, smallSliceSet E n) :
    ∃ u : E, IsStronglyExposed u ∧ (φ u).re = ‖φ‖ := by
  have hmem : ∀ n : ℕ, φ ∈ smallSliceSet E n := Set.mem_iInter.mp hφ
  have hφ_ne : φ ≠ 0 := (hmem 0).1
  have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
  choose α hα_pos hα_diam using fun n => (hmem n).2
  -- Decreasing thresholds `β n ≤ min (α k) (1 / (n + 1))` for all `k ≤ n`.
  let β : ℕ → ℝ := fun n =>
    Nat.rec (min (α 0) 1) (fun k acc => min acc (min (α (k + 1)) (1 / ((k : ℝ) + 2)))) n
  have hβ_pos : ∀ n, 0 < β n := by
    intro n
    induction n with
    | zero => exact lt_min (hα_pos 0) zero_lt_one
    | succ k ih => exact lt_min ih (lt_min (hα_pos (k + 1)) (by positivity))
  have hβ_le_α : ∀ {k n : ℕ}, k ≤ n → β n ≤ α k := by
    intro k n hkn
    induction hkn with
    | refl =>
      cases k with
      | zero => exact min_le_left _ _
      | succ j => exact le_trans (min_le_right _ _) (min_le_left _ _)
    | @step m hm ih => exact le_trans (min_le_left _ _) ih
  have hβ_le_inv : ∀ n : ℕ, β n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      dsimp [β]
      norm_num
    | succ k =>
      have h1 : β (k + 1) ≤ 1 / ((k : ℝ) + 2) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rwa [h2]
  have hex : ∀ n : ℕ, ∃ x : E, ‖x‖ ≤ 1 ∧ ‖φ‖ - β n < (φ x).re := fun n =>
    exists_ball_re_gt_of_lt_norm φ (by linarith [hβ_pos n])
  choose x hx_norm hx_re using hex
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    rcases exists_nat_one_div_lt hδ with ⟨N, hN⟩
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have hm' : ‖φ‖ - α N < (φ (x m)).re := lt_of_le_of_lt (by linarith [hβ_le_α hm]) (hx_re m)
    have hk' : ‖φ‖ - α N < (φ (x k)).re := lt_of_le_of_lt (by linarith [hβ_le_α hk]) (hx_re k)
    exact lt_trans (hα_diam N (x m) (x k) (hx_norm m) (hx_norm k) hm' hk') hN
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨u, hu_tend⟩
  have hu_norm : ‖u‖ ≤ 1 :=
    le_of_tendsto hu_tend.norm (Eventually.of_forall hx_norm)
  have hre_tend : Tendsto (fun n => (φ (x n)).re) atTop (𝓝 (φ u).re) :=
    (Complex.continuous_re.comp φ.continuous).continuousAt.tendsto.comp hu_tend
  have hφu_eq : (φ u).re = ‖φ‖ := by
    apply le_antisymm (strongDual_re_le_norm φ hu_norm)
    have hinv_tend : Tendsto (fun n : ℕ => ‖φ‖ - 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖φ‖ - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hinv_tend
    exact le_of_tendsto_of_tendsto hinv_tend hre_tend (Eventually.of_forall fun n => by
      have h1 := hx_re n
      have h2 := hβ_le_inv n
      linarith)
  let φ' : StrongDual ℂ E := ((‖φ‖ : ℂ)⁻¹) • φ
  have hφ'_norm : ‖φ'‖ = 1 := by
    dsimp [φ']
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
      inv_mul_cancel₀ hφ_pos.ne']
  have hφ'_re : ∀ y : E, (φ' y).re = (φ y).re / ‖φ‖ := by
    intro y
    change (((‖φ‖ : ℂ)⁻¹) * φ y).re = (φ y).re / ‖φ‖
    have heq : ((‖φ‖ : ℂ)⁻¹) = ((‖φ‖⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.re_ofReal_mul, inv_mul_eq_div]
  have hφ'u : (φ' u).re = 1 := by
    rw [hφ'_re u, hφu_eq, div_self hφ_pos.ne']
  refine ⟨u, ⟨hu_norm, φ', hφ'_norm, hφ'u, ?_⟩, hφu_eq⟩
  intro δ hδ
  rcases exists_nat_one_div_lt (show 0 < δ / 2 by positivity) with ⟨N, hN⟩
  refine ⟨α N / ‖φ‖, div_pos (hα_pos N) hφ_pos, fun y hy hy_gt => ?_⟩
  have hy_φ : ‖φ‖ - α N < (φ y).re := by
    rw [hφ'_re y] at hy_gt
    have hmul := (lt_div_iff₀ hφ_pos).mp hy_gt
    have hmul2 : (1 - α N / ‖φ‖) * ‖φ‖ = ‖φ‖ - α N := by
      field_simp [hφ_pos.ne']
    linarith
  have hdist_le : ∀ m ≥ N, ‖y - x m‖ ≤ 1 / ((N : ℝ) + 1) := by
    intro m hm
    have hm' : ‖φ‖ - α N < (φ (x m)).re := lt_of_le_of_lt (by linarith [hβ_le_α hm]) (hx_re m)
    exact (hα_diam N y (x m) hy (hx_norm m) hy_φ hm').le
  have htend_norm : Tendsto (fun m => ‖y - x m‖) atTop (𝓝 ‖y - u‖) :=
    (tendsto_const_nhds.sub hu_tend).norm
  have hle_u : ‖y - u‖ ≤ 1 / ((N : ℝ) + 1) :=
    le_of_tendsto htend_norm (eventually_atTop.mpr ⟨N, hdist_le⟩)
  linarith

/-- Any closed `ℂ`-submodule of `E` containing every strongly exposed point of `B_E` equals `⊤`. -/
private lemma eq_top_of_isClosed_of_stronglyExposed_subset [Nontrivial E]
    (S₁ : E →L[ℂ] L1Ball E) (hS₁_sec : ∀ e : E, canonQuot E (S₁ e) = e)
    (hS₁_norm : ‖S₁‖ ≤ 2)
    (W : Submodule ℂ E) (hW_closed : IsClosed (W : Set E))
    (hW_sub : ∀ u : E, IsStronglyExposed u → u ∈ W) : W = ⊤ := by
  have : IsClosed (W : Set E) := hW_closed
  by_contra hne
  have hnot_all : ¬ ∀ x : E, x ∈ W := fun hall =>
    hne (Submodule.eq_top_iff'.mpr hall)
  push Not at hnot_all
  rcases hnot_all with ⟨x₀, hx₀⟩
  have hq_ne : W.mkQ x₀ ≠ 0 := by
    intro h0
    exact hx₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  have hq_norm_ne : ‖W.mkQ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
  rcases exists_dual_vector ℂ (W.mkQ x₀) hq_norm_ne with ⟨g, _, hgx₀⟩
  let qCLM : E →L[ℂ] E ⧸ W :=
    W.mkQ.mkContinuous 1 (fun x => by rw [one_mul]; exact Submodule.Quotient.norm_mk_le W x)
  let φ₀ : StrongDual ℂ E := g.comp qCLM
  have hφ₀_zero : ∀ w ∈ W, φ₀ w = 0 := by
    intro w hw
    change g (W.mkQ w) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    have hx : φ₀ x₀ = 0 := by simp [h0]
    change g (W.mkQ x₀) = 0 at hx
    rw [hgx₀] at hx
    exact hq_norm_ne (Complex.ofReal_eq_zero.mp hx)
  have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  have hdense : Dense (⋂ n : ℕ, smallSliceSet E n) :=
    dense_iInter_of_isOpen_nat (fun n => isOpen_smallSliceSet n)
      (fun n => dense_smallSliceSet S₁ hS₁_sec hS₁_norm n)
  rw [Metric.dense_iff] at hdense
  rcases hdense φ₀ (‖φ₀‖ / 2) (by positivity) with ⟨φ, hφ_ball, hφ_mem⟩
  rw [Metric.mem_ball, dist_eq_norm] at hφ_ball
  rcases exists_stronglyExposed_of_mem_iInter hφ_mem with ⟨u, hu_se, hφu⟩
  have huW : u ∈ W := hW_sub u hu_se
  have hφ₀u : φ₀ u = 0 := hφ₀_zero u huW
  have h1 : ‖φ‖ ≤ ‖φ - φ₀‖ := by
    have hsub : (φ - φ₀) u = φ u := by simp [hφ₀u]
    calc ‖φ‖ = (φ u).re := hφu.symm
      _ = ((φ - φ₀) u).re := by rw [hsub]
      _ ≤ ‖φ - φ₀‖ := strongDual_re_le_norm (φ - φ₀) hu_se.1
  have h2 : ‖φ₀‖ - ‖φ‖ ≤ ‖φ - φ₀‖ := by
    have h := norm_sub_norm_le φ₀ φ
    rwa [norm_sub_rev] at h
  linarith

end StronglyExposed

/-! ## Section 4: Exact `L¹`-summand at every strongly exposed point -/

section L1Summand

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Localized remainder bound for any `a : L1Ball E` and angle choice `θ : BallIdx E → ℂ`
supported on `D ⊆ BallIdx E` with `‖i.1 - θ i • u‖ ≤ δ` on `D`. -/
private lemma localized_sub_norm_bound {u : E} (hu_norm : ‖u‖ = 1)
    {D : Set (BallIdx E)} {θ : BallIdx E → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hθ_norm : ∀ i, ‖θ i‖ ≤ 1)
    (hθ_zero : ∀ i, i ∉ D → θ i = 0)
    (hθ_close : ∀ i, i ∈ D → ‖i.1 - θ i • u‖ ≤ δ)
    (a : L1Ball E) :
    ‖canonQuot E a - (∑' i : BallIdx E, θ i * a i) • u‖ ≤
      δ * ‖a‖ + ∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖ := by
  have hlam_sum : Summable (fun i : BallIdx E => θ i * a i) := by
    refine Summable.of_norm_bounded (lp1_summable_norm a) (fun i => ?_)
    rw [norm_mul]
    calc ‖θ i‖ * ‖a i‖ ≤ 1 * ‖a i‖ := mul_le_mul_of_nonneg_right (hθ_norm i) (norm_nonneg _)
      _ = ‖a i‖ := one_mul _
  let fIn : BallIdx E → E := fun i => if i ∈ D then a i • (i.1 - θ i • u) else 0
  let fOut : BallIdx E → E := fun i => if i ∈ D then 0 else a i • i.1
  have hfIn_norm : Summable (fun i => ‖fIn i‖) := by
    refine ((lp1_summable_norm a).mul_left δ).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    dsimp [fIn]
    split_ifs with hi
    · rw [norm_smul, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hθ_close i hi) (norm_nonneg _)
    · simp; positivity
  have hsOut : Summable (fun i : BallIdx E => if i ∈ D then 0 else ‖a i‖) :=
    (lp1_summable_norm a).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hfOut_norm : Summable (fun i => ‖fOut i‖) := by
    refine hsOut.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    dsimp [fOut]
    split_ifs with hi
    · simp
    · rw [norm_smul]
      calc ‖a i‖ * ‖i.1‖ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
        _ = ‖a i‖ := mul_one _
  have hfIn_sum : Summable fIn := Summable.of_norm hfIn_norm
  have hfOut_sum : Summable fOut := Summable.of_norm hfOut_norm
  have hsum_u : Summable (fun i : BallIdx E => (θ i * a i) • u) := by
    refine Summable.of_norm_bounded (lp1_summable_norm a) (fun i => ?_)
    rw [norm_smul, norm_mul, hu_norm, mul_one]
    calc ‖θ i‖ * ‖a i‖ ≤ 1 * ‖a i‖ := mul_le_mul_of_nonneg_right (hθ_norm i) (norm_nonneg _)
      _ = ‖a i‖ := one_mul _
  have hsub_eq : canonQuot E a - (∑' i : BallIdx E, θ i * a i) • u =
      (∑' i : BallIdx E, fIn i) + (∑' i : BallIdx E, fOut i) := by
    rw [canonQuot_apply, ← tsum_smul_const_c u hlam_sum,
      ← (summable_ball_smul a).tsum_sub hsum_u, ← hfIn_sum.tsum_add hfOut_sum]
    congr 1
    ext i
    dsimp [fIn, fOut]
    split_ifs with hi
    · rw [smul_sub, add_zero, mul_comm, mul_smul]
    · rw [hθ_zero i hi, zero_mul, zero_smul, sub_zero, zero_add]
  have hnorm_in : ‖∑' i : BallIdx E, fIn i‖ ≤ δ * ‖a‖ := by
    calc ‖∑' i : BallIdx E, fIn i‖
        ≤ ∑' i : BallIdx E, ‖fIn i‖ := norm_tsum_le_tsum_norm hfIn_norm
      _ ≤ ∑' i : BallIdx E, δ * ‖a i‖ := by
            refine Summable.tsum_le_tsum (fun i => ?_) hfIn_norm ((lp1_summable_norm a).mul_left δ)
            dsimp [fIn]
            split_ifs with hi
            · rw [norm_smul, mul_comm δ]
              exact mul_le_mul_of_nonneg_left (hθ_close i hi) (norm_nonneg _)
            · simp; positivity
      _ = δ * ‖a‖ := by rw [tsum_mul_left, lp1_norm_eq_tsum]
  have hnorm_out : ‖∑' i : BallIdx E, fOut i‖ ≤
      ∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖ := by
    calc ‖∑' i : BallIdx E, fOut i‖
        ≤ ∑' i : BallIdx E, ‖fOut i‖ := norm_tsum_le_tsum_norm hfOut_norm
      _ ≤ ∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖ := by
            refine Summable.tsum_le_tsum (fun i => ?_) hfOut_norm hsOut
            dsimp [fOut]
            split_ifs with hi
            · simp
            · rw [norm_smul]
              calc ‖a i‖ * ‖i.1‖ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
                _ = ‖a i‖ := mul_one _
  rw [hsub_eq]
  exact le_trans (norm_add_le _ _) (add_le_add hnorm_in hnorm_out)

/-- Mass outside the `δ`-tube around `𝕋 • u` vanishes linearly in `ε / α` for a lift of `u`. -/
private lemma localized_out_mass_bound {u : E} {φ : StrongDual ℂ E}
    (hφ_norm : ‖φ‖ = 1) (hφu : (φ u).re = 1)
    {δ α ε : ℝ} (hα : 0 < α)
    (hslice : ∀ x : E, ‖x‖ ≤ 1 → 1 - α < (φ x).re → ‖x - u‖ < δ)
    (a : L1Ball E) (ha_sec : canonQuot E a = u) (ha_norm : ‖a‖ ≤ 1 + ε) :
    let D : Set (BallIdx E) := { i : BallIdx E | ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖i.1 - θ • u‖ < δ }
    (∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖) ≤ ε / α := by
  intro D
  have hsOut : Summable (fun i : BallIdx E => if i ∈ D then 0 else ‖a i‖) :=
    (lp1_summable_norm a).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hsIn : Summable (fun i : BallIdx E => if i ∈ D then ‖a i‖ else 0) :=
    (lp1_summable_norm a).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
  have hφ_sum_c : Summable (fun i : BallIdx E => φ (a i • i.1)) := by
    refine Summable.of_norm_bounded (lp1_summable_norm a) (fun i => ?_)
    calc ‖φ (a i • i.1)‖ ≤ ‖φ‖ * ‖a i • i.1‖ := φ.le_opNorm _
      _ = ‖a i‖ * ‖i.1‖ := by rw [hφ_norm, one_mul, norm_smul]
      _ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
      _ = ‖a i‖ := mul_one _
  have hφ_sum : Summable (fun i : BallIdx E => (φ (a i • i.1)).re) :=
    (hφ_sum_c.hasSum.map Complex.reCLM.toLinearMap.toAddMonoidHom Complex.reCLM.continuous).summable
  have hre_u : (1 : ℝ) = ∑' i : BallIdx E, (φ (a i • i.1)).re := by
    have h1 : φ u = ∑' i : BallIdx E, φ (a i • i.1) := by
      rw [← ha_sec, canonQuot_apply]
      exact clm_map_tsum φ (summable_ball_smul a)
    have h2 : (∑' i : BallIdx E, φ (a i • i.1)).re =
        ∑' i : BallIdx E, (φ (a i • i.1)).re :=
      (hφ_sum_c.hasSum.map Complex.reCLM.toLinearMap.toAddMonoidHom
        Complex.reCLM.continuous).tsum_eq.symm
    calc (1 : ℝ) = (φ u).re := hφu.symm
      _ = (∑' i : BallIdx E, φ (a i • i.1)).re := congrArg Complex.re h1
      _ = ∑' i : BallIdx E, (φ (a i • i.1)).re := h2
  have hpt_le : ∀ i : BallIdx E,
      (φ (a i • i.1)).re ≤
        (if i ∈ D then ‖a i‖ else 0) + (1 - α) * (if i ∈ D then 0 else ‖a i‖) := by
    intro i
    split_ifs with hi
    · simp only [mul_zero, add_zero]
      calc (φ (a i • i.1)).re ≤ ‖φ (a i • i.1)‖ := Complex.re_le_norm _
        _ ≤ ‖φ‖ * ‖a i • i.1‖ := φ.le_opNorm _
        _ = ‖a i‖ * ‖i.1‖ := by rw [hφ_norm, one_mul, norm_smul]
        _ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left i.2 (norm_nonneg _)
        _ = ‖a i‖ := mul_one _
    · simp only [zero_add]
      by_cases hc0 : a i = 0
      · simp [hc0]
      · let c : ℂ := a i
        have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
        let ζ : ℂ := c / (‖c‖ : ℂ)
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp [ζ]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
        let w : E := ζ • i.1
        have hw_norm : ‖w‖ ≤ 1 := by
          dsimp [w]; rw [norm_smul, hζ_norm, one_mul]; exact i.2
        have hw_re : (φ w).re ≤ 1 - α := by
          by_contra hgt
          push Not at hgt
          have hclose : ‖w - u‖ < δ := hslice w hw_norm hgt
          have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          have hi_mem : i ∈ D := by
            refine ⟨ζ⁻¹, by rw [norm_inv, hζ_norm, inv_one], ?_⟩
            have hdiff : i.1 - ζ⁻¹ • u = ζ⁻¹ • (w - u) := by
              dsimp [w]
              rw [smul_sub, smul_smul, inv_mul_cancel₀ hζ_ne, one_smul]
            rw [hdiff, norm_smul, norm_inv, hζ_norm, inv_one, one_mul]
            exact hclose
          exact hi hi_mem
        have hcw : c • i.1 = ((‖c‖ : ℝ) : ℂ) • w := by
          symm
          dsimp [w, ζ]
          rw [← Complex.coe_smul, smul_smul]
          congr 1
          field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne']
        have hre_cw : (φ (c • i.1)).re = ‖c‖ * (φ w).re := by
          rw [hcw, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        change (φ (c • i.1)).re ≤ (1 - α) * ‖c‖
        rw [hre_cw]
        exact mul_le_mul_of_nonneg_left hw_re hc_pos.le |>.trans_eq (mul_comm _ _)
  have htot_le : (1 : ℝ) ≤
      (∑' i : BallIdx E, if i ∈ D then ‖a i‖ else 0) +
      (1 - α) * (∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖) := by
    calc (1 : ℝ) = ∑' i : BallIdx E, (φ (a i • i.1)).re := hre_u
      _ ≤ ∑' i : BallIdx E,
            ((if i ∈ D then ‖a i‖ else 0) + (1 - α) * (if i ∈ D then 0 else ‖a i‖)) :=
          Summable.tsum_le_tsum hpt_le hφ_sum (hsIn.add (hsOut.mul_left (1 - α)))
      _ = (∑' i : BallIdx E, if i ∈ D then ‖a i‖ else 0) +
          (1 - α) * (∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖) := by
          rw [hsIn.tsum_add (hsOut.mul_left (1 - α)), tsum_mul_left]
  have hsplit_a : (∑' i : BallIdx E, if i ∈ D then ‖a i‖ else 0) +
      (∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖) = ‖a‖ := by
    rw [← hsIn.tsum_add hsOut, lp1_norm_eq_tsum]
    congr 1; ext i; split_ifs <;> simp
  have hα_mul : α * (∑' i : BallIdx E, if i ∈ D then 0 else ‖a i‖) ≤ ε := by linarith
  exact (le_div_iff₀' hα).mpr hα_mul

/-- Every strongly exposed point `u ∈ B_E` spans an exact `L¹`-summand of `E`:
there exists `ψ : StrongDual ℂ E` with `ψ u = 1` and `‖y‖ = ‖ψ y‖ + ‖y - ψ y • u‖` for all `y`. -/
private lemma exists_l1_summand_of_stronglyExposed
    (hE : OMA.S_mo_132609.AlmostMetricallyProjective E)
    {u : E} (hu : IsStronglyExposed u) :
    ∃ ψ : StrongDual ℂ E, ψ u = 1 ∧ ∀ y : E, ‖y‖ = ‖ψ y‖ + ‖y - ψ y • u‖ := by
  have hu_norm : ‖u‖ = 1 := norm_eq_one_of_stronglyExposed hu
  rcases hu with ⟨_, φ, hφ_norm, hφu, hslice⟩
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
  choose α hα_pos hα_slice using fun k => hslice (δ k) (hδ_pos k)
  let ε : ℕ → ℝ := fun k => min (1 / ((k : ℝ) + 1)) (α k / ((k : ℝ) + 1))
  have hε_pos : ∀ k, 0 < ε k := fun k => lt_min (by positivity) (div_pos (hα_pos k) (by positivity))
  have hε_le_inv : ∀ k, ε k ≤ 1 / ((k : ℝ) + 1) := fun k => min_le_left _ _
  have hε_le1 : ∀ k, ε k ≤ 1 := fun k =>
    le_trans (hε_le_inv k) (by rw [div_le_one (by positivity)]; linarith)
  have hε_div : ∀ k, ε k / α k ≤ 1 / ((k : ℝ) + 1) := fun k => by
    rw [div_le_iff₀ (hα_pos k)]
    calc ε k ≤ α k / ((k : ℝ) + 1) := min_le_right _ _
      _ = 1 / ((k : ℝ) + 1) * α k := by ring
  choose S hS_sec hS_norm using fun k => exists_lifting_of_amp hE (hε_pos k)
  let D : ℕ → Set (BallIdx E) := fun k =>
    { i : BallIdx E | ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖i.1 - θ • u‖ < δ k }
  let θ : ℕ → BallIdx E → ℂ := fun k i =>
    if h : i ∈ D k then Classical.choose h else 0
  have hθ_norm_le : ∀ k i, ‖θ k i‖ ≤ 1 := by
    intro k i; dsimp [θ]; split_ifs with h
    · exact (Classical.choose_spec h).1.le
    · simp
  have hθ_zero : ∀ k i, i ∉ D k → θ k i = 0 := fun k i hi => dif_neg hi
  have hθ_close : ∀ k i, i ∈ D k → ‖i.1 - θ k i • u‖ ≤ δ k := by
    intro k i hi; dsimp [θ]; rw [dif_pos hi]; exact (Classical.choose_spec hi).2.le
  have hlam_sum : ∀ k (y : E), Summable (fun i : BallIdx E => θ k i * S k y i) := by
    intro k y
    refine Summable.of_norm_bounded (lp1_summable_norm (S k y)) (fun i => ?_)
    rw [norm_mul]
    calc ‖θ k i‖ * ‖S k y i‖ ≤ 1 * ‖S k y i‖ :=
          mul_le_mul_of_nonneg_right (hθ_norm_le k i) (norm_nonneg _)
      _ = ‖S k y i‖ := one_mul _
  let lam : ℕ → E → ℂ := fun k y => ∑' i : BallIdx E, θ k i * S k y i
  have hlam_add : ∀ k y₁ y₂, lam k (y₁ + y₂) = lam k y₁ + lam k y₂ := by
    intro k y₁ y₂
    dsimp [lam]
    have hpt : (fun i : BallIdx E => θ k i * S k (y₁ + y₂) i) =
        (fun i => θ k i * S k y₁ i + θ k i * S k y₂ i) := by
      ext i; simp [map_add, mul_add]
    rw [hpt, (hlam_sum k y₁).tsum_add (hlam_sum k y₂)]
  have hlam_smul : ∀ k (c : ℂ) y, lam k (c • y) = c * lam k y := by
    intro k c y
    dsimp [lam]
    have hpt : (fun i : BallIdx E => θ k i * S k (c • y) i) =
        (fun i => c * (θ k i * S k y i)) := by
      ext i; simp [map_smul, mul_left_comm]
    rw [hpt, tsum_mul_left]
  -- Decomposition inequality for every `k` and `y`.
  have hsplit_ineq : ∀ k (y : E),
      ‖lam k y‖ + ‖y - lam k y • u‖ ≤ (1 + ε k + 2 * δ k) * ‖y‖ := by
    intro k y
    have hsub := localized_sub_norm_bound hu_norm (hδ_pos k).le (hθ_norm_le k) (hθ_zero k)
      (hθ_close k) (S k y)
    rw [hS_sec k y] at hsub
    have hsIn : Summable (fun i : BallIdx E => if i ∈ D k then ‖S k y i‖ else 0) :=
      (lp1_summable_norm (S k y)).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
    have hsOut : Summable (fun i : BallIdx E => if i ∈ D k then 0 else ‖S k y i‖) :=
      (lp1_summable_norm (S k y)).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
        (fun i => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
    have hlam_norm_sum : Summable (fun i : BallIdx E => ‖θ k i * S k y i‖) := by
      refine hsIn.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      dsimp [θ]; split_ifs with hi
      · rw [norm_mul, (Classical.choose_spec hi).1, one_mul]
      · simp
    have hnorm_lam : ‖lam k y‖ ≤ ∑' i : BallIdx E, if i ∈ D k then ‖S k y i‖ else 0 := by
      calc ‖∑' i : BallIdx E, θ k i * S k y i‖
          ≤ ∑' i : BallIdx E, ‖θ k i * S k y i‖ := norm_tsum_le_tsum_norm hlam_norm_sum
        _ ≤ ∑' i : BallIdx E, if i ∈ D k then ‖S k y i‖ else 0 := by
              refine Summable.tsum_le_tsum (fun i => ?_) hlam_norm_sum hsIn
              dsimp [θ]; split_ifs with hi
              · rw [norm_mul, (Classical.choose_spec hi).1, one_mul]
              · simp
    have hsum_split : (∑' i : BallIdx E, if i ∈ D k then ‖S k y i‖ else 0) +
        (∑' i : BallIdx E, if i ∈ D k then 0 else ‖S k y i‖) = ‖S k y‖ := by
      rw [← hsIn.tsum_add hsOut, lp1_norm_eq_tsum]
      congr 1; ext i; split_ifs <;> simp
    have hS_y_le : ‖S k y‖ ≤ (1 + ε k) * ‖y‖ := by
      calc ‖S k y‖ ≤ ‖S k‖ * ‖y‖ := (S k).le_opNorm y
        _ ≤ (1 + ε k) * ‖y‖ := mul_le_mul_of_nonneg_right (hS_norm k) (norm_nonneg y)
    have hδS : δ k * ‖S k y‖ ≤ 2 * δ k * ‖y‖ := by
      have h1 : 1 + ε k ≤ 2 := by linarith [hε_le1 k]
      calc δ k * ‖S k y‖ ≤ δ k * ((1 + ε k) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hS_y_le (hδ_pos k).le
        _ ≤ δ k * (2 * ‖y‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg y)) (hδ_pos k).le
        _ = 2 * δ k * ‖y‖ := by ring
    change ‖lam k y‖ + ‖y - (∑' i, θ k i * S k y i) • u‖ ≤ (1 + ε k + 2 * δ k) * ‖y‖
    linarith
  -- Convergence `lam k u → 1`.
  have hlam_u_close : ∀ k : ℕ, ‖1 - lam k u‖ ≤ 3 / ((k : ℝ) + 1) := by
    intro k
    have hSu_le : ‖S k u‖ ≤ 1 + ε k := by
      calc ‖S k u‖ ≤ ‖S k‖ * ‖u‖ := (S k).le_opNorm u
        _ ≤ (1 + ε k) * 1 := by
              rw [hu_norm]; exact mul_le_mul_of_nonneg_right (hS_norm k) (by norm_num)
        _ = 1 + ε k := mul_one _
    have hout := localized_out_mass_bound hφ_norm hφu (hα_pos k) (hα_slice k) (S k u)
      (hS_sec k u) hSu_le
    have hsub := localized_sub_norm_bound hu_norm (hδ_pos k).le (hθ_norm_le k) (hθ_zero k)
      (hθ_close k) (S k u)
    rw [hS_sec k u] at hsub
    have heq_norm : ‖1 - lam k u‖ = ‖u - (∑' i, θ k i * S k u i) • u‖ := by
      have h1 : u - lam k u • u = (1 - lam k u) • u := by rw [sub_smul, one_smul]
      rw [← mul_one ‖1 - lam k u‖, ← hu_norm, ← norm_smul, ← h1]
    rw [heq_norm]
    have hSu2 : ‖S k u‖ ≤ 2 := by linarith [hε_le1 k]
    have hδ2 : δ k * ‖S k u‖ ≤ 2 / ((k : ℝ) + 1) := by
      calc δ k * ‖S k u‖ ≤ δ k * 2 := mul_le_mul_of_nonneg_left hSu2 (hδ_pos k).le
        _ = 2 / ((k : ℝ) + 1) := by dsimp [δ]; ring
    have hout' : (∑' i : BallIdx E, if i ∈ D k then 0 else ‖S k u i‖) ≤ 1 / ((k : ℝ) + 1) :=
      le_trans hout (hε_div k)
    have hsum3 : 2 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 3 / ((k : ℝ) + 1) := by ring
    linarith
  -- Ultrafilter limit along `𝒰 ≤ atTop`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hlam_bdd : ∀ y : E, ∀ k : ℕ, ‖lam k y‖ ≤ 4 * ‖y‖ := by
    intro y k
    have h1 := hsplit_ineq k y
    have hδ1 : δ k ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
    have hε1 := hε_le1 k
    have h2 : 0 ≤ ‖y - lam k y • u‖ := norm_nonneg _
    have hcoef : (1 + ε k + 2 * δ k) * ‖y‖ ≤ 4 * ‖y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
    linarith
  have hlam_tend : ∀ y : E, ∃ z : ℂ, Tendsto (fun k => lam k y) (𝒰 : Filter ℕ) (𝓝 z) := by
    intro y
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (4 * ‖y‖)) :=
      isCompact_closedBall (0 : ℂ) (4 * ‖y‖)
    have hmem : ∀ᶠ k in (𝒰 : Filter ℕ), lam k y ∈ Metric.closedBall (0 : ℂ) (4 * ‖y‖) :=
      Eventually.of_forall fun k => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hlam_bdd y k
    rcases hcomp.ultrafilter_le_nhds (𝒰.map (fun k => lam k y))
        (Filter.le_principal_iff.mpr hmem) with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  let ψFun : E → ℂ := fun y => Classical.choose (hlam_tend y)
  have hψ_tend : ∀ y : E, Tendsto (fun k => lam k y) (𝒰 : Filter ℕ) (𝓝 (ψFun y)) :=
    fun y => Classical.choose_spec (hlam_tend y)
  have hψ_add : ∀ y₁ y₂ : E, ψFun (y₁ + y₂) = ψFun y₁ + ψFun y₂ := by
    intro y₁ y₂
    have h1 : Tendsto (fun k => lam k (y₁ + y₂)) (𝒰 : Filter ℕ) (𝓝 (ψFun y₁ + ψFun y₂)) := by
      have h := (hψ_tend y₁).add (hψ_tend y₂)
      simpa [hlam_add] using h
    exact tendsto_nhds_unique (hψ_tend (y₁ + y₂)) h1
  have hψ_smul : ∀ (c : ℂ) (y : E), ψFun (c • y) = c * ψFun y := by
    intro c y
    have h1 : Tendsto (fun k => lam k (c • y)) (𝒰 : Filter ℕ) (𝓝 (c * ψFun y)) := by
      have h := (tendsto_const_nhds (x := c)).mul (hψ_tend y)
      simpa [hlam_smul] using h
    exact tendsto_nhds_unique (hψ_tend (c • y)) h1
  have hψ_u : ψFun u = 1 := by
    have h0 : Tendsto (fun k : ℕ => ‖1 - lam k u‖) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun k => norm_nonneg _) hlam_u_close ?_
      have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ)
      rw [mul_zero] at h
      exact h.congr (fun k => by ring)
    have h1 : Tendsto (fun k => lam k u) Filter.atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using h0
    exact tendsto_nhds_unique (hψ_tend u) (h1.mono_left h𝒰_le)
  have hψ_ineq : ∀ y : E, ‖ψFun y‖ + ‖y - ψFun y • u‖ ≤ ‖y‖ := by
    intro y
    have hLHS : Tendsto (fun k => ‖lam k y‖ + ‖y - lam k y • u‖) (𝒰 : Filter ℕ)
        (𝓝 (‖ψFun y‖ + ‖y - ψFun y • u‖)) :=
      (hψ_tend y).norm.add (tendsto_const_nhds.sub ((hψ_tend y).smul tendsto_const_nhds)).norm
    have hε_tend : Tendsto ε Filter.atTop (𝓝 0) :=
      squeeze_zero (fun k => (hε_pos k).le) hε_le_inv tendsto_one_div_add_atTop_nhds_zero_nat
    have hδ_tend : Tendsto δ Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hRHS_atTop : Tendsto (fun k => (1 + ε k + 2 * δ k) * ‖y‖) Filter.atTop (𝓝 ‖y‖) := by
      have h1 : Tendsto (fun k => 1 + ε k + 2 * δ k) Filter.atTop (𝓝 (1 + 0 + 2 * 0)) :=
        (tendsto_const_nhds.add hε_tend).add (tendsto_const_nhds.mul hδ_tend)
      simpa using h1.mul_const ‖y‖
    have hRHS : Tendsto (fun k => (1 + ε k + 2 * δ k) * ‖y‖) (𝒰 : Filter ℕ) (𝓝 ‖y‖) :=
      hRHS_atTop.mono_left h𝒰_le
    exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall (fun k => hsplit_ineq k y))
  let ψLin : E →ₗ[ℂ] ℂ :=
    { toFun := ψFun
      map_add' := hψ_add
      map_smul' := fun c y => by simpa using hψ_smul c y }
  let ψ : StrongDual ℂ E :=
    ψLin.mkContinuous 1 (fun y => by
      change ‖ψFun y‖ ≤ 1 * ‖y‖
      have h1 := hψ_ineq y
      have h2 : 0 ≤ ‖y - ψFun y • u‖ := norm_nonneg _
      linarith)
  refine ⟨ψ, hψ_u, fun y => le_antisymm ?_ (hψ_ineq y)⟩
  calc ‖y‖ = ‖ψ y • u + (y - ψ y • u)‖ := by simp
    _ ≤ ‖ψ y • u‖ + ‖y - ψ y • u‖ := norm_add_le _ _
    _ = ‖ψ y‖ + ‖y - ψ y • u‖ := by rw [norm_smul, hu_norm, mul_one]

end L1Summand

/-! ## Section 5: Biorthogonal `ℓ¹`-basis from strongly exposed points and main theorem -/

section MainProof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Equivalence relation on strongly exposed points modulo the unit circle `𝕋`. -/
private def strExpSetoid (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Setoid { u : E // IsStronglyExposed u } where
  r a b := ∃ θ : ℂ, ‖θ‖ = 1 ∧ b.1 = θ • a.1
  iseqv :=
    { refl := fun a => ⟨1, by simp, by simp⟩
      symm := fun {a b} ⟨θ, hθ, hab⟩ => by
        have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        exact ⟨θ⁻¹, by rw [norm_inv, hθ, inv_one], by
          rw [hab, smul_smul, inv_mul_cancel₀ hθ_ne, one_smul]⟩
      trans := fun {a b c} ⟨θ₁, hθ₁, hab⟩ ⟨θ₂, hθ₂, hbc⟩ =>
        ⟨θ₂ * θ₁, by rw [norm_mul, hθ₂, hθ₁, mul_one], by rw [hbc, hab, mul_smul]⟩ }

private lemma main_nontrivial [Nontrivial E]
    (hE : OMA.S_mo_132609.AlmostMetricallyProjective E) :
    ∃ Γ : Type, Nonempty (E ≃ₗᵢ[ℂ] lp (fun _ : Γ => ℂ) 1) := by
  -- Fix one section `S₁` of norm `≤ 2` for Baire / Hahn-Banach surjectivity.
  rcases exists_lifting_of_amp hE zero_lt_one with ⟨S₁, hS₁_sec, hS₁_norm⟩
  have hS₁_norm2 : ‖S₁‖ ≤ 2 := by linarith
  -- Index type `Γ = StrExp(B_E) / 𝕋`.
  let Γ : Type := Quotient (strExpSetoid E)
  let u : Γ → E := fun γ => (Quotient.out γ).1
  have hu_se : ∀ γ : Γ, IsStronglyExposed (u γ) := fun γ => (Quotient.out γ).2
  have hu_norm : ∀ γ : Γ, ‖u γ‖ = 1 := fun γ => norm_eq_one_of_stronglyExposed (hu_se γ)
  -- For each `γ : Γ`, choose the `L¹`-summand functional `ψ γ : StrongDual ℂ E`.
  choose ψ hψ_self hψ_split using fun γ : Γ =>
    exists_l1_summand_of_stronglyExposed hE (hu_se γ)
  -- Biorthogonality: `γ ≠ δ → ψ γ (u δ) = 0`.
  have hψ_orth : ∀ {γ δ : Γ}, γ ≠ δ → ψ γ (u δ) = 0 := by
    intro γ δ hne
    by_contra hc_ne
    let c : ℂ := ψ γ (u δ)
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hsplit : 1 = ‖c‖ + ‖u δ - c • u γ‖ := by
      have h := hψ_split γ (u δ)
      rwa [hu_norm δ] at h
    have hc_le1 : ‖c‖ ≤ 1 := by linarith [norm_nonneg (u δ - c • u γ)]
    have hrel : (strExpSetoid E).r (Quotient.out γ) (Quotient.out δ) := by
      by_cases hc1 : ‖c‖ = 1
      · have hzero : ‖u δ - c • u γ‖ = 0 := by linarith
        have heq : u δ = c • u γ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
        exact ⟨c, hc1, heq⟩
      · have hc_lt1 : ‖c‖ < 1 := lt_of_le_of_ne hc_le1 hc1
        let ζ : ℂ := c / (‖c‖ : ℂ)
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp [ζ]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
        let v : E := ζ • u γ
        have hv_norm : ‖v‖ ≤ 1 := by
          dsimp [v]; rw [norm_smul, hζ_norm, hu_norm γ, mul_one]
        let r : ℝ := 1 - ‖c‖
        have hr_pos : 0 < r := by dsimp [r]; linarith
        let w : E := r⁻¹ • (u δ - c • u γ)
        have hw_norm : ‖w‖ ≤ 1 := by
          dsimp [w]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          have hsub_norm : ‖u δ - c • u γ‖ = r := by dsimp [r]; linarith
          rw [hsub_norm, inv_mul_cancel₀ hr_pos.ne']
        have hcomb : u δ = ‖c‖ • v + (1 - ‖c‖) • w := by
          have h1 : ‖c‖ • v = c • u γ := by
            dsimp [v, ζ]
            rw [← Complex.coe_smul, smul_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
          have h2 : (1 - ‖c‖) • w = u δ - c • u γ := by
            dsimp [w, r]
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          rw [h1, h2]
          abel
        have hv_eq : v = u δ :=
          isExtreme_of_stronglyExposed (hu_se δ) hv_norm hw_norm hc_pos hc_lt1 hcomb
        exact ⟨ζ, hζ_norm, hv_eq.symm⟩
    have hq_eq : γ = δ := by
      have h1 : Quotient.mk (strExpSetoid E) (Quotient.out γ) =
          Quotient.mk (strExpSetoid E) (Quotient.out δ) := Quotient.sound hrel
      simpa using h1
    exact hne hq_eq
  -- Finite-set `L¹`-decomposition by induction on `F : Finset Γ`.
  have hfin_split : ∀ (F : Finset Γ) (y : E),
      ‖y‖ = (∑ γ ∈ F, ‖ψ γ y‖) + ‖y - ∑ γ ∈ F, ψ γ y • u γ‖ := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro y; simp
    | @insert γ₀ F hγ₀_not ih =>
      intro y
      let y' : E := y - ∑ δ ∈ F, ψ δ y • u δ
      have hψ_y' : ψ γ₀ y' = ψ γ₀ y := by
        dsimp [y']
        rw [map_sub, map_sum]
        have hsum0 : ∑ δ ∈ F, ψ γ₀ (ψ δ y • u δ) = 0 := by
          refine Finset.sum_eq_zero (fun δ hδ => ?_)
          have hne_gd : γ₀ ≠ δ := fun h => hγ₀_not (h ▸ hδ)
          rw [map_smul, smul_eq_mul, hψ_orth hne_gd, mul_zero]
        rw [hsum0, sub_zero]
      have h1 := ih y
      have h2 := hψ_split γ₀ y'
      rw [hψ_y'] at h2
      have hsub_eq : y' - ψ γ₀ y • u γ₀ = y - ∑ δ ∈ insert γ₀ F, ψ δ y • u δ := by
        dsimp [y']
        rw [Finset.sum_insert hγ₀_not]
        abel
      rw [hsub_eq] at h2
      rw [Finset.sum_insert hγ₀_not]
      linarith
  -- Construct the linear isometry `Ψ : lp (fun _ : Γ => ℂ) 1 →ₗᵢ[ℂ] E`.
  have hΨ_norm_sum : ∀ a : lp (fun _ : Γ => ℂ) 1, Summable (fun γ : Γ => ‖a γ • u γ‖) := by
    intro a
    refine (lp1_summable_norm a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => ?_)
    rw [norm_smul, hu_norm γ, mul_one]
  have hΨ_sum : ∀ a : lp (fun _ : Γ => ℂ) 1, Summable (fun γ : Γ => a γ • u γ) :=
    fun a => Summable.of_norm (hΨ_norm_sum a)
  let ΨLin : lp (fun _ : Γ => ℂ) 1 →ₗ[ℂ] E :=
    { toFun := fun a => ∑' γ : Γ, a γ • u γ
      map_add' := fun a b => by
        have hpt : (fun γ : Γ => (a + b) γ • u γ) = (fun γ => a γ • u γ + b γ • u γ) := by
          ext γ; simp [add_smul]
        rw [hpt, (hΨ_sum a).tsum_add (hΨ_sum b)]
      map_smul' := fun c a => by
        have hpt : (fun γ : Γ => (c • a) γ • u γ) = (fun γ => c • (a γ • u γ)) := by
          ext γ; simp [smul_smul]
        rw [hpt, RingHom.id_apply, tsum_const_smul_c c (hΨ_sum a)] }
  have hΨ_coord : ∀ (a : lp (fun _ : Γ => ℂ) 1) (γ : Γ), ψ γ (ΨLin a) = a γ := by
    intro a γ
    change ψ γ (∑' δ : Γ, a δ • u δ) = a γ
    rw [clm_map_tsum (ψ γ) (hΨ_sum a)]
    refine (tsum_eq_single γ (fun δ hδ => ?_)).trans ?_
    · rw [map_smul, smul_eq_mul, hψ_orth hδ.symm, mul_zero]
    · rw [map_smul, smul_eq_mul, hψ_self γ, mul_one]
  have hΨ_norm : ∀ a : lp (fun _ : Γ => ℂ) 1, ‖ΨLin a‖ = ‖a‖ := by
    intro a
    apply le_antisymm
    · calc ‖∑' γ : Γ, a γ • u γ‖
          ≤ ∑' γ : Γ, ‖a γ • u γ‖ := norm_tsum_le_tsum_norm (hΨ_norm_sum a)
        _ = ∑' γ : Γ, ‖a γ‖ := by
              congr 1; ext γ; rw [norm_smul, hu_norm γ, mul_one]
        _ = ‖a‖ := (lp1_norm_eq_tsum a).symm
    · refine lp1_norm_le_of_forall_sum_le a (fun F => ?_)
      have h := hfin_split F (ΨLin a)
      simp_rw [hΨ_coord a] at h
      linarith [norm_nonneg (ΨLin a - ∑ γ ∈ F, a γ • u γ)]
  let Ψ : lp (fun _ : Γ => ℂ) 1 →ₗᵢ[ℂ] E :=
    { toLinearMap := ΨLin
      norm_map' := hΨ_norm }
  -- Surjectivity of `Ψ` via Section 3 (closed range contains every strongly exposed point).
  have hΨ_closed : IsClosed ((LinearMap.range Ψ.toLinearMap : Submodule ℂ E) : Set E) := by
    change IsClosed (Set.range Ψ)
    exact Ψ.isometry.isUniformInducing.isComplete_range.isClosed
  have hΨ_contains_se : ∀ v : E, IsStronglyExposed v → v ∈ LinearMap.range Ψ.toLinearMap := by
    intro v hv
    let γ : Γ := Quotient.mk (strExpSetoid E) ⟨v, hv⟩
    have hrel : (strExpSetoid E).r (Quotient.out γ) ⟨v, hv⟩ :=
      Quotient.exact (Quotient.out_eq γ)
    rcases hrel with ⟨θ, _, hveq⟩
    refine ⟨lp.single (E := fun _ : Γ => ℂ) 1 γ θ, ?_⟩
    change ∑' δ : Γ, lp.single (E := fun _ : Γ => ℂ) 1 γ θ δ • u δ = v
    refine (tsum_eq_single γ (fun δ hδ => ?_)).trans ?_
    · simp [lp.single_apply, Pi.single_eq_of_ne hδ]
    · simp only [lp.single_apply, Pi.single_eq_same]
      exact hveq.symm
  have hrange_top : LinearMap.range Ψ.toLinearMap = ⊤ :=
    eq_top_of_isClosed_of_stronglyExposed_subset S₁ hS₁_sec hS₁_norm2
      (LinearMap.range Ψ.toLinearMap) hΨ_closed hΨ_contains_se
  have hΨ_surj : Function.Surjective Ψ := LinearMap.range_eq_top.mp hrange_top
  exact ⟨Γ, ⟨(LinearIsometryEquiv.ofSurjective Ψ hΨ_surj).symm⟩⟩

private lemma main_proof : type_of% @OMA.S_mo_132609.main := by
  intro E _ _ _ hE
  by_cases hnt : Nontrivial E
  · exact main_nontrivial hE
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    refine ⟨PEmpty, ⟨?_⟩⟩
    have : Subsingleton (lp (fun _ : PEmpty => ℂ) 1) := by
      refine ⟨fun a b => lp.ext (funext fun x => PEmpty.elim x)⟩
    exact
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun x => Subsingleton.elim _ _
        right_inv := fun y => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_smul' := fun _ _ => Subsingleton.elim _ _
        norm_map' := fun x => by
          have hx : x = 0 := Subsingleton.elim x 0
          simp [hx] }

end MainProof

end

end OMA.P_mo_132609

theorem OMA.solution : type_of% @OMA.S_mo_132609.main :=
  OMA.P_mo_132609.main_proof


