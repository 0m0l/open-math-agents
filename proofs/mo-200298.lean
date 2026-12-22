import OMAStatements.S_mo_200298
import Mathlib.Analysis.Calculus.Deriv.Comp

-- Credit: @NotAnonymous33

/-!
# Differentiating geodesic regression along feasible variations

Source: AB_IM, https://mathoverflow.net/questions/200298.
P. Thomas Fletcher, Geodesic Regression on Riemannian Manifolds,
MFCA 2011, pp. 77–79, equation (4) and the two Jacobi maps.

For a parameter perturbation h the input differential at datum i is
(Ah, tᵢBh). Apply the exponential differential Jᵢ and pair with -rᵢ.
Splitting into base and velocity components, then moving each linear
map across the inner product, produces the two adjoint sums. Both
unconstrained gradients follow by setting one variation to zero.
We also treat coupling by a general differentiable parametrization
and the effect of additional feasible-set restrictions.
-/

namespace Regression

open OMA.S_mo_200298 Filter Topology ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
lemma score (t : ι → ℝ) (e : ι → E × E → E) (sq : ι → E → ℝ)
    (J : ι → E × E →L[ℝ] E) (r : ι → E)
    (he : ∀ i, e i 0 = 0) (hj : ∀ i, HasFDerivAt (e i) (J i) 0)
    (hr : ∀ i, HasGradientAt (sq i) ((-2 : ℝ) • r i) 0)
    (a b : F → E) (A B : F →L[ℝ] E) (ha : a 0 = 0) (hb : b 0 = 0)
    (hA : HasFDerivAt a A 0) (hB : HasFDerivAt b B 0) :
    HasGradientAt (fun z => energy t e sq (a z) (b z))
      (adjoint A (baseGrad J r) + adjoint B (velGrad t J r)) 0 := by
  let C (i : ι) : F →L[ℝ] E × E := A.prod (t i • B)
  let D (i : ι) : F →L[ℝ] ℝ :=
    (1/2 : ℝ) • ((toDual ℝ E ((-2 : ℝ) • r i)) ∘L (J i ∘L C i))
  have hd (i : ι) :
      HasFDerivAt (fun z => (1/2 : ℝ) * sq i (e i (a z,t i • b z))) (D i) 0 := by
    have hc : HasFDerivAt (fun z => (a z,t i • b z)) (C i) 0 :=
      hA.prodMk (hB.const_smul (t i))
    have h₁ : HasFDerivAt (e i) (J i) (a 0,t i • b 0) := by
      rw [ha,hb,smul_zero]
      exact hj i
    have h₂ : HasFDerivAt (sq i) (toDual ℝ E ((-2 : ℝ) • r i)) (e i (a 0,t i • b 0)) := by
      rw [ha,hb,smul_zero,show ((0,0) : E × E) = 0 from rfl, he]
      exact (hr i).hasFDerivAt
    exact (h₂.comp 0 (h₁.comp 0 hc)).const_smul (1/2 : ℝ)
  have hs : HasFDerivAt (fun z => energy t e sq (a z) (b z)) (∑ i, D i) 0 :=
    HasFDerivAt.fun_sum (fun i _ => hd i)
  rw [hasGradientAt_iff_hasFDerivAt]
  suffices heq : toDual ℝ F (adjoint A (baseGrad J r) + adjoint B (velGrad t J r)) =
      ∑ i, D i by rw [heq]; exact hs
  apply ContinuousLinearMap.ext
  intro h
  simp only [toDual_apply_apply, inner_add_left, adjoint_inner_left, baseGrad, velGrad,
    inner_neg_left, sum_inner, real_inner_smul_left, comp_apply, inl_apply, inr_apply,
    ContinuousLinearMap.sum_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit : C i h = (A h,0) + t i • ((0,B h) : E × E) := by
    ext <;> simp [C]
  simp only [D, ContinuousLinearMap.smul_apply, smul_eq_mul, comp_apply, hsplit,
    map_add, map_smul, toDual_apply_apply, real_inner_smul_left, inner_add_right,
    real_inner_smul_right]
  ring

lemma descent {L : F → ℝ} {g : F} (hL : HasGradientAt L g 0) (hg : g ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, L (s • -g) < L 0 := by
  let c := fun s : ℝ => s • -g
  have hc : HasDerivAt c (-g) 0 := by
    simpa [c] using (hasDerivAt_id' (0 : ℝ)).smul_const (-g)
  have hz : c 0 = 0 := zero_smul _ _
  have hl : HasFDerivAt L (toDual ℝ F g) (c 0) := by rw [hz]; exact hL.hasFDerivAt
  have hd : HasDerivAt (L ∘ c) ⟪g,-g⟫ 0 := hl.comp_hasDerivAt 0 hc
  have hn : ⟪g,-g⟫ < 0 := by
    rw [inner_neg_right, neg_lt_zero, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hg) _
  filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually
    (gt_mem_nhds hn), self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  change slope (L ∘ c) 0 s < 0 at hs
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_neg, Function.comp_apply,
    Function.comp_apply, hz] at hs
  exact hs

lemma stationary {L : F → ℝ} {g : F} (hL : HasGradientAt L g 0)
    (hm : IsLocalMin L 0) : g = 0 := by
  apply (toDual ℝ F).injective
  rw [map_zero]
  exact hm.hasFDerivAt_eq_zero hL.hasFDerivAt

set_option maxHeartbeats 800000 in
lemma result (t : ι → ℝ) (e : ι → E × E → E) (sq : ι → E → ℝ)
    (J : ι → E × E →L[ℝ] E) (r : ι → E)
    (he : ∀ i, e i 0 = 0) (hj : ∀ i, HasFDerivAt (e i) (J i) 0)
    (hr : ∀ i, HasGradientAt (sq i) ((-2 : ℝ) • r i) 0) :
    let G := baseGrad J r
    let V := velGrad t J r
    HasGradientAt (fun u => energy t e sq u 0) G 0 ∧
    HasGradientAt (fun w => energy t e sq 0 w) V 0 ∧
    ∀ (a b : F → E) (A B : F →L[ℝ] E), a 0 = 0 → b 0 = 0 →
      HasFDerivAt a A 0 → HasFDerivAt b B 0 →
      let L := fun z => energy t e sq (a z) (b z)
      let g := adjoint A G + adjoint B V
      HasGradientAt L g 0 ∧
      (∀ S : Set F, IsLocalMinOn L S 0 → ∀ h ∈ posTangentConeAt S 0, 0 ≤ ⟪g, h⟫) ∧
      (IsLocalMin L 0 → g = 0) ∧
      (g ≠ 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, L (s • -g) < L 0) := by
  dsimp only
  have hi : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℝ E) 0 := hasFDerivAt_id _
  have hz : HasFDerivAt (fun _ : E => (0 : E)) (0 : E →L[ℝ] E) 0 := hasFDerivAt_const _ _
  refine ⟨?_, ?_, ?_⟩
  · simpa [ContinuousLinearMap.adjoint_id] using score t e sq J r he hj hr _ _ _ _ rfl rfl hi hz
  · simpa [ContinuousLinearMap.adjoint_id] using score t e sq J r he hj hr _ _ _ _ rfl rfl hz hi
  · intro a b A B ha hb hA hB
    have h := score t e sq J r he hj hr a b A B ha hb hA hB
    exact ⟨h, fun _ hm _ hh =>
      hm.hasFDerivWithinAt_nonneg h.hasFDerivAt.hasFDerivWithinAt hh, stationary h, descent h⟩

end

end Regression

theorem OMA.solution : type_of% @OMA.S_mo_200298.main := by
  intro ι E F _ _ _ _ _ _ _ t e sq J r he hj hr
  exact Regression.result (F := F) t e sq J r he hj hr
