import OMAStatements.S_mo_443176

open OMA.S_mo_443176
open MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian BigOperators

namespace OMA.P_mo_443176

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ}

lemma parts {f g : E m → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f) (v : E m) :
    (∫ x, g x * fderiv ℝ f x v) = - ∫ x, fderiv ℝ g x v * f x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul hf.continuous
      |>.integrable_of_hasCompactSupport hc.mul_left)
    (hg.continuous.mul ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left)
    (hg.continuous.mul hf.continuous |>.integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hg.differentiable (by norm_num) x)
    (fun x _ => hf.differentiable (by norm_num) x)

lemma deriv_integral {f : E m → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E m) :
    (∫ x, fderiv ℝ f x v) = 0 := by
  simpa using parts hf (g := fun _ => 1) contDiff_const hc v

lemma harmonic_integral {f : E m → ℝ}
    (hf : HarmonicOnNhd f Set.univ) (hc : HasCompactSupport f) :
    (∫ x, f x) = 0 := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let q : E m → ℝ := fun x => ‖x‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  have hfd : ContDiff ℝ 2 f := contDiffOn_univ.mp hf.contDiffOn
  let D (v : E m) (g : E m → ℝ) := fun x => fderiv ℝ g x v
  have hD (g : E m → ℝ) (hg : ContDiff ℝ 2 g) (v : E m) :
      ContDiff ℝ 1 (D v g) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hdd (i : Fin (m + 1)) (x : E m) : D (b i) (D (b i) q) x = 2 := by
    have he : D (b i) q = (2 • (innerSL ℝ (E := E m)).flip (b i) : E m →L[ℝ] ℝ) := by
      funext y
      simp [D, q]
      change inner ℝ y (b i) = inner ℝ (b i) y
      exact real_inner_comm _ _
    change fderiv ℝ (D (b i) q) x (b i) = 2
    rw [he, ContinuousLinearMap.fderiv]
    simp [ContinuousLinearMap.flip_apply]
    change inner ℝ (b i) (b i) = 1
    exact inner_self_eq_one_of_norm_eq_one (𝕜 := ℝ) (b.norm_eq_one i)
  have hLap (x : E m) : (∑ i, D (b i) (D (b i) f) x) = 0 := by
    have hz := (hf x (Set.mem_univ x)).2.self_of_nhds
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b] at hz
    simp only [Pi.zero_apply] at hz
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [D]
    rw [fderiv_clm_apply (hfd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      |>.differentiable (by norm_num) x) (differentiableAt_const (b i))]
    simp
  have hi (i : Fin (m + 1)) :
      (∫ x, q x * D (b i) (D (b i) f) x) = 2 * ∫ x, f x := by
    rw [parts (hD f hfd _) (hq.of_le (by norm_num)) (hc.fderiv_apply ℝ (b i)) (b i)]
    have hp := parts (hfd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (hD q hq (b i)) hc (b i)
    change (∫ x, D (b i) q x * D (b i) f x) =
      - ∫ x, D (b i) (D (b i) q) x * f x at hp
    rw [hp, neg_neg]
    simp_rw [hdd i, integral_const_mul]
  have hint (i : Fin (m + 1)) :
      Integrable (fun x => q x * D (b i) (D (b i) f) x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hq.continuous.mul (((hD f hfd _).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    · exact ((hc.fderiv_apply ℝ (b i)).fderiv_apply ℝ (b i)).mul_left
  have hz : (∑ i : Fin (m + 1), (2 * ∫ x, f x)) = 0 := by
    calc
      _ = ∑ i : Fin (m + 1), (∫ x, q x * D (b i) (D (b i) f) x) :=
        Finset.sum_congr rfl (fun i _ => (hi i).symm)
      _ = 0 := by
        rw [← integral_finsetSum _ (fun i _ => hint i)]
        simp_rw [← Finset.mul_sum, hLap, mul_zero, integral_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_left hn)).resolve_left (by norm_num)

end OMA.P_mo_443176

open OMA.P_mo_443176

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_443176.main := by
  intro m
  classical
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let A : (E m) [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
    { b.toBasis.det with
      cont := by
        change Continuous (fun v : Fin (m + 1) → E m => b.toBasis.det v)
        simp only [Module.Basis.det_apply, Matrix.det_apply, Module.Basis.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply]
        apply continuous_finsetSum
        intro σ _
        apply Continuous.const_smul
        apply continuous_finset_prod
        intro i _
        exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) (σ i)).comp
          (b.repr.continuous.comp (continuous_apply i)) }
  have hA : A b = 1 := b.toBasis.det_self
  let p : ContDiffBump (0 : E m) := ⟨1, 2, by norm_num, by norm_num⟩
  let w : E m → (E m) [⋀^Fin (m + 1)]→L[ℝ] ℝ := fun x => p x • A
  have hw : HasCompactSupport w := p.hasCompactSupport.smul_right
  refine ⟨w, p.contDiff.smul contDiff_const, hw, ?_⟩
  rintro ⟨h, η, hh, hη, hcη, heq⟩
  let ev := ContinuousAlternatingMap.apply ℝ (E m) ℝ b
  have hd : HasCompactSupport (extDeriv η) := by
    change HasCompactSupport (fun x => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E m) ℝ (fderiv ℝ η x))
    exact (hcη.fderiv ℝ).comp_left (g := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E m) ℝ)
      (map_zero _)
  have hc : HasCompactSupport h := by
    have he : h = w - extDeriv η := by rw [heq]; abel
    rw [he]
    exact hw.sub hd
  have hz := harmonic_integral (hh b) (hc.comp_left ev.map_zero)
  let g (i : Fin (m + 1)) : E m → ℝ := fun x => η x (i.removeNth b)
  have hg (i : Fin (m + 1)) : ContDiff ℝ 1 (g i) :=
    (ContinuousAlternatingMap.apply ℝ (E m) ℝ (i.removeNth b)).contDiff.comp hη
  have hgc (i : Fin (m + 1)) : HasCompactSupport (g i) :=
    hcη.comp_left (ContinuousAlternatingMap.apply ℝ (E m) ℝ (i.removeNth b)).map_zero
  have hint (i : Fin (m + 1)) :
      Integrable (fun x => (-1 : ℝ) ^ i.val * fderiv ℝ (g i) x (b i)) :=
    (((hg i).continuous_fderiv (by norm_num)).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hgc i).fderiv_apply ℝ (b i))).const_mul _
  have hp : ∀ x : E m, p x = h x b + ∑ i, (-1 : ℝ) ^ i.val * fderiv ℝ (g i) x (b i) := by
    intro x
    have he := congrArg (fun f : E m → (E m) [⋀^Fin (m + 1)]→L[ℝ] ℝ => f x b) heq
    simpa [w, hA, extDeriv_apply (hη.differentiable (by norm_num) x), g, smul_eq_mul] using he
  have hpos : 0 < ∫ x, p x := p.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    p.hasCompactSupport p.nonneg' (x := 0) (by rw [p.one_of_mem_closedBall (by simp [p])]; norm_num)
  have hs (i : Fin (m + 1)) :
      (∫ x, (-1 : ℝ) ^ i.val * fderiv ℝ (g i) x (b i)) = 0 := by
    rw [integral_const_mul, deriv_integral (hg i) (hgc i), mul_zero]
  have hhi : Integrable (fun x => h x b) :=
    (contDiffOn_univ.mp (hh b).contDiffOn).continuous.integrable_of_hasCompactSupport
      (hc.comp_left ev.map_zero)
  have hpz : (∫ x, p x) = 0 := calc
    _ = ∫ x, h x b + ∑ i, (-1 : ℝ) ^ i.val * fderiv ℝ (g i) x (b i) :=
      integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = _ := by
      rw [integral_add hhi (integrable_finsetSum _ fun i _ => hint i), hz]
      rw [integral_finsetSum _ (fun i _ => hint i)]
      simp [hs]
  exact (ne_of_gt hpos) hpz
