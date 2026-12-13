import OMAStatements.S_mo_249189
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology RealInnerProductSpace

namespace OMA.Aux249189

section Blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Classical in
noncomputable def K (W : ℕ → Finset H) (n : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (((Finset.range n).biUnion W : Finset H) : Set H)

lemma K_mono (W : ℕ → Finset H) : Monotone (K W) := by
  classical
  intro a b hab
  unfold K
  apply Submodule.span_mono
  intro x hx
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio,
    Finset.mem_coe] at hx ⊢
  obtain ⟨k, hk, hx⟩ := hx
  exact ⟨k, by omega, hx⟩

instance K_fd (W : ℕ → Finset H) (n : ℕ) : FiniteDimensional ℝ (K W n) := by
  unfold K; infer_instance

noncomputable def L (W : ℕ → Finset H) (n : ℕ) : Submodule ℝ H := K W (n+1) ⊓ (K W n)ᗮ

instance L_fd (W : ℕ → Finset H) (n : ℕ) : FiniteDimensional ℝ (L W n) := by
  unfold L; exact Submodule.finiteDimensional_inf_left _ _

noncomputable def r (W : ℕ → Finset H) (n : ℕ) : ℕ := Module.finrank ℝ (L W n)

noncomputable def blk (W : ℕ → Finset H) (n : ℕ) (j : Fin (r W n)) : H :=
  ((stdOrthonormalBasis ℝ (L W n)) j : H)

lemma blk_mem_L (W : ℕ → Finset H) (n : ℕ) (j : Fin (r W n)) : blk W n j ∈ L W n :=
  ((stdOrthonormalBasis ℝ (L W n)) j).2

lemma blk_mem_K (W : ℕ → Finset H) (n : ℕ) (j : Fin (r W n)) : blk W n j ∈ K W (n+1) :=
  (Submodule.mem_inf.1 (blk_mem_L W n j)).1

lemma blk_mem_orth (W : ℕ → Finset H) (n : ℕ) (j : Fin (r W n)) : blk W n j ∈ (K W n)ᗮ :=
  (Submodule.mem_inf.1 (blk_mem_L W n j)).2

lemma blk_orthonormal (W : ℕ → Finset H) (n : ℕ) : Orthonormal ℝ (blk W n) := by
  have h := (stdOrthonormalBasis ℝ (L W n)).orthonormal
  exact h.comp_linearIsometry (L W n).subtypeₗᵢ

lemma L_le_span (W : ℕ → Finset H) (n : ℕ) :
    L W n ≤ Submodule.span ℝ (Set.range (blk W n)) := by
  intro x hx
  have h1 : (⟨x, hx⟩ : L W n) ∈ Submodule.span ℝ (Set.range (stdOrthonormalBasis ℝ (L W n))) := by
    have := (stdOrthonormalBasis ℝ (L W n)).toBasis.mem_span ⟨x, hx⟩
    simpa using this
  have h2 := Submodule.apply_mem_span_image_of_mem_span (L W n).subtype h1
  have h3 : (L W n).subtype '' Set.range (stdOrthonormalBasis ℝ (L W n)) = Set.range (blk W n) := by
    rw [← Set.range_comp]; rfl
  rw [h3] at h2
  simpa using h2

noncomputable def E (W : ℕ → Finset H) (p : Σ k : ℕ, Fin (r W k)) : H := blk W p.1 p.2

lemma E_orthonormal (W : ℕ → Finset H) : Orthonormal ℝ (E W) := by
  rw [orthonormal_iff_ite]
  rintro ⟨k, j⟩ ⟨k', j'⟩
  by_cases hk : k = k'
  · subst hk
    have := (orthonormal_iff_ite.1 (blk_orthonormal W k)) j j'
    simp only [E] at this ⊢
    rw [this]
    by_cases hj : j = j'
    · subst hj; simp
    · have : (⟨k, j⟩ : Σ k : ℕ, Fin (r W k)) ≠ ⟨k, j'⟩ := by
        intro h; exact hj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      simp [hj, this]
  · have hne : (⟨k, j⟩ : Σ k : ℕ, Fin (r W k)) ≠ ⟨k', j'⟩ := by
      intro h; exact hk (Sigma.mk.inj_iff.1 h).1
    rw [if_neg hne]
    simp only [E]
    rcases lt_or_gt_of_ne hk with h | h
    · have h1 : blk W k j ∈ K W k' := K_mono W (by omega) (blk_mem_K W k j)
      exact Submodule.inner_right_of_mem_orthogonal h1 (blk_mem_orth W k' j')
    · have h1 : blk W k' j' ∈ K W k := K_mono W (by omega) (blk_mem_K W k' j')
      exact Submodule.inner_left_of_mem_orthogonal h1 (blk_mem_orth W k j)

noncomputable def dim (W : ℕ → Finset H) (n : ℕ) : ℕ := ∑ i : Fin n, r W i

noncomputable def phi (W : ℕ → Finset H) (n : ℕ) (t : Fin (dim W n)) : Σ k : ℕ, Fin (r W k) :=
  ⟨(finSigmaFinEquiv.symm t).1, (finSigmaFinEquiv.symm t).2⟩

lemma phi_injective (W : ℕ → Finset H) (n : ℕ) : Function.Injective (phi W n) := by
  intro t t' h
  simp only [phi, Sigma.mk.inj_iff] at h
  apply finSigmaFinEquiv.symm.injective
  apply Sigma.ext (Fin.ext h.1) h.2

lemma mem_range_phi (W : ℕ → Finset H) (n : ℕ) (p : Σ k : ℕ, Fin (r W k)) :
    p ∈ Set.range (phi W n) ↔ p.1 < n := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [phi]
  · intro hp
    obtain ⟨k, j⟩ := p
    refine ⟨finSigmaFinEquiv ⟨⟨k, hp⟩, j⟩, ?_⟩
    have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨⟨k, hp⟩, j⟩ : Σ i : Fin n, Fin (r W i)))
        = ⟨⟨k, hp⟩, j⟩ := Equiv.symm_apply_apply _ _
    unfold phi; rw [h]

noncomputable def bas (W : ℕ → Finset H) (n : ℕ) : Fin (dim W n) → H := E W ∘ phi W n

lemma bas_orthonormal (W : ℕ → Finset H) (n : ℕ) : Orthonormal ℝ (bas W n) :=
  (E_orthonormal W).comp _ (phi_injective W n)

lemma range_bas (W : ℕ → Finset H) (n : ℕ) :
    Set.range (bas W n) = E W '' {p | p.1 < n} := by
  rw [bas, Set.range_comp]
  congr 1
  ext p; exact mem_range_phi W n p

lemma K_le_span (W : ℕ → Finset H) (n : ℕ) :
    K W n ≤ Submodule.span ℝ (Set.range (bas W n)) := by
  induction n with
  | zero =>
    unfold K; simp
  | succ n ih =>
    have hsup : K W n ⊔ (K W n)ᗮ ⊓ K W (n+1) = K W (n+1) :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (K_mono W (Nat.le_succ n))
    rw [← hsup]
    apply sup_le
    · refine ih.trans (Submodule.span_mono ?_)
      rw [range_bas, range_bas]
      apply Set.image_mono
      intro p hp; simp only [Set.mem_ofPred_eq] at hp ⊢; omega
    · have : (K W n)ᗮ ⊓ K W (n+1) = L W n := by rw [L, inf_comm]
      rw [this]
      refine (L_le_span W n).trans (Submodule.span_mono ?_)
      rintro x ⟨j, rfl⟩
      rw [range_bas]
      exact ⟨⟨n, j⟩, by simp, rfl⟩

lemma span_bas_mono (W : ℕ → Finset H) :
    Monotone (fun n => Submodule.span ℝ (Set.range (bas W n))) := by
  intro a b hab
  apply Submodule.span_mono
  rw [range_bas, range_bas]
  apply Set.image_mono
  intro p hp; simp only [Set.mem_ofPred_eq] at hp ⊢; omega

end Blocks


section Prob

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

lemma fg_eq (i : H →L[ℝ] B) {n : ℕ} (u : Fin n → H) :
    (OMA.S_mo_249189.finiteGaussian i u : Measure B) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun z => ∑ j, z j • i (u j)) := rfl

lemma charFunDual_fg (i : H →L[ℝ] B) {n : ℕ} (u : Fin n → H) (ℓ : StrongDual ℝ B) :
    charFunDual (OMA.S_mo_249189.finiteGaussian i u : Measure B) ℓ =
      Complex.exp (-(((∑ j, (ℓ (i (u j)))^2) / 2 : ℝ) : ℂ)) := by
  rw [fg_eq, charFunDual_apply, integral_map (Continuous.aemeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ z : Fin n → ℝ, Complex.exp (↑(ℓ (∑ j, z j • i (u j))) * Complex.I)
      = ∏ j, Complex.exp (↑(ℓ (i (u j))) * ↑(z j) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _; ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) => Complex.exp (↑(ℓ (i (u j))) * ↑x * Complex.I))]
  have h2 : ∀ j, ∫ x, Complex.exp (↑(ℓ (i (u j))) * ↑x * Complex.I) ∂(gaussianReal 0 1)
      = Complex.exp (-(((ℓ (i (u j)))^2 / 2 : ℝ) : ℂ)) := by
    intro j
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast; ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib, Finset.sum_div]

lemma map_comp_injective {ι : Type*} {m : ℕ} (σ : Fin m → ι) (hσ : Function.Injective σ) :
    (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)).map (fun ω => ω ∘ σ) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 1) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun ω : ι → ℝ => ω ∘ σ) := by
    exact measurable_pi_lambda _ (fun t => measurable_pi_apply (σ t))
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let T : ι → Set ℝ := Function.extend σ s (fun _ => Set.univ)
  have hT : ∀ t, T (σ t) = s t := fun t => hσ.extend_apply s _ t
  have hpre : (fun ω : ι → ℝ => ω ∘ σ) ⁻¹' (Set.univ.pi s)
      = (↑(Finset.univ.image σ) : Set ι).pi T := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, hT, Set.mem_univ, true_implies]
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_image (fun a _ b _ h => hσ h)]
    simp [hT]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, _, rfl⟩ := hx
    rw [hT]; exact hs t

end Prob

section Series

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace.SeparableSpace B]

noncomputable def PP (W : ℕ → Finset H) : Measure ((Σ k : ℕ, Fin (r W k)) → ℝ) :=
  Measure.infinitePi (fun _ => gaussianReal 0 1)

instance (W : ℕ → Finset H) : IsProbabilityMeasure (PP W) := by
  unfold PP; infer_instance

noncomputable def S (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ)
    (ω : (Σ k : ℕ, Fin (r W k)) → ℝ) : B :=
  ∑ k ∈ Finset.range n, ∑ j : Fin (r W k), ω ⟨k, j⟩ • i (blk W k j)

lemma S_measurable (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ) : Measurable (S W i n) := by
  unfold S
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro j _
  exact (measurable_pi_apply _).smul_const _

omit [MeasurableSpace B] [BorelSpace B] [TopologicalSpace.SeparableSpace B] in
lemma S_eq (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ) :
    S W i n = (fun z : Fin (dim W n) → ℝ => ∑ t, z t • i (bas W n t)) ∘ (fun ω => ω ∘ phi W n) := by
  funext ω
  let G : (Σ k : ℕ, Fin (r W k)) → B := fun p => ω p • i (E W p)
  have h1 : (∑ t, G (phi W n t)) = ∑ q : (Σ a : Fin n, Fin (r W a)), G ⟨q.1, q.2⟩ :=
    Equiv.sum_comp (finSigmaFinEquiv (n := fun a : Fin n => r W a)).symm
      (fun q : (Σ a : Fin n, Fin (r W a)) => G ⟨q.1, q.2⟩)
  have h2 : (∑ q : (Σ a : Fin n, Fin (r W a)), G ⟨q.1, q.2⟩)
      = ∑ k ∈ Finset.range n, ∑ j : Fin (r W k), G ⟨k, j⟩ := by
    rw [Fintype.sum_sigma]
    exact Fin.sum_univ_eq_sum_range (fun k => ∑ j : Fin (r W k), G ⟨k, j⟩) n
  have h3 : ((fun z : Fin (dim W n) → ℝ => ∑ t, z t • i (bas W n t)) ∘ (fun ω => ω ∘ phi W n)) ω
      = ∑ t, G (phi W n t) := rfl
  rw [h3, h1, h2]
  rfl

omit [TopologicalSpace.SeparableSpace B] in
lemma law_S (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ) :
    (PP W).map (S W i n) = (OMA.S_mo_249189.finiteGaussian i (bas W n) : Measure B) := by
  have hf : Measurable (fun ω : (Σ k : ℕ, Fin (r W k)) → ℝ => ω ∘ phi W n) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (phi W n t))
  have hg : Measurable (fun z : Fin (dim W n) → ℝ => ∑ t, z t • i (bas W n t)) :=
    (by fun_prop : Continuous (fun z : Fin (dim W n) → ℝ => ∑ t, z t • i (bas W n t))).measurable
  rw [S_eq, ← Measure.map_map hg hf, PP, map_comp_injective _ (phi_injective W n), fg_eq]

omit [MeasurableSpace B] [BorelSpace B] [TopologicalSpace.SeparableSpace B] in
lemma incr_eq (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ) :
    (fun ω => S W i (n+1) ω - S W i n ω) =
      (fun z : Fin (r W n) → ℝ => ∑ j, z j • i (blk W n j)) ∘
        (fun ω => ω ∘ (fun j => (⟨n, j⟩ : Σ k : ℕ, Fin (r W k)))) := by
  funext ω
  simp [S, Finset.sum_range_succ]

lemma law_incr (W : ℕ → Finset H) (i : H →L[ℝ] B) (n : ℕ) :
    (PP W).map (fun ω => S W i (n+1) ω - S W i n ω)
      = (OMA.S_mo_249189.finiteGaussian i (blk W n) : Measure B) := by
  have hf : Measurable (fun ω : (Σ k : ℕ, Fin (r W k)) → ℝ =>
      ω ∘ (fun j => (⟨n, j⟩ : Σ k : ℕ, Fin (r W k)))) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply _)
  have hg : Measurable (fun z : Fin (r W n) → ℝ => ∑ j, z j • i (blk W n j)) :=
    (by fun_prop : Continuous (fun z : Fin (r W n) → ℝ => ∑ j, z j • i (blk W n j))).measurable
  rw [incr_eq, ← Measure.map_map hg hf, PP, map_comp_injective (fun j : Fin (r W n) => (⟨n, j⟩ : Σ k : ℕ, Fin (r W k)))
    (fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 h).2), fg_eq]

end Series

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace.SeparableSpace B] [CompleteSpace B]

lemma ae_cauchy (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    ∀ᵐ ω ∂(PP W), CauchySeq (fun n => S W i n ω) := by
  have hsum : ∑' k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖} ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hT)
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((1/2 : ℝ)^k) = (2⁻¹ : ℝ≥0∞)^k := by
      intro k
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp_rw [h1]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat (g := fun n => 2 * (1/2 : ℝ)^n)
    (summable_geometric_two.mul_left 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := hN k (by omega)
  simp only [not_lt] at hk
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm, norm_sub_rev]
  calc ‖S W i (k+1+1) ω - S W i (k+1) ω‖ ≤ (1/2 : ℝ)^k := hk
    _ = 2 * (1/2 : ℝ)^(k+1) := by ring

noncomputable def Sinf (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (ω : (Σ k : ℕ, Fin (r W k)) → ℝ) : B :=
  limUnder atTop (fun n => S W i n ω)

lemma ae_tendsto (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    ∀ᵐ ω ∂(PP W), Tendsto (fun n => S W i n ω) atTop (𝓝 (Sinf W i ω)) := by
  filter_upwards [ae_cauchy W i hT] with ω hω
  exact hω.tendsto_limUnder

lemma Sinf_aemeas (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    AEMeasurable (Sinf W i) (PP W) :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (S_measurable W i n).aemeasurable)
    (ae_tendsto W i hT)

noncomputable def muinf (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) : ProbabilityMeasure B :=
  ⟨(PP W).map (Sinf W i), Measure.isProbabilityMeasure_map (Sinf_aemeas W i hT)⟩

lemma muinf_coe (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    (muinf W i hT : Measure B) = (PP W).map (Sinf W i) := rfl

lemma tendsto_fg (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    Tendsto (fun n => OMA.S_mo_249189.finiteGaussian i (bas W n)) atTop
      (𝓝 (muinf W i hT)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h1 : ∀ n, ∫ x, f x ∂(OMA.S_mo_249189.finiteGaussian i (bas W n) : Measure B)
      = ∫ ω, f (S W i n ω) ∂(PP W) := by
    intro n
    rw [← law_S, integral_map (S_measurable W i n).aemeasurable
      f.continuous.aestronglyMeasurable]
  have h2 : ∫ x, f x ∂((PP W).map (Sinf W i)) = ∫ ω, f (Sinf W i ω) ∂(PP W) :=
    integral_map (Sinf_aemeas W i hT) f.continuous.aestronglyMeasurable
  simp only [h1, muinf_coe]
  rw [h2]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n; exact (f.continuous.measurable.comp (S_measurable W i n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact Eventually.of_forall (fun ω => f.norm_coe_le_norm _)
  · filter_upwards [ae_tendsto W i hT] with ω hω
    exact (f.continuous.tendsto _).comp hω

lemma tendsto_charFunDual (W : ℕ → Finset H) (i : H →L[ℝ] B)
    (hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) (ℓ : StrongDual ℝ B) :
    Tendsto (fun n => charFunDual (OMA.S_mo_249189.finiteGaussian i (bas W n) : Measure B) ℓ)
      atTop (𝓝 (charFunDual ((PP W).map (Sinf W i)) ℓ)) := by
  have hc : Continuous (fun x : B => Complex.exp (↑(ℓ x) * Complex.I)) := by fun_prop
  have h1 : ∀ n, charFunDual (OMA.S_mo_249189.finiteGaussian i (bas W n) : Measure B) ℓ
      = ∫ ω, Complex.exp (↑(ℓ (S W i n ω)) * Complex.I) ∂(PP W) := by
    intro n
    rw [charFunDual_apply, ← law_S, integral_map (S_measurable W i n).aemeasurable
      hc.aestronglyMeasurable]
  have h2 : charFunDual ((PP W).map (Sinf W i)) ℓ
      = ∫ ω, Complex.exp (↑(ℓ (Sinf W i ω)) * Complex.I) ∂(PP W) := by
    rw [charFunDual_apply, integral_map (Sinf_aemeas W i hT) hc.aestronglyMeasurable]
  simp only [h1, h2]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n; exact (hc.measurable.comp (S_measurable W i n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall (fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [ae_tendsto W i hT] with ω hω
    exact (hc.tendsto _).comp hω

end Limit

section Final

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma inner_eq_zero_of_mem_span {s : Set H} {y x : H} (hx : x ∈ Submodule.span ℝ s)
    (h : ∀ z ∈ s, ⟪y, z⟫ = 0) : ⟪y, x⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]

lemma tendsto_sum_sq [CompleteSpace H] (W : ℕ → Finset H)
    (hdense : ⊤ ≤ (Submodule.span ℝ (Set.range (E W))).topologicalClosure) (h : H) :
    Tendsto (fun n => ∑ t, ⟪h, bas W n t⟫^2) atTop (𝓝 (‖h‖^2)) := by
  have hs := (HilbertBasis.mk (E_orthonormal W) hdense).hasSum_inner_mul_inner h h
  rw [HilbertBasis.coe_mk] at hs
  have hs' : Tendsto (fun s : Finset (Σ k : ℕ, Fin (r W k)) => ∑ p ∈ s, ⟪h, E W p⟫^2) atTop
      (𝓝 (‖h‖^2)) := by
    have e1 : (fun p => ⟪h, E W p⟫ * ⟪E W p, h⟫) = (fun p => ⟪h, E W p⟫^2) := by
      funext p; rw [real_inner_comm (E W p) h, sq]
    rw [e1, real_inner_self_eq_norm_sq] at hs
    exact hs
  have htend : Tendsto (fun n => Finset.univ.image (phi W n)) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro a b hab p hp
      rw [Finset.mem_image] at hp ⊢
      obtain ⟨t, _, rfl⟩ := hp
      have h1 := (mem_range_phi W a (phi W a t)).1 ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := (mem_range_phi W b (phi W a t)).2 (by omega)
      exact ⟨t', Finset.mem_univ _, ht'⟩
    · intro p
      refine ⟨p.1 + 1, ?_⟩
      rw [Finset.mem_image]
      obtain ⟨t, ht⟩ := (mem_range_phi W (p.1+1) p).2 (by omega)
      exact ⟨t, Finset.mem_univ _, ht⟩
  have h2 := hs'.comp htend
  refine Tendsto.congr (fun n => ?_) h2
  simp only [Function.comp_apply]
  rw [Finset.sum_image (fun a _ b _ hab => phi_injective W n hab)]
  rfl

end Final

end OMA.Aux249189

open OMA.Aux249189 in
theorem OMA.solution : type_of% @OMA.S_mo_249189.main := by
  intro H B _ _ _ _ _ _ _ _ _ _ i hinj hdr hm
  have hm' : ∀ k : ℕ, ∃ n : ℕ, ∃ u : Fin n → H, Orthonormal ℝ u ∧
      ∀ (m : ℕ) (v : Fin m → H), Orthonormal ℝ v → (∀ j k', ⟪v j, u k'⟫ = 0) →
        (OMA.S_mo_249189.finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖}
          ≤ ENNReal.ofReal ((1/2 : ℝ)^k) :=
    fun k => hm _ (by positivity)
  choose nu u hu_on hu using hm'
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  classical
  let W : ℕ → Finset H := fun k => insert (d k) (Finset.univ.image (u k))
  have hWu : ∀ k j, u k j ∈ K W (k+1) := by
    intro k j
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨k, Finset.self_mem_range_succ k,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
  have hWd : ∀ k, d k ∈ K W (k+1) := by
    intro k
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨k, Finset.self_mem_range_succ k, Finset.mem_insert_self _ _⟩
  have hT : ∀ k, PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
      ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
    intro k
    have hmeas : Measurable (fun ω => S W i (k+1+1) ω - S W i (k+1) ω) :=
      (S_measurable W i _).sub (S_measurable W i _)
    have hset : MeasurableSet {b : B | (1/2 : ℝ)^k < ‖b‖} :=
      measurableSet_lt measurable_const measurable_norm
    have e1 : PP W {ω | (1/2 : ℝ)^k < ‖S W i (k+1+1) ω - S W i (k+1) ω‖}
        = ((PP W).map (fun ω => S W i (k+1+1) ω - S W i (k+1) ω)) {b | (1/2 : ℝ)^k < ‖b‖} := by
      rw [Measure.map_apply hmeas hset]; rfl
    rw [e1, law_incr]
    apply hu k _ _ (blk_orthonormal W (k+1))
    intro j j'
    exact Submodule.inner_left_of_mem_orthogonal (hWu k j') (blk_mem_orth W (k+1) j)
  have hdense : ⊤ ≤ (Submodule.span ℝ (Set.range (E W))).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    have hsub : Set.range d ⊆ (Submodule.span ℝ (Set.range (E W)) : Set H) := by
      rintro _ ⟨k, rfl⟩
      have h2 := K_le_span W (k+1) (hWd k)
      exact Submodule.span_mono (by rw [range_bas]; exact Set.image_subset_range _ _) h2
    have hx : x ∈ closure (Set.range d) := by rw [hd.closure_range]; trivial
    exact closure_mono hsub hx
  have hconv := tendsto_fg W i hT
  have hchar : ∀ ℓ : StrongDual ℝ B, charFunDual (muinf W i hT : Measure B) ℓ
      = Complex.exp (-((‖ℓ.comp i‖^2 / 2 : ℝ) : ℂ)) := by
    intro ℓ
    have e1 : ∀ x, ℓ (i x) = ⟪(InnerProductSpace.toDual ℝ H).symm (ℓ.comp i), x⟫ :=
      fun x => by rw [InnerProductSpace.toDual_symm_apply]; rfl
    have e2 : ‖(InnerProductSpace.toDual ℝ H).symm (ℓ.comp i)‖ = ‖ℓ.comp i‖ :=
      LinearIsometryEquiv.norm_map _ _
    have hlim1 := tendsto_charFunDual W i hT ℓ
    have hlim2 : Tendsto (fun n => charFunDual
        (OMA.S_mo_249189.finiteGaussian i (bas W n) : Measure B) ℓ) atTop
        (𝓝 (Complex.exp (-((‖ℓ.comp i‖^2 / 2 : ℝ) : ℂ)))) := by
      have h3 := tendsto_sum_sq W hdense ((InnerProductSpace.toDual ℝ H).symm (ℓ.comp i))
      rw [e2] at h3
      have hF : Continuous (fun x : ℝ => Complex.exp (-(x : ℂ))) := by fun_prop
      have h4 := (hF.tendsto _).comp (h3.div_const 2)
      refine Tendsto.congr (fun n => ?_) h4
      simp only [Function.comp_apply]
      rw [charFunDual_fg]
      simp_rw [e1]
    rw [muinf_coe]
    exact tendsto_nhds_unique hlim1 hlim2
  have hmarg : ∀ ℓ : StrongDual ℝ B, (muinf W i hT : Measure B).map ℓ
      = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal) := by
    intro ℓ
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq_charFunDual_smul, hchar, charFun_gaussianReal]
    congr 1
    have h5 : ‖(t • ℓ).comp i‖ = |t| * ‖ℓ.comp i‖ := by
      rw [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_eq_abs]
    have h6 : (|t| * ‖ℓ.comp i‖)^2 = t^2 * ‖ℓ.comp i‖^2 := by rw [mul_pow, sq_abs]
    rw [h5, h6, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have huniq : ∀ μ' : ProbabilityMeasure B, (∀ ℓ : B →L[ℝ] ℝ, (μ' : Measure B).map ℓ
      = gaussianReal 0 ((‖ℓ.comp i‖ ^ 2 : ℝ).toNNReal)) → μ' = muinf W i hT := by
    intro μ' hμ'
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    funext ℓ
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    rw [hμ' ℓ, hmarg ℓ]
  have hcomp : IsCompact (closure (Set.range
      (fun n => OMA.S_mo_249189.finiteGaussian i (bas W n)))) := by
    have hK := hconv.isCompact_insert_range
    apply hK.of_isClosed_subset isClosed_closure
    exact closure_minimal (Set.subset_insert _ _) hK.isClosed
  refine ⟨dim W, bas W, bas_orthonormal W, span_bas_mono W, ?_, ?_, ?_, hcomp,
    ⟨muinf W i hT, hmarg, huniq⟩, ?_⟩
  · apply Dense.mono _ hd
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iUnion.2 ⟨k+1, K_le_span W (k+1) (hWd k)⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    refine ⟨k+1, fun m v hv horth => ?_⟩
    have h1 : ∀ j k', ⟪v j, u k k'⟫ = 0 := by
      intro j k'
      apply inner_eq_zero_of_mem_span (K_le_span W (k+1) (hWu k k'))
      rintro _ ⟨t, rfl⟩
      exact horth j t
    calc (OMA.S_mo_249189.finiteGaussian i v : Measure B) {b | ε < ‖b‖}
        ≤ (OMA.S_mo_249189.finiteGaussian i v : Measure B) {b | (1/2 : ℝ)^k < ‖b‖} :=
          measure_mono (fun b hb => lt_trans hk hb)
      _ ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := hu k m v hv h1
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hk.le
  · have ht := isTightMeasureSet_of_isCompact_closure hcomp
    convert ht using 1
    ext ν
    simp [Set.mem_range]
  · intro μ' hμ'
    rw [huniq μ' hμ']
    exact hconv
