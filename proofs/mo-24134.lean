import OMAStatements.S_mo_24134

open OMA.S_mo_24134

namespace OMA.P_mo_24134

open Complex Filter Topology
open scoped Matrix.Norms.Operator

section MatrixAnalysis

variable {n : ℕ}

lemma map_ofReal_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

lemma map_ofReal_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
  ext i j
  simp

lemma map_ofReal_sub (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j
  simp

lemma map_ofReal_one : (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Matrix exponential as an element of `GL (Fin n) ℝ`. -/
noncomputable def expGL (A : Matrix (Fin n) (Fin n) ℝ) : GL (Fin n) ℝ :=
  (Matrix.isUnit_exp A).unit

@[simp]
lemma expGL_val (A : Matrix (Fin n) (Fin n) ℝ) :
    ((expGL A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp A :=
  rfl

@[simp]
lemma expGL_zero : expGL (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  simp [NormedSpace.exp_zero]

lemma expGL_neg (A : Matrix (Fin n) (Fin n) ℝ) : expGL (-A) = (expGL A)⁻¹ := by
  apply Units.ext
  change NormedSpace.exp (-A) = ((expGL A)⁻¹ : GL (Fin n) ℝ).val
  rw [Matrix.coe_units_inv, expGL_val]
  exact Matrix.exp_neg A

lemma expGL_add_of_commute {A B : Matrix (Fin n) (Fin n) ℝ} (h : Commute A B) :
    expGL (A + B) = expGL A * expGL B := by
  apply Units.ext
  exact Matrix.exp_add_of_commute A B h

lemma expGL_units_conj (g : GL (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    expGL ((g : Matrix (Fin n) (Fin n) ℝ) * A * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      g * expGL A * g⁻¹ := by
  apply Units.ext
  exact Matrix.exp_units_conj g A

lemma continuous_expGL : Continuous (expGL (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨NormedSpace.exp_continuous, ?_⟩
  have h : (fun A : Matrix (Fin n) (Fin n) ℝ => ((expGL A)⁻¹ : GL (Fin n) ℝ).val) =
      fun A => NormedSpace.exp (-A) := by
    funext A
    rw [← expGL_neg, expGL_val]
  rw [h]
  exact NormedSpace.exp_continuous.comp continuous_neg

/-- Lie-Trotter product formula in `Matrix (Fin n) (Fin n) ℝ`. -/
lemma tendsto_lie_trotter (A B : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto
      (fun k : ℕ =>
        (NormedSpace.exp ((1 / (k : ℝ)) • A) * NormedSpace.exp ((1 / (k : ℝ)) • B)) ^ k)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => NormedSpace.exp (s • A) * NormedSpace.exp (s • B)
  have hfA := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hfA
  have hfB := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hfB
  have hf := hfA.fun_mul hfB
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hf
  have hexp0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
  let e := HasStrictFDerivAt.toOpenPartialHomeomorph
    (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) NormedSpace.exp hexp0
  have he0 : e 0 = 1 := by
    change NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℝ) = 1
    exact NormedSpace.exp_zero
  have he_symm_1 : e.symm 1 = 0 := by
    rw [← he0]
    exact e.left_inv (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) hexp0)
  have hlog_deriv := HasStrictFDerivAt.to_localInverse
    (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) hexp0
  rw [NormedSpace.exp_zero] at hlog_deriv
  have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
  have hcomp := (hf0.symm ▸ hlog_deriv.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hf
  have hslope := hcomp.tendsto_slope_zero
  simp only [slope_def_module, zero_add, Function.comp_apply, hf0] at hslope
  have hinv_tendsto : Tendsto (fun k : ℕ => (1 / (k : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [one_div, Nat.cast_ne_zero.mpr hk.ne']
  have hseq : Tendsto (fun k : ℕ => (k : ℝ) • e.symm (f (1 / (k : ℝ)))) atTop (𝓝 (A + B)) := by
    have h := hslope.comp hinv_tendsto
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_gt_atTop 0] with k hk
    change ((1 / (k : ℝ))⁻¹ • (e.symm (f (1 / (k : ℝ))) - e.symm 1)) = (k : ℝ) • e.symm (f (1 / (k : ℝ)))
    simp [he_symm_1, one_div]
  have hf_cont : ContinuousAt f 0 := hf.continuousAt
  have hf_mem : ∀ᶠ k : ℕ in atTop, f (1 / (k : ℝ)) ∈ e.target := by
    have h1 : f 0 ∈ e.target := by
      have hf0 : f 0 = 1 := by simp [f, NormedSpace.exp_zero]
      rw [hf0, ← he0]
      exact e.map_source (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
        (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) hexp0)
    have hopen : e.target ∈ 𝓝 (f 0) := e.open_target.mem_nhds h1
    exact (hf_cont.tendsto.comp (hinv_tendsto.mono_right nhdsWithin_le_nhds)) hopen
  have hexp_seq : Tendsto (fun k : ℕ => NormedSpace.exp ((k : ℝ) • e.symm (f (1 / (k : ℝ)))))
      atTop (𝓝 (NormedSpace.exp (A + B))) :=
    NormedSpace.exp_continuous.continuousAt.tendsto.comp hseq
  refine hexp_seq.congr' ?_
  filter_upwards [hf_mem] with k hk
  have hright : NormedSpace.exp (e.symm (f (1 / (k : ℝ)))) = f (1 / (k : ℝ)) :=
    e.right_inv hk
  have hnsmul : ((k : ℝ) • e.symm (f (1 / (k : ℝ)))) = k • e.symm (f (1 / (k : ℝ))) :=
    Nat.cast_smul_eq_nsmul ℝ k _
  rw [hnsmul, Matrix.exp_nsmul, hright]

/-- The Lie algebra of a closed subgroup `G ≤ GL (Fin n) ℝ`. -/
def lieAlgSet (G : Subgroup (GL (Fin n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∀ t : ℝ, expGL (t • A) ∈ G}

lemma isClosed_lieAlgSet {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ))) :
    IsClosed (lieAlgSet G) := by
  have h : lieAlgSet G = ⋂ t : ℝ, (fun A => expGL (t • A)) ⁻¹' (G : Set (GL (Fin n) ℝ)) := by
    ext A
    simp [lieAlgSet]
  rw [h]
  refine isClosed_iInter fun t => hG.preimage ?_
  exact continuous_expGL.comp (continuous_const_smul t)

lemma zero_mem_lieAlgSet (G : Subgroup (GL (Fin n) ℝ)) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ lieAlgSet G := by
  intro t
  simp [expGL_zero]

lemma smul_mem_lieAlgSet {G : Subgroup (GL (Fin n) ℝ)} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ lieAlgSet G) : c • A ∈ lieAlgSet G := by
  intro t
  rw [smul_smul]
  exact hA (t * c)

lemma add_mem_lieAlgSet {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ)))
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ lieAlgSet G) (hB : B ∈ lieAlgSet G) :
    A + B ∈ lieAlgSet G := by
  intro t
  have ht := tendsto_lie_trotter (t • A) (t • B)
  have hseq_val : Tendsto
      (fun k : ℕ =>
        (((expGL ((1 / (k : ℝ)) • (t • A)) * expGL ((1 / (k : ℝ)) • (t • B))) ^ k : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ))
      atTop (𝓝 ((expGL (t • (A + B)) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
    simpa [smul_add] using ht
  have hseq_inv : Tendsto
      (fun k : ℕ =>
        ((((expGL ((1 / (k : ℝ)) • (t • A)) * expGL ((1 / (k : ℝ)) • (t • B))) ^ k)⁻¹ : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ))
      atTop (𝓝 (((expGL (t • (A + B)))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
    have hneg := tendsto_lie_trotter (-(t • B)) (-(t • A))
    have hneg' : Tendsto
        (fun k : ℕ =>
          (NormedSpace.exp ((1 / (k : ℝ)) • (-(t • B))) *
            NormedSpace.exp ((1 / (k : ℝ)) • (-(t • A)))) ^ k)
        atTop (𝓝 (NormedSpace.exp (-(t • (A + B))))) := by
      simpa [smul_add, neg_add, add_comm] using hneg
    have hgoal : (((expGL (t • (A + B)))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (-(t • (A + B))) := by
      rw [← expGL_neg, expGL_val]
    rw [hgoal]
    refine hneg'.congr fun k => ?_
    have h1 : ((expGL ((1 / (k : ℝ)) • (t • A)) * expGL ((1 / (k : ℝ)) • (t • B))) ^ k)⁻¹ =
        (expGL ((1 / (k : ℝ)) • (-(t • B))) * expGL ((1 / (k : ℝ)) • (-(t • A)))) ^ k := by
      rw [← inv_pow, mul_inv_rev, ← expGL_neg, ← expGL_neg, smul_neg, smul_neg]
    rw [h1]
    rfl
  have hseq_GL : Tendsto
      (fun k : ℕ => (expGL ((1 / (k : ℝ)) • (t • A)) * expGL ((1 / (k : ℝ)) • (t • B))) ^ k)
      atTop (𝓝 (expGL (t • (A + B)))) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    exact hseq_val.prodMk_nhds (MulOpposite.continuous_op.continuousAt.tendsto.comp hseq_inv)
  refine hG.mem_of_tendsto hseq_GL (Eventually.of_forall fun k => ?_)
  refine G.pow_mem (G.mul_mem ?_ ?_) k
  · rw [smul_smul]; exact hA _
  · rw [smul_smul]; exact hB _

/-- The Lie algebra of a closed subgroup `G` as a `Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def lieAlg {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ))) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := lieAlgSet G
  zero_mem' := zero_mem_lieAlgSet G
  add_mem' := add_mem_lieAlgSet hG
  smul_mem' c _ hA := smul_mem_lieAlgSet c hA

lemma conj_mem_lieAlg {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ)))
    {g : GL (Fin n) ℝ} (hg : g ∈ G) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ lieAlg hG) :
    (g : Matrix (Fin n) (Fin n) ℝ) * A * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) ∈
      lieAlg hG := by
  intro t
  have h1 : t • ((g : Matrix (Fin n) (Fin n) ℝ) * A *
      ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) =
      (g : Matrix (Fin n) (Fin n) ℝ) * (t • A) *
      ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [h1, expGL_units_conj]
  exact G.mul_mem (G.mul_mem hg (hA t)) (G.inv_mem hg)

lemma bracket_mem_lieAlg {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ)))
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ lieAlg hG) (hB : B ∈ lieAlg hG) :
    A * B - B * A ∈ lieAlg hG := by
  let γ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => NormedSpace.exp (s • A) * B * NormedSpace.exp (-(s • A))
  have hγ_deriv := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, smul_neg] at h2
    have h3 := h1.mul_const B
    have h4 := h3.mul h2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h4
    exact h4
  have hslope := hγ_deriv.tendsto_slope_zero
  simp only [slope_def_module, zero_add, Pi.mul_apply, zero_smul, neg_zero, NormedSpace.exp_zero,
    one_mul, mul_one] at hslope
  have hmem : ∀ s : ℝ, s⁻¹ • (NormedSpace.exp (s • A) * B * NormedSpace.exp (-(s • A)) - B) ∈ lieAlg hG := by
    intro s
    refine (lieAlg hG).smul_mem s⁻¹ ((lieAlg hG).sub_mem ?_ hB)
    have hγs : NormedSpace.exp (s • A) * B * NormedSpace.exp (-(s • A)) =
        (expGL (s • A) : Matrix (Fin n) (Fin n) ℝ) * B *
          (((expGL (s • A))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      simp [← expGL_neg]
    rw [hγs]
    exact conj_mem_lieAlg hG (hA s) hB
  exact (isClosed_lieAlgSet hG).mem_of_tendsto hslope (Eventually.of_forall hmem)

lemma expGL_mem_connectedComponent_one {G : Subgroup (GL (Fin n) ℝ)}
    (hG : IsClosed (G : Set (GL (Fin n) ℝ))) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ lieAlg hG) :
    (⟨expGL A, by simpa using hA 1⟩ : G) ∈ connectedComponent (1 : G) := by
  let γ : ℝ → G := fun t => ⟨expGL (t • A), hA t⟩
  have hcont : Continuous γ :=
    (continuous_expGL.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hconn : IsConnected (γ '' Set.univ) := isConnected_univ.image γ hcont.continuousOn
  have h1 : (1 : G) ∈ γ '' Set.univ := ⟨0, Set.mem_univ _, by ext; simp [γ]⟩
  have h2 : (⟨expGL A, by simpa using hA 1⟩ : G) ∈ γ '' Set.univ :=
    ⟨1, Set.mem_univ _, by ext; simp [γ]⟩
  exact hconn.subset_connectedComponent h1 h2

lemma exp_injective_near_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ A B : Matrix (Fin n) (Fin n) ℝ, ‖A‖ < r₀ → ‖B‖ < r₀ →
        NormedSpace.exp A = NormedSpace.exp B → A = B := by
  have hexp0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
  let e := HasStrictFDerivAt.toOpenPartialHomeomorph
    (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) NormedSpace.exp hexp0
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ e.source :=
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ)) hexp0
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  refine ⟨r₀, hr₀, fun A B hA hB heq => ?_⟩
  have hA' : A ∈ e.source := hball (by simpa [Metric.mem_ball, dist_zero_right] using hA)
  have hB' : B ∈ e.source := hball (by simpa [Metric.mem_ball, dist_zero_right] using hB)
  exact e.injOn hA' hB' heq

end MatrixAnalysis

section LaurentDecomposition

variable {n : ℕ}

/-- Uniqueness of coefficients for a finite sum of `z^p * (conj z)^q` on `ℂˣ`. -/
lemma laurent_coeff_eq_zero {S : Finset (ℤ × ℤ)} {c : ℤ × ℤ → ℂ}
    (h : ∀ z : ℂˣ, ∑ pq ∈ S, (z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2 * c pq = 0) :
    ∀ pq ∈ S, c pq = 0 := by
  intro pq₀ hpq₀
  let d₀ : ℤ := pq₀.1 - pq₀.2
  let s₀ : ℤ := pq₀.1 + pq₀.2
  have h_radial : ∀ r : ℝ, 0 < r →
      ∑ pq ∈ S.filter (fun pq => pq.1 - pq.2 = d₀), (r : ℂ) ^ (pq.1 + pq.2) * c pq = 0 := by
    intro r hr
    have hθ : ∀ θ : ℝ,
        ∑ pq ∈ S, ((r : ℂ) ^ (pq.1 + pq.2) * c pq) *
          Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ) = 0 := by
      intro θ
      have hz_ne : ((r : ℂ) * Complex.exp (Complex.I * θ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      let z : ℂˣ := Units.mk0 _ hz_ne
      have hz := h z
      have hz_mul := congrArg (· * Complex.exp ((-(d₀ : ℂ)) * Complex.I * θ)) hz
      simp only [zero_mul, Finset.sum_mul] at hz_mul
      rw [← hz_mul]
      refine Finset.sum_congr rfl fun pq _ => ?_
      have hstar : starRingEnd ℂ (z : ℂ) = (r : ℂ) * Complex.exp (-(Complex.I * θ)) := by
        simp [z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      have hz1 : (z : ℂ) ^ pq.1 = (r : ℂ) ^ pq.1 * Complex.exp ((pq.1 : ℂ) * (Complex.I * θ)) := by
        simp [z, mul_zpow, ← Complex.exp_int_mul]
      have hz2 : (starRingEnd ℂ (z : ℂ)) ^ pq.2 =
          (r : ℂ) ^ pq.2 * Complex.exp ((pq.2 : ℂ) * (-(Complex.I * θ))) := by
        rw [hstar, mul_zpow, ← Complex.exp_int_mul]
      rw [hz1, hz2]
      have hrpow : (r : ℂ) ^ pq.1 * (r : ℂ) ^ pq.2 = (r : ℂ) ^ (pq.1 + pq.2) := by
        rw [← zpow_add₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
      have hexp : Complex.exp ((pq.1 : ℂ) * (Complex.I * θ)) *
          Complex.exp ((pq.2 : ℂ) * (-(Complex.I * θ))) *
          Complex.exp (-(d₀ : ℂ) * Complex.I * θ) =
          Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((r : ℂ) ^ (pq.1 + pq.2) * c pq) *
            Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ)
            = ((r : ℂ) ^ pq.1 * (r : ℂ) ^ pq.2) * c pq *
              (Complex.exp ((pq.1 : ℂ) * (Complex.I * θ)) *
                Complex.exp ((pq.2 : ℂ) * (-(Complex.I * θ))) *
                Complex.exp (-(d₀ : ℂ) * Complex.I * θ)) := by
          rw [hrpow, hexp]
        _ = (r : ℂ) ^ pq.1 * Complex.exp ((pq.1 : ℂ) * (Complex.I * θ)) *
            ((r : ℂ) ^ pq.2 * Complex.exp ((pq.2 : ℂ) * (-(Complex.I * θ)))) * c pq *
            Complex.exp (-(d₀ : ℂ) * Complex.I * θ) := by ring
    have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ pq ∈ S, ((r : ℂ) ^ (pq.1 + pq.2) * c pq) *
          Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ)) = 0 := by
      simp_rw [hθ]
      simp
    have hint_sum : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ pq ∈ S, ((r : ℂ) ^ (pq.1 + pq.2) * c pq) *
          Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ)) =
        ∑ pq ∈ S, ((r : ℂ) ^ (pq.1 + pq.2) * c pq) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (((pq.1 - pq.2 - d₀ : ℤ) : ℂ) * Complex.I * θ) := by
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun pq _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · intro pq _
        refine Continuous.intervalIntegrable ?_ _ _
        fun_prop
    rw [hint_sum] at hint_zero
    have hint_eval : ∀ m : ℤ,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * θ)) =
          if m = 0 then (2 * Real.pi : ℂ) else 0 := by
      intro m
      by_cases hm : m = 0
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        have hne : ((m : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
        have h1 := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hne
        have h2 : Complex.exp ((m : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
          have : (m : ℂ) * Complex.I * (2 * Real.pi : ℝ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h1, h2]
        simp
    have h3 : (2 * Real.pi : ℂ) *
        ∑ pq ∈ S.filter (fun pq => pq.1 - pq.2 = d₀), (r : ℂ) ^ (pq.1 + pq.2) * c pq = 0 := by
      rw [Finset.mul_sum, ← hint_zero]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [hint_eval (pq.1 - pq.2 - d₀)]
      by_cases hdm : pq.1 - pq.2 = d₀
      · simp [hdm, sub_self, mul_comm]
      · have hne : pq.1 - pq.2 - d₀ ≠ 0 := sub_ne_zero.mpr hdm
        simp [hdm, hne]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact (mul_eq_zero.mp h3).resolve_left h2pi
  let T := S.filter (fun pq => pq.1 - pq.2 = d₀)
  have hpq₀T : pq₀ ∈ T := Finset.mem_filter.mpr ⟨hpq₀, rfl⟩
  let K : ℤ := T.inf' ⟨pq₀, hpq₀T⟩ (fun pq => pq.1 + pq.2)
  let P : Polynomial ℂ := ∑ pq ∈ T, Polynomial.C (c pq) * Polynomial.X ^ (pq.1 + pq.2 - K).toNat
  have hP_eval : ∀ r : ℝ, 0 < r → Polynomial.eval (r : ℂ) P = 0 := by
    intro r hr
    have h1 := h_radial r hr
    have h2 := congrArg (· * (r : ℂ) ^ (-K)) h1
    simp only [zero_mul, Finset.sum_mul] at h2
    rw [← h2]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have hle : K ≤ pq.1 + pq.2 := Finset.inf'_le (fun pq => pq.1 + pq.2) hpq
    have hnonneg : 0 ≤ pq.1 + pq.2 - K := sub_nonneg.mpr hle
    have hpow : (r : ℂ) ^ (pq.1 + pq.2 - K).toNat = (r : ℂ) ^ (pq.1 + pq.2) * (r : ℂ) ^ (-K) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, sub_eq_add_neg,
        zpow_add₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
    rw [hpow]
    ring
  have hP_zero : P = 0 := by
    by_contra hne
    have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (Set.image (fun r : ℝ => (r : ℂ)) (Set.Ioi (0 : ℝ))).Infinite :=
      (Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn
    obtain ⟨z, ⟨r, hr, rfl⟩, hz_not⟩ := hinf.exists_notMem_finite hfin
    have hroot : (r : ℂ) ∈ P.roots := (Polynomial.mem_roots hne).mpr (hP_eval r hr)
    exact hz_not (Multiset.mem_toFinset.mpr hroot)
  have hcoeff : P.coeff (s₀ - K).toNat = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  rw [Polynomial.finset_sum_coeff] at hcoeff
  have hsingle : (∑ pq ∈ T, (Polynomial.C (c pq) * Polynomial.X ^ (pq.1 + pq.2 - K).toNat).coeff
      (s₀ - K).toNat) = c pq₀ := by
    rw [Finset.sum_eq_single pq₀]
    · simp [s₀]
    · intro pq hpq hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hneq_exp : (pq.1 + pq.2 - K).toNat ≠ (s₀ - K).toNat := by
        intro heq
        have hle1 : 0 ≤ pq.1 + pq.2 - K := sub_nonneg.mpr (Finset.inf'_le _ hpq)
        have hle2 : 0 ≤ s₀ - K := sub_nonneg.mpr (Finset.inf'_le _ hpq₀T)
        have heqZ : pq.1 + pq.2 - K = s₀ - K := by omega
        have hsum : pq.1 + pq.2 = pq₀.1 + pq₀.2 := by omega
        have hdiff : pq.1 - pq.2 = pq₀.1 - pq₀.2 := (Finset.mem_filter.mp hpq).2
        apply hne
        ext <;> omega
      simp [hneq_exp.symm]
    · intro hnot; exact absurd hpq₀T hnot
  rw [hsingle] at hcoeff
  exact hcoeff

/-- Convert a real polynomial in 2 variables into an `AddMonoidAlgebra ℂ (ℤ × ℤ)`. -/
noncomputable def polyToLaurent (q : MvPolynomial (Fin 2) ℝ) : AddMonoidAlgebra ℂ (ℤ × ℤ) :=
  let x : AddMonoidAlgebra ℂ (ℤ × ℤ) :=
    (1 / 2 : ℂ) • (AddMonoidAlgebra.single (1, 0) 1 + AddMonoidAlgebra.single (0, 1) 1)
  let y : AddMonoidAlgebra ℂ (ℤ × ℤ) :=
    (-Complex.I / 2 : ℂ) • (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 1) 1)
  MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp Complex.ofRealHom) ![x, y] q

/-- Evaluate an element of `AddMonoidAlgebra ℂ (ℤ × ℤ)` at `z : ℂˣ`. -/
noncomputable def evalLaurent (z : ℂˣ) : AddMonoidAlgebra ℂ (ℤ × ℤ) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun pq : Multiplicative (ℤ × ℤ) =>
        (z : ℂ) ^ (Multiplicative.toAdd pq).1 * (starRingEnd ℂ (z : ℂ)) ^ (Multiplicative.toAdd pq).2
      map_one' := by simp
      map_mul' := fun a b => by
        have hz : (z : ℂ) ≠ 0 := z.ne_zero
        have hzc : starRingEnd ℂ (z : ℂ) ≠ 0 := by simp [hz]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hz, zpow_add₀ hzc]
        ring }
    (fun _ _ => Commute.all _ _)

lemma evalLaurent_single (z : ℂˣ) (pq : ℤ × ℤ) (c : ℂ) :
    evalLaurent z (AddMonoidAlgebra.single pq c) =
      c * ((z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2) := by
  simp [evalLaurent, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

lemma evalLaurent_eq_sum (z : ℂˣ) (f : AddMonoidAlgebra ℂ (ℤ × ℤ)) :
    evalLaurent z f =
      ∑ pq ∈ f.coeff.support, (z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2 * f.coeff pq := by
  have hf : f = ∑ pq ∈ f.coeff.support, AddMonoidAlgebra.single pq (f.coeff pq) := by
    apply AddMonoidAlgebra.coeff_injective
    ext pq
    simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [evalLaurent_single]
  ring

lemma evalLaurent_polyToLaurent (z : ℂˣ) (q : MvPolynomial (Fin 2) ℝ) :
    evalLaurent z (polyToLaurent q) = (MvPolynomial.eval ![(z : ℂ).re, (z : ℂ).im] q : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp [polyToLaurent, MvPolynomial.eval₂_C, evalLaurent_single]
  | add p q hp hq =>
    have hadd : polyToLaurent (p + q) = polyToLaurent p + polyToLaurent q := by
      simp [polyToLaurent, MvPolynomial.eval₂_add]
    rw [hadd, map_add, hp, hq, map_add, Complex.ofReal_add]
  | mul_X p i hp =>
    have hmul : polyToLaurent (p * MvPolynomial.X i) = polyToLaurent p * polyToLaurent (MvPolynomial.X i) := by
      simp [polyToLaurent, MvPolynomial.eval₂_mul]
    rw [hmul, map_mul, hp, map_mul, Complex.ofReal_mul, MvPolynomial.eval_X]
    congr 1
    fin_cases i
    · simp only [Fin.zero_eta, polyToLaurent, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
        smul_add, AddMonoidAlgebra.smul_single, map_add, evalLaurent_single, smul_eq_mul,
        mul_one, zpow_one, zpow_zero, one_mul]
      rw [Complex.re_eq_add_conj (z : ℂ)]
      ring
    · simp only [Fin.mk_one, polyToLaurent, MvPolynomial.eval₂_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_sub, AddMonoidAlgebra.smul_single, map_sub, evalLaurent_single,
        smul_eq_mul, mul_one, zpow_one, zpow_zero, one_mul]
      rw [Complex.im_eq_sub_conj (z : ℂ)]
      field_simp [Complex.I_ne_zero]
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Every algebraic representation `ρ : ℂˣ →* GL (Fin n) ℝ` decomposes over `ℂ` into a finite
family of mutually orthogonal idempotents summing to `1`. -/
lemma exists_idempotent_decomp {ρ : ℂˣ →* GL (Fin n) ℝ} (hρ : IsAlgebraicRep ρ) :
    ∃ (S : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ),
      (∀ z : ℂˣ,
        (ρ z : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
          ∑ pq ∈ S, ((z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2) • P pq) ∧
      (∀ pq ∈ S, P pq * P pq = P pq) ∧
      (∀ pq ∈ S, ∀ rs ∈ S, pq ≠ rs → P pq * P rs = 0) ∧
      (∑ pq ∈ S, P pq = 1) := by
  obtain ⟨k, Q, hQ⟩ := hρ
  let L : Fin n → Fin n → AddMonoidAlgebra ℂ (ℤ × ℤ) :=
    fun i j => polyToLaurent (Q i j) * AddMonoidAlgebra.single (-(k : ℤ), -(k : ℤ)) 1
  let S : Finset (ℤ × ℤ) :=
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (L i j).coeff.support
  let P : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ := fun pq i j => (L i j).coeff pq
  have h_expand : ∀ z : ℂˣ,
      (ρ z : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
        ∑ pq ∈ S, ((z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2) • P pq := by
    intro z
    ext i j
    simp only [Matrix.map_apply, hQ z i j, Complex.ofReal_div, Complex.ofReal_pow,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hns : (normSq (z : ℂ) : ℂ) = (z : ℂ) * starRingEnd ℂ (z : ℂ) := by
      rw [Complex.mul_conj]
    have hL : evalLaurent z (L i j) =
        (MvPolynomial.eval ![(z : ℂ).re, (z : ℂ).im] (Q i j) : ℂ) / (normSq (z : ℂ) : ℂ) ^ k := by
      simp only [L, map_mul, evalLaurent_polyToLaurent, evalLaurent_single, one_mul]
      rw [hns, mul_pow, div_eq_mul_inv, mul_inv, ← zpow_natCast, ← zpow_natCast,
        ← zpow_neg, ← zpow_neg]
    rw [← hL, evalLaurent_eq_sum]
    refine Finset.sum_subset ?_ ?_
    · intro pq hpq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hpq⟩⟩
    · intro pq _ hpq_not
      have : (L i j).coeff pq = 0 := Finsupp.notMem_support_iff.mp hpq_not
      simp [P, this]
  -- Prove P pq * ρ_ℂ(w) = w^p * (conj w)^q • P pq for all pq ∈ S, w : ℂˣ
  have h_mul_rho : ∀ pq ∈ S, ∀ w : ℂˣ,
      P pq * (ρ w : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
        ((w : ℂ) ^ pq.1 * (starRingEnd ℂ (w : ℂ)) ^ pq.2) • P pq := by
    intro pq hpq w
    ext i j
    have hzero : ∀ z : ℂˣ,
        ∑ ab ∈ S, (z : ℂ) ^ ab.1 * (starRingEnd ℂ (z : ℂ)) ^ ab.2 *
          ((P ab * (ρ w : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal -
            ((w : ℂ) ^ ab.1 * (starRingEnd ℂ (w : ℂ)) ^ ab.2) • P ab) i j) = 0 := by
      intro z
      have hmul : (ρ (z * w) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
          (ρ z : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal *
            (ρ w : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal := by
        rw [map_mul, Units.val_mul]
        exact map_ofReal_mul _ _
      have h1 := congrArg (fun M => M i j) hmul
      rw [h_expand (z * w), h_expand z] at h1
      rw [Finset.sum_mul] at h1
      have h2 : (∑ ab ∈ S, (((z * w : ℂˣ) : ℂ) ^ ab.1 * (starRingEnd ℂ ((z * w : ℂˣ) : ℂ)) ^ ab.2) • P ab) i j =
          (∑ ab ∈ S, ((z : ℂ) ^ ab.1 * (starRingEnd ℂ (z : ℂ)) ^ ab.2) •
            (((w : ℂ) ^ ab.1 * (starRingEnd ℂ (w : ℂ)) ^ ab.2) • P ab)) i j := by
        apply congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [smul_smul]
        congr 1
        simp only [Units.val_mul, map_mul, mul_zpow]
        ring
      rw [h2] at h1
      have hsub := sub_eq_zero.mpr h1.symm
      rw [← hsub]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Matrix.smul_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ab _ => ?_
      ring
    have hcoeff := laurent_coeff_eq_zero hzero pq hpq
    exact sub_eq_zero.mp hcoeff
  -- Prove P pq * P rs = if pq = rs then P pq else 0
  have h_orth : ∀ pq ∈ S, ∀ rs ∈ S, P pq * P rs = if pq = rs then P pq else 0 := by
    intro pq hpq rs hrs
    ext i j
    have hzero : ∀ w : ℂˣ,
        ∑ ab ∈ S, (w : ℂ) ^ ab.1 * (starRingEnd ℂ (w : ℂ)) ^ ab.2 *
          ((P pq * P ab - if pq = ab then P pq else 0) i j) = 0 := by
      intro w
      have h1 := h_mul_rho pq hpq w
      rw [h_expand w, Finset.mul_sum] at h1
      have h2 : ∑ ab ∈ S, ((w : ℂ) ^ ab.1 * (starRingEnd ℂ (w : ℂ)) ^ ab.2) •
          (if pq = ab then P pq else 0) =
          ((w : ℂ) ^ pq.1 * (starRingEnd ℂ (w : ℂ)) ^ pq.2) • P pq := by
        rw [Finset.sum_eq_single pq]
        · simp
        · intro ab _ hne; simp [hne.symm]
        · intro hnot; exact absurd hpq hnot
      rw [← h2] at h1
      have hsub := sub_eq_zero.mpr (congrArg (fun M => M i j) h1)
      rw [← hsub]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        Matrix.mul_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ab _ => ?_
      ring
    have hcoeff := laurent_coeff_eq_zero hzero rs hrs
    exact sub_eq_zero.mp hcoeff
  refine ⟨S, P, h_expand, ?_, ?_, ?_⟩
  · intro pq hpq
    simpa using h_orth pq hpq pq hpq
  · intro pq hpq rs hrs hne
    simpa [hne] using h_orth pq hpq rs hrs
  · have h1 := h_expand 1
    simp only [map_one, Units.val_one, map_ofReal_one, one_zpow, mul_one, one_smul] at h1
    exact h1.symm

/-- Powers of a linear combination of mutually orthogonal idempotents summing to `1`. -/
lemma idempotent_sum_pow {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {P : ι → Matrix (Fin n) (Fin n) ℂ}
    (hidem : ∀ a ∈ S, P a * P a = P a)
    (horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → P a * P b = 0)
    (hsum : ∑ a ∈ S, P a = 1) (c : ι → ℂ) (k : ℕ) :
    (∑ a ∈ S, c a • P a) ^ k = ∑ a ∈ S, (c a ^ k) • P a := by
  induction k with
  | zero =>
    simp [hsum]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hidem a ha, pow_succ]
    · intro b hb hba
      rw [Matrix.smul_mul, Matrix.mul_smul, horth a ha b hb hba.symm, smul_zero, smul_zero]
    · intro hnot; exact absurd ha hnot

/-- Exponential of a linear combination of mutually orthogonal idempotents summing to `1`. -/
lemma exp_idempotent_sum {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {P : ι → Matrix (Fin n) (Fin n) ℂ}
    (hidem : ∀ a ∈ S, P a * P a = P a)
    (horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → P a * P b = 0)
    (hsum : ∑ a ∈ S, P a = 1) (c : ι → ℂ) :
    NormedSpace.exp (∑ a ∈ S, c a • P a) = ∑ a ∈ S, Complex.exp (c a) • P a := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hhas : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (∑ a ∈ S, c a • P a) ^ k)
      (∑ a ∈ S, Complex.exp (c a) • P a) := by
    have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹) • (∑ a ∈ S, c a • P a) ^ k =
        ∑ a ∈ S, (((k.factorial : ℂ)⁻¹ * c a ^ k) • P a) := by
      intro k
      rw [idempotent_sum_pow hidem horth hsum c k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]
    simp_rw [hterm]
    refine hasSum_sum fun a _ => ?_
    have hc : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * c a ^ k) (Complex.exp (c a)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℂ) (c a)).hasSum
    exact hc.smul_const (P a)
  exact hhas.tsum_eq

/-- Extract the commuting real generators `X` and `J` of an algebraic representation `ρ`. -/
lemma exists_real_generators {ρ : ℂˣ →* GL (Fin n) ℝ} (hρ : IsAlgebraicRep ρ) :
    ∃ (X J : Matrix (Fin n) (Fin n) ℝ) (S : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ),
      (∀ z : ℂˣ,
        (ρ z : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
          ∑ pq ∈ S, ((z : ℂ) ^ pq.1 * (starRingEnd ℂ (z : ℂ)) ^ pq.2) • P pq) ∧
      (∀ pq ∈ S, P pq * P pq = P pq) ∧
      (∀ pq ∈ S, ∀ rs ∈ S, pq ≠ rs → P pq * P rs = 0) ∧
      (∑ pq ∈ S, P pq = 1) ∧
      X.map Complex.ofReal = ∑ pq ∈ S, ((pq.1 + pq.2 : ℤ) : ℂ) • P pq ∧
      J.map Complex.ofReal = ∑ pq ∈ S, (Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ)) • P pq ∧
      (∀ t : ℝ, expGL (t • X) = ρ (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _))) ∧
      (∀ θ : ℝ, expGL (θ • J) = ρ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _))) ∧
      expGL ((2 * Real.pi) • J) = 1 ∧
      Commute X J := by
  obtain ⟨S, P, hexpand, hidem, horth, hsum⟩ := exists_idempotent_decomp hρ
  let Xc : Matrix (Fin n) (Fin n) ℂ := ∑ pq ∈ S, ((pq.1 + pq.2 : ℤ) : ℂ) • P pq
  let Jc : Matrix (Fin n) (Fin n) ℂ := ∑ pq ∈ S, (Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ)) • P pq
  have hXc_exp : ∀ t : ℝ,
      NormedSpace.exp ((t : ℂ) • Xc) =
        (ρ (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) : Matrix (Fin n) (Fin n) ℝ).map
          Complex.ofReal := by
    intro t
    have h1 : (t : ℂ) • Xc = ∑ pq ∈ S, ((t : ℂ) * ((pq.1 + pq.2 : ℤ) : ℂ)) • P pq := by
      simp [Xc, Finset.smul_sum, smul_smul]
    rw [h1, exp_idempotent_sum hidem horth hsum, hexpand]
    refine Finset.sum_congr rfl fun pq _ => ?_
    congr 1
    have hconj : starRingEnd ℂ (Complex.exp (t : ℂ)) = Complex.exp (t : ℂ) := by
      rw [← Complex.exp_conj, Complex.conj_ofReal]
    simp only [Units.val_mk0, hconj, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hJc_exp : ∀ θ : ℝ,
      NormedSpace.exp ((θ : ℂ) • Jc) =
        (ρ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)) : Matrix (Fin n) (Fin n) ℝ).map
          Complex.ofReal := by
    intro θ
    have h1 : (θ : ℂ) • Jc = ∑ pq ∈ S, ((θ : ℂ) * (Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ))) • P pq := by
      simp [Jc, Finset.smul_sum, smul_smul]
    rw [h1, exp_idempotent_sum hidem horth hsum, hexpand]
    refine Finset.sum_congr rfl fun pq _ => ?_
    congr 1
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    simp only [Units.val_mk0, hconj, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- Show Xc and Jc are real matrices by differentiating at 0
  have hXc_real : ∀ i j, (Xc i j).im = 0 := by
    intro i j
    have hderiv := hasDerivAt_exp_smul_const (𝕂 := ℝ) Xc (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv
    have hentry : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • Xc) i j).im) (Xc i j).im 0 := by
      have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Xc) i j) (Xc i j) 0 := by
        let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact L.hasFDerivAt.comp_hasDerivAt 0 hderiv
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hzero : (fun t : ℝ => (NormedSpace.exp (t • Xc) i j).im) = fun _ => (0 : ℝ) := by
      funext t
      have ht : t • Xc = (t : ℂ) • Xc := rfl
      rw [ht, hXc_exp t]
      simp
    rw [hzero] at hentry
    exact hentry.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hJc_real : ∀ i j, (Jc i j).im = 0 := by
    intro i j
    have hderiv := hasDerivAt_exp_smul_const (𝕂 := ℝ) Jc (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hderiv
    have hentry : HasDerivAt (fun θ : ℝ => (NormedSpace.exp (θ • Jc) i j).im) (Jc i j).im 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • Jc) i j) (Jc i j) 0 := by
        let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact L.hasFDerivAt.comp_hasDerivAt 0 hderiv
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hzero : (fun θ : ℝ => (NormedSpace.exp (θ • Jc) i j).im) = fun _ => (0 : ℝ) := by
      funext θ
      have hθ : θ • Jc = (θ : ℂ) • Jc := rfl
      rw [hθ, hJc_exp θ]
      simp
    rw [hzero] at hentry
    exact hentry.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let X : Matrix (Fin n) (Fin n) ℝ := fun i j => (Xc i j).re
  let J : Matrix (Fin n) (Fin n) ℝ := fun i j => (Jc i j).re
  have hX_map : X.map Complex.ofReal = Xc := by
    ext i j
    exact Complex.ext rfl (by simp [hXc_real i j])
  have hJ_map : J.map Complex.ofReal = Jc := by
    ext i j
    exact Complex.ext rfl (by simp [hJc_real i j])
  have map_exp : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (NormedSpace.exp M).map Complex.ofReal = NormedSpace.exp (M.map Complex.ofReal) := by
    intro M
    let φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toRingHom := RingHom.mapMatrix Complex.ofRealHom
        commutes' := fun r => by
          ext i j
          by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h] }
    have hcont : Continuous φ :=
      LinearMap.continuous_of_finiteDimensional φ.toLinearMap
    exact NormedSpace.map_exp φ hcont M
  have hX_exp : ∀ t : ℝ, expGL (t • X) = ρ (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) := by
    intro t
    apply Units.ext
    ext i j
    apply Complex.ofReal_injective
    have h1 : ((expGL (t • X) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
        NormedSpace.exp ((t : ℂ) • Xc) := by
      rw [expGL_val, map_exp]
      congr 1
      ext a b
      simp [← hX_map]
    exact congrArg (fun M => M i j) (h1.trans (hXc_exp t))
  have hJ_exp : ∀ θ : ℝ, expGL (θ • J) = ρ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)) := by
    intro θ
    apply Units.ext
    ext i j
    apply Complex.ofReal_injective
    have h1 : ((expGL (θ • J) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal =
        NormedSpace.exp ((θ : ℂ) • Jc) := by
      rw [expGL_val, map_exp]
      congr 1
      ext a b
      simp [← hJ_map]
    exact congrArg (fun M => M i j) (h1.trans (hJc_exp θ))
  have hJ_2pi : expGL ((2 * Real.pi) • J) = 1 := by
    rw [hJ_exp (2 * Real.pi)]
    have h1 : Units.mk0 (Complex.exp (Complex.I * (2 * Real.pi : ℝ))) (Complex.exp_ne_zero _) = 1 := by
      apply Units.ext
      have : Complex.I * (2 * Real.pi : ℝ) = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [Units.val_mk0, Units.val_one, this, Complex.exp_two_pi_mul_I]
    rw [h1, map_one]
  have hcomm : Commute X J := by
    show X * J = J * X
    ext i j
    apply Complex.ofReal_injective
    have h1 : (X * J).map Complex.ofReal = Xc * Jc := by
      rw [← hX_map, ← hJ_map]
      exact map_ofReal_mul _ _
    have h2 : (J * X).map Complex.ofReal = Jc * Xc := by
      rw [← hX_map, ← hJ_map]
      exact map_ofReal_mul _ _
    have h3 : Xc * Jc = Jc * Xc := by
      simp only [Xc, Jc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq hpq => Finset.sum_congr rfl fun rs hrs => ?_
      by_cases heq : pq = rs
      · subst heq
        simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
      · simp [Matrix.smul_mul, Matrix.mul_smul, horth pq hpq rs hrs heq,
          horth rs hrs pq hpq (Ne.symm heq)]
    exact congrArg (fun M => M i j) (h1.trans (h3.trans h2.symm))
  exact ⟨X, J, S, P, hexpand, hidem, horth, hsum, hX_map, hJ_map, hX_exp, hJ_exp, hJ_2pi, hcomm⟩

end LaurentDecomposition

section LogSeriesAndContinuity

variable {n : ℕ}

/-- Matrix logarithm power series `∑' k, (-1)^(k+1) / k • E^k` (for `‖E‖ < 1`). -/
noncomputable def logSeries (E : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, (((-1 : ℂ) ^ (k + 1) / (k : ℂ)) • E ^ k)

lemma norm_matrix_map_ofReal (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  simp only [Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.map_apply]

lemma continuousOn_logSeries :
    ContinuousOn (logSeries (n := n)) {E | ‖E‖ < (1 / 2 : ℝ)} := by
  refine continuousOn_tsum (u := fun k : ℕ => (1 / 2 : ℝ) ^ k) ?_ ?_ ?_
  · intro k
    have hpow : Continuous (fun E : Matrix (Fin n) (Fin n) ℂ => E ^ k) := continuous_pow k
    exact (hpow.const_smul (((-1 : ℂ) ^ (k + 1) / (k : ℂ)))).continuousOn
  · exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  · intro k E hE
    rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hpow : ‖E ^ k‖ ≤ ‖E‖ ^ k := norm_pow_le' E hk
      have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hk)]
        exact_mod_cast hk
      calc
        1 / (k : ℝ) * ‖E ^ k‖ ≤ 1 * ‖E‖ ^ k := by
          gcongr
        _ = ‖E‖ ^ k := one_mul _
        _ ≤ (1 / 2 : ℝ) ^ k := by
          gcongr
          exact le_of_lt hE

lemma logSeries_idempotent {S : Finset (ℤ × ℤ)} {P : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hidem : ∀ pq ∈ S, P pq * P pq = P pq)
    (horth : ∀ pq ∈ S, ∀ rs ∈ S, pq ≠ rs → P pq * P rs = 0)
    (hsum : ∑ pq ∈ S, P pq = 1)
    (c : ℤ × ℤ → ℂ)
    (hc_im : ∀ pq ∈ S, P pq ≠ 0 → -(Real.pi) < (c pq).im ∧ (c pq).im ≤ Real.pi)
    (hE_norm : ‖∑ pq ∈ S, (Complex.exp (c pq) - 1) • P pq‖ < 1) :
    logSeries (∑ pq ∈ S, (Complex.exp (c pq) - 1) • P pq) = ∑ pq ∈ S, c pq • P pq := by
  let E : Matrix (Fin n) (Fin n) ℂ := ∑ pq ∈ S, (Complex.exp (c pq) - 1) • P pq
  have hhas : HasSum (fun k : ℕ => (((-1 : ℂ) ^ (k + 1) / (k : ℂ)) • E ^ k))
      (∑ pq ∈ S, c pq • P pq) := by
    have hterm : ∀ k : ℕ, (((-1 : ℂ) ^ (k + 1) / (k : ℂ)) • E ^ k) =
        ∑ pq ∈ S, (((-1 : ℂ) ^ (k + 1) * (Complex.exp (c pq) - 1) ^ k / (k : ℂ)) • P pq) := by
      intro k
      rw [idempotent_sum_pow hidem horth hsum _ k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun pq _ => ?_
      rw [smul_smul]
      congr 1
      ring
    simp_rw [hterm]
    refine hasSum_sum fun pq hpq => ?_
    by_cases hP0 : P pq = 0
    · simp [hP0]
    · have hnorm_w : ‖Complex.exp (c pq) - 1‖ < 1 := by
        have hEP : E * P pq = (Complex.exp (c pq) - 1) • P pq := by
          simp only [E, Finset.sum_mul]
          rw [Finset.sum_eq_single pq]
          · rw [Matrix.smul_mul, hidem pq hpq]
          · intro rs hrs hne
            rw [Matrix.smul_mul, horth rs hrs pq hpq hne, smul_zero]
          · intro hnot; exact absurd hpq hnot
        have h1 : ‖Complex.exp (c pq) - 1‖ * ‖P pq‖ ≤ ‖E‖ * ‖P pq‖ := by
          rw [← norm_smul, ← hEP]
          exact norm_mul_le E (P pq)
        have hPpos : 0 < ‖P pq‖ := norm_pos_iff.mpr hP0
        exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hPpos) hE_norm
      have hlog : Complex.log (1 + (Complex.exp (c pq) - 1)) = c pq := by
        rw [add_sub_cancel]
        exact Complex.log_exp (hc_im pq hpq hP0).1 (hc_im pq hpq hP0).2
      have hts := Complex.hasSum_taylorSeries_log hnorm_w
      rw [hlog] at hts
      exact hts.smul_const (P pq)
  exact hhas.tsum_eq

/-- Real-exponential path `s ↦ exp(s)` on `[0, 1/N]` into `ℂˣ`. -/
noncomputable def realPath (N : ℕ) : C(Set.Icc (0 : ℝ) (1 / (N : ℝ)), ℂˣ) :=
  ⟨fun s => Units.mk0 (Complex.exp (s.1 : ℂ)) (Complex.exp_ne_zero _), by
    rw [Units.continuous_iff]
    refine ⟨by fun_prop, ?_⟩
    have h : (fun s : Set.Icc (0 : ℝ) (1 / (N : ℝ)) =>
        ((Units.mk0 (Complex.exp (s.1 : ℂ)) (Complex.exp_ne_zero _))⁻¹ : ℂˣ).val) =
        fun s => Complex.exp (-(s.1 : ℂ)) := by
      funext s
      simp [Complex.exp_neg]
    rw [h]
    fun_prop⟩

/-- Circle path `s ↦ exp(i * s)` on `[0, 1/N]` into `ℂˣ`. -/
noncomputable def circlePath (N : ℕ) : C(Set.Icc (0 : ℝ) (1 / (N : ℝ)), ℂˣ) :=
  ⟨fun s => Units.mk0 (Complex.exp (Complex.I * s.1)) (Complex.exp_ne_zero _), by
    rw [Units.continuous_iff]
    refine ⟨by fun_prop, ?_⟩
    have h : (fun s : Set.Icc (0 : ℝ) (1 / (N : ℝ)) =>
        ((Units.mk0 (Complex.exp (Complex.I * s.1)) (Complex.exp_ne_zero _))⁻¹ : ℂˣ).val) =
        fun s => Complex.exp (-(Complex.I * s.1)) := by
      funext s
      simp [Complex.exp_neg]
    rw [h]
    fun_prop⟩

/-- Continuity of the real generators `(X', J')` in the compact-open topology on `C(ℂˣ, M_n(ℝ))`. -/
lemma exists_nhds_generators_close
    {ρ : ℂˣ →* GL (Fin n) ℝ} (hρ : IsAlgebraicRep ρ)
    {X J : Matrix (Fin n) (Fin n) ℝ}
    (hX_exp : ∀ t : ℝ, expGL (t • X) = ρ (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)))
    (hJ_exp : ∀ θ : ℝ, expGL (θ • J) = ρ (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)))
    {f : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)}
    (hf : ∀ z, f z = (ρ z : Matrix (Fin n) (Fin n) ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ), IsOpen U ∧ f ∈ U ∧
      ∀ (f' : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)), f' ∈ U →
        ∀ (ρ' : ℂˣ →* GL (Fin n) ℝ), IsAlgebraicRep ρ' →
          (∀ z, f' z = (ρ' z : Matrix (Fin n) (Fin n) ℝ)) →
          ∀ (X' J' : Matrix (Fin n) (Fin n) ℝ),
            (∀ t : ℝ, expGL (t • X') = ρ' (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _))) →
            (∀ θ : ℝ, expGL (θ • J') = ρ' (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _))) →
            ‖X' - X‖ < ε ∧ ‖J' - J‖ < ε := by
  -- Choose N ≥ 1 so that ‖exp(s • X) - 1‖ < 1/4 and ‖exp(s • J) - 1‖ < 1/4 on [0, 1/N]
  have hX_cont : Continuous (fun s : ℝ => NormedSpace.exp (s • X) - 1) :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).sub continuous_const
  have hJ_cont : Continuous (fun s : ℝ => NormedSpace.exp (s • J) - 1) :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).sub continuous_const
  obtain ⟨rX, hrX, hX_small⟩ := Metric.continuousAt_iff.mp hX_cont.continuousAt (1 / 4) (by norm_num)
  obtain ⟨rJ, hrJ, hJ_small⟩ := Metric.continuousAt_iff.mp hJ_cont.continuousAt (1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / rX) (max (1 / rJ) 1))
  have hN_pos : (0 : ℝ) < N := lt_trans (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN_X : 1 / (N : ℝ) < rX := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 / rX < N := lt_of_le_of_lt (le_max_left _ _) hN
    rwa [div_lt_iff₀ hrX, mul_comm] at h1
  have hN_J : 1 / (N : ℝ) < rJ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 / rJ < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    rwa [div_lt_iff₀ hrJ, mul_comm] at h1
  have hX_bound : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • X) - 1‖ < 1 / 4 := by
    intro s hs
    have hd : dist s 0 < rX := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hN_X
    simpa [NormedSpace.exp_zero, dist_zero_right] using hX_small hd
  have hJ_bound : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • J) - 1‖ < 1 / 4 := by
    intro s hs
    have hd : dist s 0 < rJ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hN_J
    simpa [NormedSpace.exp_zero, dist_zero_right] using hJ_small hd
  -- Continuity of logSeries at EX and EJ
  let EX : Matrix (Fin n) (Fin n) ℂ := (NormedSpace.exp ((1 / (N : ℝ)) • X) - 1).map Complex.ofReal
  let EJ : Matrix (Fin n) (Fin n) ℂ := (NormedSpace.exp ((1 / (N : ℝ)) • J) - 1).map Complex.ofReal
  have hEX_lt : ‖EX‖ < 1 / 2 := by
    rw [norm_matrix_map_ofReal]
    exact lt_trans (hX_bound (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩) (by norm_num)
  have hEJ_lt : ‖EJ‖ < 1 / 2 := by
    rw [norm_matrix_map_ofReal]
    exact lt_trans (hJ_bound (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩) (by norm_num)
  have hcont_EX : ContinuousAt (logSeries (n := n)) EX :=
    continuousOn_logSeries.continuousAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hEX_lt)
  have hcont_EJ : ContinuousAt (logSeries (n := n)) EJ :=
    continuousOn_logSeries.continuousAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hEJ_lt)
  obtain ⟨δX, hδX_pos, hδX⟩ := Metric.continuousAt_iff.mp hcont_EX (ε / (N : ℝ)) (div_pos hε hN_pos)
  obtain ⟨δJ, hδJ_pos, hδJ⟩ := Metric.continuousAt_iff.mp hcont_EJ (ε / (N : ℝ)) (div_pos hε hN_pos)
  let δ : ℝ := min (1 / 4) (min δX δJ)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hδX_pos hδJ_pos)
  -- Open neighborhood in C(ℂˣ, M_n(ℝ)) using compact-open topology on KX and KJ
  let γX : ℝ → ℂˣ := fun s => Units.mk0 (Complex.exp (s : ℂ)) (Complex.exp_ne_zero _)
  let γJ : ℝ → ℂˣ := fun s => Units.mk0 (Complex.exp (Complex.I * s)) (Complex.exp_ne_zero _)
  let KX : Set ℂˣ := γX '' Set.Icc 0 (1 / (N : ℝ))
  let KJ : Set ℂˣ := γJ '' Set.Icc 0 (1 / (N : ℝ))
  have hKX_compact : IsCompact KX := isCompact_Icc.image (by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have h : (Units.val ∘ γX) = fun s : ℝ => Complex.exp (s : ℂ) := rfl
      rw [h]; fun_prop
    · have h : (fun s : ℝ => ((γX s)⁻¹ : ℂˣ).val) = fun s : ℝ => Complex.exp (-(s : ℂ)) := by
        funext s; simp [γX, Complex.exp_neg]
      rw [h]; fun_prop)
  have hKJ_compact : IsCompact KJ := isCompact_Icc.image (by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have h : (Units.val ∘ γJ) = fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) := rfl
      rw [h]; fun_prop
    · have h : (fun s : ℝ => ((γJ s)⁻¹ : ℂˣ).val) = fun s : ℝ => Complex.exp (-(Complex.I * (s : ℂ))) := by
        funext s; simp [γJ, Complex.exp_neg]
      rw [h]; fun_prop)
  let subf : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) → C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) := fun g => g - f
  have hsubf_cont : Continuous subf := continuous_id.sub continuous_const
  let UX : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) :=
    subf ⁻¹' {h : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) | Set.MapsTo h KX (Metric.ball 0 δ)}
  let UJ : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) :=
    subf ⁻¹' {h : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) | Set.MapsTo h KJ (Metric.ball 0 δ)}
  refine ⟨UX ∩ UJ,
    ((ContinuousMap.isOpen_setOfPred_mapsTo hKX_compact Metric.isOpen_ball).preimage hsubf_cont).inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hKJ_compact Metric.isOpen_ball).preimage hsubf_cont),
    ⟨fun z _ => by simp [subf, Metric.mem_ball_self hδ_pos],
     fun z _ => by simp [subf, Metric.mem_ball_self hδ_pos]⟩, ?_⟩
  -- Helper: for any algebraic rep ρ'' with ‖exp(s • X'') - 1‖ < 1/2 and ‖exp(s • J'') - 1‖ < 1/2 on [0, 1/N],
  -- logSeries (exp((1/N)•X'') - 1)_ℂ = (1/N) • X''_ℂ and logSeries (exp((1/N)•J'') - 1)_ℂ = (1/N) • J''_ℂ.
  have hlog_eq : ∀ (ρ'' : ℂˣ →* GL (Fin n) ℝ), IsAlgebraicRep ρ'' →
      ∀ (X'' J'' : Matrix (Fin n) (Fin n) ℝ),
        (∀ t : ℝ, expGL (t • X'') = ρ'' (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _))) →
        (∀ θ : ℝ, expGL (θ • J'') = ρ'' (Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _))) →
        (∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • X'') - 1‖ < 1 / 2) →
        (∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • J'') - 1‖ < 1 / 2) →
        logSeries ((NormedSpace.exp ((1 / (N : ℝ)) • X'') - 1).map Complex.ofReal) =
          ((1 / (N : ℝ) : ℂ) • X''.map Complex.ofReal) ∧
        logSeries ((NormedSpace.exp ((1 / (N : ℝ)) • J'') - 1).map Complex.ofReal) =
          ((1 / (N : ℝ) : ℂ) • J''.map Complex.ofReal) := by
    intro ρ'' hρ'' X'' J'' hX'' hJ'' hX''_lt hJ''_lt
    obtain ⟨X0, J0, S, P, hexpand, hidem, horth, hsum, hX0_map, hJ0_map, hX0_exp, hJ0_exp, _, _⟩ :=
      exists_real_generators hρ''
    -- First show X'' = X0 and J'' = J0 by differentiating at 0
    have hX_eq : X'' = X0 := by
      have hd1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X'' (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd1
      have hd2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X0 (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd2
      have hfun : (fun t : ℝ => NormedSpace.exp (t • X'')) = fun t => NormedSpace.exp (t • X0) := by
        funext t
        have := (hX'' t).trans (hX0_exp t).symm
        exact congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ)) this
      exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun t => (congrFun hfun t).symm)).unique hd2
    have hJ_eq : J'' = J0 := by
      have hd1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) J'' (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd1
      have hd2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) J0 (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd2
      have hfun : (fun θ : ℝ => NormedSpace.exp (θ • J'')) = fun θ => NormedSpace.exp (θ • J0) := by
        funext θ
        have := (hJ'' θ).trans (hJ0_exp θ).symm
        exact congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ)) this
      exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun θ => (congrFun hfun θ).symm)).unique hd2
    rw [hX_eq] at hX''_lt ⊢
    rw [hJ_eq] at hJ''_lt ⊢
    constructor
    · -- X0 part
      let cX : ℤ × ℤ → ℂ := fun pq => ((1 / (N : ℝ) : ℝ) : ℂ) * ((pq.1 + pq.2 : ℤ) : ℂ)
      have hEX'' : (NormedSpace.exp ((1 / (N : ℝ)) • X0) - 1).map Complex.ofReal =
          ∑ pq ∈ S, (Complex.exp (cX pq) - 1) • P pq := by
        have h1 : (NormedSpace.exp ((1 / (N : ℝ)) • X0)).map Complex.ofReal =
            ∑ pq ∈ S, Complex.exp (cX pq) • P pq := by
          have h2 := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
            (hX0_exp (1 / (N : ℝ)))
          rw [expGL_val, hexpand] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun pq _ => ?_
          congr 1
          have hconj : starRingEnd ℂ (Complex.exp ((1 / (N : ℝ) : ℝ) : ℂ)) =
              Complex.exp ((1 / (N : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.exp_conj, Complex.conj_ofReal]
          simp only [Units.val_mk0, hconj, ← Complex.exp_int_mul, ← Complex.exp_add, cX]
          congr 1
          push_cast
          ring
        rw [map_ofReal_sub, h1, map_ofReal_one, ← hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [sub_smul, one_smul]
      rw [hEX'', logSeries_idempotent hidem horth hsum cX]
      · simp [hX0_map, cX, Finset.smul_sum, smul_smul]
      · intro pq _ _
        have him : (cX pq).im = 0 := by
          simp [cX]
        rw [him]
        exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
      · rw [← hEX'', norm_matrix_map_ofReal]
        exact lt_trans (hX''_lt (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩) (by norm_num)
    · -- J0 part
      let cJ : ℤ × ℤ → ℂ := fun pq => ((1 / (N : ℝ) : ℝ) : ℂ) * (Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ))
      have hEJ'' : (NormedSpace.exp ((1 / (N : ℝ)) • J0) - 1).map Complex.ofReal =
          ∑ pq ∈ S, (Complex.exp (cJ pq) - 1) • P pq := by
        have h1 : (NormedSpace.exp ((1 / (N : ℝ)) • J0)).map Complex.ofReal =
            ∑ pq ∈ S, Complex.exp (cJ pq) • P pq := by
          have h2 := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
            (hJ0_exp (1 / (N : ℝ)))
          rw [expGL_val, hexpand] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun pq _ => ?_
          congr 1
          have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (1 / (N : ℝ) : ℝ))) =
              Complex.exp (-(Complex.I * (1 / (N : ℝ) : ℝ))) := by
            rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
          simp only [Units.val_mk0, hconj, ← Complex.exp_int_mul, ← Complex.exp_add, cJ]
          congr 1
          push_cast
          ring
        rw [map_ofReal_sub, h1, map_ofReal_one, ← hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [sub_smul, one_smul]
      have hIm_bound : ∀ pq ∈ S, P pq ≠ 0 → -(Real.pi) < (cJ pq).im ∧ (cJ pq).im ≤ Real.pi := by
        intro pq hpq hP0
        have him : (cJ pq).im = ((pq.1 - pq.2 : ℤ) : ℝ) / (N : ℝ) := by
          simp [cJ]
          field_simp [hN_pos.ne']
        rw [him]
        -- Show |m / N| < π / 2 by testing s = (π/2) / |m| if |m / N| ≥ π/2
        set m : ℤ := pq.1 - pq.2
        suffices h : |(m : ℝ) / (N : ℝ)| < Real.pi / 2 by
          rw [abs_lt] at h
          constructor <;> linarith [Real.pi_pos]
        by_contra hge
        push Not at hge
        have hm_abs_pos : (0 : ℝ) < |(m : ℝ)| := by
          rw [abs_div, abs_of_pos hN_pos] at hge
          have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
          have := lt_of_lt_of_le hpi hge
          exact (div_pos_iff_of_pos_right hN_pos).mp this
        let s : ℝ := (Real.pi / 2) / |(m : ℝ)|
        have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)) := by
          constructor
          · exact div_nonneg (le_of_lt (half_pos Real.pi_pos)) (le_of_lt hm_abs_pos)
          · rw [div_le_div_iff₀ hm_abs_pos hN_pos, one_mul]
            rw [abs_div, abs_of_pos hN_pos, le_div_iff₀ hN_pos] at hge
            exact hge
        have hnorm_s : ‖(NormedSpace.exp (s • J0) - 1).map Complex.ofReal‖ < 1 / 2 := by
          rw [norm_matrix_map_ofReal]
          exact hJ''_lt s hs_mem
        have hEs : (NormedSpace.exp (s • J0) - 1).map Complex.ofReal * P pq =
            (Complex.exp (Complex.I * ((m : ℝ) * s)) - 1) • P pq := by
          have h1 : (NormedSpace.exp (s • J0)).map Complex.ofReal =
              ∑ rs ∈ S, Complex.exp (Complex.I * (((rs.1 - rs.2 : ℤ) : ℝ) * s)) • P rs := by
            have h2 := congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal)
              (hJ0_exp s)
            rw [expGL_val, hexpand] at h2
            rw [h2]
            refine Finset.sum_congr rfl fun rs _ => ?_
            congr 1
            have hconj : starRingEnd ℂ (Complex.exp (Complex.I * s)) =
                Complex.exp (-(Complex.I * s)) := by
              rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
            simp only [Units.val_mk0, hconj, ← Complex.exp_int_mul, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [map_ofReal_sub, h1, map_ofReal_one, ← hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
          rw [Finset.sum_eq_single pq]
          · rw [sub_mul, Matrix.smul_mul, hidem pq hpq, sub_smul, one_smul]
          · intro rs hrs hne
            rw [sub_mul, Matrix.smul_mul, horth rs hrs pq hpq hne, smul_zero, sub_self]
          · intro hnot; exact absurd hpq hnot
        have hnorm_le : ‖Complex.exp (Complex.I * ((m : ℝ) * s)) - 1‖ * ‖P pq‖ ≤
            ‖(NormedSpace.exp (s • J0) - 1).map Complex.ofReal‖ * ‖P pq‖ := by
          rw [← norm_smul, ← hEs]
          exact norm_mul_le _ _
        have hPpos : 0 < ‖P pq‖ := norm_pos_iff.mpr hP0
        have hlt : ‖Complex.exp (Complex.I * ((m : ℝ) * s)) - 1‖ < 1 / 2 :=
          lt_of_le_of_lt (le_of_mul_le_mul_right hnorm_le hPpos) hnorm_s
        -- Compute ‖exp(I * (m * s)) - 1‖ = √2 ≥ 1
        have hms : (m : ℝ) * s = Real.pi / 2 ∨ (m : ℝ) * s = -(Real.pi / 2) := by
          rcases le_or_gt (0 : ℝ) (m : ℝ) with hm0 | hm0
          · left
            have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_ne hm0 (by
              intro h0; rw [← h0, abs_zero] at hm_abs_pos; exact lt_irrefl _ hm_abs_pos)
            simp [s, abs_of_pos hm_pos, mul_div_cancel₀ _ hm_pos.ne']
          · right
            simp [s, abs_of_neg hm0, div_neg, mul_neg, mul_div_cancel₀ _ hm0.ne]
        have hge1 : (1 : ℝ) ≤ ‖Complex.exp (Complex.I * (((m : ℝ) : ℂ) * (s : ℂ))) - 1‖ := by
          rw [← Complex.ofReal_mul]
          rcases hms with h1 | h1
          · rw [h1]
            have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
              rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
            rw [hexp]
            have hre : (1 : ℝ) ≤ |(Complex.I - 1).re| := by simp
            exact le_trans hre (Complex.abs_re_le_norm _)
          · rw [h1]
            have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
              have : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(Real.pi / 2 * Complex.I) := by push_cast; ring
              rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
            rw [hexp]
            have hre : (1 : ℝ) ≤ |(-Complex.I - 1).re| := by simp
            exact le_trans hre (Complex.abs_re_le_norm _)
        linarith
      rw [hEJ'', logSeries_idempotent hidem horth hsum cJ hIm_bound]
      · simp [hJ0_map, cJ, Finset.smul_sum, smul_smul]
      · rw [← hEJ'', norm_matrix_map_ofReal]
        exact lt_trans (hJ''_lt (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩) (by norm_num)
  -- Apply hlog_eq to both ρ and ρ'
  have hlog_rho := hlog_eq ρ hρ X J hX_exp hJ_exp
    (fun s hs => lt_trans (hX_bound s hs) (by norm_num))
    (fun s hs => lt_trans (hJ_bound s hs) (by norm_num))
  intro f' ⟨hf'X, hf'J⟩ ρ' hρ' hf' X' J' hX'_exp hJ'_exp
  have hX'_diff : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)),
      ‖NormedSpace.exp (s • X') - NormedSpace.exp (s • X)‖ < δ := by
    intro s hs
    have h1 : (f' - f) (γX s) ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℝ) δ :=
      hf'X (Set.mem_image_of_mem γX hs)
    simpa [γX, Metric.mem_ball, dist_zero_right, hf', hf, ← hX'_exp s, ← hX_exp s] using h1
  have hJ'_diff : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)),
      ‖NormedSpace.exp (s • J') - NormedSpace.exp (s • J)‖ < δ := by
    intro s hs
    have h1 : (f' - f) (γJ s) ∈ Metric.ball (0 : Matrix (Fin n) (Fin n) ℝ) δ :=
      hf'J (Set.mem_image_of_mem γJ hs)
    simpa [γJ, Metric.mem_ball, dist_zero_right, hf', hf, ← hJ'_exp s, ← hJ_exp s] using h1
  have hX'_lt : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • X') - 1‖ < 1 / 2 := by
    intro s hs
    calc
      ‖NormedSpace.exp (s • X') - 1‖
          = ‖(NormedSpace.exp (s • X') - NormedSpace.exp (s • X)) + (NormedSpace.exp (s • X) - 1)‖ := by
        congr 1; abel
      _ ≤ ‖NormedSpace.exp (s • X') - NormedSpace.exp (s • X)‖ + ‖NormedSpace.exp (s • X) - 1‖ :=
        norm_add_le _ _
      _ < δ + 1 / 4 := add_lt_add (hX'_diff s hs) (hX_bound s hs)
      _ ≤ 1 / 4 + 1 / 4 := by linarith [min_le_left (1 / 4 : ℝ) (min δX δJ)]
      _ = 1 / 2 := by norm_num
  have hJ'_lt : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ)), ‖NormedSpace.exp (s • J') - 1‖ < 1 / 2 := by
    intro s hs
    calc
      ‖NormedSpace.exp (s • J') - 1‖
          = ‖(NormedSpace.exp (s • J') - NormedSpace.exp (s • J)) + (NormedSpace.exp (s • J) - 1)‖ := by
        congr 1; abel
      _ ≤ ‖NormedSpace.exp (s • J') - NormedSpace.exp (s • J)‖ + ‖NormedSpace.exp (s • J) - 1‖ :=
        norm_add_le _ _
      _ < δ + 1 / 4 := add_lt_add (hJ'_diff s hs) (hJ_bound s hs)
      _ ≤ 1 / 4 + 1 / 4 := by linarith [min_le_left (1 / 4 : ℝ) (min δX δJ)]
      _ = 1 / 2 := by norm_num
  have hlog_rho' := hlog_eq ρ' hρ' X' J' hX'_exp hJ'_exp hX'_lt hJ'_lt
  constructor
  · have hd : dist ((NormedSpace.exp ((1 / (N : ℝ)) • X') - 1).map Complex.ofReal) EX < δX := by
      rw [dist_eq_norm, ← map_ofReal_sub, norm_matrix_map_ofReal]
      have hsub : (NormedSpace.exp ((1 / (N : ℝ)) • X') - 1) - (NormedSpace.exp ((1 / (N : ℝ)) • X) - 1) =
          NormedSpace.exp ((1 / (N : ℝ)) • X') - NormedSpace.exp ((1 / (N : ℝ)) • X) := by abel
      rw [hsub]
      exact lt_of_lt_of_le (hX'_diff (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩)
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 := hδX hd
    rw [hlog_rho'.1, hlog_rho.1, dist_eq_norm, ← smul_sub, norm_smul, ← map_ofReal_sub,
      norm_matrix_map_ofReal] at h1
    have hnormN : ‖(1 / ((N : ℝ) : ℂ))‖ = 1 / (N : ℝ) := by
      simp
    rw [hnormN, one_div_mul_eq_div, div_lt_div_iff_of_pos_right hN_pos] at h1
    exact h1
  · have hd : dist ((NormedSpace.exp ((1 / (N : ℝ)) • J') - 1).map Complex.ofReal) EJ < δJ := by
      rw [dist_eq_norm, ← map_ofReal_sub, norm_matrix_map_ofReal]
      have hsub : (NormedSpace.exp ((1 / (N : ℝ)) • J') - 1) - (NormedSpace.exp ((1 / (N : ℝ)) • J) - 1) =
          NormedSpace.exp ((1 / (N : ℝ)) • J') - NormedSpace.exp ((1 / (N : ℝ)) • J) := by abel
      rw [hsub]
      exact lt_of_lt_of_le (hJ'_diff (1 / (N : ℝ)) ⟨by positivity, le_rfl⟩)
        (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 := hδJ hd
    rw [hlog_rho'.2, hlog_rho.2, dist_eq_norm, ← smul_sub, norm_smul, ← map_ofReal_sub,
      norm_matrix_map_ofReal] at h1
    have hnormN : ‖(1 / ((N : ℝ) : ℂ))‖ = 1 / (N : ℝ) := by
      simp
    rw [hnormN, one_div_mul_eq_div, div_lt_div_iff_of_pos_right hN_pos] at h1
    exact h1

end LogSeriesAndContinuity

section SemisimpleOrbit

variable {n : ℕ}

/-- If `A ∈ lieAlg hG` is semisimple (diagonalizable over `ℂ` via mutually orthogonal idempotents),
then any `A' ∈ lieAlg hG` close to `A` can be conjugated by `exp(-Y)` (with small `Y ∈ lieAlg hG`)
to `A + Z` where `Z ∈ lieAlg hG` is small and commutes with `A`. -/
lemma exists_conj_add_comm_of_close
    {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ)))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ lieAlg hG)
    {S : Finset (ℤ × ℤ)} {P : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hidem : ∀ pq ∈ S, P pq * P pq = P pq)
    (horth : ∀ pq ∈ S, ∀ rs ∈ S, pq ≠ rs → P pq * P rs = 0)
    (hsum : ∑ pq ∈ S, P pq = 1)
    (c : ℤ × ℤ → ℂ)
    (hAc : A.map Complex.ofReal = ∑ pq ∈ S, c pq • P pq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ A' ∈ lieAlg hG, ‖A' - A‖ < δ →
        ∃ Y ∈ lieAlg hG, ∃ Z ∈ lieAlg hG,
          ‖Y‖ < ε ∧ ‖Z‖ < ε ∧ Commute A Z ∧
          NormedSpace.exp (-Y) * A' * NormedSpace.exp Y = A + Z := by
  let 𝔤 := lieAlg hG
  let adA : 𝔤 →ₗ[ℝ] 𝔤 :=
    { toFun := fun M => ⟨A * M.1 - M.1 * A, bracket_mem_lieAlg hG hA M.2⟩
      map_add' := fun M N => by ext i j; simp [mul_add, add_mul]; ring
      map_smul' := fun r M => by ext i j; simp [smul_sub] }
  -- Prove ker(adA) ⊓ range(adA) = ⊥
  have hdisj : LinearMap.ker adA ⊓ LinearMap.range adA = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨M, hM⟩ ⟨hker, ⟨⟨N, hN⟩, hrange⟩⟩
    rw [Submodule.mem_bot]
    ext i j
    have hMcomm : A * M - M * A = 0 := congrArg Subtype.val hker
    have hMeq : A * N - N * A = M := congrArg Subtype.val hrange
    apply Complex.ofReal_injective
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, Complex.ofReal_zero]
    let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
    let Mc : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal
    let Nc : Matrix (Fin n) (Fin n) ℂ := N.map Complex.ofReal
    have hMc_comm : Ac * Mc - Mc * Ac = 0 := by
      have h1 := congrArg (Matrix.map · Complex.ofReal) hMcomm
      simpa [Ac, Mc, map_ofReal_sub, map_ofReal_mul] using h1
    have hMc_eq : Ac * Nc - Nc * Ac = Mc := by
      have h1 := congrArg (Matrix.map · Complex.ofReal) hMeq
      simpa [Ac, Mc, Nc, map_ofReal_sub, map_ofReal_mul] using h1
    have hP_zero : ∀ pq ∈ S, ∀ rs ∈ S, P pq * Mc * P rs = 0 := by
      intro pq hpq rs hrs
      have hP_Ac : ∀ ab ∈ S, P ab * Ac = c ab • P ab := by
        intro ab hab
        rw [show Ac = ∑ xy ∈ S, c xy • P xy from hAc, Finset.mul_sum, Finset.sum_eq_single ab]
        · rw [Matrix.mul_smul, hidem ab hab]
        · intro xy hxy hne; rw [Matrix.mul_smul, horth ab hab xy hxy hne.symm, smul_zero]
        · intro hnot; exact absurd hab hnot
      have hAc_P : ∀ ab ∈ S, Ac * P ab = c ab • P ab := by
        intro ab hab
        rw [show Ac = ∑ xy ∈ S, c xy • P xy from hAc, Finset.sum_mul, Finset.sum_eq_single ab]
        · rw [Matrix.smul_mul, hidem ab hab]
        · intro xy hxy hne; rw [Matrix.smul_mul, horth xy hxy ab hab hne, smul_zero]
        · intro hnot; exact absurd hab hnot
      by_cases hceq : c pq = c rs
      · calc
          P pq * Mc * P rs = P pq * (Ac * Nc - Nc * Ac) * P rs := by rw [hMc_eq]
          _ = (P pq * Ac) * Nc * P rs - P pq * Nc * (Ac * P rs) := by
            simp [mul_sub, sub_mul, Matrix.mul_assoc]
          _ = (c pq • P pq) * Nc * P rs - P pq * Nc * (c rs • P rs) := by
            rw [hP_Ac pq hpq, hAc_P rs hrs]
          _ = c pq • (P pq * Nc * P rs) - c rs • (P pq * Nc * P rs) := by
            simp
          _ = 0 := by rw [hceq, sub_self]
      · have h0 : (c pq - c rs) • (P pq * Mc * P rs) = 0 := by
          calc
            (c pq - c rs) • (P pq * Mc * P rs)
                = (c pq • P pq) * Mc * P rs - P pq * Mc * (c rs • P rs) := by
              simp [sub_smul]
            _ = (P pq * Ac) * Mc * P rs - P pq * Mc * (Ac * P rs) := by
              rw [hP_Ac pq hpq, hAc_P rs hrs]
            _ = P pq * (Ac * Mc - Mc * Ac) * P rs := by
              simp [mul_sub, sub_mul, Matrix.mul_assoc]
            _ = 0 := by rw [hMc_comm, Matrix.mul_zero, Matrix.zero_mul]
        exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hceq)
    have hMc0 : Mc = 0 := by
      calc
        Mc = 1 * Mc * 1 := by simp
        _ = (∑ pq ∈ S, P pq) * Mc * (∑ rs ∈ S, P rs) := by rw [hsum]
        _ = ∑ pq ∈ S, ∑ rs ∈ S, P pq * Mc * P rs := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = 0 := by
          refine Finset.sum_eq_zero fun pq hpq => Finset.sum_eq_zero fun rs hrs => hP_zero pq hpq rs hrs
    exact congrArg (fun M => M i j) hMc0
  -- Define the linear map L : range(adA) × ker(adA) →ₗ[ℝ] 𝔤 by (Y, Z) ↦ -adA Y + Z
  let L : (LinearMap.range adA × LinearMap.ker adA) →ₗ[ℝ] 𝔤 :=
    { toFun := fun p => -adA p.1.1 + p.2.1
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun r p => by simp [map_smul, smul_add] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩ h0
    have hZeq : Z = adA Y := by
      have : -adA Y + Z = 0 := h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using this)
    have hZ_mem : Z ∈ LinearMap.ker adA ⊓ LinearMap.range adA := ⟨hZ, ⟨Y, hZeq.symm⟩⟩
    rw [hdisj, Submodule.mem_bot] at hZ_mem
    have hadY : adA Y = 0 := by rw [← hZeq, hZ_mem]
    have hY_mem : Y ∈ LinearMap.ker adA ⊓ LinearMap.range adA := ⟨hadY, hY⟩
    rw [hdisj, Submodule.mem_bot] at hY_mem
    ext <;> simp [hY_mem, hZ_mem]
  have hsup : LinearMap.ker adA ⊔ LinearMap.range adA = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker adA) (LinearMap.range adA)
    rw [hdisj, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker adA
    omega
  have hL_surj : Function.Surjective L := by
    intro v
    have hv : v ∈ LinearMap.ker adA ⊔ LinearMap.range adA := by rw [hsup]; trivial
    obtain ⟨z, hz, w, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    have hu : u ∈ LinearMap.ker adA ⊔ LinearMap.range adA := by rw [hsup]; trivial
    obtain ⟨uk, huk, ur, hur, rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨(⟨-ur, (LinearMap.range adA).neg_mem hur⟩, ⟨z, hz⟩), ?_⟩
    have huk0 : adA uk = 0 := huk
    simp [L, map_neg, map_add, huk0, add_comm]
  let eL_lin : (LinearMap.range adA × LinearMap.ker adA) ≃ₗ[ℝ] 𝔤 :=
    LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  obtain ⟨𝔤', hcompl⟩ := Submodule.exists_isCompl 𝔤
  let proj : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] 𝔤 := Submodule.projectionOnto 𝔤 𝔤' hcompl
  let f₁ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (𝔤.subtype.comp (LinearMap.range adA).subtype).comp
      ((LinearMap.fst ℝ _ _).comp (eL_lin.symm.toLinearMap.comp proj))
  let f₂ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (𝔤.subtype.comp (LinearMap.ker adA).subtype).comp
      ((LinearMap.snd ℝ _ _).comp (eL_lin.symm.toLinearMap.comp proj))
  let fW : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.id - 𝔤.subtype.comp proj
  let f₁L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := f₁.toContinuousLinearMap
  let f₂L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := f₂.toContinuousLinearMap
  let fWL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ := fW.toContinuousLinearMap
  let Ψ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun M => NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M)) + fWL M
  have hΨ_deriv : HasStrictFDerivAt Ψ
      (ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) 0 := by
    have hexp0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ)
    have h1 : HasStrictFDerivAt (fun M => NormedSpace.exp (f₁L M)) f₁L 0 := by
      have h0 : f₁L 0 = 0 := map_zero f₁L
      simpa using (h0 ▸ hexp0).comp (0 : Matrix (Fin n) (Fin n) ℝ) f₁L.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun M => A + f₂L M) f₂L 0 :=
      f₂L.hasStrictFDerivAt.const_add A
    have h3 : HasStrictFDerivAt (fun M => NormedSpace.exp (-(f₁L M))) (-f₁L) 0 := by
      have h0 : (-f₁L) 0 = 0 := by simp
      simpa using (h0 ▸ hexp0).comp (0 : Matrix (Fin n) (Fin n) ℝ) f₁L.hasStrictFDerivAt.neg
    have h123 := ((h1.mul' h2).mul' h3).add fWL.hasStrictFDerivAt
    refine h123.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro M
    have heL_id : -(A * f₁ M - f₁ M * A) + f₂ M = (proj M).1 :=
      congrArg Subtype.val (eL_lin.apply_symm_apply (proj M))
    have h01 : f₁L 0 = 0 := map_zero f₁L
    have h02 : f₂L 0 = 0 := map_zero f₂L
    have h03 : NormedSpace.exp (f₁L 0) = 1 := by rw [h01, NormedSpace.exp_zero]
    have h04 : NormedSpace.exp (-f₁L 0) = 1 := by rw [h01, neg_zero, NormedSpace.exp_zero]
    have h05 : ((fun M => NormedSpace.exp (f₁L M)) * fun M => A + f₂L M) 0 = A := by
      change NormedSpace.exp (f₁L 0) * (A + f₂L 0) = A
      rw [h03, h02, add_zero, one_mul]
    rw [h05, h04, h03, h02, add_zero]
    change A * (-(f₁ M)) + (1 * f₂ M + f₁ M * A) * 1 + (M - (proj M).1) = M
    rw [one_mul, mul_one, mul_neg]
    have h4 : -(A * f₁ M) + (f₂ M + f₁ M * A) = (proj M).1 := by
      rw [← heL_id]; abel
    rw [h4, add_sub_cancel]
  let hΨ := hΨ_deriv.toOpenPartialHomeomorph Ψ
  have hΨ0 : Ψ 0 = A := by
    simp [Ψ, map_zero, NormedSpace.exp_zero]
  have htarget_mem : A ∈ hΨ.target := by
    rw [← hΨ0]
    exact hΨ.map_source hΨ_deriv.mem_toOpenPartialHomeomorph_source
  have hsymm_0 : hΨ.symm A = 0 := by
    rw [← hΨ0]
    exact hΨ.left_inv hΨ_deriv.mem_toOpenPartialHomeomorph_source
  have hsymm_cont : ContinuousAt hΨ.symm A := hΨ.symm.continuousAt htarget_mem
  have hf₁_cont : ContinuousAt (fun M => f₁L (hΨ.symm M)) A :=
    f₁L.continuous.continuousAt.comp hsymm_cont
  have hf₂_cont : ContinuousAt (fun M => f₂L (hΨ.symm M)) A :=
    f₂L.continuous.continuousAt.comp hsymm_cont
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.isOpen_iff.mp hΨ.open_target A htarget_mem
  obtain ⟨δ₂, hδ₂, hball_1⟩ := Metric.continuousAt_iff.mp hf₁_cont ε hε
  obtain ⟨δ₃, hδ₃, hball_2⟩ := Metric.continuousAt_iff.mp hf₂_cont ε hε
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun A' hA' hdist => ?_⟩
  have hdist' : dist A' A < min δ₁ (min δ₂ δ₃) := by simpa [dist_eq_norm] using hdist
  have hmem_t : A' ∈ hΨ.target := hball_t (lt_of_lt_of_le hdist' (min_le_left _ _))
  let M := hΨ.symm A'
  have hY_norm : ‖f₁L M‖ < ε := by
    have := hball_1 (lt_of_lt_of_le hdist' (le_trans (min_le_right _ _) (min_le_left _ _)))
    simpa [M, hsymm_0, map_zero, dist_zero_right] using this
  have hZ_norm : ‖f₂L M‖ < ε := by
    have := hball_2 (lt_of_lt_of_le hdist' (le_trans (min_le_right _ _) (min_le_right _ _)))
    simpa [M, hsymm_0, map_zero, dist_zero_right] using this
  have hY_mem : f₁L M ∈ 𝔤 := (eL_lin.symm (proj M)).1.1.2
  have hZ_mem : f₂L M ∈ 𝔤 := (eL_lin.symm (proj M)).2.1.2
  have hcomm : Commute A (f₂L M) := by
    have hker : adA (eL_lin.symm (proj M)).2.1 = 0 := (eL_lin.symm (proj M)).2.2
    exact sub_eq_zero.mp (congrArg Subtype.val hker)
  have hright : Ψ M = A' := hΨ.right_inv hmem_t
  -- Show fWL M = 0 since both A' and the conjugate term lie in 𝔤, while fWL M ∈ 𝔤'
  have hconj_mem : NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M)) ∈ 𝔤 := by
    have h1 : NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M)) =
        (expGL (f₁L M) : Matrix (Fin n) (Fin n) ℝ) * (A + f₂L M) *
          (((expGL (f₁L M))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      simp [← expGL_neg]
    rw [h1]
    exact conj_mem_lieAlg hG (by simpa using hY_mem 1) (𝔤.add_mem hA hZ_mem)
  have hfW_in_g : fWL M ∈ 𝔤 := by
    have heq : fWL M = A' - NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M)) := by
      rw [← hright]; simp [Ψ]
    rw [heq]
    exact 𝔤.sub_mem hA' hconj_mem
  have hfW_in_g' : fWL M ∈ 𝔤' := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hcompl]
    change proj (M - (proj M).1) = 0
    rw [map_sub, Submodule.projectionOnto_apply_left hcompl (proj M), sub_self]
  have hfW_zero : fWL M = 0 := by
    have hbot : fWL M ∈ 𝔤 ⊓ 𝔤' := ⟨hfW_in_g, hfW_in_g'⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  have hconj : NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M)) = A' := by
    simpa [Ψ, hfW_zero] using hright
  refine ⟨f₁L M, hY_mem, f₂L M, hZ_mem, hY_norm, hZ_norm, hcomm, ?_⟩
  have hmul1 : NormedSpace.exp (-(f₁L M)) * NormedSpace.exp (f₁L M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl (f₁L M))), neg_add_cancel,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp (-(f₁L M)) * A' * NormedSpace.exp (f₁L M)
        = NormedSpace.exp (-(f₁L M)) *
            (NormedSpace.exp (f₁L M) * (A + f₂L M) * NormedSpace.exp (-(f₁L M))) *
            NormedSpace.exp (f₁L M) := by rw [← hconj]
    _ = (NormedSpace.exp (-(f₁L M)) * NormedSpace.exp (f₁L M)) * (A + f₂L M) *
          (NormedSpace.exp (-(f₁L M)) * NormedSpace.exp (f₁L M)) := by
        simp [Matrix.mul_assoc]
    _ = A + f₂L M := by rw [hmul1, Matrix.one_mul, Matrix.mul_one]

/-- Polynomial evaluation on a linear combination of mutually orthogonal idempotents summing to `1`. -/
lemma aeval_idempotent_sum {M : Finset ℤ} {E : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hidem : ∀ m ∈ M, E m * E m = E m)
    (horth : ∀ m ∈ M, ∀ l ∈ M, m ≠ l → E m * E l = 0)
    (hsum : ∑ m ∈ M, E m = 1)
    (p : Polynomial ℂ) :
    Polynomial.aeval (∑ m ∈ M, (m : ℂ) • E m) p = ∑ m ∈ M, p.eval (m : ℂ) • E m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [idempotent_sum_pow hidem horth hsum (fun m => (m : ℂ)) k, Matrix.smul_mul, Matrix.one_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]

/-- If `X` and `X + Z` commute, both have integer-weighted orthogonal idempotent decompositions,
and `‖Z‖ < 1`, then `Z = 0`. -/
lemma eq_zero_of_commute_int_idempotents
    {X Z : Matrix (Fin n) (Fin n) ℝ} (hcomm : Commute X Z) (hZ_lt : ‖Z‖ < 1)
    {S S' : Finset (ℤ × ℤ)}
    {P Q : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hP_idem : ∀ pq ∈ S, P pq * P pq = P pq)
    (hP_orth : ∀ pq ∈ S, ∀ rs ∈ S, pq ≠ rs → P pq * P rs = 0)
    (hP_sum : ∑ pq ∈ S, P pq = 1)
    (hX_eq : X.map Complex.ofReal = ∑ pq ∈ S, ((pq.1 + pq.2 : ℤ) : ℂ) • P pq)
    (hQ_idem : ∀ pq ∈ S', Q pq * Q pq = Q pq)
    (hQ_orth : ∀ pq ∈ S', ∀ rs ∈ S', pq ≠ rs → Q pq * Q rs = 0)
    (hQ_sum : ∑ pq ∈ S', Q pq = 1)
    (hXZ_eq : (X + Z).map Complex.ofReal = ∑ pq ∈ S', ((pq.1 + pq.2 : ℤ) : ℂ) • Q pq) :
    Z = 0 := by
  -- Group idempotents by m = pq.1 + pq.2
  let M : Finset ℤ := S.image (fun pq => pq.1 + pq.2)
  let E : ℤ → Matrix (Fin n) (Fin n) ℂ := fun m => ∑ pq ∈ S.filter (fun pq => pq.1 + pq.2 = m), P pq
  let M' : Finset ℤ := S'.image (fun pq => pq.1 + pq.2)
  let F : ℤ → Matrix (Fin n) (Fin n) ℂ := fun l => ∑ pq ∈ S'.filter (fun pq => pq.1 + pq.2 = l), Q pq
  have hE_idem : ∀ m ∈ M, E m * E m = E m := by
    intro m _
    simp only [E, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single pq]
    · exact hP_idem pq (Finset.mem_filter.mp hpq).1
    · intro rs hrs hne
      exact hP_orth pq (Finset.mem_filter.mp hpq).1 rs (Finset.mem_filter.mp hrs).1 hne.symm
    · intro hnot; exact absurd hpq hnot
  have hE_orth : ∀ m ∈ M, ∀ l ∈ M, m ≠ l → E m * E l = 0 := by
    intro m _ l _ hml
    simp only [E, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun rs hrs => Finset.sum_eq_zero fun pq hpq => ?_
    have hne : pq ≠ rs := by
      intro heq; subst heq
      exact hml ((Finset.mem_filter.mp hpq).2.symm.trans (Finset.mem_filter.mp hrs).2)
    exact hP_orth pq (Finset.mem_filter.mp hpq).1 rs (Finset.mem_filter.mp hrs).1 hne
  have hE_sum : ∑ m ∈ M, E m = 1 := by
    rw [← hP_sum]
    exact (Finset.sum_fiberwise_of_maps_to (fun pq hpq => Finset.mem_image_of_mem _ hpq) P)
  have hX_E : X.map Complex.ofReal = ∑ m ∈ M, (m : ℂ) • E m := by
    rw [hX_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq => pq.1 + pq.2)
      (fun pq hpq => Finset.mem_image_of_mem _ hpq)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [E, Finset.smul_sum]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [(Finset.mem_filter.mp hpq).2]
  have hF_idem : ∀ l ∈ M', F l * F l = F l := by
    intro l _
    simp only [F, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single pq]
    · exact hQ_idem pq (Finset.mem_filter.mp hpq).1
    · intro rs hrs hne
      exact hQ_orth pq (Finset.mem_filter.mp hpq).1 rs (Finset.mem_filter.mp hrs).1 hne.symm
    · intro hnot; exact absurd hpq hnot
  have hF_orth : ∀ m ∈ M', ∀ l ∈ M', m ≠ l → F m * F l = 0 := by
    intro m _ l _ hml
    simp only [F, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun rs hrs => Finset.sum_eq_zero fun pq hpq => ?_
    have hne : pq ≠ rs := by
      intro heq; subst heq
      exact hml ((Finset.mem_filter.mp hpq).2.symm.trans (Finset.mem_filter.mp hrs).2)
    exact hQ_orth pq (Finset.mem_filter.mp hpq).1 rs (Finset.mem_filter.mp hrs).1 hne
  have hF_sum : ∑ l ∈ M', F l = 1 := by
    rw [← hQ_sum]
    exact (Finset.sum_fiberwise_of_maps_to (fun pq hpq => Finset.mem_image_of_mem _ hpq) Q)
  have hXZ_F : (X + Z).map Complex.ofReal = ∑ l ∈ M', (l : ℂ) • F l := by
    rw [hXZ_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq => pq.1 + pq.2)
      (fun pq hpq => Finset.mem_image_of_mem _ hpq)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [F, Finset.smul_sum]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [(Finset.mem_filter.mp hpq).2]
  -- Lagrange interpolation: each E m is a polynomial in X_ℂ, each F l is a polynomial in (X+Z)_ℂ
  have hE_poly : ∀ m ∈ M, ∃ p : Polynomial ℂ, Polynomial.aeval (X.map Complex.ofReal) p = E m := by
    intro m hm
    let p : Polynomial ℂ :=
      ∏ k ∈ M.erase m, Polynomial.C (((m : ℂ) - (k : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (k : ℂ))
    refine ⟨p, ?_⟩
    rw [hX_E, aeval_idempotent_sum hE_idem hE_orth hE_sum p, Finset.sum_eq_single m]
    · have hp_m : p.eval (m : ℂ) = 1 := by
        simp only [p, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_one fun k hk => ?_
        have hne : (m : ℂ) - (k : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (Finset.ne_of_mem_erase hk).symm)
        exact inv_mul_cancel₀ hne
      rw [hp_m, one_smul]
    · intro r hr hrm
      have hp_r : p.eval (r : ℂ) = 0 := by
        simp only [p, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrm, hr⟩) (by simp)
      rw [hp_r, zero_smul]
    · intro hnot; exact absurd hm hnot
  -- Show X_ℂ commutes with (X + Z)_ℂ
  have hcomm_c : Commute (X.map Complex.ofReal) ((X + Z).map Complex.ofReal) := by
    show X.map Complex.ofReal * (X + Z).map Complex.ofReal =
      (X + Z).map Complex.ofReal * X.map Complex.ofReal
    rw [← map_ofReal_mul, ← map_ofReal_mul]
    congr 1
    rw [mul_add, add_mul, hcomm.eq]
  have hcomm_aeval : ∀ p : Polynomial ℂ,
      Polynomial.aeval (X.map Complex.ofReal) p * (X + Z).map Complex.ofReal =
        (X + Z).map Complex.ofReal * Polynomial.aeval (X.map Complex.ofReal) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, mul_add, hp, hq]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul]
      congr 1
      exact (hcomm_c.pow_left k).eq
  -- Therefore E m commutes with (X + Z)_ℂ, and in fact E m * F l = 0 for m ≠ l
  have hEF_zero : ∀ m ∈ M, ∀ l ∈ M', m ≠ l → E m * F l = 0 := by
    intro m hm l hl hml
    obtain ⟨p, hp⟩ := hE_poly m hm
    have hE_comm_XZ : E m * (X + Z).map Complex.ofReal = (X + Z).map Complex.ofReal * E m := by
      rw [← hp]
      exact hcomm_aeval p
    have hE_X : X.map Complex.ofReal * E m = (m : ℂ) • E m := by
      rw [hX_E, Finset.sum_mul, Finset.sum_eq_single m]
      · rw [Matrix.smul_mul, hE_idem m hm]
      · intro r hr hrm; rw [Matrix.smul_mul, hE_orth r hr m hm hrm, smul_zero]
      · intro hnot; exact absurd hm hnot
    have hF_XZ : (X + Z).map Complex.ofReal * F l = (l : ℂ) • F l := by
      rw [hXZ_F, Finset.sum_mul, Finset.sum_eq_single l]
      · rw [Matrix.smul_mul, hF_idem l hl]
      · intro r hr hrl; rw [Matrix.smul_mul, hF_orth r hr l hl hrl, smul_zero]
      · intro hnot; exact absurd hl hnot
    have hZ_mul : Z.map Complex.ofReal * (E m * F l) = ((l - m : ℤ) : ℂ) • (E m * F l) := by
      have hZc : Z.map Complex.ofReal = (X + Z).map Complex.ofReal - X.map Complex.ofReal := by
        rw [map_ofReal_add, add_sub_cancel_left]
      rw [hZc, sub_mul]
      calc
        (X + Z).map Complex.ofReal * (E m * F l) - X.map Complex.ofReal * (E m * F l)
            = ((X + Z).map Complex.ofReal * E m) * F l - (X.map Complex.ofReal * E m) * F l := by
          simp [Matrix.mul_assoc]
        _ = (E m * (X + Z).map Complex.ofReal) * F l - ((m : ℂ) • E m) * F l := by
          rw [← hE_comm_XZ, hE_X]
        _ = E m * ((X + Z).map Complex.ofReal * F l) - (m : ℂ) • (E m * F l) := by
          simp [Matrix.mul_assoc]
        _ = E m * ((l : ℂ) • F l) - (m : ℂ) • (E m * F l) := by rw [hF_XZ]
        _ = ((l : ℂ) - (m : ℂ)) • (E m * F l) := by
          rw [Matrix.mul_smul, sub_smul]
        _ = ((l - m : ℤ) : ℂ) • (E m * F l) := by push_cast; rfl
    by_contra hne0
    have hpos : 0 < ‖E m * F l‖ := norm_pos_iff.mpr hne0
    have hle : ‖((l - m : ℤ) : ℂ)‖ * ‖E m * F l‖ ≤ ‖Z.map Complex.ofReal‖ * ‖E m * F l‖ := by
      rw [← norm_smul, ← hZ_mul]
      exact norm_mul_le _ _
    have h1 : ‖((l - m : ℤ) : ℂ)‖ ≤ ‖Z‖ := by
      rw [norm_matrix_map_ofReal] at hle
      exact le_of_mul_le_mul_right hle hpos
    have h2 : (1 : ℝ) ≤ ‖((l - m : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have hneZ : l - m ≠ 0 := sub_ne_zero.mpr hml.symm
      exact_mod_cast Int.one_le_abs hneZ
    linarith
  -- Conclude Z_ℂ = 0, hence Z = 0
  have hZc0 : Z.map Complex.ofReal = 0 := by
    have hZc : Z.map Complex.ofReal = (X + Z).map Complex.ofReal - X.map Complex.ofReal := by
      rw [map_ofReal_add, add_sub_cancel_left]
    calc
      Z.map Complex.ofReal = Z.map Complex.ofReal * 1 * 1 := by simp
      _ = Z.map Complex.ofReal * (∑ m ∈ M, E m) * (∑ l ∈ M', F l) := by rw [hE_sum, hF_sum]
      _ = ∑ m ∈ M, ∑ l ∈ M', Z.map Complex.ofReal * (E m * F l) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by
        refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun l hl => ?_
        by_cases hml : m = l
        · subst hml
          obtain ⟨p, hp⟩ := hE_poly m hm
          have hE_comm_XZ : E m * (X + Z).map Complex.ofReal = (X + Z).map Complex.ofReal * E m := by
            rw [← hp]
            exact hcomm_aeval p
          have hE_X : X.map Complex.ofReal * E m = (m : ℂ) • E m := by
            rw [hX_E, Finset.sum_mul, Finset.sum_eq_single m]
            · rw [Matrix.smul_mul, hE_idem m hm]
            · intro r hr hrm; rw [Matrix.smul_mul, hE_orth r hr m hm hrm, smul_zero]
            · intro hnot; exact absurd hm hnot
          have hF_XZ : (X + Z).map Complex.ofReal * F m = (m : ℂ) • F m := by
            rw [hXZ_F, Finset.sum_mul, Finset.sum_eq_single m]
            · rw [Matrix.smul_mul, hF_idem m hl]
            · intro r hr hrl; rw [Matrix.smul_mul, hF_orth r hr m hl hrl, smul_zero]
            · intro hnot; exact absurd hl hnot
          rw [hZc, sub_mul]
          calc
            (X + Z).map Complex.ofReal * (E m * F m) - X.map Complex.ofReal * (E m * F m)
                = ((X + Z).map Complex.ofReal * E m) * F m - (X.map Complex.ofReal * E m) * F m := by
              simp [Matrix.mul_assoc]
            _ = (E m * (X + Z).map Complex.ofReal) * F m - ((m : ℂ) • E m) * F m := by
              rw [← hE_comm_XZ, hE_X]
            _ = E m * ((X + Z).map Complex.ofReal * F m) - (m : ℂ) • (E m * F m) := by
              simp [Matrix.mul_assoc]
            _ = E m * ((m : ℂ) • F m) - (m : ℂ) • (E m * F m) := by rw [hF_XZ]
            _ = 0 := by rw [Matrix.mul_smul, sub_self]
        · rw [hEF_zero m hm l hl hml, Matrix.mul_zero]
  ext i j
  apply Complex.ofReal_injective
  simpa using congrArg (fun M => M i j) hZc0

end SemisimpleOrbit

section MainTheorem

variable {n : ℕ}

/-- Every real algebraic subgroup of `GL (Fin n) ℝ` is closed in `GL (Fin n) ℝ`. -/
lemma isClosed_of_isRealAlgebraicSubgroup {G : Subgroup (GL (Fin n) ℝ)}
    (hG : IsRealAlgebraicSubgroup G) : IsClosed (G : Set (GL (Fin n) ℝ)) := by
  obtain ⟨P, hP⟩ := hG
  have heq : (G : Set (GL (Fin n) ℝ)) =
      ⋂ p ∈ P, (fun g : GL (Fin n) ℝ =>
        MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) p) ⁻¹' {0} := by
    ext g
    simp [hP g]
  rw [heq]
  refine isClosed_biInter fun p _ => isClosed_singleton.preimage ?_
  have hcont_eval : Continuous (fun v : Fin n × Fin n → ℝ => MvPolynomial.eval v p) :=
    MvPolynomial.continuous_eval p
  have hcont_mat : Continuous (fun g : GL (Fin n) ℝ =>
      fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) := by
    refine continuous_pi fun ij => ?_
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M ij.1 ij.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact (LinearMap.continuous_of_finiteDimensional L).comp Units.continuous_val
  exact hcont_eval.comp hcont_mat

/-- Conjugating an element of `homS G` by `g ∈ G` stays in `homS G`. -/
lemma conj_mem_homS {G : Subgroup (GL (Fin n) ℝ)} {f : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)}
    (hf : f ∈ homS G) {g : GL (Fin n) ℝ} (hg : g ∈ G) :
    ∃ f' : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ), f' ∈ homS G ∧ ⇑f' = conj g f := by
  obtain ⟨ρ, ⟨k, Q, hQ⟩, hρG, hfρ⟩ := hf
  let ρ' : ℂˣ →* GL (Fin n) ℝ :=
    { toFun := fun z => g * ρ z * g⁻¹
      map_one' := by simp
      map_mul' := fun z w => by simp [map_mul, mul_assoc] }
  let Q' : Fin n → Fin n → MvPolynomial (Fin 2) ℝ :=
    fun i j => ∑ b : Fin n, ∑ a : Fin n,
      MvPolynomial.C ((g : Matrix (Fin n) (Fin n) ℝ) i a *
        ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) b j) * Q a b
  have hρ'_alg : IsAlgebraicRep ρ' := by
    refine ⟨k, Q', fun z i j => ?_⟩
    simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Matrix.mul_apply, Q',
      map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hQ z a b]
    ring
  have hρ'_G : ∀ z, ρ' z ∈ G := fun z => G.mul_mem (G.mul_mem hg (hρG z)) (G.inv_mem hg)
  have hcont : Continuous (conj g f) := by
    unfold conj
    exact (continuous_const.mul f.continuous).mul continuous_const
  refine ⟨⟨conj g f, hcont⟩, ⟨ρ', hρ'_alg, hρ'_G, fun z => ?_⟩, rfl⟩
  simp [conj, ρ', hfρ z]

/-- Local rigidity: every `G⁺`-orbit in `homS G` is open in `homS G`. -/
lemma orbit_isOpen_in_homS {G : Subgroup (GL (Fin n) ℝ)} (hG : IsClosed (G : Set (GL (Fin n) ℝ)))
    {f : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)} (hf : f ∈ homS G) :
    ∃ U : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ), IsOpen U ∧ f ∈ U ∧
      ∀ f' ∈ U, f' ∈ homS G →
        ∃ g ∈ connectedComponent (1 : G), ⇑f' = conj (g : GL (Fin n) ℝ) f := by
  obtain ⟨ρ, hρ_alg, hρG, hfρ⟩ := hf
  obtain ⟨X, J, S, P, hexpand, hidem, horth, hsum, hX_map, hJ_map, hX_exp, hJ_exp, hJ_2pi, hcomm⟩ :=
    exists_real_generators hρ_alg
  have hX_lie : X ∈ lieAlg hG := fun t => by rw [hX_exp t]; exact hρG _
  have hJ_lie : J ∈ lieAlg hG := fun θ => by rw [hJ_exp θ]; exact hρG _
  -- Centralizer H = Z_G(ρ(S¹))
  let H : Subgroup (GL (Fin n) ℝ) :=
    { carrier := {g ∈ G | ∀ θ : ℝ, g * expGL (θ • J) = expGL (θ • J) * g}
      mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, fun θ => by
        rw [mul_assoc, hb.2 θ, ← mul_assoc, ha.2 θ, mul_assoc]⟩
      one_mem' := ⟨G.one_mem, fun _ => by simp⟩
      inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, fun θ => by
        have h1 := congrArg (fun x => a⁻¹ * x * a⁻¹) (ha.2 θ).symm
        simpa [mul_assoc] using h1⟩ }
  have hH_closed : IsClosed (H : Set (GL (Fin n) ℝ)) := by
    have heq : (H : Set (GL (Fin n) ℝ)) =
        (G : Set (GL (Fin n) ℝ)) ∩ ⋂ θ : ℝ, {g : GL (Fin n) ℝ | g * expGL (θ • J) = expGL (θ • J) * g} := by
      ext g; simp [H]
    rw [heq]
    refine hG.inter (isClosed_iInter fun θ => isClosed_eq ?_ ?_)
    · exact continuous_id.mul continuous_const
    · exact continuous_const.mul continuous_id
  have hX_H : X ∈ lieAlg hH_closed := by
    intro t
    refine ⟨hX_lie t, fun θ => ?_⟩
    have hcomm_tθ : Commute (t • X) (θ • J) := (hcomm.smul_left t).smul_right θ
    rw [← expGL_add_of_commute hcomm_tθ, add_comm, expGL_add_of_commute hcomm_tθ.symm]
  -- Step 2 tolerance: from exists_conj_add_comm_of_close for X in H with ε = 1
  obtain ⟨δ₂, hδ₂_pos, hstep2⟩ :=
    exists_conj_add_comm_of_close hH_closed hX_H hidem horth hsum
      (fun pq => ((pq.1 + pq.2 : ℤ) : ℂ)) hX_map (ε := 1) one_pos
  -- Choose ε_Y > 0 and ε_X > 0 so that ‖Y₁‖ < ε_Y and ‖X' - X‖ < ε_X imply
  -- ‖exp(-Y₁) * X' * exp(Y₁) - X‖ < δ₂
  have hconj_cont : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      NormedSpace.exp (-p.1) * p.2 * NormedSpace.exp p.1) :=
    ((NormedSpace.exp_continuous.comp continuous_neg).comp continuous_fst).mul continuous_snd
      |>.mul (NormedSpace.exp_continuous.comp continuous_fst)
  obtain ⟨r_conj, hr_conj_pos, hr_conj⟩ :=
    Metric.continuousAt_iff.mp (hconj_cont.continuousAt (x := (0, X))) δ₂ hδ₂_pos
  -- Step 1 injectivity radius of exp
  obtain ⟨r₀, hr₀_pos, hexp_inj⟩ := exp_injective_near_zero (n := n)
  let ε₁ : ℝ := min r_conj (r₀ / (2 * Real.pi))
  have hε₁_pos : 0 < ε₁ := lt_min hr_conj_pos (div_pos hr₀_pos (by positivity))
  -- Step 1 tolerance: from exists_conj_add_comm_of_close for J in G with ε = ε₁
  obtain ⟨δ₁, hδ₁_pos, hstep1⟩ :=
    exists_conj_add_comm_of_close hG hJ_lie hidem horth hsum
      (fun pq => Complex.I * ((pq.1 - pq.2 : ℤ) : ℂ)) hJ_map hε₁_pos
  -- Generator continuity tolerance
  let ε_gen : ℝ := min r_conj δ₁
  have hε_gen_pos : 0 < ε_gen := lt_min hr_conj_pos hδ₁_pos
  obtain ⟨U, hU_open, hfU, hU_close⟩ :=
    exists_nhds_generators_close hρ_alg hX_exp hJ_exp hfρ hε_gen_pos
  refine ⟨U, hU_open, hfU, fun f' hf'U hf'hom => ?_⟩
  obtain ⟨ρ', hρ'_alg, hρ'G, hf'ρ'⟩ := hf'hom
  obtain ⟨X', J', S', P', hexpand', hidem', horth', hsum', hX'_map, hJ'_map, hX'_exp, hJ'_exp,
    hJ'_2pi, hcomm'⟩ := exists_real_generators hρ'_alg
  have hX'_lie : X' ∈ lieAlg hG := fun t => by rw [hX'_exp t]; exact hρ'G _
  have hJ'_lie : J' ∈ lieAlg hG := fun θ => by rw [hJ'_exp θ]; exact hρ'G _
  have ⟨hX'_close, hJ'_close⟩ := hU_close f' hf'U ρ' hρ'_alg hf'ρ' X' J' hX'_exp hJ'_exp
  -- Apply Step 1 to J'
  obtain ⟨Y₁, hY₁_lie, Z₁, hZ₁_lie, hY₁_lt, hZ₁_lt, hZ₁_comm, hJ'_conj⟩ :=
    hstep1 J' hJ'_lie (lt_of_lt_of_le hJ'_close (min_le_right _ _))
  -- Kill Z₁ using exp(2π J) = 1 and exp(2π J') = 1
  have hZ₁_zero : Z₁ = 0 := by
    have h1 : expGL ((2 * Real.pi) • (J + Z₁)) = 1 := by
      have h2 : (2 * Real.pi) • (J + Z₁) =
          ((expGL (-Y₁) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            ((2 * Real.pi) • J') *
            (((expGL (-Y₁))⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hJ'_conj]
        simp [← expGL_neg]
      rw [h2, expGL_units_conj, hJ'_2pi, mul_one, mul_inv_cancel]
    have h2 : expGL ((2 * Real.pi) • (J + Z₁)) = expGL ((2 * Real.pi) • J) * expGL ((2 * Real.pi) • Z₁) := by
      rw [smul_add, expGL_add_of_commute ((hZ₁_comm.smul_left _).smul_right _)]
    rw [h2, hJ_2pi, one_mul] at h1
    have h3 : NormedSpace.exp ((2 * Real.pi) • Z₁) = NormedSpace.exp (0 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [NormedSpace.exp_zero]
      exact congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ)) h1
    have hnorm : ‖(2 * Real.pi) • Z₁‖ < r₀ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hlt : ‖Z₁‖ < r₀ / (2 * Real.pi) := lt_of_lt_of_le hZ₁_lt (min_le_right _ _)
      rwa [lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
    have h4 : (2 * Real.pi) • Z₁ = 0 :=
      hexp_inj _ _ hnorm (by simp [hr₀_pos]) h3
    exact (smul_eq_zero.mp h4).resolve_left (by positivity)
  rw [hZ₁_zero, add_zero] at hJ'_conj
  -- Now X₁ = exp(-Y₁) * X' * exp(Y₁) lies in lieAlg H and is within δ₂ of X
  let g₁ : GL (Fin n) ℝ := expGL Y₁
  have hg₁_mem : g₁ ∈ G := by simpa [g₁] using hY₁_lie 1
  let X₁ : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (-Y₁) * X' * NormedSpace.exp Y₁
  have hX₁_H : X₁ ∈ lieAlg hH_closed := by
    intro t
    have hX₁_exp : expGL (t • X₁) = g₁⁻¹ * expGL (t • X') * g₁ := by
      have h1 : t • X₁ = ((g₁⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (t • X') *
          (((g₁⁻¹)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        simp [X₁, g₁, ← expGL_neg]
      rw [h1, expGL_units_conj, inv_inv]
    refine ⟨by rw [hX₁_exp]; exact G.mul_mem (G.mul_mem (G.inv_mem hg₁_mem) (hX'_lie t)) hg₁_mem, ?_⟩
    intro θ
    have hJ_eq : expGL (θ • J) = g₁⁻¹ * expGL (θ • J') * g₁ := by
      have h1 : θ • J = ((g₁⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (θ • J') *
          (((g₁⁻¹)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hJ'_conj]
        simp [g₁, ← expGL_neg]
      rw [h1, expGL_units_conj, inv_inv]
    rw [hX₁_exp, hJ_eq]
    have hcomm_tθ' : expGL (t • X') * expGL (θ • J') = expGL (θ • J') * expGL (t • X') := by
      have hc := (hcomm'.smul_left t).smul_right θ
      rw [← expGL_add_of_commute hc, add_comm, expGL_add_of_commute hc.symm]
    calc
      g₁⁻¹ * expGL (t • X') * g₁ * (g₁⁻¹ * expGL (θ • J') * g₁)
          = g₁⁻¹ * (expGL (t • X') * expGL (θ • J')) * g₁ := by simp [mul_assoc]
      _ = g₁⁻¹ * (expGL (θ • J') * expGL (t • X')) * g₁ := by rw [hcomm_tθ']
      _ = g₁⁻¹ * expGL (θ • J') * g₁ * (g₁⁻¹ * expGL (t • X') * g₁) := by simp [mul_assoc]
  have hX₁_close : ‖X₁ - X‖ < δ₂ := by
    have hdist_pair : dist (Y₁, X') (0, X) < r_conj := by
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      exact max_lt (lt_of_lt_of_le hY₁_lt (min_le_left _ _)) (lt_of_lt_of_le hX'_close (min_le_left _ _))
    simpa [X₁, dist_eq_norm, NormedSpace.exp_zero] using hr_conj hdist_pair
  -- Apply Step 2 to X₁ in H
  obtain ⟨Y₂, hY₂_H, Z₂, hZ₂_H, _, hZ₂_lt, hZ₂_comm, hX₁_conj⟩ := hstep2 X₁ hX₁_H hX₁_close
  -- Kill Z₂ using integer-weighted orthogonal idempotents
  let g₂ : GL (Fin n) ℝ := expGL Y₂
  let g : GL (Fin n) ℝ := g₁ * g₂
  have hZ₂_zero : Z₂ = 0 := by
    let gc : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    let ginv_c : Matrix (Fin n) (Fin n) ℂ := ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal
    have hgginv : ginv_c * gc = 1 := by
      rw [← map_ofReal_mul]
      have : ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        exact_mod_cast Units.inv_mul g
      rw [this, map_ofReal_one]
    have hginvg : gc * ginv_c = 1 := by
      rw [← map_ofReal_mul]
      have : (g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
        exact_mod_cast Units.mul_inv g
      rw [this, map_ofReal_one]
    let Q : ℤ × ℤ → Matrix (Fin n) (Fin n) ℂ := fun pq => ginv_c * P' pq * gc
    have hQ_idem : ∀ pq ∈ S', Q pq * Q pq = Q pq := by
      intro pq hpq
      calc
        Q pq * Q pq = ginv_c * P' pq * (gc * ginv_c) * P' pq * gc := by simp [Q, Matrix.mul_assoc]
        _ = ginv_c * (P' pq * P' pq) * gc := by simp [hginvg, Matrix.mul_assoc]
        _ = Q pq := by rw [hidem' pq hpq]
    have hQ_orth : ∀ pq ∈ S', ∀ rs ∈ S', pq ≠ rs → Q pq * Q rs = 0 := by
      intro pq hpq rs hrs hne
      calc
        Q pq * Q rs = ginv_c * P' pq * (gc * ginv_c) * P' rs * gc := by simp [Q, Matrix.mul_assoc]
        _ = ginv_c * (P' pq * P' rs) * gc := by simp [hginvg, Matrix.mul_assoc]
        _ = 0 := by rw [horth' pq hpq rs hrs hne, Matrix.mul_zero, Matrix.zero_mul]
    have hQ_sum : ∑ pq ∈ S', Q pq = 1 := by
      simp only [Q, ← Finset.mul_sum, ← Finset.sum_mul, hsum', Matrix.mul_one, hgginv]
    have hXZ_eq : (X + Z₂).map Complex.ofReal = ∑ pq ∈ S', ((pq.1 + pq.2 : ℤ) : ℂ) • Q pq := by
      have h1 : X + Z₂ = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X' *
          (g : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hX₁_conj]
        simp [X₁, g, g₁, g₂, mul_inv_rev, ← expGL_neg, Matrix.mul_assoc]
      rw [h1, map_ofReal_mul, map_ofReal_mul, hX'_map]
      simp only [gc, ginv_c, Q, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact eq_zero_of_commute_int_idempotents hZ₂_comm hZ₂_lt hidem horth hsum hX_map
      hQ_idem hQ_orth hQ_sum hXZ_eq
  rw [hZ₂_zero, add_zero] at hX₁_conj
  -- Combine g = g₁ * g₂ ∈ connectedComponent (1 : G)
  have hY₂_G : Y₂ ∈ lieAlg hG := fun t => (hY₂_H t).1
  have hg₁_conn : (⟨g₁, hg₁_mem⟩ : G) ∈ connectedComponent (1 : G) :=
    expGL_mem_connectedComponent_one hG hY₁_lie
  have hg₂_mem : g₂ ∈ G := by simpa [g₂] using hY₂_G 1
  have hg₂_conn : (⟨g₂, hg₂_mem⟩ : G) ∈ connectedComponent (1 : G) :=
    expGL_mem_connectedComponent_one hG hY₂_G
  have hg_conn : (⟨g, G.mul_mem hg₁_mem hg₂_mem⟩ : G) ∈ connectedComponent (1 : G) :=
    mul_mem_connectedComponent_one hg₁_conn hg₂_conn
  refine ⟨⟨g, G.mul_mem hg₁_mem hg₂_mem⟩, hg_conn, ?_⟩
  funext z
  rw [hf'ρ' z]
  change (ρ' z : Matrix (Fin n) (Fin n) ℝ) =
    (g : Matrix (Fin n) (Fin n) ℝ) * f z * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  rw [hfρ z]
  suffices h : ρ' z = g * ρ z * g⁻¹ by
    rw [h]
    simp
  -- Write z = exp(log ‖z‖) * exp(I * arg z)
  have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
  let t : ℝ := Real.log ‖(z : ℂ)‖
  let θ : ℝ := Complex.arg (z : ℂ)
  let z₁ : ℂˣ := Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)
  let z₂ : ℂˣ := Units.mk0 (Complex.exp (Complex.I * θ)) (Complex.exp_ne_zero _)
  have hz_polar : z = z₁ * z₂ := by
    apply Units.ext
    simp only [Units.val_mul, z₁, z₂, Units.val_mk0]
    have h1 : Complex.exp (t : ℂ) = (‖(z : ℂ)‖ : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz_ne)]
    rw [h1, mul_comm Complex.I (θ : ℂ)]
    exact (Complex.norm_mul_exp_arg_mul_I (z : ℂ)).symm
  rw [hz_polar, map_mul, map_mul]
  have h_real_part : ρ' z₁ = g * ρ z₁ * g⁻¹ := by
    rw [← hX'_exp t, ← hX_exp t]
    have hX_conj : t • X' = (g : Matrix (Fin n) (Fin n) ℝ) * (t • X) *
        ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have h1 : X' = (g : Matrix (Fin n) (Fin n) ℝ) * X *
          ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        have h2 : X = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X' *
            (g : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← hX₁_conj]
          simp [X₁, g, g₁, g₂, mul_inv_rev, ← expGL_neg, Matrix.mul_assoc]
        rw [h2]
        have hgg : (g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          exact_mod_cast Units.mul_inv g
        symm
        calc
          (g : Matrix (Fin n) (Fin n) ℝ) *
              (((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X' * (g : Matrix (Fin n) (Fin n) ℝ)) *
              ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
              = ((g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * X' *
                ((g : Matrix (Fin n) (Fin n) ℝ) * ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [Matrix.mul_assoc]
          _ = X' := by rw [hgg, Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      simp
    rw [hX_conj, expGL_units_conj]
  have h_circle_part : ρ' z₂ = g * ρ z₂ * g⁻¹ := by
    rw [← hJ'_exp θ, ← hJ_exp θ]
    have hJ_conj1 : expGL (θ • J') = g₁ * expGL (θ • J) * g₁⁻¹ := by
      have h1 : θ • J = ((g₁⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (θ • J') *
          (((g₁⁻¹)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hJ'_conj]
        simp [g₁, ← expGL_neg]
      have h2 := congrArg expGL h1
      rw [expGL_units_conj, inv_inv] at h2
      have h3 := congrArg (fun x => g₁ * x * g₁⁻¹) h2
      simpa [mul_assoc] using h3.symm
    have hg₂_comm : g₂ * expGL (θ • J) = expGL (θ • J) * g₂ := by
      have h2 := (hY₂_H 1).2 θ
      simpa [g₂] using h2
    rw [hJ_conj1]
    simp only [g, mul_inv_rev]
    calc
      g₁ * expGL (θ • J) * g₁⁻¹
          = g₁ * (expGL (θ • J) * g₂ * g₂⁻¹) * g₁⁻¹ := by simp
      _ = g₁ * (g₂ * expGL (θ • J) * g₂⁻¹) * g₁⁻¹ := by rw [← hg₂_comm]
      _ = g₁ * g₂ * expGL (θ • J) * (g₂⁻¹ * g₁⁻¹) := by simp [mul_assoc]
  rw [h_real_part, h_circle_part]
  simp [mul_assoc]

end MainTheorem

end OMA.P_mo_24134

theorem OMA.solution : type_of% @OMA.S_mo_24134.main := by
  intro n G hG f hf
  have hG_closed : IsClosed (G : Set (GL (Fin n) ℝ)) :=
    OMA.P_mo_24134.isClosed_of_isRealAlgebraicSubgroup hG
  let Orbit : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) → Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) :=
    fun f₀ => {f' | ∃ g ∈ connectedComponent (1 : G), ⇑f' = conj (g : GL (Fin n) ℝ) f₀}
  change connectedComponentIn (homS G) f = Orbit f
  -- 1. Orbit f ⊆ homS G
  have hOrbit_sub : ∀ f₀ ∈ homS G, Orbit f₀ ⊆ homS G := by
    rintro f₀ hf₀ f' ⟨g, _, hf'eq⟩
    obtain ⟨f'', hf''_hom, hf''_eq⟩ := OMA.P_mo_24134.conj_mem_homS hf₀ g.2
    have : f' = f'' := DFunLike.ext' (hf'eq.trans hf''_eq.symm)
    rwa [this]
  -- 2. Orbit f is connected and contains f
  have hOrbit_conn : IsConnected (Orbit f) := by
    let φ : G → C(ℂˣ, Matrix (Fin n) (Fin n) ℝ) := fun g =>
      ⟨conj (g : GL (Fin n) ℝ) f, by
        unfold conj
        exact (continuous_const.mul f.continuous).mul continuous_const⟩
    have hφ_cont : Continuous φ := by
      refine ContinuousMap.continuous_of_continuous_uncurry φ ?_
      unfold Function.uncurry φ conj
      have h1 : Continuous (fun p : G × ℂˣ => ((p.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :=
        Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous (fun p : G × ℂˣ => f p.2) := f.continuous.comp continuous_snd
      have h3 : Continuous (fun p : G × ℂˣ =>
          ((((p.1 : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))) :=
        Units.continuous_val.comp (continuous_inv.comp (continuous_subtype_val.comp continuous_fst))
      exact (h1.mul h2).mul h3
    have himg : φ '' connectedComponent (1 : G) = Orbit f := by
      ext f'
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, hf'eq⟩
        exact ⟨g, hg, DFunLike.ext' hf'eq.symm⟩
    rw [← himg]
    exact isConnected_connectedComponent.image φ hφ_cont.continuousOn
  have hf_mem : f ∈ Orbit f := ⟨1, mem_connectedComponent, by
    funext z
    simp [conj]⟩
  -- 3. Orbit f ⊆ connectedComponentIn (homS G) f
  have hsub1 : Orbit f ⊆ connectedComponentIn (homS G) f :=
    hOrbit_conn.isPreconnected.subset_connectedComponentIn hf_mem (hOrbit_sub f hf)
  -- 4. connectedComponentIn (homS G) f ⊆ Orbit f (Orbit f is clopen in homS G)
  have hsub2 : connectedComponentIn (homS G) f ⊆ Orbit f := by
    have hOrbit_eq_or_disj : ∀ f₁ ∈ homS G, ∀ f₂ ∈ homS G,
        f₂ ∈ Orbit f₁ → Orbit f₂ = Orbit f₁ := by
      rintro f₁ _ f₂ _ ⟨g₀, hg₀, hf₂eq⟩
      ext f'
      constructor
      · rintro ⟨g, hg, hf'eq⟩
        refine ⟨g * g₀, mul_mem_connectedComponent_one hg hg₀, ?_⟩
        funext z
        rw [hf'eq]
        change ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * f₂ z * _ = _
        rw [hf₂eq]
        simp [conj, mul_inv_rev, Matrix.mul_assoc]
      · rintro ⟨g, hg, hf'eq⟩
        refine ⟨g * g₀⁻¹, mul_mem_connectedComponent_one hg (inv_mem_connectedComponent_one hg₀), ?_⟩
        funext z
        rw [hf'eq]
        change _ = (((g * g₀⁻¹ : G) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * f₂ z * _
        rw [hf₂eq]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, conj, mul_inv_rev, inv_inv]
        have h1 : ((((g₀ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            ((g₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
          exact_mod_cast Units.inv_mul (g₀ : GL (Fin n) ℝ)
        calc
          ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * f₁ z *
              (((g : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
              = ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
                ((((g₀ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
                  ((g₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * f₁ z *
                ((((g₀ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
                  ((g₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
                (((g : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [h1, Matrix.mul_one, Matrix.mul_one]
          _ = ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
              (((g₀ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
              (((g₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * f₁ z *
                (((g₀ : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
              (((g₀ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
                (((g : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [Matrix.mul_assoc]
    -- Show Orbit f is open in homS G (there exists open V₁ with Orbit f = V₁ ∩ homS G)
    have hopen_orbit : ∀ f₀ ∈ homS G, ∃ V : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ),
        IsOpen V ∧ Orbit f₀ = V ∩ homS G := by
      intro f₀ hf₀
      have hloc : ∀ f₁ ∈ Orbit f₀, ∃ U : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ),
          IsOpen U ∧ f₁ ∈ U ∧ U ∩ homS G ⊆ Orbit f₀ := by
        intro f₁ hf₁
        have hf₁_hom : f₁ ∈ homS G := hOrbit_sub f₀ hf₀ hf₁
        obtain ⟨U, hU_open, hf₁U, hU_sub⟩ := OMA.P_mo_24134.orbit_isOpen_in_homS hG_closed hf₁_hom
        refine ⟨U, hU_open, hf₁U, fun f' ⟨hf'U, hf'hom⟩ => ?_⟩
        rw [← hOrbit_eq_or_disj f₀ hf₀ f₁ hf₁_hom hf₁]
        exact hU_sub f' hf'U hf'hom
      choose U hU_open hU_mem hU_sub using hloc
      refine ⟨⋃ (f₁ : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)) (hf₁ : f₁ ∈ Orbit f₀), U f₁ hf₁,
        isOpen_iUnion fun f₁ => isOpen_iUnion fun hf₁ => hU_open f₁ hf₁, ?_⟩
      ext f'
      constructor
      · intro hf'
        exact ⟨Set.mem_iUnion₂.mpr ⟨f', hf', hU_mem f' hf'⟩, hOrbit_sub f₀ hf₀ hf'⟩
      · rintro ⟨hf'U, hf'hom⟩
        obtain ⟨f₁, hf₁, hf'U₁⟩ := Set.mem_iUnion₂.mp hf'U
        exact hU_sub f₁ hf₁ ⟨hf'U₁, hf'hom⟩
    -- Orbit f is open in homS G, and homS G \ Orbit f is also a union of open orbits!
    obtain ⟨V₁, hV₁_open, hV₁_eq⟩ := hopen_orbit f hf
    have hopen_compl : ∃ V₂ : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ),
        IsOpen V₂ ∧ homS G \ Orbit f = V₂ ∩ homS G := by
      have hloc : ∀ f₁ ∈ homS G \ Orbit f, ∃ U : Set C(ℂˣ, Matrix (Fin n) (Fin n) ℝ),
          IsOpen U ∧ f₁ ∈ U ∧ U ∩ homS G ⊆ homS G \ Orbit f := by
        rintro f₁ ⟨hf₁_hom, hf₁_not⟩
        obtain ⟨U, hU_open, hf₁U, hU_sub⟩ := OMA.P_mo_24134.orbit_isOpen_in_homS hG_closed hf₁_hom
        refine ⟨U, hU_open, hf₁U, fun f' ⟨hf'U, hf'hom⟩ => ⟨hf'hom, fun hf'orb => ?_⟩⟩
        have hf'_in_f1 : f' ∈ Orbit f₁ := hU_sub f' hf'U hf'hom
        have heq1 : Orbit f' = Orbit f := hOrbit_eq_or_disj f hf f' hf'hom hf'orb
        have heq2 : Orbit f' = Orbit f₁ := hOrbit_eq_or_disj f₁ hf₁_hom f' hf'hom hf'_in_f1
        have hf₁_in_f₁ : f₁ ∈ Orbit f₁ := ⟨1, mem_connectedComponent, by funext z; simp [conj]⟩
        rw [← heq2, heq1] at hf₁_in_f₁
        exact hf₁_not hf₁_in_f₁
      choose U hU_open hU_mem hU_sub using hloc
      refine ⟨⋃ (f₁ : C(ℂˣ, Matrix (Fin n) (Fin n) ℝ)) (hf₁ : f₁ ∈ homS G \ Orbit f), U f₁ hf₁,
        isOpen_iUnion fun f₁ => isOpen_iUnion fun hf₁ => hU_open f₁ hf₁, ?_⟩
      ext f'
      constructor
      · intro hf'
        exact ⟨Set.mem_iUnion₂.mpr ⟨f', hf', hU_mem f' hf'⟩, hf'.1⟩
      · rintro ⟨hf'U, hf'hom⟩
        obtain ⟨f₁, hf₁, hf'U₁⟩ := Set.mem_iUnion₂.mp hf'U
        exact hU_sub f₁ hf₁ ⟨hf'U₁, hf'hom⟩
    obtain ⟨V₂, hV₂_open, hV₂_eq⟩ := hopen_compl
    -- Use IsPreconnected on connectedComponentIn (homS G) f
    have hpre : IsPreconnected (connectedComponentIn (homS G) f) := isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn (homS G) f ⊆ V₁ ∪ V₂ := by
      intro f' hf'
      have hf'hom : f' ∈ homS G := connectedComponentIn_subset (homS G) f hf'
      by_cases horb : f' ∈ Orbit f
      · left; rw [hV₁_eq] at horb; exact horb.1
      · right
        have hdiff : f' ∈ homS G \ Orbit f := ⟨hf'hom, horb⟩
        rw [hV₂_eq] at hdiff
        exact hdiff.1
    have hne1 : (connectedComponentIn (homS G) f ∩ V₁).Nonempty := by
      refine ⟨f, mem_connectedComponentIn hf, ?_⟩
      rw [hV₁_eq] at hf_mem
      exact hf_mem.1
    by_contra hnot
    obtain ⟨f', hf'cc, hf'not⟩ := Set.not_subset.mp hnot
    have hf'hom : f' ∈ homS G := connectedComponentIn_subset (homS G) f hf'cc
    have hf'V₂ : f' ∈ V₂ := by
      have hdiff : f' ∈ homS G \ Orbit f := ⟨hf'hom, hf'not⟩
      rw [hV₂_eq] at hdiff
      exact hdiff.1
    have hne2 : (connectedComponentIn (homS G) f ∩ V₂).Nonempty := ⟨f', hf'cc, hf'V₂⟩
    obtain ⟨x, hxcc, hxV₁, hxV₂⟩ := hpre V₁ V₂ hV₁_open hV₂_open hcov hne1 hne2
    have hxhom : x ∈ homS G := connectedComponentIn_subset (homS G) f hxcc
    have hx1 : x ∈ Orbit f := by rw [hV₁_eq]; exact ⟨hxV₁, hxhom⟩
    have hx2 : x ∈ homS G \ Orbit f := by rw [hV₂_eq]; exact ⟨hxV₂, hxhom⟩
    exact hx2.2 hx1
  exact Set.Subset.antisymm hsub2 hsub1
