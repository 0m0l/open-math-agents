import OMAStatements.S_mo_453474

/-!
# Weak maximal L1 norms in finite von Neumann subalgebras

We prove affirmatively that for every von Neumann subalgebra `N` of a finite von
Neumann algebra `M` equipped with a faithful normal trace `τ`, and every sequence
`x : ℕ → M` with terms in `N` (arbitrary operators, neither self-adjoint nor
uniformly bounded), the noncommutative maximal weak `L¹` norm of `x` computed with
compressing projections in `N` is bounded by `C` times the maximal weak `L¹` norm
computed with compressing projections in `M`, with the universal constant
`C = 24000`.

The proof introduces a joint dyadic logarithmic potential
`Φ(g) = τ(log(1 + W g W))` built from a monotone family of dyadic `M`-projections
`e₀ ≤ e₁ ≤ ⋯ ≤ e_K = 1` with `W = ∑_{m < K} 4^{m+1} (e_{m+1} - e_m)`, combines a
trace-logarithm resolvent inequality with a `2 × 2` block spectral trace estimate
via Kaplansky's parallelogram law to control each bilateral Cuculescu truncation
step inside `N`, passes to the infimum projection by normality, and concludes for
general sequences by Cartesian decomposition.
-/

namespace Mo453474Proof

open OMA.S_mo_453474 MeasureTheory Filter Topology
open scoped ENNReal ComplexInnerProductSpace

section VonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev B (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  H →L[ℂ] H

/-! ### Bicommutant projections and continuous functional calculus -/

private lemma isClosed_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M) :
    IsClosed (M : Set (B H)) := by
  rw [← hM]
  exact Set.isClosed_centralizer _

private lemma star_mem_centralizer {M : StarSubalgebra ℂ (B H)} {u : B H}
    (hu : u ∈ Set.centralizer (M : Set (B H))) :
    star u ∈ Set.centralizer (M : Set (B H)) := by
  intro a ha
  have h := congrArg star (hu (star a) (star_mem ha))
  simpa [mul_assoc] using h.symm

private lemma starProjection_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hinv : ∀ u ∈ Set.centralizer (M : Set (B H)), ∀ ξ ∈ K, u ξ ∈ K) :
    K.starProjection ∈ M := by
  rw [← SetLike.mem_coe, ← hM]
  intro u hu
  have hu' : ∀ η ∈ Kᗮ, u η ∈ Kᗮ := by
    intro η hη ξ hξ
    rw [Submodule.mem_orthogonal'] at hη
    have hs := hinv (star u) (star_mem_centralizer hu) ξ hξ
    have h0 : ⟪(star u) ξ, η⟫ = 0 := by
      rw [← inner_conj_symm, hη (star u ξ) hs, map_zero]
    rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h0
  ext ξ
  have h1 : ξ - K.starProjection ξ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
  have h2 : u (K.starProjection ξ) ∈ K := hinv u hu _ (Submodule.starProjection_apply_mem K ξ)
  have h3 : u ξ - u (K.starProjection ξ) ∈ Kᗮ := by
    rw [← map_sub]
    exact hu' _ h1
  have h4 : K.starProjection (u ξ) = u (K.starProjection ξ) := by
    have hsplit : u ξ = u (K.starProjection ξ) + (u ξ - u (K.starProjection ξ)) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr h2,
      (Submodule.starProjection_apply_eq_zero_iff K).mpr h3, add_zero]
  exact h4.symm

private lemma isProjection_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsProjection K.starProjection :=
  ⟨K.isIdempotentElem_starProjection.eq,
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.starProjection_isSymmetric).star_eq⟩

private lemma isProjection_one_sub {A : Type*} [Ring A] [StarRing A] {e : A}
    (he : IsProjection e) : IsProjection (1 - e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, he.1, sub_self, sub_zero]
  · rw [star_sub, star_one, he.2]

private lemma isProjection_sub {A : Type*} [Ring A] [StarRing A] {e p : A}
    (he : IsProjection e) (hp : IsProjection p) (hpe : p * e = p) :
    IsProjection (e - p) := by
  have hep : e * p = p := by
    have := congrArg star hpe
    simpa [he.2, hp.2] using this
  refine ⟨?_, ?_⟩
  · rw [mul_sub, sub_mul, sub_mul, he.1, hp.1, hpe, hep]
    abel
  · rw [star_sub, he.2, hp.2]

private lemma isProjection_add {A : Type*} [Ring A] [StarRing A] {p q : A}
    (hp : IsProjection p) (hq : IsProjection q) (hpq : p * q = 0) :
    IsProjection (p + q) := by
  have hqp : q * p = 0 := by
    have := congrArg star hpq
    simpa [hp.2, hq.2] using this
  refine ⟨?_, ?_⟩
  · rw [mul_add, add_mul, add_mul, hp.1, hq.1, hpq, hqp, add_zero, zero_add]
  · rw [star_add, hp.2, hq.2]

private lemma proj_comm_of_le {A : Type*} [Semigroup A] [StarMul A] {p q : A}
    (hp : IsProjection p) (hq : IsProjection q) (h : p * q = p) :
    q * p = p := by
  have := congrArg star h
  simpa [star_mul, hp.2, hq.2] using this

private lemma proj_apply_eq_self_iff {e : B H} (he : IsProjection e) (ξ : H) :
    e ξ = ξ ↔ ξ ∈ LinearMap.range (e : H →ₗ[ℂ] H) := by
  constructor
  · intro h
    exact ⟨ξ, h⟩
  · rintro ⟨η, rfl⟩
    change (e * e) η = e η
    rw [he.1]

private lemma proj_inner_eq {e : B H} (he : IsProjection e) (ξ η : H) :
    ⟪e ξ, η⟫ = ⟪ξ, e η⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change ⟪ξ, (star e) η⟫ = ⟪ξ, e η⟫
  rw [he.2]

private lemma proj_norm_sq {e : B H} (he : IsProjection e) (ξ : H) :
    ‖e ξ‖ ^ 2 = (⟪ξ, e ξ⟫).re := by
  have h : ⟪e ξ, e ξ⟫ = ⟪ξ, e ξ⟫ := by
    rw [proj_inner_eq he]
    change ⟪ξ, (e * e) ξ⟫ = ⟪ξ, e ξ⟫
    rw [he.1]
  rw [← h, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma proj_norm_apply_le {e : B H} (he : IsProjection e) (ξ : H) :
    ‖e ξ‖ ≤ ‖ξ‖ := by
  have h : ‖ξ‖ ^ 2 = ‖e ξ‖ ^ 2 + ‖ξ - e ξ‖ ^ 2 := by
    have horth : ⟪e ξ, ξ - e ξ⟫ = 0 := by
      rw [inner_sub_right, proj_inner_eq he, proj_inner_eq he]
      change ⟪ξ, e ξ⟫ - ⟪ξ, (e * e) ξ⟫ = 0
      rw [he.1, sub_self]
    have hsum : e ξ + (ξ - e ξ) = ξ := add_sub_cancel _ _
    have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (e ξ) (ξ - e ξ) horth
    rw [hsum] at h0
    linarith [h0]
  nlinarith [sq_nonneg ‖ξ - e ξ‖, norm_nonneg ξ, norm_nonneg (e ξ)]

private lemma proj_opNorm_le_one {e : B H} (he : IsProjection e) : ‖e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound e zero_le_one
    (fun ξ => by simpa using proj_norm_apply_le he ξ)

private lemma proj_nonneg {e : B H} (he : IsProjection e) : (0 : B H) ≤ e := by
  have h : star e * e = e := by rw [he.2, he.1]
  rw [← h]
  exact star_mul_self_nonneg e

private lemma proj_le_iff {p q : B H} (hp : IsProjection p) (hq : IsProjection q) :
    p * q = p ↔ ∀ ξ : H, p ξ = ξ → q ξ = ξ := by
  constructor
  · intro h ξ hξ
    have hqp := proj_comm_of_le hp hq h
    rw [← hξ]
    exact DFunLike.congr_fun hqp ξ
  · intro h
    have hqp : q * p = p := by
      ext ξ
      apply h
      change (p * p) ξ = p ξ
      rw [hp.1]
    have := congrArg star hqp
    simpa [hp.2, hq.2] using this

private lemma proj_le_op {p q : B H} (hp : IsProjection p) (hq : IsProjection q)
    (h : p * q = p) : p ≤ q := by
  have hsub : IsProjection (q - p) := isProjection_sub hq hp h
  exact sub_nonneg.mp (proj_nonneg hsub)

private def kerSub (a : B H) : Submodule ℂ H :=
  LinearMap.ker (a : H →ₗ[ℂ] H)

private lemma mem_kerSub {a : B H} {ξ : H} : ξ ∈ kerSub a ↔ a ξ = 0 := Iff.rfl

private lemma isClosed_kerSub (a : B H) : IsClosed (kerSub a : Set H) := by
  have : (kerSub a : Set H) = a ⁻¹' {0} := rfl
  rw [this]
  exact isClosed_singleton.preimage a.continuous

private instance kerSub_complete (a : B H) : CompleteSpace (kerSub a) :=
  (isClosed_kerSub a).completeSpace_coe

private def fixSub (e : B H) : Submodule ℂ H :=
  kerSub (ContinuousLinearMap.id ℂ H - e)

private lemma mem_fixSub {e : B H} {ξ : H} : ξ ∈ fixSub e ↔ e ξ = ξ := by
  change ξ - e ξ = 0 ↔ e ξ = ξ
  rw [sub_eq_zero, eq_comm]

private def infFixSub {ι : Type*} (p : ι → B H) : Submodule ℂ H :=
  ⨅ i, fixSub (p i)

private instance infFixSub_complete {ι : Type*} (p : ι → B H) :
    CompleteSpace (infFixSub p) := by
  have hc : IsClosed (infFixSub p : Set H) := by
    rw [infFixSub, Submodule.coe_iInf]
    exact isClosed_iInter (fun i => isClosed_kerSub _)
  exact hc.completeSpace_coe

/-- Infimum of an arbitrary family of projections. -/
private noncomputable def projInf {ι : Type*} (p : ι → B H) : B H :=
  (infFixSub p).starProjection

private lemma projInf_isProj {ι : Type*} (p : ι → B H) : IsProjection (projInf p) :=
  isProjection_starProjection (infFixSub p)

private lemma projInf_fix {ι : Type*} (p : ι → B H) (ξ : H) :
    projInf p ξ = ξ ↔ ∀ i, p i ξ = ξ := by
  rw [projInf, Submodule.starProjection_eq_self_iff, infFixSub, Submodule.mem_iInf]
  simp [mem_fixSub]

private lemma projInf_le {ι : Type*} {p : ι → B H} (hp : ∀ i, IsProjection (p i)) (i : ι) :
    projInf p * p i = projInf p := by
  rw [proj_le_iff (projInf_isProj p) (hp i)]
  intro ξ hξ
  exact (projInf_fix p ξ).mp hξ i

private lemma le_projInf {ι : Type*} {p : ι → B H} {q : B H} (hq : IsProjection q)
    (h : ∀ i, q * p i = q) (hp : ∀ i, IsProjection (p i)) :
    q * projInf p = q := by
  rw [proj_le_iff hq (projInf_isProj p)]
  intro ξ hξ
  rw [projInf_fix]
  intro i
  exact (proj_le_iff hq (hp i)).mp (h i) ξ hξ

private lemma projInf_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    {ι : Type*} {p : ι → B H} (hpm : ∀ i, p i ∈ M) :
    projInf p ∈ M := by
  apply starProjection_mem_vn hM (infFixSub p)
  intro u hu ξ hξ
  rw [infFixSub, Submodule.mem_iInf] at hξ ⊢
  intro i
  rw [mem_fixSub]
  have hi : p i ξ = ξ := mem_fixSub.mp (hξ i)
  have hcomm : p i * u = u * p i := hu (p i) (hpm i)
  calc p i (u ξ) = (p i * u) ξ := rfl
    _ = (u * p i) ξ := by rw [hcomm]
    _ = u (p i ξ) := rfl
    _ = u ξ := by rw [hi]

/-- Binary infimum of two projections. -/
private noncomputable def projMeet (p q : B H) : B H :=
  projInf (fun b : Bool => bif b then p else q)

private lemma projMeet_isProj (p q : B H) : IsProjection (projMeet p q) :=
  projInf_isProj _

private lemma projMeet_fix (p q : B H) (ξ : H) :
    projMeet p q ξ = ξ ↔ p ξ = ξ ∧ q ξ = ξ := by
  rw [projMeet, projInf_fix]
  exact ⟨fun h => ⟨h true, h false⟩, fun h b => by cases b <;> [exact h.2; exact h.1]⟩

private lemma projMeet_le_left {p q : B H} (hp : IsProjection p) (hq : IsProjection q) :
    projMeet p q * p = projMeet p q :=
  projInf_le (p := fun b : Bool => bif b then p else q)
    (fun b => by cases b <;> [exact hq; exact hp]) true

private lemma projMeet_le_right {p q : B H} (hp : IsProjection p) (hq : IsProjection q) :
    projMeet p q * q = projMeet p q :=
  projInf_le (p := fun b : Bool => bif b then p else q)
    (fun b => by cases b <;> [exact hq; exact hp]) false

private lemma projMeet_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    {p q : B H} (hp : p ∈ M) (hq : q ∈ M) :
    projMeet p q ∈ M :=
  projInf_mem_vn hM (fun b => by cases b <;> [exact hq; exact hp])

/-- Range projection (projection onto `(ker a*)ᗮ = closure (range a)`). -/
private noncomputable def rangeProj (a : B H) : B H :=
  1 - (kerSub (star a)).starProjection

private lemma rangeProj_isProj (a : B H) : IsProjection (rangeProj a) :=
  isProjection_one_sub (isProjection_starProjection (kerSub (star a)))

private lemma rangeProj_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    {a : B H} (ha : a ∈ M) : rangeProj a ∈ M := by
  apply M.sub_mem M.one_mem
  apply starProjection_mem_vn hM (kerSub (star a))
  intro u hu ξ hξ
  rw [mem_kerSub] at hξ ⊢
  have hcomm : star a * u = u * star a := hu (star a) (star_mem ha)
  calc (star a) (u ξ) = (star a * u) ξ := rfl
    _ = (u * star a) ξ := by rw [hcomm]
    _ = u ((star a) ξ) := rfl
    _ = 0 := by rw [hξ, map_zero]

private lemma one_sub_rangeProj_fix (a : B H) (ξ : H) :
    (1 - rangeProj a) ξ = ξ ↔ (star a) ξ = 0 := by
  have h : 1 - rangeProj a = (kerSub (star a)).starProjection := by
    unfold rangeProj; abel
  rw [h, Submodule.starProjection_eq_self_iff, mem_kerSub]

private lemma rangeProj_mul_self (a : B H) : rangeProj a * a = a := by
  have hker : (1 - rangeProj a) * a = 0 := by
    have hstar : star a * (1 - rangeProj a) = 0 := by
      ext ξ
      change (star a) ((1 - rangeProj a) ξ) = 0
      rw [← one_sub_rangeProj_fix a ((1 - rangeProj a) ξ)]
      have hp := isProjection_one_sub (rangeProj_isProj a)
      exact DFunLike.congr_fun hp.1 ξ
    have := congrArg star hstar
    simpa [(isProjection_one_sub (rangeProj_isProj a)).2] using this
  have : a - rangeProj a * a = 0 := by simpa [sub_mul] using hker
  exact (sub_eq_zero.mp this).symm

private lemma rangeProj_le_iff (a : B H) {q : B H} (hq : IsProjection q) :
    rangeProj a * q = rangeProj a ↔ q * a = a := by
  constructor
  · intro h
    calc q * a = q * (rangeProj a * a) := by rw [rangeProj_mul_self]
      _ = (q * rangeProj a) * a := by rw [mul_assoc]
      _ = rangeProj a * a := by rw [proj_comm_of_le (rangeProj_isProj a) hq h]
      _ = a := rangeProj_mul_self a
  · intro h
    have hsub : IsProjection (1 - q) := isProjection_one_sub hq
    have h1 : (1 - q) * (1 - rangeProj a) = 1 - q := by
      rw [proj_le_iff hsub (isProjection_one_sub (rangeProj_isProj a))]
      intro ξ hξ
      rw [one_sub_rangeProj_fix]
      have hstar : star a * (1 - q) = 0 := by
        have h0 : (1 - q) * a = 0 := by rw [sub_mul, one_mul, h, sub_self]
        have := congrArg star h0
        simpa [hsub.2] using this
      rw [← hξ]
      exact DFunLike.congr_fun hstar ξ
    have h2 := proj_comm_of_le hsub (isProjection_one_sub (rangeProj_isProj a)) h1
    have : (1 - rangeProj a) - (1 - rangeProj a) * q = 1 - q := by
      simpa [mul_sub] using h2
    have hq' : rangeProj a * q = rangeProj a := by
      have h4 : rangeProj a + (1 - rangeProj a) * q = q := by
        calc rangeProj a + (1 - rangeProj a) * q
            = 1 - ((1 - rangeProj a) - (1 - rangeProj a) * q) := by abel
          _ = 1 - (1 - q) := by rw [this]
          _ = q := by abel
      calc rangeProj a * q = q - (1 - rangeProj a) * q := by rw [sub_mul, one_mul]; abel
        _ = rangeProj a := by
          exact (eq_sub_of_add_eq h4).symm
    exact hq'

private lemma rangeProj_comm_of_comm {a b : B H} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hab : a * b = b * a) : rangeProj a * b = b * rangeProj a := by
  have h1 : (1 - rangeProj a) * b = b * (1 - rangeProj a) := by
    have hinv : ∀ ξ : H, (1 - rangeProj a) ξ = ξ → (1 - rangeProj a) (b ξ) = b ξ := by
      intro ξ hξ
      rw [one_sub_rangeProj_fix, ha.star_eq] at hξ ⊢
      calc a (b ξ) = (a * b) ξ := rfl
        _ = (b * a) ξ := by rw [hab]
        _ = b (a ξ) := rfl
        _ = 0 := by rw [hξ, map_zero]
    have hmul : (1 - rangeProj a) * b * (1 - rangeProj a) = b * (1 - rangeProj a) := by
      ext ξ
      apply hinv
      have hp := isProjection_one_sub (rangeProj_isProj a)
      exact DFunLike.congr_fun hp.1 ξ
    have hstar := congrArg star hmul
    have hp := isProjection_one_sub (rangeProj_isProj a)
    simp only [star_mul, hp.2, hb.star_eq] at hstar
    rw [mul_assoc] at hmul
    rw [← hstar, hmul]
  have h0 : b - rangeProj a * b = b - b * rangeProj a := by
    simpa [sub_mul, mul_sub] using h1
  have h2 := congrArg (fun z => b - z) h0
  simpa using h2

private lemma cfc_real_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    (f : ℝ → ℝ) {a : B H} (ha : a ∈ M) :
    cfc f a ∈ M := by
  have : IsClosed (M : Set (B H)) := isClosed_vn hM
  exact cfc_mem f ha

private lemma cfc_add_c {f g : ℝ → ℝ} (a : B H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun t : ℝ => f t + g t) a = cfc f a + cfc g a :=
  cfc_add (a := a) f g hf.continuousOn hg.continuousOn

private lemma cfc_sub_c {f g : ℝ → ℝ} (a : B H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun t : ℝ => f t - g t) a = cfc f a - cfc g a :=
  cfc_sub (a := a) f g hf.continuousOn hg.continuousOn

private lemma cfc_mul_c {f g : ℝ → ℝ} (a : B H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun t : ℝ => f t * g t) a = cfc f a * cfc g a :=
  cfc_mul f g a hf.continuousOn hg.continuousOn

private lemma cfc_smul_c (r : ℝ) {f : ℝ → ℝ} (a : B H) (hf : Continuous f) :
    cfc (fun t : ℝ => r * f t) a = r • cfc f a :=
  cfc_const_mul r f a hf.continuousOn

/-! ### Spectral projections `1_{(T, ∞)}(a)` via positive-part range projections -/

private noncomputable def specGt (a : B H) (T : ℝ) : B H :=
  rangeProj (cfc (fun t : ℝ => max (t - T) 0) a)

private lemma specGt_isProj (a : B H) (T : ℝ) : IsProjection (specGt a T) :=
  rangeProj_isProj _

private lemma specGt_mem_vn {M : StarSubalgebra ℂ (B H)} (hM : IsVonNeumann M)
    {a : B H} (ha : a ∈ M) (T : ℝ) : specGt a T ∈ M :=
  rangeProj_mem_vn hM (cfc_real_mem_vn hM _ ha)

private lemma isSelfAdjoint_cfc_real (f : ℝ → ℝ) (a : B H) :
    IsSelfAdjoint (cfc f a) := by
  rw [IsSelfAdjoint, ← cfc_star]
  rfl

private lemma specGt_comm {a : B H} (ha : IsSelfAdjoint a) (T : ℝ) :
    specGt a T * a = a * specGt a T := by
  apply rangeProj_comm_of_comm (isSelfAdjoint_cfc_real _ a) ha
  have hc : Commute (cfc (fun t : ℝ => max (t - T) 0) a) (cfc (id : ℝ → ℝ) a) :=
    cfc_commute_cfc _ _ a
  rwa [cfc_id ℝ a] at hc

private lemma specGt_comm_cfc (a : B H) (T : ℝ) (g : ℝ → ℝ) :
    specGt a T * cfc g a = cfc g a * specGt a T :=
  rangeProj_comm_of_comm (isSelfAdjoint_cfc_real _ a) (isSelfAdjoint_cfc_real _ a)
    (cfc_commute_cfc _ _ a).eq

private lemma specGt_mul_posPart (a : B H) (T : ℝ) :
    specGt a T * cfc (fun t : ℝ => max (t - T) 0) a = cfc (fun t : ℝ => max (t - T) 0) a :=
  rangeProj_mul_self _

private lemma specGt_mul_of_zero_on_gt (a : B H) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hzero : ∀ t : ℝ, T < t → g t = 0) :
    specGt a T * cfc g a = 0 := by
  let f : ℝ → ℝ := fun t => max (t - T) 0
  have hf : Continuous f := by fun_prop
  have hmul : cfc f a * cfc g a = 0 := by
    rw [← cfc_mul_c a hf hg]
    have hfg : (fun t : ℝ => f t * g t) = fun _ => 0 := by
      ext t
      by_cases ht : T < t
      · simp [hzero t ht]
      · have : f t = 0 := max_eq_right (by linarith)
        simp [this]
    rw [hfg, cfc_const_zero ℝ a]
  have hker : (1 - specGt a T) * cfc g a = cfc g a := by
    ext ξ
    change (1 - rangeProj (cfc f a)) ((cfc g a) ξ) = (cfc g a) ξ
    rw [one_sub_rangeProj_fix, (isSelfAdjoint_cfc_real f a).star_eq]
    exact DFunLike.congr_fun hmul ξ
  have h1 : cfc g a - specGt a T * cfc g a = cfc g a := by simpa [sub_mul] using hker
  have h2 := congrArg (fun z => cfc g a - z) h1
  simpa using h2

private lemma specGt_sub_nonneg {a : B H} (_ha : IsSelfAdjoint a) (T : ℝ) :
    T • specGt a T ≤ specGt a T * a * specGt a T := by
  let fpos : ℝ → ℝ := fun t => max (t - T) 0
  let fneg : ℝ → ℝ := fun t => max (T - t) 0
  have hfpos : Continuous fpos := by fun_prop
  have hfneg : Continuous fneg := by fun_prop
  have hdecomp : a - algebraMap ℝ (B H) T = cfc fpos a - cfc fneg a := by
    rw [← cfc_sub_c a hfpos hfneg]
    have hfn : (fun t : ℝ => fpos t - fneg t) = fun t => t - T := by
      ext t
      change max (t - T) 0 - max (T - t) 0 = t - T
      by_cases h : T ≤ t
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [hfn, cfc_sub_c (f := fun t : ℝ => t) (g := fun _ => T) a continuous_id continuous_const,
      cfc_id' ℝ a, cfc_const T a]
  have hp := specGt_isProj a T
  have hkill : specGt a T * cfc fneg a = 0 :=
    specGt_mul_of_zero_on_gt a T hfneg (fun t ht => max_eq_right (by linarith))
  have hcalc : specGt a T * a * specGt a T - T • specGt a T = cfc fpos a := by
    have halg : algebraMap ℝ (B H) T = T • (1 : B H) := Algebra.algebraMap_eq_smul_one T
    have h1 : specGt a T * (a - algebraMap ℝ (B H) T) * specGt a T =
        specGt a T * a * specGt a T - T • specGt a T := by
      rw [halg, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hp.1]
    have hfp_r : cfc fpos a * specGt a T = cfc fpos a := by
      rw [← specGt_comm_cfc a T fpos, specGt_mul_posPart]
    rw [← h1, hdecomp, mul_sub, sub_mul, hkill, zero_mul, sub_zero, specGt_mul_posPart, hfp_r]
  rw [← sub_nonneg, hcalc]
  exact cfc_nonneg (fun t _ => le_max_right _ _)

private lemma one_sub_specGt_le {a : B H} (_ha : IsSelfAdjoint a) (T : ℝ) :
    (1 - specGt a T) * a * (1 - specGt a T) ≤ T • (1 - specGt a T) := by
  let fpos : ℝ → ℝ := fun t => max (t - T) 0
  let fneg : ℝ → ℝ := fun t => max (T - t) 0
  have hfpos : Continuous fpos := by fun_prop
  have hfneg : Continuous fneg := by fun_prop
  have hdecomp : algebraMap ℝ (B H) T - a = cfc fneg a - cfc fpos a := by
    rw [← cfc_sub_c a hfneg hfpos]
    have hfn : (fun t : ℝ => fneg t - fpos t) = fun t => T - t := by
      ext t
      change max (T - t) 0 - max (t - T) 0 = T - t
      by_cases h : T ≤ t
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [hfn, cfc_sub_c (f := fun _ => T) (g := fun t : ℝ => t) a continuous_const continuous_id,
      cfc_id' ℝ a, cfc_const T a]
  have hq := isProjection_one_sub (specGt_isProj a T)
  have hkill : (1 - specGt a T) * cfc fpos a = 0 := by
    rw [sub_mul, one_mul, specGt_mul_posPart, sub_self]
  have hcalc : T • (1 - specGt a T) - (1 - specGt a T) * a * (1 - specGt a T) =
      (1 - specGt a T) * cfc fneg a * (1 - specGt a T) := by
    have halg : algebraMap ℝ (B H) T = T • (1 : B H) := Algebra.algebraMap_eq_smul_one T
    set r : B H := 1 - specGt a T
    have h1 : r * (algebraMap ℝ (B H) T - a) * r = T • r - r * a * r := by
      rw [halg, mul_sub r, sub_mul _ _ r, mul_smul_comm, mul_one, smul_mul_assoc, hq.1]
    rw [← h1, hdecomp, mul_sub r, sub_mul _ _ r, hkill, zero_mul, sub_zero]
  rw [← sub_nonneg, hcalc]
  have hnn : (0 : B H) ≤ cfc fneg a := cfc_nonneg (fun t _ => le_max_right _ _)
  have := star_left_conjugate_nonneg hnn (1 - specGt a T)
  rwa [hq.2] at this

private lemma specGt_le_proj_of_supported {a g : B H} (ha : IsSelfAdjoint a)
    (hg : IsProjection g) (hga : g * a = a) {T : ℝ} (hT : 0 < T) :
    specGt a T * g = specGt a T := by
  rw [specGt, rangeProj_le_iff _ hg]
  let fpos : ℝ → ℝ := fun t => max (t - T) 0
  have hfpos : Continuous fpos := by fun_prop
  have hf0 : fpos 0 = 0 := max_eq_right (by linarith)
  have hag : a * g = a := by
    have := congrArg star hga
    simpa [ha.star_eq, hg.2] using this
  have h1 : (1 - g) * a = 0 := by rw [sub_mul, one_mul, hga, sub_self]
  have h2 : a * (1 - g) = 0 := by rw [mul_sub, mul_one, hag, sub_self]
  have hsub : IsProjection (1 - g) := isProjection_one_sub hg
  have hpoly : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → (1 - g) * cfc f a = 0 := by
    intro f hf h0
    rw [← cfcₙ_eq_cfc (hf := hf.continuousOn) (hf0 := h0)]
    have hmem : cfcₙ f a ∈ NonUnitalStarAlgebra.elemental ℝ a := cfcₙ_mem_elemental f a
    have hclosed : IsClosed {z : B H | (1 - g) * z = 0 ∧ z * (1 - g) = 0} :=
      (isClosed_eq (continuous_const.mul continuous_id) continuous_const).inter
        (isClosed_eq (continuous_id.mul continuous_const) continuous_const)
    have hgen : (NonUnitalStarAlgebra.elemental ℝ a : Set (B H)) ⊆
        {z : B H | (1 - g) * z = 0 ∧ z * (1 - g) = 0} := by
      rw [NonUnitalStarAlgebra.elemental]
      refine closure_minimal ?_ hclosed
      intro z hz
      induction hz using NonUnitalStarAlgebra.adjoin_induction with
      | mem y hy =>
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact ⟨h1, h2⟩
      | add y w _ _ hy hw =>
        exact ⟨by rw [mul_add, hy.1, hw.1, add_zero], by rw [add_mul, hy.2, hw.2, add_zero]⟩
      | zero => exact ⟨mul_zero _, zero_mul _⟩
      | mul y w _ _ hy hw =>
        exact ⟨by rw [← mul_assoc, hy.1, zero_mul], by rw [mul_assoc, hw.2, mul_zero]⟩
      | smul r y _ hy =>
        exact ⟨by rw [mul_smul_comm, hy.1, smul_zero], by rw [smul_mul_assoc, hy.2, smul_zero]⟩
      | star y _ hy =>
        refine ⟨?_, ?_⟩
        · have := congrArg star hy.2; simpa [hsub.2] using this
        · have := congrArg star hy.1; simpa [hsub.2] using this
    exact (hgen hmem).1
  have hzero : (1 - g) * cfc fpos a = 0 := hpoly fpos hfpos hf0
  have : cfc fpos a - g * cfc fpos a = 0 := by simpa [sub_mul] using hzero
  exact (sub_eq_zero.mp this).symm

private lemma specGt_orth_neg {a : B H} (ha : IsSelfAdjoint a) {T : ℝ} (hT : 0 < T) :
    specGt a T * specGt (-a) T = 0 := by
  have hf : Continuous (fun t : ℝ => max (t - T) 0) := by fun_prop
  have hneg : cfc (fun t : ℝ => max (t - T) 0) (-a) = cfc (fun t : ℝ => max (-t - T) 0) a :=
    (cfc_comp_neg (f := fun t : ℝ => max (t - T) 0) (a := a) hf.continuousOn ha).symm
  have hkill : specGt a T * cfc (fun t : ℝ => max (t - T) 0) (-a) = 0 := by
    rw [hneg]
    exact specGt_mul_of_zero_on_gt a T (by fun_prop) (fun t ht => max_eq_right (by linarith))
  have hle : specGt (-a) T * (1 - specGt a T) = specGt (-a) T := by
    rw [specGt, rangeProj_le_iff _ (isProjection_one_sub (specGt_isProj a T))]
    rw [sub_mul, one_mul, hkill, sub_zero]
  have hcomm :=
    proj_comm_of_le (specGt_isProj (-a) T) (isProjection_one_sub (specGt_isProj a T)) hle
  have h0 : specGt (-a) T - specGt a T * specGt (-a) T = specGt (-a) T := by
    simpa [sub_mul] using hcomm
  have h1 := congrArg (fun z => specGt (-a) T - z) h0
  simpa using h1

private lemma specGt_le_cfc {a : B H} (_ha : IsSelfAdjoint a) (T : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hgnn : ∀ t : ℝ, 0 ≤ g t)
    (hge : ∀ t : ℝ, T ≤ t → 1 ≤ g t) :
    specGt a T ≤ cfc g a := by
  have hp := specGt_isProj a T
  have hq := isProjection_one_sub hp
  have hcomm : specGt a T * cfc g a = cfc g a * specGt a T := specGt_comm_cfc a T g
  have hsub : (0 : B H) ≤ specGt a T * (cfc g a - 1) * specGt a T := by
    have hsplit : cfc g a - 1 = cfc (fun t : ℝ => max (g t - 1) 0) a -
        cfc (fun t : ℝ => max (1 - g t) 0) a := by
      rw [← cfc_sub_c a (by fun_prop) (by fun_prop)]
      have hfn : (fun t : ℝ => max (g t - 1) 0 - max (1 - g t) 0) = fun t => g t - 1 := by
        ext t
        by_cases h : 1 ≤ g t
        · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [hfn, cfc_sub_c (f := g) (g := fun _ => (1 : ℝ)) a hg continuous_const, cfc_const_one ℝ a]
    have hkill : specGt a T * cfc (fun t : ℝ => max (1 - g t) 0) a = 0 :=
      specGt_mul_of_zero_on_gt a T (by fun_prop)
        (fun t ht => max_eq_right (by linarith [hge t (le_of_lt ht)]))
    have heq : specGt a T * (cfc g a - 1) * specGt a T =
        specGt a T * cfc (fun t : ℝ => max (g t - 1) 0) a * specGt a T := by
      rw [hsplit, mul_sub, sub_mul, hkill, zero_mul, sub_zero]
    rw [heq]
    have h0 : (0 : B H) ≤ cfc (fun t : ℝ => max (g t - 1) 0) a :=
      cfc_nonneg (fun t _ => le_max_right _ _)
    have := star_left_conjugate_nonneg h0 (specGt a T)
    rwa [hp.2] at this
  have hrem : (0 : B H) ≤ (1 - specGt a T) * cfc g a * (1 - specGt a T) := by
    have h0 : (0 : B H) ≤ cfc g a := cfc_nonneg (fun t _ => hgnn t)
    have := star_left_conjugate_nonneg h0 (1 - specGt a T)
    rwa [hq.2] at this
  have htot : cfc g a - specGt a T = specGt a T * (cfc g a - 1) * specGt a T +
      (1 - specGt a T) * cfc g a * (1 - specGt a T) := by
    set p : B H := specGt a T
    have h1 : p * cfc g a * p = p * cfc g a := by
      rw [mul_assoc, ← hcomm, ← mul_assoc, hp.1]
    have h2 : (1 - p) * cfc g a * (1 - p) = cfc g a - p * cfc g a := by
      calc (1 - p) * cfc g a * (1 - p)
          = (cfc g a - p * cfc g a) * (1 - p) := by rw [sub_mul, one_mul]
        _ = (cfc g a - p * cfc g a) - (cfc g a * p - p * cfc g a * p) := by
          rw [mul_sub, mul_one, sub_mul]
        _ = cfc g a - p * cfc g a := by rw [h1, ← hcomm, sub_self, sub_zero]
    have h3 : p * (cfc g a - 1) * p = p * cfc g a - p := by
      rw [mul_sub, sub_mul, mul_one, hp.1, h1]
    rw [h3, h2]; abel
  rw [← sub_nonneg, htot]
  exact add_nonneg hsub hrem

private lemma opNorm_le_of_selfAdjoint_le {a : B H} (ha : IsSelfAdjoint a) {R : ℝ} (hR : 0 ≤ R)
    (hlo : -(R • (1 : B H)) ≤ a) (hhi : a ≤ R • (1 : B H)) :
    ‖a‖ ≤ R := by
  have hspec : ∀ t ∈ spectrum ℝ a, |t| ≤ R := by
    intro t ht
    rw [abs_le]
    have h1 : (0 : B H) ≤ R • (1 : B H) - a := sub_nonneg.mpr hhi
    have h2 : (0 : B H) ≤ a + R • (1 : B H) := by
      have := sub_nonneg.mpr hlo
      simpa [sub_neg_eq_add] using this
    have hf1 : R • (1 : B H) - a = cfc (fun s : ℝ => R - s) a := by
      rw [cfc_sub_c (f := fun _ => R) (g := fun t : ℝ => t) a continuous_const continuous_id,
        cfc_id' ℝ a, cfc_const R a, Algebra.algebraMap_eq_smul_one]
    have hf2 : a + R • (1 : B H) = cfc (fun s : ℝ => s + R) a := by
      rw [cfc_add_c (f := fun t : ℝ => t) (g := fun _ => R) a continuous_id continuous_const,
        cfc_id' ℝ a, cfc_const R a, Algebra.algebraMap_eq_smul_one]
    rw [hf1, cfc_nonneg_iff (fun s : ℝ => R - s) a] at h1
    rw [hf2, cfc_nonneg_iff (fun s : ℝ => s + R) a] at h2
    exact ⟨by linarith [h2 t ht], by linarith [h1 t ht]⟩
  have hid : a = cfc (id : ℝ → ℝ) a := (cfc_id' ℝ a).symm
  conv_lhs => rw [hid]
  exact norm_cfc_le hR (fun t ht => by simpa [Real.norm_eq_abs] using hspec t ht)

private lemma spectrum_abs_le_opNorm {a : B H} {t : ℝ} (ht : t ∈ spectrum ℝ a) : |t| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs] using (spectrum.norm_le_norm_mul_of_mem ht).trans
    (mul_le_of_le_one_right (norm_nonneg a) ContinuousLinearMap.norm_id_le)

private lemma selfAdjoint_le_opNorm {a : B H} (ha : IsSelfAdjoint a) :
    a ≤ ‖a‖ • (1 : B H) := by
  have hid : a = cfc (id : ℝ → ℝ) a := (cfc_id' ℝ a).symm
  have hrhs : ‖a‖ • (1 : B H) = cfc (fun _ : ℝ => ‖a‖) a := by
    rw [cfc_const ‖a‖ a, Algebra.algebraMap_eq_smul_one]
  conv_lhs => rw [hid]
  rw [hrhs]
  refine cfc_mono (fun t ht => ?_)
  exact le_trans (le_abs_self t) (spectrum_abs_le_opNorm ht)

private lemma neg_opNorm_le_selfAdjoint {a : B H} (ha : IsSelfAdjoint a) :
    -(‖a‖ • (1 : B H)) ≤ a := by
  have := selfAdjoint_le_opNorm ha.neg
  rw [norm_neg] at this
  exact neg_le.mp this

/-- Bilateral truncation norm bound: removing `specGt a T + specGt (-a) T` leaves norm `≤ T`. -/
private lemma bilateral_trunc_norm_le {a g : B H} (ha : IsSelfAdjoint a) (hg : IsProjection g)
    (hga : g * a = a) {T : ℝ} (hT : 0 < T) :
    let q := specGt a T + specGt (-a) T
    ‖(g - q) * a * (g - q)‖ ≤ T := by
  intro q
  have hqp : IsProjection (specGt a T) := specGt_isProj a T
  have hqm : IsProjection (specGt (-a) T) := specGt_isProj (-a) T
  have horth : specGt a T * specGt (-a) T = 0 := specGt_orth_neg ha hT
  have hq : IsProjection q := isProjection_add hqp hqm horth
  have hqpg : specGt a T * g = specGt a T := specGt_le_proj_of_supported ha hg hga hT
  have hqmg : specGt (-a) T * g = specGt (-a) T :=
    specGt_le_proj_of_supported ha.neg hg (by rw [mul_neg, hga]) hT
  have hqg : q * g = q := by rw [add_mul, hqpg, hqmg]
  have hr : IsProjection (g - q) := isProjection_sub hg hq hqg
  have horth' : specGt (-a) T * specGt a T = 0 := by
    have := congrArg star horth; simpa [hqp.2, hqm.2] using this
  have hle1 : (g - q) * (1 - specGt a T) = g - q := by
    have h0 : (g - q) * specGt a T = 0 := by
      change (g - (specGt a T + specGt (-a) T)) * specGt a T = 0
      rw [sub_mul, add_mul, proj_comm_of_le hqp hg hqpg, hqp.1, horth', add_zero, sub_self]
    rw [mul_sub, mul_one, h0, sub_zero]
  have hle1' : (1 - specGt a T) * (g - q) = g - q :=
    proj_comm_of_le hr (isProjection_one_sub hqp) hle1
  have hle2 : (g - q) * (1 - specGt (-a) T) = g - q := by
    have h0 : (g - q) * specGt (-a) T = 0 := by
      change (g - (specGt a T + specGt (-a) T)) * specGt (-a) T = 0
      rw [sub_mul, add_mul, proj_comm_of_le hqm hg hqmg, horth, hqm.1, zero_add, sub_self]
    rw [mul_sub, mul_one, h0, sub_zero]
  have hle2' : (1 - specGt (-a) T) * (g - q) = g - q :=
    proj_comm_of_le hr (isProjection_one_sub hqm) hle2
  have hhi : (g - q) * a * (g - q) ≤ T • (1 : B H) := by
    have h1 := star_left_conjugate_le_conjugate (one_sub_specGt_le ha T) (g - q)
    have hl : star (g - q) * ((1 - specGt a T) * a * (1 - specGt a T)) * (g - q) =
        (g - q) * a * (g - q) := by
      rw [hr.2]
      calc (g - q) * ((1 - specGt a T) * a * (1 - specGt a T)) * (g - q)
          = ((g - q) * (1 - specGt a T)) * a * ((1 - specGt a T) * (g - q)) := by simp [mul_assoc]
        _ = (g - q) * a * (g - q) := by rw [hle1, hle1']
    have hrr : star (g - q) * (T • (1 - specGt a T)) * (g - q) = T • (g - q) := by
      rw [hr.2, mul_smul_comm, smul_mul_assoc, hle1, hr.1]
    rw [hl, hrr] at h1
    exact le_trans h1 (smul_le_smul_of_nonneg_left
      (sub_nonneg.mp (proj_nonneg (isProjection_one_sub hr))) (le_of_lt hT))
  have hlo : -(T • (1 : B H)) ≤ (g - q) * a * (g - q) := by
    have h1 := star_left_conjugate_le_conjugate (one_sub_specGt_le ha.neg T) (g - q)
    have hl : star (g - q) * ((1 - specGt (-a) T) * (-a) * (1 - specGt (-a) T)) * (g - q) =
        -((g - q) * a * (g - q)) := by
      rw [hr.2]
      calc (g - q) * ((1 - specGt (-a) T) * (-a) * (1 - specGt (-a) T)) * (g - q)
          = ((g - q) * (1 - specGt (-a) T)) * (-a) * ((1 - specGt (-a) T) * (g - q)) := by
            simp [mul_assoc]
        _ = -((g - q) * a * (g - q)) := by rw [hle2, hle2', mul_neg, neg_mul]
    have hrr : star (g - q) * (T • (1 - specGt (-a) T)) * (g - q) = T • (g - q) := by
      rw [hr.2, mul_smul_comm, smul_mul_assoc, hle2, hr.1]
    rw [hl, hrr] at h1
    exact neg_le.mp (le_trans h1 (smul_le_smul_of_nonneg_left
      (sub_nonneg.mp (proj_nonneg (isProjection_one_sub hr))) (le_of_lt hT)))
  have hrsa : IsSelfAdjoint ((g - q) * a * (g - q)) := by
    simp [IsSelfAdjoint, hr.2, ha.star_eq, mul_assoc]
  exact opNorm_le_of_selfAdjoint_le hrsa (le_of_lt hT) hlo hhi

/-! ### Trace properties and Kaplansky's parallelogram law -/

section Trace

variable {M : StarSubalgebra ℂ (B H)} {τ : M →ₗ[ℂ] ℂ}

private lemma op_le_of_re_inner {a b : B H} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : ∀ ξ : H, (⟪a ξ, ξ⟫).re ≤ (⟪b ξ, ξ⟫).re) : a ≤ b := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hb.sub ha), fun ξ => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub]
  change 0 ≤ (⟪b ξ, ξ⟫).re - (⟪a ξ, ξ⟫).re
  linarith [h ξ]

private lemma op_re_inner_of_le {a b : B H} (hab : a ≤ b) (ξ : H) :
    (⟪a ξ, ξ⟫).re ≤ (⟪b ξ, ξ⟫).re := by
  rw [ContinuousLinearMap.le_def] at hab
  have hpos := hab.2 ξ
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub] at hpos
  change 0 ≤ (⟪b ξ, ξ⟫).re - (⟪a ξ, ξ⟫).re at hpos
  linarith

private lemma rsmul_mem_vn {S : StarSubalgebra ℂ (B H)} (r : ℝ) {a : B H} (ha : a ∈ S) :
    r • a ∈ S := by
  rw [← algebraMap_smul ℂ r a]
  exact S.smul_mem ha (algebraMap ℝ ℂ r)

omit [CompleteSpace H] in
private lemma re_inner_rsmul_left (r : ℝ) (u v : H) :
    (⟪r • u, v⟫).re = r * (⟪u, v⟫).re := by
  rw [← algebraMap_smul ℂ r u, inner_smul_left]
  change ((starRingEnd ℂ) (r : ℂ) * ⟪u, v⟫).re = r * (⟪u, v⟫).re
  rw [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma isSelfAdjoint_real_smul (r : ℝ) {a : B H} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (r • a) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, ha.star_eq]

private lemma tr_eq (τ : M →ₗ[ℂ] ℂ) {a b : B H} {ha : a ∈ M} {hb : b ∈ M} (h : a = b) :
    (τ ⟨a, ha⟩).re = (τ ⟨b, hb⟩).re :=
  congrArg (fun z : M => (τ z).re) (Subtype.ext h)

private lemma tr_nonneg (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a : B H} (ha : a ∈ M) (hpos : (0 : B H) ≤ a) :
    0 ≤ (τ ⟨a, ha⟩).re := by
  let s : B H := cfc Real.sqrt a
  have hs : s ∈ M := cfc_real_mem_vn hM Real.sqrt ha
  have hss : star s * s = a := by
    rw [(isSelfAdjoint_cfc_real Real.sqrt a).star_eq,
      ← cfc_mul_c a Real.continuous_sqrt Real.continuous_sqrt]
    have heq : Set.EqOn (fun t : ℝ => Real.sqrt t * Real.sqrt t) id (spectrum ℝ a) :=
      fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hpos ht)
    rw [cfc_congr heq, cfc_id ℝ a]
  have hsub : star (⟨s, hs⟩ : M) * ⟨s, hs⟩ = ⟨a, ha⟩ := Subtype.ext hss
  rw [← hsub]
  exact (hτ.1 ⟨s, hs⟩).1

private lemma tr_mono (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a b : B H} (ha : a ∈ M) (hb : b ∈ M) (hab : a ≤ b) :
    (τ ⟨a, ha⟩).re ≤ (τ ⟨b, hb⟩).re := by
  have h := tr_nonneg hM hτ (M.sub_mem hb ha) (sub_nonneg.mpr hab)
  have hsub : (⟨b, hb⟩ : M) - ⟨a, ha⟩ = ⟨b - a, M.sub_mem hb ha⟩ := rfl
  rw [← hsub, map_sub, Complex.sub_re] at h
  linarith

private lemma tr_add (a b : B H) (ha : a ∈ M) (hb : b ∈ M) :
    (τ ⟨a + b, M.add_mem ha hb⟩).re = (τ ⟨a, ha⟩).re + (τ ⟨b, hb⟩).re := by
  change (τ (⟨a, ha⟩ + ⟨b, hb⟩)).re = _
  rw [map_add, Complex.add_re]

private lemma tr_sub (a b : B H) (ha : a ∈ M) (hb : b ∈ M) :
    (τ ⟨a - b, M.sub_mem ha hb⟩).re = (τ ⟨a, ha⟩).re - (τ ⟨b, hb⟩).re := by
  change (τ (⟨a, ha⟩ - ⟨b, hb⟩)).re = _
  rw [map_sub, Complex.sub_re]

private lemma tr_smul_real (r : ℝ) (a : B H) (ha : a ∈ M) :
    (τ ⟨r • a, rsmul_mem_vn r ha⟩).re = r * (τ ⟨a, ha⟩).re := by
  have h : (⟨r • a, rsmul_mem_vn r ha⟩ : M) = (r : ℂ) • ⟨a, ha⟩ :=
    Subtype.ext (algebraMap_smul ℂ r a).symm
  rw [h, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma tr_comm (hτ : IsFaithfulNormalTrace M τ) {a b : B H} (ha : a ∈ M) (hb : b ∈ M) :
    (τ ⟨a * b, M.mul_mem ha hb⟩).re = (τ ⟨b * a, M.mul_mem hb ha⟩).re :=
  congrArg Complex.re (hτ.2.2.1 ⟨a, ha⟩ ⟨b, hb⟩)

private lemma tr_abs_le (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a : B H} (ha : a ∈ M) (hsa : IsSelfAdjoint a) :
    |(τ ⟨a, ha⟩).re| ≤ ‖a‖ * (τ 1).re := by
  have h1m : ‖a‖ • (1 : B H) ∈ M := by
    simpa [Complex.real_smul] using M.smul_mem M.one_mem (‖a‖ : ℂ)
  have hhi := tr_mono hM hτ ha h1m (selfAdjoint_le_opNorm hsa)
  have hlo := tr_mono hM hτ (M.neg_mem ha) h1m
    (neg_le.mp (by simpa using neg_opNorm_le_selfAdjoint hsa))
  rw [tr_smul_real ‖a‖ 1 M.one_mem] at hhi hlo
  have h1eq : (τ ⟨1, M.one_mem⟩).re = (τ 1).re := rfl
  rw [h1eq] at hhi hlo
  have hneg : (τ ⟨-a, M.neg_mem ha⟩).re = -(τ ⟨a, ha⟩).re := by
    change (τ (-⟨a, ha⟩)).re = _
    rw [map_neg, Complex.neg_re]
  rw [hneg] at hlo
  exact abs_le.mpr ⟨by linarith, hhi⟩

private lemma tr_seq_sup (hτ : IsFaithfulNormalTrace M τ)
    {p : ℕ → B H} (hpm : ∀ k, p k ∈ M) (hpp : ∀ k, IsProjection (p k))
    (hmono : ∀ ⦃i j⦄, i ≤ j → p i * p j = p i)
    {e : B H} (hem : e ∈ M) (hep : IsProjection e)
    (hub : ∀ k, p k * e = p k)
    (hlub : ∀ q : B H, q ∈ M → IsProjection q → (∀ k, p k * q = p k) → e * q = e) :
    (τ ⟨e, hem⟩).re = sSup (Set.range (fun k => (τ ⟨p k, hpm k⟩).re)) := by
  let s : Set M := Set.range (fun k => (⟨p k, hpm k⟩ : M))
  have hne : s.Nonempty := ⟨⟨p 0, hpm 0⟩, 0, rfl⟩
  have hdir : DirectedOn (fun a b : M => a * b = a) s := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨⟨p (max i j), hpm (max i j)⟩, ⟨max i j, rfl⟩, ?_, ?_⟩
    · exact Subtype.ext (hmono (le_max_left i j))
    · exact Subtype.ext (hmono (le_max_right i j))
  have hsp : ∀ a ∈ s, IsProjection a := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Subtype.ext (hpp k).1, Subtype.ext (hpp k).2⟩
  have he' : IsProjection (⟨e, hem⟩ : M) := ⟨Subtype.ext hep.1, Subtype.ext hep.2⟩
  have hub' : ∀ a ∈ s, a * ⟨e, hem⟩ = a := by
    rintro _ ⟨k, rfl⟩
    exact Subtype.ext (hub k)
  have hlub' : ∀ q : M, IsProjection q → (∀ a ∈ s, a * q = a) → (⟨e, hem⟩ : M) * q = ⟨e, hem⟩ := by
    intro q hqp hqa
    have hq' : IsProjection (q : B H) :=
      ⟨congrArg Subtype.val hqp.1, congrArg Subtype.val hqp.2⟩
    exact Subtype.ext (hlub q.1 q.2 hq' (fun k => congrArg Subtype.val (hqa _ ⟨k, rfl⟩)))
  have hres := hτ.2.2.2 s hne hdir hsp ⟨e, hem⟩ he' hub' hlub'
  have himg : ((fun a : M => (τ a).re) '' s) = Set.range (fun k => (τ ⟨p k, hpm k⟩).re) := by
    ext r
    simp [s]
  rwa [himg] at hres

private lemma tr_one_sub_iInf_eq (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {f : ℕ → B H} (hfm : ∀ k, f k ∈ M) (hfp : ∀ k, IsProjection (f k))
    (hanti : ∀ ⦃i j⦄, i ≤ j → f j * f i = f j) :
    (τ ⟨1 - projInf f, M.sub_mem M.one_mem (projInf_mem_vn hM hfm)⟩).re =
      sSup (Set.range (fun k => (τ ⟨1 - f k, M.sub_mem M.one_mem (hfm k)⟩).re)) := by
  have hsub_le : ∀ {a b : B H}, IsProjection a → IsProjection b → b * a = b →
      (1 - a) * (1 - b) = 1 - a := by
    intro a b ha hb hba
    have hab := proj_comm_of_le hb ha hba
    calc (1 - a) * (1 - b) = (1 - a) - (1 - a) * b := by rw [mul_sub, mul_one]
      _ = (1 - a) - (b - a * b) := by rw [sub_mul, one_mul]
      _ = 1 - a := by rw [hab, sub_self, sub_zero]
  refine tr_seq_sup hτ (fun k => M.sub_mem M.one_mem (hfm k))
    (fun k => isProjection_one_sub (hfp k))
    (fun i j hij => hsub_le (hfp i) (hfp j) (hanti hij))
    (M.sub_mem M.one_mem (projInf_mem_vn hM hfm))
    (isProjection_one_sub (projInf_isProj f))
    (fun k => hsub_le (hfp k) (projInf_isProj f) (projInf_le hfp k)) ?_
  intro q _ hqp hqk
  have h1q : ∀ k, (1 - q) * f k = 1 - q := by
    intro k
    have h := hsub_le hqp (isProjection_one_sub (hfp k)) (hqk k)
    have hs1 : 1 - (1 - f k) = f k := by abel
    rwa [hs1] at h
  have hle := le_projInf (isProjection_one_sub hqp) h1q hfp
  have h := hsub_le (projInf_isProj f) (isProjection_one_sub hqp) hle
  have hs2 : 1 - (1 - q) = q := by abel
  rwa [hs2] at h

/-- Kaplansky's parallelogram trace inequality: `τ(p - p ∧ q) ≤ τ(1 - q)`. -/
private lemma tr_sub_projMeet_le (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {p q : B H} (hpm : p ∈ M) (hqm : q ∈ M) (hpp : IsProjection p) (hqp : IsProjection q) :
    (τ ⟨p - projMeet p q, M.sub_mem hpm (projMeet_mem_vn hM hpm hqm)⟩).re ≤
      (τ ⟨1 - q, M.sub_mem M.one_mem hqm⟩).re := by
  let a : B H := (1 - q) * p
  have ham : a ∈ M := M.mul_mem (M.sub_mem M.one_mem hqm) hpm
  let b : B H := star a * a
  have ham' : star a ∈ M := star_mem ham
  have hbm : b ∈ M := M.mul_mem ham' ham
  have hbsa : IsSelfAdjoint b := by rw [IsSelfAdjoint]; simp [b]
  have hbnn : (0 : B H) ≤ b := star_mul_self_nonneg a
  have hrange : rangeProj b = p - projMeet p q := by
    have hr1 := isProjection_one_sub (rangeProj_isProj b)
    have hr2 := isProjection_one_sub (isProjection_sub hpp (projMeet_isProj p q)
      (projMeet_le_left hpp hqp))
    suffices h1 : 1 - rangeProj b = 1 - (p - projMeet p q) by
      have := congrArg (fun z => 1 - z) h1
      simpa using this
    have hfix : ∀ ξ : H, (1 - rangeProj b) ξ = ξ ↔ (1 - (p - projMeet p q)) ξ = ξ := by
      intro ξ
      rw [one_sub_rangeProj_fix, hbsa.star_eq]
      constructor
      · intro hb0
        have ha0 : a ξ = 0 := by
          have h0 : ⟪ξ, b ξ⟫ = 0 := by rw [hb0, inner_zero_right]
          have h1 : ⟪a ξ, a ξ⟫ = 0 := by
            rw [← ContinuousLinearMap.adjoint_inner_right]
            exact h0
          exact inner_self_eq_zero.mp h1
        have hqpξ : q (p ξ) = p ξ := by
          have : p ξ - q (p ξ) = 0 := by simpa [a, sub_mul] using ha0
          exact (sub_eq_zero.mp this).symm
        have hmξ : projMeet p q (p ξ) = p ξ := by
          rw [projMeet_fix]
          exact ⟨by change (p * p) ξ = p ξ; rw [hpp.1], hqpξ⟩
        have hmξ' : projMeet p q ξ = p ξ := by
          have hmp := proj_comm_of_le (projMeet_isProj p q) hpp (projMeet_le_left hpp hqp)
          calc projMeet p q ξ = (projMeet p q * p) ξ := by rw [projMeet_le_left hpp hqp]
            _ = projMeet p q (p ξ) := rfl
            _ = p ξ := hmξ
        simp [hmξ']
      · intro hξ
        have hpmξ : p ξ = projMeet p q ξ := by
          have : p ξ - projMeet p q ξ = 0 := by
            have h2 : ξ - (p ξ - projMeet p q ξ) = ξ := hξ
            have := congrArg (fun z => ξ - z) h2
            simpa using this
          exact sub_eq_zero.mp this
        have hqpξ : q (p ξ) = p ξ := by
          rw [hpmξ]
          have hmq := proj_comm_of_le (projMeet_isProj p q) hqp (projMeet_le_right hpp hqp)
          exact DFunLike.congr_fun hmq ξ
        have ha0 : a ξ = 0 := by simp [a, sub_mul, hqpξ]
        change (star a) (a ξ) = 0
        rw [ha0, map_zero]
    have hle1 : (1 - rangeProj b) * (1 - (p - projMeet p q)) = 1 - rangeProj b :=
      (proj_le_iff hr1 hr2).mpr (fun ξ h => (hfix ξ).mp h)
    have hle2 : (1 - (p - projMeet p q)) * (1 - rangeProj b) = 1 - (p - projMeet p q) :=
      (proj_le_iff hr2 hr1).mpr (fun ξ h => (hfix ξ).mpr h)
    exact hle1.symm.trans (proj_comm_of_le hr2 hr1 hle2)
  let ε : ℕ → ℝ := fun k => 2 / ((k : ℝ) + 1)
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  let pk : ℕ → B H := fun k => specGt b (ε k)
  have hpkm : ∀ k, pk k ∈ M := fun k => specGt_mem_vn hM hbm (ε k)
  have hpkp : ∀ k, IsProjection (pk k) := fun k => specGt_isProj b (ε k)
  have hpk_bound : ∀ k, (τ ⟨pk k, hpkm k⟩).re ≤ (τ ⟨1 - q, M.sub_mem M.one_mem hqm⟩).re := by
    intro k
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let gk : ℝ → ℝ := fun t => max 0 (min 1 (t / δ - 1))
    let hk : ℝ → ℝ := fun t => Real.sqrt (gk t / max t δ)
    have hgk_cont : Continuous gk := by fun_prop
    have hhk_cont : Continuous hk :=
      Continuous.sqrt (hgk_cont.div (continuous_id.max continuous_const)
        (fun t => ne_of_gt (lt_of_lt_of_le hδ (le_max_right t δ))))
    have hgk_nn : ∀ t, 0 ≤ gk t := fun t => le_max_left _ _
    have hgk_ge : ∀ t, ε k ≤ t → 1 ≤ gk t := by
      intro t ht
      have h2 : ε k = 2 * δ := by simp [ε, δ]; ring
      have htd : 2 ≤ t / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      exact le_trans (le_min le_rfl (by linarith)) (le_max_right _ _)
    have hle1 : pk k ≤ cfc gk b := specGt_le_cfc hbsa (ε k) hgk_cont hgk_nn hgk_ge
    let s : B H := a * cfc hk b
    have hsm : s ∈ M := M.mul_mem ham (cfc_real_mem_vn hM hk hbm)
    have hss : star s * s = cfc gk b := by
      simp only [s, star_mul, (isSelfAdjoint_cfc_real hk b).star_eq]
      have hassoc : cfc hk b * star a * (a * cfc hk b) = cfc hk b * b * cfc hk b := by
        simp [b, mul_assoc]
      rw [hassoc]
      have h1 : cfc hk b * b * cfc hk b = cfc (fun t : ℝ => hk t * t * hk t) b := by
        have hmul1 : cfc hk b * b = cfc (fun t : ℝ => hk t * t) b := by
          have := (cfc_mul_c (f := hk) (g := fun t : ℝ => t) b hhk_cont continuous_id).symm
          rwa [cfc_id' ℝ b] at this
        rw [hmul1,
          ← cfc_mul_c (f := fun t : ℝ => hk t * t) (g := hk) b
            (hhk_cont.mul continuous_id) hhk_cont]
      rw [h1]
      apply cfc_congr
      intro t _
      dsimp only [hk]
      by_cases ht : t ≤ δ
      · have htd : t / δ ≤ 1 := (div_le_one hδ).mpr ht
        have hg0 : gk t = 0 := max_eq_left (min_le_of_right_le (by linarith))
        simp [hg0]
      · have htd : δ < t := lt_of_not_ge ht
        have htpos : 0 < t := lt_trans hδ htd
        rw [max_eq_left (le_of_lt htd)]
        have hsq : Real.sqrt (gk t / t) * Real.sqrt (gk t / t) = gk t / t :=
          Real.mul_self_sqrt (div_nonneg (hgk_nn t) (le_of_lt htpos))
        calc Real.sqrt (gk t / t) * t * Real.sqrt (gk t / t)
            = (Real.sqrt (gk t / t) * Real.sqrt (gk t / t)) * t := by ring
          _ = (gk t / t) * t := by rw [hsq]
          _ = gk t := div_mul_cancel₀ _ (ne_of_gt htpos)
    have hnorm_s : ‖s‖ ≤ 1 := by
      have hsq : ‖s‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self, hss]
        exact norm_cfc_le zero_le_one (fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hgk_nn t)]
          exact max_le zero_le_one (min_le_left _ _))
      nlinarith [norm_nonneg s]
    have hss'_le : s * star s ≤ 1 - q := by
      have h1qs : (1 - q) * s = s := by
        simp only [s, a, ← mul_assoc, (isProjection_one_sub hqp).1]
      have hs1q : star s * (1 - q) = star s := by
        have := congrArg star h1qs
        simpa [(isProjection_one_sub hqp).2] using this
      refine op_le_of_re_inner (by rw [IsSelfAdjoint]; simp)
        (isProjection_one_sub hqp).2 (fun ξ => ?_)
      have h1 : (⟪(1 - q) ξ, ξ⟫).re = ‖(1 - q) ξ‖ ^ 2 := by
        rw [proj_norm_sq (isProjection_one_sub hqp), ← inner_conj_symm, Complex.conj_re]
      have h2 : (⟪(s * star s) ξ, ξ⟫).re = ‖(star s) ξ‖ ^ 2 := by
        change (⟪s (s.adjoint ξ), ξ⟫).re = _
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change (⟪(star s) ξ, (star s) ξ⟫).re = _
        rw [inner_self_eq_norm_sq_to_K]
        simp [sq]
      have h3 : ‖(star s) ξ‖ ≤ ‖(1 - q) ξ‖ := by
        rw [← hs1q]
        calc ‖(star s) ((1 - q) ξ)‖ ≤ ‖star s‖ * ‖(1 - q) ξ‖ := (star s).le_opNorm _
          _ ≤ 1 * ‖(1 - q) ξ‖ := by
            rw [norm_star]
            exact mul_le_mul_of_nonneg_right hnorm_s (norm_nonneg _)
          _ = ‖(1 - q) ξ‖ := one_mul _
      rw [h1, h2]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    calc (τ ⟨pk k, hpkm k⟩).re
        ≤ (τ ⟨cfc gk b, cfc_real_mem_vn hM gk hbm⟩).re :=
          tr_mono hM hτ (hpkm k) (cfc_real_mem_vn hM gk hbm) hle1
      _ = (τ ⟨star s * s, M.mul_mem (star_mem hsm : star s ∈ M) hsm⟩).re := tr_eq τ hss.symm
      _ = (τ ⟨s * star s, M.mul_mem hsm (star_mem hsm : star s ∈ M)⟩).re :=
          tr_comm hτ (star_mem hsm) hsm
      _ ≤ (τ ⟨1 - q, M.sub_mem M.one_mem hqm⟩).re :=
          tr_mono hM hτ (M.mul_mem hsm (star_mem hsm : star s ∈ M))
            (M.sub_mem M.one_mem hqm) hss'_le
  have hmono : ∀ ⦃i j⦄, i ≤ j → pk i * pk j = pk i := by
    intro i j hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact (hpkp i).1
    have hεij : ε j < ε i :=
      div_lt_div_of_pos_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.add_lt_add_right hlt 1)
    rw [show pk i = specGt b (ε i) from rfl, specGt, rangeProj_le_iff _ (hpkp j)]
    have hcomm_j : (1 - pk j) * cfc (fun t : ℝ => max (t - ε i) 0) b =
        cfc (fun t : ℝ => max (t - ε i) 0) b * (1 - pk j) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, specGt_comm_cfc b (ε j) _]
    have hkill : (1 - pk j) * cfc (fun t : ℝ => max (t - ε i) 0) b = 0 := by
      rw [hcomm_j]
      ext ξ
      have hmem : ∀ η : H, (1 - pk j) η = η →
          cfc (fun t : ℝ => max (t - ε i) 0) b η = 0 := by
        intro η hη
        rw [show pk j = rangeProj (cfc (fun t : ℝ => max (t - ε j) 0) b) from rfl,
          one_sub_rangeProj_fix, (isSelfAdjoint_cfc_real _ b).star_eq] at hη
        let r : ℝ → ℝ := fun t => max (t - ε i) 0 / max (t - ε j) (ε i - ε j)
        have hgap : 0 < ε i - ε j := sub_pos.mpr hεij
        have hr : Continuous r :=
          ((continuous_id.sub continuous_const).max continuous_const).div
            ((continuous_id.sub continuous_const).max continuous_const)
            (fun t => ne_of_gt (lt_of_lt_of_le hgap (le_max_right _ _)))
        have hfac : cfc (fun t : ℝ => max (t - ε i) 0) b =
            cfc r b * cfc (fun t : ℝ => max (t - ε j) 0) b := by
          rw [← cfc_mul_c b hr (by fun_prop)]
          apply cfc_congr
          intro t _
          dsimp only [r]
          by_cases ht : t ≤ ε i
          · simp [max_eq_right (sub_nonpos.mpr ht)]
          · have hti : ε i < t := lt_of_not_ge ht
            rw [max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), div_mul_cancel₀ _ (by linarith)]
        rw [hfac]
        change (cfc r b) (cfc (fun t : ℝ => max (t - ε j) 0) b η) = 0
        rw [hη, map_zero]
      rw [zero_apply]
      change (cfc (fun t : ℝ => max (t - ε i) 0) b) ((1 - pk j) ξ) = 0
      exact hmem ((1 - pk j) ξ) (DFunLike.congr_fun (isProjection_one_sub (hpkp j)).1 ξ)
    have h0 : cfc (fun t : ℝ => max (t - ε i) 0) b -
        pk j * cfc (fun t : ℝ => max (t - ε i) 0) b = 0 := by
      simpa [sub_mul] using hkill
    exact (sub_eq_zero.mp h0).symm
  have hub : ∀ k, pk k * rangeProj b = pk k := by
    intro k
    rw [show pk k = specGt b (ε k) from rfl, specGt, rangeProj_le_iff _ (rangeProj_isProj b)]
    let r : ℝ → ℝ := fun t => max (t - ε k) 0 / max t (ε k)
    have hεk := hεpos k
    have hr : Continuous r :=
      ((continuous_id.sub continuous_const).max continuous_const).div
        (continuous_id.max continuous_const)
        (fun t => ne_of_gt (lt_of_lt_of_le hεk (le_max_right _ _)))
    have hfac : cfc (fun t : ℝ => max (t - ε k) 0) b = b * cfc r b := by
      have hm := (cfc_mul_c (f := fun t : ℝ => t) (g := r) b continuous_id hr).symm
      rw [cfc_id' ℝ b] at hm
      rw [hm]
      apply cfc_congr
      intro t _
      dsimp only [r]
      by_cases ht : t ≤ ε k
      · simp [max_eq_right (sub_nonpos.mpr ht)]
      · have htk : ε k < t := lt_of_not_ge ht
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
          mul_div_cancel₀ _ (by linarith)]
    rw [hfac, ← mul_assoc, rangeProj_mul_self]
  have hlub : ∀ r : B H, r ∈ M → IsProjection r → (∀ k, pk k * r = pk k) →
      rangeProj b * r = rangeProj b := by
    intro r _ hrp hrk
    rw [rangeProj_le_iff _ hrp]
    have hfk : ∀ k, r * cfc (fun t : ℝ => max (t - ε k) 0) b =
        cfc (fun t : ℝ => max (t - ε k) 0) b := fun k =>
      (rangeProj_le_iff _ hrp).mp (hrk k)
    have hdiff : ∀ k, ‖r * b - b‖ ≤ 2 * ε k := by
      intro k
      let fk := cfc (fun t : ℝ => max (t - ε k) 0) b
      have hnb : ‖fk - b‖ ≤ ε k := by
        have heq : fk - b = cfc (fun t : ℝ => max (t - ε k) 0 - t) b := by
          have hs := (cfc_sub_c (f := fun t : ℝ => max (t - ε k) 0) (g := fun t : ℝ => t) b
            (by fun_prop) continuous_id).symm
          rwa [cfc_id' ℝ b] at hs
        rw [heq]
        refine norm_cfc_le (le_of_lt (hεpos k)) (fun t ht => ?_)
        have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg hbnn ht
        have hεk := le_of_lt (hεpos k)
        rw [Real.norm_eq_abs, abs_le]
        by_cases h : ε k ≤ t
        · rw [max_eq_left (by linarith)]; constructor <;> linarith
        · rw [max_eq_right (by linarith)]; constructor <;> linarith
      have hsplit : r * b - b = r * (b - fk) + (fk - b) := by
        rw [mul_sub, hfk k]; abel
      rw [hsplit]
      calc ‖r * (b - fk) + (fk - b)‖
          ≤ ‖r * (b - fk)‖ + ‖fk - b‖ := norm_add_le _ _
        _ ≤ ‖r‖ * ‖b - fk‖ + ‖fk - b‖ := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ε k + ε k := by
          rw [norm_sub_rev b fk]
          gcongr
          exact proj_opNorm_le_one hrp
        _ = 2 * ε k := by ring
    have h0 : ‖r * b - b‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      have hlim : Tendsto (fun k : ℕ => (4 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ge_of_tendsto' (hlim.congr (fun k => by simp [ε]; ring)) hdiff
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsup := tr_seq_sup hτ hpkm hpkp hmono (rangeProj_mem_vn hM hbm) (rangeProj_isProj b)
    hub hlub
  have heq : (τ ⟨p - projMeet p q, M.sub_mem hpm (projMeet_mem_vn hM hpm hqm)⟩).re =
      (τ ⟨rangeProj b, rangeProj_mem_vn hM hbm⟩).re := by
    congr 2
    exact Subtype.ext hrange.symm
  rw [heq, hsup]
  exact csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact hpk_bound k)

private lemma tr_one_sub_meet_le (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {p q : B H} (hpm : p ∈ M) (hqm : q ∈ M) (hpp : IsProjection p) (hqp : IsProjection q) :
    (τ ⟨1 - projMeet p q, M.sub_mem M.one_mem (projMeet_mem_vn hM hpm hqm)⟩).re ≤
      (τ ⟨1 - p, M.sub_mem M.one_mem hpm⟩).re + (τ ⟨1 - q, M.sub_mem M.one_mem hqm⟩).re := by
  have hsplit : 1 - projMeet p q = (1 - p) + (p - projMeet p q) := by abel
  have heq : (τ ⟨1 - projMeet p q, M.sub_mem M.one_mem (projMeet_mem_vn hM hpm hqm)⟩).re =
      (τ ⟨1 - p, M.sub_mem M.one_mem hpm⟩).re +
        (τ ⟨p - projMeet p q, M.sub_mem hpm (projMeet_mem_vn hM hpm hqm)⟩).re := by
    rw [← tr_add]
    congr 2
    exact Subtype.ext hsplit
  linarith [tr_sub_projMeet_le hM hτ hpm hqm hpp hqp]

/-! ### Trace-logarithm resolvent inequality -/

private noncomputable def opLog (a : B H) : B H :=
  cfc (fun t : ℝ => Real.log (max t 1)) a

private noncomputable def opShiftInv (a : B H) (s : ℝ) : B H :=
  cfc (fun t : ℝ => (s + max t 1)⁻¹) a

private lemma opShiftInv_mul_left {a : B H} (ha : IsSelfAdjoint a) (ha1 : (1 : B H) ≤ a)
    {s : ℝ} (hs : 0 ≤ s) :
    opShiftInv a s * (s • (1 : B H) + a) = 1 := by
  have hspec : ∀ t ∈ spectrum ℝ a, 1 ≤ t := by
    intro t ht
    have h0 : (0 : B H) ≤ a - 1 := sub_nonneg.mpr ha1
    have hfn : a - 1 = cfc (fun r : ℝ => r - 1) a := by
      rw [cfc_sub_c (f := fun t : ℝ => t) (g := fun _ => (1 : ℝ)) a continuous_id continuous_const,
        cfc_id' ℝ a, cfc_const_one ℝ a]
    rw [hfn, cfc_nonneg_iff (fun r : ℝ => r - 1) a] at h0
    linarith [h0 t ht]
  have hrhs : s • (1 : B H) + a = cfc (fun t : ℝ => s + t) a := by
    rw [cfc_add_c (f := fun _ => s) (g := fun t : ℝ => t) a continuous_const continuous_id,
      cfc_id' ℝ a, cfc_const s a, Algebra.algebraMap_eq_smul_one]
  have hci : Continuous (fun t : ℝ => (s + max t 1)⁻¹) :=
    Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
      (fun t => ne_of_gt (by linarith [le_max_right t 1]))
  rw [opShiftInv, hrhs,
    ← cfc_mul_c (f := fun t : ℝ => (s + max t 1)⁻¹) (g := fun t : ℝ => s + t) a
      hci (continuous_const.add continuous_id),
    ← cfc_const_one ℝ a]
  apply cfc_congr
  intro t ht
  have ht1 : 1 ≤ t := hspec t ht
  dsimp only
  rw [max_eq_left ht1, inv_mul_cancel₀ (by linarith)]

private lemma opShiftInv_mul_right {a : B H} (ha : IsSelfAdjoint a) (ha1 : (1 : B H) ≤ a)
    {s : ℝ} (hs : 0 ≤ s) :
    (s • (1 : B H) + a) * opShiftInv a s = 1 := by
  have h := congrArg star (opShiftInv_mul_left ha ha1 hs)
  have h1 : star (s • (1 : B H) + a) = s • (1 : B H) + a := by
    rw [star_add, ha.star_eq, (isSelfAdjoint_real_smul s (IsSelfAdjoint.one (B H))).star_eq]
  simpa [opShiftInv, (isSelfAdjoint_cfc_real _ a).star_eq, h1] using h

private lemma opShiftInv_nonneg (a : B H) {s : ℝ} (hs : 0 ≤ s) :
    (0 : B H) ≤ opShiftInv a s :=
  cfc_nonneg (fun t _ => inv_nonneg.mpr (by linarith [le_max_right t 1]))

private lemma opShiftInv_diff_ge {a b : B H} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hb1 : (1 : B H) ≤ b) (hba : b ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    opShiftInv a s * (a - b) * opShiftInv a s ≤ opShiftInv b s - opShiftInv a s := by
  have ha1 : (1 : B H) ≤ a := le_trans hb1 hba
  have hdiff : opShiftInv b s - opShiftInv a s =
      opShiftInv a s * (a - b) * opShiftInv b s := by
    have hmid : (s • (1 : B H) + a) - (s • (1 : B H) + b) = a - b := by abel
    calc opShiftInv b s - opShiftInv a s
        = (opShiftInv a s * (s • (1 : B H) + a)) * opShiftInv b s -
            opShiftInv a s * ((s • (1 : B H) + b) * opShiftInv b s) := by
          rw [opShiftInv_mul_left ha ha1 hs, one_mul, opShiftInv_mul_right hb hb1 hs, mul_one]
      _ = opShiftInv a s * ((s • (1 : B H) + a) - (s • (1 : B H) + b)) * opShiftInv b s := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = opShiftInv a s * (a - b) * opShiftInv b s := by rw [hmid]
  have hdiff2 : opShiftInv b s - opShiftInv a s =
      opShiftInv b s * (a - b) * opShiftInv a s := by
    have hmid : (s • (1 : B H) + a) - (s • (1 : B H) + b) = a - b := by abel
    calc opShiftInv b s - opShiftInv a s
        = opShiftInv b s * ((s • (1 : B H) + a) * opShiftInv a s) -
            (opShiftInv b s * (s • (1 : B H) + b)) * opShiftInv a s := by
          rw [opShiftInv_mul_right ha ha1 hs, mul_one, opShiftInv_mul_left hb hb1 hs, one_mul]
      _ = opShiftInv b s * ((s • (1 : B H) + a) - (s • (1 : B H) + b)) * opShiftInv a s := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = opShiftInv b s * (a - b) * opShiftInv a s := by rw [hmid]
  have hrem : (opShiftInv b s - opShiftInv a s) - opShiftInv a s * (a - b) * opShiftInv a s =
      (opShiftInv a s * (a - b)) * opShiftInv b s * ((a - b) * opShiftInv a s) := by
    calc (opShiftInv b s - opShiftInv a s) - opShiftInv a s * (a - b) * opShiftInv a s
        = opShiftInv a s * (a - b) * opShiftInv b s -
            opShiftInv a s * (a - b) * opShiftInv a s := by rw [hdiff]
      _ = opShiftInv a s * (a - b) * (opShiftInv b s - opShiftInv a s) := (mul_sub _ _ _).symm
      _ = opShiftInv a s * (a - b) * (opShiftInv b s * (a - b) * opShiftInv a s) := by
          rw [hdiff2]
      _ = (opShiftInv a s * (a - b)) * opShiftInv b s * ((a - b) * opShiftInv a s) := by
          simp [mul_assoc]
  rw [← sub_nonneg, hrem]
  have hst : star ((a - b) * opShiftInv a s) = opShiftInv a s * (a - b) := by
    dsimp only [opShiftInv]
    rw [star_mul, (isSelfAdjoint_cfc_real _ a).star_eq, (ha.sub hb).star_eq]
  rw [← hst]
  exact star_left_conjugate_nonneg (opShiftInv_nonneg b hs) ((a - b) * opShiftInv a s)

/-- Trace-logarithm lower bound via elementary Riemann sums (zero Bochner integral needed!):
for `1 ≤ b ≤ a` in `M`, `τ(a⁻¹ (a - b)) ≤ τ(log a - log b)`. -/
private lemma tr_log_psi_ge (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a b : B H} (ham : a ∈ M) (hdm : a - b ∈ M) (hba : b ≤ a)
    {R : ℝ} (hR : 1 ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ := R / (N : ℝ)
    (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
      M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re ≤
      h * ∑ k ∈ Finset.range N,
        (τ ⟨cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
          M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re := by
  intro h
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hh : 0 < h := div_pos hRpos hNpos
  let G : ℝ → ℝ := fun t =>
    (h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + max t 1)⁻¹ ^ 2) -
      ((max t 1)⁻¹ - (R + max t 1)⁻¹)
  have hG_nn : ∀ t : ℝ, 0 ≤ G t := by
    intro t
    let u : ℝ := max t 1
    have hu : 1 ≤ u := le_max_right t 1
    have hts : u⁻¹ - (R + u)⁻¹ =
        ∑ k ∈ Finset.range N, (((k : ℝ) * h + u)⁻¹ - (((k : ℝ) + 1) * h + u)⁻¹) := by
      have hsr := Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) * h + u)⁻¹) N
      have hNh : (N : ℝ) * h = R := mul_div_cancel₀ R (ne_of_gt hNpos)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, hNh] at hsr
      exact hsr.symm
    change 0 ≤ h * (∑ k ∈ Finset.range N, ((k : ℝ) * h + u)⁻¹ ^ 2) - (u⁻¹ - (R + u)⁻¹)
    rw [hts, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun k _ => ?_)
    set c : ℝ := (k : ℝ) * h + u
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one
      (by linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh)])
    have heq1 : ((k : ℝ) + 1) * h + u = c + h := by dsimp only [c]; ring
    rw [heq1]
    have hc' : 0 < c + h := add_pos hc hh
    have hdiff_inv : c⁻¹ - (c + h)⁻¹ = h / (c * (c + h)) := by field_simp; ring
    have hsq_inv : h * c⁻¹ ^ 2 = h / (c * c) := by rw [sq, ← mul_inv, div_eq_mul_inv]
    rw [hdiff_inv, hsq_inv, sub_nonneg]
    exact div_le_div_of_nonneg_left (le_of_lt hh) (mul_pos hc hc)
      (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc))
  have hG_op : (0 : B H) ≤ cfc G a := cfc_nonneg (fun t _ => hG_nn t)
  let sqd : B H := cfc Real.sqrt (a - b)
  have hsqdm : sqd ∈ M := cfc_real_mem_vn hM Real.sqrt hdm
  have hsqd2 : sqd * sqd = a - b := by
    rw [← cfc_mul_c (a - b) Real.continuous_sqrt Real.continuous_sqrt]
    have heq : Set.EqOn (fun t : ℝ => Real.sqrt t * Real.sqrt t) id (spectrum ℝ (a - b)) :=
      fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg (sub_nonneg.mpr hba) ht)
    rw [cfc_congr heq, cfc_id ℝ (a - b)]
  have hGm : cfc G a ∈ M := cfc_real_mem_vn hM G ham
  have htrG : 0 ≤ (τ ⟨cfc G a * (a - b), M.mul_mem hGm hdm⟩).re := by
    have h1 : (τ ⟨cfc G a * (a - b), M.mul_mem hGm hdm⟩).re =
        (τ ⟨sqd * cfc G a * sqd, M.mul_mem (M.mul_mem hsqdm hGm) hsqdm⟩).re :=
      (tr_eq τ (hb := M.mul_mem (M.mul_mem hGm hsqdm) hsqdm) (by rw [mul_assoc, hsqd2])).trans
        ((tr_comm hτ (M.mul_mem hGm hsqdm) hsqdm).trans (tr_eq τ (by rw [mul_assoc])))
    rw [h1]
    refine tr_nonneg hM hτ _ ?_
    have hst : star sqd = sqd := (isSelfAdjoint_cfc_real Real.sqrt (a - b)).star_eq
    have hnn := star_left_conjugate_nonneg hG_op sqd
    rwa [hst] at hnn
  have hfk : ∀ k : ℕ, Continuous (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) :=
    fun k => (Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
      (fun t => ne_of_gt (add_pos_of_nonneg_of_pos
                        (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))
                        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))).pow 2
  have hcfcG : cfc G a * (a - b) =
      h • (∑ k ∈ Finset.range N,
        cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b)) -
      cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b) := by
    have hcontS : Continuous (fun t : ℝ =>
        ∑ k ∈ Finset.range N, ((k : ℝ) * h + max t 1)⁻¹ ^ 2) :=
      continuous_finsetSum _ (fun k _ => hfk k)
    have hcontI : Continuous (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) :=
      (Continuous.inv₀ (continuous_id.max continuous_const)
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))).sub
      (Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
        (fun t => ne_of_gt (add_pos (lt_of_lt_of_le zero_lt_one hR)
          (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))))
    have hGsub := cfc_sub_c
      (f := fun t : ℝ => h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + max t 1)⁻¹ ^ 2)
      (g := fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹)
      a (continuous_const.mul hcontS) hcontI
    have hsumG : ∀ s : Finset ℕ,
        cfc (fun t : ℝ => ∑ k ∈ s, ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a =
        ∑ k ∈ s, cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [cfc_const_zero ℝ a]
      | @insert j s hjs ih =>
        have hadd := cfc_add_c
          (f := fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹ ^ 2)
          (g := fun t : ℝ => ∑ k ∈ s, ((k : ℝ) * h + max t 1)⁻¹ ^ 2)
          a (hfk j) (continuous_finsetSum _ (fun k _ => hfk k))
        have hfn : cfc (fun t : ℝ => ∑ k ∈ insert j s, ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a =
            cfc (fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹ ^ 2 +
              ∑ k ∈ s, ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a :=
          cfc_congr (fun t _ => Finset.sum_insert hjs)
        rw [hfn, Finset.sum_insert hjs]
        exact hadd.trans (by rw [ih])
    rw [show cfc G a = _ from hGsub, cfc_smul_c h a hcontS, hsumG (Finset.range N),
      sub_mul, smul_mul_assoc, Finset.sum_mul]
  have hgm : ∀ k : ℕ, cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b) ∈ M :=
    fun k => M.mul_mem (cfc_real_mem_vn hM _ ham) hdm
  have hlin2 : ∀ s : Finset ℕ,
      (τ ⟨∑ k ∈ s, cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
        M.sum_mem (fun k _ => hgm k)⟩).re =
      ∑ k ∈ s, (τ ⟨cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
        hgm k⟩).re := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (⟨∑ k ∈ (∅ : Finset ℕ),
          cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
          M.sum_mem (fun k _ => hgm k)⟩ : M) = 0 := Subtype.ext (by simp)
      rw [h0, map_zero, Complex.zero_re, Finset.sum_empty]
    | @insert j s hjs ih =>
      have hfn : (τ ⟨∑ k ∈ insert j s,
          cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
          M.sum_mem (fun k _ => hgm k)⟩).re =
          (τ ⟨cfc (fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b) +
            ∑ k ∈ s, cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b),
            M.add_mem (hgm j) (M.sum_mem (fun k _ => hgm k))⟩).re :=
        tr_eq τ (Finset.sum_insert hjs)
      rw [hfn, Finset.sum_insert hjs, tr_add _ _ (hgm j) (M.sum_mem (fun k _ => hgm k)), ih]
  have hmemS2 : ∑ k ∈ Finset.range N,
      cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹ ^ 2) a * (a - b) ∈ M :=
    M.sum_mem (fun k _ => hgm k)
  have hIm : cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b) ∈ M :=
    M.mul_mem (cfc_real_mem_vn hM _ ham) hdm
  rw [tr_eq τ (hb := M.sub_mem (rsmul_mem_vn h hmemS2) hIm) hcfcG,
    tr_sub _ _ (rsmul_mem_vn h hmemS2) hIm,
    tr_smul_real h _ hmemS2, hlin2] at htrG
  linarith

private lemma tr_log_tail_lhs (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a b : B H} (ham : a ∈ M) (hdm : a - b ∈ M) (ha : IsSelfAdjoint a)
    (hba : b ≤ a) {R : ℝ} (hR : 1 ≤ R) :
    (τ ⟨opShiftInv a 0 * (a - b), M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re -
      (1 / R) * (τ ⟨a - b, hdm⟩).re ≤
    (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
      M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let sqd : B H := cfc Real.sqrt (a - b)
  have hsqdm : sqd ∈ M := cfc_real_mem_vn hM Real.sqrt hdm
  have hsqd2 : sqd * sqd = a - b := by
    rw [← cfc_mul_c (a - b) Real.continuous_sqrt Real.continuous_sqrt]
    have heq : Set.EqOn (fun t : ℝ => Real.sqrt t * Real.sqrt t) id (spectrum ℝ (a - b)) :=
      fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg (sub_nonneg.mpr hba) ht)
    rw [cfc_congr heq, cfc_id ℝ (a - b)]
  have hci0 : Continuous (fun t : ℝ => (max t 1)⁻¹) :=
    Continuous.inv₀ (continuous_id.max continuous_const)
      (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))
  have hciR : Continuous (fun t : ℝ => (R + max t 1)⁻¹) :=
    Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
      (fun t => ne_of_gt (add_pos hRpos (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))
  have hsplit : cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b) =
      opShiftInv a 0 * (a - b) - opShiftInv a R * (a - b) := by
    have hsub := cfc_sub_c (f := fun t : ℝ => (max t 1)⁻¹) (g := fun t : ℝ => (R + max t 1)⁻¹)
      a hci0 hciR
    have h0eq : opShiftInv a 0 = cfc (fun t : ℝ => (max t 1)⁻¹) a :=
      cfc_congr (fun t _ => by rw [zero_add])
    rw [h0eq, show opShiftInv a R = cfc (fun t : ℝ => (R + max t 1)⁻¹) a from rfl,
      ← sub_mul, ← hsub]
  have hinvR_le : opShiftInv a R ≤ (1 / R) • (1 : B H) := by
    rw [← sub_nonneg]
    have hsub := cfc_sub_c (f := fun _ : ℝ => 1 / R) (g := fun t : ℝ => (R + max t 1)⁻¹)
      a continuous_const hciR
    have hrhs : (1 / R) • (1 : B H) - opShiftInv a R =
        cfc (fun t : ℝ => 1 / R - (R + max t 1)⁻¹) a := by
      rw [hsub, cfc_const (1 / R) a, Algebra.algebraMap_eq_smul_one, opShiftInv]
    rw [hrhs]
    refine cfc_nonneg (fun t _ => sub_nonneg.mpr ?_)
    rw [one_div]
    exact inv_anti₀ hRpos (by linarith [le_max_right t 1])
  have hi0m : opShiftInv a 0 ∈ M := cfc_real_mem_vn hM _ ham
  have hiRm : opShiftInv a R ∈ M := cfc_real_mem_vn hM _ ham
  have htrR : (τ ⟨opShiftInv a R * (a - b), M.mul_mem hiRm hdm⟩).re ≤
      (1 / R) * (τ ⟨a - b, hdm⟩).re := by
    have hst : star sqd = sqd := (isSelfAdjoint_cfc_real Real.sqrt (a - b)).star_eq
    have hconj : sqd * opShiftInv a R * sqd ≤ (1 / R) • (a - b) := by
      have hc0 := star_left_conjugate_le_conjugate hinvR_le sqd
      rwa [hst, mul_smul_comm, mul_one, smul_mul_assoc, hsqd2] at hc0
    have hc1 : (τ ⟨opShiftInv a R * (a - b), M.mul_mem hiRm hdm⟩).re =
        (τ ⟨sqd * opShiftInv a R * sqd, M.mul_mem (M.mul_mem hsqdm hiRm) hsqdm⟩).re :=
      (tr_eq τ (hb := M.mul_mem (M.mul_mem hiRm hsqdm) hsqdm) (by rw [mul_assoc, hsqd2])).trans
        ((tr_comm hτ (M.mul_mem hiRm hsqdm) hsqdm).trans (tr_eq τ (by rw [mul_assoc])))
    have hm := tr_mono hM hτ (M.mul_mem (M.mul_mem hsqdm hiRm) hsqdm)
      (rsmul_mem_vn (1 / R) hdm) hconj
    rw [tr_smul_real _ _ hdm] at hm
    rw [hc1]
    exact hm
  rw [tr_eq τ (hb := M.sub_mem (M.mul_mem hi0m hdm) (M.mul_mem hiRm hdm)) hsplit,
    tr_sub _ _ (M.mul_mem hi0m hdm) (M.mul_mem hiRm hdm)]
  linarith

private lemma tr_log_sub_ge (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {a b : B H} (ham : a ∈ M) (hbm : b ∈ M)
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hb1 : (1 : B H) ≤ b) (hba : b ≤ a) :
    (τ ⟨opShiftInv a 0 * (a - b), M.mul_mem (cfc_real_mem_vn hM _ ham) (M.sub_mem ham hbm)⟩).re ≤
      (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
        (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re := by
  have ha1 : (1 : B H) ≤ a := le_trans hb1 hba
  have hdm : a - b ∈ M := M.sub_mem ham hbm
  have hinv_m : ∀ {x : B H}, x ∈ M → ∀ s : ℝ, opShiftInv x s ∈ M :=
    fun hx s => cfc_real_mem_vn hM _ hx
  -- Pointwise trace inequality for every s ≥ 0
  let φ : ℝ → ℝ := fun s =>
    (τ ⟨opShiftInv b s, hinv_m hbm s⟩).re - (τ ⟨opShiftInv a s, hinv_m ham s⟩).re
  let ψ : ℝ → ℝ := fun s =>
    (τ ⟨cfc (fun t : ℝ => (s + max t 1)⁻¹ ^ 2) a * (a - b),
      M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re
  have hpt : ∀ s : ℝ, 0 ≤ s → ψ s ≤ φ s := by
    intro s hs
    have h1 := tr_mono hM hτ
      (M.mul_mem (M.mul_mem (hinv_m ham s) hdm) (hinv_m ham s))
      (M.sub_mem (hinv_m hbm s) (hinv_m ham s))
      (opShiftInv_diff_ge ha hb hb1 hba hs)
    rw [tr_sub (opShiftInv b s) (opShiftInv a s) (hinv_m hbm s) (hinv_m ham s)] at h1
    have h2 : (τ ⟨opShiftInv a s * (a - b) * opShiftInv a s,
        M.mul_mem (M.mul_mem (hinv_m ham s) hdm) (hinv_m ham s)⟩).re = ψ s := by
      rw [tr_comm hτ (M.mul_mem (hinv_m ham s) hdm) (hinv_m ham s)]
      refine tr_eq τ ?_
      dsimp only [opShiftInv]
      have hci : Continuous (fun t : ℝ => (s + max t 1)⁻¹) :=
        Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
          (fun t => ne_of_gt (by linarith [le_max_right t 1]))
      rw [← mul_assoc, ← cfc_mul_c a hci hci]
      congr 1
      apply cfc_congr
      intro t _
      ring
    linarith
  -- Integrate over [0, R] via a real continuous linear functional on `M`
  have hbound : ∀ R : ℝ, 1 ≤ R →
      (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
        M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re ≤
      (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
        (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
        (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) b,
          cfc_real_mem_vn hM _ hbm⟩).re -
        (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) a,
          cfc_real_mem_vn hM _ ham⟩).re := by
    intro R hR
    have hRpos : 0 < R := by linarith
    -- Discrete step estimate with N steps of size h = R / N
    have hdisc : ∀ N : ℕ, 1 ≤ N →
        (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
          M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re -
          (2 * R / (N : ℝ)) * ‖a - b‖ * (τ 1).re ≤
        (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
          (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) b,
            cfc_real_mem_vn hM _ hbm⟩).re -
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) a,
            cfc_real_mem_vn hM _ ham⟩).re +
          (2 * R / (N : ℝ)) * (τ 1).re := by
      intro N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
      let h : ℝ := R / N
      have hh : 0 < h := div_pos hRpos hNpos
      have hsum_le : h * ∑ k ∈ Finset.range N, ψ ((k : ℝ) * h) ≤
          h * ∑ k ∈ Finset.range N, φ ((k : ℝ) * h) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => hpt _ (by positivity))) (le_of_lt hh)
      -- Upper bound RHS Riemann sum by log integral + (R/N)*τ(1) for b and a
      have hlog_approx : ∀ (x : B H) (hxm : x ∈ M) (hxs : IsSelfAdjoint x),
          |h * ∑ k ∈ Finset.range N,
              ((τ ⟨opShiftInv x ((k : ℝ) * h), hinv_m hxm _⟩).re -
                ((k : ℝ) * h + 1)⁻¹ * (τ 1).re) -
            ((τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x,
                cfc_real_mem_vn hM _ hxm⟩).re -
              (τ ⟨opLog x, cfc_real_mem_vn hM _ hxm⟩).re)| ≤ h * (τ 1).re := by
        intro x hxm hxs
        let F : ℝ → ℝ := fun t =>
          (h * ∑ k ∈ Finset.range N, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹)) -
            (Real.log ((R + max t 1) / (R + 1)) - Real.log (max t 1))
        have hF_norm : ∀ t : ℝ, |F t| ≤ h := by
          intro t
          let u : ℝ := max t 1
          have hu : 1 ≤ u := le_max_right t 1
          have hupos : 0 < u := by linarith
          -- Telescope log((R+u)/u) = ∑_{k<N} (log(((k+1)h+u)) - log((kh+u)))
          have htel : ∀ v : ℝ, 1 ≤ v →
              Real.log (R + v) - Real.log v =
                ∑ k ∈ Finset.range N,
                  (Real.log (((k : ℝ) + 1) * h + v) - Real.log ((k : ℝ) * h + v)) := by
            intro v hv
            have := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) * h + v)) N
            have hNh : (N : ℝ) * h = R := mul_div_cancel₀ R (ne_of_gt hNpos)
            simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, hNh] at this
            exact this.symm
          have hlog_rewrite : Real.log ((R + u) / (R + 1)) - Real.log u =
              (Real.log (R + u) - Real.log u) - (Real.log (R + 1) - Real.log 1) := by
            rw [Real.log_one, sub_zero, Real.log_div (by linarith) (by linarith)]
            ring
          have hmv : ∀ (v : ℝ), 1 ≤ v →
              0 ≤ (h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + v)⁻¹) -
                (Real.log (R + v) - Real.log v) ∧
              (h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + v)⁻¹) -
                (Real.log (R + v) - Real.log v) ≤ h := by
            intro v hv
            rw [htel v hv, Finset.mul_sum, ← Finset.sum_sub_distrib]
            have hterm : ∀ k : ℕ,
                0 ≤ h * ((k : ℝ) * h + v)⁻¹ -
                  (Real.log (((k : ℝ) + 1) * h + v) - Real.log ((k : ℝ) * h + v)) ∧
                h * ((k : ℝ) * h + v)⁻¹ -
                  (Real.log (((k : ℝ) + 1) * h + v) - Real.log ((k : ℝ) * h + v)) ≤
                  h * (((k : ℝ) * h + v)⁻¹ - (((k : ℝ) + 1) * h + v)⁻¹) := by
              intro k
              set c : ℝ := (k : ℝ) * h + v
              have hc : 0 < c := by positivity
              have hc' : 0 < c + h := by positivity
              have heq1 : ((k : ℝ) + 1) * h + v = c + h := by simp [c]; ring
              rw [heq1]
              have hup : Real.log (c + h) - Real.log c ≤ h * c⁻¹ := by
                rw [← Real.log_div (ne_of_gt hc') (ne_of_gt hc)]
                have : (c + h) / c = h * c⁻¹ + 1 := by field_simp; ring
                rw [this]
                linarith [Real.log_le_sub_one_of_pos (show 0 < h * c⁻¹ + 1 by positivity)]
              have hlo : h * (c + h)⁻¹ ≤ Real.log (c + h) - Real.log c := by
                have : Real.log c - Real.log (c + h) ≤ (-h) * (c + h)⁻¹ := by
                  rw [← Real.log_div (ne_of_gt hc) (ne_of_gt hc')]
                  have hd : c / (c + h) = (-h) * (c + h)⁻¹ + 1 := by field_simp; ring
                  rw [hd]
                  have hpos : 0 < c / (c + h) := div_pos hc hc'
                  rw [hd] at hpos
                  linarith [Real.log_le_sub_one_of_pos hpos]
                linarith
              exact ⟨by linarith, by linarith⟩
            refine ⟨Finset.sum_nonneg (fun k _ => (hterm k).1), ?_⟩
            calc ∑ k ∈ Finset.range N, (h * ((k : ℝ) * h + v)⁻¹ -
                    (Real.log (((k : ℝ) + 1) * h + v) - Real.log ((k : ℝ) * h + v)))
                ≤ ∑ k ∈ Finset.range N,
                    h * (((k : ℝ) * h + v)⁻¹ - (((k : ℝ) + 1) * h + v)⁻¹) :=
                  Finset.sum_le_sum (fun k _ => (hterm k).2)
              _ = h * (v⁻¹ - (R + v)⁻¹) := by
                rw [← Finset.mul_sum]
                have hts := Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) * h + v)⁻¹) N
                have hNh : (N : ℝ) * h = R := mul_div_cancel₀ R (ne_of_gt hNpos)
                simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add,
                  hNh] at hts
                rw [hts]
              _ ≤ h * 1 := by
                apply mul_le_mul_of_nonneg_left _ (le_of_lt hh)
                have hv1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
                have hrv : 0 ≤ (R + v)⁻¹ := inv_nonneg.mpr (by linarith)
                linarith
              _ = h := mul_one h
          have hmv_u := hmv u hu
          have hmv_1 := hmv 1 le_rfl
          have hFeq : F t =
              ((h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + u)⁻¹) - (Real.log (R + u) - Real.log u)) -
              ((h * ∑ k ∈ Finset.range N, ((k : ℝ) * h + 1)⁻¹) -
                (Real.log (R + 1) - Real.log 1)) := by
            simp only [F, u, hlog_rewrite, Finset.sum_sub_distrib, mul_sub]
            ring
          rw [hFeq, abs_le]
          exact ⟨by linarith [hmv_u.1, hmv_1.2], by linarith [hmv_u.2, hmv_1.1]⟩
        have hF_tr : (τ ⟨cfc F x, cfc_real_mem_vn hM F hxm⟩).re =
            h * ∑ k ∈ Finset.range N,
              ((τ ⟨opShiftInv x ((k : ℝ) * h), hinv_m hxm _⟩).re -
                ((k : ℝ) * h + 1)⁻¹ * (τ 1).re) -
            ((τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x,
                cfc_real_mem_vn hM _ hxm⟩).re -
              (τ ⟨opLog x, cfc_real_mem_vn hM _ hxm⟩).re) := by
          have hcfcF : cfc F x =
              h • (∑ k ∈ Finset.range N,
                (opShiftInv x ((k : ℝ) * h) - ((k : ℝ) * h + 1)⁻¹ • (1 : B H))) -
              (cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x - opLog x) := by
            have hcont1 : Continuous (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) :=
              Continuous.log
                ((continuous_const.add (continuous_id.max continuous_const)).div_const _)
                (fun t => ne_of_gt (div_pos (by linarith [le_max_right t 1]) (by linarith)))
            have hcont2 : Continuous (fun t : ℝ => Real.log (max t 1)) :=
              Continuous.log (continuous_id.max continuous_const)
                (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1)))
            have hcontS : Continuous (fun t : ℝ =>
                ∑ k ∈ Finset.range N, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹)) := by
              refine continuous_finsetSum _ (fun k _ => Continuous.sub ?_ continuous_const)
              exact Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
                (fun t => ne_of_gt (add_pos_of_nonneg_of_pos
                        (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))
                        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))
            have hFsub := cfc_sub_c
              (f := fun t : ℝ =>
                h * ∑ k ∈ Finset.range N, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹))
              (g := fun t : ℝ => Real.log ((R + max t 1) / (R + 1)) - Real.log (max t 1))
              x (continuous_const.mul hcontS) (hcont1.sub hcont2)
            rw [show cfc F x = _ from hFsub,
              cfc_smul_c h x hcontS,
              cfc_sub_c x hcont1 hcont2]
            dsimp only [opShiftInv, opLog]
            congr 2
            have hsum_cfc : ∀ s : Finset ℕ,
                cfc (fun t : ℝ => ∑ k ∈ s, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹)) x =
                ∑ k ∈ s, (cfc (fun t : ℝ => ((k : ℝ) * h + max t 1)⁻¹) x -
                  ((k : ℝ) * h + 1)⁻¹ • (1 : B H)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [cfc_const_zero ℝ x]
              | @insert j s hjs ih =>
                have hcj : Continuous (fun t : ℝ =>
                    ((j : ℝ) * h + max t 1)⁻¹ - ((j : ℝ) * h + 1)⁻¹) :=
                  (Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
                    (fun t => ne_of_gt (add_pos_of_nonneg_of_pos
                        (mul_nonneg (Nat.cast_nonneg j) (le_of_lt hh))
                        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))).sub continuous_const
                have hcs : Continuous (fun t : ℝ =>
                    ∑ k ∈ s, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹)) :=
                  continuous_finsetSum _ (fun k _ =>
                    (Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
                      (fun t => ne_of_gt (add_pos_of_nonneg_of_pos
                        (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh))
                        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))).sub continuous_const)
                simp_rw [Finset.sum_insert hjs]
                have hcj1 : Continuous (fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹) :=
                  Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
                    (fun t => ne_of_gt (add_pos_of_nonneg_of_pos
                        (mul_nonneg (Nat.cast_nonneg j) (le_of_lt hh))
                        (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))
                have hadd := cfc_add_c
                  (f := fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹ - ((j : ℝ) * h + 1)⁻¹)
                  (g := fun t : ℝ =>
                    ∑ k ∈ s, (((k : ℝ) * h + max t 1)⁻¹ - ((k : ℝ) * h + 1)⁻¹)) x hcj hcs
                have hsub := cfc_sub_c
                  (f := fun t : ℝ => ((j : ℝ) * h + max t 1)⁻¹)
                  (g := fun _ : ℝ => ((j : ℝ) * h + 1)⁻¹) x hcj1 continuous_const
                exact hadd.trans (by
                  rw [ih, hsub, cfc_const _ x, Algebra.algebraMap_eq_smul_one])
            exact hsum_cfc (Finset.range N)
          have htm : ∀ k : ℕ, opShiftInv x ((k : ℝ) * h) - ((k : ℝ) * h + 1)⁻¹ • (1 : B H) ∈ M :=
            fun k => M.sub_mem (hinv_m hxm _) (rsmul_mem_vn _ M.one_mem)
          have hlin : ∀ s : Finset ℕ,
              (τ ⟨∑ k ∈ s, (opShiftInv x ((k : ℝ) * h) - ((k : ℝ) * h + 1)⁻¹ • (1 : B H)),
                M.sum_mem (fun k _ => htm k)⟩).re =
              ∑ k ∈ s, ((τ ⟨opShiftInv x ((k : ℝ) * h), hinv_m hxm _⟩).re -
                ((k : ℝ) * h + 1)⁻¹ * (τ 1).re) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              have h0 : (⟨∑ k ∈ (∅ : Finset ℕ),
                  (opShiftInv x ((k : ℝ) * h) - ((k : ℝ) * h + 1)⁻¹ • (1 : B H)),
                  M.sum_mem (fun k _ => htm k)⟩ : M) = 0 := Subtype.ext (by simp)
              rw [h0, map_zero, Complex.zero_re, Finset.sum_empty]
            | @insert j s hjs ih =>
              simp_rw [Finset.sum_insert hjs]
              rw [tr_add _ _ (htm j) (M.sum_mem (fun k _ => htm k)), ih,
                tr_sub _ _ (hinv_m hxm _) (rsmul_mem_vn _ M.one_mem),
                tr_smul_real _ _ M.one_mem]
              rfl
          have hmemS : ∑ k ∈ Finset.range N,
              (opShiftInv x ((k : ℝ) * h) - ((k : ℝ) * h + 1)⁻¹ • (1 : B H)) ∈ M :=
            M.sum_mem (fun k _ => htm k)
          have hl1m := cfc_real_mem_vn hM (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) hxm
          have hl2m := cfc_real_mem_vn hM (fun t : ℝ => Real.log (max t 1)) hxm
          rw [tr_eq τ (hb := M.sub_mem (rsmul_mem_vn h hmemS) (M.sub_mem hl1m hl2m)) hcfcF,
            tr_sub _ _ (rsmul_mem_vn h hmemS) (M.sub_mem hl1m hl2m),
            tr_smul_real h _ hmemS, hlin, tr_sub _ _ hl1m hl2m]
          rfl
        rw [← hF_tr]
        calc |(τ ⟨cfc F x, cfc_real_mem_vn hM F hxm⟩).re|
            ≤ ‖cfc F x‖ * (τ 1).re := tr_abs_le hM hτ _ (isSelfAdjoint_cfc_real F x)
          _ ≤ h * (τ 1).re := by
            gcongr
            · exact tr_nonneg hM hτ M.one_mem zero_le_one
            · exact norm_cfc_le (le_of_lt hh) (fun t _ => by rw [Real.norm_eq_abs]; exact hF_norm t)
      have hpsi_ge : (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
          M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re ≤
          h * ∑ k ∈ Finset.range N, ψ ((k : ℝ) * h) :=
        tr_log_psi_ge hM hτ ham hdm hba hR hN
      have hba_phi : h * ∑ k ∈ Finset.range N, φ ((k : ℝ) * h) =
          (h * ∑ k ∈ Finset.range N,
            ((τ ⟨opShiftInv b ((k : ℝ) * h), hinv_m hbm _⟩).re -
              ((k : ℝ) * h + 1)⁻¹ * (τ 1).re)) -
          (h * ∑ k ∈ Finset.range N,
            ((τ ⟨opShiftInv a ((k : ℝ) * h), hinv_m ham _⟩).re -
              ((k : ℝ) * h + 1)⁻¹ * (τ 1).re)) := by
        simp only [φ, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hb_ap : h * ∑ k ∈ Finset.range N,
            ((τ ⟨opShiftInv b ((k : ℝ) * h), hinv_m hbm _⟩).re - ((k : ℝ) * h + 1)⁻¹ * (τ 1).re) ≤
          ((τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) b,
              cfc_real_mem_vn hM _ hbm⟩).re -
            (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re) + h * (τ 1).re := by
        linarith [(abs_le.mp (hlog_approx b hbm hb)).2]
      have ha_ap : ((τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) a,
              cfc_real_mem_vn hM _ ham⟩).re -
            (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re) - h * (τ 1).re ≤
          h * ∑ k ∈ Finset.range N,
            ((τ ⟨opShiftInv a ((k : ℝ) * h), hinv_m ham _⟩).re -
              ((k : ℝ) * h + 1)⁻¹ * (τ 1).re) := by
        linarith [(abs_le.mp (hlog_approx a ham ha)).1]
      have h2h_eq : 2 * (h * (τ 1).re) = (2 * R / (N : ℝ)) * (τ 1).re := by dsimp only [h]; ring
      have hnn_t1 : 0 ≤ (τ 1).re := tr_nonneg hM hτ M.one_mem zero_le_one
      have hnn_err : 0 ≤ (2 * R / (N : ℝ)) * ‖a - b‖ * (τ 1).re :=
        mul_nonneg (mul_nonneg (div_nonneg (by linarith) (le_of_lt hNpos)) (norm_nonneg _)) hnn_t1
      linarith [hpsi_ge, hsum_le, hba_phi, hb_ap, ha_ap, h2h_eq, hnn_err]
    -- Pass N → ∞
    have hlimL : Tendsto (fun N : ℕ =>
        (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
          M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re -
          (2 * R / ((N + 1 : ℕ) : ℝ)) * ‖a - b‖ * (τ 1).re) atTop
        (nhds (τ ⟨cfc (fun t : ℝ => (max t 1)⁻¹ - (R + max t 1)⁻¹) a * (a - b),
          M.mul_mem (cfc_real_mem_vn hM _ ham) hdm⟩).re) := by
      have h0 : Tendsto (fun N : ℕ => (2 * R / ((N + 1 : ℕ) : ℝ)) * ‖a - b‖ * (τ 1).re)
          atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).mul
          tendsto_const_nhds).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.sub h0
    have hlimR : Tendsto (fun N : ℕ =>
        (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
          (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) b,
            cfc_real_mem_vn hM _ hbm⟩).re -
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) a,
            cfc_real_mem_vn hM _ ham⟩).re +
          (2 * R / ((N + 1 : ℕ) : ℝ)) * (τ 1).re) atTop
        (nhds ((τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
          (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) b,
            cfc_real_mem_vn hM _ hbm⟩).re -
          (τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) a,
            cfc_real_mem_vn hM _ ham⟩).re)) := by
      have h0 : Tendsto (fun N : ℕ => (2 * R / ((N + 1 : ℕ) : ℝ)) * (τ 1).re)
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).mul
          tendsto_const_nhds
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' hlimL hlimR (fun N => hdisc (N + 1) (Nat.succ_pos N))
  -- Now let R → ∞
  have htail_log : ∀ (x : B H) (hxm : x ∈ M) (R : ℝ), 1 ≤ R →
      |(τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x,
        cfc_real_mem_vn hM _ hxm⟩).re| ≤ (‖x‖ / R) * (τ 1).re := by
    intro x hxm R hR
    calc |(τ ⟨cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x,
          cfc_real_mem_vn hM _ hxm⟩).re|
        ≤ ‖cfc (fun t : ℝ => Real.log ((R + max t 1) / (R + 1))) x‖ * (τ 1).re :=
          tr_abs_le hM hτ _ (isSelfAdjoint_cfc_real _ x)
      _ ≤ (‖x‖ / R) * (τ 1).re := by
        gcongr
        · exact tr_nonneg hM hτ M.one_mem zero_le_one
        · refine norm_cfc_le (by positivity) (fun t ht => ?_)
          have h1 : 1 ≤ (R + max t 1) / (R + 1) :=
            (one_le_div (by linarith)).mpr (by linarith [le_max_right t 1])
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1)]
          have hle : Real.log ((R + max t 1) / (R + 1)) ≤ (max t 1 - 1) / (R + 1) := by
            have hd : (R + max t 1) / (R + 1) = (max t 1 - 1) / (R + 1) + 1 := by
              field_simp; ring
            rw [hd]
            have hdp : 0 < (max t 1 - 1) / (R + 1) + 1 := by rw [← hd]; linarith
            linarith [Real.log_le_sub_one_of_pos hdp]
          have htnorm : t ≤ ‖x‖ := by
            exact le_trans (le_abs_self t) (spectrum_abs_le_opNorm ht)
          have hm1 : max t 1 - 1 ≤ ‖x‖ := by
            by_cases h : 1 ≤ t
            · rw [max_eq_left h]; linarith
            · rw [max_eq_right (by linarith), sub_self]; exact norm_nonneg x
          calc Real.log ((R + max t 1) / (R + 1))
              ≤ (max t 1 - 1) / (R + 1) := hle
            _ ≤ ‖x‖ / (R + 1) := div_le_div_of_nonneg_right hm1 (by linarith)
            _ ≤ ‖x‖ / R := div_le_div_of_nonneg_left (norm_nonneg x) (by linarith) (by linarith)
  have htail_lhs : ∀ R : ℝ, 1 ≤ R → _ := fun _ hR => tr_log_tail_lhs hM hτ ham hdm ha hba hR
  have hfinal : ∀ k : ℕ,
      (τ ⟨opShiftInv a 0 * (a - b), M.mul_mem (hinv_m ham 0) hdm⟩).re -
        (1 / ((k : ℝ) + 1)) * (τ ⟨a - b, hdm⟩).re ≤
      (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
        (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
        ((‖b‖ + ‖a‖) / ((k : ℝ) + 1)) * (τ 1).re := by
    intro k
    let R : ℝ := (k : ℝ) + 1
    have hR : 1 ≤ R := by simp [R]
    have h1 := hbound R hR
    have h2 := htail_lhs R hR
    have h3 := (abs_le.mp (htail_log b hbm R hR)).2
    have h4 := (abs_le.mp (htail_log a ham R hR)).1
    have h5 : (‖b‖ / R) * (τ 1).re + (‖a‖ / R) * (τ 1).re = ((‖b‖ + ‖a‖) / R) * (τ 1).re := by
      ring
    linarith
  have hinv0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hL : Tendsto (fun k : ℕ =>
      (τ ⟨opShiftInv a 0 * (a - b), M.mul_mem (hinv_m ham 0) hdm⟩).re -
        (1 / ((k : ℝ) + 1)) * (τ ⟨a - b, hdm⟩).re) atTop
      (nhds (τ ⟨opShiftInv a 0 * (a - b), M.mul_mem (hinv_m ham 0) hdm⟩).re) := by
    have : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (τ ⟨a - b, hdm⟩).re) atTop (nhds 0) := by
      simpa [one_div] using hinv0.mul tendsto_const_nhds
    simpa using tendsto_const_nhds.sub this
  have hR' : Tendsto (fun k : ℕ =>
      (τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
        (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re +
        ((‖b‖ + ‖a‖) / ((k : ℝ) + 1)) * (τ 1).re) atTop
      (nhds ((τ ⟨opLog a, cfc_real_mem_vn hM _ ham⟩).re -
        (τ ⟨opLog b, cfc_real_mem_vn hM _ hbm⟩).re)) := by
    have : Tendsto (fun k : ℕ => ((‖b‖ + ‖a‖) / ((k : ℝ) + 1)) * (τ 1).re) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (tendsto_const_nhds (x := ‖b‖ + ‖a‖)).mul (hinv0.mul tendsto_const_nhds)
    simpa using tendsto_const_nhds.add this
  exact le_of_tendsto_of_tendsto' hL hR' hfinal

/-! ### Orthogonal-projection diagonal evaluation of `opLog` -/

private lemma opLog_one_add_orth_sum {K : ℕ} {d : ℕ → B H}
    (hdp : ∀ m < K, IsProjection (d m))
    (horth : ∀ i < K, ∀ j < K, i ≠ j → d i * d j = 0)
    {c : ℕ → ℝ} (hc : ∀ m < K, 0 ≤ c m) :
    opLog (1 + ∑ m ∈ Finset.range K, c m • d m) =
      ∑ m ∈ Finset.range K, Real.log (1 + c m) • d m := by
  let a : B H := 1 + ∑ m ∈ Finset.range K, c m • d m
  let dsum : B H := ∑ m ∈ Finset.range K, d m
  have hdsum_p : IsProjection dsum := by
    have : ∀ n ≤ K, IsProjection (∑ m ∈ Finset.range n, d m) := by
      intro n hn
      induction n with
      | zero => simp [IsProjection]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        refine isProjection_add (ih (Nat.le_of_succ_le hn)) (hdp n (Nat.lt_of_succ_le hn)) ?_
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero (fun i hi =>
          horth i (lt_trans (Finset.mem_range.mp hi) (Nat.lt_of_succ_le hn))
            n (Nat.lt_of_succ_le hn) (ne_of_lt (Finset.mem_range.mp hi)))
    exact this K le_rfl
  let e0 : B H := 1 - dsum
  have he0_p : IsProjection e0 := isProjection_one_sub hdsum_p
  have he0_orth : ∀ m < K, e0 * d m = 0 ∧ d m * e0 = 0 := by
    intro m hm
    have hdm_sum : dsum * d m = d m := by
      rw [Finset.sum_mul, Finset.sum_eq_single m]
      · exact (hdp m hm).1
      · intro i hi him
        exact horth i (Finset.mem_range.mp hi) m hm him
      · intro hm'
        exact absurd (Finset.mem_range.mpr hm) hm'
    have h1 : e0 * d m = 0 := by simp [e0, sub_mul, hdm_sum]
    have h2 : d m * e0 = 0 := by
      have := congrArg star h1
      simpa [he0_p.2, (hdp m hm).2] using this
    exact ⟨h1, h2⟩
  have hasa : IsSelfAdjoint a := by
    refine IsSelfAdjoint.add (IsSelfAdjoint.one (B H)) ?_
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [star_smul, star_trivial, (hdp m (Finset.mem_range.mp hm)).2]
  -- Direct polynomial + Stone-Weierstrass evaluation (no spectrum membership assumptions!)
  have hmul_diag : ∀ (r0 s0 : ℝ) (r s : ℕ → ℝ),
      (r0 • e0 + ∑ m ∈ Finset.range K, r m • d m) *
        (s0 • e0 + ∑ m ∈ Finset.range K, s m • d m) =
      (r0 * s0) • e0 + ∑ m ∈ Finset.range K, (r m * s m) • d m := by
    intro r0 s0 r s
    have h1 : (r0 • e0) * (∑ m ∈ Finset.range K, s m • d m) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [smul_mul_assoc, mul_smul_comm, (he0_orth m (Finset.mem_range.mp hm)).1,
        smul_zero, smul_zero]
    have h2 : (∑ m ∈ Finset.range K, r m • d m) * (s0 • e0) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero (fun m hm => ?_)
      rw [smul_mul_assoc, mul_smul_comm, (he0_orth m (Finset.mem_range.mp hm)).2,
        smul_zero, smul_zero]
    have h3 : (∑ i ∈ Finset.range K, r i • d i) * (∑ j ∈ Finset.range K, s j • d j) =
        ∑ i ∈ Finset.range K, (r i * s i) • d i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, (hdp i (Finset.mem_range.mp hi)).1, smul_smul]
      · intro j hj hji
        rw [smul_mul_assoc, mul_smul_comm,
          horth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hji.symm,
          smul_zero, smul_zero]
      · intro hi'; exact absurd hi hi'
    rw [add_mul, mul_add, mul_add, h1, h2, h3, add_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, he0_p.1, smul_smul]
  have ha_diag : a = (1 : ℝ) • e0 + ∑ m ∈ Finset.range K, (1 + c m) • d m := by
    have hone : (1 : B H) = e0 + ∑ m ∈ Finset.range K, d m := by simp [e0, dsum]
    change 1 + ∑ m ∈ Finset.range K, c m • d m = _
    conv_lhs => rw [hone]
    rw [one_smul, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => by rw [add_smul, one_smul])
  let Ψ : C(ℝ, ℝ) →⋆ₐ[ℝ] B H :=
    { toFun := fun f => f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m
      map_one' := by
        simp only [ContinuousMap.one_apply, one_smul, e0, dsum, sub_add_cancel]
      map_mul' := fun f g => (hmul_diag _ _ _ _).symm
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      commutes' := fun r => by
        have hone : e0 + ∑ m ∈ Finset.range K, d m = 1 := by simp [e0, dsum]
        change r • e0 + ∑ m ∈ Finset.range K, r • d m = algebraMap ℝ (B H) r
        rw [← Finset.smul_sum, ← smul_add, hone, Algebra.algebraMap_eq_smul_one]
      map_star' := fun f => by
        have hsd : ∀ (r : ℝ) (p : B H), IsProjection p → star (r • p) = r • p := fun r p hp => by
          rw [star_smul, star_trivial, hp.2]
        simp only [star_trivial, star_add, star_sum, hsd _ e0 he0_p]
        congr 1
        exact Finset.sum_congr rfl (fun m hm => (hsd _ _ (hdp m (Finset.mem_range.mp hm))).symm) }
  have hΨ_cont : ∀ f : ℝ → ℝ, Continuous f → cfc f a =
      f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m := by
    intro f hf
    -- Polynomial evaluation agrees: for every p : Polynomial ℝ, aeval a p = Ψ p
    have hpoly : ∀ p : Polynomial ℝ,
        Polynomial.aeval a p = p.eval 1 • e0 + ∑ m ∈ Finset.range K, p.eval (1 + c m) • d m := by
      intro p
      change Polynomial.aeval a p = Ψ ⟨fun t => p.eval t, p.continuous⟩
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        have hsum : (⟨fun t => (p + q).eval t, (p + q).continuous⟩ : C(ℝ, ℝ)) =
            ⟨fun t => p.eval t, p.continuous⟩ + ⟨fun t => q.eval t, q.continuous⟩ := by
          ext t; simp
        rw [map_add, hp, hq, hsum, map_add]
      | monomial n r =>
        have hpow : ∀ k : ℕ,
            a ^ k = Ψ ⟨fun t => t ^ k, continuous_pow k⟩ := by
          intro k
          induction k with
          | zero =>
            have hc1 : (⟨fun t : ℝ => t ^ 0, continuous_pow 0⟩ : C(ℝ, ℝ)) = 1 := by ext t; simp
            rw [pow_zero, hc1, map_one]
          | succ k ih =>
            have hcm : (⟨fun t : ℝ => t ^ (k + 1), continuous_pow (k + 1)⟩ : C(ℝ, ℝ)) =
                ⟨fun t => t ^ k, continuous_pow k⟩ * ⟨id, continuous_id⟩ := by
              ext t; simp [pow_succ]
            have hid : Ψ ⟨id, continuous_id⟩ = a := ha_diag.symm
            rw [pow_succ, ih, hcm, map_mul, hid]
        have hsm : (⟨fun t => (Polynomial.monomial n r).eval t,
            (Polynomial.monomial n r).continuous⟩ : C(ℝ, ℝ)) =
            r • ⟨fun t => t ^ n, continuous_pow n⟩ := by
          ext t; simp
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          hpow n, hsm, map_smul]
    -- Uniform polynomial approximation on [-L, L] containing spectrum ℝ a and all 1 + c m
    let L : ℝ := 1 + ‖a‖ + ∑ m ∈ Finset.range K, (1 + c m)
    have hL1 : 1 ≤ L := by
      have : 0 ≤ ∑ m ∈ Finset.range K, (1 + c m) :=
        Finset.sum_nonneg (fun m hm => by linarith [hc m (Finset.mem_range.mp hm)])
      linarith [norm_nonneg a]
    have hspecL : ∀ t ∈ spectrum ℝ a, t ∈ Set.Icc (-L) L := by
      intro t ht
      have h := abs_le.mp (spectrum_abs_le_opNorm ht)
      have hsum : 0 ≤ ∑ m ∈ Finset.range K, (1 + c m) :=
        Finset.sum_nonneg (fun m hm => by linarith [hc m (Finset.mem_range.mp hm)])
      exact ⟨by linarith, by linarith⟩
    have hcL : ∀ m < K, 1 + c m ∈ Set.Icc (-L) L := by
      intro m hm
      have hle : 1 + c m ≤ ∑ i ∈ Finset.range K, (1 + c i) :=
        Finset.single_le_sum (f := fun i => 1 + c i)
          (fun i hi => by linarith [hc i (Finset.mem_range.mp hi)])
          (Finset.mem_range.mpr hm)
      have hcm := hc m hm
      have hna := norm_nonneg a
      exact ⟨by linarith, by linarith⟩
    have h1L : (1 : ℝ) ∈ Set.Icc (-L) L := ⟨by linarith, hL1⟩
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    let Mcoeff : ℝ := 2 + (K : ℝ)
    have hMc : 0 < Mcoeff := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-L) L f hf.continuousOn
      (ε / Mcoeff) (div_pos hε hMc)
    have hpa_all : ∀ q : Polynomial ℝ,
        Polynomial.aeval a q = cfc (fun t : ℝ => q.eval t) a := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p0 q0 hp' hq' =>
        have hadd := cfc_add_c (f := fun t : ℝ => p0.eval t) (g := fun t : ℝ => q0.eval t)
          a p0.continuous q0.continuous
        rw [map_add, hp', hq', ← hadd]
        exact cfc_congr (fun t _ => (Polynomial.eval_add (p := p0) (q := q0)).symm)
      | monomial n r =>
        simp_rw [Polynomial.eval_monomial]
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          cfc_smul_c r (f := fun t : ℝ => t ^ n) a (continuous_pow n),
          cfc_pow_id (R := ℝ) a n]
    have hpa : Polynomial.aeval a p = cfc (fun t : ℝ => p.eval t) a := hpa_all p
    have hd1 : ‖cfc f a - Polynomial.aeval a p‖ ≤ ε / Mcoeff := by
      rw [hpa, ← cfc_sub_c (f := f) (g := fun t => p.eval t) a hf p.continuous]
      refine norm_cfc_le (le_of_lt (div_pos hε hMc)) (fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_of_lt (hp t (hspecL t ht))
    have hd2 : ‖Polynomial.aeval a p -
        (f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m)‖ ≤
        (1 + (K : ℝ)) * (ε / Mcoeff) := by
      rw [hpoly p]
      have hsub : (p.eval 1 • e0 + ∑ m ∈ Finset.range K, p.eval (1 + c m) • d m) -
          (f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m) =
          (p.eval 1 - f 1) • e0 +
            ∑ m ∈ Finset.range K, (p.eval (1 + c m) - f (1 + c m)) • d m := by
        simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [hsub]
      calc ‖(p.eval 1 - f 1) • e0 +
              ∑ m ∈ Finset.range K, (p.eval (1 + c m) - f (1 + c m)) • d m‖
          ≤ ‖(p.eval 1 - f 1) • e0‖ +
              ∑ m ∈ Finset.range K, ‖(p.eval (1 + c m) - f (1 + c m)) • d m‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ ε / Mcoeff + ∑ _m ∈ Finset.range K, (ε / Mcoeff) := by
          refine add_le_add ?_ (Finset.sum_le_sum (fun m hm => ?_))
          · rw [norm_smul, Real.norm_eq_abs]
            calc |p.eval 1 - f 1| * ‖e0‖ ≤ (ε / Mcoeff) * 1 :=
                mul_le_mul (le_of_lt (hp 1 h1L)) (proj_opNorm_le_one he0_p)
                  (norm_nonneg _) (by positivity)
              _ = ε / Mcoeff := mul_one _
          · rw [norm_smul, Real.norm_eq_abs]
            calc |p.eval (1 + c m) - f (1 + c m)| * ‖d m‖ ≤ (ε / Mcoeff) * 1 :=
                mul_le_mul (le_of_lt (hp _ (hcL m (Finset.mem_range.mp hm))))
                  (proj_opNorm_le_one (hdp m (Finset.mem_range.mp hm)))
                  (norm_nonneg _) (by positivity)
              _ = ε / Mcoeff := mul_one _
        _ = (1 + (K : ℝ)) * (ε / Mcoeff) := by simp [Finset.sum_const]; ring
    rw [dist_eq_norm]
    calc ‖cfc f a - (f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m)‖
        ≤ ‖cfc f a - Polynomial.aeval a p‖ +
            ‖Polynomial.aeval a p -
              (f 1 • e0 + ∑ m ∈ Finset.range K, f (1 + c m) • d m)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / Mcoeff + (1 + (K : ℝ)) * (ε / Mcoeff) := add_le_add hd1 hd2
      _ = ε := by
        have : 1 + (1 + (K : ℝ)) = Mcoeff := by simp [Mcoeff]; ring
        calc ε / Mcoeff + (1 + (K : ℝ)) * (ε / Mcoeff)
            = (1 + (1 + (K : ℝ))) * (ε / Mcoeff) := by ring
          _ = Mcoeff * (ε / Mcoeff) := by rw [this]
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hMc)
  have hlog := hΨ_cont (fun t : ℝ => Real.log (max t 1))
    (Continuous.log (continuous_id.max continuous_const)
      (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1))))
  change cfc (fun t : ℝ => Real.log (max t 1)) a = _
  rw [hlog, max_self, Real.log_one, zero_smul, zero_add]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [max_eq_left (by linarith [hc m (Finset.mem_range.mp hm)])]

/-! ### The 2×2 block spectral trace inequality -/

private lemma block_trace_pos (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {g P E Y : B H} (_hgm : g ∈ M) (hPm : P ∈ M) (hEm : E ∈ M) (hYm : Y ∈ M)
    (hgp : IsProjection g) (_hPp : IsProjection P) (hEp : IsProjection E)
    (hgPE : g = P + E) (hYs : IsSelfAdjoint Y) (hgY : g * Y = Y)
    (hEYE : ‖E * Y * E‖ ≤ 4)
    (hdom : (τ ⟨specGt (-Y) 12, specGt_mem_vn hM (M.neg_mem hYm) 12⟩).re ≤
      (τ ⟨specGt Y 12, specGt_mem_vn hM hYm 12⟩).re) :
    let q := specGt Y 12 + specGt (-Y) 12
    (1 / 6 : ℝ) * (τ ⟨q, M.add_mem (specGt_mem_vn hM hYm 12)
      (specGt_mem_vn hM (M.neg_mem hYm) 12)⟩).re ≤
    (τ ⟨q * P * q, M.mul_mem (M.mul_mem (M.add_mem (specGt_mem_vn hM hYm 12)
      (specGt_mem_vn hM (M.neg_mem hYm) 12)) hPm)
      (M.add_mem (specGt_mem_vn hM hYm 12) (specGt_mem_vn hM (M.neg_mem hYm) 12))⟩).re := by
  intro q
  let qp := specGt Y 12
  let qm := specGt (-Y) 12
  have hqpm : qp ∈ M := specGt_mem_vn hM hYm 12
  have hqmm : qm ∈ M := specGt_mem_vn hM (M.neg_mem hYm) 12
  have hqm_tot : q ∈ M := M.add_mem hqpm hqmm
  have hqpp : IsProjection qp := specGt_isProj Y 12
  have hqmp : IsProjection qm := specGt_isProj (-Y) 12
  have horth : qp * qm = 0 := specGt_orth_neg hYs (by norm_num)
  have horth' : qm * qp = 0 := by
    have := congrArg star horth; simpa [hqpp.2, hqmp.2] using this
  have hqp : IsProjection q := isProjection_add hqpp hqmp horth
  have hqpg : qp * g = qp := specGt_le_proj_of_supported hYs hgp hgY (by norm_num)
  have hqmg : qm * g = qm :=
    specGt_le_proj_of_supported hYs.neg hgp (by rw [mul_neg, hgY]) (by norm_num)
  have hqg : q * g = q := by change (qp + qm) * g = qp + qm; rw [add_mul, hqpg, hqmg]
  let F : B H := projMeet E (1 - qm)
  have hFm : F ∈ M := projMeet_mem_vn hM hEm (M.sub_mem M.one_mem hqmm)
  have hFp : IsProjection F := projMeet_isProj E (1 - qm)
  have hFE : F * E = F := projMeet_le_left hEp (isProjection_one_sub hqmp)
  have hF1qm : F * (1 - qm) = F := projMeet_le_right hEp (isProjection_one_sub hqmp)
  have hEF_tr : (τ ⟨E - F, M.sub_mem hEm hFm⟩).re ≤ (τ ⟨qm, hqmm⟩).re := by
    have h := tr_sub_projMeet_le hM hτ hEm (M.sub_mem M.one_mem hqmm) hEp
      (isProjection_one_sub hqmp)
    have hs : 1 - (1 - qm) = qm := by abel
    have heq : (τ ⟨1 - (1 - qm), M.sub_mem M.one_mem (M.sub_mem M.one_mem hqmm)⟩).re =
        (τ ⟨qm, hqmm⟩).re := tr_eq τ hs
    rwa [heq] at h
  have hqmF : qm * F = 0 := by
    have h1 := proj_comm_of_le hFp (isProjection_one_sub hqmp) hF1qm
    have : F - qm * F = F := by simpa [sub_mul] using h1
    have h2 := congrArg (fun z => F - z) this
    simpa using h2
  -- Key quadratic-form bound: for every ξ, ‖qp (F ξ)‖² ≤ (2/3) ‖ξ‖²
  have hqpF_norm : ‖qp * F‖ ^ 2 ≤ 2 / 3 := by
    have hpt : ∀ ξ : H, ‖(qp * F) ξ‖ ≤ Real.sqrt (2 / 3) * ‖ξ‖ := by
      intro ξ
      let u : H := F ξ
      have hEu : E u = u :=
        DFunLike.congr_fun (proj_comm_of_le hFp hEp hFE) ξ
      have hqmu : qm u = 0 := DFunLike.congr_fun hqmF ξ
      -- Upper bound: Re ⟪Y u, u⟫ ≤ 4 ‖u‖²
      have hhi : (⟪Y u, u⟫).re ≤ 4 * ‖u‖ ^ 2 := by
        have h1 : ⟪Y u, u⟫ = ⟪(E * Y * E) u, u⟫ := by
          change ⟪Y u, u⟫ = ⟪E (Y (E u)), u⟫
          rw [hEu, proj_inner_eq hEp, hEu]
        rw [h1]
        calc (⟪(E * Y * E) u, u⟫).re
            ≤ ‖⟪(E * Y * E) u, u⟫‖ := Complex.re_le_norm _
          _ ≤ ‖(E * Y * E) u‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ ‖E * Y * E‖ * ‖u‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right ((E * Y * E).le_opNorm u) (norm_nonneg u)
          _ ≤ 4 * ‖u‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hEYE (norm_nonneg u)) (norm_nonneg u)
          _ = 4 * ‖u‖ ^ 2 := by ring
      -- Lower bound: split u = qp u + r u where r = 1 - qp (note qm (r u) = 0 so (1-qm)(r u) = r u)
      let v1 : H := qp u
      let v0 : H := (1 - qp) u
      have hu_split : u = v1 + v0 := by simp [v1, v0]
      have hv1_pos : 12 * ‖v1‖ ^ 2 ≤ (⟪Y v1, v1⟫).re := by
        have h0 := op_re_inner_of_le (specGt_sub_nonneg hYs 12) u
        have ha : (⟪(qp * Y * qp) u, u⟫).re = (⟪Y v1, v1⟫).re := by
          change (⟪qp (Y (qp u)), u⟫).re = _
          rw [proj_inner_eq hqpp]
        have hb : (⟪((12 : ℝ) • qp) u, u⟫).re = 12 * ‖v1‖ ^ 2 := by
          change (⟪(12 : ℝ) • qp u, u⟫).re = _
          rw [re_inner_rsmul_left, proj_norm_sq hqpp, ← inner_conj_symm, Complex.conj_re]
        linarith
      have hv0_ge : -(12 * ‖v0‖ ^ 2) ≤ (⟪Y v0, v0⟫).re := by
        have hle := one_sub_specGt_le hYs.neg 12
        have h1qmv0 : (1 - qm) v0 = v0 := by
          change v0 - qm ((1 - qp) u) = v0
          have : qm ((1 - qp) u) = qm u - (qm * qp) u := by simp
          rw [this, hqmu, horth', zero_apply, sub_self, sub_zero]
        have h0 := op_re_inner_of_le hle v0
        have ha : (⟪((12 : ℝ) • (1 - qm)) v0, v0⟫).re = 12 * ‖v0‖ ^ 2 := by
          change (⟪(12 : ℝ) • (1 - qm) v0, v0⟫).re = _
          rw [h1qmv0, re_inner_rsmul_left, inner_self_eq_norm_sq_to_K]
          simp [sq]
        have hb : (⟪((1 - qm) * (-Y) * (1 - qm)) v0, v0⟫).re = -(⟪Y v0, v0⟫).re := by
          change (⟪(1 - qm) ((-Y) ((1 - qm) v0)), v0⟫).re = _
          rw [proj_inner_eq (isProjection_one_sub hqmp), h1qmv0,
            neg_apply, inner_neg_left, Complex.neg_re]
        linarith
      have hcross1 : ⟪Y v1, v0⟫ = 0 := by
        have hcomm := specGt_comm hYs 12
        have : Y v1 = qp (Y u) := by
          change (Y * qp) u = (qp * Y) u; rw [hcomm]
        rw [this, proj_inner_eq hqpp]
        have : qp v0 = 0 := by
          change (qp * (1 - qp)) u = 0; rw [mul_sub, mul_one, hqpp.1, sub_self, zero_apply]
        rw [this, inner_zero_right]
      have hcross2 : ⟪Y v0, v1⟫ = 0 := by
        rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left]
        have : (ContinuousLinearMap.adjoint Y) v1 = Y v1 := by
          change (star Y) v1 = Y v1; rw [hYs.star_eq]
        rw [this, hcross1, map_zero]
      have hexp : (⟪Y u, u⟫).re = (⟪Y v1, v1⟫).re + (⟪Y v0, v0⟫).re := by
        conv_lhs => rw [hu_split]
        simp [map_add, hcross1, hcross2]
      have hpyth : ‖u‖ ^ 2 = ‖v1‖ ^ 2 + ‖v0‖ ^ 2 := by
        have hor : ⟪v1, v0⟫ = 0 := by
          rw [proj_inner_eq hqpp]
          have : qp v0 = 0 := by
            change (qp * (1 - qp)) u = 0; rw [mul_sub, mul_one, hqpp.1, sub_self, zero_apply]
          rw [this, inner_zero_right]
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v1 v0 hor
        rw [← hu_split] at this; simpa only [sq] using this
      have hv1_sq : ‖v1‖ ^ 2 ≤ (2 / 3) * ‖ξ‖ ^ 2 := by
        have hu_le : ‖u‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (proj_norm_apply_le hFp ξ) 2
        nlinarith
      have hrt : ‖v1‖ ≤ Real.sqrt ((2 / 3) * ‖ξ‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hv1_sq
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg ξ)] at hrt
    have h1 : ‖qp * F‖ ≤ Real.sqrt (2 / 3) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hpt
    calc ‖qp * F‖ ^ 2 ≤ Real.sqrt (2 / 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hqpF_op : qp * F * qp ≤ (2 / 3 : ℝ) • qp := by
    refine op_le_of_re_inner
      (by rw [IsSelfAdjoint]; simp [hqpp.2, hFp.2, mul_assoc])
      (isSelfAdjoint_real_smul _ hqpp.2) (fun ξ => ?_)
    have ha : (⟪((2 / 3 : ℝ) • qp) ξ, ξ⟫).re = (2 / 3) * ‖qp ξ‖ ^ 2 := by
      change (⟪(2 / 3 : ℝ) • qp ξ, ξ⟫).re = _
      rw [re_inner_rsmul_left, proj_norm_sq hqpp, ← inner_conj_symm, Complex.conj_re]
    have hb : (⟪(qp * F * qp) ξ, ξ⟫).re = ‖(F * qp) ξ‖ ^ 2 := by
      change (⟪qp (F (qp ξ)), ξ⟫).re = _
      rw [proj_inner_eq hqpp, ← inner_conj_symm, Complex.conj_re, ← proj_norm_sq hFp (qp ξ)]
      rfl
    have hst : ‖F * qp‖ = ‖qp * F‖ := by
      have : star (qp * F) = F * qp := by rw [star_mul, hqpp.2, hFp.2]
      rw [← this, norm_star]
    have hc : ‖(F * qp) ξ‖ ^ 2 ≤ (2 / 3) * ‖qp ξ‖ ^ 2 := by
      have h1 : ‖(F * qp) ξ‖ ≤ ‖F * qp‖ * ‖qp ξ‖ := by
        have : (F * qp) ξ = (F * qp) (qp ξ) := by
          have hq2 : qp (qp ξ) = qp ξ := DFunLike.congr_fun hqpp.1 ξ
          change F (qp ξ) = F (qp (qp ξ)); rw [hq2]
        rw [this]
        exact (F * qp).le_opNorm (qp ξ)
      calc ‖(F * qp) ξ‖ ^ 2 ≤ (‖F * qp‖ * ‖qp ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖qp * F‖ ^ 2 * ‖qp ξ‖ ^ 2 := by rw [mul_pow, hst]
        _ ≤ (2 / 3) * ‖qp ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hqpF_norm (sq_nonneg _)
    rw [ha, hb]
    linarith
  have htr_qFq : (τ ⟨q * F * q, M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot⟩).re ≤
      (2 / 3) * (τ ⟨qp, hqpm⟩).re := by
    have hFqF : F * q * F = F * qp * F := by
      have hFqm : F * qm = 0 := by
        have := congrArg star hqmF; simpa [hqmp.2, hFp.2] using this
      change F * (qp + qm) * F = F * qp * F
      rw [mul_add, add_mul, hFqm, zero_mul, add_zero]
    calc (τ ⟨q * F * q, M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot⟩).re
        = (τ ⟨F * q * F, M.mul_mem (M.mul_mem hFm hqm_tot) hFm⟩).re := by
          rw [tr_comm hτ (M.mul_mem hqm_tot hFm) hqm_tot]
          have : q * (q * F) = q * F := by rw [← mul_assoc, hqp.1]
          have h2 : F * (q * F) = F * q * F := by rw [mul_assoc]
          calc (τ ⟨q * (q * F), M.mul_mem hqm_tot (M.mul_mem hqm_tot hFm)⟩).re
              = (τ ⟨q * F, M.mul_mem hqm_tot hFm⟩).re := tr_eq τ this
            _ = (τ ⟨F * (q * F), M.mul_mem hFm (M.mul_mem hqm_tot hFm)⟩).re := by
              have hqFF : q * F = (q * F) * F := by rw [mul_assoc, hFp.1]
              exact (tr_eq τ hqFF).trans (tr_comm hτ (M.mul_mem hqm_tot hFm) hFm)
            _ = (τ ⟨F * q * F, M.mul_mem (M.mul_mem hFm hqm_tot) hFm⟩).re := tr_eq τ h2
      _ = (τ ⟨F * qp * F, M.mul_mem (M.mul_mem hFm hqpm) hFm⟩).re := tr_eq τ hFqF
      _ = (τ ⟨qp * F * qp, M.mul_mem (M.mul_mem hqpm hFm) hqpm⟩).re := by
          calc (τ ⟨F * qp * F, M.mul_mem (M.mul_mem hFm hqpm) hFm⟩).re
              = (τ ⟨F * (F * qp), M.mul_mem hFm (M.mul_mem hFm hqpm)⟩).re :=
                tr_comm hτ (M.mul_mem hFm hqpm) hFm
            _ = (τ ⟨F * qp, M.mul_mem hFm hqpm⟩).re := tr_eq τ (by rw [← mul_assoc, hFp.1])
            _ = (τ ⟨(F * qp) * qp, M.mul_mem (M.mul_mem hFm hqpm) hqpm⟩).re :=
                tr_eq τ (by rw [mul_assoc, hqpp.1])
            _ = (τ ⟨qp * F * qp, M.mul_mem (M.mul_mem hqpm hFm) hqpm⟩).re := by
                exact (tr_comm hτ (M.mul_mem hFm hqpm) hqpm).trans (tr_eq τ (by rw [mul_assoc]))
      _ ≤ (τ ⟨(2 / 3 : ℝ) • qp, rsmul_mem_vn (2 / 3) hqpm⟩).re :=
          tr_mono hM hτ _ _ hqpF_op
      _ = (2 / 3) * (τ ⟨qp, hqpm⟩).re := tr_smul_real _ _ _
  have htr_qEFq : (τ ⟨q * (E - F) * q,
      M.mul_mem (M.mul_mem hqm_tot (M.sub_mem hEm hFm)) hqm_tot⟩).re ≤
      (τ ⟨qm, hqmm⟩).re := by
    have hEFp : IsProjection (E - F) := isProjection_sub hEp hFp hFE
    have hEFm : E - F ∈ M := M.sub_mem hEm hFm
    have hle : (E - F) * q * (E - F) ≤ E - F := by
      have hq1 : q ≤ 1 := by
        have := proj_nonneg (isProjection_one_sub hqp); exact sub_nonneg.mp this
      have := star_left_conjugate_le_conjugate hq1 (E - F)
      simpa [hEFp.2, hEFp.1, mul_assoc] using this
    calc (τ ⟨q * (E - F) * q, M.mul_mem (M.mul_mem hqm_tot hEFm) hqm_tot⟩).re
        = (τ ⟨(E - F) * q * (E - F), M.mul_mem (M.mul_mem hEFm hqm_tot) hEFm⟩).re := by
          calc (τ ⟨q * (E - F) * q, M.mul_mem (M.mul_mem hqm_tot hEFm) hqm_tot⟩).re
              = (τ ⟨q * (q * (E - F)), M.mul_mem hqm_tot (M.mul_mem hqm_tot hEFm)⟩).re :=
                tr_comm hτ (M.mul_mem hqm_tot hEFm) hqm_tot
            _ = (τ ⟨(q * (E - F)) * (E - F), M.mul_mem (M.mul_mem hqm_tot hEFm) hEFm⟩).re :=
                tr_eq τ (by rw [← mul_assoc, hqp.1, mul_assoc, hEFp.1])
            _ = (τ ⟨(E - F) * q * (E - F), M.mul_mem (M.mul_mem hEFm hqm_tot) hEFm⟩).re := by
                exact (tr_comm hτ (M.mul_mem hqm_tot hEFm) hEFm).trans (tr_eq τ (by rw [mul_assoc]))
      _ ≤ (τ ⟨E - F, hEFm⟩).re := tr_mono hM hτ _ _ hle
      _ ≤ (τ ⟨qm, hqmm⟩).re := hEF_tr
  have htr_qPq : (τ ⟨q * P * q, M.mul_mem (M.mul_mem hqm_tot hPm) hqm_tot⟩).re =
      (τ ⟨q, hqm_tot⟩).re -
        (τ ⟨q * F * q, M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot⟩).re -
        (τ ⟨q * (E - F) * q,
          M.mul_mem (M.mul_mem hqm_tot (M.sub_mem hEm hFm)) hqm_tot⟩).re := by
    have hid : q * P * q = q - q * F * q - q * (E - F) * q := by
      have hP : P = g - F - (E - F) := by rw [hgPE]; abel
      have hqgq : q * g * q = q := by rw [hqg, hqp.1]
      rw [hP, mul_sub, mul_sub, sub_mul, sub_mul, hqgq]
    have heq : (⟨q * P * q, M.mul_mem (M.mul_mem hqm_tot hPm) hqm_tot⟩ : M) =
        ⟨q - q * F * q - q * (E - F) * q,
          M.sub_mem (M.sub_mem hqm_tot (M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot))
            (M.mul_mem (M.mul_mem hqm_tot (M.sub_mem hEm hFm)) hqm_tot)⟩ :=
      Subtype.ext hid
    rw [heq, tr_sub (q - q * F * q) (q * (E - F) * q)
      (M.sub_mem hqm_tot (M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot))
      (M.mul_mem (M.mul_mem hqm_tot (M.sub_mem hEm hFm)) hqm_tot),
      tr_sub q (q * F * q) hqm_tot (M.mul_mem (M.mul_mem hqm_tot hFm) hqm_tot)]
  have htr_q : (τ ⟨q, hqm_tot⟩).re = (τ ⟨qp, hqpm⟩).re + (τ ⟨qm, hqmm⟩).re :=
    tr_add qp qm hqpm hqmm
  linarith

private lemma block_trace_ge (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {g P E Y : B H} (hgm : g ∈ M) (hPm : P ∈ M) (hEm : E ∈ M) (hYm : Y ∈ M)
    (hgp : IsProjection g) (hPp : IsProjection P) (hEp : IsProjection E)
    (hgPE : g = P + E) (hYs : IsSelfAdjoint Y) (hgY : g * Y = Y)
    (hEYE : ‖E * Y * E‖ ≤ 4) :
    let q := specGt Y 12 + specGt (-Y) 12
    (1 / 6 : ℝ) * (τ ⟨q, M.add_mem (specGt_mem_vn hM hYm 12)
      (specGt_mem_vn hM (M.neg_mem hYm) 12)⟩).re ≤
    (τ ⟨q * P * q, M.mul_mem (M.mul_mem (M.add_mem (specGt_mem_vn hM hYm 12)
      (specGt_mem_vn hM (M.neg_mem hYm) 12)) hPm)
      (M.add_mem (specGt_mem_vn hM hYm 12) (specGt_mem_vn hM (M.neg_mem hYm) 12))⟩).re := by
  by_cases hdom :
      (τ ⟨specGt (-Y) 12, specGt_mem_vn hM (M.neg_mem hYm) 12⟩).re ≤
        (τ ⟨specGt Y 12, specGt_mem_vn hM hYm 12⟩).re
  · exact block_trace_pos hM hτ hgm hPm hEm hYm hgp hPp hEp hgPE hYs hgY hEYE hdom
  · have hdom' : (τ ⟨specGt (- -Y) 12, specGt_mem_vn hM (M.neg_mem (M.neg_mem hYm)) 12⟩).re ≤
        (τ ⟨specGt (-Y) 12, specGt_mem_vn hM (M.neg_mem hYm) 12⟩).re := by
      rw [tr_eq τ (hb := specGt_mem_vn hM hYm 12) (by rw [neg_neg])]
      exact le_of_not_ge hdom
    have hEYE' : ‖E * (-Y) * E‖ ≤ 4 := by simpa [mul_neg, neg_mul, norm_neg] using hEYE
    have hres := block_trace_pos hM hτ hgm hPm hEm (M.neg_mem hYm) hgp hPp hEp hgPE
      hYs.neg (by rw [mul_neg, hgY]) hEYE' hdom'
    have hqeq : specGt (-Y) 12 + specGt (- -Y) 12 = specGt Y 12 + specGt (-Y) 12 := by
      rw [neg_neg, add_comm]
    dsimp only at hres ⊢
    have hqm1 : specGt Y 12 + specGt (-Y) 12 ∈ M :=
      M.add_mem (specGt_mem_vn hM hYm 12) (specGt_mem_vn hM (M.neg_mem hYm) 12)
    have hqm2 : specGt (-Y) 12 + specGt (- -Y) 12 ∈ M :=
      M.add_mem (specGt_mem_vn hM (M.neg_mem hYm) 12)
        (specGt_mem_vn hM (M.neg_mem (M.neg_mem hYm)) 12)
    have htr1 : (τ ⟨specGt (-Y) 12 + specGt (- -Y) 12, hqm2⟩).re =
        (τ ⟨specGt Y 12 + specGt (-Y) 12, hqm1⟩).re := tr_eq τ hqeq
    have htr2 : (τ ⟨(specGt (-Y) 12 + specGt (- -Y) 12) * P *
          (specGt (-Y) 12 + specGt (- -Y) 12),
          M.mul_mem (M.mul_mem hqm2 hPm) hqm2⟩).re =
        (τ ⟨(specGt Y 12 + specGt (-Y) 12) * P * (specGt Y 12 + specGt (-Y) 12),
          M.mul_mem (M.mul_mem hqm1 hPm) hqm1⟩).re := tr_eq τ (by rw [hqeq])
    linarith

/-! ### One-step joint logarithmic potential drop -/

private lemma compressed_dyadic_norm_le {K : ℕ} {e : ℕ → B H}
    (hep : ∀ m ≤ K, IsProjection (e m)) (hemono : ∀ m < K, e m * e (m + 1) = e m)
    (heK : e K = 1) {E y : B H} (hEp : IsProjection E)
    (hey : ∀ m ≤ K, ‖e m * y * e m‖ ≤ (2 : ℝ) ^ m)
    (hdmE : ∀ m < K, ‖(e (m + 1) - e m) * E‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ ∧
      ‖E * (e (m + 1) - e m)‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹) :
    ‖E * y * E‖ ≤ 4 := by
  let d : ℕ → B H := fun m => e (m + 1) - e m
  have hdp : ∀ m < K, IsProjection (d m) := fun m hm =>
    isProjection_sub (hep (m + 1) hm) (hep m (le_of_lt hm)) (hemono m hm)
  have htel : y = e 0 * y * e 0 +
      ∑ m ∈ Finset.range K, (d m * y * e m + e m * y * d m + d m * y * d m) := by
    have hrec : ∀ r ≤ K, e r * y * e r = e 0 * y * e 0 +
        ∑ m ∈ Finset.range r, (d m * y * e m + e m * y * d m + d m * y * d m) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih (le_of_lt hr)]
        have her : e (r + 1) = e r + d r := by simp [d]
        simp only [her, add_mul, mul_add]
        abel
    simpa [heK] using hrec K le_rfl
  have hE1 : ‖E‖ ≤ 1 := proj_opNorm_le_one hEp
  have hshell : ∀ m < K,
      ‖E * (d m * y * e m + e m * y * d m + d m * y * d m) * E‖ ≤
        3 * ((2 : ℝ)⁻¹) ^ (m + 1) := by
    intro m hm
    have hd1 : ‖d m‖ ≤ 1 := proj_opNorm_le_one (hdp m hm)
    have he1 : ‖e m‖ ≤ 1 := proj_opNorm_le_one (hep m (le_of_lt hm))
    have hdle : d m * e (m + 1) = d m := by
      simp only [d, sub_mul, (hep (m + 1) hm).1, hemono m hm]
    have hdle' : e (m + 1) * d m = d m := proj_comm_of_le (hdp m hm) (hep (m + 1) hm) hdle
    have hele : e m * e (m + 1) = e m := hemono m hm
    have hele' : e (m + 1) * e m = e m :=
      proj_comm_of_le (hep m (le_of_lt hm)) (hep (m + 1) hm) hele
    have hcomp_bound : ∀ {u v : B H}, u * e (m + 1) = u → e (m + 1) * v = v →
        ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u * y * v‖ ≤ (2 : ℝ) ^ (m + 1) := by
      intro u v hu hv hun hvn
      have hid : u * y * v = u * (e (m + 1) * y * e (m + 1)) * v := by
        calc u * y * v = (u * e (m + 1)) * y * (e (m + 1) * v) := by rw [hu, hv]
          _ = u * (e (m + 1) * y * e (m + 1)) * v := by simp only [mul_assoc]
      rw [hid]
      have h1 : ‖u * (e (m + 1) * y * e (m + 1)) * v‖ ≤
          ‖u‖ * ‖e (m + 1) * y * e (m + 1)‖ * ‖v‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      have h2 : ‖u‖ * ‖e (m + 1) * y * e (m + 1)‖ ≤ 1 * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul hun (hey (m + 1) hm) (norm_nonneg _) zero_le_one
      have h3 : ‖u‖ * ‖e (m + 1) * y * e (m + 1)‖ * ‖v‖ ≤ (1 * (2 : ℝ) ^ (m + 1)) * 1 :=
        mul_le_mul h2 hvn (norm_nonneg _) (by positivity)
      linarith
    have h42 : ((4 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ (m + 1) := by
      rw [← inv_pow, ← mul_pow]; norm_num
    have h4le1 : ((4 : ℝ) ^ (m + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hprod3 : ∀ {p q r : B H}, ‖p‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ →
        ‖q‖ ≤ (2 : ℝ) ^ (m + 1) → ‖r‖ ≤ 1 → ‖p * q * r‖ ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by
      intro p q r hp hq hr
      have h1 : ‖p * q * r‖ ≤ ‖p‖ * ‖q‖ * ‖r‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      have h2 : ‖p‖ * ‖q‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul hp hq (norm_nonneg _) (by positivity)
      have h3 : ‖p‖ * ‖q‖ * ‖r‖ ≤ (((4 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ (m + 1)) * 1 :=
        mul_le_mul h2 hr (norm_nonneg _) (by positivity)
      linarith
    have ht1 : ‖(E * d m) * (d m * y * e m) * E‖ ≤ ((2 : ℝ)⁻¹) ^ (m + 1) :=
      hprod3 (hdmE m hm).2 (hcomp_bound hdle hele' hd1 he1) hE1
    have ht2 : ‖E * (e m * y * d m) * (d m * E)‖ ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by
      have h1 : ‖E * (e m * y * d m) * (d m * E)‖ ≤
          ‖E‖ * ‖e m * y * d m‖ * ‖d m * E‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      have h2 : ‖E‖ * ‖e m * y * d m‖ ≤ 1 * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul hE1 (hcomp_bound hele hdle' he1 hd1) (norm_nonneg _) zero_le_one
      have h3 : ‖E‖ * ‖e m * y * d m‖ * ‖d m * E‖ ≤
          (1 * (2 : ℝ) ^ (m + 1)) * ((4 : ℝ) ^ (m + 1))⁻¹ :=
        mul_le_mul h2 (hdmE m hm).1 (norm_nonneg _) (by positivity)
      linarith
    have ht3 : ‖(E * d m) * (d m * y * d m) * (d m * E)‖ ≤ ((2 : ℝ)⁻¹) ^ (m + 1) :=
      hprod3 (hdmE m hm).2 (hcomp_bound hdle hdle' hd1 hd1) (le_trans (hdmE m hm).1 h4le1)
    have hdm2 : ∀ z : B H, d m * (d m * z) = d m * z := fun z => by
      rw [← mul_assoc, (hdp m hm).1]
    have hsplit : E * (d m * y * e m + e m * y * d m + d m * y * d m) * E =
        (E * d m) * (d m * y * e m) * E + E * (e m * y * d m) * (d m * E) +
          (E * d m) * (d m * y * d m) * (d m * E) := by
      simp only [mul_add, add_mul, mul_assoc, hdm2]
    rw [hsplit]
    linarith [norm_add_le_of_le (norm_add_le_of_le ht1 ht2) ht3]
  have h0 : ‖E * (e 0 * y * e 0) * E‖ ≤ 1 := by
    have h1 : ‖E * (e 0 * y * e 0) * E‖ ≤ ‖E‖ * ‖e 0 * y * e 0‖ * ‖E‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    have h2 : ‖E‖ * ‖e 0 * y * e 0‖ ≤ 1 * 1 :=
      mul_le_mul hE1 (by simpa using hey 0 (Nat.zero_le K)) (norm_nonneg _) zero_le_one
    have h3 : ‖E‖ * ‖e 0 * y * e 0‖ * ‖E‖ ≤ 1 * 1 :=
      mul_le_mul (by linarith) hE1 (norm_nonneg _) zero_le_one
    linarith
  have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ (m + 1) = 1 - ((2 : ℝ)⁻¹) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
  have hsum_le : ‖∑ m ∈ Finset.range K,
      E * (d m * y * e m + e m * y * d m + d m * y * d m) * E‖ ≤ 3 := by
    have h1 := norm_sum_le (Finset.range K)
      (fun m => E * (d m * y * e m + e m * y * d m + d m * y * d m) * E)
    have h2 : ∑ m ∈ Finset.range K,
        ‖E * (d m * y * e m + e m * y * d m + d m * y * d m) * E‖ ≤
        ∑ m ∈ Finset.range K, 3 * ((2 : ℝ)⁻¹) ^ (m + 1) :=
      Finset.sum_le_sum (fun m hm => hshell m (Finset.mem_range.mp hm))
    rw [← Finset.mul_sum, hgeom K] at h2
    linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ K by positivity]
  have hexp : E * y * E = E * (e 0 * y * e 0) * E +
      ∑ m ∈ Finset.range K, E * (d m * y * e m + e m * y * d m + d m * y * d m) * E := by
    conv_lhs => rw [htel]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hexp]
  linarith [norm_add_le_of_le h0 hsum_le]

private lemma one_step_potential_drop (hM : IsVonNeumann M) (hτ : IsFaithfulNormalTrace M τ)
    {K : ℕ} {e : ℕ → B H} (_hem : ∀ m ≤ K, e m ∈ M) (hep : ∀ m ≤ K, IsProjection (e m))
    (hemono : ∀ m < K, e m * e (m + 1) = e m) (heK : e K = 1)
    {W : B H} (hWm : W ∈ M)
    (hWdef : W = ∑ m ∈ Finset.range K, ((4 : ℝ) ^ (m + 1)) • (e (m + 1) - e m))
    {g y : B H} (hgm : g ∈ M) (hym : y ∈ M) (hgp : IsProjection g) (hys : IsSelfAdjoint y)
    (hey : ∀ m ≤ K, ‖e m * y * e m‖ ≤ (2 : ℝ) ^ m) :
    let Y := g * y * g
    let q := specGt Y 12 + specGt (-Y) 12
    (τ ⟨q, M.add_mem (specGt_mem_vn hM (M.mul_mem (M.mul_mem hgm hym) hgm) 12)
      (specGt_mem_vn hM (M.neg_mem (M.mul_mem (M.mul_mem hgm hym) hgm)) 12)⟩).re ≤
    12 * ((τ ⟨opLog (1 + W * g * W),
        cfc_real_mem_vn hM _ (M.add_mem M.one_mem (M.mul_mem (M.mul_mem hWm hgm) hWm))⟩).re -
      (τ ⟨opLog (1 + W * (g - q) * W),
        cfc_real_mem_vn hM _ (M.add_mem M.one_mem (M.mul_mem (M.mul_mem hWm
          (M.sub_mem hgm (M.add_mem (specGt_mem_vn hM (M.mul_mem (M.mul_mem hgm hym) hgm) 12)
            (specGt_mem_vn hM
              (M.neg_mem (M.mul_mem (M.mul_mem hgm hym) hgm)) 12)))) hWm))⟩).re) := by
  intro Y q
  let d : ℕ → B H := fun m => e (m + 1) - e m
  have hdp : ∀ m < K, IsProjection (d m) := fun m hm =>
    isProjection_sub (hep (m + 1) hm) (hep m (le_of_lt hm)) (hemono m hm)
  have hmono_all : ∀ ⦃i j⦄, i ≤ j → j ≤ K → e i * e j = e i := by
    intro i j hij hjK
    induction j with
    | zero =>
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
      exact (hep 0 hjK).1
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact (hep (j + 1) hjK).1
      · have h1 := ih (Nat.lt_succ_iff.mp hlt) (le_of_lt hjK)
        have h2 := hemono j hjK
        calc e i * e (j + 1) = (e i * e j) * e (j + 1) := by rw [h1]
          _ = e i * (e j * e (j + 1)) := by rw [mul_assoc]
          _ = e i * e j := by rw [h2]
          _ = e i := h1
  have hdorth : ∀ i < K, ∀ j < K, i ≠ j → d i * d j = 0 := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : e (i + 1) * e j = e (i + 1) := hmono_all hlt (le_of_lt hj)
      have h2 : e (i + 1) * e (j + 1) = e (i + 1) :=
        hmono_all (Nat.succ_le_of_lt (lt_trans hlt (Nat.lt_succ_self j))) hj
      have h3 : e i * e j = e i := hmono_all (le_of_lt hlt) (le_of_lt hj)
      have h4 : e i * e (j + 1) = e i := hmono_all (le_of_lt (lt_trans hlt (Nat.lt_succ_self j))) hj
      simp only [d, sub_mul, mul_sub, h1, h2, h3, h4, sub_self]
    · have h1 : e (j + 1) * e i = e (j + 1) := hmono_all hgt (le_of_lt hi)
      have h2 : e (j + 1) * e (i + 1) = e (j + 1) :=
        hmono_all (Nat.succ_le_of_lt (lt_trans hgt (Nat.lt_succ_self i))) hi
      have h3 : e j * e i = e j := hmono_all (le_of_lt hgt) (le_of_lt hi)
      have h4 : e j * e (i + 1) = e j := hmono_all (le_of_lt (lt_trans hgt (Nat.lt_succ_self i))) hi
      have hji : d j * d i = 0 := by simp only [d, sub_mul, mul_sub, h1, h2, h3, h4, sub_self]
      have := congrArg star hji
      simpa [(hdp i hi).2, (hdp j hj).2] using this
  have hWs : IsSelfAdjoint W := by
    rw [hWdef, IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [star_smul, star_trivial, (hdp m (Finset.mem_range.mp hm)).2]
  have hW2 : W * W = ∑ m ∈ Finset.range K, ((16 : ℝ) ^ (m + 1)) • d m := by
    rw [hWdef, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, (hdp i (Finset.mem_range.mp hi)).1, smul_smul, ← mul_pow]
      norm_num
    · intro j hj hji
      rw [smul_mul_assoc, mul_smul_comm,
        hdorth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hji.symm,
        smul_zero, smul_zero]
    · intro hi'; exact absurd hi hi'
  have hYm : Y ∈ M := M.mul_mem (M.mul_mem hgm hym) hgm
  have hYs : IsSelfAdjoint Y := by
    simp only [Y, IsSelfAdjoint, star_mul, hgp.2, hys.star_eq, mul_assoc]
  have hgY : g * Y = Y := by simp only [Y, ← mul_assoc, hgp.1]
  have hqm : q ∈ M := M.add_mem (specGt_mem_vn hM hYm 12) (specGt_mem_vn hM (M.neg_mem hYm) 12)
  have hqp : IsProjection q :=
    isProjection_add (specGt_isProj Y 12) (specGt_isProj (-Y) 12)
      (specGt_orth_neg hYs (by norm_num))
  have hqg : q * g = q := by
    change (specGt Y 12 + specGt (-Y) 12) * g = _
    rw [add_mul, specGt_le_proj_of_supported hYs hgp hgY (by norm_num),
      specGt_le_proj_of_supported hYs.neg hgp (by rw [mul_neg, hgY]) (by norm_num)]
  have hgq : g * q = q := proj_comm_of_le hqp hgp hqg
  have hgnp : IsProjection (g - q) := isProjection_sub hgp hqp hqg
  -- Apply trace-log inequality to A = 1 + W g W and B = 1 + W (g - q) W
  let A : B H := 1 + W * g * W
  let Bop : B H := 1 + W * (g - q) * W
  have hAm : A ∈ M := M.add_mem M.one_mem (M.mul_mem (M.mul_mem hWm hgm) hWm)
  have hBm : Bop ∈ M := M.add_mem M.one_mem (M.mul_mem (M.mul_mem hWm (M.sub_mem hgm hqm)) hWm)
  have hAs : IsSelfAdjoint A :=
    (IsSelfAdjoint.one (R := B H)).add (by simp [IsSelfAdjoint, hWs.star_eq, hgp.2, mul_assoc])
  have hBs : IsSelfAdjoint Bop :=
    (IsSelfAdjoint.one (R := B H)).add (by simp [IsSelfAdjoint, hWs.star_eq, hgnp.2, mul_assoc])
  have hB1 : (1 : B H) ≤ Bop := by
    have : (0 : B H) ≤ W * (g - q) * W := by
      have := star_left_conjugate_nonneg (proj_nonneg hgnp) W
      simpa [hWs.star_eq, mul_assoc] using this
    exact le_add_of_nonneg_right this
  have hBA : Bop ≤ A := by
    have hdiff : A - Bop = W * q * W := by simp [A, Bop, mul_sub, sub_mul]
    rw [← sub_nonneg, hdiff]
    have := star_left_conjugate_nonneg (proj_nonneg hqp) W
    simpa [hWs.star_eq, mul_assoc] using this
  have hlog_ge := tr_log_sub_ge hM hτ hAm hBm hAs hBs hB1 hBA
  -- Identify U = W g, T = U* U = g W² g, D = T (1 + T)⁻¹, P = specGt T 1, E = g - P
  let U : B H := W * g
  let Top : B H := g * (W * W) * g
  have hTm : Top ∈ M := M.mul_mem (M.mul_mem hgm (M.mul_mem hWm hWm)) hgm
  have hTs : IsSelfAdjoint Top := by
    simp only [Top, IsSelfAdjoint, star_mul, hgp.2, hWs.star_eq, mul_assoc]
  have hTnn : (0 : B H) ≤ Top := by
    have hst : star U * U = Top := by simp [U, Top, hgp.2, hWs.star_eq, mul_assoc]
    rw [← hst]
    exact star_mul_self_nonneg U
  have hgT : g * Top = Top := by simp only [Top, ← mul_assoc, hgp.1]
  have h1Ts : IsSelfAdjoint (1 + Top) := (IsSelfAdjoint.one (R := B H)).add hTs
  have h1T1 : (1 : B H) ≤ 1 + Top := le_add_of_nonneg_right hTnn
  let D : B H := g * W * opShiftInv A 0 * W * g
  have hDm : D ∈ M :=
    M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem hgm hWm) (cfc_real_mem_vn hM _ hAm)) hWm) hgm
  have hD_eq : D = Top * opShiftInv (1 + Top) 0 := by
    have hinter : opShiftInv A 0 * (W * g) = (W * g) * opShiftInv (1 + Top) 0 := by
      have hmid : (W * g) * (1 + Top) = A * (W * g) := by
        simp only [A, Top, mul_add, add_mul, mul_one, one_mul, mul_assoc]
        simp only [← mul_assoc, hgp.1]
      have h1 : opShiftInv A 0 * (W * g) * (1 + Top) = W * g := by
        rw [mul_assoc, hmid, ← mul_assoc]
        have := opShiftInv_mul_left hAs (le_trans hB1 hBA) le_rfl
        simp only [zero_smul, zero_add] at this
        rw [this, one_mul]
      calc opShiftInv A 0 * (W * g)
          = opShiftInv A 0 * (W * g) * ((1 + Top) * opShiftInv (1 + Top) 0) := by
            have := opShiftInv_mul_right h1Ts h1T1 le_rfl
            simp only [zero_smul, zero_add] at this
            rw [this, mul_one]
        _ = (opShiftInv A 0 * (W * g) * (1 + Top)) * opShiftInv (1 + Top) 0 := by
            simp only [mul_assoc]
        _ = (W * g) * opShiftInv (1 + Top) 0 := by rw [h1]
    calc D = (g * W) * (opShiftInv A 0 * (W * g)) := by simp [D, mul_assoc]
      _ = (g * W) * ((W * g) * opShiftInv (1 + Top) 0) := by rw [hinter]
      _ = Top * opShiftInv (1 + Top) 0 := by simp [Top, mul_assoc]
  have hD_cfc : D = cfc (fun t : ℝ => max t 0 / (1 + max t 0)) Top := by
    rw [hD_eq]
    have hinv_comp : opShiftInv (1 + Top) 0 = cfc (fun t : ℝ => (1 + max t 0)⁻¹) Top := by
      dsimp [opShiftInv]
      have h1T : 1 + Top = cfc (fun t : ℝ => 1 + t) Top := by
        rw [cfc_add_c (f := fun _ => (1 : ℝ)) (g := fun t : ℝ => t)
            Top continuous_const continuous_id,
          cfc_id' ℝ Top, cfc_const_one ℝ Top]
      have hcg : Continuous (fun s : ℝ => (0 + max s 1)⁻¹) :=
        Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
          (fun s => ne_of_gt (by linarith [le_max_right s 1]))
      conv_lhs => rw [h1T]
      rw [← cfc_comp' (fun s : ℝ => (0 + max s 1)⁻¹) (fun t : ℝ => 1 + t) Top
        hcg.continuousOn (continuous_const.add continuous_id).continuousOn hTs]
      apply cfc_congr
      intro t _
      have : max (1 + t) 1 = 1 + max t 0 := by
        by_cases h : 0 ≤ t
        · rw [max_eq_left (by linarith), max_eq_left h]
        · rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero]
      dsimp only
      rw [zero_add, this]
    rw [hinv_comp]
    have hci0 : Continuous (fun t : ℝ => (1 + max t 0)⁻¹) :=
      Continuous.inv₀ (continuous_const.add (continuous_id.max continuous_const))
        (fun t => ne_of_gt (by linarith [le_max_right t 0]))
    have hm := (cfc_mul_c (f := fun t : ℝ => t) (g := fun t : ℝ => (1 + max t 0)⁻¹) Top
      continuous_id hci0).symm
    rw [cfc_id' ℝ Top] at hm
    rw [hm]
    apply cfc_congr
    intro t ht
    have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg hTnn ht
    simp [max_eq_left htnn, div_eq_mul_inv]
  have htr_qDq : (τ ⟨q * D * q, M.mul_mem (M.mul_mem hqm hDm) hqm⟩).re =
      (τ ⟨opShiftInv A 0 * (A - Bop),
        M.mul_mem (cfc_real_mem_vn hM _ hAm) (M.sub_mem hAm hBm)⟩).re := by
    have hdiff : A - Bop = (W * g * q) * (q * g * W) := by
      have h1 : A - Bop = W * q * W := by simp [A, Bop, mul_sub, sub_mul]
      rw [h1]
      simp only [mul_assoc, hgq]
      have : q * (q * (g * W)) = q * W := by rw [← mul_assoc, hqp.1, ← mul_assoc, hqg]
      rw [this]
    have hqDq : q * D * q = (q * g * W) * (opShiftInv A 0 * (W * g * q)) := by
      simp [D, mul_assoc]
    have hm1 : q * g * W ∈ M := M.mul_mem (M.mul_mem hqm hgm) hWm
    have hm2 : opShiftInv A 0 * (W * g * q) ∈ M :=
      M.mul_mem (cfc_real_mem_vn hM _ hAm) (M.mul_mem (M.mul_mem hWm hgm) hqm)
    calc (τ ⟨q * D * q, M.mul_mem (M.mul_mem hqm hDm) hqm⟩).re
        = (τ ⟨(q * g * W) * (opShiftInv A 0 * (W * g * q)), M.mul_mem hm1 hm2⟩).re := tr_eq τ hqDq
      _ = (τ ⟨(opShiftInv A 0 * (W * g * q)) * (q * g * W), M.mul_mem hm2 hm1⟩).re :=
          tr_comm hτ hm1 hm2
      _ = (τ ⟨opShiftInv A 0 * (A - Bop),
            M.mul_mem (cfc_real_mem_vn hM _ hAm) (M.sub_mem hAm hBm)⟩).re :=
              tr_eq τ (by rw [hdiff, mul_assoc])
  let P : B H := specGt Top 1
  let E : B H := g - P
  have hPm : P ∈ M := specGt_mem_vn hM hTm 1
  have hEm : E ∈ M := M.sub_mem hgm hPm
  have hPp : IsProjection P := specGt_isProj Top 1
  have hPg : P * g = P := specGt_le_proj_of_supported hTs hgp hgT zero_lt_one
  have hEp : IsProjection E := isProjection_sub hgp hPp hPg
  have hgPE : g = P + E := by simp [E]
  -- P ≤ 2 D
  have hP_le_2D : P ≤ (2 : ℝ) • D := by
    have h2D : (2 : ℝ) • D = cfc (fun t : ℝ => 2 * (max t 0 / (1 + max t 0))) Top := by
      rw [hD_cfc, ← cfc_smul_c 2 (f := fun t : ℝ => max t 0 / (1 + max t 0)) Top
        ((continuous_id.max continuous_const).div
          (continuous_const.add (continuous_id.max continuous_const))
          (fun t => ne_of_gt (by linarith [le_max_right t 0])))]
    rw [h2D]
    refine specGt_le_cfc hTs 1
      (continuous_const.mul ((continuous_id.max continuous_const).div
        (continuous_const.add (continuous_id.max continuous_const))
        (fun t => ne_of_gt (by linarith [le_max_right t 0]))))
      (fun t => by positivity) (fun t ht => ?_)
    rw [max_eq_left (by linarith), mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  have htr_qPq_le : (τ ⟨q * P * q, M.mul_mem (M.mul_mem hqm hPm) hqm⟩).re ≤
      2 * (τ ⟨q * D * q, M.mul_mem (M.mul_mem hqm hDm) hqm⟩).re := by
    have hconj : q * P * q ≤ (2 : ℝ) • (q * D * q) := by
      have := star_left_conjugate_le_conjugate hP_le_2D q
      simpa [hqp.2, mul_smul_comm, smul_mul_assoc, mul_assoc] using this
    have hm := tr_mono hM hτ (M.mul_mem (M.mul_mem hqm hPm) hqm)
      (rsmul_mem_vn 2 (M.mul_mem (M.mul_mem hqm hDm) hqm)) hconj
    rwa [tr_smul_real] at hm
  -- Small compression bound: E W² E ≤ E, hence ‖d m * E‖ ≤ 4^{-(m+1)} and ‖E Y E‖ ≤ 4
  have hEWsqE : E * (W * W) * E ≤ E := by
    have hEg : E * g = E := by simp [E, sub_mul, hgp.1, hPg]
    have hgE : g * E = E := proj_comm_of_le hEp hgp hEg
    have hE1P : E * (1 - P) = E := by
      simp [E, sub_mul, mul_sub, hPp.1, proj_comm_of_le hPp hgp hPg]
    have h1PE : (1 - P) * E = E := proj_comm_of_le hEp (isProjection_one_sub hPp) hE1P
    have hle := one_sub_specGt_le hTs 1
    simp only [one_smul] at hle
    have hconj := star_left_conjugate_le_conjugate hle E
    have hlhs : star E * ((1 - P) * Top * (1 - P)) * E = E * (W * W) * E := by
      rw [hEp.2]
      calc E * ((1 - P) * Top * (1 - P)) * E
          = (E * (1 - P)) * Top * ((1 - P) * E) := by simp [mul_assoc]
        _ = E * (g * (W * W) * g) * E := by rw [hE1P, h1PE]
        _ = (E * g) * (W * W) * (g * E) := by simp [mul_assoc]
        _ = E * (W * W) * E := by rw [hEg, hgE]
    have hrhs : star E * (1 - P) * E = E := by rw [hEp.2, hE1P, hEp.1]
    rwa [hlhs, hrhs] at hconj
  have hdmE : ∀ m < K, ‖d m * E‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ ∧ ‖E * d m‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ := by
    intro m hm
    have h1 : ‖d m * E‖ ≤ ((4 : ℝ) ^ (m + 1))⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun ξ => ?_)
      have hterm : ((16 : ℝ) ^ (m + 1)) • (E * d m * E) ≤ E * (W * W) * E := by
        rw [hW2, Finset.mul_sum, Finset.sum_mul]
        have hfn : ∀ i ∈ Finset.range K,
            E * (((16 : ℝ) ^ (i + 1)) • d i) * E = ((16 : ℝ) ^ (i + 1)) • (E * d i * E) :=
          fun i _ => by rw [mul_smul_comm, smul_mul_assoc]
        rw [Finset.sum_congr rfl hfn]
        refine Finset.single_le_sum (f := fun i => ((16 : ℝ) ^ (i + 1)) • (E * d i * E))
          (fun i hi => ?_) (Finset.mem_range.mpr hm)
        refine smul_nonneg (by positivity) ?_
        have := star_left_conjugate_nonneg (proj_nonneg (hdp i (Finset.mem_range.mp hi))) E
        simpa [hEp.2, mul_assoc] using this
      have hle : ((16 : ℝ) ^ (m + 1)) • (E * d m * E) ≤ 1 :=
        le_trans hterm (le_trans hEWsqE (sub_nonneg.mp (proj_nonneg (isProjection_one_sub hEp))))
      have hξ := op_re_inner_of_le hle ξ
      have ha : (⟪(1 : B H) ξ, ξ⟫).re = ‖ξ‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K, sq]
      have hb : (⟪(((16 : ℝ) ^ (m + 1)) • (E * d m * E)) ξ, ξ⟫).re =
          (16 : ℝ) ^ (m + 1) * ‖(d m * E) ξ‖ ^ 2 := by
        change (⟪((16 : ℝ) ^ (m + 1)) • E (d m (E ξ)), ξ⟫).re = _
        rw [re_inner_rsmul_left, proj_inner_eq hEp, ← inner_conj_symm, Complex.conj_re,
          ← proj_norm_sq (hdp m hm) (E ξ)]
        rfl
      rw [ha, hb] at hξ
      have hsq : ‖(d m * E) ξ‖ ^ 2 ≤ (((4 : ℝ) ^ (m + 1))⁻¹ * ‖ξ‖) ^ 2 := by
        have h16 : ((4 : ℝ) ^ (m + 1)) ^ 2 = (16 : ℝ) ^ (m + 1) := by
          rw [sq, ← mul_pow]; norm_num
        rw [mul_pow, inv_pow, h16]
        exact (le_inv_mul_iff₀ (by positivity)).mpr (by linarith)
      exact le_of_sq_le_sq hsq (by positivity)
    have h2 : ‖E * d m‖ = ‖d m * E‖ := by
      have : star (d m * E) = E * d m := by rw [star_mul, hEp.2, (hdp m hm).2]
      rw [← this, norm_star]
    exact ⟨h1, h2 ▸ h1⟩
  have hEYE : ‖E * Y * E‖ ≤ 4 := by
    have hEg : E * g = E := by simp [E, sub_mul, hgp.1, hPg]
    have hgE : g * E = E := proj_comm_of_le hEp hgp hEg
    have hEY : E * Y * E = E * y * E := by
      calc E * (g * y * g) * E = (E * g) * y * (g * E) := by simp [mul_assoc]
        _ = E * y * E := by rw [hEg, hgE]
    rw [hEY]
    exact compressed_dyadic_norm_le hep hemono heK hEp hey hdmE
  have hblk := block_trace_ge hM hτ hgm hPm hEm hYm hgp hPp hEp hgPE hYs hgY hEYE
  dsimp only at hblk
  linarith

/-! ### Self-adjoint bilateral Cuculescu inequality -/

private lemma selfAdjoint_cuculescu (hM : IsVonNeumann M) {N : StarSubalgebra ℂ (B H)}
    (hN : IsVonNeumann N) (hNM : N ≤ M) (hτ : IsFaithfulNormalTrace M τ)
    {γ : ℝ} (hγ : 0 < γ) {x : ℕ → B H}
    (hxN : ∀ n, x n ∈ N) (hxs : ∀ n, IsSelfAdjoint (x n))
    (he' : ∀ j : ℕ, ∃ (ej : B H) (hejm : ej ∈ M), IsProjection ej ∧
      (∀ n : ℕ, ‖ej * x n * ej‖ ≤ (2 : ℝ) ^ j) ∧
      (τ ⟨1 - ej, M.sub_mem M.one_mem hejm⟩).re ≤ γ * ((2 : ℝ)⁻¹) ^ j) :
    ∃ (f : B H) (hfn : f ∈ N), IsProjection f ∧ (∀ n : ℕ, ‖f * x n * f‖ ≤ 12) ∧
      (τ ⟨1 - f, M.sub_mem M.one_mem (hNM hfn)⟩).re ≤ 480 * γ := by
  choose e' he'm he'p he'norm he'tr using he'
  -- Bilateral Cuculescu recursion in N
  let step : B H → ℕ → B H := fun g n =>
    let Y := g * x n * g
    g - (specGt Y 12 + specGt (-Y) 12)
  let fseq : ℕ → B H := fun n => Nat.rec 1 (fun k g => step g k) n
  have hfseq_prop : ∀ n : ℕ, fseq n ∈ N ∧ IsProjection (fseq n) := by
    intro n
    induction n with
    | zero => exact ⟨N.one_mem, ⟨mul_one 1, star_one (B H)⟩⟩
    | succ n ih =>
      rcases ih with ⟨hgn, hgp⟩
      let Y := fseq n * x n * fseq n
      have hYn : Y ∈ N := N.mul_mem (N.mul_mem hgn (hxN n)) hgn
      have hYs : IsSelfAdjoint Y := by
        simp [Y, IsSelfAdjoint, hgp.2, (hxs n).star_eq, mul_assoc]
      have hgY : fseq n * Y = Y := by simp [Y, ← mul_assoc, hgp.1]
      have hqn : specGt Y 12 + specGt (-Y) 12 ∈ N :=
        N.add_mem (specGt_mem_vn hN hYn 12) (specGt_mem_vn hN (N.neg_mem hYn) 12)
      have hqp : IsProjection (specGt Y 12 + specGt (-Y) 12) :=
        isProjection_add (specGt_isProj Y 12) (specGt_isProj (-Y) 12)
          (specGt_orth_neg hYs (by norm_num))
      have hqg : (specGt Y 12 + specGt (-Y) 12) * fseq n = specGt Y 12 + specGt (-Y) 12 := by
        rw [add_mul, specGt_le_proj_of_supported hYs hgp hgY (by norm_num),
          specGt_le_proj_of_supported hYs.neg hgp (by rw [mul_neg, hgY]) (by norm_num)]
      exact ⟨N.sub_mem hgn hqn, isProjection_sub hgp hqp hqg⟩
  have hfseq_mem : ∀ n, fseq n ∈ N := fun n => (hfseq_prop n).1
  have hfseq_proj : ∀ n, IsProjection (fseq n) := fun n => (hfseq_prop n).2
  have hfseq_step : ∀ n, fseq (n + 1) * fseq n = fseq (n + 1) := by
    intro n
    have hgp := hfseq_proj n
    let Y := fseq n * x n * fseq n
    have hYs : IsSelfAdjoint Y := by
      simp [Y, IsSelfAdjoint, hgp.2, (hxs n).star_eq, mul_assoc]
    have hgY : fseq n * Y = Y := by simp [Y, ← mul_assoc, hgp.1]
    have hqg : (specGt Y 12 + specGt (-Y) 12) * fseq n = specGt Y 12 + specGt (-Y) 12 := by
      rw [add_mul, specGt_le_proj_of_supported hYs hgp hgY (by norm_num),
        specGt_le_proj_of_supported hYs.neg hgp (by rw [mul_neg, hgY]) (by norm_num)]
    change (fseq n - (specGt Y 12 + specGt (-Y) 12)) * fseq n = _
    rw [sub_mul, hgp.1, hqg]
  have hfseq_anti : ∀ ⦃i j⦄, i ≤ j → fseq j * fseq i = fseq j := by
    intro i j hij
    induction j with
    | zero =>
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
      exact (hfseq_proj 0).1
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact (hfseq_proj (j + 1)).1
      · have h1 := hfseq_step j
        have h2 := ih (Nat.lt_succ_iff.mp hlt)
        calc fseq (j + 1) * fseq i = (fseq (j + 1) * fseq j) * fseq i := by rw [h1]
          _ = fseq (j + 1) * (fseq j * fseq i) := by rw [mul_assoc]
          _ = fseq (j + 1) * fseq j := by rw [h2]
          _ = fseq (j + 1) := h1
  -- Finite-stage trace bound: ∀ L, τ(1 - fseq L) ≤ 480 * γ
  have hstage : ∀ L : ℕ,
      (τ ⟨1 - fseq L, M.sub_mem M.one_mem (hNM (hfseq_mem L))⟩).re ≤ 480 * γ := by
    intro L
    -- Choose K so 2^K ≥ max_{n < L} ‖x n‖
    let Bmax : ℝ := ∑ n ∈ Finset.range L, ‖x n‖
    obtain ⟨K, hK⟩ : ∃ K : ℕ, Bmax ≤ (2 : ℝ) ^ K := by
      obtain ⟨K, hK⟩ := exists_nat_gt Bmax
      refine ⟨K, le_trans (le_of_lt hK) ?_⟩
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
    have hxK : ∀ n < L, ‖x n‖ ≤ (2 : ℝ) ^ K := fun n hn =>
      le_trans (Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_range.mpr hn)) hK
    -- Build finite increasing projections e 0 ≤ e 1 ≤ ... ≤ e K = 1 in M
    let e : ℕ → B H := fun m => Nat.rec 1 (fun r acc => projMeet (e' (K - 1 - r)) acc) (K - m)
    have he_top : e K = 1 := by simp [e]
    have he_rec : ∀ m < K, e m = projMeet (e' m) (e (m + 1)) := by
      intro m hm
      obtain ⟨t, ht⟩ : ∃ t, K - m = t + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have ht' : K - (m + 1) = t := by omega
      have hidx : K - 1 - t = m := by omega
      change Nat.rec 1 (fun r acc => projMeet (e' (K - 1 - r)) acc) (K - m) =
        projMeet (e' m) (Nat.rec 1 (fun r acc => projMeet (e' (K - 1 - r)) acc) (K - (m + 1)))
      rw [ht, ht']
      dsimp only
      rw [hidx]
    have he_prop : ∀ m ≤ K, e m ∈ M ∧ IsProjection (e m) := by
      intro m hm
      obtain ⟨t, ht⟩ : ∃ t, t = K - m := ⟨K - m, rfl⟩
      have hm' : m = K - t := by omega
      subst hm'
      induction t with
      | zero => simpa [Nat.sub_zero, he_top] using And.intro M.one_mem ⟨mul_one 1, star_one (B H)⟩
      | succ t ih =>
        by_cases hlt : t < K
        · have h1 : K - (t + 1) < K := by omega
          have h2 : K - (t + 1) + 1 = K - t := by omega
          rcases ih (by omega) (by omega) with ⟨hm0, hp0⟩
          rw [he_rec _ h1, h2]
          exact ⟨projMeet_mem_vn hM (he'm _) hm0, projMeet_isProj _ _⟩
        · omega
    have hem : ∀ m ≤ K, e m ∈ M := fun m hm => (he_prop m hm).1
    have hep : ∀ m ≤ K, IsProjection (e m) := fun m hm => (he_prop m hm).2
    have hemono : ∀ m < K, e m * e (m + 1) = e m := by
      intro m hm
      conv_lhs => arg 1; rw [he_rec m hm]
      rw [projMeet_le_right (he'p m) (hep (m + 1) hm), ← he_rec m hm]
    have he_tr : ∀ (m : ℕ) (hm : m ≤ K),
        (τ ⟨1 - e m, M.sub_mem M.one_mem (hem m hm)⟩).re ≤
          γ * ∑ j ∈ Finset.Ico m K, ((2 : ℝ)⁻¹) ^ j := by
      intro m hm
      obtain ⟨t, ht⟩ : ∃ t, t = K - m := ⟨K - m, rfl⟩
      have hm' : m = K - t := by omega
      subst hm'
      induction t with
      | zero =>
        have h1 : (⟨1 - e K, M.sub_mem M.one_mem (hem K le_rfl)⟩ : M) = 0 :=
          Subtype.ext (by simp [he_top])
        simp [h1]
      | succ t ih =>
        have hlt : K - (t + 1) < K := by omega
        have hsucc : K - (t + 1) + 1 = K - t := by omega
        have hih := ih (by omega) (by omega)
        have hmeet := tr_one_sub_meet_le hM hτ (he'm (K - (t + 1))) (hem (K - t) (by omega))
          (he'p (K - (t + 1))) (hep (K - t) (by omega))
        have heq : (τ ⟨1 - e (K - (t + 1)), M.sub_mem M.one_mem (hem _ (by omega))⟩).re =
            (τ ⟨1 - projMeet (e' (K - (t + 1))) (e (K - t)),
              M.sub_mem M.one_mem (projMeet_mem_vn hM (he'm _) (hem _ (by omega)))⟩).re :=
              tr_eq τ (by rw [he_rec _ hlt, hsucc])
        have hico : ∑ j ∈ Finset.Ico (K - (t + 1)) K, ((2 : ℝ)⁻¹) ^ j =
            ((2 : ℝ)⁻¹) ^ (K - (t + 1)) + ∑ j ∈ Finset.Ico (K - t) K, ((2 : ℝ)⁻¹) ^ j := by
          rw [← hsucc, Finset.sum_eq_sum_Ico_succ_bot hlt]
        rw [heq, hico, mul_add]
        linarith [he'tr (K - (t + 1))]
    have hd_tr : ∀ (m : ℕ) (hm : m < K),
        (τ ⟨e (m + 1) - e m, M.sub_mem (hem (m + 1) hm) (hem m (le_of_lt hm))⟩).re ≤
          2 * γ * ((2 : ℝ)⁻¹) ^ m := by
      intro m hm
      have hle : e (m + 1) - e m ≤ 1 - e m :=
        sub_le_sub_right (sub_nonneg.mp (proj_nonneg (isProjection_one_sub (hep (m + 1) hm)))) _
      have h1 := tr_mono hM hτ (M.sub_mem (hem (m + 1) hm) (hem m (le_of_lt hm)))
        (M.sub_mem M.one_mem (hem m (le_of_lt hm))) hle
      have h2 := he_tr m (le_of_lt hm)
      have hgeom : ∑ j ∈ Finset.Ico m K, ((2 : ℝ)⁻¹) ^ j ≤ 2 * ((2 : ℝ)⁻¹) ^ m := by
        have hrs_all : ∀ t : ℕ, ∑ r ∈ Finset.range t, ((2 : ℝ)⁻¹) ^ r ≤ 2 := by
          intro t
          have : ∑ r ∈ Finset.range t, ((2 : ℝ)⁻¹) ^ r = 2 * (1 - ((2 : ℝ)⁻¹) ^ t) := by
            induction t with
            | zero => simp
            | succ t iht => rw [Finset.sum_range_succ, iht]; ring
          rw [this]
          linarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ t by positivity]
        have hshift : ∑ j ∈ Finset.Ico m K, ((2 : ℝ)⁻¹) ^ j =
            ((2 : ℝ)⁻¹) ^ m * ∑ r ∈ Finset.range (K - m), ((2 : ℝ)⁻¹) ^ r := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r _ => by rw [pow_add])
        have hrs : ∑ r ∈ Finset.range (K - m), ((2 : ℝ)⁻¹) ^ r ≤ 2 := hrs_all (K - m)
        rw [hshift]
        calc ((2 : ℝ)⁻¹) ^ m * ∑ r ∈ Finset.range (K - m), ((2 : ℝ)⁻¹) ^ r
            ≤ ((2 : ℝ)⁻¹) ^ m * 2 := mul_le_mul_of_nonneg_left hrs (by positivity)
          _ = 2 * ((2 : ℝ)⁻¹) ^ m := mul_comm _ _
      have h3 : γ * ∑ j ∈ Finset.Ico m K, ((2 : ℝ)⁻¹) ^ j ≤ 2 * γ * ((2 : ℝ)⁻¹) ^ m := by
        calc γ * ∑ j ∈ Finset.Ico m K, ((2 : ℝ)⁻¹) ^ j
            ≤ γ * (2 * ((2 : ℝ)⁻¹) ^ m) := mul_le_mul_of_nonneg_left hgeom (le_of_lt hγ)
          _ = 2 * γ * ((2 : ℝ)⁻¹) ^ m := by ring
      linarith
    have hey : ∀ n < L, ∀ m ≤ K, ‖e m * x n * e m‖ ≤ (2 : ℝ) ^ m := by
      intro n hn m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · simpa [he_top] using hxK n hn
      · have hle : e m * e' m = e m := by
          conv_lhs => arg 1; rw [he_rec m hlt]
          rw [projMeet_le_left (he'p m) (hep (m + 1) hlt), ← he_rec m hlt]
        have hle' : e' m * e m = e m := proj_comm_of_le (hep m hm) (he'p m) hle
        have hid : e m * x n * e m = e m * (e' m * x n * e' m) * e m := by
          simp only [mul_assoc]; rw [hle']; simp only [← mul_assoc, hle]
        rw [hid]
        calc ‖e m * (e' m * x n * e' m) * e m‖
            ≤ ‖e m‖ * ‖e' m * x n * e' m‖ * ‖e m‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (2 : ℝ) ^ m * 1 := by
            gcongr
            · exact proj_opNorm_le_one (hep m hm)
            · exact he'norm m n
            · exact proj_opNorm_le_one (hep m hm)
          _ = (2 : ℝ) ^ m := by ring
    let W : B H := ∑ m ∈ Finset.range K, ((4 : ℝ) ^ (m + 1)) • (e (m + 1) - e m)
    have hWm : W ∈ M := M.sum_mem (fun m hm =>
      rsmul_mem_vn _ (M.sub_mem (hem (m + 1) (Finset.mem_range.mp hm))
        (hem m (le_of_lt (Finset.mem_range.mp hm)))))
    let Φ : ∀ g : B H, g ∈ M → ℝ := fun g hgm =>
      (τ ⟨opLog (1 + W * g * W),
        cfc_real_mem_vn hM _ (M.add_mem M.one_mem (M.mul_mem (M.mul_mem hWm hgm) hWm))⟩).re
    -- Telescope over n = 0 .. L - 1
    have htel : ∀ r ≤ L,
        (τ ⟨1 - fseq r, M.sub_mem M.one_mem (hNM (hfseq_mem r))⟩).re ≤
          12 * (Φ 1 M.one_mem - Φ (fseq r) (hNM (hfseq_mem r))) := by
      intro r hr
      induction r with
      | zero =>
        have h0 : (⟨1 - fseq 0, M.sub_mem M.one_mem (hNM (hfseq_mem 0))⟩ : M) = 0 :=
          Subtype.ext (sub_self 1)
        have hΦ0 : Φ 1 M.one_mem - Φ (fseq 0) (hNM (hfseq_mem 0)) = 0 := sub_self _
        rw [h0, map_zero, Complex.zero_re, hΦ0, mul_zero]
      | succ r ih =>
        have hih := ih (le_of_lt hr)
        have hstep := one_step_potential_drop hM hτ hem hep hemono he_top hWm rfl
          (hNM (hfseq_mem r)) (hNM (hxN r)) (hfseq_proj r) (hxs r) (hey r hr)
        dsimp only at hstep
        let Y := fseq r * x r * fseq r
        let q := specGt Y 12 + specGt (-Y) 12
        have hqm : q ∈ M := M.add_mem
          (specGt_mem_vn hM (M.mul_mem (M.mul_mem (hNM (hfseq_mem r)) (hNM (hxN r)))
            (hNM (hfseq_mem r))) 12)
          (specGt_mem_vn hM (M.neg_mem (M.mul_mem (M.mul_mem (hNM (hfseq_mem r)) (hNM (hxN r)))
            (hNM (hfseq_mem r)))) 12)
        have hadd : (τ ⟨1 - fseq (r + 1), M.sub_mem M.one_mem (hNM (hfseq_mem (r + 1)))⟩).re =
            (τ ⟨1 - fseq r, M.sub_mem M.one_mem (hNM (hfseq_mem r))⟩).re +
              (τ ⟨q, hqm⟩).re := by
          rw [← tr_add]
          congr 2; apply Subtype.ext
          change 1 - (fseq r - q) = (1 - fseq r) + q
          abel
        linarith
    have hΦL_nn : 0 ≤ Φ (fseq L) (hNM (hfseq_mem L)) :=
      tr_nonneg hM hτ _ (cfc_nonneg (fun t _ => Real.log_nonneg (le_max_right t 1)))
    -- Bound initial potential Φ(1) ≤ 40 * γ
    have hΦ1 : Φ 1 M.one_mem ≤ 40 * γ := by
      let d : ℕ → B H := fun m => e (m + 1) - e m
      have hdp : ∀ m < K, IsProjection (d m) := fun m hm =>
        isProjection_sub (hep (m + 1) hm) (hep m (le_of_lt hm)) (hemono m hm)
      have hmono_all : ∀ ⦃i j⦄, i ≤ j → j ≤ K → e i * e j = e i := by
        intro i j hij hjK
        induction j with
        | zero =>
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
          exact (hep 0 hjK).1
        | succ j ih =>
          rcases Nat.eq_or_lt_of_le hij with rfl | hlt
          · exact (hep (j + 1) hjK).1
          · have hiej : e i * e j = e i := ih (Nat.lt_succ_iff.mp hlt) (le_of_lt hjK)
            rw [← hiej, mul_assoc, hemono j hjK, hiej]
      have hdorth : ∀ i < K, ∀ j < K, i ≠ j → d i * d j = 0 := by
        intro i hi j hj hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · simp only [d, sub_mul, mul_sub, hmono_all hlt (le_of_lt hj),
            hmono_all (Nat.succ_le_of_lt (lt_trans hlt (Nat.lt_succ_self j))) hj,
            hmono_all (le_of_lt hlt) (le_of_lt hj),
            hmono_all (le_of_lt (lt_trans hlt (Nat.lt_succ_self j))) hj, sub_self]
        · have hji : d j * d i = 0 := by
            simp only [d, sub_mul, mul_sub, hmono_all hgt (le_of_lt hi),
              hmono_all (Nat.succ_le_of_lt (lt_trans hgt (Nat.lt_succ_self i))) hi,
              hmono_all (le_of_lt hgt) (le_of_lt hi),
              hmono_all (le_of_lt (lt_trans hgt (Nat.lt_succ_self i))) hi, sub_self]
          have := congrArg star hji
          simpa [(hdp i hi).2, (hdp j hj).2] using this
      have hW2 : W * 1 * W = ∑ m ∈ Finset.range K, ((16 : ℝ) ^ (m + 1)) • d m := by
        rw [mul_one]
        change (∑ i ∈ Finset.range K, ((4 : ℝ) ^ (i + 1)) • d i) *
          (∑ j ∈ Finset.range K, ((4 : ℝ) ^ (j + 1)) • d j) = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, (hdp i (Finset.mem_range.mp hi)).1,
            smul_smul, ← mul_pow]
          norm_num
        · intro j hj hji
          rw [smul_mul_assoc, mul_smul_comm,
            hdorth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hji.symm,
            smul_zero, smul_zero]
        · intro hi'; exact absurd hi hi'
      have hdiag := opLog_one_add_orth_sum hdp hdorth
        (c := fun m => (16 : ℝ) ^ (m + 1)) (fun m _ => by positivity)
      have hdm : ∀ m < K, d m ∈ M := fun m hm => M.sub_mem (hem (m + 1) hm) (hem m (le_of_lt hm))
      have hΦ1_eq : Φ 1 M.one_mem =
          (τ ⟨∑ m ∈ Finset.range K, Real.log (1 + (16 : ℝ) ^ (m + 1)) • d m,
            M.sum_mem (fun m hm => rsmul_mem_vn _ (hdm m (Finset.mem_range.mp hm)))⟩).re :=
        tr_eq τ (by rw [hW2, hdiag])
      have hlog16 : ∀ m : ℕ, Real.log (1 + (16 : ℝ) ^ (m + 1)) ≤ 5 * ((m : ℝ) + 1) := by
        intro m
        rw [Real.log_le_iff_le_exp (by positivity)]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have h32 : (32 : ℝ) ^ (m + 1) ≤ Real.exp (5 * ((m : ℝ) + 1)) := by
          have h1 : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          have h2 : Real.exp (5 * ((m : ℝ) + 1)) = (Real.exp 1 ^ 5) ^ (m + 1) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
          rw [h1, h2]
          exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2e 5) (m + 1)
        have h16_32 : 1 + (16 : ℝ) ^ (m + 1) ≤ (32 : ℝ) ^ (m + 1) := by
          have h1 : (16 : ℝ) ^ (m + 1) ≥ 1 := one_le_pow₀ (by norm_num)
          have h2 : 2 * (16 : ℝ) ^ (m + 1) ≤ (32 : ℝ) ^ (m + 1) := by
            have : (32 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (16 : ℝ) ^ (m + 1) := by
              rw [← mul_pow]; norm_num
            rw [this]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m)
          linarith
        exact le_trans h16_32 h32
      have harith_geom : ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ m ≤ 4 := by
        have hid2 : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ m =
            4 - (2 * (n : ℝ) + 4) * ((2 : ℝ)⁻¹) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, ihn]; push_cast; ring
        rw [hid2 K]
        have : 0 ≤ (2 * (K : ℝ) + 4) * ((2 : ℝ)⁻¹) ^ K := by positivity
        linarith
      -- Sum termwise
      have hterm_le : ∀ (r : ℕ) (hr : r ≤ K),
          (τ ⟨∑ m ∈ Finset.range r, Real.log (1 + (16 : ℝ) ^ (m + 1)) • d m,
            M.sum_mem (fun m hm =>
              rsmul_mem_vn _ (hdm m (lt_of_lt_of_le (Finset.mem_range.mp hm) hr)))⟩).re ≤
          10 * γ * ∑ m ∈ Finset.range r, ((m : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ m := by
        intro r hr
        induction r with
        | zero =>
          have h0 : (⟨∑ m ∈ Finset.range 0, Real.log (1 + (16 : ℝ) ^ (m + 1)) • d m,
              M.sum_mem (fun m hm =>
                rsmul_mem_vn _ (hdm m (lt_of_lt_of_le (Finset.mem_range.mp hm) hr)))⟩ : M) = 0 :=
            Subtype.ext (by simp)
          rw [h0, map_zero, Complex.zero_re, Finset.sum_range_zero, mul_zero]
        | succ r ihr =>
          simp_rw [Finset.sum_range_succ]
          rw [tr_add _ _
            (M.sum_mem (fun m hm =>
              rsmul_mem_vn _ (hdm m (lt_of_lt_of_le (Finset.mem_range.mp hm) (le_of_lt hr)))))
            (rsmul_mem_vn _ (hdm r hr)),
            tr_smul_real _ _ (hdm r hr), mul_add]
          have h1 := ihr (le_of_lt hr)
          have hdt_nn : 0 ≤ (τ ⟨d r, hdm r hr⟩).re :=
            tr_nonneg hM hτ _ (proj_nonneg (hdp r hr))
          have h2 : Real.log (1 + (16 : ℝ) ^ (r + 1)) * (τ ⟨d r, hdm r hr⟩).re ≤
              10 * γ * (((r : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ r) := by
            calc Real.log (1 + (16 : ℝ) ^ (r + 1)) * (τ ⟨d r, hdm r hr⟩).re
                ≤ (5 * ((r : ℝ) + 1)) * (2 * γ * ((2 : ℝ)⁻¹) ^ r) :=
                  mul_le_mul (hlog16 r) (hd_tr r hr) hdt_nn (by positivity)
              _ = 10 * γ * (((r : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ r) := by ring
          exact add_le_add h1 h2
      rw [hΦ1_eq]
      calc (τ ⟨∑ m ∈ Finset.range K, Real.log (1 + (16 : ℝ) ^ (m + 1)) • d m, _⟩).re
          ≤ 10 * γ * ∑ m ∈ Finset.range K, ((m : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ m := hterm_le K le_rfl
        _ ≤ 10 * γ * 4 := mul_le_mul_of_nonneg_left harith_geom (by positivity)
        _ = 40 * γ := by ring
    linarith [htel L le_rfl]
  -- Pass to f = ⨅ n, fseq n ∈ N
  let f : B H := projInf fseq
  have hfn : f ∈ N := projInf_mem_vn hN hfseq_mem
  have hfp : IsProjection f := projInf_isProj fseq
  refine ⟨f, hfn, hfp, ?_, ?_⟩
  · intro n
    have hgp := hfseq_proj n
    let Y := fseq n * x n * fseq n
    have hYs : IsSelfAdjoint Y := by
      simp [Y, IsSelfAdjoint, hgp.2, (hxs n).star_eq, mul_assoc]
    have hgY : fseq n * Y = Y := by simp [Y, ← mul_assoc, hgp.1]
    have htrunc : ‖fseq (n + 1) * Y * fseq (n + 1)‖ ≤ 12 :=
      bilateral_trunc_norm_le hYs hgp hgY (by norm_num)
    have hfn1 : f * fseq (n + 1) = f := projInf_le hfseq_proj (n + 1)
    have h1nf : fseq (n + 1) * f = f := proj_comm_of_le hfp (hfseq_proj (n + 1)) hfn1
    have h1n : fseq (n + 1) * fseq n = fseq (n + 1) := hfseq_step n
    have hn1 : fseq n * fseq (n + 1) = fseq (n + 1) :=
      proj_comm_of_le (hfseq_proj (n + 1)) hgp h1n
    have hid : f * x n * f = f * (fseq (n + 1) * Y * fseq (n + 1)) * f := by
      simp only [Y]
      calc f * x n * f
          = (f * fseq (n + 1)) * x n * (fseq (n + 1) * f) := by rw [hfn1, h1nf]
        _ = f * ((fseq (n + 1) * fseq n) * x n * (fseq n * fseq (n + 1))) * f := by
          rw [h1n, hn1]; simp [mul_assoc]
        _ = f * (fseq (n + 1) * (fseq n * x n * fseq n) * fseq (n + 1)) * f := by
          simp [mul_assoc]
    rw [hid]
    calc ‖f * (fseq (n + 1) * Y * fseq (n + 1)) * f‖
        ≤ ‖f‖ * ‖fseq (n + 1) * Y * fseq (n + 1)‖ * ‖f‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * 12 * 1 := by
        gcongr
        · exact proj_opNorm_le_one hfp
        · exact proj_opNorm_le_one hfp
      _ = 12 := by norm_num
  · have hsup := tr_one_sub_iInf_eq hM hτ (fun k => hNM (hfseq_mem k)) hfseq_proj hfseq_anti
    rw [hsup]
    exact csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨L, rfl⟩; exact hstage L)

/-! ### Main theorem for arbitrary (non-self-adjoint, unbounded) sequences -/

private theorem main_bound (hM : IsVonNeumann M) {N : StarSubalgebra ℂ (B H)}
    (hN : IsVonNeumann N) (hNM : N ≤ M) (hτ : IsFaithfulNormalTrace M τ)
    (x : ℕ → M) (hx : ∀ n, (x n : B H) ∈ N) :
    weakMaximalNorm τ {e : M | (e : B H) ∈ N} x ≤
      ENNReal.ofReal 24000 * weakMaximalNorm τ Set.univ x := by
  by_cases htop : weakMaximalNorm τ Set.univ x = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  set W0 : ℝ≥0∞ := weakMaximalNorm τ Set.univ x
  have hB : ∀ B' : ℝ, 0 < B' → W0 < ENNReal.ofReal B' →
      weakMaximalNorm τ {e : M | (e : B H) ∈ N} x ≤ ENNReal.ofReal (24000 * B') := by
    intro B' hB' hWB'
    unfold weakMaximalNorm
    refine iSup_le (fun cutoff => iSup_le (fun hcut => ?_))
    let μ : ℝ := cutoff / 25
    have hμ : 0 < μ := by positivity
    let γ : ℝ := B' / μ
    have hγ : 0 < γ := div_pos hB' hμ
    -- Extract dyadic M-projections at cutoffs μ * 2^j
    have he' : ∀ j : ℕ, ∃ (ej : B H) (hejm : ej ∈ M), IsProjection ej ∧
        (∀ n : ℕ, ‖ej * (x n : B H) * ej‖ ≤ μ * (2 : ℝ) ^ j) ∧
        (τ ⟨1 - ej, M.sub_mem M.one_mem hejm⟩).re ≤ γ * ((2 : ℝ)⁻¹) ^ j := by
      intro j
      let cj : ℝ := μ * (2 : ℝ) ^ j
      have hcj : 0 < cj := by positivity
      have hle_W : ENNReal.ofReal cj *
          sInf {c | ∃ e ∈ (Set.univ : Set M), IsProjection e ∧
            (∃ r < cj, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} ≤ W0 :=
        le_iSup_of_le cj (le_iSup_of_le hcj le_rfl)
      have hlt : ENNReal.ofReal cj *
          sInf {c | ∃ e ∈ (Set.univ : Set M), IsProjection e ∧
            (∃ r < cj, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} <
          ENNReal.ofReal B' := lt_of_le_of_lt hle_W hWB'
      have hsInf_lt : sInf {c | ∃ e ∈ (Set.univ : Set M), IsProjection e ∧
            (∃ r < cj, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} <
          ENNReal.ofReal (B' / cj) := by
        by_contra hge
        have hge' := le_of_not_gt hge
        have hmul := mul_le_mul_right hge' (ENNReal.ofReal cj)
        rw [← ENNReal.ofReal_mul (le_of_lt hcj),
          mul_div_cancel₀ B' (ne_of_gt hcj)] at hmul
        exact not_le_of_gt hlt hmul
      obtain ⟨c, ⟨e, _, hep, ⟨r, hrcj, hrn⟩, rfl⟩, hclt⟩ := sInf_lt_iff.mp hsInf_lt
      have hep' : IsProjection (e : B H) :=
        ⟨congrArg Subtype.val hep.1, congrArg Subtype.val hep.2⟩
      have hnn : 0 ≤ (τ (1 - e)).re :=
        tr_nonneg hM hτ (1 - e).2 (proj_nonneg (isProjection_one_sub hep'))
      have htr_le : (τ (1 - e)).re ≤ γ * ((2 : ℝ)⁻¹) ^ j := by
        have h1 : (τ (1 - e)).re < B' / cj :=
          (ENNReal.ofReal_lt_ofReal_iff (div_pos hB' hcj)).mp hclt
        have h2 : B' / cj = γ * ((2 : ℝ)⁻¹) ^ j := by
          simp only [cj, γ, div_eq_mul_inv, mul_inv, inv_pow]; ring
        linarith
      exact ⟨e.1, e.2, hep', fun n => le_trans (hrn n) (le_of_lt hrcj), htr_le⟩
    -- Cartesian decomposition μ⁻¹ x_n = a_n + I • b_n in N
    let a : ℕ → B H := fun n => ((μ⁻¹ / 2 : ℝ) : ℂ) • ((x n : B H) + star (x n : B H))
    let b : ℕ → B H := fun n => (-(μ⁻¹ / 2 : ℝ) * Complex.I) • ((x n : B H) - star (x n : B H))
    have haN : ∀ n, a n ∈ N := fun n =>
      N.smul_mem (N.add_mem (hx n) (star_mem (hx n) : star (x n : B H) ∈ N)) _
    have hbN : ∀ n, b n ∈ N := fun n =>
      N.smul_mem (N.sub_mem (hx n) (star_mem (hx n) : star (x n : B H) ∈ N)) _
    have has : ∀ n, IsSelfAdjoint (a n) := fun n => by
      simp [a, IsSelfAdjoint, star_smul, star_add, add_comm]
    have hbs : ∀ n, IsSelfAdjoint (b n) := fun n => by
      rw [IsSelfAdjoint]
      simp only [b, star_smul, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, star_sub, star_star, neg_mul, neg_neg]
      rw [mul_comm Complex.I, ← neg_sub (x n : B H), smul_neg, neg_smul]
    have he_a : ∀ j : ℕ, ∃ (ej : B H) (hejm : ej ∈ M), IsProjection ej ∧
        (∀ n : ℕ, ‖ej * a n * ej‖ ≤ (2 : ℝ) ^ j) ∧
        (τ ⟨1 - ej, M.sub_mem M.one_mem hejm⟩).re ≤ γ * ((2 : ℝ)⁻¹) ^ j := by
      intro j
      obtain ⟨ej, hejm, hejp, hejn, hejt⟩ := he' j
      refine ⟨ej, hejm, hejp, fun n => ?_, hejt⟩
      have hid : ej * a n * ej =
          ((μ⁻¹ / 2 : ℝ) : ℂ) • (ej * (x n : B H) * ej + star (ej * (x n : B H) * ej)) := by
        simp [a, mul_add, add_mul, hejp.2, mul_assoc]
      rw [hid, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖ej * (x n : B H) * ej + star (ej * (x n : B H) * ej)‖ ≤ 2 * (μ * (2 : ℝ) ^ j) := by
        calc ‖ej * (x n : B H) * ej + star (ej * (x n : B H) * ej)‖
            ≤ ‖ej * (x n : B H) * ej‖ + ‖star (ej * (x n : B H) * ej)‖ := norm_add_le _ _
          _ = 2 * ‖ej * (x n : B H) * ej‖ := by rw [norm_star]; ring
          _ ≤ 2 * (μ * (2 : ℝ) ^ j) := by linarith [hejn n]
      calc μ⁻¹ / 2 * ‖ej * (x n : B H) * ej + star (ej * (x n : B H) * ej)‖
          ≤ μ⁻¹ / 2 * (2 * (μ * (2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ j := by field_simp
    have he_b : ∀ j : ℕ, ∃ (ej : B H) (hejm : ej ∈ M), IsProjection ej ∧
        (∀ n : ℕ, ‖ej * b n * ej‖ ≤ (2 : ℝ) ^ j) ∧
        (τ ⟨1 - ej, M.sub_mem M.one_mem hejm⟩).re ≤ γ * ((2 : ℝ)⁻¹) ^ j := by
      intro j
      obtain ⟨ej, hejm, hejp, hejn, hejt⟩ := he' j
      refine ⟨ej, hejm, hejp, fun n => ?_, hejt⟩
      have hid : ej * b n * ej = (-(μ⁻¹ / 2 : ℝ) * Complex.I) •
          (ej * (x n : B H) * ej - star (ej * (x n : B H) * ej)) := by
        simp [b, mul_sub, sub_mul, hejp.2, mul_assoc]
      rw [hid, norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖ej * (x n : B H) * ej - star (ej * (x n : B H) * ej)‖ ≤ 2 * (μ * (2 : ℝ) ^ j) := by
        calc ‖ej * (x n : B H) * ej - star (ej * (x n : B H) * ej)‖
            ≤ ‖ej * (x n : B H) * ej‖ + ‖star (ej * (x n : B H) * ej)‖ := norm_sub_le _ _
          _ = 2 * ‖ej * (x n : B H) * ej‖ := by rw [norm_star]; ring
          _ ≤ 2 * (μ * (2 : ℝ) ^ j) := by linarith [hejn n]
      calc μ⁻¹ / 2 * ‖ej * (x n : B H) * ej - star (ej * (x n : B H) * ej)‖
          ≤ μ⁻¹ / 2 * (2 * (μ * (2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ j := by field_simp
    obtain ⟨fa, hfaN, hfap, hfan, hfat⟩ := selfAdjoint_cuculescu hM hN hNM hτ hγ haN has he_a
    obtain ⟨fb, hfbN, hfbp, hfbn, hfbt⟩ := selfAdjoint_cuculescu hM hN hNM hτ hγ hbN hbs he_b
    let f : B H := projMeet fa fb
    have hfN : f ∈ N := projMeet_mem_vn hN hfaN hfbN
    have hfM : f ∈ M := hNM hfN
    have hfp : IsProjection f := projMeet_isProj fa fb
    have htr_f : (τ ⟨1 - f, M.sub_mem M.one_mem hfM⟩).re ≤ 960 * γ := by
      have hm := tr_one_sub_meet_le hM hτ (hNM hfaN) (hNM hfbN) hfap hfbp
      linarith
    have hfnorm : ∀ n : ℕ, ‖(⟨f, hfM⟩ : M) * x n * ⟨f, hfM⟩‖ ≤ (24 / 25 : ℝ) * cutoff := by
      intro n
      change ‖f * (x n : B H) * f‖ ≤ _
      have hrecons : (x n : B H) = (μ : ℂ) • (a n + Complex.I • b n) := by
        have hI : Complex.I * (-(μ⁻¹ / 2 : ℝ) * Complex.I) = ((μ⁻¹ / 2 : ℝ) : ℂ) := by
          calc Complex.I * (-((μ⁻¹ / 2 : ℝ) : ℂ) * Complex.I)
              = -(((μ⁻¹ / 2 : ℝ) : ℂ) * (Complex.I * Complex.I)) := by ring
            _ = ((μ⁻¹ / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
        have hsum : ((μ⁻¹ / 2 : ℝ) : ℂ) • ((x n : B H) + star (x n : B H)) +
            ((μ⁻¹ / 2 : ℝ) : ℂ) • ((x n : B H) - star (x n : B H)) =
            ((μ⁻¹ : ℝ) : ℂ) • (x n : B H) := by
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (x n : B H), smul_smul]
          congr 1; push_cast; ring
        have hrec2 : (μ : ℂ) • (((μ⁻¹ : ℝ) : ℂ) • (x n : B H)) = (x n : B H) := by
          rw [smul_smul]
          have hne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ)
          rw [Complex.ofReal_inv, mul_inv_cancel₀ hne, one_smul]
        dsimp only [a, b]
        rw [smul_smul, hI, hsum, hrec2]
      have hffa : f * fa = f := projMeet_le_left hfap hfbp
      have hfaf : fa * f = f := proj_comm_of_le hfp hfap hffa
      have hffb : f * fb = f := projMeet_le_right hfap hfbp
      have hfbf : fb * f = f := proj_comm_of_le hfp hfbp hffb
      have hna : ‖f * a n * f‖ ≤ 12 := by
        have : f * a n * f = f * (fa * a n * fa) * f := by
          simp only [mul_assoc]; rw [hfaf]; simp only [← mul_assoc, hffa]
        rw [this]
        calc ‖f * (fa * a n * fa) * f‖
            ≤ ‖f‖ * ‖fa * a n * fa‖ * ‖f‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * 12 * 1 := by
            gcongr
            · exact proj_opNorm_le_one hfp
            · exact hfan n
            · exact proj_opNorm_le_one hfp
          _ = 12 := by norm_num
      have hnb : ‖f * b n * f‖ ≤ 12 := by
        have : f * b n * f = f * (fb * b n * fb) * f := by
          simp only [mul_assoc]; rw [hfbf]; simp only [← mul_assoc, hffb]
        rw [this]
        calc ‖f * (fb * b n * fb) * f‖
            ≤ ‖f‖ * ‖fb * b n * fb‖ * ‖f‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * 12 * 1 := by
            gcongr
            · exact proj_opNorm_le_one hfp
            · exact hfbn n
            · exact proj_opNorm_le_one hfp
          _ = 12 := by norm_num
      rw [hrecons]
      simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hμ)]
      have h12 : ‖f * a n * f + Complex.I • (f * b n * f)‖ ≤ 24 := by
        calc ‖f * a n * f + Complex.I • (f * b n * f)‖
            ≤ ‖f * a n * f‖ + ‖Complex.I • (f * b n * f)‖ := norm_add_le _ _
          _ = ‖f * a n * f‖ + ‖f * b n * f‖ := by rw [norm_smul, Complex.norm_I, one_mul]
          _ ≤ 12 + 12 := add_le_add hna hnb
          _ = 24 := by norm_num
      calc μ * ‖f * a n * f + Complex.I • (f * b n * f)‖
          ≤ μ * 24 := mul_le_mul_of_nonneg_left h12 (le_of_lt hμ)
        _ = (24 / 25) * cutoff := by simp [μ]; ring
    have hsInf_le : sInf {c | ∃ e ∈ {e : M | (e : B H) ∈ N}, IsProjection e ∧
        (∃ r < cutoff, ∀ n : ℕ, ‖e * x n * e‖ ≤ r) ∧ c = ENNReal.ofReal (τ (1 - e)).re} ≤
        ENNReal.ofReal (960 * γ) := by
      refine le_trans (sInf_le ?_) (ENNReal.ofReal_le_ofReal htr_f)
      exact ⟨⟨f, hfM⟩, hfN, ⟨Subtype.ext hfp.1, Subtype.ext hfp.2⟩,
        ⟨(24 / 25) * cutoff, by linarith, hfnorm⟩, rfl⟩
    calc ENNReal.ofReal cutoff * sInf _
        ≤ ENNReal.ofReal cutoff * ENNReal.ofReal (960 * γ) :=
          mul_le_mul_right hsInf_le _
      _ = ENNReal.ofReal (cutoff * (960 * γ)) :=
          (ENNReal.ofReal_mul (le_of_lt hcut)).symm
      _ = ENNReal.ofReal (24000 * B') := by
          congr 1
          simp only [γ, μ]
          field_simp
          ring
  -- Pass B' → W0.toReal⁺
  have hW_eq : W0 = ENNReal.ofReal W0.toReal := (ENNReal.ofReal_toReal htop).symm
  have heps : ∀ k : ℕ, weakMaximalNorm τ {e : M | (e : B H) ∈ N} x ≤
      ENNReal.ofReal (24000 * (W0.toReal + 1 / ((k : ℝ) + 1))) := by
    intro k
    have hpos : 0 < W0.toReal + 1 / ((k : ℝ) + 1) :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
    refine hB _ hpos ?_
    conv_lhs => rw [hW_eq]
    have h1k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right W0.toReal h1k)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (24000 * (W0.toReal + 1 / ((k : ℝ) + 1))))
      atTop (nhds (ENNReal.ofReal (24000 * W0.toReal))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add h0)
  have hres : weakMaximalNorm τ {e : M | (e : B H) ∈ N} x ≤
      ENNReal.ofReal (24000 * W0.toReal) :=
    ge_of_tendsto' hlim heps
  rwa [ENNReal.ofReal_mul (by norm_num), ← hW_eq] at hres

end Trace

end VonNeumann

end Mo453474Proof

theorem OMA.solution : type_of% @OMA.S_mo_453474.main := by
  intro H _ _ _ M N hM hN hNM τ hτ
  exact ⟨24000, by norm_num, fun x hx => Mo453474Proof.main_bound hM hN hNM hτ x hx⟩
