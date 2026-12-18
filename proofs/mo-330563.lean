import OMAStatements.S_mo_330563

namespace MO330563

open OMA.S_mo_330563
open Filter
open scoped Topology BigOperators TensorProduct

noncomputable section

private lemma ideal_pow_mono {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) (n : ℕ) :
    I ^ n ≤ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

/-! ### Part 1: Local ring structure of `localAnalytic 𝕜 E` and Nakayama -/

private def evalZero (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    localAnalytic 𝕜 E →ₐ[𝕜] 𝕜 where
  toFun g := g.val.liftOn (fun u => u 0) (fun _ _ h => h.eq_of_nhds)
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨g₁, ⟨u₁, _, rfl⟩⟩
    rcases g₂ with ⟨g₂, ⟨u₂, _, rfl⟩⟩
    rfl
  map_zero' := rfl
  map_add' g₁ g₂ := by
    rcases g₁ with ⟨g₁, ⟨u₁, _, rfl⟩⟩
    rcases g₂ with ⟨g₂, ⟨u₂, _, rfl⟩⟩
    rfl
  commutes' _ := rfl

private lemma evalZero_ofFun {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : E → 𝕜) (hu : AnalyticAt 𝕜 u 0) :
    evalZero 𝕜 E ⟨Germ.ofFun u, ⟨u, hu, rfl⟩⟩ = u 0 := rfl

private def maxIdeal (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Ideal (localAnalytic 𝕜 E) :=
  RingHom.ker (evalZero 𝕜 E).toRingHom

private lemma mem_maxIdeal_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (g : localAnalytic 𝕜 E) :
    g ∈ maxIdeal 𝕜 E ↔ evalZero 𝕜 E g = 0 := Iff.rfl

private lemma isUnit_of_evalZero_ne_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : localAnalytic 𝕜 E}
    (hg : evalZero 𝕜 E g ≠ 0) : IsUnit g := by
  rcases g with ⟨g, ⟨u, hu, rfl⟩⟩
  have hu0 : u 0 ≠ 0 := hg
  have hinv : AnalyticAt 𝕜 u⁻¹ 0 := hu.inv hu0
  let ginv : localAnalytic 𝕜 E := ⟨Germ.ofFun u⁻¹, ⟨u⁻¹, hinv, rfl⟩⟩
  refine isUnit_iff_exists_inv.mpr ⟨ginv, ?_⟩
  apply Subtype.ext
  change Germ.ofFun (u * u⁻¹) = Germ.ofFun (fun _ => 1)
  rw [Germ.coe_eq]
  have hne : ∀ᶠ x in 𝓝 (0 : E), u x ≠ 0 :=
    hu.continuousAt.eventually_ne hu0
  filter_upwards [hne] with x hx
  simp [hx]

private lemma ideal_mul_exists_rep {R : Type*} [CommRing R] {A I J : Ideal R}
    {m : ℕ} {v : Fin m → R}
    (hspan : ∀ x ∈ I, ∃ c : Fin m → R, x - ∑ i, c i * v i ∈ J)
    {y : R} (hy : y ∈ A * I) :
    ∃ d : Fin m → R, (∀ i, d i ∈ A) ∧ y - ∑ i, d i * v i ∈ J := by
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha x hx
    rcases hspan x hx with ⟨c, hc⟩
    refine ⟨fun i => a * c i, fun i => A.mul_mem_right (c i) ha, ?_⟩
    have heq : a * x - ∑ i, (a * c i) * v i = a * (x - ∑ i, c i * v i) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact J.mul_mem_left a hc
  · intro y₁ y₂ h₁ h₂
    rcases h₁ with ⟨d₁, hd₁, hJ₁⟩
    rcases h₂ with ⟨d₂, hd₂, hJ₂⟩
    refine ⟨fun i => d₁ i + d₂ i, fun i => A.add_mem (hd₁ i) (hd₂ i), ?_⟩
    have heq : (y₁ + y₂) - ∑ i, (d₁ i + d₂ i) * v i =
        (y₁ - ∑ i, d₁ i * v i) + (y₂ - ∑ i, d₂ i * v i) := by
      simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [heq]
    exact J.add_mem hJ₁ hJ₂

private lemma nakayama_aux {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {J I : Ideal (localAnalytic 𝕜 E)}
    (hI : I ≤ maxIdeal 𝕜 E * I + J) :
    ∀ (m : ℕ) (v : Fin m → localAnalytic 𝕜 E),
      (∀ i, v i ∈ I) →
      (∀ x ∈ I, ∃ c : Fin m → localAnalytic 𝕜 E, x - ∑ i, c i * v i ∈ J) →
      I ≤ J
  | 0, _, _, hspan => fun x hx => by
      rcases hspan x hx with ⟨c, hc⟩
      simpa using hc
  | m + 1, v, hv, hspan => by
      have hv0 : v 0 ∈ maxIdeal 𝕜 E * I + J := hI (hv 0)
      rcases Submodule.mem_sup.mp hv0 with ⟨y, hy, j, hj, hyj⟩
      rcases ideal_mul_exists_rep hspan hy with ⟨d, hd, hdy⟩
      have h1d_ne : evalZero 𝕜 E (1 - d 0) ≠ 0 := by
        rw [map_sub, map_one, (mem_maxIdeal_iff _).mp (hd 0), sub_zero]
        exact one_ne_zero
      rcases (isUnit_of_evalZero_ne_zero h1d_ne).exists_left_inv with ⟨u, hu⟩
      have hv0_comb : (1 - d 0) * v 0 - ∑ i : Fin m, d i.succ * v i.succ ∈ J := by
        have heq : (1 - d 0) * v 0 - ∑ i : Fin m, d i.succ * v i.succ =
            (y - ∑ i : Fin (m + 1), d i * v i) + j := by
          rw [Fin.sum_univ_succ, ← hyj]; ring
        rw [heq]
        exact J.add_mem hdy hj
      have hv0_elim : v 0 - ∑ i : Fin m, (u * d i.succ) * v i.succ ∈ J := by
        have heq : v 0 - ∑ i : Fin m, (u * d i.succ) * v i.succ =
            u * ((1 - d 0) * v 0 - ∑ i : Fin m, d i.succ * v i.succ) := by
          rw [mul_sub, ← mul_assoc, hu, one_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        exact J.mul_mem_left u hv0_comb
      refine nakayama_aux hI m (fun i => v i.succ) (fun i => hv i.succ) (fun x hx => ?_)
      rcases hspan x hx with ⟨c, hc⟩
      refine ⟨fun i => c i.succ + c 0 * (u * d i.succ), ?_⟩
      have heq : x - ∑ i : Fin m, (c i.succ + c 0 * (u * d i.succ)) * v i.succ =
          (x - ∑ i : Fin (m + 1), c i * v i) +
            c 0 * (v 0 - ∑ i : Fin m, (u * d i.succ) * v i.succ) := by
        rw [Fin.sum_univ_succ, mul_sub, Finset.mul_sum]
        simp only [add_mul, Finset.sum_add_distrib]
        have : ∑ i : Fin m, c 0 * ((u * d i.succ) * v i.succ) =
            ∑ i : Fin m, c 0 * (u * d i.succ) * v i.succ := by
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      rw [heq]
      exact J.add_mem hc (J.mul_mem_left (c 0) hv0_elim)

private lemma exists_fin_span_of_submodule {𝕜 M : Type*} [DivisionRing 𝕜]
    [AddCommGroup M] [Module 𝕜 M] (W : Submodule 𝕜 M) [FiniteDimensional 𝕜 W] :
    ∃ (m : ℕ) (w : Fin m → M), (∀ i, w i ∈ W) ∧ ∀ x ∈ W, ∃ c : Fin m → 𝕜, x = ∑ i, c i • w i := by
  let b := Module.finBasis 𝕜 W
  refine ⟨Module.finrank 𝕜 W, fun i => (b i).val, fun i => (b i).property, fun x hx => ?_⟩
  let y : W := ⟨x, hx⟩
  refine ⟨fun i => b.repr y i, ?_⟩
  have h1 : y.val = (∑ i, b.repr y i • b i : W).val := congr_arg Subtype.val (b.sum_repr y).symm
  rw [AddSubmonoidClass.coe_finsetSum] at h1
  exact h1

private lemma quot_sub_sum_mem_of_span {𝕜 A : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    (J : Ideal A) {m : ℕ} (v : Fin m → A) (c : Fin m → 𝕜) (x : A)
    (hc : Ideal.Quotient.mk J x = ∑ i, c i • Ideal.Quotient.mk J (v i)) :
    x - ∑ i, algebraMap 𝕜 A (c i) * v i ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, hc, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Algebra.smul_def]
  rfl

private lemma pow_maxIdeal_le_of_finrank {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (J : Ideal (localAnalytic 𝕜 E))
    (hfin : FiniteDimensional 𝕜 (localAnalytic 𝕜 E ⧸ J)) :
    (maxIdeal 𝕜 E) ^ (Module.finrank 𝕜 (localAnalytic 𝕜 E ⧸ J)) ≤ J := by
  let q : localAnalytic 𝕜 E →ₗ[𝕜] (localAnalytic 𝕜 E ⧸ J) := (Ideal.Quotient.mkₐ 𝕜 J).toLinearMap
  let V : ℕ → Submodule 𝕜 (localAnalytic 𝕜 E ⧸ J) :=
    fun r => ((maxIdeal 𝕜 E ^ r).restrictScalars 𝕜).map q
  have hfinV : ∀ r, FiniteDimensional 𝕜 (V r) := fun r =>
    Module.Finite.of_injective (V r).subtype Subtype.val_injective
  have hanti : ∀ r, V (r + 1) ≤ V r := fun r =>
    Submodule.map_mono (Ideal.pow_le_pow_right (Nat.le_succ r))
  let k := Module.finrank 𝕜 (localAnalytic 𝕜 E ⧸ J)
  by_cases hVk : V k = ⊥
  · intro x hx
    have hmem : q x ∈ V k := ⟨x, hx, rfl⟩
    rw [hVk, Submodule.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  · have hex : ∃ r < k, V (r + 1) = V r := by
      by_contra hno
      push Not at hno
      have hdec : ∀ r ≤ k, Module.finrank 𝕜 (V r) + r ≤ k := by
        intro r
        induction r with
        | zero => intro _; simpa [k] using Submodule.finrank_le (V 0)
        | succ r ih =>
            intro hr
            have : FiniteDimensional 𝕜 (V r) := hfinV r
            have : FiniteDimensional 𝕜 (V (r + 1)) := hfinV (r + 1)
            have hlt : V (r + 1) < V r := lt_of_le_of_ne (hanti r) (hno r (by omega))
            have hf : Module.finrank 𝕜 (V (r + 1)) < Module.finrank 𝕜 (V r) :=
              Submodule.finrank_lt_finrank_of_lt hlt
            have := ih (by omega)
            omega
      have hk0 : Module.finrank 𝕜 (V k) = 0 := by have := hdec k le_rfl; omega
      have : FiniteDimensional 𝕜 (V k) := hfinV k
      apply hVk
      rw [Submodule.eq_bot_iff]
      intro y hy
      by_contra hy0
      have hspan_le : Submodule.span 𝕜 ({y} : Set (localAnalytic 𝕜 E ⧸ J)) ≤ V k :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)
      have h1 : Module.finrank 𝕜 (Submodule.span 𝕜 ({y} : Set (localAnalytic 𝕜 E ⧸ J))) = 1 :=
        finrank_span_singleton hy0
      have hle : Module.finrank 𝕜 (Submodule.span 𝕜 ({y} : Set (localAnalytic 𝕜 E ⧸ J))) ≤
          Module.finrank 𝕜 (V k) := Submodule.finrank_mono hspan_le
      omega
    rcases hex with ⟨r, hrk, heq⟩
    have hI : (maxIdeal 𝕜 E) ^ r ≤ maxIdeal 𝕜 E * (maxIdeal 𝕜 E) ^ r + J := by
      intro x hx
      have hmem : q x ∈ V (r + 1) := heq.symm ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hyx⟩
      have hpow : (maxIdeal 𝕜 E) ^ (r + 1) = maxIdeal 𝕜 E * (maxIdeal 𝕜 E) ^ r := by
        rw [pow_succ, mul_comm]
      rw [hpow] at hy
      have hdiff : x - y ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        change q x - q y = 0
        rw [hyx, sub_self]
      have : x = y + (x - y) := by ring
      rw [this]
      exact Submodule.add_mem_sup hy hdiff
    have : FiniteDimensional 𝕜 (V r) := hfinV r
    rcases exists_fin_span_of_submodule (V r) with ⟨m, w, hw, hw_span⟩
    have hlift : ∀ i : Fin m, ∃ v : localAnalytic 𝕜 E, v ∈ (maxIdeal 𝕜 E) ^ r ∧ q v = w i :=
      fun i => hw i
    choose v hv hqv using hlift
    have hspan : ∀ x ∈ (maxIdeal 𝕜 E) ^ r,
        ∃ c : Fin m → localAnalytic 𝕜 E, x - ∑ i, c i * v i ∈ J := by
      intro x hx
      rcases hw_span (q x) ⟨x, hx, rfl⟩ with ⟨c, hc⟩
      refine ⟨fun i => algebraMap 𝕜 (localAnalytic 𝕜 E) (c i), ?_⟩
      refine quot_sub_sum_mem_of_span J v c x ?_
      refine hc.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [← hqv i]; rfl
    have hle : (maxIdeal 𝕜 E) ^ r ≤ J := nakayama_aux hI m v hv hspan
    exact (Ideal.pow_le_pow_right hrk.le).trans hle

/-! ### Part 2: Analytic Hadamard lemma and truncated polynomial equivalence -/

private def shiftSeries {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : FormalMultilinearSeries 𝕜 E 𝕜) (v : E) :
    FormalMultilinearSeries 𝕜 E 𝕜 :=
  fun d => (p (d + 1)).curryLeft v

private lemma norm_shiftSeries_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : FormalMultilinearSeries 𝕜 E 𝕜) (v : E) (d : ℕ) :
    ‖shiftSeries p v d‖ ≤ ‖p (d + 1)‖ * ‖v‖ := by
  simpa [shiftSeries, ContinuousMultilinearMap.curryLeft_norm] using
    (p (d + 1)).curryLeft.le_opNorm v

section PolyQuot

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [Fintype ι] [DecidableEq ι]

private def coordGerm (ℓ : ι → (E →L[𝕜] 𝕜)) (i : ι) : localAnalytic 𝕜 E :=
  ⟨Germ.ofFun (ℓ i), ⟨ℓ i, ContinuousLinearMap.analyticAt (ℓ i) 0, rfl⟩⟩

omit [CompleteSpace 𝕜] [CharZero 𝕜] [Fintype ι] [DecidableEq ι] in
private lemma coordGerm_mem_maxIdeal (ℓ : ι → (E →L[𝕜] 𝕜)) (i : ι) :
    coordGerm ℓ i ∈ maxIdeal 𝕜 E := by
  change ℓ i 0 = 0
  exact map_zero _

omit [CharZero 𝕜] in
private lemma maxIdeal_eq_span_coords (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i) :
    maxIdeal 𝕜 E = Ideal.span (Set.range (coordGerm ℓ)) := by
  apply le_antisymm
  · rintro ⟨g, ⟨u, hu, rfl⟩⟩ hg
    have hu0 : u 0 = 0 := hg
    rcases hu with ⟨p, r, hp⟩
    rcases exists_between hp.r_pos with ⟨r', hr'0, hr'lt⟩
    obtain ⟨r₀, rfl⟩ : ∃ r₀ : NNReal, (r₀ : ENNReal) = r' :=
      ⟨r'.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt hr'lt)⟩
    have hr₀_pos : (0 : ℝ) < r₀ := by exact_mod_cast hr'0
    have hr₀_lt_rad : (r₀ : ENNReal) < p.radius := hr'lt.trans_le hp.r_le
    have hsumm : Summable fun d => ‖p d‖ * (r₀ : ℝ) ^ d :=
      p.summable_norm_mul_pow hr₀_lt_rad
    have hbdd : ∃ C : ℝ, ∀ d, ‖p d‖ * (r₀ : ℝ) ^ d ≤ C := by
      have h0 : Tendsto (fun d => ‖p d‖ * (r₀ : ℝ) ^ d) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
      rcases Metric.tendsto_atTop.mp h0 1 one_pos with ⟨N, hN⟩
      refine ⟨1 + ∑ d ∈ Finset.range N, ‖p d‖ * (r₀ : ℝ) ^ d, fun d => ?_⟩
      by_cases hd : d < N
      · have hle : ‖p d‖ * (r₀ : ℝ) ^ d ≤ ∑ k ∈ Finset.range N, ‖p k‖ * (r₀ : ℝ) ^ k :=
          Finset.single_le_sum (f := fun k => ‖p k‖ * (r₀ : ℝ) ^ k)
            (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg r₀.coe_nonneg _))
            (Finset.mem_range.mpr hd)
        linarith
      · have := hN d (Nat.le_of_not_lt hd)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r₀.coe_nonneg _))] at this
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖p k‖ * (r₀ : ℝ) ^ k :=
          Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg r₀.coe_nonneg _)
        linarith
    rcases hbdd with ⟨C, hC⟩
    have hq_rad : ∀ i : ι, (r₀ : ENNReal) ≤ (shiftSeries p (b i)).radius := by
      intro i
      refine FormalMultilinearSeries.le_radius_of_bound _ (‖b i‖ / (r₀ : ℝ) * C) fun d => ?_
      have h1 := norm_shiftSeries_le p (b i) d
      have h2 : ‖shiftSeries p (b i) d‖ * (r₀ : ℝ) ^ d ≤
          ‖b i‖ / (r₀ : ℝ) * (‖p (d + 1)‖ * (r₀ : ℝ) ^ (d + 1)) := by
        rw [pow_succ]
        have hrne : (r₀ : ℝ) ≠ 0 := hr₀_pos.ne'
        have hcalc : ‖b i‖ / (r₀ : ℝ) * (‖p (d + 1)‖ * ((r₀ : ℝ) ^ d * (r₀ : ℝ))) =
            (‖p (d + 1)‖ * ‖b i‖) * (r₀ : ℝ) ^ d := by field_simp [hrne]
        rw [hcalc]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg r₀.coe_nonneg _)
      exact h2.trans (mul_le_mul_of_nonneg_left (hC (d + 1))
        (div_nonneg (norm_nonneg _) hr₀_pos.le))
    have hq_anal : ∀ i : ι, AnalyticAt 𝕜 (shiftSeries p (b i)).sum 0 := fun i => by
      have hpos : 0 < (shiftSeries p (b i)).radius := lt_of_lt_of_le hr'0 (hq_rad i)
      exact ((shiftSeries p (b i)).hasFPowerSeriesOnBall hpos).analyticAt
    let hgerm : ι → localAnalytic 𝕜 E := fun i =>
      ⟨Germ.ofFun (shiftSeries p (b i)).sum, ⟨_, hq_anal i, rfl⟩⟩
    have hdecomp : (⟨Germ.ofFun u, ⟨u, ⟨p, r, hp⟩, rfl⟩⟩ : localAnalytic 𝕜 E) =
        ∑ i : ι, coordGerm ℓ i * hgerm i := by
      apply Subtype.ext
      have hcoe : (∑ i : ι, coordGerm ℓ i * hgerm i : localAnalytic 𝕜 E).val =
          Germ.ofFun (fun x => ∑ i : ι, ℓ i x * (shiftSeries p (b i)).sum x) := by
        rw [AddSubmonoidClass.coe_finsetSum]
        have hsum_coe : ∀ s : Finset ι,
            (∑ i ∈ s, (coordGerm ℓ i * hgerm i).val : Germ (𝓝 (0 : E)) 𝕜) =
            Germ.ofFun (fun x => ∑ i ∈ s, ℓ i x * (shiftSeries p (b i)).sum x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, ih]
              change Germ.ofFun (fun x => ℓ a x * (shiftSeries p (b a)).sum x) +
                Germ.ofFun (fun x => ∑ i ∈ s, ℓ i x * (shiftSeries p (b i)).sum x) = _
              have : (fun x => ∑ i ∈ insert a s, ℓ i x * (shiftSeries p (b i)).sum x) =
                  (fun x => ℓ a x * (shiftSeries p (b a)).sum x) +
                  (fun x => ∑ i ∈ s, ℓ i x * (shiftSeries p (b i)).sum x) := by
                ext x; simp [Finset.sum_insert ha]
              rw [this]; rfl
        exact hsum_coe Finset.univ
      rw [hcoe, Germ.coe_eq]
      have hball : Metric.ball (0 : E) (r₀ : ℝ) ∈ 𝓝 (0 : E) := Metric.ball_mem_nhds 0 hr₀_pos
      filter_upwards [hball] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hx_eb : x ∈ Metric.eball (0 : E) r := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hx).trans (by simpa [ENNReal.ofReal_coe_nnreal] using hr'lt)
      have hsum_u : HasSum (fun d => p d (fun _ => x)) (u x) := by
        simpa using hp.hasSum hx_eb
      have h0 : p 0 (fun _ => x) = 0 := by
        have heq0 : (fun _ : Fin 0 => x) = (fun _ : Fin 0 => (0 : E)) := Subsingleton.elim _ _
        rw [heq0, ← hu0]
        have hs0 := hp.hasSum (Metric.mem_eball_self hp.r_pos)
        rw [add_zero] at hs0
        have hsingle : HasSum (fun d => p d (fun _ => (0 : E))) (p 0 (fun _ => 0)) := by
          refine hasSum_single 0 fun d hd => ?_
          rcases Nat.exists_eq_succ_of_ne_zero hd with ⟨d', rfl⟩
          exact (p (d' + 1)).map_coord_zero 0 rfl
        exact hsingle.unique hs0
      have hq_summ : ∀ i : ι, Summable (fun d => shiftSeries p (b i) d (fun _ => x)) := fun i => by
        have hx_qi : x ∈ Metric.eball (0 : E) (shiftSeries p (b i)).radius := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
          exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hx).trans_le
            (by simpa [ENNReal.ofReal_coe_nnreal] using hq_rad i)
        have hpos : 0 < (shiftSeries p (b i)).radius := lt_of_lt_of_le hr'0 (hq_rad i)
        exact (((shiftSeries p (b i)).hasFPowerSeriesOnBall hpos).hasSum hx_qi).summable
      have hterm : ∀ d, p (d + 1) (fun _ => x) =
          ∑ i : ι, ℓ i x * shiftSeries p (b i) d (fun _ => x) := fun d => by
        have hcons : (fun _ : Fin (d + 1) => x) = Fin.cons (∑ i : ι, ℓ i x • b i) (fun _ => x) := by
          ext j; cases j using Fin.cases with
          | zero => exact hbasis x
          | succ j => rfl
        rw [hcons]
        change (p (d + 1)).curryLeft (∑ i : ι, ℓ i x • b i) (fun _ => x) = _
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        rfl
      have hu_eq : u x = ∑' d, p (d + 1) (fun _ => x) := by
        rw [← hsum_u.tsum_eq, hsum_u.summable.tsum_eq_zero_add, h0, zero_add]
      rw [hu_eq]
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum (fun i _ => (hq_summ i).mul_left (ℓ i x))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tsum_mul_left]
      rfl
    rw [hdecomp]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact coordGerm_mem_maxIdeal ℓ i

private def evalPoly (ℓ : ι → (E →L[𝕜] 𝕜)) : MvPolynomial ι 𝕜 →ₐ[𝕜] localAnalytic 𝕜 E :=
  MvPolynomial.aeval (coordGerm ℓ)

omit [CompleteSpace 𝕜] [CharZero 𝕜] [Fintype ι] [DecidableEq ι] in
private lemma evalPoly_val (ℓ : ι → (E →L[𝕜] 𝕜)) (P : MvPolynomial ι 𝕜) :
    (evalPoly ℓ P).val = Germ.ofFun (fun x => P.eval (fun i => ℓ i x)) := by
  refine MvPolynomial.induction_on (motive := fun P =>
      (evalPoly ℓ P).val = Germ.ofFun (fun x => P.eval (fun i => ℓ i x))) P ?_ ?_ ?_
  · intro c
    simp only [evalPoly, MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  · intro p q hp hq
    rw [map_add]
    change (evalPoly ℓ p).val + (evalPoly ℓ q).val = _
    rw [hp, hq]
    have : (fun x => MvPolynomial.eval (fun i => ℓ i x) (p + q)) =
        (fun x => MvPolynomial.eval (fun i => ℓ i x) p) +
        (fun x => MvPolynomial.eval (fun i => ℓ i x) q) := by
      ext x; simp [MvPolynomial.eval_add]
    rw [this]; rfl
  · intro p i hp
    rw [map_mul]
    change (evalPoly ℓ p).val * (evalPoly ℓ (MvPolynomial.X i)).val = _
    rw [hp]
    have hX : (evalPoly ℓ (MvPolynomial.X i)).val = Germ.ofFun (ℓ i) := by
      simp [evalPoly, coordGerm]
    rw [hX]
    have : (fun x => MvPolynomial.eval (fun j => ℓ j x) (p * MvPolynomial.X i)) =
        (fun x => MvPolynomial.eval (fun j => ℓ j x) p) * (ℓ i) := by
      ext x; simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [this]; rfl

private def bigOIdeal (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (N : ℕ) : Ideal (localAnalytic 𝕜 E) where
  carrier := {g | ∃ u : E → 𝕜, AnalyticAt 𝕜 u 0 ∧ Germ.ofFun u = g.val ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 (0 : E), ‖u x‖ ≤ C * ‖x‖ ^ N}
  zero_mem' := ⟨0, analyticAt_const, rfl, 0, le_rfl, Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu, hua, C₁, hC₁, huO⟩ ⟨v, hv, hvb, C₂, hC₂, hvO⟩
    refine ⟨u + v, hu.add hv, ?_, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
    · change Germ.ofFun u + Germ.ofFun v = a.val + b.val
      rw [hua, hvb]
    · filter_upwards [huO, hvO] with x h1 h2
      calc ‖(u + v) x‖ ≤ ‖u x‖ + ‖v x‖ := norm_add_le _ _
        _ ≤ C₁ * ‖x‖ ^ N + C₂ * ‖x‖ ^ N := add_le_add h1 h2
        _ = (C₁ + C₂) * ‖x‖ ^ N := by ring
  smul_mem' := by
    rintro ⟨a, ⟨v, hv, rfl⟩⟩ b ⟨u, hu, hub, C, hC, huO⟩
    refine ⟨v * u, hv.mul hu, ?_, (‖v 0‖ + 1) * C, mul_nonneg (by positivity) hC, ?_⟩
    · change Germ.ofFun v * Germ.ofFun u = Germ.ofFun v * b.val
      rw [hub]
    · have hlt : ∀ᶠ x in 𝓝 (0 : E), ‖v x‖ < ‖v 0‖ + 1 :=
        hv.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hlt, huO] with x hvx hux
      calc ‖(v * u) x‖ = ‖v x‖ * ‖u x‖ := norm_mul _ _
        _ ≤ (‖v 0‖ + 1) * (C * ‖x‖ ^ N) := mul_le_mul hvx.le hux (norm_nonneg _) (by positivity)
        _ = (‖v 0‖ + 1) * C * ‖x‖ ^ N := by ring

omit [CharZero 𝕜] in
private lemma pow_maxIdeal_le_bigOIdeal (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i) (N : ℕ) :
    (maxIdeal 𝕜 E) ^ N ≤ bigOIdeal 𝕜 E N := by
  have h1 : maxIdeal 𝕜 E ≤ bigOIdeal 𝕜 E 1 := by
    rw [maxIdeal_eq_span_coords b ℓ hbasis, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨ℓ i, ContinuousLinearMap.analyticAt (ℓ i) 0, rfl, ‖ℓ i‖, norm_nonneg _, ?_⟩
    filter_upwards with x
    simpa using (ℓ i).le_opNorm x
  induction N with
  | zero =>
      rintro ⟨g, ⟨u, hu, rfl⟩⟩ _
      refine ⟨u, hu, rfl, ‖u 0‖ + 1, by positivity, ?_⟩
      have hlt : ∀ᶠ x in 𝓝 (0 : E), ‖u x‖ < ‖u 0‖ + 1 :=
        hu.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hlt] with x hx
      simpa using hx.le
  | succ N ih =>
      rw [pow_succ]
      intro g hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro x hx y hy
        rcases ih hx with ⟨u, hu, hux, C₁, hC₁, huO⟩
        rcases h1 hy with ⟨v, hv, hvy, C₂, hC₂, hvO⟩
        refine ⟨u * v, hu.mul hv, ?_, C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
        · change Germ.ofFun u * Germ.ofFun v = x.val * y.val
          rw [hux, hvy]
        · filter_upwards [huO, hvO] with z h1z h2z
          calc ‖(u * v) z‖ = ‖u z‖ * ‖v z‖ := norm_mul _ _
            _ ≤ (C₁ * ‖z‖ ^ N) * (C₂ * ‖z‖ ^ 1) :=
                mul_le_mul h1z h2z (norm_nonneg _) (mul_nonneg hC₁ (pow_nonneg (norm_nonneg _) _))
            _ = (C₁ * C₂) * ‖z‖ ^ (N + 1) := by rw [pow_one, pow_succ]; ring
      · intro x y hx hy
        exact (bigOIdeal 𝕜 E (N + 1)).add_mem hx hy

private def XIdeal (ι 𝕜 : Type*) [CommRing 𝕜] : Ideal (MvPolynomial ι 𝕜) :=
  Ideal.span (Set.range MvPolynomial.X)

private lemma monomial_mem_pow_XIdeal {ι 𝕜 : Type*} [CommRing 𝕜]
    (m : ι →₀ ℕ) (c : 𝕜) (N : ℕ) (hdeg : N ≤ m.sum fun _ k => k) :
    MvPolynomial.monomial m c ∈ (XIdeal ι 𝕜) ^ N := by
  have h1 : MvPolynomial.monomial m 1 ∈ (XIdeal ι 𝕜) ^ N := by
    revert N
    refine Finsupp.induction m ?_ ?_
    · intro N hN
      have hN0 : N = 0 := by simpa using hN
      subst hN0; simp
    · intro i a f hi ha ih N hN
      have hsum : (Finsupp.single i a + f).sum (fun _ k => k) = a + f.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hsum] at hN
      have hsplit : MvPolynomial.monomial (Finsupp.single i a + f) (1 : 𝕜) =
          (MvPolynomial.X i) ^ a * MvPolynomial.monomial f 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hsplit]
      have hXi : (MvPolynomial.X i : MvPolynomial ι 𝕜) ∈ XIdeal ι 𝕜 :=
        Ideal.subset_span ⟨i, rfl⟩
      by_cases hle : N ≤ a
      · have hXa : (MvPolynomial.X i : MvPolynomial ι 𝕜) ^ a ∈ (XIdeal ι 𝕜) ^ N :=
          Ideal.pow_le_pow_right hle (Ideal.pow_mem_pow hXi a)
        exact Ideal.mul_mem_right _ _ hXa
      · have hrest : N - a ≤ f.sum (fun _ k => k) := by omega
        have hfmem : MvPolynomial.monomial f (1 : 𝕜) ∈ (XIdeal ι 𝕜) ^ (N - a) := ih (N - a) hrest
        have hXa : (MvPolynomial.X i : MvPolynomial ι 𝕜) ^ a ∈ (XIdeal ι 𝕜) ^ a :=
          Ideal.pow_mem_pow hXi a
        have hprod := Ideal.mul_mem_mul hXa hfmem
        rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at hprod
  have hmc : MvPolynomial.monomial m c = MvPolynomial.C c * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmc]
  exact Ideal.mul_mem_left _ _ h1

private lemma evalPoly_mem_pow_maxIdeal_iff (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i)
    (hdual : ∀ i j : ι, ℓ i (b j) = if i = j then 1 else 0)
    (P : MvPolynomial ι 𝕜) (N : ℕ) :
    evalPoly ℓ P ∈ (maxIdeal 𝕜 E) ^ N ↔ P ∈ (XIdeal ι 𝕜) ^ N := by
  constructor
  · intro hmem
    have hbigO := pow_maxIdeal_le_bigOIdeal b ℓ hbasis N hmem
    rcases hbigO with ⟨u, _, hu_val, C, hCnn, huO⟩
    have heq : (fun x => P.eval (fun i => ℓ i x)) =ᶠ[𝓝 (0 : E)] u :=
      Germ.coe_eq.mp (by rw [hu_val, evalPoly_val])
    have hPO : ∀ᶠ x in 𝓝 (0 : E), ‖P.eval (fun i => ℓ i x)‖ ≤ C * ‖x‖ ^ N := by
      filter_upwards [heq, huO] with x h1 h2
      rwa [h1]
    have hcomp_zero : ∀ d < N, MvPolynomial.homogeneousComponent d P = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro hdN
          apply MvPolynomial.funext
          intro c
          rw [map_zero]
          let v : E := ∑ j : ι, c j • b j
          have hℓv : ∀ i : ι, ℓ i v = c i := fun i => by
            simp [v, map_sum, map_smul, hdual]
          have htend : Tendsto (fun t : 𝕜 => t • v) (𝓝 (0 : 𝕜)) (𝓝 (0 : E)) := by
            have hcont : Continuous (fun t : 𝕜 => t • v) := continuous_id.smul continuous_const
            simpa using hcont.tendsto (0 : 𝕜)
          have hC : ∀ᶠ t : 𝕜 in 𝓝 (0 : 𝕜), ‖P.eval (fun i => t * c i)‖ ≤ C * ‖t • v‖ ^ N := by
            filter_upwards [htend.eventually hPO] with t ht
            simpa [map_smul, hℓv, smul_eq_mul] using ht
          rcases NormedField.exists_one_lt_norm 𝕜 with ⟨r, hr⟩
          let a : 𝕜 := r⁻¹
          have ha_pos : 0 < ‖a‖ := by
            rw [norm_inv]; exact inv_pos.mpr (lt_trans zero_lt_one hr)
          have ha_lt : ‖a‖ < 1 := by
            rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hr
          have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
          have ha_tend : Tendsto (fun k : ℕ => a ^ k) atTop (𝓝 (0 : 𝕜)) :=
            tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha_lt
          have hC_ev : ∀ᶠ k : ℕ in atTop,
              ‖P.eval (fun i => a ^ k * c i)‖ ≤ C * ‖(a ^ k) • v‖ ^ N :=
            ha_tend.eventually hC
          by_cases hd_gt : P.totalDegree < d
          · have : MvPolynomial.homogeneousComponent d P = 0 := by
              ext m
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
              split_ifs with hm
              · by_contra hne
                have hm_supp : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
                have hle : Finsupp.degree m ≤ P.totalDegree := MvPolynomial.le_totalDegree hm_supp
                omega
              · rfl
            rw [this, map_zero]
          · push Not at hd_gt
            let D := P.totalDegree
            have hP_eval : ∀ t : 𝕜, P.eval (fun i => t * c i) =
                ∑ j ∈ Finset.Ico d (D + 1), t ^ j * (MvPolynomial.homogeneousComponent j P).eval c := by
              intro t
              conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
              rw [map_sum]
              have hterm_hom : ∀ j, (MvPolynomial.homogeneousComponent j P).eval (fun i => t * c i) =
                  t ^ j * (MvPolynomial.homogeneousComponent j P).eval c := fun j => by
                rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
                refine Finset.sum_congr rfl fun m hm => ?_
                have hdeg : Finsupp.degree m = j := by
                  have hne := MvPolynomial.mem_support_iff.mp hm
                  rw [MvPolynomial.coeff_homogeneousComponent] at hne
                  by_contra h; exact hne (if_neg h)
                have hprod : ∏ i : ι, (t * c i) ^ m i =
                    t ^ (∑ i : ι, m i) * ∏ i : ι, c i ^ m i := by
                  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
                have hsum : ∑ i : ι, m i = j := by
                  rw [← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
                  exact hdeg
                rw [hprod, hsum]; ring
              simp_rw [hterm_hom]
              have hsplit : Finset.range (D + 1) = Finset.range d ∪ Finset.Ico d (D + 1) := by
                ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
              have hdisj : Disjoint (Finset.range d) (Finset.Ico d (D + 1)) := by
                rw [Finset.disjoint_left]; intro j hj1 hj2
                simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
              rw [hsplit, Finset.sum_union hdisj]
              have hzero : ∑ j ∈ Finset.range d, t ^ j * (MvPolynomial.homogeneousComponent j P).eval c = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [Finset.mem_range] at hj
                rw [ih j hj (lt_trans hj hdN), map_zero, mul_zero]
              rw [hzero, zero_add]
            have hbound_k : ∀ᶠ k : ℕ in atTop,
                ‖(MvPolynomial.homogeneousComponent d P).eval c +
                  ∑ j ∈ Finset.Ico (d + 1) (D + 1), (a ^ k) ^ (j - d) *
                    (MvPolynomial.homogeneousComponent j P).eval c‖ ≤
                (C * ‖v‖ ^ N) * (‖a‖ ^ (N - d)) ^ k := by
              filter_upwards [hC_ev] with k hk
              have ht_ne : (a ^ k) ^ d ≠ 0 := pow_ne_zero d (pow_ne_zero k ha_ne)
              have hnt_pos : 0 < ‖(a ^ k) ^ d‖ := norm_pos_iff.mpr ht_ne
              have hdiv_eq : P.eval (fun i => a ^ k * c i) =
                  (a ^ k) ^ d * ((MvPolynomial.homogeneousComponent d P).eval c +
                    ∑ j ∈ Finset.Ico (d + 1) (D + 1), (a ^ k) ^ (j - d) *
                      (MvPolynomial.homogeneousComponent j P).eval c) := by
                rw [hP_eval (a ^ k), Finset.sum_eq_sum_Ico_succ_bot (by omega : d < D + 1),
                  mul_add, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j hj => ?_
                have hdj : d ≤ j := by simp only [Finset.mem_Ico] at hj; omega
                rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hdj]
              rw [hdiv_eq, norm_mul, norm_smul, mul_pow] at hk
              have hnorm_pow : ‖(a ^ k) ^ d‖ * (‖a‖ ^ (N - d)) ^ k = ‖a ^ k‖ ^ N := by
                rw [norm_pow, norm_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
                congr 1
                calc k * d + (N - d) * k = (d + (N - d)) * k := by ring
                  _ = N * k := by rw [Nat.add_sub_cancel' hdN.le]
                  _ = k * N := by ring
              have h1 : ‖(a ^ k) ^ d‖ *
                  ‖(MvPolynomial.homogeneousComponent d P).eval c +
                    ∑ j ∈ Finset.Ico (d + 1) (D + 1), (a ^ k) ^ (j - d) *
                      (MvPolynomial.homogeneousComponent j P).eval c‖ ≤
                  ‖(a ^ k) ^ d‖ * ((C * ‖v‖ ^ N) * (‖a‖ ^ (N - d)) ^ k) := by
                calc ‖(a ^ k) ^ d‖ * _
                    ≤ C * (‖a ^ k‖ ^ N * ‖v‖ ^ N) := hk
                  _ = (C * ‖v‖ ^ N) * ‖a ^ k‖ ^ N := by ring
                  _ = (C * ‖v‖ ^ N) * (‖(a ^ k) ^ d‖ * (‖a‖ ^ (N - d)) ^ k) := by rw [← hnorm_pow]
                  _ = ‖(a ^ k) ^ d‖ * ((C * ‖v‖ ^ N) * (‖a‖ ^ (N - d)) ^ k) := by ring
              exact le_of_mul_le_mul_left h1 hnt_pos
            have hlhs_tend : Tendsto (fun k : ℕ =>
                ‖(MvPolynomial.homogeneousComponent d P).eval c +
                  ∑ j ∈ Finset.Ico (d + 1) (D + 1), (a ^ k) ^ (j - d) *
                    (MvPolynomial.homogeneousComponent j P).eval c‖)
                atTop (𝓝 ‖(MvPolynomial.homogeneousComponent d P).eval c‖) := by
              have hsum_tend : Tendsto (fun k : ℕ =>
                  ∑ j ∈ Finset.Ico (d + 1) (D + 1), (a ^ k) ^ (j - d) *
                    (MvPolynomial.homogeneousComponent j P).eval c)
                  atTop (𝓝 (∑ j ∈ Finset.Ico (d + 1) (D + 1), (0 : 𝕜))) := by
                refine tendsto_finsetSum _ fun j hj => ?_
                have hpos : 0 < j - d := by simp only [Finset.mem_Ico] at hj; omega
                have hp : Tendsto (fun k : ℕ => (a ^ k) ^ (j - d)) atTop (𝓝 ((0 : 𝕜) ^ (j - d))) :=
                  ha_tend.pow (j - d)
                rw [zero_pow hpos.ne'] at hp
                simpa using hp.mul_const ((MvPolynomial.homogeneousComponent j P).eval c)
              rw [Finset.sum_const_zero] at hsum_tend
              simpa using (tendsto_const_nhds.add hsum_tend).norm
            have hrhs_tend : Tendsto (fun k : ℕ => (C * ‖v‖ ^ N) * (‖a‖ ^ (N - d)) ^ k)
                atTop (𝓝 0) := by
              have hlt1 : ‖a‖ ^ (N - d) < 1 := pow_lt_one₀ ha_pos.le ha_lt (by omega)
              have hnn : 0 ≤ ‖a‖ ^ (N - d) := pow_nonneg ha_pos.le _
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul (C * ‖v‖ ^ N)
            have hle0 : ‖(MvPolynomial.homogeneousComponent d P).eval c‖ ≤ 0 :=
              le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hbound_k
            exact norm_le_zero_iff.mp hle0
    rw [P.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : N ≤ m.sum fun _ k => k := by
      by_contra hlt
      push Not at hlt
      have h0 := hcomp_zero (Finsupp.degree m) hlt
      have hc : (MvPolynomial.homogeneousComponent (Finsupp.degree m) P).coeff m = 0 := by
        rw [h0, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    exact monomial_mem_pow_XIdeal m (P.coeff m) N hdeg
  · intro hP
    have hmap : (XIdeal ι 𝕜).map (evalPoly ℓ).toRingHom ≤ maxIdeal 𝕜 E := by
      rw [XIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa [evalPoly] using coordGerm_mem_maxIdeal ℓ i
    have hpow : ((XIdeal ι 𝕜) ^ N).map (evalPoly ℓ).toRingHom ≤ (maxIdeal 𝕜 E) ^ N := by
      rw [Ideal.map_pow]
      exact ideal_pow_mono hmap N
    exact hpow (Ideal.mem_map_of_mem _ hP)

omit [CharZero 𝕜] in
private lemma pow_maxIdeal_eq_span_evalPoly (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i) (N : ℕ) :
    (maxIdeal 𝕜 E) ^ N =
      Ideal.span {y | ∃ Q : MvPolynomial ι 𝕜, Q ∈ (XIdeal ι 𝕜) ^ N ∧ y = evalPoly ℓ Q} := by
  apply le_antisymm
  · have hbase : maxIdeal 𝕜 E = Ideal.span (Set.range (coordGerm ℓ)) :=
      maxIdeal_eq_span_coords b ℓ hbasis
    induction N with
    | zero =>
        rw [pow_zero, Ideal.one_eq_top, top_le_iff]
        exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, by simp, by simp⟩) isUnit_one
    | succ M ihM =>
        rw [pow_succ]
        refine Ideal.mul_le.mpr fun a ha c hc => ?_
        have ha' := ihM ha
        rw [hbase] at hc
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨Q, hQ, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
          · rintro _ ⟨i, rfl⟩
            refine Ideal.subset_span ⟨Q * MvPolynomial.X i, ?_, by simp [evalPoly]⟩
            rw [pow_succ]
            exact Ideal.mul_mem_mul hQ (Ideal.subset_span ⟨i, rfl⟩)
          · rw [mul_zero]; exact Ideal.zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact Ideal.add_mem _ hu hv
          · intro r u _ hu; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hu
        · rw [zero_mul]; exact Ideal.zero_mem _
        · intro u v _ _ hu hv; rw [add_mul]; exact Ideal.add_mem _ hu hv
        · intro r u _ hu; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hu
  · rw [Ideal.span_le]
    rintro _ ⟨Q, hQ, rfl⟩
    have hmap : (XIdeal ι 𝕜).map (evalPoly ℓ).toRingHom ≤ maxIdeal 𝕜 E := by
      rw [XIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa [evalPoly] using coordGerm_mem_maxIdeal ℓ i
    have hpow : ((XIdeal ι 𝕜) ^ N).map (evalPoly ℓ).toRingHom ≤ (maxIdeal 𝕜 E) ^ N := by
      rw [Ideal.map_pow]; exact ideal_pow_mono hmap N
    exact hpow (Ideal.mem_map_of_mem _ hQ)

omit [CharZero 𝕜] in
private lemma evalPoly_surj_mod_pow (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i) (N : ℕ) (g : localAnalytic 𝕜 E) :
    ∃ P : MvPolynomial ι 𝕜, g - evalPoly ℓ P ∈ (maxIdeal 𝕜 E) ^ N := by
  induction N generalizing g with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
      rcases ih g with ⟨P, hP⟩
      have hpow_eq := pow_maxIdeal_eq_span_evalPoly b ℓ hbasis N
      have hstep : ∀ x ∈ (maxIdeal 𝕜 E) ^ N,
          ∃ Q : MvPolynomial ι 𝕜, x - evalPoly ℓ Q ∈ (maxIdeal 𝕜 E) ^ (N + 1) := by
        intro x hx
        rw [hpow_eq] at hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨Q, _, rfl⟩
          exact ⟨Q, by simp⟩
        · exact ⟨0, by simp⟩
        · intro u v _ _ ⟨Qu, hQu⟩ ⟨Qv, hQv⟩
          refine ⟨Qu + Qv, ?_⟩
          have : (u + v) - evalPoly ℓ (Qu + Qv) = (u - evalPoly ℓ Qu) + (v - evalPoly ℓ Qv) := by
            rw [map_add]; ring
          rw [this]; exact Ideal.add_mem _ hQu hQv
        · intro r u hu ⟨Qu, hQu⟩
          let c : 𝕜 := evalZero 𝕜 E r
          refine ⟨MvPolynomial.C c * Qu, ?_⟩
          have hr_mem : r - algebraMap 𝕜 (localAnalytic 𝕜 E) c ∈ maxIdeal 𝕜 E := by
            rw [mem_maxIdeal_iff, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
            dsimp only [c]; rw [sub_self]
          have hu_pow : u ∈ (maxIdeal 𝕜 E) ^ N := hpow_eq.symm ▸ hu
          have h1 : (r - algebraMap 𝕜 (localAnalytic 𝕜 E) c) * u ∈ (maxIdeal 𝕜 E) ^ (N + 1) := by
            rw [pow_succ, mul_comm]
            exact Ideal.mul_mem_mul hr_mem hu_pow
          have h2 : algebraMap 𝕜 (localAnalytic 𝕜 E) c * (u - evalPoly ℓ Qu) ∈ (maxIdeal 𝕜 E) ^ (N + 1) :=
            Ideal.mul_mem_left _ _ hQu
          have heq : r • u - evalPoly ℓ (MvPolynomial.C c * Qu) =
              (r - algebraMap 𝕜 (localAnalytic 𝕜 E) c) * u +
                algebraMap 𝕜 (localAnalytic 𝕜 E) c * (u - evalPoly ℓ Qu) := by
            rw [smul_eq_mul, map_mul, evalPoly, MvPolynomial.aeval_C]; ring
          rw [heq]
          exact Ideal.add_mem _ h1 h2
      rcases hstep (g - evalPoly ℓ P) hP with ⟨Q, hQ⟩
      refine ⟨P + Q, ?_⟩
      have : g - evalPoly ℓ (P + Q) = (g - evalPoly ℓ P) - evalPoly ℓ Q := by
        rw [map_add]; ring
      rwa [this]

omit [CharZero 𝕜] in
private def quotAlgEquivOfPowLe (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i)
    (J : Ideal (localAnalytic 𝕜 E)) (N : ℕ) (hN : (maxIdeal 𝕜 E) ^ N ≤ J) :
    (MvPolynomial ι 𝕜 ⧸ J.comap (evalPoly ℓ).toRingHom) ≃ₐ[𝕜] (localAnalytic 𝕜 E ⧸ J) := by
  let q : MvPolynomial ι 𝕜 →ₐ[𝕜] (localAnalytic 𝕜 E ⧸ J) :=
    (Ideal.Quotient.mkₐ 𝕜 J).comp (evalPoly ℓ)
  have hsurj : Function.Surjective q := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
    rcases evalPoly_surj_mod_pow b ℓ hbasis N g with ⟨P, hP⟩
    refine ⟨P, ?_⟩
    change Ideal.Quotient.mk J (evalPoly ℓ P) = Ideal.Quotient.mk J g
    rw [Ideal.Quotient.eq]
    have : evalPoly ℓ P - g = -(g - evalPoly ℓ P) := by ring
    rw [this]
    exact J.neg_mem (hN hP)
  have hker : RingHom.ker q.toRingHom = J.comap (evalPoly ℓ).toRingHom := by
    ext P
    change Ideal.Quotient.mk J (evalPoly ℓ P) = 0 ↔ evalPoly ℓ P ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  exact (Ideal.quotientEquivAlgOfEq 𝕜 hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

private lemma comap_span_eq_add_pow (b : ι → E) (ℓ : ι → (E →L[𝕜] 𝕜))
    (hbasis : ∀ x : E, x = ∑ i : ι, ℓ i x • b i)
    (hdual : ∀ i j : ι, ℓ i (b j) = if i = j then 1 else 0)
    {κ : Type*} (g : κ → localAnalytic 𝕜 E) (P : κ → MvPolynomial ι 𝕜)
    (N : ℕ) (hN : (maxIdeal 𝕜 E) ^ N ≤ Ideal.span (Set.range g))
    (happrox : ∀ j, g j - evalPoly ℓ (P j) ∈ (maxIdeal 𝕜 E) ^ N) :
    (Ideal.span (Set.range g)).comap (evalPoly ℓ).toRingHom =
      Ideal.span (Set.range P) + (XIdeal ι 𝕜) ^ N := by
  apply le_antisymm
  · intro Q hQ
    change evalPoly ℓ Q ∈ Ideal.span (Set.range g) at hQ
    have hmem : ∃ R ∈ Ideal.span (Set.range P), evalPoly ℓ (Q - R) ∈ (maxIdeal 𝕜 E) ^ N := by
      have hex : ∀ x ∈ Ideal.span (Set.range g),
          ∃ R ∈ Ideal.span (Set.range P), x - evalPoly ℓ R ∈ (maxIdeal 𝕜 E) ^ N := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨j, rfl⟩
          exact ⟨P j, Ideal.subset_span ⟨j, rfl⟩, happrox j⟩
        · exact ⟨0, Ideal.zero_mem _, by simp⟩
        · intro u v _ _ ⟨Ru, hRu, hmu⟩ ⟨Rv, hRv, hmv⟩
          refine ⟨Ru + Rv, Ideal.add_mem _ hRu hRv, ?_⟩
          have : (u + v) - evalPoly ℓ (Ru + Rv) = (u - evalPoly ℓ Ru) + (v - evalPoly ℓ Rv) := by
            rw [map_add]; ring
          rw [this]; exact Ideal.add_mem _ hmu hmv
        · intro r u _ ⟨Ru, hRu, hmu⟩
          rcases evalPoly_surj_mod_pow b ℓ hbasis N r with ⟨S, hS⟩
          refine ⟨S * Ru, Ideal.mul_mem_left _ S hRu, ?_⟩
          have heq : r • u - evalPoly ℓ (S * Ru) =
              (r - evalPoly ℓ S) * u + evalPoly ℓ S * (u - evalPoly ℓ Ru) := by
            rw [smul_eq_mul, map_mul]; ring
          rw [heq]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hS) (Ideal.mul_mem_left _ _ hmu)
      rcases hex (evalPoly ℓ Q) hQ with ⟨R, hR, hm⟩
      exact ⟨R, hR, by rwa [map_sub]⟩
    rcases hmem with ⟨R, hR, hdiff⟩
    have hXN : Q - R ∈ (XIdeal ι 𝕜) ^ N :=
      (evalPoly_mem_pow_maxIdeal_iff b ℓ hbasis hdual (Q - R) N).mp hdiff
    have : Q = R + (Q - R) := by ring
    rw [this]
    exact Submodule.add_mem_sup hR hXN
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change evalPoly ℓ (P j) ∈ Ideal.span (Set.range g)
      have : evalPoly ℓ (P j) = g j - (g j - evalPoly ℓ (P j)) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.subset_span ⟨j, rfl⟩) (hN (happrox j))
    · intro Q hQ
      change evalPoly ℓ Q ∈ Ideal.span (Set.range g)
      exact hN ((evalPoly_mem_pow_maxIdeal_iff b ℓ hbasis hdual Q N).mpr hQ)

end PolyQuot

/-! ### Part 3: Polynomial algebra lemmas (complexification, conjugation, tensor product) -/

private lemma ideal_add_pow_le {R : Type*} [CommRing R] (A B : Ideal R) :
    ∀ a b : ℕ, (A + B) ^ (a + b) ≤ A ^ a + B ^ b := by
  intro a
  induction a with
  | zero => intro b; simp
  | succ a iha =>
      intro b
      induction b with
      | zero => simp
      | succ b ihb =>
          have h1 : (A + B) ^ (a + 1 + (b + 1)) = (A + B) * (A + B) ^ (a + b + 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [h1]
          refine Ideal.mul_le.mpr fun x hx y hy => ?_
          rcases Submodule.mem_sup.mp hx with ⟨xa, hxa, xb, hxb, rfl⟩
          rw [add_mul]
          refine Ideal.add_mem _ ?_ ?_
          · have hy' : y ∈ A ^ a + B ^ (b + 1) := by
              have : a + b + 1 = a + (b + 1) := by omega
              rw [this] at hy
              exact iha (b + 1) hy
            rcases Submodule.mem_sup.mp hy' with ⟨ya, hya, yb, hyb, rfl⟩
            rw [mul_add]
            exact Ideal.add_mem _
              (Submodule.mem_sup_left (by rw [pow_succ']; exact Ideal.mul_mem_mul hxa hya))
              (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hyb))
          · have hy' : y ∈ A ^ (a + 1) + B ^ b := by
              have : a + b + 1 = (a + 1) + b := by omega
              rw [this] at hy
              exact ihb hy
            rcases Submodule.mem_sup.mp hy' with ⟨ya, hya, yb, hyb, rfl⟩
            rw [mul_add]
            exact Ideal.add_mem _
              (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hya))
              (Submodule.mem_sup_right (by rw [pow_succ']; exact Ideal.mul_mem_mul hxb hyb))

private def coeffPart {σ : Type*} (part : ℂ → ℝ) (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ Q.support, MvPolynomial.monomial m (part (Q.coeff m))

private lemma coeff_coeffPart {σ : Type*} (part : ℂ → ℝ) (h0 : part 0 = 0)
    (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (coeffPart part Q).coeff m = part (Q.coeff m) := by
  classical
  unfold coeffPart
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp [MvPolynomial.coeff_monomial]
    · intro d _ hd; rw [MvPolynomial.coeff_monomial, if_neg hd]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, h0]
    · intro d hd; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hm (by subst h; exact hd))]

private lemma coeffPart_add_I_mul {σ : Type*} (Q : MvPolynomial σ ℂ) :
    MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.re Q) +
    MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im Q) = Q := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_coeffPart Complex.re Complex.zero_re,
    coeff_coeffPart Complex.im Complex.zero_im]
  apply Complex.ext <;> simp

private lemma coeffPart_sub_I_mul {σ : Type*} (Q : MvPolynomial σ ℂ) :
    MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.re Q) -
    MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im Q) =
    MvPolynomial.map (starRingEnd ℂ) Q := by
  ext m
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    coeff_coeffPart Complex.re Complex.zero_re,
    coeff_coeffPart Complex.im Complex.zero_im]
  apply Complex.ext <;> simp

private lemma finrank_complexification_eq {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) :
    let Iℂ : Ideal (MvPolynomial σ ℂ) := I.map (MvPolynomial.map (algebraMap ℝ ℂ))
    FiniteDimensional ℂ (MvPolynomial σ ℂ ⧸ Iℂ) →
    FiniteDimensional ℝ (MvPolynomial σ ℝ ⧸ I) ∧
    Module.finrank ℝ (MvPolynomial σ ℝ ⧸ I) = Module.finrank ℂ (MvPolynomial σ ℂ ⧸ Iℂ) := by
  intro Iℂ hfinC
  let ι : MvPolynomial σ ℝ →+* MvPolynomial σ ℂ := MvPolynomial.map (algebraMap ℝ ℂ)
  let reL : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
    { toFun := coeffPart Complex.re
      map_add' := fun f g => by
        ext m
        rw [MvPolynomial.coeff_add, coeff_coeffPart Complex.re Complex.zero_re,
          coeff_coeffPart Complex.re Complex.zero_re,
          coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_add, Complex.add_re]
      map_smul' := fun r f => by
        ext m
        rw [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_coeffPart Complex.re Complex.zero_re,
          coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_smul,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          smul_eq_mul] }
  let imL : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ :=
    { toFun := coeffPart Complex.im
      map_add' := fun f g => by
        ext m
        rw [MvPolynomial.coeff_add, coeff_coeffPart Complex.im Complex.zero_im,
          coeff_coeffPart Complex.im Complex.zero_im,
          coeff_coeffPart Complex.im Complex.zero_im, MvPolynomial.coeff_add, Complex.add_im]
      map_smul' := fun r f => by
        ext m
        rw [RingHom.id_apply, MvPolynomial.coeff_smul, coeff_coeffPart Complex.im Complex.zero_im,
          coeff_coeffPart Complex.im Complex.zero_im, MvPolynomial.coeff_smul,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          smul_eq_mul] }
  have hre_ι : ∀ f : MvPolynomial σ ℝ, reL (ι f) = f := fun f => by
    ext m; change (coeffPart Complex.re (ι f)).coeff m = f.coeff m
    rw [coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_map]; simp
  have him_ι : ∀ f : MvPolynomial σ ℝ, imL (ι f) = 0 := fun f => by
    ext m; change (coeffPart Complex.im (ι f)).coeff m = 0
    rw [coeff_coeffPart Complex.im Complex.zero_im, MvPolynomial.coeff_map]; simp
  have hre_I_ι : ∀ f : MvPolynomial σ ℝ, reL (MvPolynomial.C Complex.I * ι f) = 0 := fun f => by
    ext m; change (coeffPart Complex.re _).coeff m = 0
    rw [coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; simp
  have him_I_ι : ∀ f : MvPolynomial σ ℝ, imL (MvPolynomial.C Complex.I * ι f) = f := fun f => by
    ext m; change (coeffPart Complex.im _).coeff m = f.coeff m
    rw [coeff_coeffPart Complex.im Complex.zero_im, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; simp
  have hmem_re_im : ∀ g ∈ Iℂ, reL g ∈ I ∧ imL g ∈ I := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨f, hf, rfl⟩
      rw [hre_ι, him_ι]
      exact ⟨hf, I.zero_mem⟩
    · simp [I.zero_mem]
    · intro x y _ _ hx hy
      rw [map_add, map_add]
      exact ⟨I.add_mem hx.1 hy.1, I.add_mem hx.2 hy.2⟩
    · intro a x _ hx
      have ha : a = ι (reL a) + MvPolynomial.C Complex.I * ι (imL a) :=
        (coeffPart_add_I_mul a).symm
      have hx' : x = ι (reL x) + MvPolynomial.C Complex.I * ι (imL x) :=
        (coeffPart_add_I_mul x).symm
      have hmul : a * x = ι (reL a * reL x - imL a * imL x) +
          MvPolynomial.C Complex.I * ι (reL a * imL x + imL a * reL x) := by
        conv_lhs => rw [ha, hx']
        have hI2 : MvPolynomial.C Complex.I * MvPolynomial.C Complex.I = (-1 : MvPolynomial σ ℂ) := by
          rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
        calc (ι (reL a) + MvPolynomial.C Complex.I * ι (imL a)) * (ι (reL x) + MvPolynomial.C Complex.I * ι (imL x))
            = ι (reL a) * ι (reL x) + (MvPolynomial.C Complex.I * MvPolynomial.C Complex.I) * (ι (imL a) * ι (imL x)) +
              MvPolynomial.C Complex.I * (ι (reL a) * ι (imL x) + ι (imL a) * ι (reL x)) := by ring
          _ = ι (reL a) * ι (reL x) - ι (imL a) * ι (imL x) +
              MvPolynomial.C Complex.I * (ι (reL a) * ι (imL x) + ι (imL a) * ι (reL x)) := by rw [hI2]; ring
          _ = ι (reL a * reL x - imL a * imL x) +
              MvPolynomial.C Complex.I * ι (reL a * imL x + imL a * reL x) := by
                simp only [map_sub, map_add, map_mul]
      change reL (a * x) ∈ I ∧ imL (a * x) ∈ I
      rw [hmul, map_add, hre_ι, hre_I_ι, add_zero, map_add, him_ι, him_I_ι, zero_add]
      exact ⟨I.sub_mem (I.mul_mem_left _ hx.1) (I.mul_mem_left _ hx.2),
        I.add_mem (I.mul_mem_left _ hx.2) (I.mul_mem_left _ hx.1)⟩
  let A := MvPolynomial σ ℝ ⧸ I
  let Aℂ := MvPolynomial σ ℂ ⧸ Iℂ
  let toProd : Aℂ →ₗ[ℝ] A × A :=
    Submodule.liftQ (Iℂ.restrictScalars ℝ)
      ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.comp reL |>.prod ((Ideal.Quotient.mkₐ ℝ I).toLinearMap.comp imL))
      (fun g hg => by
        rw [LinearMap.mem_ker]
        exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_re_im g hg).1)
          (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_re_im g hg).2))
  have htoProd_bij : Function.Bijective toProd := by
    refine ⟨(LinearMap.ker_eq_bot).mp ?_, fun ⟨a, b⟩ => ?_⟩
    · rw [eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rcases Ideal.Quotient.mk_surjective x with ⟨g, rfl⟩
      have hre0 : Ideal.Quotient.mk I (reL g) = 0 := congr_arg Prod.fst hx
      have him0 : Ideal.Quotient.mk I (imL g) = 0 := congr_arg Prod.snd hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hre0 him0
      have hg_mem : g ∈ Iℂ := by
        rw [← coeffPart_add_I_mul g]
        exact Iℂ.add_mem (Ideal.mem_map_of_mem ι hre0)
          (Iℂ.mul_mem_left _ (Ideal.mem_map_of_mem ι him0))
      rw [Submodule.mem_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg_mem
    · rcases Ideal.Quotient.mk_surjective a with ⟨f, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨g, rfl⟩
      refine ⟨Ideal.Quotient.mk Iℂ (ι f + MvPolynomial.C Complex.I * ι g), Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk I (reL (ι f + MvPolynomial.C Complex.I * ι g)) = Ideal.Quotient.mk I f
        rw [map_add, hre_ι, hre_I_ι, add_zero]
      · change Ideal.Quotient.mk I (imL (ι f + MvPolynomial.C Complex.I * ι g)) = Ideal.Quotient.mk I g
        rw [map_add, him_ι, him_I_ι, zero_add]
  let hequiv : Aℂ ≃ₗ[ℝ] A × A := LinearEquiv.ofBijective toProd htoProd_bij
  have : FiniteDimensional ℝ Aℂ := Module.Finite.trans ℂ Aℂ
  have : FiniteDimensional ℝ (A × A) := Module.Finite.equiv hequiv
  have : FiniteDimensional ℝ A := Module.Finite.of_surjective (LinearMap.fst ℝ A A) Prod.fst_surjective
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank ℝ Aℂ = Module.finrank ℝ (A × A) := hequiv.finrank_eq
  rw [Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ Aℂ, Complex.finrank_real_complex] at h1
  change Module.finrank ℝ A = Module.finrank ℂ Aℂ
  omega

private def quotTensorEquiv {σ₁ σ₂ : Type*}
    (I₁ : Ideal (MvPolynomial σ₁ ℂ)) (I₂ : Ideal (MvPolynomial σ₂ ℂ)) :
    let inlEmb : MvPolynomial σ₁ ℂ →ₐ[ℂ] MvPolynomial (σ₁ ⊕ σ₂) ℂ :=
      MvPolynomial.aeval (fun i => MvPolynomial.X (Sum.inl i))
    let inrEmb : MvPolynomial σ₂ ℂ →ₐ[ℂ] MvPolynomial (σ₁ ⊕ σ₂) ℂ :=
      MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inr j))
    (MvPolynomial (σ₁ ⊕ σ₂) ℂ ⧸ (I₁.map inlEmb.toRingHom + I₂.map inrEmb.toRingHom)) ≃ₐ[ℂ]
      ((MvPolynomial σ₁ ℂ ⧸ I₁) ⊗[ℂ] (MvPolynomial σ₂ ℂ ⧸ I₂)) := by
  intro inlEmb inrEmb
  let J := I₁.map inlEmb.toRingHom + I₂.map inrEmb.toRingHom
  let Q := MvPolynomial (σ₁ ⊕ σ₂) ℂ ⧸ J
  let A₁ := MvPolynomial σ₁ ℂ ⧸ I₁
  let A₂ := MvPolynomial σ₂ ℂ ⧸ I₂
  let fwdPoly : MvPolynomial (σ₁ ⊕ σ₂) ℂ →ₐ[ℂ] (A₁ ⊗[ℂ] A₂) :=
    MvPolynomial.aeval (Sum.elim
      (fun i => Ideal.Quotient.mk I₁ (MvPolynomial.X i) ⊗ₜ[ℂ] (1 : A₂))
      (fun j => (1 : A₁) ⊗ₜ[ℂ] Ideal.Quotient.mk I₂ (MvPolynomial.X j)))
  have hfwd_inl : ∀ P : MvPolynomial σ₁ ℂ,
      fwdPoly (inlEmb P) = Ideal.Quotient.mk I₁ P ⊗ₜ[ℂ] (1 : A₂) := by
    intro P
    have hcomp : fwdPoly.comp inlEmb = Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ ℂ I₁) := by
      apply MvPolynomial.algHom_ext; intro i
      simp [fwdPoly, inlEmb, Algebra.TensorProduct.includeLeft_apply]
    exact AlgHom.congr_fun hcomp P
  have hfwd_inr : ∀ P : MvPolynomial σ₂ ℂ,
      fwdPoly (inrEmb P) = (1 : A₁) ⊗ₜ[ℂ] Ideal.Quotient.mk I₂ P := by
    intro P
    have hcomp : fwdPoly.comp inrEmb =
        (Algebra.TensorProduct.includeRight : A₂ →ₐ[ℂ] (A₁ ⊗[ℂ] A₂)).comp (Ideal.Quotient.mkₐ ℂ I₂) := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, fwdPoly, inrEmb, MvPolynomial.aeval_X, Sum.elim_inr,
        Algebra.TensorProduct.includeRight_apply]
      rfl
    exact AlgHom.congr_fun hcomp P
  let fwd : Q →ₐ[ℂ] (A₁ ⊗[ℂ] A₂) :=
    Ideal.Quotient.liftₐ J fwdPoly fun f hf => by
      rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      have hu0 : fwdPoly u = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨P, hP, rfl⟩
          change fwdPoly (inlEmb P) = 0
          rw [hfwd_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hP, TensorProduct.zero_tmul]
        · exact map_zero _
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro a x _ hx; rw [smul_eq_mul, map_mul, hx]; ring
      have hv0 : fwdPoly v = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨P, hP, rfl⟩
          change fwdPoly (inrEmb P) = 0
          rw [hfwd_inr, Ideal.Quotient.eq_zero_iff_mem.mpr hP, TensorProduct.tmul_zero]
        · exact map_zero _
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro a x _ hx; rw [smul_eq_mul, map_mul, hx]; ring
      rw [hu0, hv0, add_zero]
  let ι₁ : A₁ →ₐ[ℂ] Q :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ ℂ J).comp inlEmb) fun P hP => by
      change Ideal.Quotient.mk J (inlEmb P) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hP)
  let ι₂ : A₂ →ₐ[ℂ] Q :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ ℂ J).comp inrEmb) fun P hP => by
      change Ideal.Quotient.mk J (inrEmb P) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _ hP)
  let bwd : (A₁ ⊗[ℂ] A₂) →ₐ[ℂ] Q :=
    Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
      change fwd (bwd (Ideal.Quotient.mk I₁ (MvPolynomial.X i) ⊗ₜ[ℂ] (1 : A₂))) =
        Ideal.Quotient.mk I₁ (MvPolynomial.X i) ⊗ₜ[ℂ] (1 : A₂)
      simp only [bwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change fwd (Ideal.Quotient.mk J (inlEmb (MvPolynomial.X i))) = _
      change fwdPoly (inlEmb (MvPolynomial.X i)) = _
      rw [hfwd_inl]
    · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro j
      change fwd (bwd ((1 : A₁) ⊗ₜ[ℂ] Ideal.Quotient.mk I₂ (MvPolynomial.X j))) =
        (1 : A₁) ⊗ₜ[ℂ] Ideal.Quotient.mk I₂ (MvPolynomial.X j)
      simp only [bwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      change fwd (Ideal.Quotient.mk J (inrEmb (MvPolynomial.X j))) = _
      change fwdPoly (inrEmb (MvPolynomial.X j)) = _
      rw [hfwd_inr]
  · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro s
    cases s with
    | inl i =>
        change bwd (fwd (Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i)))) =
          Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i))
        have h1 : fwd (Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i))) =
            Ideal.Quotient.mk I₁ (MvPolynomial.X i) ⊗ₜ[ℂ] (1 : A₂) := by
          change fwdPoly (MvPolynomial.X (Sum.inl i)) = _
          simp [fwdPoly]
        rw [h1]
        simp only [bwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change Ideal.Quotient.mk J (inlEmb (MvPolynomial.X i)) = _
        simp [inlEmb]
    | inr j =>
        change bwd (fwd (Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr j)))) =
          Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr j))
        have h1 : fwd (Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr j))) =
            (1 : A₁) ⊗ₜ[ℂ] Ideal.Quotient.mk I₂ (MvPolynomial.X j) := by
          change fwdPoly (MvPolynomial.X (Sum.inr j)) = _
          simp [fwdPoly]
        rw [h1]
        simp only [bwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        change Ideal.Quotient.mk J (inrEmb (MvPolynomial.X j)) = _
        simp [inrEmb]

private lemma finrank_conj_ideal_eq {σ : Type*} (I : Ideal (MvPolynomial σ ℂ))
    [FiniteDimensional ℂ (MvPolynomial σ ℂ ⧸ I)] :
    let I' := I.map (MvPolynomial.map (starRingEnd ℂ))
    FiniteDimensional ℂ (MvPolynomial σ ℂ ⧸ I') ∧
    Module.finrank ℂ (MvPolynomial σ ℂ ⧸ I') = Module.finrank ℂ (MvPolynomial σ ℂ ⧸ I) := by
  intro I'
  let conjPoly : MvPolynomial σ ℂ ≃+* MvPolynomial σ ℂ :=
    MvPolynomial.mapEquiv σ Complex.conjAe.toRingEquiv
  have hconj_hom : conjPoly.toRingHom = MvPolynomial.map (starRingEnd ℂ) := rfl
  have hconj_map : I.map conjPoly.toRingHom = I' := by rw [hconj_hom]
  let eRing : (MvPolynomial σ ℂ ⧸ I) ≃+* (MvPolynomial σ ℂ ⧸ I') :=
    Ideal.quotientEquiv I I' conjPoly hconj_map
  let eReal : (MvPolynomial σ ℂ ⧸ I) ≃ₗ[ℝ] (MvPolynomial σ ℂ ⧸ I') :=
    { toFun := eRing
      invFun := eRing.symm
      left_inv := eRing.left_inv
      right_inv := eRing.right_inv
      map_add' := eRing.map_add
      map_smul' := fun r x => by
        rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
        have hsmul : ∀ (K : Ideal (MvPolynomial σ ℂ)) (g : MvPolynomial σ ℂ),
            r • Ideal.Quotient.mk K g = Ideal.Quotient.mk K (MvPolynomial.C (r : ℂ) * g) :=
          fun K g => by
            change Ideal.Quotient.mk K (r • g) = _
            congr 1; ext m; simp [Complex.real_smul]
        rw [RingHom.id_apply, hsmul I f]
        have hmk : ∀ g, eRing (Ideal.Quotient.mk I g) = Ideal.Quotient.mk I' (MvPolynomial.map (starRingEnd ℂ) g) :=
          fun g => rfl
        rw [hmk, hmk, map_mul, MvPolynomial.map_C, Complex.conj_ofReal, ← hsmul I'] }
  have : FiniteDimensional ℝ (MvPolynomial σ ℂ ⧸ I) := Module.Finite.trans ℂ _
  have : FiniteDimensional ℝ (MvPolynomial σ ℂ ⧸ I') := Module.Finite.equiv eReal
  have : FiniteDimensional ℂ (MvPolynomial σ ℂ ⧸ I') :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  refine ⟨inferInstance, ?_⟩
  have h1 := eReal.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ (MvPolynomial σ ℂ ⧸ I),
    ← Module.finrank_mul_finrank ℝ ℂ (MvPolynomial σ ℂ ⧸ I'),
    Complex.finrank_real_complex] at h1
  omega

private def expandℂ (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval (fun j : Fin n =>
    MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))

private lemma changeOfVars_finrank (n k : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ)
    (I₁ : Ideal (MvPolynomial (Fin n) ℂ))
    (hI₁ : I₁ = Ideal.span (Set.range P) + (XIdeal (Fin n) ℂ) ^ (2 * k))
    (hXk_le_I₁ : (XIdeal (Fin n) ℂ) ^ k ≤ I₁)
    (hfin_I₁ : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ I₁))
    (hrank_I₁ : Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ I₁) = k) :
    let PR : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun s =>
      match s with
      | Sum.inl j => coeffPart Complex.re (expandℂ n (P j))
      | Sum.inr j => coeffPart Complex.im (expandℂ n (P j))
    let Iℝ : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
      Ideal.span (Set.range PR) + (XIdeal (Fin n ⊕ Fin n) ℝ) ^ (2 * k)
    FiniteDimensional ℝ (MvPolynomial (Fin n ⊕ Fin n) ℝ ⧸ Iℝ) ∧
    Module.finrank ℝ (MvPolynomial (Fin n ⊕ Fin n) ℝ ⧸ Iℝ) = k ^ 2 := by
  intro PR Iℝ
  let N := 2 * k
  let Iℝℂ : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) := Iℝ.map (MvPolynomial.map (algebraMap ℝ ℂ))
  let fwd : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ
    | Sum.inl j => MvPolynomial.C ((2 : ℂ)⁻¹) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j))
    | Sum.inr j => MvPolynomial.C ((2 * Complex.I)⁻¹) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))
  let bwd : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ
    | Sum.inl j => MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)
    | Sum.inr j => MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)
  have h2C : MvPolynomial.C ((2 : ℂ)⁻¹) * (2 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have h2IC : MvPolynomial.C ((2 * Complex.I)⁻¹) * (2 * MvPolynomial.C Complex.I) =
      (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), map_one]
  have hIC : MvPolynomial.C Complex.I * MvPolynomial.C ((2 * Complex.I)⁻¹) =
      (MvPolynomial.C ((2 : ℂ)⁻¹) : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
    rw [← map_mul]; congr 1; field_simp [Complex.I_ne_zero]
  let Φ : MvPolynomial (Fin n ⊕ Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval fwd) (MvPolynomial.aeval bwd)
      (by
        apply MvPolynomial.algHom_ext; intro s
        cases s with
        | inl j =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
              map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (Sum.inl j)) * h2C
        | inr j =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
              map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (Sum.inr j)) * h2C)
      (by
        apply MvPolynomial.algHom_ext; intro s
        cases s with
        | inl j =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
              map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            linear_combination (MvPolynomial.X (Sum.inl j)) * h2C
        | inr j =>
            simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, fwd, bwd,
              map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            linear_combination (MvPolynomial.X (Sum.inr j)) * h2IC)
  let inlEmb : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j))
  let inrEmb : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inr j))
  let I₂ : Ideal (MvPolynomial (Fin n) ℂ) := I₁.map (MvPolynomial.map (starRingEnd ℂ))
  have hΦ_exp : ∀ Q : MvPolynomial (Fin n) ℂ, Φ (expandℂ n Q) = inlEmb Q := by
    intro Q
    have hcomp : Φ.toAlgHom.comp (expandℂ n) = inlEmb := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, expandℂ, inlEmb, MvPolynomial.aeval_X]
      dsimp only [Φ]
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply]
      simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, fwd]
      rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (Sum.inl j)) * h2C
    exact AlgHom.congr_fun hcomp Q
  have hΦ_conj_exp : ∀ Q : MvPolynomial (Fin n) ℂ,
      Φ (MvPolynomial.map (starRingEnd ℂ) (expandℂ n Q)) =
      inrEmb (MvPolynomial.map (starRingEnd ℂ) Q) := by
    intro Q
    have h1 : MvPolynomial.map (starRingEnd ℂ) (expandℂ n Q) =
        MvPolynomial.aeval (fun j : Fin n =>
          MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))
          (MvPolynomial.map (starRingEnd ℂ) Q) := by
      refine MvPolynomial.induction_on
        (motive := fun Q => MvPolynomial.map (starRingEnd ℂ) (expandℂ n Q) =
          MvPolynomial.aeval (fun j : Fin n =>
            MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))
            (MvPolynomial.map (starRingEnd ℂ) Q)) Q (fun c => ?_) (fun p q hp hq => ?_) (fun p j hp => ?_)
      · simp [expandℂ]
      · simp [map_add, hp, hq]
      · rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        simp [expandℂ, sub_eq_add_neg]
    rw [h1]
    have hcomp : Φ.toAlgHom.comp (MvPolynomial.aeval (fun j : Fin n =>
        MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))) = inrEmb := by
      apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, inrEmb, MvPolynomial.aeval_X]
      dsimp only [Φ]
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply]
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, fwd]
      rw [← mul_assoc, hIC]; linear_combination (MvPolynomial.X (Sum.inr j)) * h2C
    exact AlgHom.congr_fun hcomp (MvPolynomial.map (starRingEnd ℂ) Q)
  have hΦ_X : (XIdeal (Fin n ⊕ Fin n) ℂ).map Φ.toRingHom = XIdeal (Fin n ⊕ Fin n) ℂ := by
    apply le_antisymm
    · rw [XIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      change Φ (MvPolynomial.X s) ∈ XIdeal (Fin n ⊕ Fin n) ℂ
      dsimp only [Φ]
      rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
      cases s with
      | inl j =>
          dsimp only [fwd]
          exact Ideal.mul_mem_left _ _ (Ideal.add_mem _
            (Ideal.subset_span ⟨Sum.inl j, rfl⟩) (Ideal.subset_span ⟨Sum.inr j, rfl⟩))
      | inr j =>
          dsimp only [fwd]
          exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
            (Ideal.subset_span ⟨Sum.inl j, rfl⟩) (Ideal.subset_span ⟨Sum.inr j, rfl⟩))
    · rw [XIdeal, Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      cases s with
      | inl j =>
          have hmem : MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j) ∈
              XIdeal (Fin n ⊕ Fin n) ℂ :=
            Ideal.add_mem _ (Ideal.subset_span ⟨Sum.inl j, rfl⟩)
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inr j, rfl⟩))
          have himg : Φ (MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) =
              MvPolynomial.X (Sum.inl j) := by
            simpa [expandℂ, inlEmb] using hΦ_exp (MvPolynomial.X j)
          rw [← himg]
          exact Ideal.mem_map_of_mem _ hmem
      | inr j =>
          have hmem : MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j) ∈
              XIdeal (Fin n ⊕ Fin n) ℂ :=
            Ideal.sub_mem _ (Ideal.subset_span ⟨Sum.inl j, rfl⟩)
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inr j, rfl⟩))
          have himg : Φ (MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) =
              MvPolynomial.X (Sum.inr j) := by
            have := hΦ_conj_exp (MvPolynomial.X j)
            simpa [expandℂ, inrEmb, sub_eq_add_neg] using this
          rw [← himg]
          exact Ideal.mem_map_of_mem _ hmem
  have hI_eq : Iℝℂ.map Φ.toRingHom = I₁.map inlEmb.toRingHom + I₂.map inrEmb.toRingHom := by
    let ιR : MvPolynomial (Fin n ⊕ Fin n) ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℂ :=
      MvPolynomial.map (algebraMap ℝ ℂ)
    have hIℝℂ_eq : Iℝℂ =
        Ideal.span (Set.range (fun j : Fin n => expandℂ n (P j)) ∪
          Set.range (fun j : Fin n => MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j)))) +
        (XIdeal (Fin n ⊕ Fin n) ℂ) ^ N := by
      have hmap_add : Iℝℂ = (Ideal.span (Set.range PR)).map ιR +
          ((XIdeal (Fin n ⊕ Fin n) ℝ) ^ N).map ιR := Ideal.map_sup ιR _ _
      have hX_map : ((XIdeal (Fin n ⊕ Fin n) ℝ) ^ N).map ιR = (XIdeal (Fin n ⊕ Fin n) ℂ) ^ N := by
        rw [Ideal.map_pow]; congr 1
        rw [XIdeal, XIdeal, Ideal.map_span, ← Set.range_comp]
        congr 1
        ext g
        simp [ιR, Function.comp_def]
      rw [hmap_add, hX_map]
      congr 1
      apply le_antisymm
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        cases s with
        | inl j =>
            have heq : ιR (PR (Sum.inl j)) = MvPolynomial.C ((2 : ℂ)⁻¹) *
                (expandℂ n (P j) + MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j))) := by
              let rP := MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.re (expandℂ n (P j)))
              let iP := MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im (expandℂ n (P j)))
              have h1 : rP + MvPolynomial.C Complex.I * iP = expandℂ n (P j) := coeffPart_add_I_mul _
              have h2 : rP - MvPolynomial.C Complex.I * iP = MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j)) :=
                coeffPart_sub_I_mul _
              calc ιR (PR (Sum.inl j)) = rP := rfl
                _ = MvPolynomial.C ((2 : ℂ)⁻¹) *
                      ((rP + MvPolynomial.C Complex.I * iP) + (rP - MvPolynomial.C Complex.I * iP)) := by
                    linear_combination -rP * h2C
                _ = MvPolynomial.C ((2 : ℂ)⁻¹) *
                      (expandℂ n (P j) + MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j))) := by
                    rw [h1, h2]
            rw [heq]
            exact Ideal.mul_mem_left _ _ (Ideal.add_mem _
              (Ideal.subset_span (Or.inl ⟨j, rfl⟩)) (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
        | inr j =>
            have heq : ιR (PR (Sum.inr j)) = MvPolynomial.C ((2 * Complex.I)⁻¹) *
                (expandℂ n (P j) - MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j))) := by
              let rP := MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.re (expandℂ n (P j)))
              let iP := MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im (expandℂ n (P j)))
              have h1 : rP + MvPolynomial.C Complex.I * iP = expandℂ n (P j) := coeffPart_add_I_mul _
              have h2 : rP - MvPolynomial.C Complex.I * iP = MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j)) :=
                coeffPart_sub_I_mul _
              calc ιR (PR (Sum.inr j)) = iP := rfl
                _ = MvPolynomial.C ((2 * Complex.I)⁻¹) *
                      ((rP + MvPolynomial.C Complex.I * iP) - (rP - MvPolynomial.C Complex.I * iP)) := by
                    linear_combination -iP * h2IC
                _ = MvPolynomial.C ((2 * Complex.I)⁻¹) *
                      (expandℂ n (P j) - MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j))) := by
                    rw [h1, h2]
            rw [heq]
            exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
              (Ideal.subset_span (Or.inl ⟨j, rfl⟩)) (Ideal.subset_span (Or.inr ⟨j, rfl⟩)))
      · rw [Ideal.span_le]
        rintro g (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · dsimp only
          rw [← coeffPart_add_I_mul (expandℂ n (P j))]
          exact Ideal.add_mem _
            (Ideal.mem_map_of_mem ιR (Ideal.subset_span ⟨Sum.inl j, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ιR (Ideal.subset_span ⟨Sum.inr j, rfl⟩)))
        · dsimp only
          rw [← coeffPart_sub_I_mul (expandℂ n (P j))]
          exact Ideal.sub_mem _
            (Ideal.mem_map_of_mem ιR (Ideal.subset_span ⟨Sum.inl j, rfl⟩))
            (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ιR (Ideal.subset_span ⟨Sum.inr j, rfl⟩)))
    rw [hIℝℂ_eq, Submodule.add_eq_sup, Ideal.map_sup, Ideal.map_pow, hΦ_X, ← Submodule.add_eq_sup]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩ | ⟨j, rfl⟩, rfl⟩
        · dsimp only
          change Φ (expandℂ n (P j)) ∈ _
          rw [hΦ_exp]
          exact Submodule.mem_sup_left (Ideal.mem_map_of_mem _
            (hI₁.symm ▸ Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)))
        · dsimp only
          change Φ (MvPolynomial.map (starRingEnd ℂ) (expandℂ n (P j))) ∈ _
          rw [hΦ_conj_exp]
          exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _
            (Ideal.mem_map_of_mem _ (hI₁.symm ▸ Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))))
      · have hX_split : XIdeal (Fin n ⊕ Fin n) ℂ ≤
            (XIdeal (Fin n) ℂ).map inlEmb.toRingHom + (XIdeal (Fin n) ℂ).map inrEmb.toRingHom := by
          rw [XIdeal, Ideal.span_le]
          rintro _ ⟨s, rfl⟩
          cases s with
          | inl j =>
              have h1 : inlEmb.toRingHom (MvPolynomial.X j) = MvPolynomial.X (Sum.inl j) := by simp [inlEmb]
              rw [← h1]
              exact Submodule.mem_sup_left (Ideal.mem_map_of_mem _
                (Ideal.subset_span (⟨j, rfl⟩ : MvPolynomial.X j ∈ Set.range MvPolynomial.X)))
          | inr j =>
              have h1 : inrEmb.toRingHom (MvPolynomial.X j) = MvPolynomial.X (Sum.inr j) := by simp [inrEmb]
              rw [← h1]
              exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _
                (Ideal.subset_span (⟨j, rfl⟩ : MvPolynomial.X j ∈ Set.range MvPolynomial.X)))
        have hXk_I₂ : (XIdeal (Fin n) ℂ) ^ k ≤ I₂ := by
          have h1 : ((XIdeal (Fin n) ℂ) ^ k).map (MvPolynomial.map (starRingEnd ℂ)) ≤ I₂ :=
            Ideal.map_mono hXk_le_I₁
          have h2 : ((XIdeal (Fin n) ℂ) ^ k).map (MvPolynomial.map (starRingEnd ℂ)) = (XIdeal (Fin n) ℂ) ^ k := by
            rw [Ideal.map_pow]; congr 1
            rw [XIdeal, Ideal.map_span]; congr 1; ext g; simp
          rwa [h2] at h1
        calc (XIdeal (Fin n ⊕ Fin n) ℂ) ^ N
            ≤ ((XIdeal (Fin n) ℂ).map inlEmb.toRingHom + (XIdeal (Fin n) ℂ).map inrEmb.toRingHom) ^ (k + k) := by
              have : N = k + k := by omega
              rw [this]; exact ideal_pow_mono hX_split (k + k)
          _ ≤ ((XIdeal (Fin n) ℂ).map inlEmb.toRingHom) ^ k + ((XIdeal (Fin n) ℂ).map inrEmb.toRingHom) ^ k :=
              ideal_add_pow_le _ _ k k
          _ = ((XIdeal (Fin n) ℂ) ^ k).map inlEmb.toRingHom + ((XIdeal (Fin n) ℂ) ^ k).map inrEmb.toRingHom := by
              rw [Ideal.map_pow, Ideal.map_pow]
          _ ≤ I₁.map inlEmb.toRingHom + I₂.map inrEmb.toRingHom :=
              sup_le_sup (Ideal.map_mono hXk_le_I₁) (Ideal.map_mono hXk_I₂)
    · refine sup_le ?_ ?_
      · rw [hI₁, Submodule.add_eq_sup, Ideal.map_sup]
        refine sup_le ?_ ?_
        · rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          refine Submodule.mem_sup_left ?_
          change inlEmb (P j) ∈ _
          rw [← hΦ_exp (P j)]
          exact Ideal.mem_map_of_mem Φ.toRingHom (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
        · refine le_trans ?_ le_sup_right
          rw [Ideal.map_pow]
          refine ideal_pow_mono ?_ N
          rw [XIdeal, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          simp only [inlEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
          exact Ideal.subset_span ⟨Sum.inl j, rfl⟩
      · change (I₁.map (MvPolynomial.map (starRingEnd ℂ))).map inrEmb.toRingHom ≤ _
        rw [hI₁, Ideal.map_map, Submodule.add_eq_sup, Ideal.map_sup]
        refine sup_le ?_ ?_
        · rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          refine Submodule.mem_sup_left ?_
          change inrEmb (MvPolynomial.map (starRingEnd ℂ) (P j)) ∈ _
          rw [← hΦ_conj_exp (P j)]
          exact Ideal.mem_map_of_mem Φ.toRingHom (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
        · refine le_trans ?_ le_sup_right
          rw [Ideal.map_pow]
          refine ideal_pow_mono ?_ N
          rw [XIdeal, Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          simp only [inrEmb, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.map_X, MvPolynomial.aeval_X]
          exact Ideal.subset_span ⟨Sum.inr j, rfl⟩
  have ⟨hfin_I₂, hrank_I₂⟩ := finrank_conj_ideal_eq I₁
  have : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ I₂) := hfin_I₂
  let eT := quotTensorEquiv I₁ I₂
  let eΦ : (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ Iℝℂ) ≃ₐ[ℂ]
      ((MvPolynomial (Fin n) ℂ ⧸ I₁) ⊗[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I₂)) :=
    ((Ideal.quotientEquivAlg Iℝℂ (Iℝℂ.map Φ.toRingHom) Φ rfl).trans
      (Ideal.quotientEquivAlgOfEq ℂ hI_eq)).trans eT
  have : FiniteDimensional ℂ ((MvPolynomial (Fin n) ℂ ⧸ I₁) ⊗[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I₂)) :=
    inferInstance
  have : FiniteDimensional ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ Iℝℂ) :=
    Module.Finite.equiv eΦ.symm.toLinearEquiv
  have ⟨hfin_Iℝ, hrank_Iℝ⟩ := finrank_complexification_eq Iℝ inferInstance
  refine ⟨hfin_Iℝ, ?_⟩
  rw [hrank_Iℝ, eΦ.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct, hrank_I₁, hrank_I₂, hrank_I₁, sq]

/-! ### Part 4: Connecting `milnorAlgebra ℂ` and `milnorAlgebra ℝ` for `Complex.re ∘ f` -/

private def bℂ (n : ℕ) (j : Fin n) : Fin n → ℂ := Pi.single j 1

private def ℓℂ (n : ℕ) (j : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) j

private lemma hbasisℂ (n : ℕ) (x : Fin n → ℂ) : x = ∑ j : Fin n, ℓℂ n j x • bℂ n j := by
  ext i
  simp [ℓℂ, bℂ, Finset.sum_apply, Pi.single_apply]

private lemma hdualℂ (n : ℕ) (i j : Fin n) : ℓℂ n i (bℂ n j) = if i = j then 1 else 0 := by
  simp [ℓℂ, bℂ, Pi.single_apply]

private def bℝ (n : ℕ) : Fin n ⊕ Fin n → (Fin n → ℂ)
  | Sum.inl j => Pi.single j 1
  | Sum.inr j => Pi.single j Complex.I

private def ℓℝ (n : ℕ) : Fin n ⊕ Fin n → ((Fin n → ℂ) →L[ℝ] ℝ)
  | Sum.inl j => Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ)
  | Sum.inr j => Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ)

private lemma hbasisℝ (n : ℕ) (x : Fin n → ℂ) :
    x = ∑ s : Fin n ⊕ Fin n, ℓℝ n s x • bℝ n s := by
  ext i
  rw [Fintype.sum_sum_type]
  have h1 : ∀ j : Fin n, ℓℝ n (Sum.inl j) x = (x j).re := fun _ => rfl
  have h2 : ∀ j : Fin n, ℓℝ n (Sum.inr j) x = (x j).im := fun _ => rfl
  simp only [h1, h2, bℝ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.real_smul, mul_one]
  exact (Complex.re_add_im (x i)).symm

private lemma hdualℝ (n : ℕ) (s t : Fin n ⊕ Fin n) :
    ℓℝ n s (bℝ n t) = if s = t then 1 else 0 := by
  cases s with
  | inl i =>
      cases t with
      | inl j =>
          change (Pi.single (M := fun _ : Fin n => ℂ) j (1 : ℂ) i).re =
            if (Sum.inl i : Fin n ⊕ Fin n) = Sum.inl j then 1 else 0
          simp [Pi.single_apply, apply_ite Complex.re]
      | inr j =>
          change (Pi.single (M := fun _ : Fin n => ℂ) j Complex.I i).re =
            if (Sum.inl i : Fin n ⊕ Fin n) = Sum.inr j then 1 else 0
          simp [Pi.single_apply, apply_ite Complex.re]
  | inr i =>
      cases t with
      | inl j =>
          change (Pi.single (M := fun _ : Fin n => ℂ) j (1 : ℂ) i).im =
            if (Sum.inr i : Fin n ⊕ Fin n) = Sum.inl j then 1 else 0
          simp [Pi.single_apply, apply_ite Complex.im]
      | inr j =>
          change (Pi.single (M := fun _ : Fin n => ℂ) j Complex.I i).im =
            if (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr j then 1 else 0
          simp [Pi.single_apply, apply_ite Complex.im]

private def reGerm (n : ℕ) (g : localAnalytic ℂ (Fin n → ℂ)) : localAnalytic ℝ (Fin n → ℂ) :=
  ⟨g.val.map Complex.re, by
    rcases g with ⟨_, ⟨u, hu, rfl⟩⟩
    exact ⟨Complex.re ∘ u, (Complex.reCLM.analyticAt (u 0)).comp (hu.restrictScalars (𝕜 := ℝ)), rfl⟩⟩

private def imGerm (n : ℕ) (g : localAnalytic ℂ (Fin n → ℂ)) : localAnalytic ℝ (Fin n → ℂ) :=
  ⟨g.val.map Complex.im, by
    rcases g with ⟨_, ⟨u, hu, rfl⟩⟩
    exact ⟨Complex.im ∘ u, (Complex.imCLM.analyticAt (u 0)).comp (hu.restrictScalars (𝕜 := ℝ)), rfl⟩⟩

private lemma reGerm_add (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    reGerm n (g + h) = reGerm n g + reGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext; change Germ.ofFun (Complex.re ∘ (u + v)) = Germ.ofFun (Complex.re ∘ u) + Germ.ofFun (Complex.re ∘ v)
  have : Complex.re ∘ (u + v) = Complex.re ∘ u + Complex.re ∘ v := by ext x; simp
  rw [this]; rfl

private lemma imGerm_add (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    imGerm n (g + h) = imGerm n g + imGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext; change Germ.ofFun (Complex.im ∘ (u + v)) = Germ.ofFun (Complex.im ∘ u) + Germ.ofFun (Complex.im ∘ v)
  have : Complex.im ∘ (u + v) = Complex.im ∘ u + Complex.im ∘ v := by ext x; simp
  rw [this]; rfl

private lemma reGerm_sub (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    reGerm n (g - h) = reGerm n g - reGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext; change Germ.ofFun (Complex.re ∘ (u - v)) = Germ.ofFun (Complex.re ∘ u) - Germ.ofFun (Complex.re ∘ v)
  have : Complex.re ∘ (u - v) = Complex.re ∘ u - Complex.re ∘ v := by ext x; simp
  rw [this]; rfl

private lemma imGerm_sub (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    imGerm n (g - h) = imGerm n g - imGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext; change Germ.ofFun (Complex.im ∘ (u - v)) = Germ.ofFun (Complex.im ∘ u) - Germ.ofFun (Complex.im ∘ v)
  have : Complex.im ∘ (u - v) = Complex.im ∘ u - Complex.im ∘ v := by ext x; simp
  rw [this]; rfl

private lemma reGerm_mul (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    reGerm n (g * h) = reGerm n g * reGerm n h - imGerm n g * imGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext
  change Germ.ofFun (Complex.re ∘ (u * v)) =
    Germ.ofFun (Complex.re ∘ u) * Germ.ofFun (Complex.re ∘ v) -
    Germ.ofFun (Complex.im ∘ u) * Germ.ofFun (Complex.im ∘ v)
  have : Complex.re ∘ (u * v) = (Complex.re ∘ u) * (Complex.re ∘ v) - (Complex.im ∘ u) * (Complex.im ∘ v) := by
    ext x; simp [Complex.mul_re]
  rw [this]; rfl

private lemma imGerm_mul (n : ℕ) (g h : localAnalytic ℂ (Fin n → ℂ)) :
    imGerm n (g * h) = reGerm n g * imGerm n h + imGerm n g * reGerm n h := by
  rcases g with ⟨_, ⟨u, hu, rfl⟩⟩; rcases h with ⟨_, ⟨v, hv, rfl⟩⟩
  apply Subtype.ext
  change Germ.ofFun (Complex.im ∘ (u * v)) =
    Germ.ofFun (Complex.re ∘ u) * Germ.ofFun (Complex.im ∘ v) +
    Germ.ofFun (Complex.im ∘ u) * Germ.ofFun (Complex.re ∘ v)
  have : Complex.im ∘ (u * v) = (Complex.re ∘ u) * (Complex.im ∘ v) + (Complex.im ∘ u) * (Complex.re ∘ v) := by
    ext x; simp [Complex.mul_im]
  rw [this]; rfl

private lemma re_im_mem_pow_maxIdeal (n : ℕ) : ∀ (N : ℕ) (g : localAnalytic ℂ (Fin n → ℂ)),
    g ∈ (maxIdeal ℂ (Fin n → ℂ)) ^ N →
    reGerm n g ∈ (maxIdeal ℝ (Fin n → ℂ)) ^ N ∧ imGerm n g ∈ (maxIdeal ℝ (Fin n → ℂ)) ^ N := by
  intro N
  induction N with
  | zero => intro _ _; simp
  | succ N ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg ?_ ?_
      · intro a ha b hb
        have ⟨hra, hia⟩ := ih a ha
        have hrb : reGerm n b ∈ maxIdeal ℝ (Fin n → ℂ) := by
          rcases b with ⟨_, ⟨u, hu, rfl⟩⟩
          have hu0 : u 0 = 0 := hb
          change (u 0).re = 0; rw [hu0]; simp
        have hib : imGerm n b ∈ maxIdeal ℝ (Fin n → ℂ) := by
          rcases b with ⟨_, ⟨u, hu, rfl⟩⟩
          have hu0 : u 0 = 0 := hb
          change (u 0).im = 0; rw [hu0]; simp
        rw [reGerm_mul, imGerm_mul, pow_succ]
        exact ⟨Ideal.sub_mem _ (Ideal.mul_mem_mul hra hrb) (Ideal.mul_mem_mul hia hib),
          Ideal.add_mem _ (Ideal.mul_mem_mul hra hib) (Ideal.mul_mem_mul hia hrb)⟩
      · intro x y ⟨hrx, hix⟩ ⟨hry, hiy⟩
        rw [reGerm_add, imGerm_add]
        exact ⟨Ideal.add_mem _ hrx hry, Ideal.add_mem _ hix hiy⟩

private lemma eval_expandℂ (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    P.eval (fun j => ℓℂ n j x) = (expandℂ n P).eval (fun s => (ℓℝ n s x : ℂ)) := by
  have hcomp : (MvPolynomial.aeval (fun s => (ℓℝ n s x : ℂ))).comp (expandℂ n) =
      MvPolynomial.aeval (fun j => ℓℂ n j x) := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, expandℂ, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    change ((x j).re : ℂ) + Complex.I * ((x j).im : ℂ) = x j
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (x j)
  have h2 := AlgHom.congr_fun hcomp P
  simpa [MvPolynomial.aeval_eq_eval] using h2.symm

private lemma eval_map_real_complex {σ : Type*} (Q : MvPolynomial σ ℝ) (v : σ → ℝ) :
    (MvPolynomial.map (algebraMap ℝ ℂ) Q).eval (fun s => (v s : ℂ)) = ((Q.eval v : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ Q (RingHom.id ℝ) (algebraMap ℝ ℂ) v).symm

private lemma reGerm_evalPolyℂ (n : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    reGerm n (evalPoly (ℓℂ n) P) = evalPoly (ℓℝ n) (coeffPart Complex.re (expandℂ n P)) := by
  apply Subtype.ext
  have h1 : (reGerm n (evalPoly (ℓℂ n) P)).val =
      Germ.ofFun (fun x => (P.eval (fun j => ℓℂ n j x)).re) := by
    change (evalPoly (ℓℂ n) P).val.map Complex.re = _
    rw [evalPoly_val]; rfl
  rw [h1, evalPoly_val, Germ.coe_eq]
  filter_upwards with x
  conv_lhs => rw [eval_expandℂ n P x, ← coeffPart_add_I_mul (expandℂ n P)]
  rw [map_add, map_mul, MvPolynomial.eval_C, eval_map_real_complex, eval_map_real_complex]
  simp

private lemma imGerm_evalPolyℂ (n : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    imGerm n (evalPoly (ℓℂ n) P) = evalPoly (ℓℝ n) (coeffPart Complex.im (expandℂ n P)) := by
  apply Subtype.ext
  have h1 : (imGerm n (evalPoly (ℓℂ n) P)).val =
      Germ.ofFun (fun x => (P.eval (fun j => ℓℂ n j x)).im) := by
    change (evalPoly (ℓℂ n) P).val.map Complex.im = _
    rw [evalPoly_val]; rfl
  rw [h1, evalPoly_val, Germ.coe_eq]
  filter_upwards with x
  conv_lhs => rw [eval_expandℂ n P x, ← coeffPart_add_I_mul (expandℂ n P)]
  rw [map_add, map_mul, MvPolynomial.eval_C, eval_map_real_complex, eval_map_real_complex]
  simp

private lemma pow_maxIdeal_real_le (n k : ℕ)
    (Jℂ : Ideal (localAnalytic ℂ (Fin n → ℂ))) (Jℝ : Ideal (localAnalytic ℝ (Fin n → ℂ)))
    (hpowℂ_k : (maxIdeal ℂ (Fin n → ℂ)) ^ k ≤ Jℂ)
    (hre_im_J : ∀ g ∈ Jℂ, reGerm n g ∈ Jℝ ∧ imGerm n g ∈ Jℝ) :
    (maxIdeal ℝ (Fin n → ℂ)) ^ (2 * k) ≤ Jℝ := by
  let Z : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun j =>
    MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)
  let W : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun j =>
    MvPolynomial.X (Sum.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)
  let KZ : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) := Ideal.span (Set.range Z)
  let KW : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) := Ideal.span (Set.range W)
  have h2C : MvPolynomial.C ((2 : ℂ)⁻¹) * (2 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have h2IC : MvPolynomial.C ((2 * Complex.I)⁻¹) * (2 * MvPolynomial.C Complex.I) =
      (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), map_one]
  have hX_le : XIdeal (Fin n ⊕ Fin n) ℂ ≤ KZ + KW := by
    rw [XIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    cases s with
    | inl j =>
        have heq : MvPolynomial.X (Sum.inl j) = MvPolynomial.C ((2 : ℂ)⁻¹) * (Z j + W j) := by
          dsimp only [Z, W]; linear_combination -(MvPolynomial.X (Sum.inl j)) * h2C
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Submodule.add_mem_sup
          (Ideal.subset_span ⟨j, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩))
    | inr j =>
        have heq : MvPolynomial.X (Sum.inr j) = MvPolynomial.C ((2 * Complex.I)⁻¹) * (Z j - W j) := by
          dsimp only [Z, W]; linear_combination -(MvPolynomial.X (Sum.inr j)) * h2IC
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
          (Submodule.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))
          (Submodule.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))
  have hX_pow : (XIdeal (Fin n ⊕ Fin n) ℂ) ^ (2 * k) ≤ KZ ^ k + KW ^ k := by
    calc (XIdeal (Fin n ⊕ Fin n) ℂ) ^ (2 * k)
        ≤ (KZ + KW) ^ (k + k) := by
          have : 2 * k = k + k := by omega
          rw [this]; exact ideal_pow_mono hX_le (k + k)
      _ ≤ KZ ^ k + KW ^ k := ideal_add_pow_le KZ KW k k
  let evRe : MvPolynomial (Fin n ⊕ Fin n) ℂ → localAnalytic ℝ (Fin n → ℂ) := fun Q =>
    evalPoly (ℓℝ n) (coeffPart Complex.re Q)
  let evIm : MvPolynomial (Fin n ⊕ Fin n) ℂ → localAnalytic ℝ (Fin n → ℂ) := fun Q =>
    evalPoly (ℓℝ n) (coeffPart Complex.im Q)
  have hev_add : ∀ Q₁ Q₂, evRe (Q₁ + Q₂) = evRe Q₁ + evRe Q₂ ∧ evIm (Q₁ + Q₂) = evIm Q₁ + evIm Q₂ := by
    intro Q₁ Q₂
    have hr : coeffPart Complex.re (Q₁ + Q₂) = coeffPart Complex.re Q₁ + coeffPart Complex.re Q₂ := by
      ext m; simp [coeff_coeffPart Complex.re Complex.zero_re]
    have hi : coeffPart Complex.im (Q₁ + Q₂) = coeffPart Complex.im Q₁ + coeffPart Complex.im Q₂ := by
      ext m; simp [coeff_coeffPart Complex.im Complex.zero_im]
    exact ⟨by simp [evRe, hr], by simp [evIm, hi]⟩
  have hev_mul : ∀ Q₁ Q₂,
      evRe (Q₁ * Q₂) = evRe Q₁ * evRe Q₂ - evIm Q₁ * evIm Q₂ ∧
      evIm (Q₁ * Q₂) = evRe Q₁ * evIm Q₂ + evIm Q₁ * evRe Q₂ := by
    intro Q₁ Q₂
    have h1 := coeffPart_add_I_mul Q₁
    have h2 := coeffPart_add_I_mul Q₂
    have hprod : Q₁ * Q₂ =
        MvPolynomial.map (algebraMap ℝ ℂ)
          (coeffPart Complex.re Q₁ * coeffPart Complex.re Q₂ - coeffPart Complex.im Q₁ * coeffPart Complex.im Q₂) +
        MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ)
          (coeffPart Complex.re Q₁ * coeffPart Complex.im Q₂ + coeffPart Complex.im Q₁ * coeffPart Complex.re Q₂) := by
      conv_lhs => rw [← h1, ← h2]
      simp only [map_sub, map_add, map_mul]
      have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ 2 = -1 := by
        rw [← map_pow, Complex.I_sq, map_neg, map_one]
      linear_combination (MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im Q₁) *
        MvPolynomial.map (algebraMap ℝ ℂ) (coeffPart Complex.im Q₂)) * hI2
    have hr : coeffPart Complex.re (Q₁ * Q₂) =
        coeffPart Complex.re Q₁ * coeffPart Complex.re Q₂ - coeffPart Complex.im Q₁ * coeffPart Complex.im Q₂ := by
      ext m
      rw [coeff_coeffPart Complex.re Complex.zero_re, hprod, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      simp
    have hi : coeffPart Complex.im (Q₁ * Q₂) =
        coeffPart Complex.re Q₁ * coeffPart Complex.im Q₂ + coeffPart Complex.im Q₁ * coeffPart Complex.re Q₂ := by
      ext m
      rw [coeff_coeffPart Complex.im Complex.zero_im, hprod, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      simp
    exact ⟨by simp [evRe, evIm, hr], by simp [evRe, evIm, hi]⟩
  have hKZ_in : ∀ Q ∈ KZ ^ k, evRe Q ∈ Jℝ ∧ evIm Q ∈ Jℝ := by
    have hKZ_sub : KZ ^ k ≤ ((XIdeal (Fin n) ℂ) ^ k).map (expandℂ n).toRingHom := by
      rw [Ideal.map_pow, XIdeal, Ideal.map_span]
      refine ideal_pow_mono ?_ k
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨MvPolynomial.X j, ⟨j, rfl⟩, by simp [expandℂ, Z]⟩
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hKZ_sub hQ)
    · rintro _ ⟨R, hR, rfl⟩
      have hRℂ : evalPoly (ℓℂ n) R ∈ Jℂ :=
        hpowℂ_k ((evalPoly_mem_pow_maxIdeal_iff (bℂ n) (ℓℂ n) (hbasisℂ n) (hdualℂ n) R k).mpr hR)
      have ⟨h1, h2⟩ := hre_im_J _ hRℂ
      change evRe (expandℂ n R) ∈ Jℝ ∧ evIm (expandℂ n R) ∈ Jℝ
      dsimp only [evRe, evIm]
      rw [← reGerm_evalPolyℂ, ← imGerm_evalPolyℂ]
      exact ⟨h1, h2⟩
    · exact ⟨by simp [evRe, coeffPart], by simp [evIm, coeffPart]⟩
    · intro x y _ _ ⟨hrx, hix⟩ ⟨hry, hiy⟩
      rw [(hev_add x y).1, (hev_add x y).2]
      exact ⟨Jℝ.add_mem hrx hry, Jℝ.add_mem hix hiy⟩
    · intro a x _ ⟨hrx, hix⟩
      rw [smul_eq_mul, (hev_mul a x).1, (hev_mul a x).2]
      exact ⟨Jℝ.sub_mem (Jℝ.mul_mem_left _ hrx) (Jℝ.mul_mem_left _ hix),
        Jℝ.add_mem (Jℝ.mul_mem_left _ hix) (Jℝ.mul_mem_left _ hrx)⟩
  have hKW_in : ∀ Q ∈ KW ^ k, evRe Q ∈ Jℝ ∧ evIm Q ∈ Jℝ := by
    have hconj_W : ∀ Q, Q ∈ KW ^ k → MvPolynomial.map (starRingEnd ℂ) Q ∈ KZ ^ k := by
      have hmap : KW.map (MvPolynomial.map (starRingEnd ℂ)) ≤ KZ := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        have : MvPolynomial.map (starRingEnd ℂ) (W j) = Z j := by
          simp [W, Z, sub_eq_add_neg]
        rw [this]; exact Ideal.subset_span ⟨j, rfl⟩
      intro Q hQ
      have hpow : (KW ^ k).map (MvPolynomial.map (starRingEnd ℂ)) ≤ KZ ^ k := by
        rw [Ideal.map_pow]; exact ideal_pow_mono hmap k
      exact hpow (Ideal.mem_map_of_mem _ hQ)
    intro Q hQ
    have ⟨hr, hi⟩ := hKZ_in _ (hconj_W Q hQ)
    have hre_eq : coeffPart Complex.re (MvPolynomial.map (starRingEnd ℂ) Q) = coeffPart Complex.re Q := by
      ext m; simp [coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_map]
    have him_eq : coeffPart Complex.im (MvPolynomial.map (starRingEnd ℂ) Q) = -coeffPart Complex.im Q := by
      ext m; simp [coeff_coeffPart Complex.im Complex.zero_im, MvPolynomial.coeff_map]
    simp only [evRe, evIm, hre_eq, him_eq, map_neg] at hr hi
    exact ⟨hr, by simpa using Jℝ.neg_mem hi⟩
  have hXℝ_in : ∀ Q ∈ (XIdeal (Fin n ⊕ Fin n) ℝ) ^ (2 * k), evalPoly (ℓℝ n) Q ∈ Jℝ := by
    intro Q hQ
    have hQℂ : MvPolynomial.map (algebraMap ℝ ℂ) Q ∈ (XIdeal (Fin n ⊕ Fin n) ℂ) ^ (2 * k) := by
      have hmap : (XIdeal (Fin n ⊕ Fin n) ℝ).map (MvPolynomial.map (algebraMap ℝ ℂ)) ≤
          XIdeal (Fin n ⊕ Fin n) ℂ := by
        rw [XIdeal, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        rw [MvPolynomial.map_X]
        exact Ideal.subset_span
          (⟨s, rfl⟩ : MvPolynomial.X s ∈ Set.range (MvPolynomial.X : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ))
      have hpow : ((XIdeal (Fin n ⊕ Fin n) ℝ) ^ (2 * k)).map (MvPolynomial.map (algebraMap ℝ ℂ)) ≤
          (XIdeal (Fin n ⊕ Fin n) ℂ) ^ (2 * k) := by
        rw [Ideal.map_pow]; exact ideal_pow_mono hmap (2 * k)
      exact hpow (Ideal.mem_map_of_mem _ hQ)
    rcases Submodule.mem_sup.mp (hX_pow hQℂ) with ⟨u, hu, v, hv, huv⟩
    have hre_Q : evRe (MvPolynomial.map (algebraMap ℝ ℂ) Q) = evalPoly (ℓℝ n) Q := by
      have : coeffPart Complex.re (MvPolynomial.map (algebraMap ℝ ℂ) Q) = Q := by
        ext m; simp [coeff_coeffPart Complex.re Complex.zero_re, MvPolynomial.coeff_map]
      simp [evRe, this]
    rw [← hre_Q, ← huv, (hev_add u v).1]
    exact Jℝ.add_mem (hKZ_in u hu).1 (hKW_in v hv).1
  rw [pow_maxIdeal_eq_span_evalPoly (bℝ n) (ℓℝ n) (hbasisℝ n) (2 * k), Ideal.span_le]
  rintro _ ⟨Q, hQ, rfl⟩
  exact hXℝ_in Q hQ

private lemma partialC_analytic {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (v : Fin n → ℂ) : AnalyticAt ℂ (fun x => fderiv ℂ f x v) 0 := by
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f 0)).comp hf.fderiv

private lemma fderiv_re_eq_re_fderiv {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (v : Fin n → ℂ) :
    (fun x => fderiv ℝ (Complex.re ∘ f) x v) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      (fun x => (fderiv ℂ f x v).re) := by
  filter_upwards [hf.eventually_analyticAt] with x hx
  have hd : HasFDerivAt f (fderiv ℂ f x) x := hx.differentiableAt.hasFDerivAt
  have hdR : HasFDerivAt (Complex.re ∘ f)
      (Complex.reCLM.comp ((fderiv ℂ f x).restrictScalars ℝ)) x :=
    (Complex.reCLM.hasFDerivAt).comp x (hd.restrictScalars ℝ)
  rw [hdR.fderiv]
  rfl

private lemma main_re (n : ℕ) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0)
    (hfin : FiniteDimensional ℂ (milnorAlgebra ℂ (Fin n → ℂ) f)) :
    FiniteDimensional ℝ (milnorAlgebra ℝ (Fin n → ℂ) (Complex.re ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ (Fin n → ℂ) (Complex.re ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ (Fin n → ℂ) f)) ^ 2 := by
  let E := Fin n → ℂ
  let Jℂ := jacobian ℂ E f
  let Jℝ := jacobian ℝ E (Complex.re ∘ f)
  let k := Module.finrank ℂ (milnorAlgebra ℂ E f)
  let partialC : Fin n → localAnalytic ℂ E := fun j =>
    ⟨Germ.ofFun (fun x => fderiv ℂ f x (bℂ n j)), ⟨_, partialC_analytic hf (bℂ n j), rfl⟩⟩
  let partialR : Fin n ⊕ Fin n → localAnalytic ℝ E := fun s =>
    match s with
    | Sum.inl j => reGerm n (partialC j)
    | Sum.inr j => imGerm n (partialC j)
  have hJℂ_eq : Jℂ = Ideal.span (Set.range partialC) := by
    apply le_antisymm
    · dsimp only [Jℂ]
      unfold jacobian
      rw [Ideal.span_le]
      rintro g ⟨v, hv⟩
      have hg_eq : g = ∑ j : Fin n, algebraMap ℂ (localAnalytic ℂ E) (v j) * partialC j := by
        apply Subtype.ext
        rw [hv, AddSubmonoidClass.coe_finsetSum]
        have hcoe : (∑ j : Fin n, (algebraMap ℂ (localAnalytic ℂ E) (v j) * partialC j).val : Germ (𝓝 (0 : E)) ℂ) =
            Germ.ofFun (fun x => ∑ j : Fin n, v j * fderiv ℂ f x (bℂ n j)) := by
          have hs : ∀ s : Finset (Fin n),
              (∑ j ∈ s, (algebraMap ℂ (localAnalytic ℂ E) (v j) * partialC j).val : Germ (𝓝 (0 : E)) ℂ) =
              Germ.ofFun (fun x => ∑ j ∈ s, v j * fderiv ℂ f x (bℂ n j)) := by
            intro s; induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, ih]
                have : (fun x => ∑ j ∈ insert a s, v j * fderiv ℂ f x (bℂ n j)) =
                    (fun x => v a * fderiv ℂ f x (bℂ n a)) +
                    (fun x => ∑ j ∈ s, v j * fderiv ℂ f x (bℂ n j)) := by
                  ext x; simp [Finset.sum_insert ha]
                rw [this]; rfl
          exact hs Finset.univ
        rw [hcoe, Germ.coe_eq]
        filter_upwards with x
        conv_lhs => rw [hbasisℂ n v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      rw [hg_eq]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨bℂ n j, rfl⟩
  have hJℝ_eq : Jℝ = Ideal.span (Set.range partialR) := by
    have hgen_inl : ∀ j : Fin n, partialR (Sum.inl j) ∈ Jℝ := fun j => by
      refine Ideal.subset_span ⟨bℝ n (Sum.inl j), ?_⟩
      change Germ.ofFun (Complex.re ∘ (fun x => fderiv ℂ f x (bℂ n j))) =
        Germ.ofFun (fun x => fderiv ℝ (Complex.re ∘ f) x (bℝ n (Sum.inl j)))
      rw [Germ.coe_eq]
      exact (fderiv_re_eq_re_fderiv hf (bℂ n j)).symm
    have hgen_inr : ∀ j : Fin n, partialR (Sum.inr j) ∈ Jℝ := fun j => by
      have hneg_mem : -(partialR (Sum.inr j)) ∈ Jℝ := by
        refine Ideal.subset_span ⟨bℝ n (Sum.inr j), ?_⟩
        change -(Germ.ofFun (Complex.im ∘ (fun x => fderiv ℂ f x (bℂ n j)))) =
          Germ.ofFun (fun x => fderiv ℝ (Complex.re ∘ f) x (bℝ n (Sum.inr j)))
        have hneg : (-(Germ.ofFun (Complex.im ∘ (fun x => fderiv ℂ f x (bℂ n j)))) : Germ (𝓝 (0 : E)) ℝ) =
            Germ.ofFun (fun x => -(fderiv ℂ f x (bℂ n j)).im) := rfl
        rw [hneg, Germ.coe_eq]
        filter_upwards [fderiv_re_eq_re_fderiv hf (bℝ n (Sum.inr j))] with x hx
        change (fderiv ℝ (Complex.re ∘ f) x) (bℝ n (Sum.inr j)) = ((fderiv ℂ f x) (bℝ n (Sum.inr j))).re at hx
        change -((fderiv ℂ f x) (bℂ n j)).im = (fderiv ℝ (Complex.re ∘ f) x) (bℝ n (Sum.inr j))
        rw [hx]
        have hb : bℝ n (Sum.inr j) = Complex.I • bℂ n j := by
          ext i; simp [bℝ, bℂ, Pi.single_apply]
        rw [hb, map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
        ring
      have : partialR (Sum.inr j) = -(-(partialR (Sum.inr j))) := by ring
      rw [this]
      exact Jℝ.neg_mem hneg_mem
    apply le_antisymm
    · dsimp only [Jℝ]
      unfold jacobian
      rw [Ideal.span_le]
      rintro g ⟨v, hv⟩
      have hg_eq : g = ∑ j : Fin n,
          (algebraMap ℝ (localAnalytic ℝ E) (v j).re * partialR (Sum.inl j) -
            algebraMap ℝ (localAnalytic ℝ E) (v j).im * partialR (Sum.inr j)) := by
        apply Subtype.ext
        rw [hv, AddSubmonoidClass.coe_finsetSum]
        have hcoe : (∑ j : Fin n,
            (algebraMap ℝ (localAnalytic ℝ E) (v j).re * partialR (Sum.inl j) -
              algebraMap ℝ (localAnalytic ℝ E) (v j).im * partialR (Sum.inr j)).val : Germ (𝓝 (0 : E)) ℝ) =
            Germ.ofFun (fun x => ∑ j : Fin n,
              ((v j).re * (fderiv ℂ f x (bℂ n j)).re - (v j).im * (fderiv ℂ f x (bℂ n j)).im)) := by
          have hs : ∀ s : Finset (Fin n),
              (∑ j ∈ s, (algebraMap ℝ (localAnalytic ℝ E) (v j).re * partialR (Sum.inl j) -
                algebraMap ℝ (localAnalytic ℝ E) (v j).im * partialR (Sum.inr j)).val : Germ (𝓝 (0 : E)) ℝ) =
              Germ.ofFun (fun x => ∑ j ∈ s,
                ((v j).re * (fderiv ℂ f x (bℂ n j)).re - (v j).im * (fderiv ℂ f x (bℂ n j)).im)) := by
            intro s; induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, ih]
                have : (fun x => ∑ j ∈ insert a s,
                    ((v j).re * (fderiv ℂ f x (bℂ n j)).re - (v j).im * (fderiv ℂ f x (bℂ n j)).im)) =
                    (fun x => (v a).re * (fderiv ℂ f x (bℂ n a)).re - (v a).im * (fderiv ℂ f x (bℂ n a)).im) +
                    (fun x => ∑ j ∈ s,
                      ((v j).re * (fderiv ℂ f x (bℂ n j)).re - (v j).im * (fderiv ℂ f x (bℂ n j)).im)) := by
                  ext x; simp [Finset.sum_insert ha]
                rw [this]; rfl
          exact hs Finset.univ
        rw [hcoe, Germ.coe_eq]
        filter_upwards [fderiv_re_eq_re_fderiv hf v] with x hx
        rw [hx]
        conv_lhs => rw [hbasisℂ n v]
        rw [map_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, Complex.mul_re]
        rfl
      rw [hg_eq]
      refine Ideal.sum_mem _ fun j _ => Ideal.sub_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inl j, rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Sum.inr j, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      cases s with
      | inl j => exact hgen_inl j
      | inr j => exact hgen_inr j
  have hre_im_J : ∀ g ∈ Jℂ, reGerm n g ∈ Jℝ ∧ imGerm n g ∈ Jℝ := by
    intro g hg
    rw [hJℂ_eq] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      exact ⟨hJℝ_eq.symm ▸ Ideal.subset_span ⟨Sum.inl j, rfl⟩,
        hJℝ_eq.symm ▸ Ideal.subset_span ⟨Sum.inr j, rfl⟩⟩
    · exact ⟨by change (0 : localAnalytic ℝ E) ∈ Jℝ; exact Jℝ.zero_mem,
        by change (0 : localAnalytic ℝ E) ∈ Jℝ; exact Jℝ.zero_mem⟩
    · intro x y _ _ ⟨hrx, hix⟩ ⟨hry, hiy⟩
      rw [reGerm_add, imGerm_add]
      exact ⟨Jℝ.add_mem hrx hry, Jℝ.add_mem hix hiy⟩
    · intro a x _ ⟨hrx, hix⟩
      rw [smul_eq_mul, reGerm_mul, imGerm_mul]
      exact ⟨Jℝ.sub_mem (Jℝ.mul_mem_left _ hrx) (Jℝ.mul_mem_left _ hix),
        Jℝ.add_mem (Jℝ.mul_mem_left _ hix) (Jℝ.mul_mem_left _ hrx)⟩
  by_cases hk0 : k = 0
  · have hsub : Subsingleton (milnorAlgebra ℂ E f) := Module.finrank_zero_iff.mp hk0
    have h1J : (1 : localAnalytic ℂ E) ∈ Jℂ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact Subsingleton.elim _ _
    have h1R : (1 : localAnalytic ℝ E) ∈ Jℝ := (hre_im_J 1 h1J).1
    have hJℝ_top : Jℝ = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1R isUnit_one
    have hsubR : Subsingleton (milnorAlgebra ℝ E (Complex.re ∘ f)) := by
      refine ⟨fun x y => ?_⟩
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
      change Ideal.Quotient.mk Jℝ a = Ideal.Quotient.mk Jℝ b
      rw [Ideal.Quotient.eq, hJℝ_top]; trivial
    have hfinR : FiniteDimensional ℝ (milnorAlgebra ℝ E (Complex.re ∘ f)) :=
      ⟨⟨∅, by ext x; simp [@Subsingleton.elim _ hsubR x 0]⟩⟩
    exact ⟨hfinR, by
      change Module.finrank ℝ (milnorAlgebra ℝ E (Complex.re ∘ f)) = k ^ 2
      rw [hk0, zero_pow two_ne_zero]
      exact Module.finrank_zero_of_subsingleton⟩
  · let N := 2 * k
    have hpowℂ_k : (maxIdeal ℂ E) ^ k ≤ Jℂ := pow_maxIdeal_le_of_finrank Jℂ hfin
    have hpowℂ_N : (maxIdeal ℂ E) ^ N ≤ Jℂ :=
      (Ideal.pow_le_pow_right (by omega : k ≤ N)).trans hpowℂ_k
    have hpowℝ_N : (maxIdeal ℝ E) ^ N ≤ Jℝ :=
      pow_maxIdeal_real_le n k Jℂ Jℝ hpowℂ_k hre_im_J
    have hchooseP : ∀ j : Fin n, ∃ P : MvPolynomial (Fin n) ℂ,
        partialC j - evalPoly (ℓℂ n) P ∈ (maxIdeal ℂ E) ^ N := fun j =>
      evalPoly_surj_mod_pow (bℂ n) (ℓℂ n) (hbasisℂ n) N (partialC j)
    choose P hP using hchooseP
    let PR : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ := fun s =>
      match s with
      | Sum.inl j => coeffPart Complex.re (expandℂ n (P j))
      | Sum.inr j => coeffPart Complex.im (expandℂ n (P j))
    have hPR : ∀ s : Fin n ⊕ Fin n, partialR s - evalPoly (ℓℝ n) (PR s) ∈ (maxIdeal ℝ E) ^ N := by
      intro s
      cases s with
      | inl j =>
          have h := (re_im_mem_pow_maxIdeal n N _ (hP j)).1
          rwa [reGerm_sub, reGerm_evalPolyℂ] at h
      | inr j =>
          have h := (re_im_mem_pow_maxIdeal n N _ (hP j)).2
          rwa [imGerm_sub, imGerm_evalPolyℂ] at h
    let I₁ : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range P) + (XIdeal (Fin n) ℂ) ^ N
    let Iℝ : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
      Ideal.span (Set.range PR) + (XIdeal (Fin n ⊕ Fin n) ℝ) ^ N
    have hcomapℂ : Jℂ.comap (evalPoly (ℓℂ n)).toRingHom = I₁ := by
      rw [hJℂ_eq]
      exact comap_span_eq_add_pow (bℂ n) (ℓℂ n) (hbasisℂ n) (hdualℂ n) partialC P N
        (hJℂ_eq ▸ hpowℂ_N) hP
    have hcomapℝ : Jℝ.comap (evalPoly (ℓℝ n)).toRingHom = Iℝ := by
      rw [hJℝ_eq]
      exact comap_span_eq_add_pow (bℝ n) (ℓℝ n) (hbasisℝ n) (hdualℝ n) partialR PR N
        (hJℝ_eq ▸ hpowℝ_N) hPR
    let eℂ : (MvPolynomial (Fin n) ℂ ⧸ I₁) ≃ₐ[ℂ] milnorAlgebra ℂ E f :=
      (Ideal.quotientEquivAlgOfEq ℂ hcomapℂ.symm).trans
        (quotAlgEquivOfPowLe (bℂ n) (ℓℂ n) (hbasisℂ n) Jℂ N hpowℂ_N)
    let eℝ : (MvPolynomial (Fin n ⊕ Fin n) ℝ ⧸ Iℝ) ≃ₐ[ℝ] milnorAlgebra ℝ E (Complex.re ∘ f) :=
      (Ideal.quotientEquivAlgOfEq ℝ hcomapℝ.symm).trans
        (quotAlgEquivOfPowLe (bℝ n) (ℓℝ n) (hbasisℝ n) Jℝ N hpowℝ_N)
    have hfin_I₁ : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ I₁) :=
      Module.Finite.equiv eℂ.symm.toLinearEquiv
    have hrank_I₁ : Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ I₁) = k :=
      eℂ.toLinearEquiv.finrank_eq
    have hXk_le_I₁ : (XIdeal (Fin n) ℂ) ^ k ≤ I₁ := by
      rw [← hcomapℂ]
      intro Q hQ
      change evalPoly (ℓℂ n) Q ∈ Jℂ
      exact hpowℂ_k ((evalPoly_mem_pow_maxIdeal_iff (bℂ n) (ℓℂ n) (hbasisℂ n) (hdualℂ n) Q k).mpr hQ)
    have ⟨hfin_Iℝ, hrank_Iℝ⟩ := changeOfVars_finrank n k P I₁ rfl hXk_le_I₁ hfin_I₁ hrank_I₁
    have : FiniteDimensional ℝ (MvPolynomial (Fin n ⊕ Fin n) ℝ ⧸ Iℝ) := hfin_Iℝ
    exact ⟨Module.Finite.equiv eℝ.toLinearEquiv, by
      rw [← eℝ.toLinearEquiv.finrank_eq, hrank_Iℝ]⟩

/-! ### Part 5: Reducing `Complex.im ∘ f` to `Complex.re ∘ ((-I) • f)` and final assembly -/

private lemma main_im (n : ℕ) (f : (Fin n → ℂ) → ℂ) (hf : AnalyticAt ℂ f 0)
    (hfin : FiniteDimensional ℂ (milnorAlgebra ℂ (Fin n → ℂ) f)) :
    FiniteDimensional ℝ (milnorAlgebra ℝ (Fin n → ℂ) (Complex.im ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ (Fin n → ℂ) (Complex.im ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ (Fin n → ℂ) f)) ^ 2 := by
  let g : (Fin n → ℂ) → ℂ := fun x => (-Complex.I) * f x
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.mul hf
  have hre_g : Complex.re ∘ g = Complex.im ∘ f := by
    ext x; simp [g, Complex.mul_re]
  have hJ_eq : jacobian ℂ (Fin n → ℂ) g = jacobian ℂ (Fin n → ℂ) f := by
    have hfderiv_g : ∀ v : Fin n → ℂ,
        (fun x => fderiv ℂ g x v) =ᶠ[𝓝 (0 : Fin n → ℂ)] (fun x => (-Complex.I) * fderiv ℂ f x v) := by
      intro v
      filter_upwards [hf.eventually_analyticAt] with x hx
      have hd : HasFDerivAt g ((-Complex.I) • fderiv ℂ f x) x :=
        hx.differentiableAt.hasFDerivAt.const_smul (-Complex.I)
      rw [hd.fderiv]
      rfl
    apply le_antisymm
    · rw [jacobian, Ideal.span_le]
      rintro a ⟨v, hv⟩
      let dfv : localAnalytic ℂ (Fin n → ℂ) :=
        ⟨Germ.ofFun (fun x => fderiv ℂ f x v), ⟨_, partialC_analytic hf v, rfl⟩⟩
      have ha : a = algebraMap ℂ (localAnalytic ℂ (Fin n → ℂ)) (-Complex.I) * dfv := by
        apply Subtype.ext; rw [hv]
        change Germ.ofFun (fun x => fderiv ℂ g x v) = Germ.ofFun (fun x => (-Complex.I) * fderiv ℂ f x v)
        exact Germ.coe_eq.mpr (hfderiv_g v)
      rw [ha]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    · rw [jacobian, Ideal.span_le]
      rintro a ⟨v, hv⟩
      let dgv : localAnalytic ℂ (Fin n → ℂ) :=
        ⟨Germ.ofFun (fun x => fderiv ℂ g x v), ⟨_, partialC_analytic hg v, rfl⟩⟩
      have ha : a = algebraMap ℂ (localAnalytic ℂ (Fin n → ℂ)) Complex.I * dgv := by
        apply Subtype.ext; rw [hv]
        change Germ.ofFun (fun x => fderiv ℂ f x v) = Germ.ofFun (fun x => Complex.I * fderiv ℂ g x v)
        rw [Germ.coe_eq]
        filter_upwards [hfderiv_g v] with x hx
        rw [hx, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [ha]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  let eJ : milnorAlgebra ℂ (Fin n → ℂ) g ≃ₐ[ℂ] milnorAlgebra ℂ (Fin n → ℂ) f :=
    Ideal.quotientEquivAlgOfEq ℂ hJ_eq
  have : FiniteDimensional ℂ (milnorAlgebra ℂ (Fin n → ℂ) g) :=
    Module.Finite.equiv eJ.symm.toLinearEquiv
  have hres := main_re n g hg inferInstance
  rw [hre_g, eJ.toLinearEquiv.finrank_eq] at hres
  exact hres

end
end MO330563

theorem OMA.solution : type_of% @OMA.S_mo_330563.main := fun n f hf hfin => by
  have h1 := MO330563.main_re n f hf hfin
  have h2 := MO330563.main_im n f hf hfin
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩
