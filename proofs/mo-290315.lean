import OMAStatements.S_mo_290315

/-!
# Disproof of MathOverflow 290315 (Conjunct 1)

We prove that every Borel (`MeasurableSet`) generically Haar-null subset `A ⊆ ℝ`
can be covered by countably many compact Lebesgue-null sets, directly refuting
the first conjunct of `OMA.S_mo_290315.main`.

## Proof Outline
Assume for contradiction that `A ⊆ ℝ` is Borel, `GenHaarNull A`, and cannot be
covered by countably many compact Lebesgue-null sets (`¬ IsSmall A`).
1. By `MeasurableSet.analyticSet`, `A = Set.range f` for a continuous map
   `f : (ℕ → ℕ) → ℝ`.
2. Unpack `GenHaarNull A` into dense open sets `D : ℕ → Set (ProbabilityMeasure ℝ)`
   with `⋂ m, D m ⊆ testMeasures A`.
3. Define the closed kernel `kernel E := closure E \ ⋃ { ratI q | IsSmall (E ∩ ratI q) }`.
   Whenever `¬ IsSmall E`, `kernel E` is closed with `0 < volume (kernel E)`, so by the
   Lebesgue density theorem (`Besicovitch.ae_tendsto_measure_inter_div`) it has a density
   point `p ∈ kernel E`.
4. By induction on `m : ℕ`, construct nested tight open sets `W m ⊆ ProbabilityMeasure ℝ`
   (`closure (W (m+1)) ⊆ W m ∩ D m`), nested compact intervals `I m := [x_m - r_m, x_m + r_m]`,
   and finite disjoint open balls `B(y_{m,j}, δ_{m,j})` indexed by Baire-space prefixes
   `s_{m,j}` of length `≥ m` (with `diam(f '' cyl s_{m,j}) < 2^{-m}`), such that every
   `μ ∈ W m` puts mass `> 1/4 + 2^{-(m+2)}` on `O m := ⋃ j, B(y_{m,j}, δ_{m,j})`, while
   every `z ∈ B(y_{m,j}, δ_{m,j})` hits `H_{m,j}` along a `(1 - 2 η_m)`-fraction of
   `t ∈ I m`. At step `m → m+1`, pick a finite discrete measure in `W m ∩ D m`, average
   over `t ∈ I m` (Fubini) to choose `x_{m+1}`, split each surviving cylinder to diameter
   `< 2^{-(m+1)}`, and perturb atoms to Lebesgue density points of the refined kernels.
5. By Prokhorov's theorem, there exists `μ* ∈ ⋂ m, closure (W m) ⊆ ⋂ m, D m ⊆ testMeasures A`
   with `μ* (⋂ m, O m) ≥ 1/4 > 0`. Picking `x* ∈ ⋂ m, I m`, every `z ∈ ⋂ m, O m` tracks a
   unique branch `α : ℕ → ℕ` with `z - x* = f α ∈ A`, so `⋂ m, O m ⊆ (· + x*) '' A`,
   contradicting `μ* ((· + x*) '' A) = 0`.
-/

namespace OMA.Disproof_mo_290315

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BigOperators Classical

/-! ### Section 1: Residual filter & analytic representation -/

private lemma exists_dense_open_seq_of_mem_residual {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : s ∈ residual X) :
    ∃ D : ℕ → Set X, (∀ m, IsOpen (D m)) ∧ (∀ m, Dense (D m)) ∧ ⋂ m, D m ⊆ s := by
  rw [mem_residual_iff] at hs
  rcases hs with ⟨S, hopen, hdense, hcount, hsub⟩
  by_cases hne : S.Nonempty
  · have : Nonempty S := hne.to_subtype
    have : Countable S := hcount.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat S
    refine ⟨fun m => (e m).1, fun m => hopen _ (e m).2, fun m => hdense _ (e m).2, ?_⟩
    intro x hx
    apply hsub
    intro t ht
    obtain ⟨m, hm⟩ := he ⟨t, ht⟩
    have hx' := mem_iInter.mp hx m
    simpa [hm] using hx'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => dense_univ, ?_⟩
    simpa using hsub

private lemma exists_continuous_surj_of_measurableSet {A : Set ℝ}
    (hA : MeasurableSet A) (hne : A.Nonempty) :
    ∃ f : (ℕ → ℕ) → ℝ, Continuous f ∧ Set.range f = A := by
  have hAn : AnalyticSet A := hA.analyticSet
  rw [AnalyticSet] at hAn
  rcases hAn with rfl | hf
  · exact absurd rfl hne.ne_empty
  · exact hf

/-! ### Section 2: `IsSmall`, closed kernel, and Baire-space splitting -/

private def IsSmall (E : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ E ⊆ ⋃ n, K n

private lemma isSmall_empty : IsSmall (∅ : Set ℝ) :=
  ⟨fun _ => ∅, fun _ => ⟨isCompact_empty, measure_empty⟩, empty_subset _⟩

private lemma isSmall_mono {E₁ E₂ : Set ℝ} (h : E₁ ⊆ E₂) (h₂ : IsSmall E₂) : IsSmall E₁ := by
  rcases h₂ with ⟨K, hK, hcov⟩
  exact ⟨K, hK, h.trans hcov⟩

private lemma isSmall_iUnion {ι : Type*} [Countable ι] {E : ι → Set ℝ}
    (h : ∀ i, IsSmall (E i)) : IsSmall (⋃ i, E i) := by
  by_cases hne : Nonempty ι
  · choose K hK hcov using h
    have : Nonempty (ι × ℕ) := ⟨(hne.some, 0)⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n => K (e n).1 (e n).2, fun n => hK (e n).1 (e n).2, ?_⟩
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases mem_iUnion.mp (hcov i hxi) with ⟨m, hxm⟩
    obtain ⟨n, hn⟩ := he (i, m)
    exact mem_iUnion.mpr ⟨n, by simpa [hn] using hxm⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simpa [iUnion_of_empty] using isSmall_empty

private lemma isSmall_union {E₁ E₂ : Set ℝ} (h₁ : IsSmall E₁) (h₂ : IsSmall E₂) :
    IsSmall (E₁ ∪ E₂) := by
  have h : IsSmall (⋃ b : Bool, bif b then E₁ else E₂) := by
    apply isSmall_iUnion
    intro b
    cases b <;> simpa
  refine isSmall_mono ?_ h
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨true, hx⟩
  · exact mem_iUnion.mpr ⟨false, hx⟩

private lemma isSmall_of_isClosed_volume_zero {F : Set ℝ} (hF : IsClosed F)
    (hv : volume F = 0) : IsSmall F := by
  refine ⟨fun n => F ∩ Set.Icc (-(n : ℝ)) (n : ℝ), fun n => ?_, ?_⟩
  · exact ⟨isCompact_Icc.inter_left hF, measure_mono_null inter_subset_left hv⟩
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine mem_iUnion.mpr ⟨n, hx, ?_⟩
    rw [abs_le] at hn
    exact hn

private def ratI (q : ℚ × ℚ) : Set ℝ := Set.Ioo (q.1 : ℝ) (q.2 : ℝ)

private def kernel (E : Set ℝ) : Set ℝ :=
  closure E \ ⋃ (q : { q : ℚ × ℚ // IsSmall (E ∩ ratI q) }), ratI q.1

private lemma isClosed_kernel (E : Set ℝ) : IsClosed (kernel E) :=
  isClosed_closure.sdiff (isOpen_iUnion fun _ => isOpen_Ioo)

private lemma kernel_subset_closure (E : Set ℝ) : kernel E ⊆ closure E :=
  sdiff_subset

private lemma isSmall_diff_kernel (E : Set ℝ) : IsSmall (E \ kernel E) := by
  have hsub : E \ kernel E ⊆ ⋃ (q : { q : ℚ × ℚ // IsSmall (E ∩ ratI q) }), (E ∩ ratI q.1) := by
    intro x hx
    rcases hx with ⟨hxE, hxK⟩
    have hxcl : x ∈ closure E := subset_closure hxE
    have hxu : x ∈ ⋃ (q : { q : ℚ × ℚ // IsSmall (E ∩ ratI q) }), ratI q.1 := by
      by_contra hnot
      exact hxK ⟨hxcl, hnot⟩
    rcases mem_iUnion.mp hxu with ⟨q, hxq⟩
    exact mem_iUnion.mpr ⟨q, hxE, hxq⟩
  exact isSmall_mono hsub (isSmall_iUnion fun q => q.2)

private lemma not_isSmall_inter_open_of_mem_kernel {E V : Set ℝ} {p : ℝ}
    (hp : p ∈ kernel E) (hV : IsOpen V) (hpV : p ∈ V) : ¬ IsSmall (E ∩ V) := by
  intro hsm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV p hpV
  obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show p - ε < p by linarith)
  obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show p < p + ε by linarith)
  have hsub : ratI (q₁, q₂) ⊆ V := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hsm' : IsSmall (E ∩ ratI (q₁, q₂)) := isSmall_mono (inter_subset_inter_right E hsub) hsm
  apply hp.2
  exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hsm'⟩, ⟨hq₁r, hq₂l⟩⟩

private lemma volume_kernel_pos {E : Set ℝ} (hE : ¬ IsSmall E) : 0 < volume (kernel E) := by
  by_contra h
  have h0 : volume (kernel E) = 0 := le_antisymm (not_lt.mp h) bot_le
  have h1 : IsSmall (kernel E) := isSmall_of_isClosed_volume_zero (isClosed_kernel E) h0
  have h2 : IsSmall (E \ kernel E) := isSmall_diff_kernel E
  apply hE
  refine isSmall_mono ?_ (isSmall_union h1 h2)
  intro x hx
  by_cases hxk : x ∈ kernel E
  · exact Or.inl hxk
  · exact Or.inr ⟨hx, hxk⟩

private def cyl (s : List ℕ) : Set (ℕ → ℕ) :=
  { α | ∀ i : Fin s.length, α i = s[i] }

private def img (f : (ℕ → ℕ) → ℝ) (s : List ℕ) : Set ℝ :=
  f '' cyl s

private lemma cyl_nil : cyl [] = Set.univ := by
  ext α
  simp [cyl]

private lemma cyl_mono {s t : List ℕ} (h : s <+: t) : cyl t ⊆ cyl s := by
  intro α hα i
  rcases h with ⟨u, rfl⟩
  have hi : (i : ℕ) < (s ++ u).length := by
    simp only [List.length_append]
    omega
  have h1 := hα ⟨i, hi⟩
  simpa [List.getElem_append_left i.2] using h1

private lemma img_mono {f : (ℕ → ℕ) → ℝ} {s t : List ℕ} (h : s <+: t) :
    img f t ⊆ img f s :=
  image_mono (cyl_mono h)

private lemma mem_cyl_ofFn (α : ℕ → ℕ) (L : ℕ) :
    α ∈ cyl (List.ofFn (fun i : Fin L => α i)) := by
  intro i
  simp

private lemma prefix_ofFn_of_mem_cyl {s : List ℕ} {α : ℕ → ℕ} (hα : α ∈ cyl s)
    {L : ℕ} (hL : s.length ≤ L) : s <+: List.ofFn (fun i : Fin L => α i) := by
  refine ⟨List.ofFn (fun i : Fin (L - s.length) => α (s.length + i)), ?_⟩
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le hL]
  · intro i hi₁ hi₂
    by_cases his : i < s.length
    · rw [List.getElem_append_left his]
      simpa using (hα ⟨i, his⟩).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt his)]
      simp [Nat.add_sub_of_le (Nat.le_of_not_lt his)]

private lemma exists_cyl_subset_preimage_ball {f : (ℕ → ℕ) → ℝ} (hf : Continuous f)
    (α : ℕ → ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℕ, ∀ β ∈ cyl (List.ofFn (fun i : Fin L => α i)), |f β - f α| < r := by
  have hnhds : f ⁻¹' Metric.ball (f α) r ∈ 𝓝 α :=
    (Metric.isOpen_ball.preimage hf).mem_nhds (Metric.mem_ball_self hr)
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I, t, ht, hsub⟩
  refine ⟨I.sup id + 1, fun β hβ => ?_⟩
  have hmem : β ∈ Set.pi (I : Set ℕ) t := by
    intro i hi
    have hilt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hlen : i < (List.ofFn (fun j : Fin (I.sup id + 1) => α j)).length := by simpa using hilt
    have heq : β i = α i := by
      have h1 := hβ ⟨i, hlen⟩
      simp only [Fin.getElem_fin, List.getElem_ofFn] at h1
      exact h1
    rw [heq]
    exact mem_of_mem_nhds (ht i)
  have hb := hsub hmem
  simpa [Metric.mem_ball, Real.dist_eq] using hb

private lemma splittingLemma {f : (ℕ → ℕ) → ℝ} (hf : Continuous f)
    {s : List ℕ} {U : Set ℝ} (h : ¬ IsSmall (img f s ∩ U)) (m : ℕ) :
    ∃ t : List ℕ, s <+: t ∧ m ≤ t.length ∧
      (∀ u ∈ img f t, ∀ v ∈ img f t, |u - v| < (1 / 2 : ℝ) ^ m) ∧
      ¬ IsSmall (img f t ∩ U) := by
  let Good := { t : List ℕ // s <+: t ∧ m ≤ t.length ∧
    ∀ u ∈ img f t, ∀ v ∈ img f t, |u - v| < (1 / 2 : ℝ) ^ m }
  have hcov : img f s ∩ U ⊆ ⋃ t : Good, (img f t.1 ∩ U) := by
    intro x hx
    rcases hx with ⟨⟨α, hαs, rfl⟩, hxU⟩
    have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ m / 2 := by positivity
    obtain ⟨L₀, hL₀⟩ := exists_cyl_subset_preimage_ball hf α hr
    let L := max (max s.length m) L₀
    let t := List.ofFn (fun i : Fin L => α i)
    have hpre : s <+: t := prefix_ofFn_of_mem_cyl hαs ((le_max_left _ _).trans (le_max_left _ _))
    have hlen : m ≤ t.length := by
      simp only [t, List.length_ofFn]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hdiam : ∀ u ∈ img f t, ∀ v ∈ img f t, |u - v| < (1 / 2 : ℝ) ^ m := by
      rintro u ⟨β, hβ, rfl⟩ v ⟨γ, hγ, rfl⟩
      have hpre₀ : List.ofFn (fun i : Fin L₀ => α i) <+: t :=
        prefix_ofFn_of_mem_cyl (mem_cyl_ofFn α L₀) (by simp [L])
      have hβ' : |f β - f α| < (1 / 2 : ℝ) ^ m / 2 := hL₀ β (cyl_mono hpre₀ hβ)
      have hγ' : |f γ - f α| < (1 / 2 : ℝ) ^ m / 2 := hL₀ γ (cyl_mono hpre₀ hγ)
      have htri : |f β - f γ| ≤ |f β - f α| + |f γ - f α| := by
        simpa [abs_sub_comm (f γ)] using abs_sub_le (f β) (f α) (f γ)
      linarith
    exact mem_iUnion.mpr ⟨⟨t, hpre, hlen, hdiam⟩, ⟨α, mem_cyl_ofFn α L, rfl⟩, hxU⟩
  by_contra hall
  push Not at hall
  apply h
  exact isSmall_mono hcov (isSmall_iUnion fun t => hall t.1 t.2.1 t.2.2.1 t.2.2.2)

/-! ### Section 3: Lebesgue density points, shift robustness, and Fubini pigeonhole -/

private def IsDensityPoint (H : Set ℝ) (p : ℝ) : Prop :=
  p ∈ H ∧ ∀ η > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
    (1 - η) * (2 * r) < (volume (H ∩ Set.Icc (p - r) (p + r))).toReal

private lemma exists_densityPoint {H : Set ℝ} (hH : MeasurableSet H)
    (hpos : 0 < volume H) : ∃ p, IsDensityPoint H p := by
  have hne : volume.restrict H ≠ 0 := by
    intro h0
    have h1 : (volume.restrict H) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at h1
    exact hpos.ne' h1
  have : Filter.NeBot (ae (volume.restrict H)) := ae_neBot.mpr hne
  have hae1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) H
  have hae2 : ∀ᵐ p ∂volume.restrict H, p ∈ H := ae_restrict_mem hH
  have hae := hae1.and hae2
  obtain ⟨p, htend, hpH⟩ := hae.exists
  refine ⟨p, hpH, fun η hη => ?_⟩
  let η' : ℝ := min η (1 / 2)
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hη'le : η' ≤ η := min_le_left _ _
  have hη'half : η' ≤ 1 / 2 := min_le_right _ _
  have hlt1 : ENNReal.ofReal (1 - η') < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - η') < volume (H ∩ Metric.closedBall p r) / volume (Metric.closedBall p r) :=
    htend.eventually (Ioi_mem_nhds hlt1)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  rcases hev with ⟨r₀, hr₀, hball⟩
  refine ⟨r₀, hr₀, fun r hrpos hrlt => ?_⟩
  have hr_mem : r ∈ Metric.ball (0 : ℝ) r₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrpos]
    exact hrlt
  have hdiv : ENNReal.ofReal (1 - η') <
      volume (H ∩ Metric.closedBall p r) / volume (Metric.closedBall p r) :=
    hball ⟨hr_mem, hrpos⟩
  rw [Real.closedBall_eq_Icc, Real.volume_Icc] at hdiv
  have h2r : p + r - (p - r) = 2 * r := by ring
  rw [h2r] at hdiv
  have hden_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
  have hden_ne_top : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (1 - η') * ENNReal.ofReal (2 * r) <
      volume (H ∩ Set.Icc (p - r) (p + r)) := by
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hden_pos.ne') (Or.inl hden_ne_top)).mp hdiv
  rw [← ENNReal.ofReal_mul (by linarith)] at hmul
  have hfin : volume (H ∩ Set.Icc (p - r) (p + r)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hreal : (1 - η') * (2 * r) < (volume (H ∩ Set.Icc (p - r) (p + r))).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by nlinarith) hfin).mp hmul
  nlinarith

private lemma shift_density_bound {H : Set ℝ} {p x z r η δ : ℝ}
    (hr : 0 < r) (hη : 0 < η)
    (hdens : (1 - η) * (2 * r) < (volume (H ∩ Set.Icc (p - r) (p + r))).toReal)
    (hδ : 0 < δ) (hδ_le : δ ≤ η * r / 2) (hz : |z - (p + x)| < δ) :
    (1 - 2 * η) * (2 * r) <
      (volume { t ∈ Set.Ioo (x - r) (x + r) | z - t ∈ H }).toReal := by
  let q := z - x
  have hqp : |q - p| < δ := by
    have : q - p = z - (p + x) := by ring
    rwa [this]
  have hqp' := abs_lt.mp hqp
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left z
  have hpre : (fun t => z - t) ⁻¹' (H ∩ Set.Ioo (q - r) (q + r)) =
      { t ∈ Set.Ioo (x - r) (x + r) | z - t ∈ H } := by
    ext t
    simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_ofPred_eq, q]
    constructor
    · rintro ⟨htH, h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, htH⟩
    · rintro ⟨⟨h1, h2⟩, htH⟩
      exact ⟨htH, by linarith, by linarith⟩
  have hvol_eq : volume { t ∈ Set.Ioo (x - r) (x + r) | z - t ∈ H } =
      volume (H ∩ Set.Ioo (q - r) (q + r)) := by
    rw [← hpre]
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft z
    have he : MeasurePreserving e volume volume := hmp
    exact he.measure_preimage_emb e.measurableEmbedding (H ∩ Set.Ioo (q - r) (q + r))
  rw [hvol_eq]
  have hsub : H ∩ Set.Icc (p - r) (p + r) ⊆
      (H ∩ Set.Ioo (q - r) (q + r)) ∪
      Set.Icc (p - r) (p - r + δ) ∪
      Set.Icc (p + r - δ) (p + r) := by
    intro u hu
    rcases hu with ⟨huH, hu1, hu2⟩
    by_cases h1 : u ≤ q - r
    · exact Or.inl (Or.inr ⟨hu1, by linarith⟩)
    · by_cases h2 : q + r ≤ u
      · exact Or.inr ⟨by linarith, hu2⟩
      · exact Or.inl (Or.inl ⟨huH, lt_of_not_ge h1, lt_of_not_ge h2⟩)
  have hle : volume (H ∩ Set.Icc (p - r) (p + r)) ≤
      volume (H ∩ Set.Ioo (q - r) (q + r)) +
      volume (Set.Icc (p - r) (p - r + δ)) +
      volume (Set.Icc (p + r - δ) (p + r)) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  have hv1 : volume (Set.Icc (p - r) (p - r + δ)) = ENNReal.ofReal δ := by
    rw [Real.volume_Icc]; congr 1; ring
  have hv2 : volume (Set.Icc (p + r - δ) (p + r)) = ENNReal.ofReal δ := by
    rw [Real.volume_Icc]; congr 1; ring
  rw [hv1, hv2] at hle
  have hfinA : volume (H ∩ Set.Ioo (q - r) (q + r)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hle_real : (volume (H ∩ Set.Icc (p - r) (p + r))).toReal ≤
      (volume (H ∩ Set.Ioo (q - r) (q + r))).toReal + δ + δ := by
    have hsum_ne_top :
        volume (H ∩ Set.Ioo (q - r) (q + r)) + ENNReal.ofReal δ + ENNReal.ofReal δ ≠ ⊤ := by
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfinA, ENNReal.ofReal_ne_top⟩,
        ENNReal.ofReal_ne_top⟩
    have h1 := ENNReal.toReal_mono hsum_ne_top hle
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfinA, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top,
        ENNReal.toReal_add hfinA ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] at h1
    exact h1
  have hηr : 0 < η * r := mul_pos hη hr
  nlinarith

private lemma fubini_pigeonhole {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (z : ι → ℝ) (H : ι → Set ℝ) {x r c' : ℝ}
    (hr : 0 < r) (ha : ∀ l, 0 ≤ a l) (hsum : 0 < ∑ l, a l)
    (hH : ∀ l, MeasurableSet (H l))
    (hvol : ∀ l, c' * (2 * r) <
      (volume { t ∈ Set.Ioo (x - r) (x + r) | z l - t ∈ H l }).toReal) :
    ∃ x' ∈ Set.Ioo (x - r) (x + r),
      c' * (∑ l, a l) < ∑ l, if z l - x' ∈ H l then a l else 0 := by
  let I : Set ℝ := Set.Ioo (x - r) (x + r)
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hI_vol : volume I = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hI_real : (volume I).toReal = 2 * r := by
    rw [hI_vol, ENNReal.toReal_ofReal (by linarith)]
  let S : ι → Set ℝ := fun l => { t | z l - t ∈ H l }
  have hS_meas : ∀ l, MeasurableSet (S l) := fun l =>
    (hH l).preimage (measurable_const.sub measurable_id)
  let g : ℝ → ℝ := fun t => ∑ l, (S l).indicator (fun _ => a l) t
  have hint_l : ∀ l, IntegrableOn ((S l).indicator (fun _ => a l)) I volume := by
    intro l
    have hfinI : volume I < ⊤ := by rw [hI_vol]; exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun _ : ℝ => a l) I volume :=
      integrableOn_const (hs := hfinI.ne)
    exact hint_c.indicator (hS_meas l)
  have hint_g : IntegrableOn g I volume :=
    integrable_finsetSum Finset.univ (fun l _ => hint_l l)
  have hint_const : IntegrableOn (fun _ : ℝ => c' * ∑ l, a l) I volume := by
    have hfinI : volume I < ⊤ := by rw [hI_vol]; exact ENNReal.ofReal_lt_top
    exact integrableOn_const (hs := hfinI.ne)
  have hval_l : ∀ l, ∫ t in I, (S l).indicator (fun _ => a l) t =
      (volume { t ∈ I | z l - t ∈ H l }).toReal * a l := by
    intro l
    rw [setIntegral_indicator (hS_meas l), setIntegral_const, smul_eq_mul]
    congr 1
  have hint_g_eq : ∫ t in I, g t =
      ∑ l, (volume { t ∈ I | z l - t ∈ H l }).toReal * a l := by
    change ∫ t in I, (∑ l, (S l).indicator (fun _ => a l) t) = _
    rw [integral_finsetSum _ (fun l _ => hint_l l)]
    exact Finset.sum_congr rfl (fun l _ => hval_l l)
  have hint_c_eq : ∫ t in I, (c' * ∑ l, a l) = (c' * ∑ l, a l) * (2 * r) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    simp [Measure.real, hI_real]
  have hgt : (c' * ∑ l, a l) * (2 * r) < ∫ t in I, g t := by
    rw [hint_g_eq]
    have hpos_l : ∃ l₀ : ι, 0 < a l₀ := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ l, a l ≤ 0 := Finset.sum_nonpos (fun l _ => hall l)
      linarith
    rcases hpos_l with ⟨l₀, hl₀⟩
    have hsum_eq : (c' * ∑ l, a l) * (2 * r) = ∑ l, (c' * (2 * r)) * a l := by
      rw [mul_comm (c' * _), ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsum_eq]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ l₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (hvol l).le (ha l)
    · exact mul_lt_mul_of_pos_right (hvol l₀) hl₀
  by_contra hnot
  push Not at hnot
  have hle_int : ∫ t in I, g t ≤ ∫ t in I, (c' * ∑ l, a l) := by
    refine setIntegral_mono_on hint_g hint_const hI_meas (fun t ht => ?_)
    have h1 := hnot t ht
    have hgeq : g t = ∑ l, if z l - t ∈ H l then a l else 0 := by
      simp [g, S, Set.indicator]
    linarith
  linarith

/-! ### Section 4: Weak topology toolkit on `ProbabilityMeasure ℝ` -/

private noncomputable def discreteMeasure {K : ℕ} (a : Fin K → ℝ) (z : Fin K → ℝ) :
    Measure ℝ :=
  ∑ k : Fin K, ENNReal.ofReal (a k) • Measure.dirac (z k)

private lemma isProbabilityMeasure_discreteMeasure {K : ℕ} {a : Fin K → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : ∑ k, a k = 1) (z : Fin K → ℝ) :
    IsProbabilityMeasure (discreteMeasure a z) := by
  constructor
  simp only [discreteMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k), hsum, ENNReal.ofReal_one]

private noncomputable def discretePM {K : ℕ} (a : Fin K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hsum : ∑ k, a k = 1) (z : Fin K → ℝ) : ProbabilityMeasure ℝ :=
  ⟨discreteMeasure a z, isProbabilityMeasure_discreteMeasure ha hsum z⟩

private lemma discretePM_apply {K : ℕ} {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : ∑ k, a k = 1) (z : Fin K → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    (discretePM a ha hsum z : Measure ℝ) B =
      ∑ k : Fin K, if z k ∈ B then ENNReal.ofReal (a k) else 0 := by
  simp only [discretePM, ProbabilityMeasure.coe_mk, discreteMeasure,
    Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB, Set.indicator]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs <;> simp

private lemma discretePM_real_apply {K : ℕ} {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsum : ∑ k, a k = 1) (z : Fin K → ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    (discretePM a ha hsum z : Measure ℝ).real B =
      ∑ k : Fin K, if z k ∈ B then a k else 0 := by
  rw [Measure.real, discretePM_apply ha hsum z hB]
  rw [ENNReal.toReal_sum (fun k _ => by split_ifs <;> simp)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs
  · exact ENNReal.toReal_ofReal (ha k)
  · simp

private lemma integral_discreteMeasure {K : ℕ} {a : Fin K → ℝ} (ha : ∀ k, 0 ≤ a k)
    (z : Fin K → ℝ) (g : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, g x ∂(discreteMeasure a z) = ∑ k : Fin K, a k * g (z k) := by
  unfold discreteMeasure
  have hint : ∀ k : Fin K, Integrable g (ENNReal.ofReal (a k) • Measure.dirac (z k)) := by
    intro k
    have : IsFiniteMeasure (ENNReal.ofReal (a k) • Measure.dirac (z k)) := by
      constructor
      simp [Measure.smul_apply, ENNReal.ofReal_lt_top]
    exact g.integrable _
  rw [integral_finsetSum_measure (fun k _ => hint k)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (ha k), integral_dirac, smul_eq_mul]

private lemma continuous_discretePM {K : ℕ} (a : Fin K → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hsum : ∑ k, a k = 1) :
    Continuous (fun z : Fin K → ℝ => discretePM a ha hsum z) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  have heq : (fun z : Fin K → ℝ => ∫ x, g x ∂(discretePM a ha hsum z : Measure ℝ)) =
      (fun z : Fin K → ℝ => ∑ k : Fin K, a k * g (z k)) := by
    ext z
    exact integral_discreteMeasure ha z g
  rw [heq]
  exact continuous_finsetSum _ (fun k _ =>
    continuous_const.mul (g.continuous.comp (continuous_apply k)))

private lemma isOpen_setOf_lt_measureReal {U : Set ℝ} (hU : IsOpen U) (c : ℝ) :
    IsOpen { μ : ProbabilityMeasure ℝ | c < (μ : Measure ℝ).real U } := by
  rw [isOpen_iff_mem_nhds]
  intro P hP
  simp only [mem_ofPred_eq] at hP
  set δ : ℝ := (P : Measure ℝ).real U - c
  have hδ : 0 < δ := sub_pos.mpr hP
  have hnhds := ProbabilityMeasure.toMeasure_add_pos_gt_mem_nhds P hU (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hnhds] with Q hQ
  have hPeq : (P : Measure ℝ) U = ENNReal.ofReal ((P : Measure ℝ).real U) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hQeq : (Q : Measure ℝ) U = ENNReal.ofReal ((Q : Measure ℝ).real U) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hQ' : (P : Measure ℝ) U < (Q : Measure ℝ) U + ENNReal.ofReal δ := hQ
  rw [hPeq, hQeq, ← ENNReal.ofReal_add measureReal_nonneg hδ.le] at hQ'
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by linarith [measureReal_nonneg (μ := (Q : Measure ℝ)) (s := U)])).mp hQ'
  linarith

private lemma exists_discretePM_mem_open {W : Set (ProbabilityMeasure ℝ)}
    (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ (K : ℕ) (a : Fin K → ℝ) (ha : ∀ k, 0 < a k) (hsum : ∑ k, a k = 1) (z : Fin K → ℝ),
      Function.Injective z ∧ discretePM a (fun k => (ha k).le) hsum z ∈ W := by
  rcases hne with ⟨P, hPW⟩
  let eLP := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  have hW_lp : IsOpen (eLP '' W) := eLP.isOpen_image.mpr hW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_lp (eLP P) (mem_image_of_mem eLP hPW)
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Es, Es_meas, Es_bdd, Es_diam, Es_cover, Es_disj⟩ :=
    SeparableSpace.exists_measurable_partition_diam_le ℝ hδ_pos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ < ENNReal.ofReal δ := by
    have exhaust := @tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint ℝ _ (P : Measure ℝ) _
      Es (fun n => (Es_meas n).nullMeasurableSet) Es_disj
    simp only [tendsto_atTop_nhds, Function.comp_apply] at exhaust
    obtain ⟨N, hN⟩ := exhaust (Iio (ENNReal.ofReal δ)) (ENNReal.ofReal_pos.mpr hδ_pos) isOpen_Iio
    refine ⟨N, ?_⟩
    have rewr : ⋃ i, ⋃ (_ : N ≤ i), Es i = (⋃ i, ⋃ (_ : i < N), Es i)ᶜ := by
      simpa only [mem_Iio, compl_Iio, mem_Ici] using
        (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ Es_cover Es_disj (Iio N)).symm
    simpa only [mem_Iio, ← rewr, gt_iff_lt] using hN N le_rfl
  let S : Finset ℕ := (Finset.range N).filter (fun j => 0 < (P : Measure ℝ).real (Es j))
  have hU_eq : (⋃ j ∈ Iio N, Es j) = ⋃ j ∈ Finset.range N, Es j := by
    ext x; simp [Finset.mem_range]
  have hU_meas : MeasurableSet (⋃ j ∈ Iio N, Es j) :=
    MeasurableSet.biUnion (to_countable _) (fun j _ => Es_meas j)
  have hU_sum : (P : Measure ℝ) (⋃ j ∈ Iio N, Es j) = ∑ j ∈ Finset.range N, (P : Measure ℝ) (Es j) := by
    rw [hU_eq, measure_biUnion_finset]
    · intro i _ j _ hij; exact Es_disj hij
    · intro j _; exact Es_meas j
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hzero : ∀ j ∈ Finset.range N, (P : Measure ℝ) (Es j) = 0 := by
      intro j hj
      have hnot : j ∉ S := by simp [hS_empty]
      simp only [S, Finset.mem_filter, hj, true_and, not_lt] at hnot
      have h0 : (P : Measure ℝ).real (Es j) = 0 := le_antisymm hnot measureReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
    have hU0 : (P : Measure ℝ) (⋃ j ∈ Iio N, Es j) = 0 := by
      rw [hU_sum]; exact Finset.sum_eq_zero hzero
    have hcompl1 : (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ = 1 := by
      rw [measure_compl hU_meas (measure_ne_top _ _), measure_univ, hU0, tsub_zero]
    rw [hcompl1] at hN
    have hle1 : ENNReal.ofReal δ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact not_lt_of_ge hle1 hN
  let K : ℕ := S.card
  have hK_pos : 0 < K := Finset.card_pos.mpr hS_ne
  let e : Fin K ≃ S := S.equivFin.symm
  have hEs_ne : ∀ k : Fin K, (Es (e k).1).Nonempty := by
    intro k
    have hk : 0 < (P : Measure ℝ).real (Es (e k).1) := (Finset.mem_filter.mp (e k).2).2
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty, Measure.real] at hk
  choose z hz using hEs_ne
  have hz_inj : Function.Injective z := by
    intro k₁ k₂ heq
    by_contra hne
    have hne' : (e k₁).1 ≠ (e k₂).1 := fun h => hne (e.injective (Subtype.ext h))
    have hdisj := Es_disj hne'
    have hmem : z k₁ ∈ Es (e k₁).1 ∩ Es (e k₂).1 := ⟨hz k₁, heq ▸ hz k₂⟩
    exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
  let tail : ℝ := (P : Measure ℝ).real (⋃ j ∈ Iio N, Es j)ᶜ
  have htail_nn : 0 ≤ tail := measureReal_nonneg
  let a : Fin K → ℝ := fun k => (P : Measure ℝ).real (Es (e k).1) + if k.val = 0 then tail else 0
  have ha_pos : ∀ k : Fin K, 0 < a k := by
    intro k
    have hk : 0 < (P : Measure ℝ).real (Es (e k).1) := (Finset.mem_filter.mp (e k).2).2
    dsimp [a]
    split_ifs <;> linarith
  have hsum_a : ∑ k : Fin K, a k = 1 := by
    have h1 : ∑ k : Fin K, a k =
        (∑ k : Fin K, (P : Measure ℝ).real (Es (e k).1)) +
        ∑ k : Fin K, (if k.val = 0 then tail else 0) := Finset.sum_add_distrib
    rw [h1]
    have htail_sum : (∑ k : Fin K, if k.val = 0 then tail else 0) = tail := by
      rw [Finset.sum_eq_single ⟨0, hK_pos⟩]
      · simp
      · intro k _ hk
        have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htail_sum]
    have hS_sum : (∑ k : Fin K, (P : Measure ℝ).real (Es (e k).1)) =
        ∑ j ∈ S, (P : Measure ℝ).real (Es j) := by
      rw [← Finset.sum_attach S (fun j => (P : Measure ℝ).real (Es j))]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hS_sum]
    have hrange_sum : ∑ j ∈ S, (P : Measure ℝ).real (Es j) =
        ∑ j ∈ Finset.range N, (P : Measure ℝ).real (Es j) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj hnot => ?_)
      simp only [S, Finset.mem_filter, hj, true_and, not_lt] at hnot
      exact le_antisymm hnot measureReal_nonneg
    rw [hrange_sum]
    have hU_real : (P : Measure ℝ).real (⋃ j ∈ Iio N, Es j) =
        ∑ j ∈ Finset.range N, (P : Measure ℝ).real (Es j) := by
      rw [Measure.real, hU_sum, ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
      rfl
    rw [← hU_real]
    have hadd := measureReal_add_measureReal_compl (μ := (P : Measure ℝ)) hU_meas
    simpa [tail] using hadd
  let ν : ProbabilityMeasure ℝ := discretePM a (fun k => (ha_pos k).le) hsum_a z
  have hdist : dist (eLP P) (eLP ν) ≤ δ := by
    change levyProkhorovDist (P : Measure ℝ) (ν : Measure ℝ) ≤ δ
    refine levyProkhorovDist_le_of_forall_le _ _ hδ_pos.le (fun δ' B hδ' hB => ?_)
    let JB : Finset ℕ := S.filter (fun j => (B ∩ Es j).Nonempty)
    have hB_sub : B ⊆ (⋃ j ∈ JB, Es j) ∪ (⋃ j ∈ Finset.range N \ S, Es j) ∪
        (⋃ j ∈ Iio N, Es j)ᶜ := by
      intro x hxB
      by_cases hxU : x ∈ ⋃ j ∈ Iio N, Es j
      · rcases mem_iUnion₂.mp hxU with ⟨j, hj, hxj⟩
        have hjr : j ∈ Finset.range N := Finset.mem_range.mpr hj
        by_cases hjS : j ∈ S
        · left; left
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hjS, ⟨x, hxB, hxj⟩⟩, hxj⟩
        · left; right
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_sdiff.mpr ⟨hjr, hjS⟩, hxj⟩
      · exact Or.inr hxU
    have hzero_rest : (P : Measure ℝ) (⋃ j ∈ Finset.range N \ S, Es j) = 0 := by
      refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
      have h0 : ∀ j ∈ Finset.range N \ S, (P : Measure ℝ) (Es j) = 0 := by
        intro j hj
        have hjr : j ∈ Finset.range N := (Finset.mem_sdiff.mp hj).1
        have hjnot : j ∉ S := (Finset.mem_sdiff.mp hj).2
        simp only [S, Finset.mem_filter, hjr, true_and, not_lt] at hjnot
        have h0' : (P : Measure ℝ).real (Es j) = 0 := le_antisymm hjnot measureReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp h0' |>.resolve_right (measure_ne_top _ _)
      rw [Finset.sum_eq_zero h0]
    have hJB_le : (P : Measure ℝ) (⋃ j ∈ JB, Es j) ≤ (ν : Measure ℝ) (Metric.thickening δ' B) := by
      have h1 : (P : Measure ℝ) (⋃ j ∈ JB, Es j) = ∑ j ∈ JB, (P : Measure ℝ) (Es j) := by
        rw [measure_biUnion_finset]
        · intro i _ j _ hij; exact Es_disj hij
        · intro j _; exact Es_meas j
      rw [h1, discretePM_apply (fun k => (ha_pos k).le) hsum_a z isOpen_thickening.measurableSet]
      have h3 : ∑ j ∈ JB, (P : Measure ℝ) (Es j) =
          ∑ k : Fin K, if (e k).1 ∈ JB then (P : Measure ℝ) (Es (e k).1) else 0 := by
        have hS_JB : ∑ j ∈ JB, (P : Measure ℝ) (Es j) =
            ∑ j ∈ S, if j ∈ JB then (P : Measure ℝ) (Es j) else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp only [Finset.mem_filter, JB]
          tauto
        rw [hS_JB, ← Finset.sum_attach S (fun j => if j ∈ JB then (P : Measure ℝ) (Es j) else 0)]
        exact (Fintype.sum_equiv e (fun k => if (e k).1 ∈ JB then (P : Measure ℝ) (Es (e k).1) else 0)
          (fun s : S => if s.1 ∈ JB then (P : Measure ℝ) (Es s.1) else 0) (fun _ => rfl)).symm
      rw [h3]
      refine Finset.sum_le_sum (fun k _ => ?_)
      by_cases hkJB : (e k).1 ∈ JB
      · have hne_inter : (B ∩ Es (e k).1).Nonempty := (Finset.mem_filter.mp hkJB).2
        rcases hne_inter with ⟨b, hbB, hbE⟩
        have hz_thick : z k ∈ Metric.thickening δ' B := by
          rw [Metric.mem_thickening_iff]
          refine ⟨b, hbB, ?_⟩
          exact lt_of_le_of_lt ((Metric.dist_le_diam_of_mem (Es_bdd _) (hz k) hbE).trans (Es_diam _)) hδ'
        simp only [hkJB, hz_thick, ↓reduceIte]
        have hle_a : (P : Measure ℝ).real (Es (e k).1) ≤ a k := by
          dsimp [a]
          split_ifs <;> linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure ℝ) (Es (e k).1))]
        exact ENNReal.ofReal_le_ofReal hle_a
      · simp [hkJB]
    have hcompl_le : (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ ≤ ENNReal.ofReal δ' :=
      hN.le.trans (ENNReal.ofReal_le_ofReal hδ'.le)
    calc (P : Measure ℝ) B
        ≤ (P : Measure ℝ) ((⋃ j ∈ JB, Es j) ∪ (⋃ j ∈ Finset.range N \ S, Es j)) +
            (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ :=
          (measure_mono hB_sub).trans (measure_union_le _ _)
      _ ≤ (P : Measure ℝ) (⋃ j ∈ JB, Es j) +
            (P : Measure ℝ) (⋃ j ∈ Finset.range N \ S, Es j) +
            (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = (P : Measure ℝ) (⋃ j ∈ JB, Es j) + (P : Measure ℝ) (⋃ j ∈ Iio N, Es j)ᶜ := by
          rw [hzero_rest, add_zero]
      _ ≤ (ν : Measure ℝ) (Metric.thickening δ' B) + ENNReal.ofReal δ' :=
          add_le_add hJB_le hcompl_le
  have hν_ball : eLP ν ∈ Metric.ball (eLP P) ε := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_le_of_lt hdist hδ_lt_ε
  have hν_img : eLP ν ∈ eLP '' W := hball hν_ball
  rcases hν_img with ⟨ν', hν'W, hν'eq⟩
  have hν_eq : ν' = ν := eLP.injective hν'eq
  exact ⟨K, a, ha_pos, hsum_a, z, hz_inj, by simpa [ν, ← hν_eq] using hν'W⟩

private lemma exists_radius_measure_compl_le (μ : ProbabilityMeasure ℝ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ N : ℕ, (μ : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ ≤ ε := by
  have hcov : ⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact ⟨N, abs_le.mp hN⟩
  have hmono : Monotone (fun N : ℕ => Set.Icc (-(N : ℝ)) (N : ℝ)) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htend : Tendsto (fun N : ℕ => (μ : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ)))
      atTop (𝓝 ((μ : Measure ℝ) (⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ)))) :=
    tendsto_measure_iUnion_atTop hmono
  rw [hcov, measure_univ] at htend
  have htend_c : Tendsto (fun N : ℕ => (μ : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ)
      atTop (𝓝 0) := by
    have h1 : ∀ N : ℕ, (μ : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ =
        1 - (μ : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ)) := fun N => by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
    simp_rw [h1]
    simpa [tsub_self] using
      (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) htend (Or.inr ENNReal.one_ne_top))
  have hev := htend_c.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨N, hN.le⟩

private lemma exists_mem_iInter_closure_of_tight_nested
    (W : ℕ → Set (ProbabilityMeasure ℝ)) (R : ℕ → ℝ)
    (hW_ne : ∀ m, (W m).Nonempty)
    (hW_sub : ∀ m, closure (W (m + 1)) ⊆ W m)
    (hW_tight : ∀ m, ∀ μ ∈ W m,
      1 - (1 / 2 : ℝ) ^ (m + 1) < (μ : Measure ℝ).real (Set.Ioo (-(R m)) (R m))) :
    ∃ μ : ProbabilityMeasure ℝ, ∀ m, μ ∈ closure (W m) := by
  choose μs hμs using hW_ne
  have hW_anti : Antitone W :=
    antitone_nat_of_succ_le (fun m => subset_closure.trans (hW_sub m))
  have htight : IsTightMeasureSet
      { ((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μs } := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · subst htop
      exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have htend0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h0.comp (tendsto_add_atTop_nat 1)
    obtain ⟨m, hm⟩ := (htend0.eventually (Iio_mem_nhds hεr)).exists
    have hfin_rad : ∀ k : Fin m, ∃ N : ℕ,
        (μs k : Measure ℝ) (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ ≤ ε :=
      fun k => exists_radius_measure_compl_le (μs k) hε
    choose N_fin hN_fin using hfin_rad
    obtain ⟨N_Rm, hN_Rm⟩ := exists_nat_ge (max 0 (R m))
    let N_big : ℕ := max N_Rm (Finset.univ.sup N_fin)
    refine ⟨Set.Icc (-(N_big : ℝ)) (N_big : ℝ), isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    by_cases hkm : k < m
    · have hle_N : (N_fin ⟨k, hkm⟩ : ℝ) ≤ (N_big : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := N_fin) (Finset.mem_univ (⟨k, hkm⟩ : Fin m))).trans
          (le_max_right _ _)
      have hsub : (Set.Icc (-(N_big : ℝ)) (N_big : ℝ))ᶜ ⊆
          (Set.Icc (-(N_fin ⟨k, hkm⟩ : ℝ)) (N_fin ⟨k, hkm⟩ : ℝ))ᶜ := by
        apply compl_subset_compl.mpr
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact (measure_mono hsub).trans (hN_fin ⟨k, hkm⟩)
    · have hmk : m ≤ k := Nat.le_of_not_lt hkm
      have hkWm : μs k ∈ W m := hW_anti hmk (hμs k)
      have hRm_le : R m ≤ (N_big : ℝ) :=
        (le_max_right 0 (R m)).trans (hN_Rm.trans (by exact_mod_cast le_max_left _ _))
      have hsub : (Set.Icc (-(N_big : ℝ)) (N_big : ℝ))ᶜ ⊆ (Set.Ioo (-(R m)) (R m))ᶜ := by
        apply compl_subset_compl.mpr
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h1 := measure_mono (μ := (μs k : Measure ℝ)) hsub
      have h2 : (μs k : Measure ℝ).real (Set.Ioo (-(R m)) (R m))ᶜ < (1 / 2 : ℝ) ^ (m + 1) := by
        have hadd := measureReal_add_measureReal_compl (μ := (μs k : Measure ℝ))
          (s := Set.Ioo (-(R m)) (R m)) measurableSet_Ioo
        have huniv : (μs k : Measure ℝ).real Set.univ = 1 := by
          simp [Measure.real]
        linarith [hW_tight m (μs k) hkWm]
      have h3 : (μs k : Measure ℝ) (Set.Ioo (-(R m)) (R m))ᶜ ≤ ε := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (h2.le.trans hm.le)
      exact h1.trans h3
  have hcomp : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μstar, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨μstar, fun m => ?_⟩
  refine isClosed_closure.mem_of_tendsto hφ_tend ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact subset_closure (hW_anti (hn.trans (hφ_mono.id_le n)) (hμs (φ n)))

/-! ### Section 5: Inductive construction (`Stage`) & final contradiction -/

private noncomputable def cSeq (m : ℕ) : ℝ :=
  (1 / 4 : ℝ) + (1 / 2 : ℝ) ^ (m + 2)

private noncomputable def etaSeq (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 5)

private lemma cSeq_gt_quarter (m : ℕ) : (1 / 4 : ℝ) < cSeq m := by
  unfold cSeq
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
  linarith

private lemma etaSeq_pos (m : ℕ) : 0 < etaSeq m := by
  unfold etaSeq; positivity

private lemma cSeq_step_lt (m : ℕ) :
    cSeq (m + 1) < cSeq m * (1 - 2 * etaSeq m) := by
  unfold cSeq etaSeq
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 5) := by positivity
  have h1 : (1 / 2 : ℝ) ^ (m + 2) = 8 * (1 / 2 : ℝ) ^ (m + 5) := by ring
  have h2 : (1 / 2 : ℝ) ^ (m + 3) = 4 * (1 / 2 : ℝ) ^ (m + 5) := by ring
  have hle : (1 / 2 : ℝ) ^ (m + 5) ≤ 1 / 32 := by
    have : (1 / 2 : ℝ) ^ (m + 5) = (1 / 2 : ℝ) ^ m * (1 / 32 : ℝ) := by ring
    rw [this]
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  rw [h1, h2]
  nlinarith

private structure Stage (f : (ℕ → ℕ) → ℝ) (D : ℕ → Set (ProbabilityMeasure ℝ)) (m : ℕ) where
  x : ℝ
  r : ℝ
  hr : 0 < r
  hr_le : r < (1 / 2 : ℝ) ^ m / 2
  L : ℕ
  s : Fin L → List ℕ
  y : Fin L → ℝ
  δ : Fin L → ℝ
  H : Fin L → Set ℝ
  W : Set (ProbabilityMeasure ℝ)
  R : ℝ
  hW_open : IsOpen W
  hW_ne : W.Nonempty
  hW_tight : ∀ μ ∈ W,
    1 - (1 / 2 : ℝ) ^ (m + 1) < (μ : Measure ℝ).real (Set.Ioo (-R) R)
  hW_mass : ∀ μ ∈ W,
    cSeq m < (μ : Measure ℝ).real (⋃ j : Fin L, Metric.ball (y j) (δ j))
  hδ_pos : ∀ j, 0 < δ j
  hδ_le : ∀ j, δ j < (1 / 2 : ℝ) ^ m / 2
  hdisj : Pairwise (fun j₁ j₂ : Fin L =>
    Disjoint (Metric.ball (y j₁) (δ j₁)) (Metric.ball (y j₂) (δ j₂)))
  hs_len : ∀ j, m ≤ (s j).length
  hs_diam : ∀ j, ∀ u ∈ img f (s j), ∀ v ∈ img f (s j), |u - v| < (1 / 2 : ℝ) ^ m
  hH_closed : ∀ j, IsClosed (H j)
  hH_sub : ∀ j, H j ⊆ closure (img f (s j))
  hH_ker : ∀ j, ∀ q ∈ H j, ∀ V, IsOpen V → q ∈ V → ¬ IsSmall (img f (s j) ∩ V)
  hy_mem : ∀ j, y j - x ∈ H j
  hvol : ∀ j, ∀ z ∈ Metric.ball (y j) (δ j),
    (1 - 2 * etaSeq m) * (2 * r) <
      (volume { t ∈ Set.Ioo (x - r) (x + r) | z - t ∈ H j }).toReal

private lemma stageZero {f : (ℕ → ℕ) → ℝ} (hf : Continuous f)
    (D : ℕ → Set (ProbabilityMeasure ℝ)) (hnot : ¬ IsSmall (Set.range f)) :
    Nonempty (Stage f D 0) := by
  have hnil : ¬ IsSmall (img f [] ∩ Set.univ) := by
    simpa [img, cyl_nil] using hnot
  obtain ⟨s₀, _, hs₀_len, hs₀_diam, hs₀_not⟩ := splittingLemma hf hnil 0
  have hs₀_not' : ¬ IsSmall (img f s₀) := by simpa using hs₀_not
  let H₀ := kernel (img f s₀)
  have hH₀_cl : IsClosed H₀ := isClosed_kernel _
  have hH₀_pos : 0 < volume H₀ := volume_kernel_pos hs₀_not'
  obtain ⟨p₀, hp₀H, hp₀_dens⟩ := exists_densityPoint hH₀_cl.measurableSet hH₀_pos
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hp₀_dens (etaSeq 0) (etaSeq_pos 0)
  let r₀ : ℝ := min (r₁ / 2) ((1 / 2 : ℝ) ^ 0 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_le : r₀ < (1 / 2 : ℝ) ^ 0 / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdens₀ : (1 - etaSeq 0) * (2 * r₀) <
      (volume (H₀ ∩ Set.Icc (p₀ - r₀) (p₀ + r₀))).toReal :=
    hr₁ r₀ hr₀_pos hr₀_lt_r₁
  let δ₀ : ℝ := min ((1 / 2 : ℝ) ^ 0 / 4) (etaSeq 0 * r₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by have := etaSeq_pos 0; positivity)
  have hδ₀_le : δ₀ < (1 / 2 : ℝ) ^ 0 / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ₀_eta : δ₀ ≤ etaSeq 0 * r₀ / 2 := min_le_right _ _
  let R₀ : ℝ := |p₀| + 1
  let B₀ : Set ℝ := ⋃ _ : Fin 1, Metric.ball p₀ δ₀
  let W₀ : Set (ProbabilityMeasure ℝ) :=
    { μ | cSeq 0 < (μ : Measure ℝ).real B₀ } ∩
    { μ | 1 - (1 / 2 : ℝ) ^ 1 < (μ : Measure ℝ).real (Set.Ioo (-R₀) R₀) }
  have hW₀_open : IsOpen W₀ :=
    (isOpen_setOf_lt_measureReal (isOpen_iUnion fun _ => isOpen_ball) (cSeq 0)).inter
      (isOpen_setOf_lt_measureReal isOpen_Ioo _)
  let ν₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac p₀, Measure.dirac.isProbabilityMeasure⟩
  have hν₀_mem : ν₀ ∈ W₀ := by
    have hp₀_B₀ : p₀ ∈ B₀ := mem_iUnion.mpr ⟨0, Metric.mem_ball_self hδ₀_pos⟩
    have hp₀_I : p₀ ∈ Set.Ioo (-R₀) R₀ := by
      have h1 := neg_abs_le p₀
      have h2 := le_abs_self p₀
      exact ⟨by linarith, by linarith⟩
    have hB₀_val : (ν₀ : Measure ℝ).real B₀ = 1 := by
      simp [ν₀, Measure.real, Set.indicator_of_mem hp₀_B₀]
    have hI_val : (ν₀ : Measure ℝ).real (Set.Ioo (-R₀) R₀) = 1 := by
      simp [ν₀, Measure.real, Set.indicator_of_mem hp₀_I]
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq, hB₀_val, cSeq]; norm_num
    · simp only [mem_ofPred_eq, hI_val]; norm_num
  refine ⟨{
    x := 0
    r := r₀
    hr := hr₀_pos
    hr_le := hr₀_le
    L := 1
    s := fun _ => s₀
    y := fun _ => p₀
    δ := fun _ => δ₀
    H := fun _ => H₀
    W := W₀
    R := R₀
    hW_open := hW₀_open
    hW_ne := ⟨ν₀, hν₀_mem⟩
    hW_tight := fun μ hμ => hμ.2
    hW_mass := fun μ hμ => hμ.1
    hδ_pos := fun _ => hδ₀_pos
    hδ_le := fun _ => hδ₀_le
    hdisj := fun j₁ j₂ h => absurd (Subsingleton.elim j₁ j₂) h
    hs_len := fun _ => hs₀_len
    hs_diam := fun _ => hs₀_diam
    hH_closed := fun _ => hH₀_cl
    hH_sub := fun _ => kernel_subset_closure _
    hH_ker := fun _ q hq V hV hqV => not_isSmall_inter_open_of_mem_kernel hq hV hqV
    hy_mem := fun _ => by simpa using hp₀H
    hvol := fun _ z hz => by
      rw [Metric.mem_ball, Real.dist_eq] at hz
      exact shift_density_bound hr₀_pos (etaSeq_pos 0) hdens₀ hδ₀_pos hδ₀_eta (by simpa using hz)
  }⟩

private lemma stageStep {f : (ℕ → ℕ) → ℝ} (hf : Continuous f)
    {D : ℕ → Set (ProbabilityMeasure ℝ)}
    (hD_open : ∀ m, IsOpen (D m)) (hD_dense : ∀ m, Dense (D m))
    {m : ℕ} (st : Stage f D m) :
    ∃ st' : Stage f D (m + 1),
      closure st'.W ⊆ st.W ∩ D m ∧
      Set.Icc (st'.x - st'.r) (st'.x + st'.r) ⊆ Set.Ioo (st.x - st.r) (st.x + st.r) ∧
      ∀ l : Fin st'.L, ∃ j : Fin st.L,
        Metric.ball (st'.y l) (st'.δ l) ⊆ Metric.ball (st.y j) (st.δ j) ∧
        st.s j <+: st'.s l := by
  have hWD_open : IsOpen (st.W ∩ D m) := st.hW_open.inter (hD_open m)
  have hWD_ne : (st.W ∩ D m).Nonempty :=
    (hD_dense m).inter_open_nonempty st.W st.hW_open st.hW_ne
  obtain ⟨K, a, ha_pos, hsum_a, z, hz_inj, hσ_mem⟩ :=
    exists_discretePM_mem_open hWD_open hWD_ne
  have ha_nn : ∀ k, 0 ≤ a k := fun k => (ha_pos k).le
  let O : Set ℝ := ⋃ j : Fin st.L, Metric.ball (st.y j) (st.δ j)
  have hO_open : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  have hσ_mass : cSeq m < (discretePM a ha_nn hsum_a z : Measure ℝ).real O :=
    st.hW_mass _ hσ_mem.1
  rw [discretePM_real_apply ha_nn hsum_a z hO_open.measurableSet] at hσ_mass
  let S₁ : Finset (Fin K) := Finset.univ.filter (fun k => z k ∈ O)
  have hS₁_sum : cSeq m < ∑ k ∈ S₁, a k := by
    simpa [S₁, Finset.sum_filter] using hσ_mass
  have hS₁_pos : 0 < ∑ k : S₁, a k.1 := by
    rw [Finset.sum_coe_sort S₁ a]
    linarith [cSeq_gt_quarter m]
  have hj_ex : ∀ k : S₁, ∃ j : Fin st.L, z k.1 ∈ Metric.ball (st.y j) (st.δ j) := by
    intro k
    exact mem_iUnion.mp (Finset.mem_filter.mp k.2).2
  choose jOf hjOf using hj_ex
  have hvol_S₁ : ∀ k : S₁, (1 - 2 * etaSeq m) * (2 * st.r) <
      (volume { t ∈ Set.Ioo (st.x - st.r) (st.x + st.r) | z k.1 - t ∈ st.H (jOf k) }).toReal :=
    fun k => st.hvol (jOf k) (z k.1) (hjOf k)
  obtain ⟨x', hx'_Ioo, hx'_sum⟩ := fubini_pigeonhole
    (fun k : S₁ => a k.1) (fun k : S₁ => z k.1) (fun k : S₁ => st.H (jOf k))
    st.hr (fun k => ha_nn k.1) hS₁_pos (fun k => (st.hH_closed _).measurableSet) hvol_S₁
  have hx'_sum_c : cSeq (m + 1) <
      ∑ k : S₁, if z k.1 - x' ∈ st.H (jOf k) then a k.1 else 0 := by
    have h1 : cSeq (m + 1) < cSeq m * (1 - 2 * etaSeq m) := cSeq_step_lt m
    have h2 : cSeq m * (1 - 2 * etaSeq m) < (1 - 2 * etaSeq m) * (∑ k : S₁, a k.1) := by
      have hfactor : 0 < 1 - 2 * etaSeq m := by
        unfold etaSeq
        have : (1 / 2 : ℝ) ^ (m + 5) ≤ 1 / 32 := by
          have : (1 / 2 : ℝ) ^ (m + 5) = (1 / 2 : ℝ) ^ m * (1 / 32 : ℝ) := by ring
          rw [this]
          have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        linarith
      rw [mul_comm (cSeq m)]
      refine mul_lt_mul_of_pos_left ?_ hfactor
      rwa [Finset.sum_coe_sort S₁ a]
    linarith
  let S₂ : Finset S₁ := Finset.univ.filter (fun k : S₁ => z k.1 - x' ∈ st.H (jOf k))
  have hS₂_sum : cSeq (m + 1) < ∑ k ∈ S₂, a k.1 := by
    simpa [S₂, Finset.sum_filter] using hx'_sum_c
  -- Choose `ε > 0` small enough for continuity of moving atoms, ball containment, and separation
  have hcont := continuous_discretePM a ha_nn hsum_a
  have hnhds_z : (fun w : Fin K → ℝ => discretePM a ha_nn hsum_a w) ⁻¹' (st.W ∩ D m) ∈ 𝓝 z :=
    (hWD_open.preimage hcont).mem_nhds hσ_mem
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp hnhds_z
  -- Separation among all distinct `z k`
  have hsep_ex : ∃ ε₂ > 0, ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ε₂ ≤ |z k₁ - z k₂| / 2 := by
    let pairs := (Finset.univ : Finset (Fin K × Fin K)).filter (fun p => p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · refine ⟨pairs.inf' hp (fun p => |z p.1 - z p.2| / 2), ?_, ?_⟩
      · rw [gt_iff_lt, Finset.lt_inf'_iff]
        intro p hp'
        have hne : z p.1 ≠ z p.2 := fun h => (Finset.mem_filter.mp hp').2 (hz_inj h)
        have hpos : 0 < |z p.1 - z p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
        linarith
      · intro k₁ k₂ hne
        exact Finset.inf'_le (f := fun p : Fin K × Fin K => |z p.1 - z p.2| / 2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)
    · refine ⟨1, zero_lt_one, fun k₁ k₂ hne => ?_⟩
      exfalso
      apply hp
      exact ⟨(k₁, k₂), Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩⟩
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hsep_ex
  -- Margin inside `Metric.ball (st.y (jOf k)) (st.δ (jOf k))` for all `k ∈ S₂`
  have hmarg_ex : ∃ ε₃ > 0, ∀ k ∈ S₂,
      ε₃ ≤ st.δ (jOf k) - |z k.1 - st.y (jOf k)| := by
    by_cases hne : S₂.Nonempty
    · refine ⟨S₂.inf' hne (fun k => st.δ (jOf k) - |z k.1 - st.y (jOf k)|), ?_, ?_⟩
      · rw [gt_iff_lt, Finset.lt_inf'_iff]
        intro k _
        have hmem := hjOf k
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        linarith
      · intro k hk
        exact Finset.inf'_le (f := fun k => st.δ (jOf k) - |z k.1 - st.y (jOf k)|) hk
    · exact ⟨1, zero_lt_one, fun k hk => absurd ⟨k, hk⟩ hne⟩
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := hmarg_ex
  let ε : ℝ := min (min (ε₁ / 2) ε₂) ε₃
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) hε₂_pos) hε₃_pos
  have hε_lt_ε₁ : ε < ε₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hε_le_ε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_ε₃ : ε ≤ ε₃ := min_le_right _ _
  -- Reindex `S₂` as `Fin L'`
  let L' : ℕ := S₂.card
  let e : Fin L' ≃ S₂ := S₂.equivFin.symm
  -- For each `l : Fin L'`, split `st.s (jOf (e l).1)` inside `ball (z k - x') (ε / 2)`
  have hrefine : ∀ l : Fin L',
      ∃ (s' : List ℕ) (p : ℝ),
        st.s (jOf (e l).1) <+: s' ∧
        m + 1 ≤ s'.length ∧
        (∀ u ∈ img f s', ∀ v ∈ img f s', |u - v| < (1 / 2 : ℝ) ^ (m + 1)) ∧
        IsDensityPoint (kernel (img f s' ∩ Metric.ball (z (e l).1.1 - x') (ε / 2))) p := by
    intro l
    let k := (e l).1
    have hkH : z k.1 - x' ∈ st.H (jOf k) := (Finset.mem_filter.mp (e l).2).2
    let U := Metric.ball (z k.1 - x') (ε / 2)
    have hnot_sm : ¬ IsSmall (img f (st.s (jOf k)) ∩ U) :=
      st.hH_ker (jOf k) (z k.1 - x') hkH U isOpen_ball (Metric.mem_ball_self (by linarith))
    obtain ⟨s', hpre, hlen, hdiam, hnot'⟩ := splittingLemma hf hnot_sm (m + 1)
    have hvol_pos : 0 < volume (kernel (img f s' ∩ U)) := volume_kernel_pos hnot'
    obtain ⟨p, hp⟩ := exists_densityPoint (isClosed_kernel _).measurableSet hvol_pos
    exact ⟨s', p, hpre, hlen, hdiam, hp⟩
  choose s' p' hs'_pre hs'_len hs'_diam hp'_dens using hrefine
  let H' : Fin L' → Set ℝ :=
    fun l => kernel (img f (s' l) ∩ Metric.ball (z (e l).1.1 - x') (ε / 2))
  let y' : Fin L' → ℝ := fun l => p' l + x'
  have hy'_dist : ∀ l : Fin L', |y' l - z (e l).1.1| < ε := by
    intro l
    have hp_mem : p' l ∈ H' l := (hp'_dens l).1
    have hp_cl : p' l ∈ closure (Metric.ball (z (e l).1.1 - x') (ε / 2)) :=
      (closure_mono inter_subset_right) (kernel_subset_closure _ hp_mem)
    have hp_cb : p' l ∈ Metric.closedBall (z (e l).1.1 - x') (ε / 2) :=
      closure_ball_subset_closedBall hp_cl
    rw [Metric.mem_closedBall, Real.dist_eq] at hp_cb
    have heq : y' l - z (e l).1.1 = p' l - (z (e l).1.1 - x') := by dsimp [y']; ring
    rw [heq]
    linarith
  -- Construct the perturbed atomic configuration `z' : Fin K → ℝ`
  let z' : Fin K → ℝ := fun k =>
    if h : ∃ l : Fin L', (e l).1.1 = k then y' h.choose else z k
  have hz'_at : ∀ l : Fin L', z' (e l).1.1 = y' l := by
    intro l
    have hex : ∃ l' : Fin L', (e l').1.1 = (e l).1.1 := ⟨l, rfl⟩
    dsimp only [z']
    rw [dif_pos hex]
    have heq : hex.choose = l := by
      apply e.injective
      apply Subtype.ext
      apply Subtype.ext
      exact hex.choose_spec
    rw [heq]
  have hz'_near : dist z' z < ε₁ := by
    rw [dist_pi_lt_iff hε₁_pos]
    intro k
    rw [Real.dist_eq]
    dsimp only [z']
    split_ifs with hex
    · have hk : z k = z (e hex.choose).1.1 := congrArg z hex.choose_spec.symm
      rw [hk]
      exact lt_trans (hy'_dist hex.choose) hε_lt_ε₁
    · simpa using hε₁_pos
  let ν' : ProbabilityMeasure ℝ := discretePM a ha_nn hsum_a z'
  have hν'_mem : ν' ∈ st.W ∩ D m := hε₁_ball hz'_near
  -- Choose `r' > 0` simultaneously valid for all `l : Fin L'` and nested inside `Ioo (st.x - st.r) (st.x + st.r)`
  have hr_each : ∀ l : Fin L', ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      (1 - etaSeq (m + 1)) * (2 * r) <
        (volume (H' l ∩ Set.Icc (p' l - r) (p' l + r))).toReal :=
    fun l => (hp'_dens l).2 (etaSeq (m + 1)) (etaSeq_pos (m + 1))
  choose r0 hr0_pos hr0 using hr_each
  have hr_min_ex : ∃ r_dens > 0, ∀ l : Fin L', r_dens < r0 l := by
    by_cases hL' : (Finset.univ : Finset (Fin L')).Nonempty
    · refine ⟨Finset.univ.inf' hL' (fun l => r0 l / 2), ?_, ?_⟩
      · rw [gt_iff_lt, Finset.lt_inf'_iff]
        intro l _; linarith [hr0_pos l]
      · intro l
        have h1 := Finset.inf'_le (f := fun l => r0 l / 2) (Finset.mem_univ l)
        linarith [hr0_pos l]
    · exact ⟨1, zero_lt_one, fun l => absurd ⟨l, Finset.mem_univ l⟩ hL'⟩
  obtain ⟨r_dens, hr_dens_pos, hr_dens_lt⟩ := hr_min_ex
  have hmarg_x' : 0 < min (x' - (st.x - st.r)) ((st.x + st.r) - x') :=
    lt_min (sub_pos.mpr hx'_Ioo.1) (sub_pos.mpr hx'_Ioo.2)
  let r' : ℝ := min (min r_dens ((1 / 2 : ℝ) ^ (m + 1) / 4))
    (min (x' - (st.x - st.r)) ((st.x + st.r) - x') / 2)
  have hr'_pos : 0 < r' :=
    lt_min (lt_min hr_dens_pos (by positivity)) (by linarith)
  have hr'_le : r' < (1 / 2 : ℝ) ^ (m + 1) / 2 := by
    have h1 : r' ≤ (1 / 2 : ℝ) ^ (m + 1) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith
  have hr'_lt_r0 : ∀ l : Fin L', r' < r0 l := fun l =>
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (hr_dens_lt l)
  have hI'_sub : Set.Icc (x' - r') (x' + r') ⊆ Set.Ioo (st.x - st.r) (st.x + st.r) := by
    intro t ht
    have h1 : r' ≤ (x' - (st.x - st.r)) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : r' ≤ ((st.x + st.r) - x') / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [ht.1, hx'_Ioo.1], by linarith [ht.2, hx'_Ioo.2]⟩
  -- Choose `δ' l > 0` for each `l : Fin L'`
  let δ' : Fin L' → ℝ := fun l =>
    min (min ((1 / 2 : ℝ) ^ (m + 1) / 4) (etaSeq (m + 1) * r' / 2))
      ((ε - |y' l - z (e l).1.1|) / 2)
  have hδ'_pos : ∀ l : Fin L', 0 < δ' l := fun l =>
    lt_min (lt_min (by positivity) (by have := etaSeq_pos (m + 1); positivity))
      (by linarith [hy'_dist l])
  have hδ'_le : ∀ l : Fin L', δ' l < (1 / 2 : ℝ) ^ (m + 1) / 2 := fun l => by
    have h1 : δ' l ≤ (1 / 2 : ℝ) ^ (m + 1) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith
  have hδ'_eta : ∀ l : Fin L', δ' l ≤ etaSeq (m + 1) * r' / 2 := fun l =>
    (min_le_left _ _).trans (min_le_right _ _)
  have hball_eps : ∀ l : Fin L', Metric.ball (y' l) (δ' l) ⊆ Metric.ball (z (e l).1.1) ε := by
    intro l w hw
    rw [Metric.mem_ball, Real.dist_eq] at hw ⊢
    have h1 : δ' l ≤ (ε - |y' l - z (e l).1.1|) / 2 := min_le_right _ _
    have htri : |w - z (e l).1.1| ≤ |w - y' l| + |y' l - z (e l).1.1| :=
      abs_sub_le w (y' l) (z (e l).1.1)
    linarith [hy'_dist l]
  have hdisj' : Pairwise (fun l₁ l₂ : Fin L' =>
      Disjoint (Metric.ball (y' l₁) (δ' l₁)) (Metric.ball (y' l₂) (δ' l₂))) := by
    intro l₁ l₂ hne
    refine Set.disjoint_left.mpr (fun w hw₁ hw₂ => ?_)
    have h1 := hball_eps l₁ hw₁
    have h2 := hball_eps l₂ hw₂
    rw [Metric.mem_ball, Real.dist_eq] at h1 h2
    have hkne : (e l₁).1.1 ≠ (e l₂).1.1 := by
      intro heq
      exact hne (e.injective (Subtype.ext (Subtype.ext heq)))
    have hsep := hε₂ (e l₁).1.1 (e l₂).1.1 hkne
    have htri : |z (e l₁).1.1 - z (e l₂).1.1| ≤ |z (e l₁).1.1 - w| + |w - z (e l₂).1.1| :=
      abs_sub_le _ w _
    rw [abs_sub_comm (z (e l₁).1.1) w] at htri
    linarith
  have hball_sub_old : ∀ l : Fin L',
      Metric.ball (y' l) (δ' l) ⊆ Metric.ball (st.y (jOf (e l).1)) (st.δ (jOf (e l).1)) := by
    intro l w hw
    have h1 := hball_eps l hw
    rw [Metric.mem_ball, Real.dist_eq] at h1 ⊢
    have h2 := hε₃ (e l).1 (e l).2
    have htri : |w - st.y (jOf (e l).1)| ≤ |w - z (e l).1.1| + |z (e l).1.1 - st.y (jOf (e l).1)| :=
      abs_sub_le _ _ _
    linarith
  -- Compute mass of `ν'` on `O'` and on `(-R', R')`
  let O' : Set ℝ := ⋃ l : Fin L', Metric.ball (y' l) (δ' l)
  have hO'_open : IsOpen O' := isOpen_iUnion fun _ => isOpen_ball
  have hν'_O' : cSeq (m + 1) < (ν' : Measure ℝ).real O' := by
    rw [discretePM_real_apply ha_nn hsum_a z' hO'_open.measurableSet]
    have hsum_le : ∑ k ∈ S₂, a k.1 ≤ ∑ k : Fin K, if z' k ∈ O' then a k else 0 := by
      have h1 : ∑ k ∈ S₂, a k.1 = ∑ l : Fin L', a (e l).1.1 := by
        rw [← Finset.sum_attach S₂ (fun k => a k.1)]
        exact (Fintype.sum_equiv e (fun l => a (e l).1.1) (fun k : S₂ => a k.1.1) (fun _ => rfl)).symm
      rw [h1]
      have hinj_e : Function.Injective (fun l : Fin L' => (e l).1.1) := fun l₁ l₂ h =>
        e.injective (Subtype.ext (Subtype.ext h))
      calc ∑ l : Fin L', a (e l).1.1
          = ∑ l : Fin L', (if z' (e l).1.1 ∈ O' then a (e l).1.1 else 0) := by
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have hmem : z' (e l).1.1 ∈ O' := by
              rw [hz'_at l]
              exact mem_iUnion.mpr ⟨l, Metric.mem_ball_self (hδ'_pos l)⟩
            simp [hmem]
        _ = ∑ k ∈ Finset.univ.image (fun l : Fin L' => (e l).1.1),
              (if z' k ∈ O' then a k else 0) := by
            rw [Finset.sum_image (fun l₁ _ l₂ _ h => hinj_e h)]
        _ ≤ ∑ k : Fin K, if z' k ∈ O' then a k else 0 := by
            refine Finset.sum_le_univ_sum_of_nonneg (fun k => ?_)
            split_ifs
            · exact ha_nn k
            · exact le_rfl
    linarith
  let R' : ℝ := (Finset.univ.sup (fun k : Fin K => Nat.ceil |z' k| + 1) : ℕ) + 1
  have hν'_R' : 1 - (1 / 2 : ℝ) ^ (m + 2) < (ν' : Measure ℝ).real (Set.Ioo (-R') R') := by
    rw [discretePM_real_apply ha_nn hsum_a z' isOpen_Ioo.measurableSet]
    have hall : ∀ k : Fin K, z' k ∈ Set.Ioo (-R') R' := by
      intro k
      have hle1 : |z' k| ≤ (Nat.ceil |z' k| : ℝ) := Nat.le_ceil _
      have hle2 : Nat.ceil |z' k| + 1 ≤ Finset.univ.sup (fun j : Fin K => Nat.ceil |z' j| + 1) :=
        Finset.le_sup (f := fun j : Fin K => Nat.ceil |z' j| + 1) (Finset.mem_univ k)
      have hle3 : |z' k| < R' := by
        have h2r : (Nat.ceil |z' k| + 1 : ℝ) ≤
            (Finset.univ.sup (fun j : Fin K => Nat.ceil |z' j| + 1) : ℕ) := by
          exact_mod_cast hle2
        dsimp [R']
        linarith
      exact abs_lt.mp hle3
    simp only [hall, ↓reduceIte, hsum_a]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) := by positivity
    linarith
  -- Choose open `W'` around `ν'` with `closure W' ⊆ st.W ∩ D m` using normality (`NormalSpace`)
  let U_mass : Set (ProbabilityMeasure ℝ) :=
    { μ | cSeq (m + 1) < (μ : Measure ℝ).real O' }
  let U_tight : Set (ProbabilityMeasure ℝ) :=
    { μ | 1 - (1 / 2 : ℝ) ^ (m + 2) < (μ : Measure ℝ).real (Set.Ioo (-R') R') }
  have hOpen_all : IsOpen ((st.W ∩ D m) ∩ U_mass ∩ U_tight) :=
    (hWD_open.inter (isOpen_setOf_lt_measureReal hO'_open _)).inter
      (isOpen_setOf_lt_measureReal isOpen_Ioo _)
  have hν'_all : ν' ∈ (st.W ∩ D m) ∩ U_mass ∩ U_tight :=
    ⟨⟨hν'_mem, hν'_O'⟩, hν'_R'⟩
  obtain ⟨W', hW'_open, hν'_W'_sub, hW'_cl⟩ :=
    normal_exists_closure_subset isClosed_singleton hOpen_all (Set.singleton_subset_iff.mpr hν'_all)
  have hν'_W' : ν' ∈ W' := hν'_W'_sub rfl
  refine ⟨{
    x := x'
    r := r'
    hr := hr'_pos
    hr_le := hr'_le
    L := L'
    s := s'
    y := y'
    δ := δ'
    H := H'
    W := W'
    R := R'
    hW_open := hW'_open
    hW_ne := ⟨ν', hν'_W'⟩
    hW_tight := fun μ hμ => (hW'_cl (subset_closure hμ)).2
    hW_mass := fun μ hμ => (hW'_cl (subset_closure hμ)).1.2
    hδ_pos := hδ'_pos
    hδ_le := hδ'_le
    hdisj := hdisj'
    hs_len := hs'_len
    hs_diam := hs'_diam
    hH_closed := fun l => isClosed_kernel _
    hH_sub := fun l => (kernel_subset_closure _).trans (closure_mono inter_subset_left)
    hH_ker := fun l q hq V hV hqV => fun hsm =>
      not_isSmall_inter_open_of_mem_kernel hq hV hqV
        (isSmall_mono (by intro w hw; exact ⟨hw.1.1, hw.2⟩) hsm)
    hy_mem := fun l => by
      have : y' l - x' = p' l := by dsimp [y']; ring
      rw [this]
      exact (hp'_dens l).1
    hvol := fun l w hw => by
      rw [Metric.mem_ball, Real.dist_eq] at hw
      have hdens_l := hr0 l r' hr'_pos (hr'_lt_r0 l)
      exact shift_density_bound hr'_pos (etaSeq_pos (m + 1)) hdens_l
        (hδ'_pos l) (hδ'_eta l) hw
  }, ?_, hI'_sub, ?_⟩
  · exact hW'_cl.trans (inter_subset_left.trans inter_subset_left)
  · intro l
    exact ⟨jOf (e l).1, hball_sub_old l, hs'_pre l⟩

private lemma disproof_conjunct1 :
    ¬ ∃ A : Set ℝ, MeasurableSet A ∧ OMA.S_mo_290315.GenHaarNull A ∧
      ¬ ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n := by
  rintro ⟨A, hA_meas, hA_gen, hA_notcov⟩
  have hA_not : ¬ IsSmall A := hA_notcov
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hA_not (hempty ▸ isSmall_empty)
  obtain ⟨f, hf_cont, hf_range⟩ := exists_continuous_surj_of_measurableSet hA_meas hA_ne
  obtain ⟨D, hD_open, hD_dense, hD_sub⟩ := exists_dense_open_seq_of_mem_residual hA_gen
  -- Build inductive chain `st : ∀ m, Stage f D m` together with transitions
  have hst0 : Nonempty (Stage f D 0) := stageZero hf_cont D (hf_range.symm ▸ hA_not)
  let stepFn : ∀ m (cur : Stage f D m),
      { st' : Stage f D (m + 1) //
        closure st'.W ⊆ cur.W ∩ D m ∧
        Set.Icc (st'.x - st'.r) (st'.x + st'.r) ⊆
          Set.Ioo (cur.x - cur.r) (cur.x + cur.r) ∧
        ∀ l : Fin st'.L, ∃ j : Fin cur.L,
          Metric.ball (st'.y l) (st'.δ l) ⊆ Metric.ball (cur.y j) (cur.δ j) ∧
          cur.s j <+: st'.s l } :=
    fun m cur =>
      let h := stageStep hf_cont hD_open hD_dense cur
      ⟨h.choose, h.choose_spec⟩
  let st : ∀ m, Stage f D m := Nat.rec hst0.some (fun m cur => (stepFn m cur).1)
  have hstep_W : ∀ m, closure (st (m + 1)).W ⊆ (st m).W ∩ D m :=
    fun m => (stepFn m (st m)).2.1
  have hstep_I : ∀ m, Set.Icc ((st (m + 1)).x - (st (m + 1)).r) ((st (m + 1)).x + (st (m + 1)).r) ⊆
      Set.Ioo ((st m).x - (st m).r) ((st m).x + (st m).r) :=
    fun m => (stepFn m (st m)).2.2.1
  have hstep_ball : ∀ m (l : Fin (st (m + 1)).L), ∃ j : Fin (st m).L,
      Metric.ball ((st (m + 1)).y l) ((st (m + 1)).δ l) ⊆
        Metric.ball ((st m).y j) ((st m).δ j) ∧
      (st m).s j <+: (st (m + 1)).s l :=
    fun m => (stepFn m (st m)).2.2.2
  -- Extract `μstar ∈ ⋂ m, D m ⊆ testMeasures A` with `μstar ∈ (st m).W` for all `m`
  obtain ⟨μstar, hμstar_cl⟩ := exists_mem_iInter_closure_of_tight_nested
    (fun m => (st m).W) (fun m => (st m).R)
    (fun m => (st m).hW_ne)
    (fun m => (hstep_W m).trans inter_subset_left)
    (fun m => (st m).hW_tight)
  have hμstar_W : ∀ m, μstar ∈ (st m).W := fun m => (hstep_W m (hμstar_cl (m + 1))).1
  have hμstar_D : ∀ m, μstar ∈ D m := fun m => (hstep_W m (hμstar_cl (m + 1))).2
  have hμstar_test : μstar ∈ OMA.S_mo_290315.testMeasures A :=
    hD_sub (mem_iInter.mpr hμstar_D)
  -- Extract `xstar ∈ ⋂ m, Icc (x_m - r_m) (x_m + r_m)`
  let I : ℕ → Set ℝ := fun m => Set.Icc ((st m).x - (st m).r) ((st m).x + (st m).r)
  have hI_anti : Antitone I := antitone_nat_of_succ_le (fun m => (hstep_I m).trans Ioo_subset_Icc_self)
  have hI_ne : ∀ m, (I m).Nonempty := fun m =>
    ⟨(st m).x, by linarith [(st m).hr], by linarith [(st m).hr]⟩
  obtain ⟨xstar, hxstar⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I (fun m => hI_anti (Nat.le_succ m)) hI_ne isCompact_Icc (fun _ => isClosed_Icc)
  have hxstar_mem : ∀ m, xstar ∈ I m := mem_iInter.mp hxstar
  -- Define `O m := ⋃ j, ball (y_{m,j}, δ_{m,j})` and show `μstar (⋂ m, O m) ≥ 1/4`
  let O : ℕ → Set ℝ := fun m => ⋃ j : Fin (st m).L, Metric.ball ((st m).y j) ((st m).δ j)
  have hO_anti : Antitone O := by
    refine antitone_nat_of_succ_le (fun m z hz => ?_)
    rcases mem_iUnion.mp hz with ⟨l, hl⟩
    obtain ⟨j, hj_sub, _⟩ := hstep_ball m l
    exact mem_iUnion.mpr ⟨j, hj_sub hl⟩
  have hO_meas : ∀ m, MeasurableSet (O m) := fun m =>
    (isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have hμstar_O_ge : ∀ m, ENNReal.ofReal (1 / 4) ≤ (μstar : Measure ℝ) (O m) := by
    intro m
    have h1 : (1 / 4 : ℝ) < (μstar : Measure ℝ).real (O m) :=
      lt_trans (cSeq_gt_quarter m) ((st m).hW_mass μstar (hμstar_W m))
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μstar : Measure ℝ) (O m))]
    exact ENNReal.ofReal_le_ofReal h1.le
  have hμstar_inter_ge : ENNReal.ofReal (1 / 4) ≤ (μstar : Measure ℝ) (⋂ m, O m) := by
    rw [measure_iInter_eq_iInf_measure_iInter_le (fun m => (hO_meas m).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf (fun m => ?_)
    have hEq : (⋂ j ≤ m, O j) = O m := by
      ext z
      simp only [mem_iInter]
      exact ⟨fun h => h m le_rfl, fun h j hjm => hO_anti hjm h⟩
    rw [hEq]
    exact hμstar_O_ge m
  -- Prove `⋂ m, O m ⊆ (fun y => y + xstar) '' A`
  have hInter_sub : (⋂ m, O m) ⊆ (fun y => y + xstar) '' A := by
    intro z hz
    have hz_m : ∀ m, ∃ j : Fin (st m).L, z ∈ Metric.ball ((st m).y j) ((st m).δ j) :=
      fun m => mem_iUnion.mp (mem_iInter.mp hz m)
    choose jseq hjseq using hz_m
    -- Prefix chain `(st m).s (jseq m) <+: (st (m+1)).s (jseq (m+1))`
    have hpre_step : ∀ m, (st m).s (jseq m) <+: (st (m + 1)).s (jseq (m + 1)) := by
      intro m
      obtain ⟨j', hj'_sub, hj'_pre⟩ := hstep_ball m (jseq (m + 1))
      have hz_j' : z ∈ Metric.ball ((st m).y j') ((st m).δ j') := hj'_sub (hjseq (m + 1))
      have heq : j' = jseq m := by
        by_contra hne
        exact Set.disjoint_left.mp ((st m).hdisj hne) hz_j' (hjseq m)
      exact heq ▸ hj'_pre
    have hpre_le : ∀ m n, m ≤ n → (st m).s (jseq m) <+: (st n).s (jseq n) := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact List.prefix_refl _
      | succ k _ ih => exact ih.trans (hpre_step k)
    -- Construct the common branch `α : ℕ → ℕ`
    let α : ℕ → ℕ := fun i =>
      ((st (i + 1)).s (jseq (i + 1)))[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        ((st (i + 1)).hs_len (jseq (i + 1))))
    have hα_cyl : ∀ m, α ∈ cyl ((st m).s (jseq m)) := by
      have hpre_get : ∀ {s t : List ℕ}, s <+: t → ∀ {i : ℕ} (hs : i < s.length)
          (ht : i < t.length), t[i]'ht = s[i]'hs := by
        rintro s t ⟨u, rfl⟩ i hs ht
        exact List.getElem_append_left hs
      intro m i
      have hi_lt : (i : ℕ) < ((st m).s (jseq m)).length := i.2
      have hlt1 : (i : ℕ) < ((st ((i : ℕ) + 1)).s (jseq ((i : ℕ) + 1))).length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((st _).hs_len _)
      dsimp only [α]
      by_cases hle : m ≤ (i : ℕ) + 1
      · exact hpre_get (hpre_le m ((i : ℕ) + 1) hle) hi_lt hlt1
      · exact (hpre_get (hpre_le ((i : ℕ) + 1) m (Nat.le_of_not_ge hle)) hlt1 hi_lt).symm
    have hfα_eq : f α = z - xstar := by
      apply eq_of_forall_dist_le
      intro ε hε
      rw [Real.dist_eq]
      have htend0 : Tendsto (fun m : ℕ => (3 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 3
      obtain ⟨m, hm⟩ := (htend0.eventually (Iio_mem_nhds hε)).exists
      have h1 : |z - (st m).y (jseq m)| < (1 / 2 : ℝ) ^ m / 2 := by
        have hz' := hjseq m
        rw [Metric.mem_ball, Real.dist_eq] at hz'
        exact lt_trans hz' ((st m).hδ_le (jseq m))
      have h2 : |xstar - (st m).x| < (1 / 2 : ℝ) ^ m / 2 := by
        have hx' := hxstar_mem m
        have hle_r : |xstar - (st m).x| ≤ (st m).r :=
          abs_le.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
        exact lt_of_le_of_lt hle_r (st m).hr_le
      have h3 : |(z - xstar) - ((st m).y (jseq m) - (st m).x)| < (1 / 2 : ℝ) ^ m := by
        have heq : (z - xstar) - ((st m).y (jseq m) - (st m).x) =
            (z - (st m).y (jseq m)) - (xstar - (st m).x) := by ring
        rw [heq]
        have htri := abs_sub (z - (st m).y (jseq m)) (xstar - (st m).x)
        linarith
      have hy_cl : (st m).y (jseq m) - (st m).x ∈ closure (img f ((st m).s (jseq m))) :=
        (st m).hH_sub (jseq m) ((st m).hy_mem (jseq m))
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      obtain ⟨u, hu_img, hu_dist⟩ :=
        Metric.mem_closure_iff.mp hy_cl ((1 / 2 : ℝ) ^ m) hpow_pos
      rw [Real.dist_eq] at hu_dist
      have hu_fα : |u - f α| < (1 / 2 : ℝ) ^ m :=
        (st m).hs_diam (jseq m) u hu_img (f α) ⟨α, hα_cyl m, rfl⟩
      have h4 : |f α - u| < (1 / 2 : ℝ) ^ m := by rwa [abs_sub_comm]
      have h5 : |u - ((st m).y (jseq m) - (st m).x)| < (1 / 2 : ℝ) ^ m := by rwa [abs_sub_comm]
      have h6 : |((st m).y (jseq m) - (st m).x) - (z - xstar)| < (1 / 2 : ℝ) ^ m := by
        rwa [abs_sub_comm]
      have htri1 : |f α - (z - xstar)| ≤
          |f α - u| + |u - ((st m).y (jseq m) - (st m).x)| +
          |((st m).y (jseq m) - (st m).x) - (z - xstar)| := by
        have t1 := abs_sub_le (f α) u (z - xstar)
        have t2 := abs_sub_le u ((st m).y (jseq m) - (st m).x) (z - xstar)
        linarith
      linarith
    refine ⟨f α, ?_, ?_⟩
    · rw [← hf_range]; exact mem_range_self α
    · linarith
  -- Final contradiction: `0 < 1/4 ≤ μstar (⋂ m, O m) ≤ μstar ((· + xstar) '' A) = 0`
  have hzero : (μstar : Measure ℝ) ((fun y => y + xstar) '' A) = 0 := hμstar_test xstar
  have hle0 : ENNReal.ofReal (1 / 4) ≤ 0 :=
    hμstar_inter_ge.trans ((measure_mono hInter_sub).trans hzero.le)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hle0 hpos

end OMA.Disproof_mo_290315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290315.main) := fun h =>
  OMA.Disproof_mo_290315.disproof_conjunct1 h.1
