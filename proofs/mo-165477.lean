import OMAStatements.S_mo_165477

open OMA.S_mo_165477
open Finset MeasureTheory Filter Topology

namespace OMA.P_mo_165477

lemma mass_nonneg {n m : ℕ} (q : Dist n) (x : Obs n m) : 0 ≤ mass q x :=
  Finset.prod_nonneg fun i _ => q.property.1 (x i)

lemma sum_mass {n m : ℕ} (q : Dist n) : ∑ x : Obs n m, mass q x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Fin n) => q.val a)]
  simp [q.property.2]

lemma tv_nonneg {n : ℕ} (p q : Dist n) : 0 ≤ tv p q := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

lemma tv_le_one {n : ℕ} (p q : Dist n) : tv p q ≤ 1 := by
  unfold tv
  have h : ∑ i, |p.val i - q.val i| ≤ ∑ i, (p.val i + q.val i) := by
    apply Finset.sum_le_sum
    intro i _
    have hp := p.property.1 i
    have hq := q.property.1 i
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, p.property.2, q.property.2] at h
  linarith

lemma abs_tv_sub_tv_le {n : ℕ} (p r q : Dist n) : |tv p r - tv p q| ≤ tv r q := by
  unfold tv
  have hsub : (∑ i, |p.val i - r.val i|) / 2 - (∑ i, |p.val i - q.val i|) / 2 =
      (∑ i, (|p.val i - r.val i| - |p.val i - q.val i|)) / 2 := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  calc |∑ i, (|p.val i - r.val i| - |p.val i - q.val i|)|
      ≤ ∑ i, abs (|p.val i - r.val i| - |p.val i - q.val i|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |r.val i - q.val i| := by
        apply Finset.sum_le_sum
        intro i _
        calc abs (|p.val i - r.val i| - |p.val i - q.val i|)
            ≤ |(p.val i - r.val i) - (p.val i - q.val i)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |r.val i - q.val i| := by rw [← abs_neg]; ring_nf

lemma isClosed_hit {n : ℕ} (p q : Dist n) (e : ℝ) : IsClosed (hit p q e) := by
  change IsClosed {z : I | |z.val - tv p q| ≤ e}
  exact isClosed_le (by fun_prop) continuous_const

lemma measurableSet_hit {n : ℕ} (p q : Dist n) (e : ℝ) : MeasurableSet (hit p q e) :=
  (isClosed_hit p q e).measurableSet

lemma measureReal_hit_le_one {n : ℕ} (p q : Dist n) (e : ℝ) (μ : ProbabilityMeasure I) :
    (μ : Measure I).real (hit p q e) ≤ 1 := by
  calc (μ : Measure I).real (hit p q e)
      ≤ (μ : Measure I).real Set.univ :=
        MeasureTheory.measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

lemma sum_indicator_le_peak {n m : ℕ} (p : Dist n) (e : ℝ) (s : Finset (Dist n))
    (w : s → ℝ) (hw : ∀ q, 0 ≤ w q) (x : Obs n m) (z : I) :
    ∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z ≤
      peak p e s w x := by
  unfold peak
  apply le_csSup
  · refine ⟨∑ q : s, w q * mass q.val x, ?_⟩
    rintro _ ⟨z', rfl⟩
    apply Finset.sum_le_sum
    intro q _
    have hcoeff : 0 ≤ w q * mass q.val x := mul_nonneg (hw q) (mass_nonneg q.val x)
    have hind : (hit p q.val e).indicator (fun _ => (1 : ℝ)) z' ≤ 1 := by
      by_cases hz : z' ∈ hit p q.val e <;> simp [hz]
    calc (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z'
        ≤ (w q * mass q.val x) * 1 := mul_le_mul_of_nonneg_left hind hcoeff
      _ = w q * mass q.val x := mul_one _
  · exact ⟨z, rfl⟩

lemma sufficient_imp_passes {n m : ℕ} (p : Dist n) (e : ℝ) :
    sufficient p e m → passes p e m := by
  rintro ⟨μ, hμ⟩ s w hw
  have h1 : ∑ q : s, w q * ((2 : ℝ) / 3) ≤
      ∑ q : s, w q * ∑ x : Obs n m, mass q.val x * (μ x : Measure I).real (hit p q.val e) := by
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_left (hμ q.val) (hw q)
  have hswap : ∑ q : s, w q * ∑ x : Obs n m, mass q.val x * (μ x : Measure I).real (hit p q.val e) =
      ∑ x : Obs n m, ∑ q : s, (w q * mass q.val x) * (μ x : Measure I).real (hit p q.val e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext x; congr 1; ext q; ring
  have h2 : ∑ x : Obs n m, ∑ q : s, (w q * mass q.val x) * (μ x : Measure I).real (hit p q.val e) ≤
      ∑ x : Obs n m, peak p e s w x := by
    apply Finset.sum_le_sum
    intro x _
    have hint : ∀ q : s, Integrable (fun z : I =>
        (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z) (μ x : Measure I) := by
      intro q
      exact ((integrable_const (1 : ℝ)).indicator (measurableSet_hit p q.val e)).const_mul _
    have heq : ∑ q : s, (w q * mass q.val x) * (μ x : Measure I).real (hit p q.val e) =
        ∫ z : I, (∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z)
          ∂(μ x : Measure I) := by
      rw [integral_finset_sum _ (fun q _ => hint q)]
      apply Finset.sum_congr rfl
      intro q _
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (measurableSet_hit p q.val e)]
      simp
    rw [heq]
    calc ∫ z : I, (∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z)
            ∂(μ x : Measure I)
        ≤ ∫ _ : I, peak p e s w x ∂(μ x : Measure I) := by
          apply integral_mono (integrable_finset_sum _ (fun q _ => hint q)) (integrable_const _)
          intro z
          exact sum_indicator_le_peak p e s w hw x z
      _ = peak p e s w x := by simp [Measure.real]
  linarith

noncomputable def atom {n m : ℕ} (p : Dist n) (e : ℝ) (s : Finset (Dist n))
    (x : Obs n m) (z : I) : s → ℝ :=
  fun q => mass q.val x * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z

lemma finite_range_atom {n m : ℕ} (p : Dist n) (e : ℝ) (s : Finset (Dist n)) (x : Obs n m) :
    (Set.range (atom p e s x)).Finite := by
  classical
  let g : (s → Bool) → (s → ℝ) := fun b q => if b q then mass q.val x else 0
  have hsub : Set.range (atom p e s x) ⊆ Set.range g := by
    rintro _ ⟨z, rfl⟩
    refine ⟨fun q => decide (z ∈ hit p q.val e), ?_⟩
    funext q
    by_cases hz : z ∈ hit p q.val e <;> simp [g, atom, hz]
  exact (Set.finite_range g).subset hsub

lemma exists_prob_for_mem_convexHull {n m : ℕ} (p : Dist n) (e : ℝ) (s : Finset (Dist n))
    (x : Obs n m) {g : s → ℝ} (hg : g ∈ convexHull ℝ (Set.range (atom p e s x))) :
    ∃ μ : ProbabilityMeasure I, ∀ q : s, mass q.val x * (μ : Measure I).real (hit p q.val e) = g q := by
  rw [mem_convexHull_iff_exists_fintype] at hg
  rcases hg with ⟨ι, hι, w, v, hw0, hw1, hv, hsum⟩
  choose z hz using hv
  let m0 : Measure I := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (z i)
  have hm0_prob : IsProbabilityMeasure m0 := by
    refine ⟨?_⟩
    simp only [m0, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]
  let μ0 : ProbabilityMeasure I := ⟨m0, hm0_prob⟩
  refine ⟨μ0, fun q => ?_⟩
  have hmeas : (μ0 : Measure I).real (hit p q.val e) =
      ∑ i : ι, w i * (hit p q.val e).indicator (fun _ => (1 : ℝ)) (z i) := by
    change m0.real (hit p q.val e) = _
    unfold Measure.real
    simp only [m0, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_hit p q.val e)]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 i)]
      by_cases hzi : z i ∈ hit p q.val e <;> simp [hzi]
    · intro i _
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      by_cases hzi : z i ∈ hit p q.val e <;> simp [hzi]
  have hgq : g q = ∑ i : ι, w i * atom p e s x (z i) q := by
    rw [← hsum]
    simp [hz]
  rw [hmeas, hgq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atom]
  ring

lemma exists_max_atom {n m : ℕ} (p : Dist n) (e : ℝ) (s : Finset (Dist n))
    (w : s → ℝ) (hw : ∀ q, 0 ≤ w q) (x : Obs n m) :
    ∃ z : I, peak p e s w x = ∑ q : s, w q * atom p e s x z q := by
  let S : Set ℝ := Set.range fun z : I => ∑ q : s, w q * atom p e s x z q
  have hfin : S.Finite := by
    let φ : (s → ℝ) → ℝ := fun a => ∑ q : s, w q * a q
    have hsub : S ⊆ φ '' Set.range (atom p e s x) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨atom p e s x z, ⟨z, rfl⟩, rfl⟩
    exact ((finite_range_atom p e s x).image φ).subset hsub
  have hne : S.Nonempty := ⟨_, ⟨⟨0, ⟨le_refl _, zero_le_one⟩⟩, rfl⟩⟩
  have hmem : sSup S ∈ S := by
    have hcs := hfin.toFinset.max'_mem (hfin.toFinset_nonempty.mpr hne)
    have heq : sSup S = hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) := by
      apply le_antisymm
      · apply csSup_le hne
        intro y hy
        exact Finset.le_max' _ y (hfin.mem_toFinset.mpr hy)
      · exact le_csSup hfin.bddAbove (hfin.mem_toFinset.mp hcs)
    rw [heq]
    exact hfin.mem_toFinset.mp hcs
  rcases hmem with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  unfold peak
  have hSeq : S = Set.range fun z' : I =>
      ∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1 : ℝ)) z' := by
    ext y; simp only [S, Set.mem_range, atom, mul_assoc]
  rw [← hSeq, ← hz]

lemma passes_imp_exists_finite {n m : ℕ} (p : Dist n) (e : ℝ) (hp : passes p e m)
    (s : Finset (Dist n)) :
    ∃ μ : Obs n m → ProbabilityMeasure I,
      ∀ q ∈ s, (2 : ℝ) / 3 ≤ ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e) := by
  let K : Set (s → ℝ) := {v | ∃ g : Obs n m → (s → ℝ),
    (∀ x, g x ∈ convexHull ℝ (Set.range (atom p e s x))) ∧ v = ∑ x, g x}
  let Kdown : Set (s → ℝ) := {u | ∃ v ∈ K, ∀ q : s, u q ≤ v q}
  have hK_ne : K.Nonempty := by
    let z0 : I := ⟨0, ⟨le_refl _, zero_le_one⟩⟩
    exact ⟨∑ x, atom p e s x z0, fun x => atom p e s x z0,
      fun x => subset_convexHull ℝ _ ⟨z0, rfl⟩, rfl⟩
  have hK_conv : Convex ℝ K := by
    rintro v₁ ⟨g₁, hg₁, rfl⟩ v₂ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
    refine ⟨fun x => a • g₁ x + b • g₂ x, fun x => (convex_convexHull ℝ _) (hg₁ x) (hg₂ x) ha hb hab, ?_⟩
    simp [Finset.sum_add_distrib, Finset.smul_sum]
  have hK_comp : IsCompact K := by
    have hprod : IsCompact (Set.univ.pi fun x : Obs n m => convexHull ℝ (Set.range (atom p e s x))) :=
      isCompact_univ_pi fun x => (finite_range_atom p e s x).isCompact_convexHull ℝ
    have hcont : Continuous (fun g : Obs n m → (s → ℝ) => ∑ x, g x) := by fun_prop
    have hKeq : K = (fun g : Obs n m → (s → ℝ) => ∑ x, g x) ''
        (Set.univ.pi fun x : Obs n m => convexHull ℝ (Set.range (atom p e s x))) := by
      ext v
      simp [K, eq_comm]
    rw [hKeq]
    exact hprod.image hcont
  have hKd_conv : Convex ℝ Kdown := by
    rintro u₁ ⟨v₁, hv₁, h₁⟩ u₂ ⟨v₂, hv₂, h₂⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, hK_conv hv₁ hv₂ ha hb hab, fun q => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h₁ q, h₂ q]
  have hKd_closed : IsClosed Kdown := by
    refine IsSeqClosed.isClosed fun u ulim hu htend => ?_
    choose v hv hle using hu
    obtain ⟨vlim, hvlim, φ, hφ, hvtend⟩ := hK_comp.isSeqCompact hv
    refine ⟨vlim, hvlim, fun q => ?_⟩
    have h1 : Tendsto (fun k => u (φ k) q) atTop (𝓝 (ulim q)) :=
      (continuous_apply q).continuousAt.tendsto.comp (htend.comp hφ.tendsto_atTop)
    have h2 : Tendsto (fun k => v (φ k) q) atTop (𝓝 (vlim q)) :=
      (continuous_apply q).continuousAt.tendsto.comp hvtend
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => hle (φ k) q)
  let target : s → ℝ := fun _ => (2 : ℝ) / 3
  have htarget_mem : target ∈ Kdown := by
    by_contra hnot
    obtain ⟨f, u, hlt, hut⟩ := geometric_hahn_banach_closed_point hKd_conv hKd_closed hnot
    let w : s → ℝ := fun q => f (Pi.single q 1)
    have hf_eq : ∀ a : s → ℝ, f a = ∑ q : s, w q * a q := by
      intro a
      have ha : a = ∑ q : s, a q • Pi.single q (1 : ℝ) := by
        funext r
        simp [Pi.single_apply]
      conv_lhs => rw [ha]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_nn : ∀ q : s, 0 ≤ w q := by
      intro q
      by_contra hneg
      push_neg at hneg
      rcases hK_ne with ⟨v0, hv0⟩
      let t : ℝ := max 0 ((u - f v0) / (-w q) + 1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have hmem : v0 - t • Pi.single q (1 : ℝ) ∈ Kdown := by
        refine ⟨v0, hv0, fun r => ?_⟩
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have : 0 ≤ t * (Pi.single q (1 : ℝ) : s → ℝ) r := by
          by_cases hr : r = q <;> simp [hr, ht0]
        linarith
      have hfl := hlt _ hmem
      rw [map_sub, map_smul, smul_eq_mul] at hfl
      have hbig : (u - f v0) / (-w q) < t := by
        have h1 : (u - f v0) / (-w q) + 1 ≤ t := le_max_right _ _
        linarith
      have hwpos : 0 < -w q := by linarith
      have : u - f v0 < t * (-w q) := (div_lt_iff₀ hwpos).mp hbig
      linarith
    choose z hz using fun x : Obs n m => exists_max_atom p e s w hw_nn x
    let vstar : s → ℝ := ∑ x : Obs n m, atom p e s x (z x)
    have hvstar_mem : vstar ∈ Kdown :=
      ⟨vstar, ⟨fun x => atom p e s x (z x), fun x => subset_convexHull ℝ _ ⟨z x, rfl⟩, rfl⟩,
        fun _ => le_refl _⟩
    have hsum_peak : ∑ x : Obs n m, peak p e s w x = f vstar := by
      calc ∑ x : Obs n m, peak p e s w x
          = ∑ x : Obs n m, ∑ q : s, w q * atom p e s x (z x) q := by
            apply Finset.sum_congr rfl; intro x _; exact hz x
        _ = ∑ q : s, w q * ∑ x : Obs n m, atom p e s x (z x) q := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro q _; rw [Finset.mul_sum]
        _ = f vstar := by
            rw [hf_eq]; simp [vstar]
    have htarget_eq : f target = ∑ q : s, w q * ((2 : ℝ) / 3) := by
      rw [hf_eq]
    have hpass := hp s w hw_nn
    linarith [hlt vstar hvstar_mem]
  rcases htarget_mem with ⟨v, ⟨g, hg, rfl⟩, hle⟩
  choose μ hμ using fun x : Obs n m => exists_prob_for_mem_convexHull p e s x (hg x)
  refine ⟨μ, fun q hq => ?_⟩
  have hq' := hle ⟨q, hq⟩
  simp only [target, Finset.sum_apply] at hq'
  calc (2 : ℝ) / 3 ≤ ∑ x : Obs n m, g x ⟨q, hq⟩ := hq'
    _ = ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e) := by
        apply Finset.sum_congr rfl; intro x _; exact (hμ x ⟨q, hq⟩).symm

lemma isClosed_constraint {n m : ℕ} (p : Dist n) (e : ℝ) (q : Dist n) :
    IsClosed {μ : Obs n m → ProbabilityMeasure I |
      (2 : ℝ) / 3 ≤ ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)} := by
  let C := {μ : Obs n m → ProbabilityMeasure I |
      (2 : ℝ) / 3 ≤ ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)}
  rw [isClosed_iff_clusterPt]
  intro μ hcl
  let L : Filter (Obs n m → ProbabilityMeasure I) := 𝓝 μ ⊓ 𝓟 C
  have hL : L.NeBot := hcl
  have hL_tend : Tendsto id L (𝓝 μ) := inf_le_left
  have hL_C : ∀ᶠ ν in L, ν ∈ C := Filter.mem_inf_of_right (mem_principal_self C)
  change (2 : ℝ) / 3 ≤ ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hev_x : ∀ x : Obs n m, ∀ᶠ ν in L,
      (ν x : Measure I).real (hit p q e) ≤ (μ x : Measure I).real (hit p q e) + δ := by
    intro x
    have htx : Tendsto (fun ν : Obs n m → ProbabilityMeasure I => ν x) L (𝓝 (μ x)) :=
      (continuous_apply x).continuousAt.tendsto.comp hL_tend
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htx (isClosed_hit p q e)
    have hlt_top : (μ x : Measure I) (hit p q e) ≠ ⊤ := measure_ne_top _ _
    have hlt : L.limsup (fun ν => (ν x : Measure I) (hit p q e)) <
        (μ x : Measure I) (hit p q e) + ENNReal.ofReal δ :=
      lt_of_le_of_lt hlim (ENNReal.lt_add_right hlt_top (ENNReal.ofReal_pos.mpr hδ).ne')
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with ν hν
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hlt_top, ENNReal.ofReal_ne_top⟩) hν.le
    rw [ENNReal.toReal_add hlt_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at hto
    exact hto
  have hev : ∀ᶠ ν in L, (2 : ℝ) / 3 ≤ (∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)) + δ := by
    filter_upwards [hL_C, Filter.eventually_all.mpr hev_x] with ν hνC hνx
    calc (2 : ℝ) / 3
        ≤ ∑ x : Obs n m, mass q x * (ν x : Measure I).real (hit p q e) := hνC
      _ ≤ ∑ x : Obs n m, mass q x * ((μ x : Measure I).real (hit p q e) + δ) := by
          apply Finset.sum_le_sum
          intro x _
          exact mul_le_mul_of_nonneg_left (hνx x) (mass_nonneg q x)
      _ = (∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)) +
          (∑ x : Obs n m, mass q x) * δ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)) + δ := by
          rw [sum_mass q, one_mul]
  exact hev.exists.choose_spec

lemma passes_imp_sufficient {n m : ℕ} (p : Dist n) (e : ℝ) (hp : passes p e m) :
    sufficient p e m := by
  let C : Dist n → Set (Obs n m → ProbabilityMeasure I) := fun q =>
    {μ | (2 : ℝ) / 3 ≤ ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)}
  by_contra hnot
  have hempty : ⋂ q : Dist n, C q = ∅ := by
    ext μ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra hall
    push_neg at hall
    exact hnot ⟨μ, hall⟩
  have hcomp : IsCompact (Set.univ : Set (Obs n m → ProbabilityMeasure I)) := isCompact_univ
  have hsub := hcomp.elim_finite_subfamily_closed C (isClosed_constraint p e)
    (by simp [hempty])
  obtain ⟨s, hs⟩ := hsub
  rw [Set.univ_inter] at hs
  obtain ⟨μ, hμ⟩ := passes_imp_exists_finite p e hp s
  have hmem : μ ∈ ⋂ q ∈ s, C q := by
    simp only [Set.mem_iInter]
    exact hμ
  rw [hs] at hmem
  exact hmem

noncomputable def emp {n m : ℕ} (hm : 0 < m) (x : Obs n m) : Dist n :=
  ⟨fun i => (∑ j : Fin m, if x j = i then (1 : ℝ) else 0) / (m : ℝ), by
    constructor
    · intro i
      exact div_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    · rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : ∀ j : Fin m, ∑ i : Fin n, (if x j = i then (1 : ℝ) else 0) = 1 := by
        intro j; simp
      simp [h1, ne_of_gt (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]⟩

lemma sum_mass_ind_sub {n m : ℕ} (q : Dist n) (i : Fin n) (j k : Fin m) :
    ∑ x : Obs n m, mass q x * (((if x j = i then (1 : ℝ) else 0) - q.val i) *
      ((if x k = i then (1 : ℝ) else 0) - q.val i)) =
    if j = k then q.val i * (1 - q.val i) else 0 := by
  have hmean : ∑ a : Fin n, q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.property.2, one_mul]
    simp
  have hvar : ∑ a : Fin n, q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i) ^ 2 =
      q.val i * (1 - q.val i) := by
    have hsq : ∀ a : Fin n,
        q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i) ^ 2 =
        q.val a * (if a = i then (1 : ℝ) else 0) -
          2 * q.val i * (q.val a * (if a = i then (1 : ℝ) else 0)) +
          q.val i ^ 2 * q.val a := by
      intro a; split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, q.property.2]
    simp; ring
  by_cases hjk : j = k
  · subst hjk
    simp only [if_true]
    have hrew : ∀ x : Obs n m,
        mass q x * (((if x j = i then (1 : ℝ) else 0) - q.val i) *
          ((if x j = i then (1 : ℝ) else 0) - q.val i)) =
        ∏ l : Fin m, (if l = j then q.val (x l) * ((if x l = i then (1 : ℝ) else 0) - q.val i) ^ 2
          else q.val (x l)) := by
      intro x
      unfold mass
      rw [← Finset.mul_prod_erase Finset.univ (fun l => q.val (x l)) (Finset.mem_univ j)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l => if l = j then q.val (x l) * ((if x l = i then (1 : ℝ) else 0) - q.val i) ^ 2
          else q.val (x l)) (Finset.mem_univ j)]
      simp only [if_true]
      have hprod : ∏ l ∈ Finset.univ.erase j,
          (if l = j then q.val (x l) * ((if x l = i then (1 : ℝ) else 0) - q.val i) ^ 2
            else q.val (x l)) =
          ∏ l ∈ Finset.univ.erase j, q.val (x l) := by
        apply Finset.prod_congr rfl
        intro l hl
        simp [(Finset.mem_erase.mp hl).1]
      rw [hprod]; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (l : Fin m) (a : Fin n) =>
      if l = j then q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i) ^ 2 else q.val a)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [if_true, hvar]
    have hrest : ∏ l ∈ Finset.univ.erase j,
        ∑ a : Fin n, (if l = j then q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i) ^ 2
          else q.val a) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      simp [(Finset.mem_erase.mp hl).1, q.property.2]
    rw [hrest, mul_one]
  · simp only [hjk, if_false]
    let f : Fin m → Fin n → ℝ := fun l a =>
      if l = j then q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i)
      else if l = k then q.val a * ((if a = i then (1 : ℝ) else 0) - q.val i)
      else q.val a
    have hrew : ∀ x : Obs n m,
        mass q x * (((if x j = i then (1 : ℝ) else 0) - q.val i) *
          ((if x k = i then (1 : ℝ) else 0) - q.val i)) = ∏ l : Fin m, f l (x l) := by
      intro x
      unfold mass
      have hj : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j
      have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun l => q.val (x l)) hj]
      rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun l => q.val (x l)) hk]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => f l (x l)) hj]
      rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun l => f l (x l)) hk]
      have hfj : f j (x j) = q.val (x j) * ((if x j = i then (1 : ℝ) else 0) - q.val i) := by
        simp [f]
      have hfk : f k (x k) = q.val (x k) * ((if x k = i then (1 : ℝ) else 0) - q.val i) := by
        simp [f, Ne.symm hjk]
      have hrest : ∏ l ∈ (Finset.univ.erase j).erase k, f l (x l) =
          ∏ l ∈ (Finset.univ.erase j).erase k, q.val (x l) := by
        apply Finset.prod_congr rfl
        intro l hl
        simp [f, (Finset.mem_erase.mp hl).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
      rw [hfj, hfk, hrest]; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum f]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simpa [f] using hmean

lemma sufficient_of_bound {n m : ℕ} (p : Dist n) (e : ℝ) (he : 0 < e) (hm : 0 < m)
    (hbound : 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e ^ 2) : sufficient p e m := by
  let est : Obs n m → I := fun x => ⟨tv p (emp hm x), ⟨tv_nonneg _ _, tv_le_one _ _⟩⟩
  let μ : Obs n m → ProbabilityMeasure I := fun x => ⟨Measure.dirac (est x), Measure.dirac.isProbabilityMeasure⟩
  refine ⟨μ, fun q => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hreal : ∀ x : Obs n m, (μ x : Measure I).real (hit p q e) =
      if |tv p (emp hm x) - tv p q| ≤ e then 1 else 0 := by
    intro x
    unfold Measure.real
    change (Measure.dirac (est x) (hit p q e)).toReal = _
    rw [Measure.dirac_apply' _ (measurableSet_hit p q e)]
    by_cases hx : est x ∈ hit p q e
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, ENNReal.toReal_one]
      have hx' : |tv p (emp hm x) - tv p q| ≤ e := hx
      simp [hx']
    · simp only [Set.indicator_of_notMem hx, ENNReal.toReal_zero]
      have hx' : ¬ |tv p (emp hm x) - tv p q| ≤ e := hx
      simp [hx']
  have hfail : 1 - ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e) ≤
      (∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2) / e ^ 2 := by
    calc 1 - ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e)
        = ∑ x : Obs n m, mass q x - ∑ x : Obs n m, mass q x * (μ x : Measure I).real (hit p q e) := by
          rw [sum_mass q]
      _ = ∑ x : Obs n m, mass q x * (1 - (μ x : Measure I).real (hit p q e)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro x _; ring
      _ ≤ ∑ x : Obs n m, mass q x * (tv (emp hm x) q ^ 2 / e ^ 2) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (mass_nonneg q x)
          rw [hreal x]
          split_ifs with hx
          · rw [sub_self]; positivity
          · push_neg at hx
            have htv : e < tv (emp hm x) q := lt_of_lt_of_le hx (abs_tv_sub_tv_le p (emp hm x) q)
            rw [sub_zero, one_le_div (by positivity)]
            nlinarith
      _ = (∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2) / e ^ 2 := by
          simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
  have hvar_i : ∀ i : Fin n,
      ∑ x : Obs n m, mass q x * ((emp hm x).val i - q.val i) ^ 2 =
      q.val i * (1 - q.val i) / (m : ℝ) := by
    intro i
    have hdiff : ∀ x : Obs n m, (emp hm x).val i - q.val i =
        (∑ j : Fin m, ((if x j = i then (1 : ℝ) else 0) - q.val i)) / (m : ℝ) := by
      intro x
      change (∑ j : Fin m, if x j = i then (1 : ℝ) else 0) / (m : ℝ) - q.val i = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hm_pos]
    have hsq : ∀ x : Obs n m, ((emp hm x).val i - q.val i) ^ 2 =
        (∑ j : Fin m, ∑ k : Fin m,
          ((if x j = i then (1 : ℝ) else 0) - q.val i) *
          ((if x k = i then (1 : ℝ) else 0) - q.val i)) / (m : ℝ) ^ 2 := by
      intro x
      rw [hdiff x, div_pow, sq (∑ j : Fin m, _), Finset.sum_mul_sum]
    simp_rw [hsq, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ j : Fin m, ∑ x : Obs n m, ∑ k : Fin m,
        mass q x * (((if x j = i then (1 : ℝ) else 0) - q.val i) *
          ((if x k = i then (1 : ℝ) else 0) - q.val i)) =
        ∑ j : Fin m, ∑ k : Fin m, ∑ x : Obs n m,
          mass q x * (((if x j = i then (1 : ℝ) else 0) - q.val i) *
            ((if x k = i then (1 : ℝ) else 0) - q.val i)) := by
      apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
    rw [hswap]
    simp_rw [sum_mass_ind_sub q i]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hm_pos]
  have hEtV : ∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2 ≤ (n : ℝ) / (4 * (m : ℝ)) := by
    have hcs : ∀ x : Obs n m, tv (emp hm x) q ^ 2 ≤
        ((n : ℝ) / 4) * ∑ i : Fin n, ((emp hm x).val i - q.val i) ^ 2 := by
      intro x
      unfold tv
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin n => |(emp hm x).val i - q.val i|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
      linarith
    calc ∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2
        ≤ ∑ x : Obs n m, mass q x * (((n : ℝ) / 4) * ∑ i : Fin n, ((emp hm x).val i - q.val i) ^ 2) := by
          apply Finset.sum_le_sum; intro x _
          exact mul_le_mul_of_nonneg_left (hcs x) (mass_nonneg q x)
      _ = ((n : ℝ) / 4) * ∑ i : Fin n, ∑ x : Obs n m, mass q x * ((emp hm x).val i - q.val i) ^ 2 := by
          have : ∀ x : Obs n m, mass q x * (((n : ℝ) / 4) * ∑ i : Fin n, ((emp hm x).val i - q.val i) ^ 2) =
              ((n : ℝ) / 4) * ∑ i : Fin n, mass q x * ((emp hm x).val i - q.val i) ^ 2 := fun x => by
            rw [← mul_assoc, mul_comm (mass q x), mul_assoc, Finset.mul_sum]
          simp_rw [this]
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ((n : ℝ) / 4) * ∑ i : Fin n, q.val i * (1 - q.val i) / (m : ℝ) := by
          simp_rw [hvar_i]
      _ ≤ ((n : ℝ) / 4) * (1 / (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Finset.sum_div]
          gcongr
          calc ∑ i : Fin n, q.val i * (1 - q.val i)
              ≤ ∑ i : Fin n, q.val i := by
                apply Finset.sum_le_sum; intro i _
                have := q.property.1 i
                nlinarith
            _ = 1 := q.property.2
      _ = (n : ℝ) / (4 * (m : ℝ)) := by ring
  have hle13 : (∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2) / e ^ 2 ≤ (1 : ℝ) / 3 := by
    calc (∑ x : Obs n m, mass q x * tv (emp hm x) q ^ 2) / e ^ 2
        ≤ ((n : ℝ) / (4 * (m : ℝ))) / e ^ 2 := by gcongr
      _ = (n : ℝ) / (4 * (m : ℝ) * e ^ 2) := by ring
      _ ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  linarith

lemma sufficient_mono {n m₁ m₂ : ℕ} (p : Dist n) (e : ℝ) (h : m₁ ≤ m₂)
    (hs : sufficient p e m₁) : sufficient p e m₂ := by
  rcases hs with ⟨μ, hμ⟩
  let eqv : Obs n m₂ ≃ Obs n m₁ × Obs n (m₂ - m₁) :=
    (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h).symm) (Equiv.refl _)).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))
  refine ⟨fun x => μ (eqv x).1, fun q => ?_⟩
  have hmass_eq : ∀ x₁ : Obs n m₁, ∀ x₂ : Obs n (m₂ - m₁),
      mass q (eqv.symm (x₁, x₂)) = mass q x₁ * mass q x₂ := by
    intro x₁ x₂
    unfold mass
    rw [← Fintype.prod_equiv (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))
      (fun i => q.val (eqv.symm (x₁, x₂) (finCongr (Nat.add_sub_of_le h) (finSumFinEquiv i))))
      (fun j => q.val (eqv.symm (x₁, x₂) j))
      (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;> simp [eqv]
  calc (2 : ℝ) / 3
      ≤ ∑ x₁ : Obs n m₁, mass q x₁ * (μ x₁ : Measure I).real (hit p q e) := hμ q
    _ = ∑ x₁ : Obs n m₁, (mass q x₁ * (μ x₁ : Measure I).real (hit p q e)) *
          ∑ x₂ : Obs n (m₂ - m₁), mass q x₂ := by
        rw [sum_mass q]; simp
    _ = ∑ pair : Obs n m₁ × Obs n (m₂ - m₁),
          (mass q pair.1 * mass q pair.2) * (μ pair.1 : Measure I).real (hit p q e) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro x₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x₂ _; ring
    _ = ∑ x : Obs n m₂, mass q x * (μ (eqv x).1 : Measure I).real (hit p q e) := by
        rw [← Fintype.sum_equiv eqv.symm
          (fun pair => (mass q pair.1 * mass q pair.2) * (μ pair.1 : Measure I).real (hit p q e))
          (fun x => mass q x * (μ (eqv x).1 : Measure I).real (hit p q e))]
        intro pair
        simp [hmass_eq]

end OMA.P_mo_165477

theorem OMA.solution : type_of% @OMA.S_mo_165477.main := by
  intro n p e he
  have h1 : ∀ m : ℕ, sufficient p e m ↔ passes p e m :=
    fun m => ⟨OMA.P_mo_165477.sufficient_imp_passes p e, OMA.P_mo_165477.passes_imp_sufficient p e⟩
  have h2 : ∀ m : ℕ, 0 < m → 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e ^ 2 → sufficient p e m :=
    fun m hm hb => OMA.P_mo_165477.sufficient_of_bound p e he hm hb
  refine ⟨h1, h2, fun m => ?_⟩
  have hset : {k | passes p e k} = {k | sufficient p e k} := by
    ext k; exact (h1 k).symm
  rw [hset]
  constructor
  · intro hm
    exact Nat.sInf_le hm
  · intro hle
    have hne : {k | sufficient p e k}.Nonempty := by
      obtain ⟨M, hM⟩ := exists_nat_gt (3 * (n : ℝ) / (4 * e ^ 2))
      refine ⟨M + 1, h2 (M + 1) (Nat.succ_pos M) ?_⟩
      have he2 : 0 < 4 * e ^ 2 := by positivity
      have : 3 * (n : ℝ) < (M : ℝ) * (4 * e ^ 2) := (div_lt_iff₀ he2).mp hM
      push_cast; linarith
    exact OMA.P_mo_165477.sufficient_mono p e hle (Nat.sInf_mem hne)
