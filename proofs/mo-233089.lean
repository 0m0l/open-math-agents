import OMAStatements.S_mo_233089

open OMA.S_mo_233089
open Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace OMA.Mo233089Proof

abbrev Frames (n : ℕ) := Fin (n + 1) → Space n

def zeroAt {n : ℕ} (v : Space n) : Set (Frames n) :=
  {u | ⟪v, u 0⟫_ℝ = 0}

def coordinateZeros {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (k : ℕ) : Set (Frames n) :=
  {u | ∀ i : Fin (n + 1), i.val < k → u ∈ zeroAt (b i)}

lemma zeroAt_measurable {n : ℕ} (v : Space n) : MeasurableSet (zeroAt v) := by
  have hc : Continuous (fun u : Frames n => ⟪v, u 0⟫_ℝ) :=
    continuous_const.inner (continuous_apply (0 : Fin (n + 1)))
  exact (isClosed_eq hc continuous_const).measurableSet

lemma coordinateZeros_measurable {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (k : ℕ) :
    MeasurableSet (coordinateZeros b k) := by
  have hs : coordinateZeros b k =
      ⋂ i : {i : Fin (n + 1) // i.val < k}, zeroAt (b i.val) := by
    ext u
    rw [Set.mem_iInter]
    change (∀ i : Fin (n + 1), i.val < k → u ∈ zeroAt (b i)) ↔
      (∀ i : {i : Fin (n + 1) // i.val < k}, u ∈ zeroAt (b i.val))
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [hs]
  exact MeasurableSet.iInter fun i => zeroAt_measurable (b i.val)

lemma coordinateZeros_succ {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n)) (k : ℕ)
    (i : Fin (n + 1)) (hi : i.val = k) :
    coordinateZeros b (k + 1) = coordinateZeros b k ∩ zeroAt (b i) := by
  ext u
  change (∀ l : Fin (n + 1), l.val < k + 1 → u ∈ zeroAt (b l)) ↔
    ((∀ l : Fin (n + 1), l.val < k → u ∈ zeroAt (b l)) ∧ u ∈ zeroAt (b i))
  constructor
  · intro h
    exact ⟨fun l hl => h l (by omega), h i (by omega)⟩
  · intro h l hl
    by_cases hlt : l.val < k
    · exact h.1 l hlt
    · have he : l = i := Fin.ext (by omega)
      simpa only [he] using h.2

set_option maxHeartbeats 2000000 in
lemma coordinateZeros_step {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (ν : Measure (Frames n)) [IsProbabilityMeasure ν]
    (hinv : ∀ R : Space n ≃ₗᵢ[ℝ] Space n,
      Measure.map (fun u : Frames n => fun i => R (u i)) ν = ν)
    (p : ℕ) (hp : p < n) (hnext : ν (coordinateZeros b (p + 2)) = 0) :
    ν (coordinateZeros b (p + 1)) = 0 := by
  classical
  let i : Fin (n + 1) := ⟨p, by omega⟩
  let j : Fin (n + 1) := ⟨p + 1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    change p = p + 1 at hh
    omega
  let w (t : ℕ) : Space n := b i + (t : ℝ) • b j
  let B (t : ℕ) : Set (Frames n) := coordinateZeros b p ∩ zeroAt (w t)
  have hmeas (t : ℕ) : MeasurableSet (B t) :=
    (coordinateZeros_measurable b p).inter (zeroAt_measurable (w t))
  have hsame (t : ℕ) : ν (B t) = ν (coordinateZeros b (p + 1)) := by
    have hwi : ⟪b i, w t⟫_ℝ = 1 := by
      simp only [w, inner_add_right, real_inner_smul_right, b.inner_eq_one,
        b.inner_eq_zero hij, mul_zero, add_zero]
    have hw : w t ≠ 0 := by
      intro hz
      rw [hz, inner_zero_right] at hwi
      exact zero_ne_one hwi
    have hn : ‖w t‖ ≠ 0 := fun h => hw (norm_eq_zero.mp h)
    let v : Space n := ‖w t‖⁻¹ • w t
    have hv : ‖v‖ = 1 := by
      change ‖‖w t‖⁻¹ • w t‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]
    let K : Submodule ℝ (Space n) :=
      (Submodule.span ℝ ({b i - v} : Set (Space n))).orthogonal
    let R : Space n ≃ₗᵢ[ℝ] Space n := K.reflection
    have hRi : R (b i) = v :=
      Submodule.reflection_sub ((b.norm_eq_one i).trans hv.symm)
    have hfix (l : Fin (n + 1)) (hl : l.val < p) : R (b l) = b l := by
      have hil : i ≠ l := by
        intro he
        have hh := congrArg Fin.val he
        change p = l.val at hh
        omega
      have hjl : j ≠ l := by
        intro he
        have hh := congrArg Fin.val he
        change p + 1 = l.val at hh
        omega
      change K.reflection (b l) = b l
      apply Submodule.reflection_mem_subspace_eq_self
      change b l ∈ (Submodule.span ℝ ({b i - v} : Set (Space n))).orthogonal
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp only [v, w, inner_sub_left, inner_add_left, real_inner_smul_left,
        b.inner_eq_zero hil, b.inner_eq_zero hjl, mul_zero, add_zero, sub_zero]
    have hsymm : R.symm = R := Submodule.reflection_symm
    have hflip (a z : Space n) : ⟪a, R z⟫_ℝ = ⟪R a, z⟫_ℝ := by
      simpa only [hsymm] using (R.inner_map_eq_flip a z).symm
    let T : Frames n → Frames n := fun u l => R (u l)
    have hT : Continuous T :=
      continuous_pi fun l => R.continuous.comp (continuous_apply l)
    have hpre : T ⁻¹' coordinateZeros b (p + 1) = B t := by
      rw [coordinateZeros_succ b p i rfl]
      ext u
      change
        ((∀ l : Fin (n + 1), l.val < p → ⟪b l, R (u 0)⟫_ℝ = 0) ∧
          ⟪b i, R (u 0)⟫_ℝ = 0) ↔
        ((∀ l : Fin (n + 1), l.val < p → ⟪b l, u 0⟫_ℝ = 0) ∧
          ⟪w t, u 0⟫_ℝ = 0)
      apply and_congr
      · apply forall_congr'
        intro l
        apply forall_congr'
        intro hl
        rw [hflip (b l) (u 0), hfix l hl]
      · rw [hflip (b i) (u 0), hRi]
        change (⟪‖w t‖⁻¹ • w t, u 0⟫_ℝ = 0) ↔ (⟪w t, u 0⟫_ℝ = 0)
        simp only [real_inner_smul_left, mul_eq_zero, inv_eq_zero, hn, false_or]
    have hm := Measure.map_apply (μ := ν) hT.measurable
      (coordinateZeros_measurable b (p + 1))
    have hmap : Measure.map T ν = ν := hinv R
    rw [hmap, hpre] at hm
    exact hm.symm
  have hdis : Pairwise (fun s t : ℕ => AEDisjoint ν (B s) (B t)) := by
    intro s t hst
    change ν (B s ∩ B t) = 0
    refine measure_mono_null ?_ hnext
    intro u hu
    change
      ((u ∈ coordinateZeros b p) ∧ ⟪w s, u 0⟫_ℝ = 0) ∧
      ((u ∈ coordinateZeros b p) ∧ ⟪w t, u 0⟫_ℝ = 0) at hu
    have hs := hu.1.2
    have ht := hu.2.2
    simp only [w, inner_add_left, real_inner_smul_left] at hs ht
    have hne : (s : ℝ) ≠ (t : ℝ) := by
      intro he
      apply hst
      exact_mod_cast he
    have hmul : ((s : ℝ) - (t : ℝ)) * ⟪b j, u 0⟫_ℝ = 0 := by
      linear_combination hs - ht
    have hj : ⟪b j, u 0⟫_ℝ = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have hi : ⟪b i, u 0⟫_ℝ = 0 := by
      simpa only [hj, mul_zero, add_zero] using hs
    rw [coordinateZeros_succ b (p + 1) j rfl, coordinateZeros_succ b p i rfl]
    exact ⟨⟨hu.1.1, hi⟩, hj⟩
  by_contra hzero
  have htop : (∑' _ : ℕ, ν (coordinateZeros b (p + 1))) = ⊤ := by
    first
    | exact ENNReal.tsum_const_eq_top_of_ne_zero hzero
    | simp [ENNReal.tsum_const, hzero]
  have hsum : (∑' t : ℕ, ν (B t)) = ∑' _ : ℕ, ν (coordinateZeros b (p + 1)) :=
    tsum_congr hsame
  have hbound : ν (⋃ t, B t) ≤ (1 : ℝ≥0∞) := by
    calc
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := IsProbabilityMeasure.measure_univ
  rw [measure_iUnion₀ (f := B) hdis (fun t => (hmeas t).nullMeasurableSet),
    hsum, htop] at hbound
  exact (not_le_of_gt (by simp : (1 : ℝ≥0∞) < ⊤)) hbound

lemma zeroAt_null {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (ν : Measure (Frames n)) [IsProbabilityMeasure ν]
    (horth : ∀ᵐ u ∂ν, Orthonormal ℝ u)
    (hinv : ∀ R : Space n ≃ₗᵢ[ℝ] Space n,
      Measure.map (fun u : Frames n => fun i => R (u i)) ν = ν) :
    ν (zeroAt (b 0)) = 0 := by
  have hfull : ν (coordinateZeros b (n + 1)) = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [horth] with u hu
    change u ∉ coordinateZeros b (n + 1)
    intro h
    have hc (i : Fin (n + 1)) : ⟪b i, u 0⟫_ℝ = 0 := h i i.isLt
    have hs := b.sum_sq_inner_right (u 0)
    simp [hc, hu.norm_eq_one] at hs
  have hdesc : ∀ q k : ℕ, k + q = n + 1 → 0 < k → ν (coordinateZeros b k) = 0 := by
    intro q
    induction q with
    | zero =>
        intro k hk _
        have he : k = n + 1 := by omega
        simpa only [he] using hfull
    | succ q ih =>
        intro k hk hpos
        have he : k - 1 + 1 = k := by omega
        have hh : ν (coordinateZeros b (k - 1 + 2)) = 0 :=
          ih (k - 1 + 2) (by omega) (by omega)
        have hstep := coordinateZeros_step b ν hinv (k - 1) (by omega) hh
        simpa only [he] using hstep
  have hone : coordinateZeros b 1 = zeroAt (b 0) := by
    ext u
    change (∀ i : Fin (n + 1), i.val < 1 → u ∈ zeroAt (b i)) ↔ u ∈ zeroAt (b 0)
    constructor
    · intro h
      exact h 0 (by change 0 < 1; omega)
    · intro h i hi
      have he : i = 0 := Fin.ext (by change i.val = 0; omega)
      simpa only [he] using h
  have hz := hdesc n 1 (by omega) Nat.one_pos
  rwa [hone] at hz

set_option maxHeartbeats 1000000 in
lemma energy_eq_implies_zeroAt {n r : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (Space n))
    (d : Fin (n + 1) → ℝ) (hd : StrictMono d) (u : Frames n) (hr : 0 < r)
    (he : sInf (energy b d u r '' {x : Space n | ‖x‖ = 1}) - d 0 = 0) :
    u ∈ zeroAt (b 0) := by
  classical
  have hcont : Continuous (energy b d u r) := by
    unfold energy
    apply Continuous.add
    · refine continuous_finset_sum _ (fun i _ => ?_)
      exact continuous_const.mul ((continuous_const.inner continuous_id).pow 2)
    · refine continuous_finset_sum _ (fun i _ => ?_)
      exact (continuous_const.inner continuous_id).pow 2
  have hcompact : IsCompact {x : Space n | ‖x‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : Space n) (1 : ℝ))
  have hne : ({x : Space n | ‖x‖ = 1} : Set (Space n)).Nonempty :=
    ⟨b 0, b.norm_eq_one 0⟩
  obtain ⟨x, hx, hxmin⟩ :=
    (hcompact.image hcont).sInf_mem (hne.image (energy b d u r))
  change ‖x‖ = 1 at hx
  have henergy : energy b d u r x = d 0 := hxmin.trans (sub_eq_zero.mp he)
  let a (i : Fin (n + 1)) : ℝ := ⟪b i, x⟫_ℝ
  let F (i : Fin (n + 1)) : ℝ := (d i - d 0) * a i ^ 2
  let G (i : Fin (n + 1)) : ℝ := ⟪u i, x⟫_ℝ ^ 2
  let S := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < r)
  have ha : (∑ i, a i ^ 2) = 1 := by
    simpa only [a, hx, one_pow] using b.sum_sq_inner_right x
  have hF (i : Fin (n + 1)) : 0 ≤ F i := by
    have hi : (0 : Fin (n + 1)) ≤ i := by
      change 0 ≤ i.val
      exact Nat.zero_le _
    exact mul_nonneg (sub_nonneg.mpr (hd.monotone hi)) (sq_nonneg _)
  have hG (i : Fin (n + 1)) : 0 ≤ G i := sq_nonneg _
  have hshift : (∑ i, F i) = (∑ i, d i * a i ^ 2) - d 0 := by
    simp only [F, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, mul_one]
  change (∑ i, d i * a i ^ 2) + (∑ i ∈ S, G i) = d 0 at henergy
  have hsum : (∑ i, F i) + (∑ i ∈ S, G i) = 0 := by
    rw [hshift]
    linarith only [henergy]
  have hFn : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun i _ => hF i
  have hGn : 0 ≤ ∑ i ∈ S, G i := Finset.sum_nonneg fun i _ => hG i
  have hFz : (∑ i, F i) = 0 := by linarith only [hsum, hFn, hGn]
  have hGz : (∑ i ∈ S, G i) = 0 := by linarith only [hsum, hFn, hGn]
  have hother (i : Fin (n + 1)) (hi : i ≠ 0) : a i = 0 := by
    have hpos : (0 : Fin (n + 1)) < i := by
      change 0 < i.val
      have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega
    have hz : F i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hF j)).mp hFz i (Finset.mem_univ _)
    change (d i - d 0) * a i ^ 2 = 0 at hz
    have hs := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (sub_pos.mpr (hd hpos)))
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hs)).elim id id
  have hxrepr : x = a 0 • b 0 := by
    calc
      x = ∑ i, a i • b i := (b.sum_repr' x).symm
      _ = a 0 • b 0 := by
        apply Finset.sum_eq_single 0
        · intro i _ hi
          rw [hother i hi, zero_smul]
        · simp
  have ha0 : a 0 ≠ 0 := by
    intro hz
    have hzero : x = 0 := by simpa only [hz, zero_smul] using hxrepr
    rw [hzero, norm_zero] at hx
    exact zero_ne_one hx
  have hmem : (0 : Fin (n + 1)) ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hr⟩
  have hproj : G 0 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hG j)).mp hGz 0 hmem
  change ⟪u 0, x⟫_ℝ ^ 2 = 0 at hproj
  have hu : ⟪u 0, x⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by simpa only [pow_two] using hproj)).elim id id
  calc
    ⟪b 0, u 0⟫_ℝ = ⟪u 0, b 0⟫_ℝ := real_inner_comm _ _
    _ = 0 := by
      rw [hxrepr, real_inner_smul_right] at hu
      exact (mul_eq_zero.mp hu).resolve_left ha0

end OMA.Mo233089Proof

open OMA.Mo233089Proof

theorem OMA.solution : type_of% @OMA.S_mo_233089.main := by
  intro m _ hgrowth
  obtain ⟨c, hc, hgrowth⟩ := hgrowth
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgrowth
  filter_upwards [eventually_ge_atTop N] with n hn
  intro b d hd ν hprob horth hinv
  letI : IsProbabilityMeasure ν := hprob
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.zero_lt_succ n
  have hr : 0 < m (n + 1) := by
    have hh := (mul_pos hc hpos).trans_le (hN (n + 1) (hn.trans (Nat.le_succ n)))
    exact_mod_cast hh
  refine measure_mono_null ?_ (zeroAt_null b ν horth hinv)
  intro u hu
  exact energy_eq_implies_zeroAt b d hd u hr hu
