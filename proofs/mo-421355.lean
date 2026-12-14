import OMAStatements.S_mo_421355

open OMA.S_mo_421355

namespace OMA.P_mo_421355

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

section MeasureAtoms

def IsMeasureAtom {X : Type*} [MeasurableSpace X] (μ : Measure X) (E : Set X) : Prop :=
  MeasurableSet E ∧ μ E ≠ 0 ∧ ∀ F, MeasurableSet F → F ⊆ E → μ F = 0 ∨ μ (E \ F) = 0

def Atomless {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ E, ¬ IsMeasureAtom μ E

open Classical in
private noncomputable def greedyStep {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Set X → Prop) (t : ℝ≥0∞) (U : Set X) : Set X :=
  let S : Set ℝ≥0∞ := {r | ∃ E, Q E ∧ E ⊆ Uᶜ ∧ μ U + μ E ≤ t ∧ r = μ E}
  let s := sSup S
  if h : ∃ E, Q E ∧ E ⊆ Uᶜ ∧ μ U + μ E ≤ t ∧ s / 2 < μ E then
    Classical.choose h
  else
    ∅

private lemma greedyStep_spec {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : Set X → Prop) (t : ℝ≥0∞) (U : Set X) :
    let F := greedyStep μ Q t U
    (F = ∅ ∨ Q F) ∧ F ⊆ Uᶜ ∧
      (μ U ≤ t → μ U + μ F ≤ t) ∧
      (∀ E, Q E → E ⊆ Uᶜ → μ U + μ E ≤ t → μ E ≠ 0 → μ E / 2 < μ F) := by
  classical
  dsimp only [greedyStep]
  set S : Set ℝ≥0∞ := {r | ∃ E, Q E ∧ E ⊆ Uᶜ ∧ μ U + μ E ≤ t ∧ r = μ E}
  set s := sSup S
  by_cases h : ∃ E, Q E ∧ E ⊆ Uᶜ ∧ μ U + μ E ≤ t ∧ s / 2 < μ E
  · rw [dif_pos h]
    obtain ⟨hQ, hsub, hle, hgt⟩ := Classical.choose_spec h
    refine ⟨Or.inr hQ, hsub, fun _ => hle, fun E hQE hEsub hEle _ => ?_⟩
    have hmem : μ E ∈ S := ⟨E, hQE, hEsub, hEle, rfl⟩
    have hle_s : μ E ≤ s := le_sSup hmem
    exact lt_of_le_of_lt (ENNReal.div_le_div_right hle_s 2) hgt
  · rw [dif_neg h]
    refine ⟨Or.inl rfl, empty_subset _, fun hUt => by simpa using hUt, fun E hQE hEsub hEle hE0 => ?_⟩
    exfalso
    apply h
    have hmem : μ E ∈ S := ⟨E, hQE, hEsub, hEle, rfl⟩
    have hs_pos : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hE0) (le_sSup hmem))
    have hs_top : s ≠ ⊤ := by
      have hbd : s ≤ μ univ := sSup_le fun r hr => by
        rcases hr with ⟨E', _, _, _, rfl⟩
        exact measure_mono (subset_univ E')
      exact ne_top_of_le_ne_top (measure_ne_top μ univ) hbd
    have hhalf : s / 2 < s := ENNReal.half_lt_self hs_pos hs_top
    obtain ⟨r, ⟨E', hQE', hE'sub, hE'le, rfl⟩, hr⟩ := lt_sSup_iff.mp hhalf
    exact ⟨E', hQE', hE'sub, hE'le, hr⟩

private noncomputable def greedyUnion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Set X → Prop) (t : ℝ≥0∞) : ℕ → Set X
  | 0 => ∅
  | n + 1 => greedyUnion μ Q t n ∪ greedyStep μ Q t (greedyUnion μ Q t n)

lemma greedy_exhaustion {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : Set X → Prop) (hQm : ∀ E, Q E → MeasurableSet E) (t : ℝ≥0∞) :
    ∃ F : ℕ → Set X,
      (∀ n, F n = ∅ ∨ Q (F n)) ∧
      Pairwise (Disjoint on F) ∧
      μ (⋃ n, F n) ≤ t ∧
      ∀ E, Q E → E ⊆ (⋃ n, F n)ᶜ → μ E = 0 ∨ t < μ (⋃ n, F n) + μ E := by
  let U := greedyUnion μ Q t
  let F : ℕ → Set X := fun n => greedyStep μ Q t (U n)
  have hF_prop : ∀ n, (F n = ∅ ∨ Q (F n)) ∧ F n ⊆ (U n)ᶜ := fun n => by
    have h := greedyStep_spec μ Q t (U n)
    exact ⟨h.1, h.2.1⟩
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n => by
    rcases (hF_prop n).1 with h0 | hQ
    · rw [h0]; exact MeasurableSet.empty
    · exact hQm _ hQ
  have hU_meas : ∀ n, MeasurableSet (U n) := by
    intro n
    induction n with
    | zero => exact MeasurableSet.empty
    | succ n ih => exact ih.union (hF_meas n)
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun n => subset_union_left
  have hF_sub_U : ∀ i n, i < n → F i ⊆ U n := by
    intro i n hin
    exact subset_trans subset_union_right (hU_mono hin)
  have hF_disj_U : ∀ n, Disjoint (U n) (F n) := fun n =>
    Set.disjoint_left.mpr fun x hxU hxF => (hF_prop n).2 hxF hxU
  have hF_disj : Pairwise (Disjoint on F) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_of_subset_left (hF_sub_U i j hlt) (hF_disj_U j)
    · exact disjoint_of_subset_right (hF_sub_U j i hgt) (hF_disj_U i).symm
  have hU_le : ∀ n, μ (U n) ≤ t := by
    intro n
    induction n with
    | zero => simp [U, greedyUnion]
    | succ n ih =>
      have hdisj : Disjoint (U n) (F n) := hF_disj_U n
      change μ (U n ∪ F n) ≤ t
      rw [measure_union hdisj (hF_meas n)]
      exact (greedyStep_spec μ Q t (U n)).2.2.1 ih
  have hUnion_eq : (⋃ n, F n) = ⋃ n, U n := by
    apply Subset.antisymm
    · refine iUnion_subset fun n => subset_trans ?_ (subset_iUnion U (n + 1))
      exact subset_union_right
    · refine iUnion_subset fun n => ?_
      induction n with
      | zero => exact empty_subset _
      | succ n ih =>
        exact union_subset ih (subset_iUnion F n)
  have hUnion_le : μ (⋃ n, F n) ≤ t := by
    rw [hUnion_eq, hU_mono.measure_iUnion]
    exact iSup_le hU_le
  refine ⟨F, fun n => (hF_prop n).1, hF_disj, hUnion_le, ?_⟩
  intro E hQE hEsub
  by_contra hcon
  push Not at hcon
  obtain ⟨hE0, hEle⟩ := hcon
  have hF_gt : ∀ n, μ E / 2 < μ (F n) := by
    intro n
    have hE_sub_Un : E ⊆ (U n)ᶜ := by
      refine subset_trans hEsub (compl_subset_compl.mpr ?_)
      rw [hUnion_eq]
      exact subset_iUnion U n
    have hle_n : μ (U n) + μ E ≤ t := by
      refine le_trans (add_le_add ?_ le_rfl) hEle
      rw [hUnion_eq]
      exact measure_mono (subset_iUnion U n)
    exact (greedyStep_spec μ Q t (U n)).2.2.2 E hQE hE_sub_Un hle_n hE0
  have hsum_le : ∀ N : ℕ, (N : ℝ≥0∞) * (μ E / 2) ≤ μ univ := by
    intro N
    calc (N : ℝ≥0∞) * (μ E / 2)
        = ∑ _i ∈ Finset.range N, (μ E / 2) := by simp
      _ ≤ ∑ i ∈ Finset.range N, μ (F i) := Finset.sum_le_sum fun i _ => le_of_lt (hF_gt i)
      _ = μ (⋃ i ∈ Finset.range N, F i) := by
          rw [measure_biUnion_finset (fun i _ j _ hij => hF_disj hij) (fun i _ => hF_meas i)]
      _ ≤ μ univ := measure_mono (subset_univ _)
  have hpos : (0 : ℝ) < (μ E / 2).toReal := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact ENNReal.div_ne_zero.mpr ⟨hE0, ENNReal.ofNat_ne_top⟩
    · exact ENNReal.div_ne_top (measure_ne_top μ E) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal / (μ E / 2).toReal)
  have h1 : (N : ℝ) * (μ E / 2).toReal ≤ (μ univ).toReal := by
    have h2 := ENNReal.toReal_mono (measure_ne_top μ univ) (hsum_le N)
    simpa [ENNReal.toReal_mul] using h2
  have h3 : (μ univ).toReal < (N : ℝ) * (μ E / 2).toReal := (div_lt_iff₀ hpos).mp hN
  linarith

lemma atomless_restrict_of_no_atoms {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : Set X} (hNm : MeasurableSet N)
    (hno : ∀ E, IsMeasureAtom μ E → E ⊆ N → False) :
    Atomless (μ.restrict N) := by
  intro E ⟨hEm, hE0, hEatom⟩
  have hENm : MeasurableSet (E ∩ N) := hEm.inter hNm
  have hEN0 : μ (E ∩ N) ≠ 0 := by
    rwa [Measure.restrict_apply hEm] at hE0
  apply hno (E ∩ N) ⟨hENm, hEN0, ?_⟩ inter_subset_right
  intro F hFm hFsub
  have hFsubE : F ⊆ E := subset_trans hFsub inter_subset_left
  rcases hEatom F hFm hFsubE with h1 | h2
  · left
    rw [Measure.restrict_apply hFm, inter_eq_left.mpr (subset_trans hFsub inter_subset_right)] at h1
    exact h1
  · right
    rw [Measure.restrict_apply (hEm.diff hFm)] at h2
    have heq : (E \ F) ∩ N = (E ∩ N) \ F := by ext x; simp; tauto
    rwa [heq] at h2

lemma atomless_halving {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : Atomless μ) {E : Set X} (hEm : MeasurableSet E) (hE0 : μ E ≠ 0) :
    ∃ F, MeasurableSet F ∧ F ⊆ E ∧ μ F ≠ 0 ∧ μ F ≤ μ E / 2 := by
  have hnot := hμ E
  unfold IsMeasureAtom at hnot
  push Not at hnot
  obtain ⟨F, hFm, hFsub, hF0, hEF0⟩ := hnot hEm hE0
  by_cases hle : μ F ≤ μ E / 2
  · exact ⟨F, hFm, hFsub, hF0, hle⟩
  · refine ⟨E \ F, hEm.diff hFm, sdiff_subset, hEF0, ?_⟩
    push Not at hle
    have hadd : μ F + μ (E \ F) = μ E := by
      rw [← measure_union disjoint_sdiff_self_right (hEm.diff hFm), union_sdiff_cancel hFsub]
    by_contra hgt
    push Not at hgt
    have hsum : μ E / 2 + μ E / 2 < μ F + μ (E \ F) := ENNReal.add_lt_add hle hgt
    rw [ENNReal.add_halves, hadd] at hsum
    exact lt_irrefl _ hsum

lemma atomless_exists_small {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : Atomless μ) {E : Set X} (hEm : MeasurableSet E) (hE0 : μ E ≠ 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F, MeasurableSet F ∧ F ⊆ E ∧ μ F ≠ 0 ∧ μ F ≤ ε := by
  have hstep : ∀ n : ℕ, ∃ F, MeasurableSet F ∧ F ⊆ E ∧ μ F ≠ 0 ∧ μ F ≤ μ E / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨E, hEm, Subset.rfl, hE0, by simp⟩
    | succ n ih =>
      obtain ⟨F, hFm, hFsub, hF0, hFle⟩ := ih
      obtain ⟨G, hGm, hGsub, hG0, hGle⟩ := atomless_halving hμ hFm hF0
      refine ⟨G, hGm, subset_trans hGsub hFsub, hG0, ?_⟩
      calc μ G ≤ μ F / 2 := hGle
        _ ≤ (μ E / 2 ^ n) / 2 := ENNReal.div_le_div_right hFle 2
        _ = μ E / 2 ^ (n + 1) := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ← mul_assoc, pow_succ, ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top)
            (Or.inr (by norm_num))]; ring
  by_cases hεtop : ε = ⊤
  · subst hεtop; exact ⟨E, hEm, Subset.rfl, hE0, le_top⟩
  have hεpos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε hεtop
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ E).toReal / ε.toReal)
  obtain ⟨F, hFm, hFsub, hF0, hFle⟩ := hstep n
  refine ⟨F, hFm, hFsub, hF0, le_trans hFle ?_⟩
  rw [← ENNReal.ofReal_toReal hεtop]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast le_of_lt this
  have hle_real : (μ E).toReal / (2 : ℝ) ^ n ≤ ε.toReal := by
    rw [div_le_iff₀ h2n_pos]
    have hlt : (μ E).toReal < (n : ℝ) * ε.toReal := (div_lt_iff₀ hεpos).mp hn
    nlinarith
  have hdiv_eq : μ E / 2 ^ n = ENNReal.ofReal ((μ E).toReal / (2 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_div_of_pos h2n_pos, ENNReal.ofReal_toReal (measure_ne_top μ E)]
    simp [ENNReal.ofReal_pow]
  rw [hdiv_eq]
  exact ENNReal.ofReal_le_ofReal hle_real

lemma sierpinski {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : Atomless μ) {t : ℝ≥0∞} (ht : t ≤ μ univ) :
    ∃ E, MeasurableSet E ∧ μ E = t := by
  obtain ⟨F, hF, hdisj, hle, hmax⟩ :=
    greedy_exhaustion μ MeasurableSet (fun _ h => h) t
  have hFm : ∀ n, MeasurableSet (F n) := fun n => by
    rcases hF n with h0 | hm
    · rw [h0]; exact MeasurableSet.empty
    · exact hm
  set U := ⋃ n, F n
  have hUm : MeasurableSet U := MeasurableSet.iUnion hFm
  refine ⟨U, hUm, le_antisymm hle ?_⟩
  by_contra hlt
  push Not at hlt
  have hUtop : μ U ≠ ⊤ := measure_ne_top μ U
  have hdiff_ne : t - μ U ≠ 0 := tsub_pos_of_lt hlt |>.ne'
  have hUc_ne : μ Uᶜ ≠ 0 := by
    intro h0
    have huniv : μ univ = μ U := by
      have := measure_add_measure_compl hUm (μ := μ)
      rw [h0, add_zero] at this
      exact this.symm
    rw [← huniv] at hlt
    exact not_lt_of_ge ht hlt
  obtain ⟨E, hEm, hEsub, hE0, hEle⟩ := atomless_exists_small hμ hUm.compl hUc_ne hdiff_ne
  rcases hmax E hEm hEsub with h0 | hgt
  · exact hE0 h0
  · have hsum : μ U + μ E ≤ t := by
      calc μ U + μ E ≤ μ U + (t - μ U) := add_le_add le_rfl hEle
        _ = t := add_tsub_cancel_of_le (le_of_lt hlt)
    exact not_lt_of_ge hsum hgt

lemma atomless_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : Atomless μ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Atomless (μ.withDensity f) := by
  intro E ⟨hEm, hE0, hEatom⟩
  set E' := E ∩ {x | f x ≠ 0}
  have hE'm : MeasurableSet E' := hEm.inter (hf (measurableSet_singleton 0).compl)
  have hne0 : MeasurableSet {a : X | ¬ f a = 0} := hf (measurableSet_singleton 0).compl
  have hE'pos : μ E' ≠ 0 := by
    intro h0
    apply hE0
    rw [withDensity_apply _ hEm]
    have hae : ∀ᵐ x ∂(μ.restrict E), f x = 0 := by
      rw [ae_iff, Measure.restrict_apply hne0]
      have heq : {x | ¬ f x = 0} ∩ E = E' := by ext x; simp [E', and_comm]
      rw [heq]; exact h0
    exact lintegral_eq_zero_iff hf |>.mpr hae
  have hnot := hμ E'
  unfold IsMeasureAtom at hnot
  push Not at hnot
  obtain ⟨F, hFm, hFsub, hF0, hE'F0⟩ := hnot hE'm hE'pos
  have hnonzero : ∀ S, MeasurableSet S → S ⊆ E' → μ S ≠ 0 → (μ.withDensity f) S ≠ 0 := by
    intro S hSm hSsub hS0 hzero
    rw [withDensity_apply _ hSm, lintegral_eq_zero_iff hf] at hzero
    have hzero_ae : ∀ᵐ x ∂(μ.restrict S), f x = 0 := hzero
    have hzero' : μ {x ∈ S | f x ≠ 0} = 0 := by
      rw [ae_iff, Measure.restrict_apply hne0] at hzero_ae
      have heq : {x | ¬ f x = 0} ∩ S = {x ∈ S | f x ≠ 0} := by ext x; simp [and_comm]
      rwa [heq] at hzero_ae
    have heqS : {x ∈ S | f x ≠ 0} = S := by
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx; exact (hSsub hx).2
    rw [heqS] at hzero'
    exact hS0 hzero'
  rcases hEatom F hFm (subset_trans hFsub inter_subset_left) with h1 | h2
  · exact hnonzero F hFm hFsub hF0 h1
  · have hsub : E' \ F ⊆ E \ F := sdiff_subset_sdiff_left inter_subset_left
    have hzero : (μ.withDensity f) (E' \ F) = 0 := le_antisymm (h2 ▸ measure_mono hsub) zero_le
    exact hnonzero (E' \ F) (hE'm.diff hFm) sdiff_subset hE'F0 hzero

end MeasureAtoms

section AeConstOnAtom

lemma ae_const_real_of_isMeasureAtom {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsFiniteMeasure P] {E : Set X} (hE : IsMeasureAtom P E) {g : X → ℝ} (hg : Measurable g) :
    ∃ c : ℝ, ∀ᵐ x ∂(P.restrict E), g x = c := by
  set S : Set ℝ := {t | P (E ∩ g ⁻¹' Iic t) = 0}
  have hmeas : ∀ t : ℝ, MeasurableSet (E ∩ g ⁻¹' Iic t) := fun t => hE.1.inter (hg measurableSet_Iic)
  have hS_ne : S.Nonempty := by
    have hanti : Antitone (fun n : ℕ => E ∩ g ⁻¹' Iic (-(n : ℝ))) := by
      intro m n hmn
      exact inter_subset_inter_right E (preimage_mono (Iic_subset_Iic.mpr (by linarith [Nat.cast_le (α := ℝ).mpr hmn])))
    have hinter : (⋂ n : ℕ, E ∩ g ⁻¹' Iic (-(n : ℝ))) = ∅ := by
      ext x; simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-g x)
      have := (hx n).2
      linarith
    have htend : Tendsto (fun n : ℕ => P (E ∩ g ⁻¹' Iic (-(n : ℝ)))) atTop (𝓝 (P (⋂ n : ℕ, E ∩ g ⁻¹' Iic (-(n : ℝ))))) :=
      tendsto_measure_iInter_atTop (fun n => (hmeas _).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
    rw [hinter, measure_empty] at htend
    have hpos : 0 < P E := pos_iff_ne_zero.mpr hE.2.1
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    refine ⟨-(n : ℝ), ?_⟩
    rcases hE.2.2 (E ∩ g ⁻¹' Iic (-(n : ℝ))) (hmeas _) inter_subset_left with h0 | hcompl
    · exact h0
    · exfalso
      have hsub : P (E ∩ g ⁻¹' Iic (-(n : ℝ))) + P (E \ (E ∩ g ⁻¹' Iic (-(n : ℝ)))) = P E := by
        rw [← measure_union disjoint_sdiff_self_right (hE.1.diff (hmeas _)),
          union_sdiff_cancel inter_subset_left]
      rw [hcompl, add_zero] at hsub
      exact (ne_of_lt hn) hsub
  have hS_bdd : BddAbove S := by
    have hmono : Monotone (fun n : ℕ => E ∩ g ⁻¹' Iic (n : ℝ)) := by
      intro m n hmn
      exact inter_subset_inter_right E (preimage_mono (Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)))
    have hunion : (⋃ n : ℕ, E ∩ g ⁻¹' Iic (n : ℝ)) = E := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_ge (g x); exact ⟨n, hx, hn⟩
    have htend : Tendsto (fun n : ℕ => P (E ∩ g ⁻¹' Iic (n : ℝ))) atTop (𝓝 (P (⋃ n : ℕ, E ∩ g ⁻¹' Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop hmono
    rw [hunion] at htend
    have hpos : 0 < P E := pos_iff_ne_zero.mpr hE.2.1
    obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hpos)).exists
    refine ⟨(n : ℝ), fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have hsub : E ∩ g ⁻¹' Iic (n : ℝ) ⊆ E ∩ g ⁻¹' Iic t :=
      inter_subset_inter_right E (preimage_mono (Iic_subset_Iic.mpr (le_of_lt hgt)))
    have hle : P (E ∩ g ⁻¹' Iic (n : ℝ)) ≤ P (E ∩ g ⁻¹' Iic t) := measure_mono hsub
    rw [ht] at hle
    exact not_lt_of_ge hle hn
  set c := sSup S
  refine ⟨c, ?_⟩
  have hlt_zero : ∀ n : ℕ, P (E ∩ g ⁻¹' Iic (c - 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self c hpos)
    have hsub : E ∩ g ⁻¹' Iic (c - 1 / ((n : ℝ) + 1)) ⊆ E ∩ g ⁻¹' Iic t :=
      inter_subset_inter_right E (preimage_mono (Iic_subset_Iic.mpr (le_of_lt hlt)))
    exact le_antisymm (htS ▸ measure_mono hsub) zero_le
  have hgt_zero : ∀ n : ℕ, P (E ∩ g ⁻¹' Ioi (c + 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : c + 1 / ((n : ℝ) + 1) ∉ S := fun hmem =>
      not_lt_of_ge (le_csSup hS_bdd hmem) (lt_add_of_pos_right c hpos)
    rcases hE.2.2 (E ∩ g ⁻¹' Iic (c + 1 / ((n : ℝ) + 1))) (hmeas _) inter_subset_left with h0 | hcompl
    · exact absurd h0 hnot
    · have heq : E \ (E ∩ g ⁻¹' Iic (c + 1 / ((n : ℝ) + 1))) = E ∩ g ⁻¹' Ioi (c + 1 / ((n : ℝ) + 1)) := by
        ext x; simp [not_le]
      rwa [heq] at hcompl
  rw [ae_iff, Measure.restrict_apply' hE.1]
  have hsub : {x | ¬ g x = c} ∩ E ⊆
      (⋃ n : ℕ, E ∩ g ⁻¹' Iic (c - 1 / ((n : ℝ) + 1))) ∪
      (⋃ n : ℕ, E ∩ g ⁻¹' Ioi (c + 1 / ((n : ℝ) + 1))) := by
    intro x ⟨hne, hxE⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine mem_iUnion.mpr ⟨n, hxE, ?_⟩
      simp only [mem_preimage, mem_Iic]
      linarith
    · right
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      refine mem_iUnion.mpr ⟨n, hxE, ?_⟩
      simp only [mem_preimage, mem_Ioi]
      linarith
  refine le_antisymm (le_trans (measure_mono hsub) ?_) zero_le
  refine le_trans (measure_union_le _ _) ?_
  rw [measure_iUnion_null hlt_zero, measure_iUnion_null hgt_zero, add_zero]

lemma ae_const_euclid_of_isMeasureAtom {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsFiniteMeasure P] {d : ℕ} {E : Set X} (hE : IsMeasureAtom P E)
    {f : X → EuclideanSpace ℝ (Fin d)} (hf : AEStronglyMeasurable f P) :
    ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂(P.restrict E), f x = c := by
  let g := hf.mk f
  have hgm : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[P.restrict E] g := ae_restrict_of_ae hf.ae_eq_mk
  have hcoord : ∀ i : Fin d, ∃ c : ℝ, ∀ᵐ x ∂(P.restrict E), g x i = c := fun i =>
    ae_const_real_of_isMeasureAtom hE ((EuclideanSpace.proj i).continuous.measurable.comp hgm)
  choose c hc using hcoord
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm c, ?_⟩
  have hga : ∀ᵐ x ∂(P.restrict E), ∀ i : Fin d, g x i = c i := ae_all_iff.mpr hc
  filter_upwards [hfg, hga] with x hfx hgx
  rw [hfx]
  ext i
  exact hgx i

end AeConstOnAtom

section MeasurableArgmin

variable {d : ℕ}

private def argminK0 (A C : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {a ∈ C | ∀ b ∈ A, inner ℝ a w ≤ inner ℝ b w}

private lemma isCompact_argminK0 {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (w : EuclideanSpace ℝ (Fin d)) : IsCompact (argminK0 A C w) := by
  refine hC.of_isClosed_subset ?_ (fun a ha => ha.1)
  have hclosed : IsClosed {a : EuclideanSpace ℝ (Fin d) | ∀ b ∈ A, inner ℝ a w ≤ inner ℝ b w} := by
    have heq : {a : EuclideanSpace ℝ (Fin d) | ∀ b ∈ A, inner ℝ a w ≤ inner ℝ b w} =
        ⋂ b ∈ A, {a : EuclideanSpace ℝ (Fin d) | inner ℝ a w ≤ inner ℝ b w} := by
      ext a; simp
    rw [heq]
    exact isClosed_biInter fun b _ =>
      isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const
  exact hC.isClosed.inter hclosed

private lemma nonempty_argminK0 {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (w : EuclideanSpace ℝ (Fin d)) :
    (argminK0 A A w).Nonempty := by
  obtain ⟨a, haA, hmin⟩ := hA.exists_isMinOn hAne
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  exact ⟨a, haA, fun b hb => hmin hb⟩

private lemma isClosed_nonempty_argminK0 {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    IsClosed {w : EuclideanSpace ℝ (Fin d) | (argminK0 A C w).Nonempty} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let G : Set (EuclideanSpace ℝ (Fin d) × C) :=
    ⋂ b ∈ A, {p : EuclideanSpace ℝ (Fin d) × C | inner ℝ (p.2 : EuclideanSpace ℝ (Fin d)) p.1 ≤ inner ℝ b p.1}
  have hG : IsClosed G := isClosed_biInter fun b _ =>
    isClosed_le (Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_snd) continuous_fst)
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_fst)
  have heq : {w : EuclideanSpace ℝ (Fin d) | (argminK0 A C w).Nonempty} = Prod.fst '' G := by
    ext w
    simp only [mem_ofPred_eq, Set.Nonempty, argminK0, mem_image, Prod.exists, G, mem_iInter]
    constructor
    · rintro ⟨a, haC, hmin⟩
      exact ⟨w, ⟨a, haC⟩, fun b hb => hmin b hb, rfl⟩
    · rintro ⟨w', ⟨a, haC⟩, hmin, rfl⟩
      exact ⟨a, haC, fun b hb => hmin b hb⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace G hG

private noncomputable def lexK (A : Set (EuclideanSpace ℝ (Fin d))) :
    ℕ → Set (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))
  | 0, C, w => argminK0 A C w
  | k + 1, C, w =>
    if hk : k < d then
      {a ∈ lexK A k C w |
        (a ⟨k, hk⟩ : EReal) = sInf ((fun b : EuclideanSpace ℝ (Fin d) => (b ⟨k, hk⟩ : EReal)) '' lexK A k A w)}
    else
      lexK A k C w

private noncomputable def lexM (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (hk : k < d)
    (C : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) : EReal :=
  sInf ((fun a : EuclideanSpace ℝ (Fin d) => (a ⟨k, hk⟩ : EReal)) '' lexK A k C w)

private lemma lexK_inter (A C S : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : lexK A k (C ∩ S) w = lexK A k C w ∩ S := by
  induction k with
  | zero =>
    ext a; simp [lexK, argminK0]; tauto
  | succ k ih =>
    simp only [lexK]
    split_ifs with hk
    · rw [ih]; ext a; simp; tauto
    · exact ih

private lemma lexK_subset (A C : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : lexK A k C w ⊆ C := by
  induction k with
  | zero => exact fun a ha => ha.1
  | succ k ih =>
    simp only [lexK]
    split_ifs with hk
    · exact fun a ha => ih ha.1
    · exact ih

private lemma lexK_mono_set (A : Set (EuclideanSpace ℝ (Fin d))) {C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : C₁ ⊆ C₂) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    lexK A k C₁ w ⊆ lexK A k C₂ w := by
  have heq : C₁ = C₂ ∩ C₁ := (inter_eq_right.mpr hsub).symm
  rw [heq, lexK_inter]
  exact inter_subset_left

private lemma isCompact_lexK (A : Set (EuclideanSpace ℝ (Fin d))) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsCompact (lexK A k C w) := by
  induction k with
  | zero => exact isCompact_argminK0 hC w
  | succ k ih =>
    simp only [lexK]
    split_ifs with hk
    · refine ih.of_isClosed_subset ?_ (fun a ha => ha.1)
      have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin d) => (a ⟨k, hk⟩ : EReal)) :=
        continuous_coe_real_ereal.comp (EuclideanSpace.proj (⟨k, hk⟩ : Fin d)).continuous
      exact ih.isClosed.inter (isClosed_eq hcont continuous_const)
    · exact ih

private lemma lexM_attained {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k < d) (hne : (lexK A k C w).Nonempty) :
    ∃ a ∈ lexK A k C w, (a ⟨k, hk⟩ : EReal) = lexM A k hk C w := by
  have hcomp := isCompact_lexK A hC w k
  obtain ⟨a, ha, hmin⟩ := hcomp.exists_isMinOn hne (EuclideanSpace.proj (⟨k, hk⟩ : Fin d)).continuous.continuousOn
  refine ⟨a, ha, le_antisymm ?_ ?_⟩
  · refine le_sInf ?_
    rintro _ ⟨b, hb, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmin hb)
  · exact sInf_le ⟨a, ha, rfl⟩

private lemma nonempty_lexK_self {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (lexK A k A w).Nonempty := by
  induction k with
  | zero => exact nonempty_argminK0 hA hAne w
  | succ k ih =>
    simp only [lexK]
    split_ifs with hk
    · obtain ⟨a, ha, hmin⟩ := lexM_attained hA w k hk ih
      exact ⟨a, ha, hmin⟩
    · exact ih

private lemma lexM_le_iff {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k < d) {t : EReal} (ht : t ≠ ⊤) :
    lexM A k hk C w ≤ t ↔ ∃ a ∈ lexK A k C w, (a ⟨k, hk⟩ : EReal) ≤ t := by
  constructor
  · intro hle
    by_cases hne : (lexK A k C w).Nonempty
    · obtain ⟨a, ha, haeq⟩ := lexM_attained hC w k hk hne
      exact ⟨a, ha, haeq.symm ▸ hle⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [lexM, hne] at hle
      exact absurd hle ht
  · rintro ⟨a, ha, hat⟩
    exact le_trans (sInf_le ⟨a, ha, rfl⟩) hat

private lemma lexM_ne_bot {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C)
    (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k < d) :
    lexM A k hk C w ≠ ⊥ := by
  by_cases hne : (lexK A k C w).Nonempty
  · obtain ⟨a, _, haeq⟩ := lexM_attained hC w k hk hne
    rw [← haeq]
    exact EReal.coe_ne_bot _
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [lexM, hne]

private lemma lexM_self_ne_top {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) (w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k < d) :
    lexM A k hk A w ≠ ⊤ := by
  obtain ⟨a, _, haeq⟩ := lexM_attained hA w k hk (nonempty_lexK_self hA hAne w k)
  rw [← haeq]
  exact EReal.coe_ne_top _

private lemma measurable_lexM {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∀ (k : ℕ) (hk : k < d) (C : Set (EuclideanSpace ℝ (Fin d))),
      IsCompact C → C ⊆ A → Measurable (lexM A k hk C) := by
  intro k
  induction k with
  | zero =>
    intro hk C hC _
    refine measurable_of_Iic fun r => ?_
    induction r using EReal.rec with
    | bot =>
      have hempty : lexM A 0 hk C ⁻¹' Iic ⊥ = ∅ := by
        ext w; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        intro hle
        exact lexM_ne_bot hC w 0 hk (le_bot_iff.mp hle)
      rw [hempty]; exact MeasurableSet.empty
    | top =>
      have huniv : lexM A 0 hk C ⁻¹' Iic ⊤ = univ := by ext w; simp
      rw [huniv]; exact MeasurableSet.univ
    | coe t =>
      set C' := C ∩ {a : EuclideanSpace ℝ (Fin d) | a ⟨0, hk⟩ ≤ t}
      have hC' : IsCompact C' := hC.inter_right (isClosed_le (EuclideanSpace.proj (⟨0, hk⟩ : Fin d)).continuous continuous_const)
      have heq : lexM A 0 hk C ⁻¹' Iic (t : EReal) = {w | (argminK0 A C' w).Nonempty} := by
        ext w
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        rw [lexM_le_iff hC w 0 hk (EReal.coe_ne_top t)]
        simp only [Set.Nonempty, lexK, argminK0, C', mem_inter_iff, mem_ofPred_eq, EReal.coe_le_coe_iff]
        tauto
      rw [heq]
      exact (isClosed_nonempty_argminK0 hC').measurableSet
  | succ k ih =>
    intro hk1 C hC hCA
    have hk : k < d := Nat.lt_of_succ_lt hk1
    refine measurable_of_Iic fun r => ?_
    induction r using EReal.rec with
    | bot =>
      have hempty : lexM A (k + 1) hk1 C ⁻¹' Iic ⊥ = ∅ := by
        ext w; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        intro hle
        exact lexM_ne_bot hC w (k + 1) hk1 (le_bot_iff.mp hle)
      rw [hempty]; exact MeasurableSet.empty
    | top =>
      have huniv : lexM A (k + 1) hk1 C ⁻¹' Iic ⊤ = univ := by ext w; simp
      rw [huniv]; exact MeasurableSet.univ
    | coe t =>
      set C' := C ∩ {a : EuclideanSpace ℝ (Fin d) | a ⟨k + 1, hk1⟩ ≤ t}
      have hC' : IsCompact C' := hC.inter_right (isClosed_le (EuclideanSpace.proj (⟨k + 1, hk1⟩ : Fin d)).continuous continuous_const)
      have hC'A : C' ⊆ A := subset_trans inter_subset_left hCA
      have heq : lexM A (k + 1) hk1 C ⁻¹' Iic (t : EReal) =
          {w | lexM A k hk C' w ≤ lexM A k hk A w} := by
        ext w
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        rw [lexM_le_iff hC w (k + 1) hk1 (EReal.coe_ne_top t)]
        rw [lexM_le_iff hC' w k hk (lexM_self_ne_top hA hAne w k hk)]
        rw [lexK_inter]
        simp only [lexK, dif_pos hk, mem_inter_iff, mem_ofPred_eq, EReal.coe_le_coe_iff]
        constructor
        · rintro ⟨a, ⟨haK, haeq⟩, hat⟩
          exact ⟨a, ⟨haK, hat⟩, le_of_eq haeq⟩
        · rintro ⟨a, ⟨haK, hat⟩, hale⟩
          have hge : lexM A k hk A w ≤ (a ⟨k, hk⟩ : EReal) :=
            sInf_le ⟨a, lexK_mono_set A hCA w k haK, rfl⟩
          exact ⟨a, ⟨haK, le_antisymm hale hge⟩, hat⟩
      rw [heq]
      exact measurableSet_le (ih hk C' hC' hC'A) (ih hk A hA Subset.rfl)

lemma exists_measurable_argmin (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable φ ∧ (∀ w, φ w ∈ A) ∧ ∀ w, ∀ a ∈ A, inner ℝ (φ w) w ≤ inner ℝ a w := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (lexM A i.1 i.2 A w).toReal)
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_lexM hA hAne i.1 i.2 A hA Subset.rfl).ereal_toReal)
  have hmem_K : ∀ w, φ w ∈ lexK A 0 A w := by
    intro w
    obtain ⟨a, ha⟩ := nonempty_lexK_self hA hAne w d
    have hcoord : ∀ k, k ≤ d → ∀ a ∈ lexK A k A w,
        ∀ (i : Fin d), i.1 < k → (a i : EReal) = lexM A i.1 i.2 A w := by
      intro k
      induction k with
      | zero => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
        intro hk1 a ha i hi
        have hk : k < d := Nat.lt_of_succ_le hk1
        simp only [lexK, dif_pos hk, mem_ofPred_eq] at ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact ih (Nat.le_of_succ_le hk1) a ha.1 i hlt
        · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
          subst hi_eq
          exact ha.2
    have hsub0 : ∀ k, lexK A k A w ⊆ lexK A 0 A w := by
      intro k
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        simp only [lexK]
        split_ifs
        · exact fun x hx => ih hx.1
        · exact ih
    have heq_a : φ w = a := by
      ext i
      change (lexM A i.1 i.2 A w).toReal = a i
      have h1 := hcoord d le_rfl a ha i i.2
      rw [← h1, EReal.toReal_coe]
    rw [heq_a]
    exact hsub0 d ha
  refine ⟨φ, hφ_meas, fun w => (hmem_K w).1, fun w b hb => (hmem_K w).2 b hb⟩

end MeasurableArgmin

section MainProof

lemma integrable_inner_of_bounded {X : Type*} [MeasurableSpace X] {P : Measure X} {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A)
    {v : X → EuclideanSpace ℝ (Fin d)} (hv : Integrable v P)
    {f : X → EuclideanSpace ℝ (Fin d)} (hfA : ∀ x, f x ∈ A) (hfm : AEStronglyMeasurable f P) :
    Integrable (fun x => inner ℝ (f x) (v x)) P := by
  obtain ⟨M, hM⟩ := hA.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine Integrable.mono' (hv.norm.const_mul (max M 0)) (hfm.inner hv.aestronglyMeasurable) ?_
  filter_upwards with x
  have hfx : ‖f x‖ ≤ max M 0 := by
    have h1 := mem_closedBall_zero_iff.mp (hM (hfA x))
    exact le_trans h1 (le_max_left _ _)
  calc ‖inner ℝ (f x) (v x)‖ ≤ ‖f x‖ * ‖v x‖ := norm_inner_le_norm (f x) (v x)
    _ ≤ max M 0 * ‖v x‖ := mul_le_mul_of_nonneg_right hfx (norm_nonneg _)

theorem main_proof :
    ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
      (P : Measure X) [IsProbabilityMeasure P] (d : ℕ)
      (A : Set (EuclideanSpace ℝ (Fin d))), IsCompact A →
      ∀ v : X → EuclideanSpace ℝ (Fin d), Integrable v P →
        IsCompact {r : ℝ | ∃ f : X → EuclideanSpace ℝ (Fin d),
          (∀ x, f x ∈ A) ∧ AEStronglyMeasurable f P ∧
          r = ∫ x, inner ℝ (f x) (v x) ∂P} := by
  intro X _ _ _ P _ d A hA v hv
  classical
  by_cases hAne : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hAne
    have hXne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 : P univ = 0 := by
        rw [eq_empty_of_isEmpty (univ : Set X), measure_empty]
      exact one_ne_zero (measure_univ (μ := P) ▸ h1)
    have hempty : {r : ℝ | ∃ f : X → EuclideanSpace ℝ (Fin d),
        (∀ x, f x ∈ A) ∧ AEStronglyMeasurable f P ∧
        r = ∫ x, inner ℝ (f x) (v x) ∂P} = ∅ := by
      ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨f, hfA, _⟩
      obtain ⟨x0⟩ := hXne
      have := hfA x0
      rw [hAne] at this
      exact this
    rw [hempty]
    exact isCompact_empty
  -- Step 1: Decompose P into countable disjoint atoms F n and atomless remainder N
  obtain ⟨F, hF, hF_disj, _, hF_max⟩ :=
    greedy_exhaustion P (IsMeasureAtom P) (fun _ h => h.1) ⊤
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n => by
    rcases hF n with h0 | ha
    · rw [h0]; exact MeasurableSet.empty
    · exact ha.1
  set U := ⋃ n, F n
  have hUm : MeasurableSet U := MeasurableSet.iUnion hF_meas
  set N := Uᶜ
  have hNm : MeasurableSet N := hUm.compl
  have hN_atomless : Atomless (P.restrict N) :=
    atomless_restrict_of_no_atoms P hNm fun E hE hEN => by
      rcases hF_max E hE hEN with h0 | htop
      · exact hE.2.1 h0
      · exact not_top_lt htop
  -- Step 2: Atomic part values v_n and continuous map Φ : (ℕ → A) → ℝ
  have hv_atom : ∀ n, ∃ vn : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂(P.restrict (F n)), v x = vn := by
    intro n
    rcases hF n with h0 | ha
    · refine ⟨0, ?_⟩
      rw [h0, Measure.restrict_empty]
      simp
    · exact ae_const_euclid_of_isMeasureAtom ha hv.aestronglyMeasurable
  choose vn hvn using hv_atom
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let Φ : (ℕ → A) → ℝ := fun c => ∑' n, P.real (F n) * inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n)
  have hΦ_cont : Continuous Φ := by
    obtain ⟨M, hM⟩ := hA.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let M' := max M 0
    have hM'0 : 0 ≤ M' := le_max_right _ _
    have hu_sum : Summable (fun n => M' * (P.real (F n) * ‖vn n‖)) := by
      have hhas : HasSum (fun n => ∫ x in F n, ‖v x‖ ∂P) (∫ x in U, ‖v x‖ ∂P) :=
        hasSum_integral_iUnion hF_meas hF_disj hv.norm.integrableOn
      have heq : (fun n => ∫ x in F n, ‖v x‖ ∂P) = fun n => P.real (F n) * ‖vn n‖ := by
        ext n
        calc ∫ x in F n, ‖v x‖ ∂P = ∫ _x in F n, ‖vn n‖ ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hvn n] with x hx; rw [hx]
          _ = P.real (F n) * ‖vn n‖ := by simp [Measure.real]
      rw [heq] at hhas
      exact hhas.summable.mul_left M'
    refine continuous_tsum (fun n => ?_) hu_sum (fun n c => ?_)
    · exact continuous_const.mul ((continuous_subtype_val.comp (continuous_apply n)).inner continuous_const)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ P.real (F n) from ENNReal.toReal_nonneg)]
      have hcn : ‖(c n : EuclideanSpace ℝ (Fin d))‖ ≤ M' :=
        le_trans (mem_closedBall_zero_iff.mp (hM (c n).2)) (le_max_left _ _)
      have h1 : |inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n)| ≤ M' * ‖vn n‖ :=
        le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))
      calc P.real (F n) * |inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n)|
          ≤ P.real (F n) * (M' * ‖vn n‖) := mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        _ = M' * (P.real (F n) * ‖vn n‖) := by ring
  have hSU_comp : IsCompact (range Φ) := isCompact_range hΦ_cont
  -- Step 3: Atomless part [m, M] via measurable argmin/argmax and Sierpinski
  obtain ⟨φ_min, hφ_min_m, hφ_min_A, hφ_min_le⟩ := exists_measurable_argmin d A hA hAne
  let φ_max : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w => φ_min (-w)
  have hφ_max_m : Measurable φ_max := hφ_min_m.comp measurable_neg
  have hφ_max_A : ∀ w, φ_max w ∈ A := fun w => hφ_min_A (-w)
  have hφ_max_ge : ∀ w, ∀ a ∈ A, inner ℝ a w ≤ inner ℝ (φ_max w) w := by
    intro w a ha
    have h := hφ_min_le (-w) a ha
    simp only [inner_neg_right, neg_le_neg_iff] at h
    exact h
  let v' := hv.aestronglyMeasurable.mk v
  have hv'_m : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv'_ae : v =ᵐ[P] v' := hv.aestronglyMeasurable.ae_eq_mk
  let f_min : X → EuclideanSpace ℝ (Fin d) := φ_min ∘ v'
  let f_max : X → EuclideanSpace ℝ (Fin d) := φ_max ∘ v'
  have hf_min_m : Measurable f_min := hφ_min_m.comp hv'_m
  have hf_max_m : Measurable f_max := hφ_max_m.comp hv'_m
  have hf_min_int : Integrable (fun x => inner ℝ (f_min x) (v x)) P :=
    integrable_inner_of_bounded hA hv (fun x => hφ_min_A (v' x)) hf_min_m.aestronglyMeasurable
  have hf_max_int : Integrable (fun x => inner ℝ (f_max x) (v x)) P :=
    integrable_inner_of_bounded hA hv (fun x => hφ_max_A (v' x)) hf_max_m.aestronglyMeasurable
  set m := ∫ x in N, inner ℝ (f_min x) (v x) ∂P
  set M_val := ∫ x in N, inner ℝ (f_max x) (v x) ∂P
  -- Step 4: Identify the target set with (fun p => p.1 + p.2) '' (range Φ ×ˢ Icc m M_val)
  have htarget_eq :
      {r : ℝ | ∃ f : X → EuclideanSpace ℝ (Fin d),
        (∀ x, f x ∈ A) ∧ AEStronglyMeasurable f P ∧
        r = ∫ x, inner ℝ (f x) (v x) ∂P} =
      (fun p : ℝ × ℝ => p.1 + p.2) '' (range Φ ×ˢ Icc m M_val) := by
    ext r
    constructor
    · rintro ⟨f, hfA, hfm, rfl⟩
      have hf_int : Integrable (fun x => inner ℝ (f x) (v x)) P :=
        integrable_inner_of_bounded hA hv hfA hfm
      have hsplit : ∫ x, inner ℝ (f x) (v x) ∂P =
          (∫ x in U, inner ℝ (f x) (v x) ∂P) + ∫ x in N, inner ℝ (f x) (v x) ∂P :=
        (integral_add_compl hUm hf_int).symm
      -- Atomic integral is in range Φ
      have hcf : ∀ n, ∃ c : A, ∀ᵐ x ∂(P.restrict (F n)), f x = c := by
        intro n
        rcases hF n with h0 | ha
        · obtain ⟨a0, ha0⟩ := hAne
          refine ⟨⟨a0, ha0⟩, ?_⟩
          rw [h0, Measure.restrict_empty]
          simp
        · obtain ⟨c, hc⟩ := ae_const_euclid_of_isMeasureAtom ha hfm
          have hcA : c ∈ A := by
            by_contra hnot
            have h0 : P (F n) = 0 := by
              rw [ae_iff, Measure.restrict_apply' ha.1] at hc
              have hsub : F n ⊆ {x | ¬ f x = c} ∩ F n := fun x hx =>
                ⟨fun h => hnot (h ▸ hfA x), hx⟩
              exact le_antisymm (hc ▸ measure_mono hsub) zero_le
            exact ha.2.1 h0
          exact ⟨⟨c, hcA⟩, hc⟩
      choose c hc using hcf
      have hU_eq : ∫ x in U, inner ℝ (f x) (v x) ∂P = Φ c := by
        rw [integral_iUnion hF_meas hF_disj hf_int.integrableOn]
        congr 1; ext n
        calc ∫ x in F n, inner ℝ (f x) (v x) ∂P
            = ∫ _x in F n, inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n) ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [hc n, hvn n] with x hfx hvx
              rw [hfx, hvx]
          _ = P.real (F n) * inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n) := by
              simp [Measure.real]
      -- Atomless integral is in Icc m M_val
      have hN_mem : ∫ x in N, inner ℝ (f x) (v x) ∂P ∈ Icc m M_val := by
        constructor
        · refine integral_mono_ae hf_min_int.integrableOn hf_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hv'_ae] with x hx
          rw [hx]
          exact hφ_min_le (v' x) (f x) (hfA x)
        · refine integral_mono_ae hf_int.integrableOn hf_max_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hv'_ae] with x hx
          rw [hx]
          exact hφ_max_ge (v' x) (f x) (hfA x)
      exact ⟨(Φ c, ∫ x in N, inner ℝ (f x) (v x) ∂P), ⟨⟨c, rfl⟩, hN_mem⟩, by rw [hsplit, hU_eq]⟩
    · rintro ⟨⟨rU, rN⟩, ⟨⟨c, rfl⟩, hrN_lo, hrN_hi⟩, rfl⟩
      -- Construct measurable E ⊆ X using Sierpinski on ν = (P.restrict N).withDensity (ofReal h)
      let h : X → ℝ := fun x => inner ℝ (f_max x) (v' x) - inner ℝ (f_min x) (v' x)
      have hh_m : Measurable h :=
        (hf_max_m.inner hv'_m).sub (hf_min_m.inner hv'_m)
      have hh_nn : ∀ x, 0 ≤ h x := fun x =>
        sub_nonneg.mpr (le_trans (hφ_min_le (v' x) (f_max x) (hφ_max_A (v' x))) le_rfl)
      have hh_ae : h =ᵐ[P.restrict N] fun x => inner ℝ (f_max x) (v x) - inner ℝ (f_min x) (v x) := by
        filter_upwards [ae_restrict_of_ae hv'_ae] with x hx
        simp [h, hx]
      have hh_int : Integrable h (P.restrict N) :=
        (hf_max_int.integrableOn.sub hf_min_int.integrableOn).congr hh_ae.symm
      have hh_int_eq : ∫ x, h x ∂(P.restrict N) = M_val - m := by
        rw [integral_congr_ae hh_ae, integral_sub hf_max_int.integrableOn hf_min_int.integrableOn]
      let ν := (P.restrict N).withDensity (fun x => ENNReal.ofReal (h x))
      have hν_univ : ν univ = ENNReal.ofReal (M_val - m) := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn), hh_int_eq]
      have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
      have hν_atomless : Atomless ν := atomless_withDensity hN_atomless (ENNReal.measurable_ofReal.comp hh_m)
      have ht_le : ENNReal.ofReal (rN - m) ≤ ν univ := by
        rw [hν_univ]
        exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hrN_hi m)
      obtain ⟨E, hEm, hνE⟩ := sierpinski hν_atomless ht_le
      have hE_int : ∫ x in E, h x ∂(P.restrict N) = rN - m := by
        have h1 : ENNReal.ofReal (∫ x in E, h x ∂(P.restrict N)) = ENNReal.ofReal (rN - m) := by
          rw [ofReal_integral_eq_lintegral_ofReal hh_int.integrableOn (ae_of_all _ hh_nn)]
          rw [← withDensity_apply _ hEm]
          exact hνE
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh_nn) (sub_nonneg.mpr hrN_lo)).mp h1
      -- Define f_N on N and f_U on U, then glue
      let f_N : X → EuclideanSpace ℝ (Fin d) := fun x => if x ∈ E then f_max x else f_min x
      have hf_N_m : Measurable f_N := Measurable.ite hEm hf_max_m hf_min_m
      have hf_N_A : ∀ x, f_N x ∈ A := fun x => by
        by_cases hx : x ∈ E
        · rw [show f_N x = f_max x by simp [f_N, hx]]; exact hφ_max_A (v' x)
        · rw [show f_N x = f_min x by simp [f_N, hx]]; exact hφ_min_A (v' x)
      obtain ⟨a0, ha0⟩ := hAne
      let f_U : X → EuclideanSpace ℝ (Fin d) := fun x =>
        if h : ∃ n, x ∈ F n then (c (Classical.choose h) : EuclideanSpace ℝ (Fin d)) else a0
      have hf_U_on : ∀ n, ∀ x ∈ F n, f_U x = (c n : EuclideanSpace ℝ (Fin d)) := by
        intro n x hx
        have hex : ∃ k, x ∈ F k := ⟨n, hx⟩
        simp only [f_U, dif_pos hex]
        have hch : Classical.choose hex = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hF_disj hne) (Classical.choose_spec hex) hx
        rw [hch]
      have hf_U_A : ∀ x, f_U x ∈ A := fun x => by
        by_cases hx : ∃ n, x ∈ F n
        · rw [show f_U x = (c (Classical.choose hx) : EuclideanSpace ℝ (Fin d)) by simp [f_U, hx]]
          exact (c _).2
        · rw [show f_U x = a0 by simp [f_U, hx]]
          exact ha0
      have hf_U_m : Measurable f_U := by
        intro S hS
        have heq : f_U ⁻¹' S =
            (⋃ n : ℕ, if (c n : EuclideanSpace ℝ (Fin d)) ∈ S then F n else ∅) ∪
            (if a0 ∈ S then Uᶜ else ∅) := by
          ext x
          by_cases hxU : x ∈ U
          · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
            simp only [mem_preimage, mem_union, mem_iUnion]
            rw [hf_U_on n x hxn]
            constructor
            · intro hcS
              left; exact ⟨n, by rw [if_pos hcS]; exact hxn⟩
            · rintro (⟨k, hxk⟩ | hcompl)
              · by_cases hck : (c k : EuclideanSpace ℝ (Fin d)) ∈ S
                · rw [if_pos hck] at hxk
                  have hkn : k = n := by
                    by_contra hne
                    exact Set.disjoint_left.mp (hF_disj hne) hxk hxn
                  rwa [← hkn]
                · rw [if_neg hck] at hxk; exact False.elim hxk
              · split_ifs at hcompl with haS
                · exact absurd hxU hcompl
                · exact False.elim hcompl
          · have hnot : ¬ ∃ n, x ∈ F n := fun ⟨n, hxn⟩ => hxU (mem_iUnion.mpr ⟨n, hxn⟩)
            simp only [mem_preimage, f_U, dif_neg hnot, mem_union, mem_iUnion]
            constructor
            · intro haS; right; rw [if_pos haS]; exact hxU
            · rintro (⟨k, hxk⟩ | hcompl)
              · split_ifs at hxk with hck
                · exact absurd (mem_iUnion.mpr ⟨k, hxk⟩) hxU
                · exact False.elim hxk
              · split_ifs at hcompl with haS
                · exact haS
                · exact False.elim hcompl
        rw [heq]
        refine (MeasurableSet.iUnion fun n => ?_).union ?_
        · split_ifs; exact hF_meas n; exact MeasurableSet.empty
        · split_ifs; exact hUm.compl; exact MeasurableSet.empty
      let f : X → EuclideanSpace ℝ (Fin d) := fun x => if x ∈ U then f_U x else f_N x
      have hf_m : Measurable f := Measurable.ite hUm hf_U_m hf_N_m
      have hf_A : ∀ x, f x ∈ A := fun x => by
        by_cases hx : x ∈ U
        · rw [show f x = f_U x by simp [f, hx]]; exact hf_U_A x
        · rw [show f x = f_N x by simp [f, hx]]; exact hf_N_A x
      have hf_int : Integrable (fun x => inner ℝ (f x) (v x)) P :=
        integrable_inner_of_bounded hA hv hf_A hf_m.aestronglyMeasurable
      refine ⟨f, hf_A, hf_m.aestronglyMeasurable, ?_⟩
      rw [← integral_add_compl hUm hf_int]
      have hU_eq : Φ c = ∫ x in U, inner ℝ (f x) (v x) ∂P := by
        rw [integral_iUnion hF_meas hF_disj hf_int.integrableOn]
        refine tsum_congr fun n => ?_
        calc P.real (F n) * inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n)
            = ∫ _x in F n, inner ℝ (c n : EuclideanSpace ℝ (Fin d)) (vn n) ∂P := by
              simp [Measure.real]
          _ = ∫ x in F n, inner ℝ (f x) (v x) ∂P := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem (hF_meas n), hvn n] with x hxn hvx
              have hxU : x ∈ U := mem_iUnion.mpr ⟨n, hxn⟩
              have hfx : f x = (c n : EuclideanSpace ℝ (Fin d)) := by
                rw [show f x = f_U x by simp [f, hxU], hf_U_on n x hxn]
              rw [hfx, hvx]
      have hN_eq : rN = ∫ x in N, inner ℝ (f x) (v x) ∂P := by
        have hN_eq' : ∫ x in N, inner ℝ (f x) (v x) ∂P =
            m + ∫ x in E, h x ∂(P.restrict N) := by
          have h1 : ∫ x in N, inner ℝ (f x) (v x) ∂P =
              ∫ x in N, inner ℝ (f_N x) (v x) ∂P := by
            refine setIntegral_congr_fun hNm fun x hx => ?_
            have hxU : x ∉ U := hx
            rw [show f x = f_N x by simp [f, hxU]]
          rw [h1]
          have h2 : (fun x => inner ℝ (f_N x) (v x)) =ᵐ[P.restrict N]
              fun x => inner ℝ (f_min x) (v x) + E.indicator h x := by
            filter_upwards [ae_restrict_of_ae hv'_ae] with x hx
            by_cases hxE : x ∈ E
            · simp [f_N, hxE, h, hx]
            · simp [f_N, hxE]
          rw [integral_congr_ae h2]
          rw [integral_add hf_min_int.integrableOn (hh_int.indicator hEm)]
          rw [integral_indicator hEm]
        rw [hN_eq', hE_int]
        ring
      exact congrArg₂ (· + ·) hU_eq hN_eq
  rw [htarget_eq]
  exact (hSU_comp.prod isCompact_Icc).image (continuous_fst.add continuous_snd)

end MainProof

end OMA.P_mo_421355

theorem OMA.solution : type_of% @OMA.S_mo_421355.main :=
  @OMA.P_mo_421355.main_proof
