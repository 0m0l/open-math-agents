import OMAStatements.S_mo_478956

open OMA.S_mo_478956
open Set Filter MeasureTheory

namespace OMA.P_mo_478956

lemma base_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : SectionValues X) (d : ℕ)
    (h : ∀ x, ∃ s : S.Section d, 0 < S.value s x) :
    ∃ K : ℕ, ∀ x, ∃ s : S.Section d, 0 < S.value s x ∧
      ∀ y, S.value s y ≤ (K : ℝ) * S.value s x := by
  classical
  have hb (s : S.Section d) : ∃ M : ℝ, 0 < M ∧ ∀ y, S.value s y ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (S.continuous s).continuousOn
    refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun y => ?_⟩
    exact (hM (mem_image_of_mem _ (mem_univ y))).trans (le_max_right ..)
  choose M hMpos hM using hb
  let U (n : ℕ) : Set X := ⋃ s : S.Section d, {x | M s < (n : ℝ) * S.value s x}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iUnion
    intro s
    exact isOpen_lt continuous_const (continuous_const.mul (S.continuous s))
  have hc : (univ : Set X) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨s, hs⟩ := h x
    obtain ⟨n, hn⟩ := exists_nat_gt (M s / S.value s x)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨s, (div_lt_iff₀ hs).mp hn⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨t.sup id, fun x => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hnt, hnu⟩ := mem_iUnion.mp hn
  obtain ⟨s, hs⟩ := mem_iUnion.mp hnu
  change M s < (n : ℝ) * S.value s x at hs
  have hspos : 0 < S.value s x := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hh
    linarith [hMpos s]
  refine ⟨s, hspos, fun y => (hM s y).trans (hs.le.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ hspos.le
  exact_mod_cast (Finset.le_sup (f := id) hnt : n ≤ t.sup id)

lemma cost_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (S : SectionValues X) (μ : Measure X) [IsProbabilityMeasure μ]
    (d : ℕ) (x : X) (K : ℝ) (hK : 0 ≤ K)
    (s : S.Section d) (hs : 0 < S.value s x)
    (hb : ∀ y, S.value s y ≤ K * S.value s x) :
    0 ≤ cost S μ d x ∧ cost S μ d x ≤ K := by
  let T : Set ℝ := {r | ∃ t : S.Section d, 0 < S.value t x ∧ r = l2 S μ t / S.value t x}
  have ht : ∀ r ∈ T, 0 ≤ r := by
    rintro r ⟨t, ht, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) ht.le
  have hm : l2 S μ s / S.value s x ∈ T := ⟨s, hs, rfl⟩
  change 0 ≤ sInf T ∧ sInf T ≤ K
  refine ⟨le_csInf ⟨_, hm⟩ ht, (csInf_le ⟨0, ht⟩ hm).trans ?_⟩
  apply (div_le_iff₀ hs).mpr
  unfold l2
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK hs.le, ?_⟩
  have hh : (∫⁻ y, ENNReal.ofReal (S.value s y ^ 2) ∂μ) ≤
      ENNReal.ofReal ((K * S.value s x) ^ 2) := by
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal ((K * S.value s x) ^ 2) ∂μ := by
        apply lintegral_mono
        intro y
        apply ENNReal.ofReal_le_ofReal
        nlinarith [S.nonneg s y, hb y, mul_nonneg hK hs.le]
      _ = _ := by simp [lintegral_const]
  have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using hh'

end OMA.P_mo_478956

open OMA.P_mo_478956

theorem OMA.solution : type_of% @OMA.S_mo_478956.main := by
  classical
  intro X _ _ _ _ S
  obtain ⟨m₀, hm₀⟩ := S.generated
  let m := m₀ + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hg : ∀ d ≥ m, ∀ x, ∃ s : S.Section d, 0 < S.value s x := by
    intro d hd
    exact hm₀ d (by dsimp [m] at hd; omega)
  have hex (d : ℕ) : ∃ K : ℕ, m ≤ d → ∀ x, ∃ s : S.Section d,
      0 < S.value s x ∧ ∀ y, S.value s y ≤ (K : ℝ) * S.value s x := by
    by_cases hd : m ≤ d
    · obtain ⟨K, hK⟩ := base_bound S d (hg d hd)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose K hK using hex
  let B : ℝ := ((Finset.range (2*m)).sup K : ℕ) + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg ((Finset.range (2*m)).sup K) (α := ℝ)]
  have hBpos : 0 < B := by linarith
  have hall (d : ℕ) (hd : m ≤ d) (x : X) :
      ∃ s : S.Section d, 0 < S.value s x ∧
        ∀ y, S.value s y ≤ B ^ d * S.value s x := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hsmall : d < 2*m
      · obtain ⟨s, hs, hsb⟩ := hK d hd x
        refine ⟨s, hs, fun y => (hsb y).trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ hs.le
        have hsup : K d ≤ (Finset.range (2*m)).sup K := Finset.le_sup (Finset.mem_range.mpr hsmall)
        have hcast : (K d : ℝ) ≤ B := by
          have hcast : (K d : ℝ) ≤ ((Finset.range (2*m)).sup K : ℕ) := by exact_mod_cast hsup
          dsimp [B]
          linarith
        exact hcast.trans (le_self_pow₀ hB (by omega))
      · obtain ⟨s, hs, hsb⟩ := ih m (by omega) le_rfl
        obtain ⟨t, ht, htb⟩ := ih (d-m) (by omega) (by omega)
        have heq : m + (d-m) = d := by omega
        have hmul : ∃ u : S.Section (m+(d-m)), 0 < S.value u x ∧
            ∀ y, S.value u y ≤ B ^ (m+(d-m)) * S.value u x := by
          refine ⟨S.mul s t, ?_, fun y => ?_⟩
          · rw [S.value_mul]; exact mul_pos hs ht
          · rw [S.value_mul, S.value_mul, pow_add]
            calc
              _ ≤ (B^m * S.value s x) * (B^(d-m) * S.value t x) :=
                mul_le_mul (hsb y) (htb y) (S.nonneg t y) (by positivity)
              _ = _ := by ring
        rwa [heq] at hmul
  refine ⟨Real.log B + 1, by linarith [Real.log_nonneg hB], ?_⟩
  intro μ _
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop m] with d hd
  have hav : OMA.S_mo_478956.average S μ d ≤ B^d := by
    have hh (x : X) : 0 ≤ cost S μ d x ∧ cost S μ d x ≤ B^d := by
      obtain ⟨s, hs, hb⟩ := hall d hd x
      exact cost_bound S μ d x (B^d) (by positivity) s hs hb
    unfold OMA.S_mo_478956.average
    calc
      _ ≤ ∫ _ : X, B^d ∂μ := integral_mono_of_nonneg
        (ae_of_all _ (fun x => (hh x).1)) (integrable_const _)
        (ae_of_all _ (fun x => (hh x).2))
      _ = _ := by simp [integral_const]
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  apply (EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hdpos) (EReal.coe_ne_top _)).mpr
  calc
    _ ≤ ENNReal.log (ENNReal.ofReal (B^d)) := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hav)
    _ = ((d : ℝ) * Real.log B : ℝ) := by
      rw [ENNReal.log_ofReal_of_pos (pow_pos hBpos _), Real.log_pow]
    _ ≤ _ := by
      rw [← EReal.coe_mul]
      exact EReal.coe_le_coe (by nlinarith)
