import OMAStatements.S_mo_167493
import Mathlib

/-!
The statement is false. Let c k = (-1)^k / k and f x = c ⌊1/x⌋₊, so f = (-1)^k / k on
(1/(k+1), 1/k). It is bounded and Nice: the first N intervals carry the exact values, the rest
has |f| ≤ 1/(N+1), and the endpoints 1/k form a null set. But any g equal to f a.e. on (0,1)
takes the value c k at some point y k of each interval, and the variation along these points
is at least the harmonic sum, which diverges; so no such g has bounded variation.
-/

open MeasureTheory Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro hmain
  let c : ℕ → ℝ := fun k => (-1) ^ k / k
  let f : ℝ → ℝ := fun x => c ⌊x⁻¹⌋₊
  have hc : ∀ k, |c k| ≤ 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [c, h]
    · have hk : (1 : ℝ) ≤ k := by exact_mod_cast h
      simp only [c, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      rw [div_le_one (by positivity)]
      exact hk
  have hfl : ∀ k : ℕ, ∀ x : ℝ, ((k:ℝ) + 1 + 1)⁻¹ < x → x < ((k:ℝ) + 1)⁻¹ →
      ⌊x⁻¹⌋₊ = k + 1 := by
    intro k x h1 h2
    have hx : 0 < x := lt_trans (by positivity) h1
    rw [Nat.floor_eq_iff (inv_nonneg.2 hx.le)]
    push_cast
    constructor
    · rw [le_inv_comm₀ (by positivity) hx]
      exact h2.le
    · rw [inv_lt_comm₀ hx (by positivity)]
      exact h1
  have hloc : ∀ x : ℝ, 0 < x → x < 1 → (∀ k : ℕ, x ≠ ((k:ℝ) + 1)⁻¹) →
      ∃ j : ℕ, ((j:ℝ) + 1 + 1)⁻¹ < x ∧ x < ((j:ℝ) + 1)⁻¹ := by
    intro x hx0 hx1 hne
    have hx' : (1:ℝ) < x⁻¹ := one_lt_inv_iff₀.2 ⟨hx0, hx1⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.floor_pos.2 hx'.le).ne'
    have h1 := Nat.floor_le (inv_nonneg.2 hx0.le)
    have h2 := Nat.lt_floor_add_one x⁻¹
    rw [hj] at h1 h2
    push_cast at h1 h2
    refine ⟨j, (inv_lt_comm₀ hx0 (by positivity)).1 h2, lt_of_le_of_ne ?_ (hne j)⟩
    exact (le_inv_comm₀ (by positivity) hx0).1 h1
  have hnice : OMA.S_mo_167493.Nice f := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun i => c ((i:ℕ) + 1),
      fun i => Ioo (((i:ℕ):ℝ) + 1 + 1)⁻¹ (((i:ℕ):ℝ) + 1)⁻¹,
      fun i => ⟨isOpen_Ioo, isConnected_Ioo ?_, ?_⟩, ?_⟩
    · exact (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
    · exact Ioo_subset_Ioo (by positivity) (inv_le_one_of_one_le₀
        (by have := Nat.cast_nonneg (α := ℝ) (i:ℕ); linarith))
    have hS : ∀ᵐ x ∂(volume.restrict OMA.S_mo_167493.D),
        x ∉ range (fun k : ℕ => ((k:ℝ) + 1)⁻¹) :=
      ae_restrict_of_ae ((countable_range _).ae_notMem _)
    have hD : ∀ᵐ x ∂(volume.restrict OMA.S_mo_167493.D), x ∈ OMA.S_mo_167493.D :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hS, hD] with x hxS hxD
    obtain ⟨j, hj1, hj2⟩ := hloc x hxD.1 hxD.2 (fun k hk => hxS ⟨k, hk.symm⟩)
    have hfx : f x = c (j + 1) := by
      show c ⌊x⁻¹⌋₊ = c (j + 1)
      rw [hfl j x hj1 hj2]
    have hmemU : ∀ i : Fin N,
        x ∈ Ioo (((i:ℕ):ℝ) + 1 + 1)⁻¹ (((i:ℕ):ℝ) + 1)⁻¹ ↔ (i:ℕ) = j := by
      intro i
      constructor
      · intro h
        have := (hfl i x h.1 h.2).symm.trans (hfl j x hj1 hj2)
        omega
      · intro h
        rw [h]
        exact ⟨hj1, hj2⟩
    rw [hfx]
    rcases lt_or_ge j N with hjN | hjN
    · rw [Finset.sum_eq_single ⟨j, hjN⟩
        (fun b _ hb => indicator_of_notMem (fun h => hb (Fin.ext ((hmemU b).1 h))) _)
        (fun h => absurd (Finset.mem_univ _) h),
        indicator_of_mem ((hmemU ⟨j, hjN⟩).2 rfl)]
      simp [hε.le]
    · rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem
        (fun h => by have := (hmemU i).1 h; omega) _), sub_zero]
      have hcj : |c (j + 1)| = ((j:ℝ) + 1)⁻¹ := by
        simp only [c, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, one_div]
        push_cast
        rfl
      have hNj : (N:ℝ) ≤ j := by exact_mod_cast hjN
      rw [hcj, inv_le_comm₀ (by positivity) hε]
      linarith
  have hnot : ¬ ∃ g : ℝ → ℝ, f =ᵐ[volume.restrict OMA.S_mo_167493.D] g ∧
      BoundedVariationOn g OMA.S_mo_167493.D := by
    rintro ⟨g, hfg, hbv⟩
    have hpt : ∀ j : ℕ, ∃ y, (((j:ℝ) + 1 + 1)⁻¹ < y ∧ y < ((j:ℝ) + 1)⁻¹) ∧
        g y = c (j + 1) := by
      intro j
      have hlt : ((j:ℝ) + 1 + 1)⁻¹ < ((j:ℝ) + 1)⁻¹ :=
        (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
      have hsub : Ioo ((j:ℝ) + 1 + 1)⁻¹ ((j:ℝ) + 1)⁻¹ ⊆ OMA.S_mo_167493.D :=
        Ioo_subset_Ioo (by positivity) (inv_le_one_of_one_le₀
          (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
      have hne : volume.restrict (Ioo ((j:ℝ) + 1 + 1)⁻¹ ((j:ℝ) + 1)⁻¹) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
        linarith
      have := ae_neBot.2 hne
      obtain ⟨y, hy, hfy⟩ := ((ae_restrict_mem measurableSet_Ioo).and
        (ae_restrict_of_ae_restrict_of_subset hsub hfg)).exists
      exact ⟨y, hy, by rw [← hfy]; exact congrArg c (hfl j y hy.1 hy.2)⟩
    choose y hy hgy using hpt
    have hyD : ∀ i, y i ∈ OMA.S_mo_167493.D := by
      intro i
      exact ⟨lt_trans (by positivity) (hy i).1, lt_of_lt_of_le (hy i).2
        (inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) i; linarith))⟩
    have hmono : Monotone (fun i => OrderDual.toDual (y i)) := by
      apply monotone_nat_of_le_succ
      intro i
      have h1 := (hy (i + 1)).2
      have h2 := (hy i).1
      push_cast at h1
      exact OrderDual.toDual_le_toDual.2 (by linarith)
    have hvar : ∀ M, ∑ i ∈ Finset.range M, edist (g (y (i + 1))) (g (y i)) ≤
        eVariationOn g OMA.S_mo_167493.D := by
      intro M
      rw [← eVariationOn.comp_ofDual]
      exact eVariationOn.sum_le (f := g ∘ OrderDual.ofDual) hmono (fun i => hyD i)
    have key : ∀ i : ℕ, 1 / ((i:ℝ) + 1) ≤ |c (i + 1 + 1) - c (i + 1)| := by
      intro i
      have e : c (i + 1 + 1) - c (i + 1) = (-1) ^ i * (((i:ℝ) + 2)⁻¹ + ((i:ℝ) + 1)⁻¹) := by
        simp only [c]
        push_cast
        ring
      rw [one_div, e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity)]
      have : (0:ℝ) ≤ ((i:ℝ) + 2)⁻¹ := by positivity
      linarith
    have hsum : ∀ M, ENNReal.ofReal (∑ i ∈ Finset.range M, 1 / ((i:ℝ) + 1)) ≤
        eVariationOn g OMA.S_mo_167493.D := by
      intro M
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hvar M)
      rw [edist_dist, Real.dist_eq, hgy, hgy]
      exact ENNReal.ofReal_le_ofReal (key i)
    obtain ⟨M, hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (eVariationOn g OMA.S_mo_167493.D).toReal).exists
    have h2 := ENNReal.toReal_mono hbv (hsum M)
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => by positivity)] at h2
    linarith
  have hmeas : Measurable f :=
    (measurable_from_nat (f := c)).comp (Nat.measurable_floor.comp measurable_inv)
  have hmem : MemLp f ⊤ (volume.restrict OMA.S_mo_167493.D) :=
    memLp_top_of_bound hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hc _)
  exact hnot ((hmain f hmem).1 hnice)
