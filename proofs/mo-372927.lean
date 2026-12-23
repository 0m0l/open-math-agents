import OMAStatements.S_mo_372927

/- References:
Daniel Kawai, How to define Lebesgue Integrability of functions assuming values in an arbitrary topological vector space over an arbitrary topological field?, 2020, https://mathoverflow.net/questions/372927
-/

-- Problem: mo-372927 (statement written in this run, statements/mo-372927.lean)
-- Credit: @julianibarz

open MeasureTheory Set
open OMA.S_mo_372927

private theorem finMeas_count_of_finite {A : Set ℕ} (hA : A.Finite) :
    FinMeas Measure.count A := by
  refine ⟨hA.measurableSet, ?_⟩
  rw [Measure.count_apply_finite A hA]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372927.main) := by
  classical
  intro h
  let f : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hf (n : ℕ) : 0 < f n := by dsimp [f]; positivity
  have hfI : Integrable f Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_pos (hf _)] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨s, hs⟩ := (h ℕ Measure.count f Measurable.of_discrete
    (fun n => (hf n).le)).mp hfI
  obtain ⟨A, hA, href⟩ := hs (Iio (s + 1)) (Iio_mem_nhds (by linarith))
  have hUnion : (⋃₀ A).Finite := by
    by_contra hi
    exact hA.2.2.2.2 (Measure.count_apply_infinite hi)
  obtain ⟨m, hm⟩ := hUnion.bddAbove
  let n := m + 1
  obtain ⟨k, hk⟩ := exists_nat_gt ((s + 1) / f n)
  let S := Finset.Ico n (n + k + 1)
  let C : Set ℕ := S
  have hnC : n ∈ C := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hCA (D : Set ℕ) (hD : D ∈ A) : Disjoint C D := by
    apply Set.disjoint_left.mpr
    intro j hjC hjD
    have hjn := (Finset.mem_Ico.mp hjC).1
    have hjm : j ≤ m := hm (Set.mem_sUnion_of_mem hjD hD)
    dsimp [n] at hjn
    omega
  let B := insert C A
  have hB : Omega Measure.count B := by
    refine ⟨hA.1.insert C, ?_, ?_, ?_⟩
    · intro D hD
      rcases Set.mem_insert_iff.mp hD with rfl | hD
      · exact ⟨finMeas_count_of_finite S.finite_toSet, ⟨n, hnC⟩⟩
      · exact hA.2.1 D hD
    · change (insert C A).Pairwise (fun D E => Disjoint D E)
      exact Set.pairwise_insert.mpr ⟨hA.2.2.1, fun D hD _ =>
        ⟨hCA D hD, (hCA D hD).symm⟩⟩
    · change FinMeas Measure.count (⋃₀ insert C A)
      rw [Set.sUnion_insert]
      exact finMeas_count_of_finite (S.finite_toSet.union hUnion)
  have hAB : Refines A B := by
    intro D hD
    refine ⟨{D}, ?_, (Set.sUnion_singleton D).symm⟩
    exact Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem C hD)
  let b (D : B) : ℕ :=
    if (D : Set ℕ) = C then n else (hB.2.1 D D.property).2.choose
  have hb (D : B) : b D ∈ (D : Set ℕ) := by
    by_cases hDC : (D : Set ℕ) = C
    · simpa [b, hDC] using hnC
    · simpa [b, hDC] using (hB.2.1 D D.property).2.choose_spec
  obtain ⟨t, ht, hsum⟩ := href B hB hAB b hb
  let D : B := ⟨C, Set.mem_insert C A⟩
  have hterm := le_hasSum hsum D (fun E _ =>
    mul_nonneg (hf (b E)).le ENNReal.toReal_nonneg)
  have hbD : b D = n := if_pos rfl
  change f (b D) * (Measure.count (↑S : Set ℕ)).toReal ≤ t at hterm
  rw [hbD, Measure.count_apply_finset, ENNReal.toReal_natCast] at hterm
  have hcard : S.card = k + 1 := by
    dsimp [S]
    rw [Nat.card_Ico]
    omega
  rw [hcard] at hterm
  have hlarge : s + 1 < (k : ℝ) * f n := (div_lt_iff₀ (hf n)).mp hk
  have hmono : (k : ℝ) * f n ≤ f n * ((k + 1 : ℕ) : ℝ) := by
    rw [mul_comm (k : ℝ)]
    gcongr
    omega
  exact (not_lt_of_ge ((hmono.trans hterm).trans (le_of_lt ht))) hlarge
