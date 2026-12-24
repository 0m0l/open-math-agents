import OMAStatements.S_mo_339875

/- The six shifts and coefficients are from the slice 80 triage witness.
   Rational square-root bounds certify the endpoint signs below. -/

namespace Mo339875Counterexample

open Set OMA.S_mo_339875
open scoped ENat

noncomputable section

private def knots : Fin 6 → ℝ := ![-6, -3, -1, 1, 5, 6]
private def coefficients : Fin 6 → ℝ := ![-2, -242, 893, -1000, 946, -594]
private def witness : ℝ → ℝ := p 1 (1 / 4) knots coefficients

private lemma power_eq (x : ℝ) :
    Real.rpow (x ^ (2 : ℕ)) ((1 : ℝ) + 1 / 4) = |x| ^ (2 : ℕ) * Real.sqrt |x| := by
  change (x ^ (2 : ℕ)) ^ ((1 : ℝ) + 1 / 4) = _
  rw [show (1 : ℝ) + 1 / 4 = (1 / 2) * (5 / 2) by norm_num,
    Real.rpow_mul (sq_nonneg x), Real.rpow_div_two_eq_sqrt 1 (sq_nonneg x),
    Real.rpow_one, Real.sqrt_sq_eq_abs]
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by norm_num),
    Real.rpow_div_two_eq_sqrt 1 (abs_nonneg x), Real.rpow_one]
  congr 1
  exact_mod_cast Real.rpow_natCast |x| 2

private lemma p_cont : Continuous witness := by
  unfold witness p
  simp only [Nat.cast_one]
  simp_rw [power_eq]
  fun_prop

private lemma br (n L : ℝ) (h : 0 ≤ L ∧ L ^ 2 ≤ n ∧ n ≤ (L + 1 / 10000) ^ 2) :
    L ≤ √n ∧ √n ≤ L + 1 / 10000 :=
  ⟨Real.le_sqrt_of_sq_le h.2.1, Real.sqrt_le_iff.mpr ⟨by linarith [h.1], h.2.2⟩⟩

private lemma signs : 0 < witness (-8) ∧ witness (-6) < 0 ∧ witness (-3) < 0 ∧ 0 < witness (-2) ∧
    witness (-1) < 0 ∧ witness 4 < 0 ∧ 0 < witness 5 ∧ 0 < witness 8 ∧ witness 9 < 0 := by
  have h2 := br 2 1.4142 (by norm_num)
  have h3 := br 3 1.732 (by norm_num)
  have h5 := br 5 2.236 (by norm_num)
  have h6 := br 6 2.4494 (by norm_num)
  have h7 := br 7 2.6457 (by norm_num)
  have h8 := br 8 2.8284 (by norm_num)
  have h10 := br 10 3.1622 (by norm_num)
  have h11 := br 11 3.3166 (by norm_num)
  have h12 := br 12 3.4641 (by norm_num)
  have h13 := br 13 3.6055 (by norm_num)
  have h14 := br 14 3.7416 (by norm_num)
  have h15 := br 15 3.8729 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold witness p
    simp only [Nat.cast_one]
    simp_rw [power_eq]
    norm_num [Fin.sum_univ_succ, knots, coefficients]
    linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h10.1, h10.2,
      h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2]

-- The five open intervals are disjoint and have no shift in their interiors.
private def lower : Fin 5 → ℝ := ![-8, -3, -2, 4, 8]
private def upper : Fin 5 → ℝ := ![-6, -2, -1, 5, 9]

private lemma rootBetween {f : ℝ → ℝ} {l u : ℝ} (hf : Continuous f) (h : l ≤ u)
    (hs : (f l < 0 ∧ 0 < f u) ∨ (f u < 0 ∧ 0 < f l)) :
    ∃ x ∈ Ioo l u, f x = 0 := by
  rcases hs with h₁ | h₂
  · exact intermediate_value_Ioo h hf.continuousOn h₁
  · exact intermediate_value_Ioo' h hf.continuousOn h₂

private lemma roots_exist (i : Fin 5) :
    ∃ x ∈ Ioo (lower i) (upper i), witness x = 0 := by
  apply rootBetween p_cont
  · fin_cases i <;> norm_num [lower, upper]
  · fin_cases i <;> simp only [lower, upper]
    · exact Or.inr ⟨signs.2.1, signs.1⟩
    · exact Or.inl ⟨signs.2.2.1, signs.2.2.2.1⟩
    · exact Or.inr ⟨signs.2.2.2.2.1, signs.2.2.2.1⟩
    · exact Or.inl ⟨signs.2.2.2.2.2.1, signs.2.2.2.2.2.2.1⟩
    · exact Or.inr ⟨signs.2.2.2.2.2.2.2.2, signs.2.2.2.2.2.2.2.1⟩

private lemma five_roots : 5 ≤ ({x : ℝ | witness x = 0}).encard := by
  choose x hx hz using roots_exist
  have separated (i j : Fin 5) (h : i < j) : upper i ≤ lower j := by
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [upper, lower]
  have increasing : StrictMono x := by
    intro i j hij
    exact ((hx i).2.trans_le (separated i j hij)).trans (hx j).1
  have zeros : range x ⊆ {u | witness u = 0} := by
    rintro _ ⟨i, rfl⟩
    exact hz i
  have card_range : (5 : ℕ∞) ≤ (range x).encard := by
    simpa [ENat.card_eq_coe_fintype_card] using increasing.injective.encard_range
  exact card_range.trans (encard_le_encard zeros)

private lemma four_changes : signChanges coefficients = 4 := by
  classical
  unfold signChanges
  have hfilter : (Finset.univ.filter fun j => coefficients j * coefficients (j + 1) < 0) =
      ({1, 2, 3, 4} : Finset (Fin 6)) := by
    ext j
    fin_cases j <;> norm_num [coefficients, Fin.add_def, Fin.ext_iff]
  rw [hfilter]
  decide

end
end Mo339875Counterexample

open Set OMA.S_mo_339875 Mo339875Counterexample
open scoped ENat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339875.main) := by
  intro bound
  have increasing : StrictMono knots := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [knots]
  have nonzero : ∀ i, coefficients i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [coefficients]
  have witness_bound := bound 5 1 (1 / 4) knots coefficients
    (by norm_num) (by omega) (by norm_num) (by norm_num) increasing nonzero
  rw [four_changes] at witness_bound
  exact (by decide : ¬ ((5 : ℕ∞) ≤ 4)) (five_roots.trans witness_bound)
