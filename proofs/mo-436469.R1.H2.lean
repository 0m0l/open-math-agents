import OMAReductions.R_mo_436469_R1

-- Credit: @vavo. Following the resultant argument of @bigdegenenergy.
open Polynomial
open scoped nonZeroDivisors

private lemma product_bound (s : Multiset ℂ) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : ℝ), 1 ≤ M → ∀ p : ℤ[X], p.natDegree ≤ k →
      (∀ i : ℕ, |(p.coeff i : ℝ)| ≤ M) →
      ‖(s.map (fun z => aeval z p)).prod‖ ≤ D * M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | cons z s ih =>
    obtain ⟨D,hD,ih⟩ := ih
    let S := ∑ i ∈ Finset.range (k+1), ‖z‖ ^ i
    have hS : 0 ≤ S := by unfold S; positivity
    refine ⟨(S+1)*D, by positivity, ?_⟩
    intro M hM p hp hc
    have hm : 0 ≤ M := by linarith
    have hz : ‖aeval z p‖ ≤ (S+1)*M := by
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
      refine (norm_sum_le _ _).trans ?_
      rw [add_mul]
      apply le_add_of_le_of_nonneg _ (by positivity)
      unfold S
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (hc i) (by positivity)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    exact (mul_le_mul hz (ih M hM p hp hc) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma clear_minpoly (a : ℂ) (ha : IsIntegral ℚ a) :
    ∃ F : ℤ[X], F ≠ 0 ∧ ∀ z : ℂ, aeval z F = 0 ↔ minpoly ℚ a = minpoly ℚ z := by
  let F := IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ a)
  obtain ⟨b,hb,hF⟩ := IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ a)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨F, ?_, ?_⟩
  · exact mt (IsLocalization.integerNormalization_eq_zero_iff (le_refl ℤ⁰) (minpoly ℚ a)).mp (minpoly.ne_zero ha)
  intro z
  change aeval z F = 0 ↔ IsConjRoot ℚ a z
  rw [isConjRoot_iff_aeval_eq_zero ha, ← aeval_map_algebraMap ℚ z F]
  change F.map (algebraMap ℤ ℚ) = b • minpoly ℚ a at hF
  rw [hF, map_zsmul, zsmul_eq_mul, mul_eq_zero]
  simp [hb0]

theorem OMA.solution : OMA.R_mo_436469_R1.H2 := by
  intro a ha
  obtain ⟨F,hF,hroot⟩ := clear_minpoly a ha.isIntegral
  let G := F.map (algebraMap ℤ ℂ)
  have hG : G ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)).mpr
    exact hF
  have hmem (z : ℂ) : z ∈ G.roots ↔ minpoly ℚ a = minpoly ℚ z := by
    rw [mem_roots hG, IsRoot.def, ← hroot]
    exact iff_of_eq (congrArg (· = 0) (eval_map_algebraMap F z))
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((hmem a).mpr rfl)
  refine ⟨s.card, fun k => ?_⟩
  obtain ⟨D,hD,bd⟩ := product_bound s k
  have hL : 0 < ‖G.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hG)
  refine ⟨1 / (‖G.leadingCoeff‖^k * D), by positivity, ?_⟩
  intro M hM p hp hc hpa
  let P := p.map (algebraMap ℤ ℂ)
  have hn (z : ℂ) (hz : z ∈ G.roots) : aeval z p ≠ 0 := by
    intro he
    have hd : minpoly ℚ z ∣ p.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ z (by rw [aeval_map_algebraMap, he])
    rw [← (hmem z).mp hz] at hd
    obtain ⟨u,hu⟩ := hd
    apply (norm_pos_iff.mp hpa)
    rw [← aeval_map_algebraMap ℚ a p, hu, map_mul, minpoly.aeval, zero_mul]
  let r : ℤ := resultant F p G.natDegree k
  have hr : (r : ℂ) = G.leadingCoeff ^ k *
      (G.roots.map (fun z => aeval z p)).prod := by
    have hd : P.natDegree ≤ k := (natDegree_map_le).trans hp
    change algebraMap ℤ ℂ (resultant F p G.natDegree k) = _
    rw [← resultant_map_map, resultant_eq_prod_eval G P k hd (IsAlgClosed.splits _)]
    simp only [P, eval_map_algebraMap]
  have hr0 : r ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hr
    apply (mul_ne_zero (pow_ne_zero k (leadingCoeff_ne_zero.mpr hG)) _) hr.symm
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨z,hz,h⟩
    exact hn z hz h
  have gap : (1 : ℝ) ≤ ‖(r : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show (1 : ℤ) ≤ |r| from Int.add_one_le_of_lt (abs_pos.mpr hr0))
  rw [hr, hs, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_pow, norm_mul] at gap
  rw [div_le_iff₀ (by positivity)]
  refine gap.trans ?_
  calc
    _ ≤ ‖G.leadingCoeff‖^k * (‖aeval a p‖ * (D * M ^ s.card)) := by
      gcongr
      exact bd M hM p hp hc
    _ = _ := by ring
