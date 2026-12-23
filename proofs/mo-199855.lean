import OMAStatements.S_mo_199855

open Polynomial
open scoped BigOperators ComplexConjugate

namespace OMA.S_mo_199855

lemma diff_eval (D : ℕ) (q : ℂ[X]) (z w : ℂ) :
    (w - z) * (difference D q).eval₂ (evalRingHom z) w = z ^ D * q.eval w - q.eval z * w ^ D := by
  set F : Polynomial (ℂ[X]) := C (X ^ D) * q.map C - C q * X ^ D with hF
  have hroot : F.IsRoot X := by
    simp [hF, IsRoot, eval_map]
    ring
  have h := (mul_divByMonic_eq_iff_isRoot (p := F) (a := (X : ℂ[X]))).mpr hroot
  have h2 := congrArg (fun P : Polynomial (ℂ[X]) => P.eval₂ (evalRingHom z) w) h
  simp only [difference]
  rw [← hF]
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, coe_evalRingHom, eval_X] at h2
  rw [h2, hF]
  simp [eval₂_mul, eval₂_sub, eval₂_map]
  have hc : (evalRingHom z).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by
    ext x; simp
  rw [hc, ← C_pow, eval₂_C]
  simp only [coe_evalRingHom, eval_pow, eval_X]; rfl

lemma conj_eval (D : ℕ) (p : Fin (2 * D + 1) → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (conjugateNumerator D p).eval z / z ^ D = conj (curve D p z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hcz : conj z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  simp only [conjugateNumerator, curve, numerator, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, map_sum, map_mul, map_pow, map_inv₀, hcz, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ 2 * D := by omega
  rw [pow_sub₀ _ hz0 hi]
  rw [inv_pow, inv_pow, inv_inv]
  field_simp
  ring

lemma res_root (D : ℕ) (p : Fin (2 * D + 1) → ℂ) (z w : ℂ)
    (h1 : (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0)
    (h2 : (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) :
    (crossingResultant D p).eval z = 0 := by
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant
    (difference D (numerator D p)) (difference D (conjugateNumerator D p))
    (m := max 1 (difference D (numerator D p)).natDegree)
    (n := max 1 (difference D (conjugateNumerator D p)).natDegree)
    (le_max_right _ _) (le_max_right _ _) (Or.inl (by omega))
  have := congrArg (fun P : Polynomial (ℂ[X]) => P.eval₂ (evalRingHom z) w) hPQ
  simp only [eval₂_add, eval₂_mul, h1, h2, zero_mul, add_zero, eval₂_C, coe_evalRingHom] at this
  simpa [crossingResultant] using this.symm

lemma diff_zero_iff (D : ℕ) (q : ℂ[X]) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) :
    (difference D q).eval₂ (evalRingHom z) w = 0 ↔ q.eval z / z ^ D = q.eval w / w ^ D := by
  have h := diff_eval D q z w
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
  rw [div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hw)]
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    linear_combination h
  · intro h1
    have : (w - z) * (difference D q).eval₂ (evalRingHom z) w = 0 := by
      rw [h]; linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left hwz

end OMA.S_mo_199855

open OMA.S_mo_199855 in
theorem OMA.solution : type_of% @OMA.S_mo_199855.main := by
  intro D p
  have part1 : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → z ≠ w →
      (curve D p z = curve D p w ↔
        (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
        (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0) := by
    intro z w hz hw hzw
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    rw [diff_zero_iff D _ z w hz0 hw0 hzw, diff_zero_iff D _ z w hz0 hw0 hzw,
      conj_eval D p z hz, conj_eval D p w hw]
    constructor
    · intro h
      exact ⟨h, by rw [h]⟩
    · intro h
      exact h.1
  refine ⟨part1, ?_⟩
  split_ifs with hR
  · exact le_top
  · have hsub : crossingValues D p ⊆
        curve D p '' ((crossingResultant D p).roots.toFinset : Set ℂ) := by
      rintro v ⟨z, w, hz, hw, hzw, hzv, hwv⟩
      refine ⟨z, ?_, hzv⟩
      have h := (part1 z w hz hw hzw).mp (hzv.trans hwv.symm)
      have := res_root D p z w h.1 h.2
      simp [Polynomial.mem_roots hR, this]
    calc (crossingValues D p).encard
        ≤ (curve D p '' ((crossingResultant D p).roots.toFinset : Set ℂ)).encard :=
          Set.encard_le_encard hsub
      _ ≤ ((crossingResultant D p).roots.toFinset : Set ℂ).encard := Set.encard_image_le _ _
      _ = ((crossingResultant D p).roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((crossingResultant D p).natDegree : ℕ∞) := by
          exact_mod_cast (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
