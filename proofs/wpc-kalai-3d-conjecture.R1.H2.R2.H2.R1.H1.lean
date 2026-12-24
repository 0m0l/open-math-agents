import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1

-- Step wpc-kalai-3d-conjecture.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction wpc-kalai-3d-conjecture.R1.H2.R2.H2.R1
-- Credit: @harry-bob
-- H1 := ∀ (I E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E]     (p : I → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ), (∃ x, L x = 1) →     ∀ z, L z = 0 → (∀ i, |p i z| ≤ 1) →       ∃ v, L v = 1 ∧ (∀ i, |p i z| = 1 → p i z * p i v ≤ 0) ∧         ∀ y, L y = 0 → (∀ i, |p i z| = 1 → p i v = 0 → p i y = 0) →           ∀ i, |p i z| = 1 → p i y = 0

namespace OMA.P_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1_H1

open Finset

theorem descent {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (p : I → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ) (z : E) :
    ∀ n : ℕ, ∀ v : E, L v = 1 → (∀ i, |p i z| = 1 → p i z * p i v ≤ 0) →
      (univ.filter (fun i => |p i z| = 1 ∧ p i v ≠ 0)).card ≤ n →
      ∃ v, L v = 1 ∧ (∀ i, |p i z| = 1 → p i z * p i v ≤ 0) ∧
        ∀ y, L y = 0 → (∀ i, |p i z| = 1 → p i v = 0 → p i y = 0) →
          ∀ i, |p i z| = 1 → p i y = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hLv hv hN
    refine ⟨v, hLv, hv, ?_⟩
    intro y hLy hy i hi
    apply hy i hi
    by_contra hne
    have hmem : i ∈ univ.filter (fun i => |p i z| = 1 ∧ p i v ≠ 0) := by simp [hi, hne]
    have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro v hLv hv hN
    by_cases hc : ∀ y, L y = 0 → (∀ i, |p i z| = 1 → p i v = 0 → p i y = 0) →
          ∀ i, |p i z| = 1 → p i y = 0
    · exact ⟨v, hLv, hv, hc⟩
    push Not at hc
    obtain ⟨y0, hLy0, hy0, i0, hi0, hpi0⟩ := hc
    have hz0 : p i0 z ≠ 0 := by
      intro h
      rw [h] at hi0
      simp at hi0
    obtain ⟨y, hLy, hy, hyi0⟩ : ∃ y, L y = 0 ∧ (∀ i, |p i z| = 1 → p i v = 0 → p i y = 0) ∧
        0 < p i0 z * p i0 y := by
      rcases lt_or_gt_of_ne (mul_ne_zero hz0 hpi0) with h | h
      · refine ⟨-y0, by simp [hLy0], ?_, ?_⟩
        · intro i hi hvi
          simp [hy0 i hi hvi]
        · simp only [map_neg, mul_neg]
          linarith
      · exact ⟨y0, hLy0, hy0, h⟩
    set J := univ.filter (fun j => |p j z| = 1 ∧ 0 < p j z * p j y) with hJ
    have hJne : J.Nonempty := ⟨i0, by simp [hJ, hi0, hyi0]⟩
    obtain ⟨j, hjJ, hjmin⟩ :=
      J.exists_min_image (fun j => -(p j z * p j v) / (p j z * p j y)) hJne
    have hjJ' := hjJ
    simp only [hJ, mem_filter, mem_univ, true_and] at hjJ'
    obtain ⟨hjT, hjy⟩ := hjJ'
    have hjz : p j z ≠ 0 := by
      intro h
      rw [h] at hjT
      simp at hjT
    have hjv : p j v ≠ 0 := by
      intro h
      have := hy j hjT h
      rw [this, mul_zero] at hjy
      exact lt_irrefl _ hjy
    have hjzv : p j z * p j v < 0 :=
      lt_of_le_of_ne (hv j hjT) (mul_ne_zero hjz hjv)
    set t := -(p j z * p j v) / (p j z * p j y) with ht
    have htpos : 0 < t := div_pos (by linarith) hjy
    set v' := v + t • y with hv'
    have hLv' : L v' = 1 := by simp [hv', hLv, hLy]
    have hpv' : ∀ i, p i v' = p i v + t * p i y := by
      intro i
      simp [hv']
    have hgood : ∀ i, |p i z| = 1 → p i z * p i v' ≤ 0 := by
      intro i hi
      rw [hpv']
      have hexp : p i z * (p i v + t * p i y) = p i z * p i v + t * (p i z * p i y) := by ring
      rw [hexp]
      by_cases hiy : 0 < p i z * p i y
      · have hiJ : i ∈ J := by simp [hJ, hi, hiy]
        have hti : t ≤ -(p i z * p i v) / (p i z * p i y) := hjmin i hiJ
        have := (le_div_iff₀ hiy).mp hti
        linarith
      · push Not at hiy
        have h1 := hv i hi
        have h2 : t * (p i z * p i y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hiy
        linarith
    have hjv' : p j v' = 0 := by
      rw [hpv', ht]
      have hjy0 : p j y ≠ 0 := by
        intro h
        rw [h, mul_zero] at hjy
        exact lt_irrefl _ hjy
      field_simp
      ring
    have hsub : univ.filter (fun i => |p i z| = 1 ∧ p i v' ≠ 0) ⊆
        (univ.filter (fun i => |p i z| = 1 ∧ p i v ≠ 0)).erase j := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨hiT, hiv'⟩ := hi
      rw [mem_erase]
      constructor
      · intro hij
        rw [hij] at hiv'
        exact hiv' hjv'
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨hiT, ?_⟩
        intro hiv
        apply hiv'
        rw [hpv', hiv, hy i hiT hiv, mul_zero, add_zero]
    have hjS : j ∈ univ.filter (fun i => |p i z| = 1 ∧ p i v ≠ 0) := by
      simp [hjT, hjv]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hjS] at hcard
    exact ih v' hLv' hgood (by omega)

end OMA.P_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1.H1
  intro I E _ _ _ p L hx z hLz _
  classical
  obtain ⟨x, hx⟩ := hx
  set c : ℝ := ∑ i, |p i x| with hc
  set v0 := x - c • z with hv0def
  have hLv0 : L v0 = 1 := by simp [hv0def, hx, hLz]
  have hv0 : ∀ i, |p i z| = 1 → p i z * p i v0 ≤ 0 := by
    intro i hi
    have hexp : p i z * p i v0 = p i z * p i x - c * (p i z * p i z) := by
      simp [hv0def]
      ring
    have hsq : p i z * p i z = 1 := by
      have h := sq_abs (p i z)
      rw [hi] at h
      nlinarith
    have hle : p i z * p i x ≤ c := by
      calc p i z * p i x ≤ |p i z * p i x| := le_abs_self _
        _ = |p i x| := by rw [abs_mul, hi, one_mul]
        _ ≤ c := Finset.single_le_sum (f := fun i => |p i x|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hexp, hsq]
    linarith
  exact OMA.P_wpc_kalai_3d_conjecture_R1_H2_R2_H2_R1_H1.descent p L z _ v0 hLv0 hv0 le_rfl
