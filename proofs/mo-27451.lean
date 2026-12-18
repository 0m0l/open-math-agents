import OMAStatements.S_mo_27451
import Mathlib

open OMA.S_mo_27451 in
theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  intro n m P r j c
  have htot_smul : ∀ (pool : Finset (Fin n)) (lam : ℝ) (x : Fin n → ℝ),
      total pool (fun p => lam * x p) = lam * total pool x := by
    intro pool lam x
    unfold total
    rw [Finset.mul_sum]
  have hF : ∀ x y : Fin n → ℝ, Fits P r x y → 0 < y j →
      ∃ lam : ℝ, 0 < lam ∧ |x j - c * y j|⁻¹ ≤ lam ∧
        (∀ p, 0 ≤ lam * x p ∧ 0 ≤ lam * y p) ∧ 1 ≤ lam * y j ∧
        (∀ i, 1 ≤ total (P i) (fun p => lam * y p) ∧
          total (P i) (fun p => lam * x p) = r i * total (P i) (fun p => lam * y p)) := by
    intro x y hfit hyj
    obtain ⟨hbox, hrat⟩ := hfit
    have hS : ∀ i, (total (P i) y)⁻¹ ≤ ∑ k, (total (P k) y)⁻¹ := by
      intro i
      exact Finset.single_le_sum (f := fun k => (total (P k) y)⁻¹)
        (fun k _ => (inv_pos.mpr (hrat k).1).le) (Finset.mem_univ i)
    have hSnn : 0 ≤ ∑ k, (total (P k) y)⁻¹ :=
      Finset.sum_nonneg (fun k _ => (inv_pos.mpr (hrat k).1).le)
    have hDnn : 0 ≤ |x j - c * y j|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    have hyinv : 0 < (y j)⁻¹ := inv_pos.mpr hyj
    have hlam : 0 < (y j)⁻¹ + ∑ k, (total (P k) y)⁻¹ + |x j - c * y j|⁻¹ := by linarith
    refine ⟨(y j)⁻¹ + ∑ k, (total (P k) y)⁻¹ + |x j - c * y j|⁻¹, hlam, by linarith, ?_, ?_, ?_⟩
    · intro p
      exact ⟨mul_nonneg hlam.le (hbox p).1.1, mul_nonneg hlam.le (hbox p).2.1⟩
    · have h1 : (y j)⁻¹ * y j = 1 := inv_mul_cancel₀ hyj.ne'
      nlinarith [mul_nonneg hSnn hyj.le, mul_nonneg hDnn hyj.le]
    · intro i
      rw [htot_smul, htot_smul]
      have hti := (hrat i).1
      have h1 : (total (P i) y)⁻¹ * total (P i) y = 1 := inv_mul_cancel₀ hti.ne'
      refine ⟨?_, ?_⟩
      · nlinarith [mul_nonneg hyinv.le hti.le, mul_nonneg hDnn hti.le,
          mul_le_mul_of_nonneg_right (hS i) hti.le]
      · have h2 : total (P i) x = r i * total (P i) y := (div_eq_iff hti.ne').mp (hrat i).2
        rw [h2]
        ring
  have hG : ∀ X Y : Fin n → ℝ, (∀ p, 0 ≤ X p ∧ 0 ≤ Y p) → 1 ≤ Y j →
      (∀ i, 1 ≤ total (P i) Y ∧ total (P i) X = r i * total (P i) Y) →
      ∃ x y : Fin n → ℝ, Fits P r x y ∧ 0 < y j ∧ x j / y j = X j / Y j := by
    intro X Y hnn hYj hrat
    have hNpos : 0 < 1 + ∑ q, (X q + Y q) := by
      have h0 : 0 ≤ ∑ q, (X q + Y q) := Finset.sum_nonneg (fun q _ => add_nonneg (hnn q).1 (hnn q).2)
      linarith
    have hN' : (1 + ∑ q, (X q + Y q)) ≠ 0 := hNpos.ne'
    have hle : ∀ p, X p + Y p ≤ ∑ q, (X q + Y q) := by
      intro p
      exact Finset.single_le_sum (f := fun q => X q + Y q)
        (fun q _ => add_nonneg (hnn q).1 (hnn q).2) (Finset.mem_univ p)
    have htot_div : ∀ (pool : Finset (Fin n)) (Z : Fin n → ℝ),
        total pool (fun p => Z p / (1 + ∑ q, (X q + Y q))) = total pool Z / (1 + ∑ q, (X q + Y q)) := by
      intro pool Z
      unfold total
      rw [Finset.sum_div]
    have hY0 : 0 < Y j := by linarith
    have hY0' : Y j ≠ 0 := hY0.ne'
    refine ⟨fun p => X p / (1 + ∑ q, (X q + Y q)), fun p => Y p / (1 + ∑ q, (X q + Y q)), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p
      have h1 := hle p
      have hX := (hnn p).1
      have hY := (hnn p).2
      refine ⟨⟨div_nonneg hX hNpos.le, ?_⟩, ⟨div_nonneg hY hNpos.le, ?_⟩⟩
      · rw [div_le_one hNpos]
        linarith
      · rw [div_le_one hNpos]
        linarith
    · intro i
      rw [htot_div, htot_div]
      have hti : 0 < total (P i) Y := by linarith [(hrat i).1]
      have hti' : total (P i) Y ≠ 0 := hti.ne'
      refine ⟨div_pos hti hNpos, ?_⟩
      rw [(hrat i).2]
      first
        | (field_simp; done)
        | (field_simp; ring)
    · exact div_pos hY0 hNpos
    · show X j / (1 + ∑ q, (X q + Y q)) / (Y j / (1 + ∑ q, (X q + Y q))) = X j / Y j
      first
        | (field_simp; done)
        | (field_simp; ring)
  have hA : ∀ s, (∃ x y, Fits P r x y ∧ 0 < y j ∧ Relation s (x j / y j) c) ↔ LinearTest P r j c s := by
    intro s
    constructor
    · rintro ⟨x, y, hfit, hyj, hrel⟩
      obtain ⟨lam, hlam, hD, hnn, hY, hrat⟩ := hF x y hfit hyj
      refine ⟨fun p => lam * x p, fun p => lam * y p, hnn, hY, hrat, ?_⟩
      have hcon : lam * x j - c * (lam * y j) = lam * (x j - c * y j) := by ring
      show UnitTest s (lam * x j - c * (lam * y j))
      rw [hcon]
      cases s
      · have h2 : x j / y j < c := hrel
        rw [div_lt_iff₀ hyj] at h2
        have h1 : x j - c * y j < 0 := by linarith
        have h3 : |x j - c * y j|⁻¹ * (x j - c * y j) = -1 := by
          rw [abs_of_neg h1, inv_neg, neg_mul, inv_mul_cancel₀ h1.ne]
        show lam * (x j - c * y j) ≤ -1
        nlinarith [mul_le_mul_of_nonpos_right hD h1.le]
      · have h2 : x j / y j = c := hrel
        rw [div_eq_iff hyj.ne'] at h2
        have h1 : x j - c * y j = 0 := by linarith
        show lam * (x j - c * y j) = 0
        rw [h1, mul_zero]
      · have h2 : c < x j / y j := hrel
        rw [lt_div_iff₀ hyj] at h2
        have h1 : 0 < x j - c * y j := by linarith
        have h3 : |x j - c * y j|⁻¹ * (x j - c * y j) = 1 := by
          rw [abs_of_pos h1]
          exact inv_mul_cancel₀ h1.ne'
        show 1 ≤ lam * (x j - c * y j)
        nlinarith [mul_le_mul_of_nonneg_right hD h1.le]
    · rintro ⟨X, Y, hnn, hYj, hrat, hunit⟩
      obtain ⟨x, y, hfit, hyj, hxy⟩ := hG X Y hnn hYj hrat
      refine ⟨x, y, hfit, hyj, ?_⟩
      rw [hxy]
      have hY0 : 0 < Y j := by linarith
      cases s
      · have h1 : X j - c * Y j ≤ -1 := hunit
        show X j / Y j < c
        rw [div_lt_iff₀ hY0]
        linarith
      · have h1 : X j - c * Y j = 0 := hunit
        show X j / Y j = c
        rw [div_eq_iff hY0.ne']
        linarith
      · have h1 : 1 ≤ X j - c * Y j := hunit
        show c < X j / Y j
        rw [lt_div_iff₀ hY0]
        linarith
  refine ⟨hA, ?_⟩
  constructor
  · rintro ⟨⟨x, y, hfit, hyj⟩, huniq⟩
    refine ⟨(hA .eq).mp ⟨x, y, hfit, hyj, huniq x y hfit hyj⟩, ?_, ?_⟩
    · intro h
      obtain ⟨x', y', hfit', hyj', hrel⟩ := (hA .lt).mpr h
      have h1 : x' j / y' j < c := hrel
      rw [huniq x' y' hfit' hyj'] at h1
      exact lt_irrefl _ h1
    · intro h
      obtain ⟨x', y', hfit', hyj', hrel⟩ := (hA .gt).mpr h
      have h1 : c < x' j / y' j := hrel
      rw [huniq x' y' hfit' hyj'] at h1
      exact lt_irrefl _ h1
  · rintro ⟨heq, hlt, hgt⟩
    obtain ⟨x, y, hfit, hyj, -⟩ := (hA .eq).mpr heq
    refine ⟨⟨x, y, hfit, hyj⟩, ?_⟩
    intro x' y' hfit' hyj'
    rcases lt_trichotomy (x' j / y' j) c with h | h | h
    · exact absurd ((hA .lt).mp ⟨x', y', hfit', hyj', h⟩) hlt
    · exact h
    · exact absurd ((hA .gt).mp ⟨x', y', hfit', hyj', h⟩) hgt
