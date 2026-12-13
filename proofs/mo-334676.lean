import OMAStatements.S_mo_334676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334676.main := by
  intro I D _ n p q c1deg V W virtualCycle evImage fund fund_type pairing pairing_type
    correspondence quantumCoeff i j x y hx hy
  have hcorr : ∀ d a b c, p a + p b + p c - (q a + q b + q c) ≠ 0 → correspondence d a b c = 0 := by
    intro d a b c hne
    apply Finset.sum_eq_zero
    intro z _
    rcases h : evImage d z with _ | ⟨w, e⟩
    · simp only [h]
    · simp only [h]
      have : fund (2 * n - c1deg d) w a b c = 0 := by
        by_contra hf
        obtain ⟨h1, h2⟩ := fund_type _ w a b c hf
        exact hne (by rw [h1, h2]; ring)
      rw [this, mul_zero]
  have hq : ∀ d, quantumCoeff x y d ∈ OMA.S_mo_334676.piece p q (i + j) := by
    intro d c hc
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    by_cases hxu : x u = 0
    · rw [hxu]; ring
    by_cases hyv : y v = 0
    · rw [hyv]; ring
    by_cases hua : pairing u a = 0
    · rw [hua]; ring
    by_cases hvb : pairing v b = 0
    · rw [hvb]; ring
    have e1 : p u - q u = i := by
      by_contra h; exact hxu (hx u h)
    have e2 : p v - q v = j := by
      by_contra h; exact hyv (hy v h)
    obtain ⟨f1, f2⟩ := pairing_type u a hua
    obtain ⟨g1, g2⟩ := pairing_type v b hvb
    rw [hcorr d a b c (fun h => hc (by omega))]
    ring
  refine ⟨hq, fun S t c hc => ?_⟩
  apply Finset.sum_eq_zero
  intro d _
  rw [hq d c hc, mul_zero]
