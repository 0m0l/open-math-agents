import OMAStatements.S_mo_280794
import Mathlib
open OMA.S_mo_280794

/-- Direct algebra: field_simp/ring identities, coefficient comparison at ρ = 0, 1, and induction for the hypergeometric recurrence. -/
theorem OMA.solution : type_of% @OMA.S_mo_280794.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ y1 y1' y1'' y2 y2' y2'' hW
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [wronskianP, wronskianQ]
      field_simp
      unfold wronskian
      ring
    · simp only [wronskianP, wronskianQ]
      field_simp
      unfold wronskian
      ring
    · intro p q h1 h2
      constructor
      · simp only [wronskianP]
        rw [eq_div_iff hW]
        unfold wronskian
        linear_combination y1 * h2 - y2 * h1
      · simp only [wronskianQ]
        rw [eq_div_iff hW]
        unfold wronskian
        linear_combination y2' * h1 - y1' * h2
    · intro A B C D hdet
      have hW' : wronskian (A * y1 + B * y2) (A * y1' + B * y2')
          (C * y1 + D * y2) (C * y1' + D * y2') = (A * D - B * C) * wronskian y1 y1' y2 y2' := by
        unfold wronskian; ring
      refine ⟨hW', ?_, ?_⟩
      · simp only [wronskianP]
        rw [hW', div_eq_div_iff (mul_ne_zero hdet hW) hW]
        ring
      · simp only [wronskianQ]
        rw [hW', div_eq_div_iff (mul_ne_zero hdet hW) hW]
        ring
  · intro K _ _ α0 β0 α1 β1 αi βi A0 A1 B0 B1 C hA hB hI
    simp only [indicialPoly] at hA hB hI
    have a0 := hA 0
    have a1 := hA 1
    have b0 := hB 0
    have b1 := hB 1
    have i0 := hI 0
    have i1 := hI 1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (i1 - i0) + (a1 - a0) + (b1 - b0)
    · linear_combination a1 - a0
    · linear_combination b1 - b0
    · linear_combination a0
    · linear_combination b0
    · linear_combination i0 - a0 - b0
  · intro K _ α0 β0 α1 β1 αi βi z u u' u'' hsum hz hz1
    have hb : βi = 1 - α0 - β0 - α1 - β1 - αi := by linear_combination hsum
    subst hb
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [gaugeLogDeriv, gaugeLogDeriv', riemannP, riemannQ]
    field_simp
    ring
  · intro K _ _ a b c hc
    have hn1 : ∀ n : ℕ, ((n + 1 : ℕ) : K) ≠ 0 := fun n => by rw [Nat.cast_ne_zero]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      have h1 := hc n
      have h2 := hn1 n
      simp only [gaussOpCoeff, hypCoeff]
      field_simp
      ring
    · intro n
      induction n with
      | zero => simp [hypCoeff, pochhammer]
      | succ n ih =>
        have h1 := hc n
        have h2 := hn1 n
        calc hypCoeff a b c (n + 1) * pochhammer c (n + 1) * (((n + 1).factorial : ℕ) : K)
            = (hypCoeff a b c n * pochhammer c n * ((n.factorial : ℕ) : K)) *
                ((a + (n : K)) * (b + (n : K))) := by
              simp only [hypCoeff, pochhammer, Nat.factorial_succ, Nat.cast_mul]
              field_simp
          _ = pochhammer a (n + 1) * pochhammer b (n + 1) := by
              rw [ih]; simp only [pochhammer]; ring
    · intro v hv n
      induction n with
      | zero => simp [hypCoeff]
      | succ n ih =>
        have h := hv n
        unfold gaussOpCoeff at h
        have hY : (c + (n : K)) * ((n + 1 : ℕ) : K) ≠ 0 := mul_ne_zero (hc n) (hn1 n)
        simp only [hypCoeff]
        rw [show v 0 * (hypCoeff a b c n * ((a + (n : K)) * (b + (n : K))) /
              ((c + (n : K)) * ((n + 1 : ℕ) : K))) =
              (v 0 * hypCoeff a b c n) * ((a + (n : K)) * (b + (n : K))) /
              ((c + (n : K)) * ((n + 1 : ℕ) : K)) by ring, ← ih, eq_div_iff hY]
        linear_combination h
    · intro α0 β0 α1 β1 αi βi ha hb hc'
      subst ha hb hc'
      refine ⟨by ring, by ring, by ring⟩
  · intro K _ α0 β0 α1 β1 αi βi z hz hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz2 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    simp only [riemannP, riemannQ]
    have e : (1:K) - z - 1 = -z := by ring
    rw [e]
    constructor
    · field_simp
      ring
    · field_simp
      ring
