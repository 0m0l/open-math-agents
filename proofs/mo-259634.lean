import OMAStatements.S_mo_259634

open OMA.S_mo_259634
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_259634.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d g R _ h
    constructor
    · intro h'
      constructor <;> omega
    · intro ⟨hr, hg⟩
      omega
  · intro K _ _ P hd hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      by_contra! hn
      obtain ⟨hy, hder⟩ := hn
      have hp : P.eval x = 0 := by simpa [hy] using h.symm
      obtain ⟨a, b, hab⟩ := hs
      have hev := congrArg (Polynomial.eval x) hab
      simp [hp, hder] at hev
    · intro u hu
      letI := invertibleOfNonzero (inv_ne_zero hu)
      have h := eval₂_reverse_mul_pow (RingHom.id K) u⁻¹ P
      rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, hd, inv_pow] at h
      calc
        u ^ 8 * P.eval u⁻¹ = u ^ 8 * (P.reverse.eval u * (u ^ 8)⁻¹) := by rw [← h]
        _ = P.reverse.eval u := by
          rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
    · exact (coeff_zero_eq_eval_zero _).symm.trans (coeff_zero_reverse P)
    · apply leadingCoeff_ne_zero.mpr
      intro h
      simp [h] at hd
    · intro k hk
      refine ⟨2 - k, ?_⟩
      omega
  · intro g hg
    constructor
    · omega
    · intro k hk
      refine ⟨g - 1 - k, ?_⟩
      omega
  · intro K _ h2 h3
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro u v w
      simp [quadFam]
      ring
    · intro a b c h
      have ha : a = 0 := by simpa using h 1 0
      have hc : c = 0 := by simpa using h 0 1
      have hb : b = 0 := by simpa [ha, hc] using h 1 1
      exact ⟨ha, hb, hc⟩
    · intro u v w hn ⟨hu, hv, hw⟩
      have h6 : (6 : K) ≠ 0 := by
        rw [show (6 : K) = 2 * 3 by norm_num]
        exact mul_ne_zero h2 h3
      simp [h6, h3] at hu hv hw
      simp [hu, hv, hw] at hn
  · intro K _ h2 h3
    refine ⟨?_, ?_, ?_⟩
    · intro lam x h
      exact sub_eq_zero.mp h
    · intro s0 s1 t0 t1
      simp [quadFam]
      field_simp [h2]
      <;> ring
    · intro s0 s1 t0 t1 hs ht ⟨h0, h1, h2', h3', _⟩
      have combined : s0 = 0 ∨ t0 ^ 3 + t1 ^ 3 = 0 := by
        simpa [mul_eq_zero, h3] using h0
      have difference : s1 = 0 ∨ t1 ^ 3 - t0 ^ 3 = 0 := by
        simpa [mul_eq_zero, h3] using h1
      have ht0 : t0 ≠ 0 := by
        intro hz
        have ht1 := ht.resolve_left (not_not_intro hz)
        simp [hz, ht1] at combined difference
        exact (hs.resolve_left (not_not_intro combined)) difference
      have ht1 : t1 ≠ 0 := by
        intro hz
        simp [hz, ht0] at combined difference
        exact (hs.resolve_left (not_not_intro combined)) difference
      have hsub : s0 ^ 3 - s1 ^ 3 = 0 := by
        simpa [mul_eq_zero, h3, ht0] using h2'
      have hadd : s0 ^ 3 + s1 ^ 3 = 0 := by
        simpa [mul_eq_zero, h3, ht1] using h3'
      have hs0 : s0 = 0 := by
        have hz : (2 : K) * s0 ^ 3 = 0 := by linear_combination hsub + hadd
        simpa [h2] using hz
      simp [hs0] at hadd
      exact (hs.resolve_left (not_not_intro hs0)) hadd
  · norm_num [q1H0, q1H1, q1H2, p1H0, p1H1] <;> decide
