import OMAStatements.S_mo_295657
import Mathlib

-- Problem: mo-295657
-- Upstream: https://mathoverflow.net/questions/295657
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.coeff0_toLaurent {B : Type} [CommRing B] (f : Polynomial B) :
    (Polynomial.toLaurent f).coeff 0 = f.coeff 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  rw [show (0:ℤ) = Nat.castEmbedding 0 from rfl,
    Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  rfl

theorem OMA.part1 (B : Type) [CommRing B] (u : B) :
    OMA.S_mo_295657.HasFrame u ↔ u ^ 2 = 1 := by
  constructor
  · rintro ⟨f, g, hf, -, hfg, h0⟩
    have e := congrArg (fun p : LaurentPolynomial B => p.coeff 0) hfg
    simp only [LaurentPolynomial.invert_apply, neg_zero, OMA.coeff0_toLaurent] at e
    have hu : IsUnit (f.coeff 0) := by
      have := hf.map (Polynomial.constantCoeff (R := B))
      simpa using this
    rw [← e] at h0
    obtain ⟨v, hv⟩ := hu
    have : (1 : B) * f.coeff 0 = u ^ 2 * f.coeff 0 := by rw [one_mul]; exact h0
    rw [← hv] at this
    exact (v.isUnit.mul_left_inj.mp this).symm
  · intro h
    refine ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp [h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_295657.main := by
  refine ⟨OMA.part1, ?_⟩
  intro K _ hK
  intro A t I
  have h2 : (1 : A) + 1 = 0 := by
    have := congrArg (LaurentPolynomial.C (R := K)) hK
    simpa using this
  have key : (t - 1) ^ 2 = t ^ 2 - 1 := by
    have e : (t - 1) ^ 2 = t ^ 2 - 1 - (t - 1) * (1 + 1) := by ring
    rw [e, h2, mul_zero, sub_zero]
  have ht0 : t - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero, ← LaurentPolynomial.T_zero] at h
    have := congrArg (fun p : LaurentPolynomial K => p.coeff 0) h
    simp [t] at this
  refine ⟨inferInstance, LaurentPolynomial.isUnit_T 1, ?_, ?_, ?_⟩
  · intro J
    rw [OMA.part1, ← map_pow, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq,
      Ideal.span_singleton_le_iff_mem, key]
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h
    obtain ⟨q, hq⟩ := h
    have h1 : (t - 1) * (q * (t - 1)) = (t - 1) * 1 := by
      calc (t - 1) * (q * (t - 1)) = q * (t - 1) ^ 2 := by ring
        _ = t - 1 := hq
        _ = (t - 1) * 1 := (mul_one _).symm
    have h3 := mul_left_cancel₀ ht0 h1
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) h3
    simp [t] at this
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
