import OMAStatements.S_mo_309609
import Mathlib

/-!
With c = u(0) and w = c⁻¹ u (so w(0) = 1), the polynomial Y^2 - w has the simple root 1 modulo
(X), since 2 is a unit. The power series ring is (X)-adically complete, hence Henselian at (X),
so there is v with v^2 = w and v ≡ 1 mod X. Then u = c v^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hc
  obtain ⟨c, hcu⟩ : ∃ c, PowerSeries.constantCoeff u = c := ⟨_, rfl⟩
  rw [hcu] at hc ⊢
  let w : PowerSeries k := PowerSeries.C c⁻¹ * u
  have hw : PowerSeries.constantCoeff w = 1 := by simp [w, hcu, hc]
  let f : Polynomial (PowerSeries k) := Polynomial.X ^ 2 - Polynomial.C w
  have hmon : f.Monic := Polynomial.monic_X_pow_sub_C w (by norm_num)
  have h2u : IsUnit (2 : PowerSeries k) := by
    have := (Ne.isUnit h2).map (PowerSeries.C (R := k))
    rwa [map_ofNat] at this
  have hder : Polynomial.eval 1 (Polynomial.derivative f) = 2 := by
    simp [f, one_add_one_eq_two]
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hmon 1
    (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [f, hw])
    (by
      rw [hder]
      exact h2u.map _)
  have h0 : Polynomial.eval a f = 0 := ha
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h0
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at ha1
  refine ⟨a, ha1, ?_⟩
  rw [h0]
  show u = PowerSeries.C c * (PowerSeries.C c⁻¹ * u)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
