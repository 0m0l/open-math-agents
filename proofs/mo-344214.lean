import OMAStatements.S_mo_344214

-- Credit: @mjkang-estrella

open PowerSeries OMA.S_mo_344214

namespace OMA.P_mo_344214

lemma coe_expand' (k : Type*) [CommRing k] (P : Polynomial k) (p : ℕ) (hp : p ≠ 0) :
  PowerSeries.expand p hp (P : PowerSeries k) = ((Polynomial.expand k p P : Polynomial k) : PowerSeries k) := by
  have : (PowerSeries.expand p hp).comp (Polynomial.coeToPowerSeries.algHom k) =
      (Polynomial.coeToPowerSeries.algHom k).comp (Polynomial.expand k p) := by
    apply Polynomial.algHom_ext
    simp [Polynomial.coeToPowerSeries.algHom_apply, expand_X]
  have h := congrArg (fun f => f P) this
  simpa [Polynomial.coeToPowerSeries.algHom_apply] using h

/-- In `k[[u]]`, `g ^ p = expand p (map frob g)`. -/
lemma pow_char_eq (p : ℕ) [hp : Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    (g : PowerSeries k) :
    g ^ p = PowerSeries.expand p hp.out.ne_zero (PowerSeries.map (frobenius k p) g) := by
  have : CharP (PowerSeries k) p :=
    charP_of_injective_algebraMap (R := k) (A := PowerSeries k)
      (fun a b hab => by simpa using congrArg (coeff 0) hab) p
  ext n
  set N := n + 1
  obtain ⟨h, hh⟩ : (X : PowerSeries k) ^ N ∣ g - (trunc N g : PowerSeries k) := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [coeff_trunc, hm]
  have hg : g = (trunc N g : PowerSeries k) + X ^ N * h := by rw [← hh]; ring
  set P := trunc N g
  have hP : (P : PowerSeries k) ^ p =
      PowerSeries.expand p hp.out.ne_zero (PowerSeries.map (frobenius k p) (P : PowerSeries k)) := by
    rw [← Polynomial.coe_pow, ← Polynomial.map_frobenius_expand p P, Polynomial.map_expand,
      ← coe_expand' k _ p hp.out.ne_zero]
    congr 1
    ext m
    simp
  have hNp : n < N * p := by
    have := hp.out.two_le; show n < (n+1) * p; nlinarith
  have e1 : coeff n (((X : PowerSeries k) ^ N * h) ^ p) = 0 := by
    rw [mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (by omega)]
  have e2 : coeff n (PowerSeries.expand p hp.out.ne_zero
      (PowerSeries.map (frobenius k p) ((X : PowerSeries k) ^ N * h))) = 0 := by
    rw [map_mul, map_mul, map_pow, map_pow, map_X, expand_X, ← pow_mul, mul_comm p N,
      coeff_X_pow_mul', if_neg (by omega)]
  rw [hg, add_pow_char, map_add, map_add, map_add, map_add, hP, e1, e2]

end OMA.P_mo_344214

open OMA.P_mo_344214 in
theorem OMA.solution : type_of% @OMA.S_mo_344214.main := by
  intro p hp k _ _ _
  refine ⟨fun f g hfg => ?_, fun f => ?_⟩
  · refine PowerSeries.ext fun n => ?_
    have := congrArg (coeff (p * n)) hfg
    simp only [phi, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coeff_expand_mul, coeff_map] at this
    exact (WittVector.frobenius_bijective p k).injective this
  · set g := f ^ p - phi p k f
    have hcomm : (WittVector.constantCoeff : WittVector p k →+* k).comp WittVector.frobenius =
        (frobenius k p).comp WittVector.constantCoeff := by
      ext x
      simp [WittVector.coeff_frobenius_charP, frobenius_def]
    have hψ : PowerSeries.map (WittVector.constantCoeff : WittVector p k →+* k) g = 0 := by
      simp only [g, phi, map_sub, map_pow, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_expand]
      have hm : PowerSeries.map (WittVector.constantCoeff : WittVector p k →+* k)
          (PowerSeries.map WittVector.frobenius f) =
          PowerSeries.map (frobenius k p) (PowerSeries.map WittVector.constantCoeff f) := by
        refine PowerSeries.ext fun n => ?_
        simp only [coeff_map]
        exact RingHom.congr_fun hcomm _
      rw [hm, pow_char_eq p k, sub_self]
    have hc : ∀ n, ∃ c : WittVector p k, coeff n g = c * p := by
      intro n
      have h0 : coeff n g ∈ RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) := by
        have := congrArg (coeff n) hψ
        simpa [coeff_map] using this
      rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at h0
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, hc.symm⟩
    choose c hc using hc
    rw [Ideal.mem_span_singleton']
    refine ⟨PowerSeries.mk c, ?_⟩
    ext n
    rw [← map_natCast (C (R := WittVector p k)), mul_comm, coeff_C_mul, coeff_mk, hc, mul_comm]
