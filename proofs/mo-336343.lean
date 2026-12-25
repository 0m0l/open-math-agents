import OMAStatements.S_mo_336343
import Mathlib

open MvPolynomial OMA.S_mo_336343

private lemma isReduced_quot_iff_isRadical {R : Type} [CommRing R] (I : Ideal R) :
    IsReduced (R ⧸ I) ↔ I.IsRadical := by
  constructor
  · intro hred x ⟨n, hn⟩
    have h0 : (Ideal.Quotient.mk I x) ^ n = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn
    have hnil : IsNilpotent (Ideal.Quotient.mk I x) := ⟨n, h0⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hnil.eq_zero)
  · intro hrad
    refine ⟨fun q ⟨n, hn⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hrad ⟨n, hn⟩)

private lemma not_isRadical_span_pow {R : Type} [CommRing R] [IsDomain R] (f : R) (k : ℕ)
    (hf : f ≠ 0) (hnu : ¬ IsUnit f) (hk : 2 ≤ k) :
    ¬ (Ideal.span {f ^ k}).IsRadical := by
  intro hrad
  have hmem : f ∈ Ideal.span {f ^ k} := hrad ⟨k, Ideal.subset_span rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have hpow : f ^ k = f * f ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [hpow, mul_assoc] at hr
  have h1 : 1 = f ^ (k - 1) * r :=
    mul_left_cancel₀ hf (by rw [mul_one]; exact hr)
  have hf_dvd : f ∣ 1 := by
    refine ⟨f ^ (k - 2) * r, ?_⟩
    have hsplit : f ^ (k - 1) = f * f ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    rw [hsplit, mul_assoc] at h1
    exact h1
  exact hnu (isUnit_of_dvd_one hf_dvd)

theorem OMA.solution : type_of% @OMA.S_mo_336343.main := by
  refine ⟨fun R _ I => isReduced_quot_iff_isRadical I, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ f k hf hnu hk
    have hnr := not_isRadical_span_pow f k hf hnu hk
    exact ⟨hnr, fun hred => hnr ((isReduced_quot_iff_isRadical _).mp hred)⟩
  · intro K _ k hk
    have hnu : ¬ IsUnit (Polynomial.X : Polynomial K) := by
      rintro ⟨u, hu⟩
      have hev := congrArg (Polynomial.eval 0) (show (Polynomial.X : Polynomial K) * (u⁻¹ : (Polynomial K)ˣ) = 1 by
        rw [← hu]; exact Units.mul_inv u)
      simp at hev
    have hnr := not_isRadical_span_pow (Polynomial.X : Polynomial K) k Polynomial.X_ne_zero hnu hk
    exact fun hred => hnr ((isReduced_quot_iff_isRadical _).mp hred)
  · intro g h0_2p h0_K2p _ hrr
    exact ⟨by omega, fun hg2 => by omega⟩
  · intro K _ n k hn hk
    have hnu : ¬ IsUnit (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) := by
      rintro ⟨u, hu⟩
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : K)))
        (show (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) * (u⁻¹ : (MvPolynomial (Fin n) K)ˣ) = 1 by
          rw [← hu]; exact Units.mul_inv u)
      simp at hev
    have hnr := not_isRadical_span_pow (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) k
      (MvPolynomial.X_ne_zero _) hnu hk
    exact ⟨hnr, fun hred => hnr ((isReduced_quot_iff_isRadical _).mp hred)⟩
  · intro R _ p hp
    have hrad : (Ideal.span {p}).IsRadical := by
      intro x ⟨n, hn⟩
      rw [Ideal.mem_span_singleton] at hn ⊢
      exact hp.dvd_of_dvd_pow hn
    exact ⟨hrad, (isReduced_quot_iff_isRadical _).mpr hrad⟩
