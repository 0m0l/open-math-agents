import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1

-- Step Transcendental.pi_pow_exp_transcendental.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Transcendental.pi_pow_exp_transcendental.R1.H2.R1.H1`

Proves both parts of the integer-polynomial reduction for Schanuel's conjecture (`n = 3`):
1. **Integer linear independence**: specializes `Fintype.linearIndependent_iff.mp` to the rational
   coefficients `fun i => (c i : ℚ)`, using `Rat.smul_def` and `Int.cast_injective`.
2. **Denominator clearing & transcendence degree**: given `f : Fin 3 → Fin 6` such that
   `u = Fin.append z (Complex.exp ∘ z) ∘ f` satisfies no nonzero polynomial in `MvPolynomial (Fin 3) ℤ`:
   - For any `P : MvPolynomial (Fin 3) ℚ` with `MvPolynomial.aeval u P = 0`, multiplying by the
     common denominator `D = ∏ m ∈ P.support, (P.coeff m).den > 0` yields `Q : MvPolynomial (Fin 3) ℤ`
     whose image under `MvPolynomial.map (Int.castRingHom ℚ)` equals `C (D : ℚ) * P`.
   - Hence `MvPolynomial.aeval u Q = (D : ℂ) * MvPolynomial.aeval u P = 0`, forcing `Q = 0` and
     thus `P = 0`, proving `AlgebraicIndependent ℚ u`.
   - Lifting `u` into `L := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))`
     via `Fin.addCases` gives `AlgebraicIndependent ℚ w` (`w : Fin 3 → L`), and
     `AlgebraicIndependent.cardinalMk_le_trdeg` yields `((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ L`.
-/

namespace OMA.Schanuel3IntPolyH1

open IntermediateField
open scoped Classical

private lemma int_linear_indep_of_rat (z : Fin 3 → ℂ) (hz : LinearIndependent ℚ z) :
    ∀ c : Fin 3 → ℤ, (∑ i : Fin 3, (c i : ℂ) * z i) = 0 → ∀ i : Fin 3, c i = 0 := by
  intro c hc i
  have hq : (∑ j : Fin 3, (c j : ℚ) • z j) = 0 := by
    have hsmul : ∀ j : Fin 3, (c j : ℚ) • z j = (c j : ℂ) * z j := fun j => by
      rw [Rat.smul_def]
      push_cast
      rfl
    simpa only [hsmul] using hc
  have h0 : (c i : ℚ) = 0 := Fintype.linearIndependent_iff.mp hz (fun j => (c j : ℚ)) hq i
  exact_mod_cast h0

private lemma append_mem_union (z : Fin 3 → ℂ) (j : Fin 6) :
    Fin.append z (Complex.exp ∘ z) j ∈ Set.range z ∪ Set.range (Complex.exp ∘ z) := by
  have hj : j.val < 3 ∨ 3 ≤ j.val := lt_or_ge j.val 3
  rcases hj with hlt | hge
  · left
    refine ⟨⟨j.val, hlt⟩, ?_⟩
    have hcast : j = Fin.castAdd 3 ⟨j.val, hlt⟩ := Fin.ext rfl
    conv_rhs => rw [hcast]
    rw [Fin.append_left]
  · right
    have hjlt := j.isLt
    refine ⟨⟨j.val - 3, by omega⟩, ?_⟩
    have hnat : j = Fin.natAdd 3 (⟨j.val - 3, by omega⟩ : Fin 3) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    conv_rhs => rw [hnat]
    rw [Fin.append_right]

private lemma algebraicIndependent_rat_of_int {u : Fin 3 → ℂ}
    (hint : ∀ P : MvPolynomial (Fin 3) ℤ, MvPolynomial.aeval u P = 0 → P = 0) :
    AlgebraicIndependent ℚ u := by
  rw [algebraicIndependent_iff]
  intro P hP
  let D : ℕ := ∏ m ∈ P.support, (P.coeff m).den
  have hD_pos : 0 < D := Finset.prod_pos fun m _ => (P.coeff m).den_pos
  have hD_ne0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let Q : MvPolynomial (Fin 3) ℤ :=
    ∑ m ∈ P.support,
      MvPolynomial.monomial m ((P.coeff m).num * ((D / (P.coeff m).den : ℕ) : ℤ))
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) Q = MvPolynomial.C (D : ℚ) * P := by
    dsimp only [Q]
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    have hdvd : (P.coeff m).den ∣ D := Finset.dvd_prod_of_mem _ hm
    have hmul_den : ((P.coeff m).den : ℚ) * ((D / (P.coeff m).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hq_eq : ((P.coeff m).num : ℚ) = (P.coeff m) * ((P.coeff m).den : ℚ) := by
      have hden_ne : ((P.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff m).den_ne_zero
      have hnd := Rat.num_div_den (P.coeff m)
      field_simp [hden_ne] at hnd ⊢
      linarith
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    calc ((P.coeff m).num : ℚ) * ((D / (P.coeff m).den : ℕ) : ℚ)
        = (P.coeff m * ((P.coeff m).den : ℚ)) * ((D / (P.coeff m).den : ℕ) : ℚ) := by rw [hq_eq]
      _ = P.coeff m * (((P.coeff m).den : ℚ) * ((D / (P.coeff m).den : ℕ) : ℚ)) := by ring
      _ = (D : ℚ) * P.coeff m := by rw [hmul_den, mul_comm]
  have haeval_eq : MvPolynomial.aeval u Q =
      MvPolynomial.aeval u (MvPolynomial.map (Int.castRingHom ℚ) Q) := by
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext
      simp
    change MvPolynomial.eval₂ (Int.castRingHom ℂ) u Q =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) u (MvPolynomial.map (Int.castRingHom ℚ) Q)
    rw [MvPolynomial.eval₂_map, hcomp]
  have hQ0 : Q = 0 := by
    apply hint Q
    rw [haeval_eq, hmap, map_mul, hP, mul_zero]
  have hCP : MvPolynomial.C (D : ℚ) * P = 0 := by
    rw [← hmap, hQ0, map_zero]
  have hC_ne0 : (MvPolynomial.C (D : ℚ) : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (MvPolynomial.coeff 0) h0
    rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.coeff_zero] at hcoeff
    exact hD_ne0 hcoeff
  exact (mul_eq_zero.mp hCP).resolve_left hC_ne0

private lemma trdeg_ge_three_of_int_indep (z : Fin 3 → ℂ)
    (h : ∃ f : Fin 3 → Fin 6, ∀ P : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P = 0 → P = 0) :
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := by
  obtain ⟨f, hf⟩ := h
  set L := adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))
  let w : Fin 3 → L := fun i =>
    ⟨Fin.append z (Complex.exp ∘ z) (f i), subset_adjoin ℚ _ (append_mem_union z (f i))⟩
  have hindC : AlgebraicIndependent ℚ (Fin.append z (Complex.exp ∘ z) ∘ f) :=
    algebraicIndependent_rat_of_int hf
  have hindL : AlgebraicIndependent ℚ w := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp hindC P
    have hval : (L.val : L →ₐ[ℚ] ℂ) (MvPolynomial.aeval w P) =
        MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P :=
      MvPolynomial.comp_aeval_apply (f := w) L.val P
    rw [← hval, hP, map_zero]
  have hle := hindL.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hle
  exact hle

end OMA.Schanuel3IntPolyH1

open OMA.Schanuel3IntPolyH1 in
theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1.H1 :=
  ⟨int_linear_indep_of_rat, trdeg_ge_three_of_int_indep⟩
