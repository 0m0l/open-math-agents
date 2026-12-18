import OMAStatements.S_mo_515626

-- Credit: @bigdegenenergy
namespace OMA.R_mo_515626_R1

open Filter PowerSeries
open OMA.S_mo_515626 renaming multiplicity → hilbertMultiplicity

/-- Eventual polynomial coefficients give a rational series with the prescribed denominator. -/
def H1 : Prop :=
  ∀ (F : PowerSeries ℚ) (P : Polynomial ℚ),
    (∀ᶠ n : ℕ in atTop, coeff n F = P.eval (n : ℚ)) →
      ∃ p : Polynomial ℚ,
        F = (p : PowerSeries ℚ) * (invOneSubPow ℚ (P.natDegree + 1)).val

/-- Multiplication by the geometric series takes partial sums. -/
def H2 : Prop :=
  ∀ (F : PowerSeries ℚ) (n : ℕ),
    coeff n (F * (invOneSubPow ℚ 1).val) = ∑ i ∈ Finset.range (n + 1), coeff i F

/-- Degree bound and top coefficient of the polynomial attached to a numerator. -/
def H3 : Prop :=
  ∀ (u : Polynomial ℚ) (d : ℕ),
    (u.hilbertPoly (d + 1)).natDegree ≤ d ∧
      (u.hilbertPoly (d + 1)).coeff d = u.eval 1 / (d.factorial : ℚ)

section

private theorem identify {F : PowerSeries ℚ} {P p : Polynomial ℚ} {e : ℕ}
    (hF : F = (p : PowerSeries ℚ) * (invOneSubPow ℚ e).val)
    (h : ∀ᶠ n : ℕ in atTop, coeff n F = P.eval (n : ℚ)) :
    P = p.hilbertPoly e := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval N
    (fun n hn => hF ▸ hN n hn.le)

private theorem cancel_unit_right (F G : PowerSeries ℚ) (u : (PowerSeries ℚ)ˣ)
    (h : F * u.val = G * u.val) : F = G := by
  simpa only [mul_assoc, Units.val_inv, mul_one] using
    congrArg (fun T : PowerSeries ℚ => T * u.inv) h

private theorem input_num (h1 : H1) (h2 : H2) (h3 : H3) (a : ℕ → ℕ)
    (P : Polynomial ℚ)
    (hP : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      ∑ i ∈ Finset.range (n + 1), (a i : ℚ)) :
    ∃ p : Polynomial ℚ,
      mk (fun i => (a i : ℚ)) = (p : PowerSeries ℚ) * (invOneSubPow ℚ P.natDegree).val ∧
      p.eval 1 = hilbertMultiplicity P := by
  let A : PowerSeries ℚ := mk fun i => (a i : ℚ)
  let U := (invOneSubPow ℚ 1).val
  have h : ∀ᶠ n : ℕ in atTop, coeff n (A * U) = P.eval (n : ℚ) := by
    filter_upwards [hP] with n hn
    change coeff n (A * (invOneSubPow ℚ 1).val) = _
    rw [h2 A n]
    simpa only [A, coeff_mk] using hn.symm
  obtain ⟨p, hp⟩ := h1 (A * U) P h
  have hP' := identify hp h
  have hc := (h3 p P.natDegree).2
  rw [← hP', Polynomial.coeff_natDegree] at hc
  refine ⟨p, cancel_unit_right _ _ (invOneSubPow ℚ 1) ?_, ?_⟩
  · simpa only [invOneSubPow_add, Units.val_mul, ← mul_assoc] using hp
  · have hf : (P.natDegree.factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero P.natDegree
    rw [hilbertMultiplicity, mul_comm, hc, div_mul_cancel₀ _ hf]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_515626.main := by
  intro h1 h2 h3 a b P Q R hP0 hQ0 _ hP hQ hR
  obtain ⟨p, hp, hp1⟩ := input_num h1 h2 h3 a P hP
  obtain ⟨q, hq, hq1⟩ := input_num h1 h2 h3 b Q hQ
  let A : PowerSeries ℚ := mk fun i => (a i : ℚ)
  let B : PowerSeries ℚ := mk fun j => (b j : ℚ)
  let F := A * B * (invOneSubPow ℚ 1).val
  have he : ∀ᶠ n : ℕ in atTop, coeff n F = R.eval (n : ℚ) := by
    filter_upwards [hR] with n hn
    change coeff n (A * B * (invOneSubPow ℚ 1).val) = _
    rw [h2 (A * B) n]
    simpa only [A, B, coeff_mul, coeff_mk] using hn.symm
  have hF : F = (↑(p * q) : PowerSeries ℚ) *
      (invOneSubPow ℚ (P.natDegree + Q.natDegree + 1)).val := by
    dsimp only [F, A, B]
    rw [hp, hq, Polynomial.coe_mul, invOneSubPow_add, invOneSubPow_add]
    simp only [Units.val_mul]
    ac_rfl
  have hRh := identify hF he
  let d := P.natDegree + Q.natDegree
  have ⟨hd, hc⟩ := h3 (p * q) d
  rw [← hRh] at hd hc
  rw [Polynomial.eval_mul, hp1, hq1] at hc
  have hmult : ∀ S : Polynomial ℚ, S ≠ 0 → hilbertMultiplicity S ≠ 0 := by
    intro S hS
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero S.natDegree)
      (Polynomial.leadingCoeff_ne_zero.mpr hS)
  have hf : (d.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero d
  have hn := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd
    (hc ▸ div_ne_zero (mul_ne_zero (hmult P hP0) (hmult Q hQ0)) hf)
  refine ⟨hn, ?_⟩
  rw [hilbertMultiplicity, Polynomial.leadingCoeff, hn, hc, mul_comm,
    div_mul_cancel₀ _ hf]

end

section

open Polynomial

private theorem numerator_surjective (d : ℕ) (P : Polynomial ℚ)
    (hP : P.degree < (d : WithBot ℕ)) : ∃ u : Polynomial ℚ, u.hilbertPoly d = P := by
  induction d generalizing P with
  | zero =>
      have hp : P = 0 := by
        ext m
        rw [(degree_lt_iff_coeff_zero P 0).mp hP m (Nat.zero_le m), coeff_zero]
      exact ⟨0, by simp [hp, hilbertPoly_zero_left]⟩
  | succ d ih =>
      let c := P.coeff d * (d.factorial : ℚ)
      let T := preHilbertPoly ℚ d 0
      have ht : hilbertPoly (1 : Polynomial ℚ) (d + 1) = T := by
        simpa only [pow_zero, T] using (hilbertPoly_X_pow_succ (F := ℚ) d 0)
      have hD : (P - c • T).degree < (d : WithBot ℕ) := by
        apply (degree_lt_iff_coeff_zero _ _).mpr
        intro m hm
        rw [coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases hm.eq_or_lt with hm' | hlt
        · subst m
          have hf : (d.factorial : ℚ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero d
          rw [show T.coeff d = (d.factorial : ℚ)⁻¹ from coeff_preHilbertPoly_self ℚ d 0]
          simp [c, mul_assoc, hf]
        · have hPz := (degree_lt_iff_coeff_zero P (d + 1)).mp hP m (by omega)
          have htz : T.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
            (by simpa only [T, natDegree_preHilbertPoly] using hlt)
          rw [hPz, htz, mul_zero, sub_zero]
      obtain ⟨u, hu⟩ := ih _ hD
      refine ⟨u * (1 - Polynomial.X) + c • 1, ?_⟩
      rw [hilbertPoly_add_left, hilbertPoly_mul_one_sub_succ, hilbertPoly_smul, ht, hu,
        sub_add_cancel]

private theorem verify_H1 : H1 := by
  intro F P h
  let e := P.natDegree + 1
  have he : P.degree < (e : WithBot ℕ) :=
    P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  obtain ⟨u, hu⟩ := numerator_surjective e P he
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let V := (u : PowerSeries ℚ) * (invOneSubPow ℚ e).val
  let D := F - V
  let K := max N (u.natDegree + 1)
  have hD : ∀ n ≥ K, PowerSeries.coeff n D = 0 := by
    intro n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hnu : u.natDegree < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)
    simp only [D, V, map_sub, hN n hnN, coeff_mul_invOneSubPow_eq_hilbertPoly_eval e hnu, hu,
      sub_self]
  let t := trunc K D
  have ht : (t : PowerSeries ℚ) = D := by
    apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · exact (hD n (Nat.le_of_not_gt hn)).symm
  have hinv : (1 - PowerSeries.X : PowerSeries ℚ) ^ e * (invOneSubPow ℚ e).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val]
  refine ⟨u + t * (1 - Polynomial.X) ^ e, ?_⟩
  change F = _ * (invOneSubPow ℚ e).val
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, add_mul, mul_assoc (t : PowerSeries ℚ), hinv, mul_one, ht]
  change F = V + (F - V)
  rw [add_comm, sub_add_cancel]

private theorem verify_H2 : H2 := by
  intro F n
  simp only [PowerSeries.coeff_mul, invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => PowerSeries.coeff i F) n

private theorem verify_H3 : H3 := by
  intro u d
  constructor
  · rw [hilbertPoly_succ]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_smul_le _ _).trans (natDegree_preHilbertPoly ℚ d i).le
  · rw [hilbertPoly_succ, eval_eq_sum]
    simp only [finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, coeff_preHilbertPoly_self, sum_def,
      one_pow, mul_one, Finset.sum_mul, div_eq_mul_inv]

end

end OMA.R_mo_515626_R1
