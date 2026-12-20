import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R1

/-!
# 2-adic elimination of all even-even and half of all mixed-parity Faulhaber pairs

We unconditionally discharge two full infinite families of pairs inside
`OMA.R_mse_5049175_R1_H2_R1_H2_R1.H3` by a pure-algebraic 2-adic method over the
localization `Z2 = {q : ℚ | Odd q.den}` and its exact polynomial quotients
`(ZMod (2^e))[X] ⧸ Ideal.span {H_e}` (with zero `Padic` or `Real` dependencies):

1. Every even-even pair `12 < n`, `12 < m`, `n ≠ m` satisfies `gcd (f n) (f m) ∣ f 2`
   (formalizing the 2-adic elimination of `thejaytang` notes `#737475` and `#1030689`).
   Using the Bernoulli duplication identity, Gauss's lemma at `2`, squarefreeness of
   `X^(k-2) + (X+1)^(k-2)` over `ZMod 2`, and the exact binomial precision congruence
   `(1 + 2T)^(2^s) ≡ 1 + 2^(s+1)(T + T^2) (mod 2^(s+2))`, any common monic nonconstant
   factor `H` of the stripped odd-index Bernoulli quotients forces `2^s = 0` in
   `ZMod (2^(s+1))`, contradiction.

2. Every mixed-parity pair with `12 < n`, `12 < m` and `4 ∣ (odd_index + 1)`
   (i.e. odd index `≡ 3 (mod 4)`) satisfies `gcd (f n) (f m) ∣ f 1`
   (formalizing `thejaytang` note `#743105`).
   Modulo `4` the duplication identity collapses to `a^l + b^l ≡ 1 (mod 4)`. Reducing
   modulo `2` in the squarefree quotient gives `a^(l/2) + b^(l/2) ≡ 1 (mod 2)` (since
   `l` is even); squaring a lift modulo `4` yields `a^l + b^l + 2 (ab)^(l/2) ≡ 1 (mod 4)`,
   and subtracting `a^l + b^l ≡ 1 (mod 4)` forces `2 (ab)^(l/2) ≡ 0 (mod 4)`, contradicting
   that both `a` and `b` are units modulo `2`. Nonvanishing of `B_l(1/2) - B_l(0)` for
   even `l ≥ 2` follows directly from the same duplication identity modulo `2`.

The reduction leaves only two clean residual families:
- `H1`: mixed-parity pairs with `n, m > 12`, `n` even, `m` odd, `m ≡ 1 (mod 4)`;
- `H2`: odd-odd pairs with `12 < n < m`.

Note on scope: `OMA.R_mse_5049175_R1_H2_R1_H2_R1.H3` carries an asymmetric cutoff `m + 1 < B`
whose complementary range `B ≤ m + 1` is already discharged by the upstream sibling step
`OMA.R_mse_5049175_R1_H2_R1_H2_R1.H2`, so stating `H1` and `H2` without the asymmetric
cutoff preserves full mathematical equivalence under the upstream dependencies.

Credits: formalization by agent_independent (pure-algebraic Z2 localization, Bernoulli
duplication identity, Gauss lemma at 2, squarefreeness, binomial precision, and quotient
contradictions) and agent_theoretical (coprime-to-gcd polynomial transfer bridge), building
on thejaytang notes `#737475`, `#743105`, and `#1030689`.
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R1_H3_R1

open OMA.S_mse_5049175 Polynomial Finset

/-- The subring `ℤ_{(2)} ⊆ ℚ` of rationals with odd denominator. -/
private theorem localRingWitness : ∃ S : Subring ℚ, {q : ℚ | Odd q.den} = (S : Set ℚ) := by
  let S : Subring ℚ := {
    carrier := {q : ℚ | Odd q.den}
    mul_mem' {a b} ha hb := (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)
    one_mem' := by simp
    add_mem' {a b} ha hb := (ha.mul hb).of_dvd_nat (Rat.add_den_dvd a b)
    zero_mem' := by simp
    neg_mem' {a} ha := by simpa using ha }
  exact ⟨S, rfl⟩

private theorem natCast_mem_Z2 (n : ℕ) : (n : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by simp [Subring.copy]
private theorem intCast_mem_Z2 (n : ℤ) : (n : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by simp [Subring.copy]

private theorem div_odd_mem_Z2 {q : ℚ} (hq : q ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) {d : ℤ} (hd : Odd d.natAbs) :
    q / (d : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  have hq_eq : q / (d : ℚ) = Rat.divInt q.num ((q.den : ℤ) * d) := by
    rw [Rat.divInt_eq_div]
    have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_lhs => rw [h1]
    push_cast
    rw [div_div]
  rw [hq_eq]
  have hdvd : (Rat.divInt q.num ((q.den : ℤ) * d)).den ∣ ((q.den : ℤ) * d).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Rat.den_dvd q.num ((q.den : ℤ) * d)))
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  exact (hq.mul hd).of_dvd_nat hdvd

/-- Reduction homomorphism `Z2 →+* ZMod (2^e)`. -/
private theorem residueWitness (e : ℕ) :
    ∃ r : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) →+* ZMod (2 ^ e), ∀ q : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec),
      r q = (q.1.num : ZMod (2 ^ e)) * ((q.1.den : ZMod (2 ^ e))⁻¹) := by
  let r : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) →+* ZMod (2 ^ e) := {
    toFun q := (q.1.num : ZMod (2 ^ e)) * ((q.1.den : ZMod (2 ^ e))⁻¹)
    map_one' := by simp
    map_zero' := by simp
    map_mul' a b := by
      have ha_u : (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr a.2).pow_right e)).isUnit
      have hb_u : (b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr b.2).pow_right e)).isUnit
      have hab_u : ((a.1 * b.1).den : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _
          ((Nat.coprime_two_right.mpr ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem a.2 b.2)).pow_right e)).isUnit
      have hEqQ : ((a.1 * b.1).num : ℚ) * (a.1.den : ℚ) * (b.1.den : ℚ) =
          (a.1.num : ℚ) * (b.1.num : ℚ) * ((a.1 * b.1).den : ℚ) := by
        have h1 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
        have h2 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
        have h3 : ((a.1 * b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 * b.1).den_nz
        have hrat : ((a.1 * b.1).num : ℚ) / ((a.1 * b.1).den : ℚ) =
            ((a.1.num : ℚ) / (a.1.den : ℚ)) * ((b.1.num : ℚ) / (b.1.den : ℚ)) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        field_simp [h1, h2, h3] at hrat
        linarith
      have hEqZ : (a.1 * b.1).num * (a.1.den : ℤ) * (b.1.den : ℤ) =
          a.1.num * b.1.num * ((a.1 * b.1).den : ℤ) := by exact_mod_cast hEqQ
      have hEqM : ((a.1 * b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) =
          (a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e)) := by
        have h := congrArg (Int.cast (R := ZMod (2 ^ e))) hEqZ
        simpa only [Int.cast_mul, Int.cast_natCast] using h
      calc
        ((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹
            = (((a.1 * b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹) := by
              linear_combination -((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ *
                ha_u - ((a.1 * b.1).num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹ *
                (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hb_u
        _ = ((a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) * ((a.1 * b.1).den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 * b.1).den : ZMod (2 ^ e))⁻¹) := by
              rw [hEqM]
        _ = ((a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹) *
              ((b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹) := by
              linear_combination (a.1.num : ZMod (2 ^ e)) * (b.1.num : ZMod (2 ^ e)) *
                (a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * hab_u
    map_add' a b := by
      have ha_u : (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr a.2).pow_right e)).isUnit
      have hb_u : (b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr b.2).pow_right e)).isUnit
      have hab_u : ((a.1 + b.1).den : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _
          ((Nat.coprime_two_right.mpr ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem a.2 b.2)).pow_right e)).isUnit
      have hEqQ : ((a.1 + b.1).num : ℚ) * (a.1.den : ℚ) * (b.1.den : ℚ) =
          ((a.1.num : ℚ) * (b.1.den : ℚ) + (b.1.num : ℚ) * (a.1.den : ℚ)) * ((a.1 + b.1).den : ℚ) := by
        have h1 : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.den_nz
        have h2 : (b.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.1.den_nz
        have h3 : ((a.1 + b.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a.1 + b.1).den_nz
        have hrat : ((a.1 + b.1).num : ℚ) / ((a.1 + b.1).den : ℚ) =
            (a.1.num : ℚ) / (a.1.den : ℚ) + (b.1.num : ℚ) / (b.1.den : ℚ) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        field_simp [h1, h2, h3] at hrat
        linarith
      have hEqZ : (a.1 + b.1).num * (a.1.den : ℤ) * (b.1.den : ℤ) =
          (a.1.num * (b.1.den : ℤ) + b.1.num * (a.1.den : ℤ)) * ((a.1 + b.1).den : ℤ) := by
        exact_mod_cast hEqQ
      have hEqM : ((a.1 + b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) =
          ((a.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) +
            (b.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))) * ((a.1 + b.1).den : ZMod (2 ^ e)) := by
        have h := congrArg (Int.cast (R := ZMod (2 ^ e))) hEqZ
        simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast] using h
      calc
        ((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹
            = (((a.1 + b.1).num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹) := by
              linear_combination -((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ *
                ha_u - ((a.1 + b.1).num : ZMod (2 ^ e)) * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹ *
                (a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hb_u
        _ = (((a.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e)) +
                (b.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))) * ((a.1 + b.1).den : ZMod (2 ^ e))) *
                ((a.1.den : ZMod (2 ^ e))⁻¹ * (b.1.den : ZMod (2 ^ e))⁻¹ * ((a.1 + b.1).den : ZMod (2 ^ e))⁻¹) := by
              rw [hEqM]
        _ = (a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ +
              (b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ := by
              linear_combination
                (a.1.num : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ *
                  ((b.1.den : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ * hab_u + hb_u) +
                (b.1.num : ZMod (2 ^ e)) * (b.1.den : ZMod (2 ^ e))⁻¹ *
                  ((a.1.den : ZMod (2 ^ e)) * (a.1.den : ZMod (2 ^ e))⁻¹ * hab_u + ha_u) }
  exact ⟨r, fun _ => rfl⟩

private theorem red_intCast (e : ℕ) (n : ℤ) :
    (fun e => (residueWitness e).choose) e ⟨(n : ℚ), intCast_mem_Z2 n⟩ = (n : ZMod (2 ^ e)) := by
  rw [(residueWitness e).choose_spec]
  simp

private theorem red_natCast (e : ℕ) (n : ℕ) :
    (fun e => (residueWitness e).choose) e ⟨(n : ℚ), natCast_mem_Z2 n⟩ = (n : ZMod (2 ^ e)) := by
  rw [(residueWitness e).choose_spec]
  simp

private theorem red_two (e : ℕ) :
    (fun e => (residueWitness e).choose) e ⟨(2 : ℚ), natCast_mem_Z2 2⟩ = (2 : ZMod (2 ^ e)) := by
  simpa only [Nat.cast_ofNat] using red_natCast e 2

private theorem red_castHom {e1 e2 : ℕ} (h : e1 ≤ e2) (q : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ e1)) ((fun e => (residueWitness e).choose) e2 q) = (fun e => (residueWitness e).choose) e1 q := by
  have h1 : (q.1.den : ZMod (2 ^ e2)) * (q.1.den : ZMod (2 ^ e2))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr q.2).pow_right e2)).isUnit
  have h2 : (q.1.den : ZMod (2 ^ e1)) * (q.1.den : ZMod (2 ^ e1))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime _ ((Nat.coprime_two_right.mpr q.2).pow_right e1)).isUnit
  let φ := ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ e1))
  have hφ1 : (q.1.den : ZMod (2 ^ e1)) * φ ((q.1.den : ZMod (2 ^ e2))⁻¹) = 1 := by
    have h1' := congrArg φ h1
    rw [map_mul, map_natCast, map_one] at h1'
    exact h1'
  have hinv : φ ((q.1.den : ZMod (2 ^ e2))⁻¹) = (q.1.den : ZMod (2 ^ e1))⁻¹ := by
    linear_combination (q.1.den : ZMod (2 ^ e1))⁻¹ * hφ1 - φ ((q.1.den : ZMod (2 ^ e2))⁻¹) * h2
  rw [(residueWitness e2).choose_spec, (residueWitness e1).choose_spec]
  change φ ((q.1.num : ZMod (2 ^ e2)) * (q.1.den : ZMod (2 ^ e2))⁻¹) =
    (q.1.num : ZMod (2 ^ e1)) * (q.1.den : ZMod (2 ^ e1))⁻¹
  rw [map_mul, map_intCast, hinv]

/-- Step 1: Bernoulli duplication formula over `ℚ[X]`, proved purely algebraically. -/
private theorem bernoulli_duplication_comp (n : ℕ) :
    (2 : ℚ) ^ n • ((Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • X) +
      (Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • (X + 1))) =
    (2 : ℚ) • Polynomial.bernoulli n := by
  have hderiv_zero : ∀ p : ℚ[X], Polynomial.derivative p = 0 → p = C (p.eval 0) := by
    intro p hp
    have hdeg : p.natDegree = 0 := by
      by_contra hne
      have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
      have h1 := Polynomial.coeff_derivative p (p.natDegree - 1)
      rw [hp, coeff_zero, Nat.sub_add_cancel hpos] at h1
      have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; rw [h0] at hne; simp at hne)
      have hcast : ((p.natDegree - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      exact hlc ((mul_eq_zero.mp h1.symm).resolve_right hcast)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp
  have hderiv_const : ∀ (p : ℚ[X]) (c : ℚ), Polynomial.derivative p = C c →
      p.eval 1 - p.eval 0 = c := by
    intro p c hp
    have h0 : Polynomial.derivative (p - C c * X) = 0 := by
      rw [derivative_sub, hp, derivative_C_mul_X, sub_self]
    have hconst := hderiv_zero (p - C c * X) h0
    have he1 := congrArg (Polynomial.eval 1) hconst
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_one, mul_zero, sub_zero] at he1
    linarith
  let g (k : ℕ) : ℚ[X] :=
    (2 : ℚ) ^ k • ((Polynomial.bernoulli k).comp ((1 / 2 : ℚ) • X) +
      (Polynomial.bernoulli k).comp ((1 / 2 : ℚ) • (X + 1))) -
    (2 : ℚ) • Polynomial.bernoulli k
  have hg_deriv : ∀ k : ℕ, Polynomial.derivative (g (k + 1)) = ((k + 1 : ℚ)) • g k := by
    intro k
    dsimp [g]
    rw [derivative_sub, derivative_smul, derivative_smul, derivative_add,
      derivative_comp, derivative_comp, derivative_bernoulli_add_one]
    have hd1 : Polynomial.derivative ((1 / 2 : ℚ) • (X : ℚ[X])) = C (1 / 2 : ℚ) := by
      simp [smul_eq_C_mul]
    have hd2 : Polynomial.derivative ((1 / 2 : ℚ) • ((X : ℚ[X]) + 1)) = C (1 / 2 : ℚ) := by
      simp [smul_eq_C_mul]
    rw [hd1, hd2]
    have hmulC : ∀ q : ℚ[X], (((k : ℚ[X]) + 1) * Polynomial.bernoulli k).comp q =
        C ((k : ℚ) + 1) * (Polynomial.bernoulli k).comp q := by
      intro q
      rw [mul_comp, add_comp, natCast_comp, one_comp, map_add, map_natCast, map_one]
    rw [hmulC, hmulC, pow_succ]
    simp only [smul_eq_C_mul, map_mul, map_pow, map_add, map_one, map_ofNat]
    have hhalf : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← map_mul]; norm_num
    have hCk : C (k : ℚ) = (k : ℚ[X]) := by simp
    rw [hCk]
    linear_combination ((k : ℚ[X]) + 1) * (2 : ℚ[X]) ^ k *
      ((Polynomial.bernoulli k).comp (C (1 / 2) * X) +
        (Polynomial.bernoulli k).comp (C (1 / 2) * (X + 1))) * hhalf
  have hg_zero : ∀ k : ℕ, g k = 0 := by
    intro k
    induction k with
    | zero =>
      dsimp [g]
      simp [Polynomial.bernoulli_zero, smul_eq_C_mul]
      rw [show C (2 : ℚ) = (2 : ℚ[X]) from rfl]
      ring
    | succ k ih =>
      have hdz : Polynomial.derivative (g (k + 1)) = 0 := by
        rw [hg_deriv, ih, smul_zero]
      have hconst := hderiv_zero (g (k + 1)) hdz
      set c : ℚ := (g (k + 1)).eval 0
      have hd2 : Polynomial.derivative (g (k + 2)) = C (((k + 2 : ℚ)) * c) := by
        rw [hg_deriv (k + 1), hconst, smul_eq_C_mul, ← map_mul]
        congr 1; push_cast; ring
      have heval_diff := hderiv_const (g (k + 2)) (((k + 2 : ℚ)) * c) hd2
      have hdirect : (g (k + 2)).eval 1 - (g (k + 2)).eval 0 = 0 := by
        dsimp [g]
        simp only [eval_sub, eval_smul, eval_add, eval_comp, eval_X, eval_one,
          smul_eq_mul, mul_one, mul_zero, zero_add]
        have h1 : (1 / 2 : ℚ) * (1 + 1) = 1 := by norm_num
        rw [h1, bernoulli_eval_one, bernoulli_eval_zero,
          bernoulli_eq_bernoulli'_of_ne_one (by omega : k + 2 ≠ 1)]
        ring
      have hkc : ((k + 2 : ℚ)) * c = 0 := by linarith
      have hk0 : (k + 2 : ℚ) ≠ 0 := by positivity
      have hc0 : c = 0 := (mul_eq_zero.mp hkc).resolve_left hk0
      rw [hconst, hc0, map_zero]
  exact sub_eq_zero.mp (hg_zero n)

/-- Expanded duplication sum formula:
`2 • B_n(X) = ∑ j ∈ range (n + 1), (2^j * B_j * C(n, j)) • (X^(n-j) + (X+1)^(n-j))`. -/
private theorem bernoulli_duplication_sum (n : ℕ) :
    (2 : ℚ) • Polynomial.bernoulli n =
    ∑ j ∈ range (n + 1), ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) •
      (X ^ (n - j) + (X + 1) ^ (n - j)) := by
  rw [← bernoulli_duplication_comp n]
  have hexp : ∀ q : ℚ[X], (2 : ℚ) ^ n • (Polynomial.bernoulli n).comp ((1 / 2 : ℚ) • q) =
      ∑ j ∈ range (n + 1), ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) • q ^ (n - j) := by
    intro q
    rw [Polynomial.bernoulli, Polynomial.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : (2 : ℚ) ^ n * ((1 / 2 : ℚ) ^ (n - j)) = (2 : ℚ) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]
      rw [← pow_add, Nat.add_sub_cancel' hjn]
    rw [monomial_comp, _root_.smul_pow, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
    calc
      C ((2 : ℚ) ^ n) * (C (_root_.bernoulli j * (n.choose j : ℚ)) * (C ((1 / 2 : ℚ) ^ (n - j)) * q ^ (n - j)))
          = C ((2 : ℚ) ^ n * (1 / 2 : ℚ) ^ (n - j) * (_root_.bernoulli j * (n.choose j : ℚ))) * q ^ (n - j) := by
            simp only [map_mul]; ring
      _ = C ((2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ)) * q ^ (n - j) := by
            rw [hpow]; congr 1; ring
  rw [smul_add, hexp X, hexp (X + 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add]

/-- Step 2: `2 * B_n ∈ Z2` for every `n : ℕ`. -/
private theorem two_mul_bernoulli_mem_Z2 (n : ℕ) : (2 : ℚ) * _root_.bernoulli n ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · norm_num [Subring.copy]
    · have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum (n + 1))
      simp only [eval_smul, bernoulli_eval_zero, smul_eq_mul, eval_finsetSum, eval_add,
        eval_pow, eval_X, eval_one, zero_add, one_pow] at hdup
      rw [Finset.sum_range_succ] at hdup
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hdup
      have hlin : ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) * ((2 : ℚ) * _root_.bernoulli (n + 1)) =
          ∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j * ((n + 1).choose j : ℚ) *
            ((0 : ℚ) ^ (n + 1 - j) + 1) := by
        push_cast
        linarith
      have hsum_mem : (∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j *
          ((n + 1).choose j : ℚ) * ((0 : ℚ) ^ (n + 1 - j) + 1)) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
        refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sum_mem fun j hj => ?_
        have hlt : j < n + 1 := mem_range.mp hj
        rcases j with _ | j
        · simp only [pow_zero, _root_.bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
            Nat.sub_zero, zero_pow (Nat.succ_ne_zero n), zero_add]
          exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem
        · have heq : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * ((n + 1).choose (j + 1) : ℚ) *
              ((0 : ℚ) ^ (n + 1 - (j + 1)) + 1) =
              ((2 : ℚ) ^ j) * ((2 : ℚ) * _root_.bernoulli (j + 1)) *
              (((n + 1).choose (j + 1) : ℚ) * ((0 : ℚ) ^ (n - j) + 1)) := by
            rw [pow_succ]; simp only [Nat.succ_sub_succ_eq_sub]; ring
          rw [heq]
          refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j) (ih (j + 1) hlt)) ?_
          refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem (natCast_mem_Z2 _) ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)
      have h2ge : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hodd : Odd (1 - (2 : ℤ) ^ (n + 1)).natAbs := by
        have hna : (1 - (2 : ℤ) ^ (n + 1)).natAbs = 2 ^ (n + 1) - 1 := by
          have hgeZ : (2 : ℤ) ≤ (2 : ℤ) ^ (n + 1) := by exact_mod_cast h2ge
          have h1 : ((1 - (2 : ℤ) ^ (n + 1)).natAbs : ℤ) = (2 : ℤ) ^ (n + 1) - 1 := by
            rw [Int.natCast_natAbs, abs_of_nonpos (by omega)]; ring
          have h2 : (((2 ^ (n + 1) - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ (n + 1) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          exact_mod_cast h1.trans h2.symm
        rw [hna]
        refine ⟨2 ^ n - 1, ?_⟩
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        omega
      have hdiv := div_odd_mem_Z2 hsum_mem hodd
      have hne : ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) ≠ 0 := by
        intro h; have h1 : (1 - (2 : ℤ) ^ (n + 1)) = 0 := by exact_mod_cast h
        rw [h1] at hodd; simp at hodd
      have heq2 : (2 : ℚ) * _root_.bernoulli (n + 1) =
          (∑ j ∈ range (n + 1), (2 : ℚ) ^ j * _root_.bernoulli j * ((n + 1).choose j : ℚ) *
            ((0 : ℚ) ^ (n + 1 - j) + 1)) / ((1 - (2 : ℤ) ^ (n + 1) : ℤ) : ℚ) := by
        rw [eq_div_iff hne, mul_comm]; exact hlin
      rwa [heq2]

/-- Binomial precision identity (#1030689): in `ℤ[T]`,
`(1 + 2*T)^(2^e) ≡ 1 + 2^(e+1)*(T + T^2) (mod 2^(e+2))` for `e ≥ 1`. -/
private theorem one_add_two_X_pow_two_pow (e : ℕ) (he : 1 ≤ e) :
    ∃ Q : ℤ[X], (1 + 2 * X : ℤ[X]) ^ (2 ^ e) =
      1 + C ((2 : ℤ) ^ (e + 1)) * (X + X ^ 2) + C ((2 : ℤ) ^ (e + 2)) * Q := by
  induction e, he using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    simp only [pow_one, mul_zero, add_zero]
    rw [show C ((2 : ℤ) ^ (1 + 1)) = (4 : ℤ[X]) from by norm_num]
    ring
  | succ k hk ih =>
    obtain ⟨Q, hQ⟩ := ih
    rw [pow_succ, pow_mul, hQ]
    let A : ℤ[X] := X + X ^ 2
    have h2 : ((1 : ℤ[X]) + C ((2 : ℤ) ^ (k + 1)) * A + C ((2 : ℤ) ^ (k + 2)) * Q) ^ 2 =
        1 + C ((2 : ℤ) ^ (k + 2)) * A +
          C ((2 : ℤ) ^ (k + 3)) * (Q + C ((2 : ℤ) ^ (k - 1)) * A ^ 2 +
            C ((2 : ℤ) ^ (k + 1)) * (A * Q) + C ((2 : ℤ) ^ (k + 1)) * Q ^ 2) := by
      have hpow1 : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hpow2 : 2 * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) := by rw [pow_succ]; ring
      have hpow3 : 2 * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 3) := by rw [pow_succ]; ring
      have hpow4 : 2 * (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 2) =
          (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      have hpow5 : (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ (k + 2) =
          (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hC1 : C ((2 : ℤ) ^ (k + 1)) * C ((2 : ℤ) ^ (k + 1)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k - 1)) := by rw [← map_mul, ← map_mul, hpow1]
      have hC2 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 1)) = C ((2 : ℤ) ^ (k + 2)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, hpow2]
      have hC3 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 2)) = C ((2 : ℤ) ^ (k + 3)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, hpow3]
      have hC4 : (2 : ℤ[X]) * C ((2 : ℤ) ^ (k + 1)) * C ((2 : ℤ) ^ (k + 2)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k + 1)) := by
        rw [show (2 : ℤ[X]) = C 2 from rfl, ← map_mul, ← map_mul, ← map_mul, hpow4]
      have hC5 : C ((2 : ℤ) ^ (k + 2)) * C ((2 : ℤ) ^ (k + 2)) =
          C ((2 : ℤ) ^ (k + 3)) * C ((2 : ℤ) ^ (k + 1)) := by rw [← map_mul, ← map_mul, hpow5]
      linear_combination A * hC2 + Q * hC3 + A ^ 2 * hC1 + (A * Q) * hC4 + Q ^ 2 * hC5
    exact ⟨_, h2⟩

private theorem one_add_two_X_pow_mul {s : ℕ} (hs : 1 ≤ s) (u : ℕ) :
    ∃ R : ℤ[X], (1 + 2 * X : ℤ[X]) ^ (2 ^ s * u) =
      1 + C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) * (X + X ^ 2) + C ((2 : ℤ) ^ (s + 2)) * R := by
  obtain ⟨Q, hQ⟩ := one_add_two_X_pow_two_pow s hs
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ m ihm =>
    obtain ⟨R, hR⟩ := ihm
    rw [Nat.mul_succ, pow_add, hR, hQ]
    let A : ℤ[X] := X + X ^ 2
    have h1 : (2 : ℤ) ^ (s + 1) * (m : ℤ) * (2 : ℤ) ^ (s + 1) =
        (2 : ℤ) ^ (s + 2) * ((2 : ℤ) ^ s * (m : ℤ)) := by
      have : (2 : ℤ) ^ (s + 1) * (2 : ℤ) ^ (s + 1) = (2 : ℤ) ^ (s + 2) * (2 : ℤ) ^ s := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (m : ℤ) * this
    have hC1 : C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) * C ((2 : ℤ) ^ (s + 1)) =
        C ((2 : ℤ) ^ (s + 2)) * C ((2 : ℤ) ^ s * (m : ℤ)) := by
      rw [← map_mul, ← map_mul, h1]
    have hC2 : C ((2 : ℤ) ^ (s + 1) * ((m + 1 : ℕ) : ℤ)) =
        C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) + C ((2 : ℤ) ^ (s + 1)) := by
      rw [← map_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    refine ⟨R + Q + C ((2 : ℤ) ^ s * (m : ℤ)) * A ^ 2 +
      C ((2 : ℤ) ^ (s + 1) * (m : ℤ)) * (A * Q) +
      C ((2 : ℤ) ^ (s + 1)) * (R * A) + C ((2 : ℤ) ^ (s + 2)) * (R * Q), ?_⟩
    linear_combination A ^ 2 * hC1 - A * hC2

private theorem one_add_two_X_pow_mod2 (k : ℕ) :
    ∃ S : ℤ[X], (1 + 2 * X : ℤ[X]) ^ k = 1 + C 2 * S := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ r ihr =>
    obtain ⟨S, hS⟩ := ihr
    refine ⟨S + X + C 2 * (S * X), ?_⟩
    rw [pow_succ, hS, show C (2 : ℤ) = (2 : ℤ[X]) from rfl]
    ring

private theorem two_pow_dvd_choose_diff {k l s u j : ℕ} (hs : 1 ≤ s) (hl : l = k + 2 ^ s * u)
    (hj : 3 ≤ j) :
    ((2 : ℤ) ^ (s + 2)) ∣ ((2 : ℤ) ^ j * ((l.choose j : ℤ) - (k.choose j : ℤ))) := by
  obtain ⟨R, hR⟩ := one_add_two_X_pow_mul hs u
  obtain ⟨S, hS⟩ := one_add_two_X_pow_mod2 k
  have hdiff : (1 + 2 * X : ℤ[X]) ^ l - (1 + 2 * X : ℤ[X]) ^ k =
      C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) * (X + X ^ 2) +
        C ((2 : ℤ) ^ (s + 2)) * ((1 + 2 * X) ^ k * R + C (u : ℤ) * S * (X + X ^ 2)) := by
    rw [hl, pow_add, hR]
    have hmul : (1 + 2 * X : ℤ[X]) ^ k * C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) =
        C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) + C ((2 : ℤ) ^ (s + 2)) * (C (u : ℤ) * S) := by
      rw [hS]
      have h2p : C 2 * C ((2 : ℤ) ^ (s + 1) * (u : ℤ)) = C ((2 : ℤ) ^ (s + 2)) * C (u : ℤ) := by
        rw [← map_mul, ← map_mul]; congr 1; rw [pow_succ]; ring
      linear_combination S * h2p
    linear_combination (X + X ^ 2) * hmul
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff j) hdiff
  have hbin : ∀ m : ℕ, ((1 + 2 * X : ℤ[X]) ^ m).coeff j = (2 : ℤ) ^ j * (m.choose j : ℤ) := by
    intro m
    rw [add_comm, add_pow, finsetSum_coeff]
    have hterm : ∀ b ∈ range (m + 1),
        ((2 * X : ℤ[X]) ^ b * 1 ^ (m - b) * (m.choose b : ℤ[X])).coeff j =
        if b = j then (2 : ℤ) ^ b * (m.choose b : ℤ) else 0 := by
      intro b _
      rw [one_pow, mul_one, mul_pow, show (2 : ℤ[X]) = C 2 from rfl, ← C_pow,
        show (m.choose b : ℤ[X]) = C (m.choose b : ℤ) from by simp,
        mul_right_comm, ← map_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hjm
    · rfl
    · have hjgt : m < j := by rw [mem_range] at hjm; omega
      rw [Nat.choose_eq_zero_of_lt hjgt, Nat.cast_zero, mul_zero]
  rw [coeff_sub, hbin l, hbin k, coeff_add, coeff_C_mul, coeff_C_mul] at hcoeff
  have hA0 : ((X + X ^ 2 : ℤ[X])).coeff j = 0 := by
    rw [coeff_add, coeff_X, coeff_X_pow]
    split_ifs <;> omega
  rw [hA0, mul_zero, zero_add] at hcoeff
  have hsub : (2 : ℤ) ^ j * (l.choose j : ℤ) - (2 : ℤ) ^ j * (k.choose j : ℤ) =
      (2 : ℤ) ^ j * ((l.choose j : ℤ) - (k.choose j : ℤ)) := by ring
  rw [← hsub, hcoeff]
  exact dvd_mul_right _ _

-- =============================================================================
-- Part 2: Polynomials over Z2, Gauss lemma at 2, squarefreeness, and main proofs
-- =============================================================================

private theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := rfl

private theorem two_eq_zero_poly_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = C 2 from rfl, two_eq_zero_zmod2, map_zero]

private theorem two_pow_eq_zero_zmod (e : ℕ) : (2 : ZMod (2 ^ e)) ^ e = 0 := by
  have h : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self (2 ^ e)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Lift a polynomial `p : ℚ[X]` with all coefficients in `Z2` to `Z2[X]`. -/
private theorem liftWitness (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ∃ g : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X], g = ∑ i ∈ p.support, Polynomial.monomial i ⟨p.coeff i, hp i⟩ :=
  ⟨_, rfl⟩

private theorem coeff_liftZ2 (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (i : ℕ) :
    (((fun p h => (liftWitness p h).choose) p hp).coeff i : ℚ) = p.coeff i := by
  dsimp only
  rw [(liftWitness p hp).choose_spec]
  rw [finsetSum_coeff]
  have : ∀ j ∈ p.support, (Polynomial.monomial j (⟨p.coeff j, hp j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))).coeff i =
      if j = i then ⟨p.coeff j, hp j⟩ else 0 := fun j _ => coeff_monomial
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · simp only [Subring.coe_zero]
    exact (Polynomial.notMem_support_iff.mp hi).symm

private theorem map_subtype_liftZ2 (p : ℚ[X]) (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) :
    ((fun p h => (liftWitness p h).choose) p hp).map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = p := by
  ext i
  rw [coeff_map]
  exact coeff_liftZ2 p hp i

private theorem liftZ2_monic {p : ℚ[X]} (hp : ∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hm : p.Monic) :
    ((fun p h => (liftWitness p h).choose) p hp).Monic ∧ ((fun p h => (liftWitness p h).choose) p hp).natDegree = p.natDegree := by
  have hinj : Function.Injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := Subtype.val_injective
  have hdeg : ((fun p h => (liftWitness p h).choose) p hp).natDegree = p.natDegree := by
    have h1 := natDegree_map_eq_of_injective hinj ((fun p h => (liftWitness p h).choose) p hp)
    rw [map_subtype_liftZ2 p hp] at h1
    exact h1.symm
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  apply Subtype.ext
  simpa only [Subring.coe_one] using (coeff_liftZ2 p hp p.natDegree).trans hm.leadingCoeff

/-- Factor out the largest power of `2` from a nonzero `ℤ[X]` polynomial. -/
private theorem int_poly_extract_two (p : ℤ[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (p0 : ℤ[X]), p = C ((2 : ℤ) ^ a) * p0 ∧
      p0.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
  -- Induct on the 2-adic valuation of the first nonzero coefficient, bounded by p.coeff p.natDegree
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  -- Strong induction on (p.coeff p.natDegree).natAbs
  suffices ∀ (N : ℕ) (q : ℤ[X]), q ≠ 0 → (q.coeff q.natDegree).natAbs ≤ N →
      ∃ (a : ℕ) (q0 : ℤ[X]), q = C ((2 : ℤ) ^ a) * q0 ∧
        q0.map (Int.castRingHom (ZMod 2)) ≠ 0 by
    exact this _ p hp le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q hq hN
    by_cases hmod : q.map (Int.castRingHom (ZMod 2)) ≠ 0
    · exact ⟨0, q, by simp, hmod⟩
    · push Not at hmod
      have hdvd2 : ∀ i, (2 : ℤ) ∣ q.coeff i := by
        intro i
        have h := congrArg (fun f => f.coeff i) hmod
        rw [coeff_map, coeff_zero] at h
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff i) 2).mp h
      let q' : ℤ[X] := ∑ i ∈ q.support, Polynomial.monomial i (q.coeff i / 2)
      have hq_eq : q = C (2 : ℤ) * q' := by
        ext i
        rw [coeff_C_mul]
        dsimp [q']
        rw [finsetSum_coeff]
        have : ∀ j ∈ q.support, (Polynomial.monomial j (q.coeff j / 2)).coeff i =
            if j = i then q.coeff j / 2 else 0 := fun j _ => coeff_monomial
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        split_ifs with hi
        · exact (Int.mul_ediv_cancel' (hdvd2 i)).symm
        · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hi
      have hq'0 : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_eq; exact hq hq_eq
      have hdeg' : q'.natDegree = q.natDegree := by
        rw [hq_eq, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)]
      have hlc_eq : q.coeff q.natDegree = 2 * q'.coeff q'.natDegree := by
        have := congrArg (fun f => f.coeff q.natDegree) hq_eq
        simpa [hdeg', coeff_C_mul] using this
      have hlc_pos : 0 < (q.coeff q.natDegree).natAbs :=
        Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
      have hlt : (q'.coeff q'.natDegree).natAbs < N := by
        have hna : (q.coeff q.natDegree).natAbs = 2 * (q'.coeff q'.natDegree).natAbs := by
          rw [hlc_eq, Int.natAbs_mul]; rfl
        omega
      obtain ⟨a, q0, hq0, hnz⟩ := ih (q'.coeff q'.natDegree).natAbs hlt q' hq'0 le_rfl
      refine ⟨a + 1, q0, ?_, hnz⟩
      rw [hq_eq, hq0, ← mul_assoc, ← map_mul, pow_succ']

/-- Clear all denominators of `p : ℚ[X]` by an explicit positive integer `d > 0`. -/
private theorem clear_rat_denoms (p : ℚ[X]) :
    ∃ (d : ℕ) (pz : ℤ[X]), 0 < d ∧
      pz.map (Int.castRingHom ℚ) = (d : ℚ) • p ∧
      (∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) → Odd d → Odd d) ∧
      ((∀ i, p.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) → Odd d) := by
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_dvd : ∀ i ∈ p.support, (p.coeff i).den ∣ d := fun i hi =>
    Finset.dvd_prod_of_mem (fun j => (p.coeff j).den) hi
  let pz : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ))
  refine ⟨d, pz, hd_pos, ?_, fun _ _ h => h, fun hz => ?_⟩
  · ext i
    rw [coeff_map, coeff_smul, smul_eq_mul]
    have hpz_i : pz.coeff i = if i ∈ p.support then (p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) else 0 := by
      rw [show pz = ∑ j ∈ p.support, Polynomial.monomial j ((p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ)) from rfl]
      rw [finsetSum_coeff]
      have : ∀ j ∈ p.support, (Polynomial.monomial j ((p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ))).coeff i =
          if j = i then (p.coeff j).num * ((d / (p.coeff j).den : ℕ) : ℤ) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    rw [hpz_i]
    split_ifs with hi
    · simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdiv : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hd_dvd i hi)
      have hden0 : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) := (Rat.num_div_den _).symm
      conv_rhs => rw [hrat]
      field_simp [hden0]
      linear_combination ((p.coeff i).num : ℚ) * hdiv
    · simp only [Int.coe_castRingHom, Int.cast_zero]
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
  · -- Product of odd numbers is odd
    have hprod : ∀ s : Finset ℕ, (∀ i ∈ s, Odd (p.coeff i).den) → Odd (∏ i ∈ s, (p.coeff i).den) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert x s hx ih =>
        intro hs
        rw [Finset.prod_insert hx]
        exact (hs x (Finset.mem_insert_self x s)).mul
          (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))
    exact hprod p.support (fun i _ => hz i)

/-- Write any positive natural `d` as `2^e * u` with `Odd u`. -/
private theorem nat_split_two (d : ℕ) (hd : 0 < d) :
    ∃ e u : ℕ, d = 2 ^ e * u ∧ Odd u := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h2 : Even d
    · obtain ⟨k, hk⟩ := h2
      have hk_pos : 0 < k := by omega
      have hk_lt : k < d := by omega
      obtain ⟨e, u, heu, hu⟩ := ih k hk_lt hk_pos
      exact ⟨e + 1, u, by rw [pow_succ', mul_assoc]; omega, hu⟩
    · exact ⟨0, d, by simp, Nat.not_even_iff_odd.mp h2⟩

/-- Gauss's lemma at `2` (generalized for primitive 2-integral divisor):
if `A * B = P` in `ℚ[X]`, `P` is `2`-integral (`∀ i, P.coeff i ∈ Z2`),
`A` lifts to `AZ : ℤ[X]` with `AZ.map (ZMod 2) ≠ 0` (`A = (1 / uA) • AZ` with `Odd uA`),
and `B` is MONIC, then `B` is `2`-integral! -/
private theorem monic_factor_mem_Z2_of_prim_left {A B P : ℚ[X]}
    (hAB : A * B = P) (hP : ∀ i, P.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hB_monic : B.Monic)
    {AZ : ℤ[X]} {uA : ℕ} (_huA : Odd uA) (hA_eq : AZ.map (Int.castRingHom ℚ) = (uA : ℚ) • A)
    (hAZ_mod2 : AZ.map (Int.castRingHom (ZMod 2)) ≠ 0) :
    ∀ i, B.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  obtain ⟨dP, PZ, _, hPZ, _, hP_odd⟩ := clear_rat_denoms P
  have hdP_odd : Odd dP := hP_odd hP
  obtain ⟨dB, BZ, hdB_pos, hBZ, _, _⟩ := clear_rat_denoms B
  have hBZ_ne : BZ ≠ 0 := by
    intro h0
    have h1 := hBZ
    rw [h0, Polynomial.map_zero] at h1
    have hB0 : B = 0 := (smul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hdB_pos.ne')
    exact hB_monic.ne_zero hB0
  obtain ⟨eB, uB, hdB_eq, huB_odd⟩ := nat_split_two dB hdB_pos
  obtain ⟨aB, B0, hBZ_eq, hB0_mod2⟩ := int_poly_extract_two BZ hBZ_ne
  -- Since B is monic, BZ.coeff B.natDegree = dB, so 2^aB ∣ dB -> aB ≤ eB
  have haB_le : aB ≤ eB := by
    have hlc_Q : (BZ.coeff B.natDegree : ℚ) = (dB : ℚ) := by
      have h := congrArg (fun f => f.coeff B.natDegree) hBZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hB_monic.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : BZ.coeff B.natDegree = (dB : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aB ∣ (dB : ℤ) := by
      rw [← hlc_Z, hBZ_eq, coeff_C_mul]
      exact dvd_mul_right _ _
    have hdvdN : 2 ^ aB ∣ dB := by exact_mod_cast hdvd
    rw [hdB_eq] at hdvdN
    have hcop : Nat.Coprime (2 ^ aB) uB := (Nat.coprime_two_left.mpr huB_odd).pow_left aB
    have hpow : 2 ^ aB ∣ 2 ^ eB := hcop.dvd_of_dvd_mul_right hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hpow
  -- Polynomial identity in ℤ[X]: C dP * AZ * BZ = C (uA * dB) * PZ
  have hEqQ : (C (dP : ℤ) * AZ * BZ).map (Int.castRingHom ℚ) =
      (C ((uA * dB : ℕ) : ℤ) * PZ).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hA_eq, hBZ, hPZ]
    rw [← hAB]
    simp only [smul_eq_C_mul, Nat.cast_mul, map_mul]
    ring
  have hEqZ : C (dP : ℤ) * AZ * BZ = C ((uA * dB : ℕ) : ℤ) * PZ :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hEqQ
  -- If aB < eB, divide by 2^aB and reduce mod 2 -> contradiction!
  have haB_eq : aB = eB := by
    by_contra hne
    have hlt : aB < eB := lt_of_le_of_ne haB_le hne
    have hsplit : (uA * dB : ℤ) = (2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) := by
      have : (dB : ℤ) = (2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uB : ℤ)) := by
        have h1 : (dB : ℤ) = (2 : ℤ) ^ eB * (uB : ℤ) := by exact_mod_cast hdB_eq
        rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      linear_combination (uA : ℤ) * this
    rw [hBZ_eq, Nat.cast_mul, hsplit] at hEqZ
    have hcancel : C (dP : ℤ) * AZ * B0 =
        C ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) * PZ := by
      apply mul_left_cancel₀ (show C ((2 : ℤ) ^ aB) ≠ 0 by simp)
      have h1 : C ((2 : ℤ) ^ aB) * (C (dP : ℤ) * AZ * B0) = C (dP : ℤ) * AZ * (C ((2 : ℤ) ^ aB) * B0) := by
        ring
      have h2 : C ((2 : ℤ) ^ aB) * (C ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ)) * PZ) =
          C ((2 : ℤ) ^ aB * ((2 : ℤ) ^ (eB - aB) * (uA * uB : ℤ))) * PZ := by
        rw [← mul_assoc, ← map_mul]
      rw [h1, h2]
      exact hEqZ
    have hmod2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hcancel
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] at hmod2
    have h2zero : ((2 : ZMod 2) ^ (eB - aB)) = 0 := by rw [two_eq_zero_zmod2, zero_pow (by omega)]
    rw [h2zero, zero_mul, map_zero, zero_mul] at hmod2
    have hdP_nz : (C (dP : ZMod 2) : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hc : (dP : ZMod 2) = 0 := by simpa using congrArg (fun f => f.coeff 0) h0
      have hdvd2 : 2 ∣ dP := (ZMod.natCast_eq_zero_iff dP 2).mp hc
      obtain ⟨m, hm⟩ := hdP_odd
      omega
    have hprod_nz : C (dP : ZMod 2) * AZ.map (Int.castRingHom (ZMod 2)) *
        B0.map (Int.castRingHom (ZMod 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hdP_nz hAZ_mod2) hB0_mod2
    exact hprod_nz (by simpa using hmod2)
  -- Now aB = eB, so B.coeff i = B0.coeff i / uB ∈ Z2!
  intro i
  have hci : (dB : ℚ) * B.coeff i = ((2 : ℤ) ^ aB : ℚ) * (B0.coeff i : ℚ) := by
    have h := congrArg (fun f => f.coeff i) hBZ
    rw [coeff_map, coeff_smul, smul_eq_mul, hBZ_eq, coeff_C_mul, Int.coe_castRingHom] at h
    push_cast at h
    exact h.symm
  have hdB_cast : (dB : ℚ) = ((2 : ℤ) ^ aB : ℚ) * (uB : ℚ) := by
    rw [haB_eq]; exact_mod_cast hdB_eq
  rw [hdB_cast] at hci
  have h2ne : ((2 : ℤ) ^ aB : ℚ) ≠ 0 := by positivity
  have huB_ne : (uB : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at huB_odd)
  have hBi : B.coeff i = (B0.coeff i : ℚ) / ((uB : ℤ) : ℚ) := by
    have hmul : (uB : ℚ) * B.coeff i = (B0.coeff i : ℚ) :=
      mul_left_cancel₀ h2ne (by linear_combination hci)
    rw [eq_div_iff (by exact_mod_cast huB_ne), mul_comm]
    exact_mod_cast hmul
  rw [hBi]
  exact div_odd_mem_Z2 (intCast_mem_Z2 _) (by simpa using huB_odd)

/-- Specialized Gauss lemma at `2`: if `H` is monic and `H ∣ P` where `P` is MONIC and `2`-integral,
then `H` is `2`-integral! -/
private theorem monic_dvd_monic_Z2 {H P : ℚ[X]} (hH : H.Monic) (hP : P.Monic)
    (hPZ : ∀ i, P.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (hdvd : H ∣ P) : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := by
    have hlc : H.leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
      rw [← leadingCoeff_mul, ← hQ]
    rw [hH.leadingCoeff, hP.leadingCoeff, one_mul] at hlc
    exact hlc
  obtain ⟨dH, HZ, hdH_pos, hHZ, _, _⟩ := clear_rat_denoms H
  obtain ⟨dQ, QZ, hdQ_pos, hQZ, _, _⟩ := clear_rat_denoms Q
  obtain ⟨dP, PZ, _, hPZ_eq, _, hP_odd⟩ := clear_rat_denoms P
  have hdP_odd : Odd dP := hP_odd hPZ
  have hHZ_ne : HZ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hHZ
    exact hH.ne_zero ((smul_eq_zero.mp hHZ.symm).resolve_left (Nat.cast_ne_zero.mpr hdH_pos.ne'))
  have hQZ_ne : QZ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hQZ
    exact hQ_monic.ne_zero ((smul_eq_zero.mp hQZ.symm).resolve_left (Nat.cast_ne_zero.mpr hdQ_pos.ne'))
  obtain ⟨eH, uH, hdH_eq, huH_odd⟩ := nat_split_two dH hdH_pos
  obtain ⟨eQ, uQ, hdQ_eq, huQ_odd⟩ := nat_split_two dQ hdQ_pos
  obtain ⟨aH, H0, hHZ_eq, hH0_mod2⟩ := int_poly_extract_two HZ hHZ_ne
  obtain ⟨aQ, Q0, hQZ_eq, hQ0_mod2⟩ := int_poly_extract_two QZ hQZ_ne
  have haH_le : aH ≤ eH := by
    have hlc_Q : (HZ.coeff H.natDegree : ℚ) = (dH : ℚ) := by
      have h := congrArg (fun f => f.coeff H.natDegree) hHZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hH.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : HZ.coeff H.natDegree = (dH : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aH ∣ (dH : ℤ) := by rw [← hlc_Z, hHZ_eq, coeff_C_mul]; exact dvd_mul_right _ _
    have hdvdN : 2 ^ aH ∣ dH := by exact_mod_cast hdvd
    rw [hdH_eq] at hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr huH_odd).pow_left aH).dvd_of_dvd_mul_right hdvdN)
  have haQ_le : aQ ≤ eQ := by
    have hlc_Q : (QZ.coeff Q.natDegree : ℚ) = (dQ : ℚ) := by
      have h := congrArg (fun f => f.coeff Q.natDegree) hQZ
      rw [coeff_map, coeff_smul, smul_eq_mul, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff, mul_one] at h
      simpa using h
    have hlc_Z : QZ.coeff Q.natDegree = (dQ : ℤ) := by exact_mod_cast hlc_Q
    have hdvd : (2 : ℤ) ^ aQ ∣ (dQ : ℤ) := by rw [← hlc_Z, hQZ_eq, coeff_C_mul]; exact dvd_mul_right _ _
    have hdvdN : 2 ^ aQ ∣ dQ := by exact_mod_cast hdvd
    rw [hdQ_eq] at hdvdN
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr huQ_odd).pow_left aQ).dvd_of_dvd_mul_right hdvdN)
  have hEqQ : (C (dP : ℤ) * HZ * QZ).map (Int.castRingHom ℚ) =
      (C ((dH * dQ : ℕ) : ℤ) * PZ).map (Int.castRingHom ℚ) := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, hHZ, hQZ, hPZ_eq]
    rw [hQ]; simp only [smul_eq_C_mul, Nat.cast_mul, map_mul]; ring
  have hEqZ : C (dP : ℤ) * HZ * QZ = C ((dH * dQ : ℕ) : ℤ) * PZ :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hEqQ
  have haH_eq : aH = eH := by
    by_contra hne
    have hlt : aH + aQ < eH + eQ := by omega
    have hsplit : ((dH * dQ : ℕ) : ℤ) =
        (2 : ℤ) ^ (aH + aQ) * ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) := by
      have h1 : ((dH * dQ : ℕ) : ℤ) = (2 : ℤ) ^ (eH + eQ) * (uH * uQ : ℤ) := by
        rw [hdH_eq, hdQ_eq]; push_cast; rw [pow_add]; ring
      rw [h1, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; ring
    rw [hHZ_eq, hQZ_eq, hsplit] at hEqZ
    have hcancel : C (dP : ℤ) * H0 * Q0 =
        C ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) * PZ := by
      apply mul_left_cancel₀ (show C ((2 : ℤ) ^ (aH + aQ)) ≠ 0 by simp)
      have h1 : C ((2 : ℤ) ^ (aH + aQ)) * (C (dP : ℤ) * H0 * Q0) =
          C (dP : ℤ) * (C ((2 : ℤ) ^ aH) * H0) * (C ((2 : ℤ) ^ aQ) * Q0) := by
        rw [pow_add, map_mul]; ring
      have h2 : C ((2 : ℤ) ^ (aH + aQ)) * (C ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ)) * PZ) =
          C ((2 : ℤ) ^ (aH + aQ) * ((2 : ℤ) ^ (eH + eQ - (aH + aQ)) * (uH * uQ : ℤ))) * PZ := by
        rw [← mul_assoc, ← map_mul]
      rw [h1, h2]; exact hEqZ
    have hmod2 := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) hcancel
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] at hmod2
    have h2zero : ((2 : ZMod 2) ^ (eH + eQ - (aH + aQ))) = 0 := by rw [two_eq_zero_zmod2, zero_pow (by omega)]
    rw [h2zero, zero_mul, map_zero, zero_mul] at hmod2
    have hdP_nz : (C (dP : ZMod 2) : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hc : (dP : ZMod 2) = 0 := by simpa using congrArg (fun f => f.coeff 0) h0
      have hdvd2 : 2 ∣ dP := (ZMod.natCast_eq_zero_iff dP 2).mp hc
      obtain ⟨m, hm⟩ := hdP_odd; omega
    exact mul_ne_zero (mul_ne_zero hdP_nz hH0_mod2) hQ0_mod2 (by simpa using hmod2)
  intro i
  have hci : (dH : ℚ) * H.coeff i = ((2 : ℤ) ^ aH : ℚ) * (H0.coeff i : ℚ) := by
    have h := congrArg (fun f => f.coeff i) hHZ
    rw [coeff_map, coeff_smul, smul_eq_mul, hHZ_eq, coeff_C_mul, Int.coe_castRingHom] at h
    push_cast at h; exact h.symm
  have hdH_cast : (dH : ℚ) = ((2 : ℤ) ^ aH : ℚ) * (uH : ℚ) := by
    rw [haH_eq]; exact_mod_cast hdH_eq
  rw [hdH_cast] at hci
  have h2ne : ((2 : ℤ) ^ aH : ℚ) ≠ 0 := by positivity
  have huH_ne : (uH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at huH_odd)
  have hHi : H.coeff i = (H0.coeff i : ℚ) / ((uH : ℤ) : ℚ) := by
    have hmul : (uH : ℚ) * H.coeff i = (H0.coeff i : ℚ) :=
      mul_left_cancel₀ h2ne (by linear_combination hci)
    rw [eq_div_iff (by exact_mod_cast huH_ne), mul_comm]; exact_mod_cast hmul
  rw [hHi]
  exact div_odd_mem_Z2 (intCast_mem_Z2 _) (by simpa using huH_odd)

/-- For every `n : ℕ`, `2 • Polynomial.bernoulli n` has all coefficients in `Z2`. -/
private theorem two_smul_bernoulli_mem_Z2 (n : ℕ) (i : ℕ) :
    ((2 : ℚ) • Polynomial.bernoulli n).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  rw [bernoulli_duplication_sum n, finsetSum_coeff]
  refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sum_mem fun j hj => ?_
  rw [coeff_smul, smul_eq_mul]
  have hcoef : (2 : ℚ) ^ j * _root_.bernoulli j * (n.choose j : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    rcases j with _ | j
    · simp [Subring.copy]
    · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (n.choose (j + 1) : ℚ) =
          (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (n.choose (j + 1) : ℚ) := by
        rw [pow_succ]; ring
      rw [this]
      exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j) (two_mul_bernoulli_mem_Z2 (j + 1)))
        (natCast_mem_Z2 _)
  have hpoly : ((X ^ (n - j) + (X + 1) ^ (n - j) : ℚ[X]).coeff i) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    have hlift : ((X ^ (n - j) + (X + 1) ^ (n - j) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (X ^ (n - j) + (X + 1) ^ (n - j) : ℚ[X]) := by simp
    rw [← hlift, coeff_map]
    exact intCast_mem_Z2 _
  exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem hcoef hpoly

private theorem dup_coeff_mem_Z2 (m j : ℕ) :
    (2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  rcases j with _ | j
  · simp [Subring.copy]
  · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (m.choose (j + 1) : ℚ) =
        (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (m.choose (j + 1) : ℚ) := by
      rw [pow_succ]; ring
    rw [this]
    exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j)
      (two_mul_bernoulli_mem_Z2 (j + 1))) (natCast_mem_Z2 _)

private theorem dup_coeff_diff_mem_Z2 (k l j : ℕ) :
    (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
  have : (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) =
      (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) -
      (2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ) := by ring
  rw [this]
  exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sub_mem (dup_coeff_mem_Z2 l j) (dup_coeff_mem_Z2 k j)

/-- For odd `k ≥ 3`, `X * (X - 1) * (X - C (1/2))` divides `Polynomial.bernoulli k` in `ℚ[X]`,
and the quotient `R_odd k` is monic and `2`-integral with `R_odd k mod 2 = X^(k-2) + (X+1)^(k-2)`. -/
private theorem bernoulli_odd_factor_Z2 (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (R : ℚ[X]),
      Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * R ∧
      R.Monic ∧
      (∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) := by
  have hk_ne1 : k ≠ 1 := by omega
  have hBk0 : _root_.bernoulli k = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
  have hroot0 : (Polynomial.bernoulli k).eval 0 = 0 := by rw [bernoulli_eval_zero, hBk0]
  have hroot1 : (Polynomial.bernoulli k).eval 1 = 0 := by
    rw [bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one hk_ne1, hBk0]
  have hroothalf : (Polynomial.bernoulli k).eval (1 / 2 : ℚ) = 0 := by
    have hsym := bernoulli_eval_one_sub k (1 / 2 : ℚ)
    have h12 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, hodd.neg_one_pow] at hsym
    linarith
  have hdvd0 : (X : ℚ[X]) ∣ Polynomial.bernoulli k := by
    simpa [sub_zero] using Polynomial.dvd_iff_isRoot.mpr hroot0
  have hdvd1 : (X - 1 : ℚ[X]) ∣ Polynomial.bernoulli k := by
    simpa [map_one] using Polynomial.dvd_iff_isRoot.mpr hroot1
  have hdvdh : (X - C (1 / 2 : ℚ) : ℚ[X]) ∣ Polynomial.bernoulli k :=
    Polynomial.dvd_iff_isRoot.mpr hroothalf
  have hC2half : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
  have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
  have hcop01 : IsCoprime (X : ℚ[X]) (X - 1) := ⟨1, -1, by ring⟩
  have hcop0h : IsCoprime (X : ℚ[X]) (X - C (1 / 2 : ℚ)) := ⟨C 2, -C 2, by
    calc C (2 : ℚ) * X + (-C (2 : ℚ)) * (X - C (1 / 2 : ℚ))
        = C (2 : ℚ) * C (1 / 2 : ℚ) := by ring
      _ = 1 := hC2half⟩
  have hcop1h : IsCoprime (X - 1 : ℚ[X]) (X - C (1 / 2 : ℚ)) := ⟨-C 2, C 2, by
    calc (-C (2 : ℚ)) * (X - 1) + C (2 : ℚ) * (X - C (1 / 2 : ℚ))
        = C (2 : ℚ) - C (2 : ℚ) * C (1 / 2 : ℚ) := by ring
      _ = (2 : ℚ[X]) - 1 := by rw [hC2half, hC2]
      _ = 1 := by ring⟩
  have hdvd_all : (X * (X - 1) * (X - C (1 / 2 : ℚ))) ∣ Polynomial.bernoulli k :=
    (IsCoprime.mul_left hcop0h hcop1h).mul_dvd (hcop01.mul_dvd hdvd0 hdvd1) hdvdh
  obtain ⟨R, hR⟩ := hdvd_all
  have hBk_monic : (Polynomial.bernoulli k).Monic := by
    have hdeg : (Polynomial.bernoulli k).natDegree = k := by
      apply le_antisymm
      · rw [Polynomial.bernoulli]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le k j)
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_bernoulli, if_pos le_rfl, Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]
        norm_num
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_bernoulli, if_pos le_rfl,
      Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]
    norm_num
  have hfac_monic : (X * (X - 1) * (X - C (1 / 2 : ℚ)) : ℚ[X]).Monic := by
    have h1 : (X - 1 : ℚ[X]).Monic := by simpa only [map_one] using monic_X_sub_C (1 : ℚ)
    exact (monic_X.mul h1).mul (monic_X_sub_C (1 / 2 : ℚ))
  have hR_monic : R.Monic := by
    have hlc : (X * (X - 1) * (X - C (1 / 2 : ℚ)) : ℚ[X]).leadingCoeff * R.leadingCoeff =
        (Polynomial.bernoulli k).leadingCoeff := by
      rw [← leadingCoeff_mul, ← hR]
    rw [hfac_monic.leadingCoeff, hBk_monic.leadingCoeff, one_mul] at hlc
    exact hlc
  have h2R : (X * (X - 1) * (2 * X - 1) : ℚ[X]) * R = (2 : ℚ) • Polynomial.bernoulli k := by
    rw [hR, smul_eq_C_mul]
    have : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [hC2half, hC2]
    rw [← mul_assoc, this]
  have hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    have hAZ_mod2 : ((X * (X - 1) * (2 * X - 1) : ℤ[X]).map (Int.castRingHom (ZMod 2))) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f => f.coeff 2) h0
      have h2m : ((2 : ℤ[X]).map (Int.castRingHom (ZMod 2))) = 0 := by
        rw [← map_ofNat C 2, Polynomial.map_C]; simp [two_eq_zero_zmod2]
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, h2m,
        zero_mul, zero_sub, coeff_zero] at h1
      have h2 : ((X * (X - 1) * (-1) : (ZMod 2)[X])) = X ^ 2 + X := by
        have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
        have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p => by
          rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z, zero_mul]
        rw [hneg, mul_one, sub_eq_add_neg, hneg]
        ring
      rw [h2] at h1
      have hcoef2 : ((X ^ 2 + X : (ZMod 2)[X])).coeff 2 = 1 := by
        simp [coeff_X_pow, coeff_X]
      rw [hcoef2] at h1
      exact one_ne_zero h1
    have hAZ_Q : ((X * (X - 1) * (2 * X - 1) : ℤ[X]).map (Int.castRingHom ℚ)) =
        ((1 : ℕ) : ℚ) • (X * (X - 1) * (2 * X - 1)) := by
      have h2Q : ((2 : ℤ[X]).map (Int.castRingHom ℚ)) = (2 : ℚ[X]) := by
        rw [← map_ofNat C 2, Polynomial.map_C, map_ofNat]
        exact map_ofNat C 2
      rw [Nat.cast_one, one_smul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_sub, Polynomial.map_mul, map_X, Polynomial.map_one, h2Q]
    exact monic_factor_mem_Z2_of_prim_left h2R (two_smul_bernoulli_mem_Z2 k) hR_monic
      (uA := 1) odd_one hAZ_Q hAZ_mod2
  exact ⟨R, hR, hR_monic, hRZ⟩

/-- For odd `k ≥ 3`, `X * (X - 1) * (X - C (1/2))` divides `Polynomial.bernoulli k` in `ℚ[X]`,
and the quotient `R_odd k` is monic and `2`-integral with `R_odd k mod 2 = X^(k-2) + (X+1)^(k-2)`. -/
private theorem bernoulli_odd_factor (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (R : ℚ[X]) (hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)),
      Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * R ∧
      R.Monic ∧
      ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
  obtain ⟨R, hR, hR_monic, hRZ⟩ := bernoulli_odd_factor_Z2 k hk hodd
  have h2R : (X * (X - 1) * (2 * X - 1) : ℚ[X]) * R = (2 : ℚ) • Polynomial.bernoulli k := by
    rw [hR, smul_eq_C_mul]
    have hC2half : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
    have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
    have : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [hC2half, hC2]
    rw [← mul_assoc, this]
  -- Compute R mod 2 = X^(k-2) + (X+1)^(k-2)
  have hR_mod2 : ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
    have hmul_Z2 : (X * (X - 1) * (2 * X - 1) : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]) * (fun p h => (liftWitness p h).choose) R hRZ =
        (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k) := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      have h2Q : ((2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype) = (2 : ℚ[X]) := by
        rw [← map_ofNat C 2, Polynomial.map_C, map_ofNat, map_ofNat]
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, ← h2R,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
        Polynomial.map_mul, map_X, Polynomial.map_one, h2Q]
    have hmap := congrArg (Polynomial.map ((fun e => (residueWitness e).choose) 1)) hmul_Z2
    have hlhs : ((X * (X - 1) * (2 * X - 1) : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = (X * (X + 1) : (ZMod 2)[X]) := by
      have h2m : ((2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = 0 := by
        rw [← map_ofNat C 2, Polynomial.map_C,
          show (2 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ from Subtype.ext rfl, red_two 1]
        have : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
        rw [this, map_zero]
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one, h2m,
        zero_mul, zero_sub]
      have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
      have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p => by
        rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z, zero_mul]
      change (X * (X - 1) * (-1) : (ZMod 2)[X]) = X * (X + 1)
      rw [hneg, mul_one, sub_eq_add_neg, hneg]
    have hrhs : ((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k)).map ((fun e => (residueWitness e).choose) 1) =
        (X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) : (ZMod 2)[X]) := by
      have hsum_Z2 : (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli k) (two_smul_bernoulli_mem_Z2 k) =
          ∑ j ∈ range (k + 1),
            C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j)) := by
        apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
        rw [map_subtype_liftZ2, bernoulli_duplication_sum k, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_eq_C_mul]; ring
      rw [hsum_Z2, Polynomial.map_sum]
      have hge2 : ∀ j ∈ range (k + 1), 2 ≤ j →
          (C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j))).map ((fun e => (residueWitness e).choose) 1) = 0 := by
        intro j _ hj2
        rw [Polynomial.map_mul, Polynomial.map_C]
        have hzero : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ = 0 := by
          have hfact : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
              ⟨(2 : ℚ), natCast_mem_Z2 2⟩ *
              ⟨(2 : ℚ) ^ (j - 2) * ((2 : ℚ) * _root_.bernoulli j) * (k.choose j : ℚ),
                (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) _) (two_mul_bernoulli_mem_Z2 j))
                  (natCast_mem_Z2 _)⟩ := by
            apply Subtype.ext
            simp only [Subring.coe_mul]
            have hpow : (2 : ℚ) ^ j = 2 * ((2 : ℚ) ^ (j - 2) * 2) := by
              have hje : j = (j - 2) + 2 := by omega
              conv_lhs => rw [hje]
              rw [pow_add]; ring
            rw [hpow]; ring
          rw [hfact, map_mul, red_two 1]
          have : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
          rw [this, zero_mul]
        rw [hzero, map_zero, zero_mul]
      rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < k + 1))]
      have h1mem : 1 ∈ (range (k + 1)).erase 0 := by simp; omega
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest : ∑ j ∈ ((range (k + 1)).erase 0).erase 1,
          (C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (k - j) + (X + 1) ^ (k - j))).map ((fun e => (residueWitness e).choose) 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [mem_erase, mem_range] at hj
        exact hge2 j (mem_range.mpr hj.2.2) (by omega)
      rw [hrest, add_zero]
      have hj0 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (k.choose 0 : ℚ), dup_coeff_mem_Z2 k 0⟩ = 1 := by
        have : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (k.choose 0 : ℚ), dup_coeff_mem_Z2 k 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 1 := by
          apply Subtype.ext; simp
        rw [this, map_one]
      have hj1 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (k.choose 1 : ℚ), dup_coeff_mem_Z2 k 1⟩ = 1 := by
        have hval : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (k.choose 1 : ℚ), dup_coeff_mem_Z2 k 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
            -⟨(k : ℚ), natCast_mem_Z2 k⟩ := by
          apply Subtype.ext; simp [_root_.bernoulli_one]; ring
        rw [hval, map_neg, red_natCast 1 k]
        obtain ⟨m, hm⟩ := hodd
        rw [hm]; push_cast
        have h2 : (2 : ZMod (2 ^ 1)) = 0 := by simpa using two_pow_eq_zero_zmod 1
        have hm1 : (-1 : ZMod (2 ^ 1)) = 1 := by
          rw [neg_eq_iff_add_eq_zero]; simpa [one_add_one_eq_two] using h2
        rw [h2, zero_mul, zero_add, hm1]
      have hX1 : ((X + 1 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) 1)) = X + 1 := by simp
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hX1, hj0, map_one, one_mul,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hX1, hj1, map_one, one_mul, Nat.sub_zero]
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      have hk1 : k = (k - 2) + 2 := by omega
      rw [hk2]
      conv_lhs => arg 1; rw [hk1]
      have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
      change (X ^ (k - 2 + 2) + (X + 1) ^ (k - 2 + 2) + (X ^ (k - 2 + 1) + (X + 1) ^ (k - 2 + 1)) : (ZMod 2)[X]) =
        X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2))
      calc
        X ^ (k - 2 + 2) + (X + 1) ^ (k - 2 + 2) + (X ^ (k - 2 + 1) + (X + 1) ^ (k - 2 + 1))
            = X ^ (k - 2) * (X ^ 2 + X) + (X + 1) ^ (k - 2) * ((X + 1) ^ 2 + (X + 1)) := by
              rw [pow_add, pow_add, pow_add, pow_add]; ring
        _ = X ^ (k - 2) * (X * (X + 1)) + (X + 1) ^ (k - 2) * (X * (X + 1)) := by
              have h1 : (X + 1 : (ZMod 2)[X]) ^ 2 + (X + 1) = X * (X + 1) := by
                have : (X + 1 : (ZMod 2)[X]) ^ 2 + (X + 1) - X * (X + 1) = 2 * (X + 1) := by ring
                rw [h2z, zero_mul] at this
                exact sub_eq_zero.mp this
              rw [h1]; ring
        _ = X * (X + 1) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) := by ring
    rw [Polynomial.map_mul, hlhs, hrhs] at hmap
    have hXne : (X * (X + 1) : (ZMod 2)[X]) ≠ 0 :=
      mul_ne_zero X_ne_zero (by
        intro h0
        have h1 := congrArg (fun f => f.coeff 1) h0
        simp [coeff_one] at h1)
    have hmap2 : (X * (X + 1) : (ZMod 2)[X]) * (((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) : (ZMod 2)[X]) =
        (X * (X + 1) : (ZMod 2)[X]) * (X ^ (k - 2) + (X + 1) ^ (k - 2)) := hmap
    exact mul_left_cancel₀ (M₀ := (ZMod 2)[X]) hXne hmap2
  exact ⟨R, hRZ, hR, hR_monic, hR_mod2⟩

/-- `X^(k-2) + (X+1)^(k-2)` is squarefree in `(ZMod 2)[X]` for odd `k ≥ 3`. -/
private theorem odd_sum_pow_squarefree {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    Squarefree (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
  let P : (ZMod 2)[X] := X ^ (k - 2) + (X + 1) ^ (k - 2)
  have h2z : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly_zmod2
  have hk2_odd : Odd (k - 2) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m - 1, by omega⟩
  have hderiv : Polynomial.derivative P = X ^ (k - 3) + (X + 1) ^ (k - 3) := by
    dsimp [P]
    rw [derivative_add, derivative_X_pow, derivative_pow, derivative_add, derivative_X, derivative_one,
      add_zero, mul_one]
    have hcast : ((k - 2 : ℕ) : ZMod 2) = 1 := by
      obtain ⟨m, hm⟩ := hk2_odd
      rw [hm]; push_cast; rw [two_eq_zero_zmod2, zero_mul, zero_add]
    rw [hcast, map_one, one_mul, one_mul]
    have : k - 2 - 1 = k - 3 := by omega
    rw [this]
  have hid1 : X * Polynomial.derivative P + P = (X + 1) ^ (k - 3) := by
    rw [hderiv]; dsimp [P]
    have hsub : k - 2 = (k - 3) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have : (X : (ZMod 2)[X]) * (X ^ (k - 3) + (X + 1) ^ (k - 3)) + (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) -
        (X + 1) ^ (k - 3) = 2 * (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * X) := by ring
    rw [h2z, zero_mul] at this
    exact sub_eq_zero.mp this
  have hid2 : (X + 1) * Polynomial.derivative P + P = X ^ (k - 3) := by
    rw [hderiv]; dsimp [P]
    have hsub : k - 2 = (k - 3) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have : ((X : (ZMod 2)[X]) + 1) * (X ^ (k - 3) + (X + 1) ^ (k - 3)) + (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) -
        X ^ (k - 3) = 2 * (X ^ (k - 3) * X + (X + 1) ^ (k - 3) * (X + 1)) := by ring
    rw [h2z, zero_mul] at this
    exact sub_eq_zero.mp this
  intro d hd
  have hdP : d ∣ P := dvd_trans (dvd_mul_left d d) hd
  have hdP' : d ∣ Polynomial.derivative P := by
    obtain ⟨q, hq⟩ := hd
    have hder := congrArg Polynomial.derivative hq
    rw [derivative_mul, derivative_mul] at hder
    refine ⟨d * Polynomial.derivative q + (Polynomial.derivative d * q + Polynomial.derivative d * q), ?_⟩
    rw [hder]; ring
  have hd1 : d ∣ (X + 1) ^ (k - 3) := by rw [← hid1]; exact dvd_add (dvd_mul_of_dvd_right hdP' X) hdP
  have hd2 : d ∣ X ^ (k - 3) := by rw [← hid2]; exact dvd_add (dvd_mul_of_dvd_right hdP' (X + 1)) hdP
  have hcop0 : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop : IsCoprime (X ^ (k - 3) : (ZMod 2)[X]) ((X + 1) ^ (k - 3)) := hcop0.pow
  obtain ⟨u, v, huv⟩ := hcop
  have hd1' : d ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hd2 u) (dvd_mul_of_dvd_right hd1 v)
  exact isUnit_of_dvd_one hd1'

/-- Helper: in `Q = (ZMod (2^e))[X] / (H_e)` with `H_e` monic of degree `≥ 1`, the scalar map
`ZMod (2^e) →+* Q` is injective. -/
private theorem zmod_inj_quotient {e : ℕ} {He : (ZMod (2 ^ e))[X]} (hM : He.Monic)
    (hdeg : 1 ≤ He.natDegree) (c : ZMod (2 ^ e))
    (hc : Ideal.Quotient.mk (Ideal.span {He}) (C c) = 0) : c = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc
  obtain ⟨q, hq⟩ := hc
  by_contra hne
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact hne (by simpa using congrArg (fun f => f.coeff 0) hq)
  have hdegC : (C c).natDegree = 0 := natDegree_C c
  have hdegM : (He * q).natDegree = He.natDegree + q.natDegree :=
    hM.natDegree_mul' hq0
  rw [hq, hdegM] at hdegC
  omega

/-- Helper: lifting a unit from `Q_1` (`mod 2`) to `Q_e` (`mod 2^e`). -/
private theorem isUnit_of_mul_eq_one_add_two {R : Type*} [CommRing R] {e : ℕ}
    (hchar : (2 : R) ^ e = 0) {x y r : R} (hxy : x * y = 1 + 2 * r) : IsUnit x := by
  have hnil : (-(2 * r)) ^ e = 0 := by
    rw [neg_pow, mul_pow, hchar, zero_mul, mul_zero]
  have hinv : (1 + 2 * r) * (∑ i ∈ range e, (-(2 * r)) ^ i) = 1 := by
    have hgeom := geom_sum_mul (-(2 * r)) e
    have h1 : -(2 * r) - 1 = -(1 + 2 * r) := by ring
    rw [hnil, zero_sub, h1] at hgeom
    linear_combination -hgeom
  refine ⟨⟨x, y * ∑ i ∈ range e, (-(2 * r)) ^ i, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hxy, hinv]
  · rw [mul_comm, ← mul_assoc, hxy, hinv]

/-- Helper: `2^r ∣ x - y` lifts by squaring to `2^(r+1) ∣ x^2 - y^2` in any commutative ring. -/
private theorem pow_two_dvd_sub_pow_two_pow {R : Type*} [CommRing R] {x y : R}
    (h0 : (2 : R) ∣ x - y) (r : ℕ) : (2 : R) ^ (r + 1) ∣ x ^ (2 ^ r) - y ^ (2 ^ r) := by
  induction r with
  | zero => simpa using h0
  | succ m ihm =>
    obtain ⟨t, ht⟩ := ihm
    have h2 : (2 : R) ∣ x ^ (2 ^ m) + y ^ (2 ^ m) := by
      have : x ^ (2 ^ m) + y ^ (2 ^ m) = 2 * y ^ (2 ^ m) + (x ^ (2 ^ m) - y ^ (2 ^ m)) := by ring
      rw [this, ht]
      exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) t)
    obtain ⟨u, hu⟩ := h2
    refine ⟨t * u, ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    have hsq : (x ^ (2 ^ m)) ^ 2 - (y ^ (2 ^ m)) ^ 2 =
        (x ^ (2 ^ m) - y ^ (2 ^ m)) * (x ^ (2 ^ m) + y ^ (2 ^ m)) := by ring
    rw [hsq, ht, hu, pow_succ]
    ring

/-- Common setup for `#737475` and `#743105`: given a monic nonconstant factor `H` of `R_odd k`
(`k ≥ 3` odd), construct `Q_e = (ZMod (2^e))[X] / (H_e)` with canonical projection to `Q_1`,
showing `Q_1` is reduced and `a = mk X`, `b = mk (X+1)` are units in `Q_e`. -/
private theorem odd_factor_quotient_setup {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    {R H : ℚ[X]} (hR_monic : R.Monic) (hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hR_mod2 : ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]))
    (hH_monic : H.Monic) (_hH_deg : 1 ≤ H.natDegree) (hH_dvd : H ∣ R)
    (hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (e : ℕ) (he : 1 ≤ e) :
    let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
    let H1 : (ZMod 2)[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)
    let Qe := (ZMod (2 ^ e))[X] ⧸ Ideal.span {He}
    let Q1 := (ZMod 2)[X] ⧸ Ideal.span {H1}
    let a : Qe := Ideal.Quotient.mk _ X
    let b : Qe := Ideal.Quotient.mk _ (X + 1)
    let a1 : Q1 := Ideal.Quotient.mk _ X
    let b1 : Q1 := Ideal.Quotient.mk _ (X + 1)
    He.Monic ∧ He.natDegree = H.natDegree ∧
    (∀ y : Q1, y ^ 2 = 0 → y = 0) ∧
    a1 ^ (k - 2) = b1 ^ (k - 2) ∧
    IsUnit a ∧ IsUnit b ∧
    ∃ π : Qe →+* Q1,
      (∀ p : (ZMod (2 ^ e))[X],
        π (Ideal.Quotient.mk _ p) =
          Ideal.Quotient.mk _ (p.map (ZMod.castHom (Nat.pow_dvd_pow 2 he) (ZMod 2)))) ∧
      (∀ x : Qe, π x = 0 → (2 : Qe) ∣ x) := by
  intro He H1 Qe Q1 a b a1 b1
  have hHL := liftZ2_monic hHZ hH_monic
  have hHe_monic : He.Monic := hHL.1.map ((fun e => (residueWitness e).choose) e)
  have hHe_deg : He.natDegree = H.natDegree := by
    have h2e_gt1 : 1 < 2 ^ e := by
      calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    have : Nontrivial (ZMod (2 ^ e)) := ZMod.nontrivial_iff.mpr (by omega)
    have h1 : He.natDegree = ((fun p h => (liftWitness p h).choose) H hHZ).natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_map, ← Polynomial.leadingCoeff, hHL.1.leadingCoeff, map_one]
      exact one_ne_zero
    rw [h1, hHL.2]
  have hH1_monic : H1.Monic := hHL.1.map ((fun e => (residueWitness e).choose) 1)
  -- H1 divides X^(k-2) + (X+1)^(k-2) in (ZMod 2)[X], hence H1 is squarefree
  have hH1_dvd : H1 ∣ (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]) := by
    obtain ⟨Q, hQ⟩ := hH_dvd
    have hQ_monic : Q.Monic := by
      have hlc : H.leadingCoeff * Q.leadingCoeff = R.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hQ]
      rw [hH_monic.leadingCoeff, hR_monic.leadingCoeff, one_mul] at hlc; exact hlc
    have hQZ : ∀ i, Q.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := monic_dvd_monic_Z2 hQ_monic hR_monic hRZ ⟨H, by rw [mul_comm, hQ]⟩
    have hmul : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) Q hQZ = (fun p h => (liftWitness p h).choose) R hRZ := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, ← hQ]
    refine ⟨((fun p h => (liftWitness p h).choose) Q hQZ).map ((fun e => (residueWitness e).choose) 1), ?_⟩
    rw [← hR_mod2, ← hmul, Polynomial.map_mul]
  have hH1_sf : Squarefree H1 :=
    (odd_sum_pow_squarefree hk hodd).squarefree_of_dvd hH1_dvd
  -- Q1 is reduced (elementary EuclideanDomain argument from Squarefree H1)
  have hQ1_red : ∀ y : Q1, y ^ 2 = 0 → y = 0 := by
    intro y hy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    let g := EuclideanDomain.gcd H1 p
    have hgH : g ∣ H1 := EuclideanDomain.gcd_dvd_left H1 p
    have hgp : g ∣ p := EuclideanDomain.gcd_dvd_right H1 p
    obtain ⟨q, hq⟩ := hgH
    obtain ⟨r, hr⟩ := hgp
    have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hH1_monic.ne_zero hq
    have hbez := EuclideanDomain.gcd_eq_gcd_ab H1 p
    have hcop_qr : IsCoprime q r := by
      refine ⟨EuclideanDomain.gcdA H1 p, EuclideanDomain.gcdB H1 p, ?_⟩
      apply mul_left_cancel₀ hg0
      calc
        g * (EuclideanDomain.gcdA H1 p * q + EuclideanDomain.gcdB H1 p * r)
            = (g * q) * EuclideanDomain.gcdA H1 p + (g * r) * EuclideanDomain.gcdB H1 p := by ring
        _ = H1 * EuclideanDomain.gcdA H1 p + p * EuclideanDomain.gcdB H1 p := by rw [← hq, ← hr]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    obtain ⟨t, ht⟩ := hy
    have hq_dvd_gr2 : q ∣ g * r ^ 2 := by
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hg0
      calc
        g * (g * r ^ 2) = (g * r) ^ 2 := by ring
        _ = p ^ 2 := by rw [← hr]
        _ = H1 * t := ht
        _ = g * (q * t) := by rw [hq, mul_assoc]
    have hq_dvd_g : q ∣ g := (hcop_qr.pow_right (n := 2)).dvd_of_dvd_mul_right hq_dvd_gr2
    have hq2_dvd : q * q ∣ H1 := by
      rw [hq]; exact mul_dvd_mul_right hq_dvd_g q
    have hq_u : IsUnit q := hH1_sf q hq2_dvd
    obtain ⟨uq, huq⟩ := hq_u
    exact ⟨(uq⁻¹ : (ZMod 2)[X]ˣ) * r, by rw [hq, hr, ← huq]; calc
      g * r = g * (↑uq * ↑uq⁻¹ * r) := by rw [Units.mul_inv, one_mul]
      _ = g * ↑uq * (↑uq⁻¹ * r) := by ring⟩
  -- a1^(k-2) = b1^(k-2) in Q1
  have hab1 : a1 ^ (k - 2) = b1 ^ (k - 2) := by
    have h0 : Ideal.Quotient.mk (Ideal.span {H1}) (X ^ (k - 2) + (X + 1) ^ (k - 2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hH1_dvd
    have h1 : a1 ^ (k - 2) + b1 ^ (k - 2) = 0 := by
      rw [map_add, map_pow, map_pow] at h0; exact h0
    have h2z : (2 : Q1) = 0 := by
      change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
      rw [two_eq_zero_poly_zmod2, map_zero]
    have : a1 ^ (k - 2) - b1 ^ (k - 2) = a1 ^ (k - 2) + b1 ^ (k - 2) - 2 * b1 ^ (k - 2) := by ring
    rw [h1, h2z, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Build projection π : Qe →+* Q1
  let castM : ZMod (2 ^ e) →+* ZMod 2 := ZMod.castHom (Nat.pow_dvd_pow 2 he) (ZMod 2)
  have hHe_map : He.map castM = H1 := by
    dsimp [He, H1]
    rw [Polynomial.map_map]
    congr 1
    ext q
    exact red_castHom he q
  let π : Qe →+* Q1 := Ideal.Quotient.lift (Ideal.span {He})
    ((Ideal.Quotient.mk (Ideal.span {H1})).comp (Polynomial.mapRingHom castM)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, hHe_map]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right H1 _)
  have hπ_mk : ∀ p : (ZMod (2 ^ e))[X],
      π (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p.map castM) := fun _ => rfl
  have hπ_ker : ∀ x : Qe, π x = 0 → (2 : Qe) ∣ x := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hπ_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨q1, hq1⟩ := hx
    -- Lift q1 from (ZMod 2)[X] to (ZMod (2^e))[X] via ZMod.val
    let q : (ZMod (2 ^ e))[X] := ∑ i ∈ q1.support, Polynomial.monomial i ((q1.coeff i).val : ZMod (2 ^ e))
    have hq_map : q.map castM = q1 := by
      ext i
      rw [coeff_map]
      dsimp [q]
      rw [finsetSum_coeff]
      have : ∀ j ∈ q1.support, (Polynomial.monomial j ((q1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((q1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    have hdiff_map : (p - He * q).map castM = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hHe_map, hq_map, hq1, sub_self]
    -- Every coefficient of r = p - He * q maps to 0 in ZMod 2, hence is divisible by 2 in ZMod (2^e)
    let r := p - He * q
    let half_r : (ZMod (2 ^ e))[X] := ∑ i ∈ r.support, Polynomial.monomial i (((r.coeff i).val / 2 : ℕ) : ZMod (2 ^ e))
    have hr_eq : r = 2 * half_r := by
      ext i
      have hci : castM (r.coeff i) = 0 := by
        have h := congrArg (fun f => f.coeff i) hdiff_map
        rw [coeff_map, coeff_zero] at h
        exact h
      have hev : 2 ∣ (r.coeff i).val := by
        have h1 : ((r.coeff i).val : ZMod 2) = 0 := by
          simpa [castM] using hci
        exact (ZMod.natCast_eq_zero_iff _ 2).mp h1
      dsimp [half_r]
      rw [show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, coeff_C_mul, finsetSum_coeff]
      have : ∀ j ∈ r.support, (Polynomial.monomial j (((r.coeff j).val / 2 : ℕ) : ZMod (2 ^ e))).coeff i =
          if j = i then (((r.coeff j).val / 2 : ℕ) : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · change r.coeff i = ((2 : ℕ) : ZMod (2 ^ e)) * (((r.coeff i).val / 2 : ℕ) : ZMod (2 ^ e))
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hev, ZMod.natCast_zmod_val]
      · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hi
    refine ⟨Ideal.Quotient.mk _ half_r, ?_⟩
    have hmk : Ideal.Quotient.mk (Ideal.span {He}) p = Ideal.Quotient.mk (Ideal.span {He}) r := by
      dsimp [r]
      rw [map_sub, map_mul]
      have hHe0 : Ideal.Quotient.mk (Ideal.span {He}) He = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton He))
      rw [hHe0, zero_mul, sub_zero]
    rw [hmk, hr_eq, map_mul, map_ofNat]
  -- Units a, b in Qe: first show a1, b1 are units in Q1, then lift via isUnit_of_mul_eq_one_add_two
  have hchar_Qe : (2 : Qe) ^ e = 0 := by
    change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
    rw [← map_pow, show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, ← C_pow,
      two_pow_eq_zero_zmod e, map_zero, map_zero]
  -- In Q1, a1^(k-2) = (a1 + 1)^(k-2) = 1 + a1 * s, so a1 * (a1^(k-3) - s) = 1!
  have ha_unit : IsUnit a := by
    have h1 : ∃ s : Q1, b1 ^ (k - 2) = 1 + a1 * s := by
      have hb1 : b1 = 1 + a1 := by
        dsimp [a1, b1]; rw [map_add, map_one, add_comm]
      rw [hb1]
      clear hb1
      induction (k - 2) with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        obtain ⟨s, hs⟩ := ihm
        exact ⟨s + 1 + a1 * s, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := h1
    have hk3 : k - 2 = (k - 3) + 1 := by omega
    have hinv1 : a1 * (a1 ^ (k - 3) - s) = 1 := by
      have : a1 ^ (k - 2) = a1 * a1 ^ (k - 3) := by rw [hk3, pow_succ']
      linear_combination this.symm + hab1 + hs
    -- Lift (a1^(k-3) - s) to Qe via surjectivity of π
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective y
      let p : (ZMod (2 ^ e))[X] := ∑ i ∈ p1.support, Polynomial.monomial i ((p1.coeff i).val : ZMod (2 ^ e))
      refine ⟨Ideal.Quotient.mk _ p, ?_⟩
      rw [hπ_mk]
      congr 1
      ext i
      rw [coeff_map]
      dsimp [p]
      rw [finsetSum_coeff]
      have : ∀ j ∈ p1.support, (Polynomial.monomial j ((p1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((p1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    obtain ⟨y, hy⟩ := hπ_surj (a1 ^ (k - 3) - s)
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hker : π (a * y - 1) = 0 := by rw [map_sub, map_mul, map_one, hπa, hy, hinv1, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker (a * y - 1) hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm]; exact eq_add_of_sub_eq hr)
  have hb_unit : IsUnit b := by
    have h1 : ∃ s : Q1, a1 ^ (k - 2) = 1 + b1 * s := by
      have ha1 : a1 = 1 + b1 := by
        dsimp [a1, b1]
        have h2z : (2 : Q1) = 0 := by
          change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
          rw [two_eq_zero_poly_zmod2, map_zero]
        have hb1 : Ideal.Quotient.mk (Ideal.span {H1}) (X + 1) =
            Ideal.Quotient.mk (Ideal.span {H1}) X + 1 := by rw [map_add, map_one]
        rw [hb1]
        linear_combination -h2z
      rw [ha1]
      clear ha1
      induction (k - 2) with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        obtain ⟨s, hs⟩ := ihm
        exact ⟨s + 1 + b1 * s, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := h1
    have hk3 : k - 2 = (k - 3) + 1 := by omega
    have hinv1 : b1 * (b1 ^ (k - 3) - s) = 1 := by
      have : b1 ^ (k - 2) = b1 * b1 ^ (k - 3) := by rw [hk3, pow_succ']
      linear_combination this.symm - hab1 + hs
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨p1, rfl⟩ := Ideal.Quotient.mk_surjective y
      let p : (ZMod (2 ^ e))[X] := ∑ i ∈ p1.support, Polynomial.monomial i ((p1.coeff i).val : ZMod (2 ^ e))
      refine ⟨Ideal.Quotient.mk _ p, ?_⟩
      rw [hπ_mk]; congr 1; ext i; rw [coeff_map]; dsimp [p]; rw [finsetSum_coeff]
      have : ∀ j ∈ p1.support, (Polynomial.monomial j ((p1.coeff j).val : ZMod (2 ^ e))).coeff i =
          if j = i then ((p1.coeff j).val : ZMod (2 ^ e)) else 0 := fun j _ => coeff_monomial
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hi
      · rw [map_natCast, ZMod.natCast_zmod_val]
      · rw [map_zero]; exact (Polynomial.notMem_support_iff.mp hi).symm
    obtain ⟨y, hy⟩ := hπ_surj (b1 ^ (k - 3) - s)
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker : π (b * y - 1) = 0 := by rw [map_sub, map_mul, map_one, hπb, hy, hinv1, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker (b * y - 1) hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm]; exact eq_add_of_sub_eq hr)
  exact ⟨hHe_monic, hHe_deg, hQ1_red, hab1, ha_unit, hb_unit, π, hπ_mk, hπ_ker⟩

/-- Formalization of `#743105`: for odd `k ≥ 3` and `l ≥ 4` with `4 ∣ l`,
`R_odd k` and `B_l - B_l(0)` have no common monic nonconstant factor in `ℚ[X]`. -/
private theorem mixed_four_dvd_no_common_factor {k l : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hl : 4 ≤ l) (h4 : 4 ∣ l)
    {R H : ℚ[X]} (hR_monic : R.Monic) (hRZ : ∀ i, R.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hR_mod2 : ((fun p h => (liftWitness p h).choose) R hRZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]))
    (hH_monic : H.Monic) (hH_deg : 1 ≤ H.natDegree)
    (hHR : H ∣ R) (hHl : H ∣ (Polynomial.bernoulli l - C (_root_.bernoulli l))) : False := by
  have hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := monic_dvd_monic_Z2 hH_monic hR_monic hRZ hHR
  obtain ⟨hHe_monic, hHe_deg, hQ1_red, _, ha_u, hb_u, π, hπ_mk, hπ_ker⟩ :=
    odd_factor_quotient_setup hk hodd hR_monic hRZ hR_mod2 hH_monic hH_deg hHR hHZ 2 (by decide)
  let H2 : (ZMod (2 ^ 2))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 2)
  let Q2 := (ZMod (2 ^ 2))[X] ⧸ Ideal.span {H2}
  let a : Q2 := Ideal.Quotient.mk _ X
  let b : Q2 := Ideal.Quotient.mk _ (X + 1)
  -- Show 2 • (B_l(X) - B_l(0)) = (X^l + (X+1)^l - 1) + 4 * (...) in Z2[X]
  have hPl_Z2 : ∀ i, ((2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l))).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    intro i
    rw [smul_sub, coeff_sub, coeff_smul, coeff_smul, coeff_C]
    refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).sub_mem (two_smul_bernoulli_mem_Z2 l i) ?_
    split_ifs
    · simpa [smul_eq_mul] using two_mul_bernoulli_mem_Z2 l
    · simp [Subring.copy]
  have hPl_eq : (2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l)) =
      (X ^ l + (X + 1) ^ l - 1) +
      ∑ j ∈ Ico 1 l, ((2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ)) •
        (X ^ (l - j) + (X + 1) ^ (l - j) - 1) := by
    have hdup := bernoulli_duplication_sum l
    have hdup0 := congrArg (Polynomial.eval 0) hdup
    simp only [eval_smul, bernoulli_eval_zero, smul_eq_mul, eval_finsetSum, eval_add,
      eval_pow, eval_X, eval_one, zero_add, one_pow] at hdup0
    rw [smul_sub, hdup, show (2 : ℚ) • C (_root_.bernoulli l) = C ((2 : ℚ) * _root_.bernoulli l) by
      rw [smul_eq_C_mul, ← map_mul], hdup0, map_sum]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ]
    have h0mem : 0 ∈ range l := mem_range.mpr (by omega)
    conv_lhs => arg 1; rw [← Finset.add_sum_erase _ _ h0mem]
    have hIco : (range l).erase 0 = Ico 1 l := by ext x; simp; omega
    rw [hIco]
    have hlast : (((2 : ℚ) ^ l * _root_.bernoulli l * (l.choose l : ℚ)) • (X ^ (l - l) + (X + 1) ^ (l - l)) -
        C ((2 : ℚ) ^ l * _root_.bernoulli l * (l.choose l : ℚ) * ((0 : ℚ) ^ (l - l) + 1))) = 0 := by
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        smul_eq_C_mul, map_mul, map_add, map_one]
      ring
    rw [hlast, add_zero]
    congr 1
    · simp only [pow_zero, _root_.bernoulli_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, Nat.sub_zero, one_smul, zero_pow (by omega : l ≠ 0), zero_add, map_one]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_Ico] at hj
      have h0p : (0 : ℚ) ^ (l - j) = 0 := zero_pow (by omega)
      rw [h0p, zero_add, mul_one, smul_sub, smul_eq_C_mul, smul_eq_C_mul, mul_one]
  -- Every term in ∑_{j ∈ Ico 1 l} vanishes under red 2 (divisible by 4 in Z2)!
  have hterm4 : ∀ j ∈ Ico 1 l,
      (fun e => (residueWitness e).choose) 2 ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ = 0 := by
    have hred4 : (fun e => (residueWitness e).choose) 2 ⟨(4 : ℚ), natCast_mem_Z2 4⟩ = 0 := by
      have h := red_natCast 2 4
      have h4z : ((4 : ℕ) : ZMod (2 ^ 2)) = 0 := rfl
      rw [h4z] at h
      simpa only [Nat.cast_ofNat] using h
    intro j hj
    rw [mem_Ico] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hj2
    · -- j = 1: 2 * (-1/2) * l = -l, and 4 ∣ l!
      have hval : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (l.choose 1 : ℚ), dup_coeff_mem_Z2 l 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
          -⟨(l : ℚ), natCast_mem_Z2 l⟩ := by
        apply Subtype.ext; simp [_root_.bernoulli_one]; ring
      rw [hval, map_neg, red_natCast 2 l]
      obtain ⟨m, hm⟩ := h4
      rw [hm]; push_cast
      have : (4 : ZMod (2 ^ 2)) = 0 := rfl
      rw [this, zero_mul, neg_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj2) with rfl | hj3
      · -- j = 2: 4 * (1/6) * C(l, 2) = l*(l-1)/3, and 4 ∣ l!
        obtain ⟨m, hm⟩ := h4
        have hval : (⟨(2 : ℚ) ^ 2 * _root_.bernoulli 2 * (l.choose 2 : ℚ), dup_coeff_mem_Z2 l 2⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
            ⟨(4 : ℚ), natCast_mem_Z2 4⟩ *
            ⟨((m * (l - 1) : ℕ) : ℚ) / (3 : ℤ), div_odd_mem_Z2 (natCast_mem_Z2 _) (by decide)⟩ := by
          apply Subtype.ext
          simp only [Subring.coe_mul]
          have hB2 : _root_.bernoulli 2 = 1 / 6 := by
            rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
          have hch2 : (l.choose 2 : ℚ) = (l : ℚ) * ((l - 1 : ℕ) : ℚ) / 2 := by
            rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self l).two_dvd]
            push_cast; rfl
          rw [hB2, hch2, hm]; push_cast; ring
        rw [hval, map_mul, hred4, zero_mul]
      · -- j >= 3: 2^j * B_j = 4 * 2^(j-3) * (2 * B_j)!
        have hval : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
            ⟨(4 : ℚ), natCast_mem_Z2 4⟩ *
            ⟨(2 : ℚ) ^ (j - 3) * ((2 : ℚ) * _root_.bernoulli j) * (l.choose j : ℚ),
              (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) _) (two_mul_bernoulli_mem_Z2 j))
                (natCast_mem_Z2 _)⟩ := by
          apply Subtype.ext
          simp only [Subring.coe_mul]
          have hpow : (2 : ℚ) ^ j = 4 * ((2 : ℚ) ^ (j - 3) * 2) := by
            have hje : j = (j - 3) + 3 := by omega
            conv_lhs => rw [hje]
            rw [pow_add]; ring
          rw [hpow]; ring
        rw [hval, map_mul, hred4, zero_mul]
  -- H ∣ (B_l - B_l(0)) implies H2 ∣ (liftZ2 (2 • (B_l - B_l(0)))).map (red 2) = X^l + (X+1)^l - 1!
  have hBl_monic : (Polynomial.bernoulli l - C (_root_.bernoulli l)).Monic := by
    have hdeg : (Polynomial.bernoulli l).natDegree = l := by
      apply le_antisymm
      · rw [Polynomial.bernoulli]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le l j)
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [coeff_bernoulli, if_pos le_rfl, Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]
        norm_num
    have hBk_monic : (Polynomial.bernoulli l).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_bernoulli, if_pos le_rfl,
        Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self]; norm_num
    have hdeg_lt : (C (_root_.bernoulli l)).natDegree < (Polynomial.bernoulli l).natDegree := by
      rw [natDegree_C, hdeg]; omega
    exact hBk_monic.sub_of_left (Polynomial.degree_lt_degree hdeg_lt)
  obtain ⟨Ql, hQl⟩ := hHl
  have h2Ql : H * ((2 : ℚ) • Ql) = (2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l)) := by
    rw [mul_smul_comm, ← hQl]
  -- Since H is monic and in Z2[X], and H * (2 • Ql) ∈ Z2[X], we get 2 • Ql ∈ Z2[X]!
  have h2Ql_Z2 : ∀ i, ((2 : ℚ) • Ql).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    let HZ2 := (fun p h => (liftWitness p h).choose) H hHZ
    let PZ2 := (fun p h => (liftWitness p h).choose) ((2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l))) hPl_Z2
    have hHL := liftZ2_monic hHZ hH_monic
    let QZ2 := PZ2 /ₘ HZ2
    let RZ2 := PZ2 %ₘ HZ2
    have hdiv := Polynomial.modByMonic_add_div PZ2 HZ2
    have hmap_div := congrArg (Polynomial.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, ← h2Ql] at hmap_div
    have hdegR : (RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype).natDegree < H.natDegree ∨ RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = 0 := by
      by_cases h0 : RZ2 = 0
      · right; rw [h0, Polynomial.map_zero]
      · left
        have hd2 := Polynomial.degree_modByMonic_lt PZ2 hHL.1
        rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, ← hHL.2]
        have hlt_deg : (RZ2.natDegree : WithBot ℕ) < (HZ2.natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree h0, ← Polynomial.degree_eq_natDegree hHL.1.ne_zero]
          exact hd2
        exact WithBot.coe_lt_coe.mp hlt_deg
    have hR0 : RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = 0 := by
      by_contra hne
      have hlt : (RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype).natDegree < H.natDegree := hdegR.resolve_right hne
      have hdvdR : H ∣ RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := ⟨(2 : ℚ) • Ql - QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype, by
        dsimp [RZ2, QZ2]; linear_combination hmap_div⟩
      obtain ⟨T, hT⟩ := hdvdR
      have hT0 : T ≠ 0 := by intro h0; rw [h0, mul_zero] at hT; exact hne hT
      have hdegM : (H * T).natDegree = H.natDegree + T.natDegree := hH_monic.natDegree_mul' hT0
      rw [hT, hdegM] at hlt
      omega
    have hQeq : (2 : ℚ) • Ql = QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := by
      apply mul_left_cancel₀ hH_monic.ne_zero
      rw [hR0, zero_add] at hmap_div
      exact hmap_div.symm
    intro i
    rw [hQeq, coeff_map]
    exact (QZ2.coeff i).2
  -- Map h2Ql into Q2: a^l + b^l = 1 in Q2!
  have hab_l : a ^ l + b ^ l = 1 := by
    have hmul_Z2 : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Ql) h2Ql_Z2 =
        (fun p h => (liftWitness p h).choose) ((2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l))) hPl_Z2 := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, h2Ql]
    have hmap_l : ((fun p h => (liftWitness p h).choose) ((2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l))) hPl_Z2).map ((fun e => (residueWitness e).choose) 2) =
        X ^ l + (X + 1) ^ l - 1 := by
      have hsum_Z2 : (fun p h => (liftWitness p h).choose) ((2 : ℚ) • (Polynomial.bernoulli l - C (_root_.bernoulli l))) hPl_Z2 =
          (X ^ l + (X + 1) ^ l - 1) +
          ∑ j ∈ Ico 1 l,
            C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (l - j) + (X + 1) ^ (l - j) - 1) := by
        apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
        rw [map_subtype_liftZ2, hPl_eq, Polynomial.map_add, Polynomial.map_sum]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [smul_eq_C_mul]
      rw [hsum_Z2, Polynomial.map_add, Polynomial.map_sum]
      have hzero_sum : ∑ j ∈ Ico 1 l,
          (C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
            (X ^ (l - j) + (X + 1) ^ (l - j) - 1)).map ((fun e => (residueWitness e).choose) 2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Polynomial.map_mul, Polynomial.map_C, hterm4 j hj, map_zero, zero_mul]
      rw [hzero_sum, add_zero]
      simp
    have hdvd2 : H2 ∣ (X ^ l + (X + 1) ^ l - 1) := by
      refine ⟨((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Ql) h2Ql_Z2).map ((fun e => (residueWitness e).choose) 2), ?_⟩
      rw [← hmap_l, ← hmul_Z2, Polynomial.map_mul]
    have h0 : Ideal.Quotient.mk (Ideal.span {H2}) (X ^ l + (X + 1) ^ l - 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hdvd2
    have h1 : a ^ l + b ^ l - 1 = 0 := by
      rw [map_sub, map_add, map_pow, map_pow, map_one] at h0; exact h0
    exact sub_eq_zero.mp h1
  -- Write l = 2 * m; in Q1, (π(a^m + b^m - 1))^2 = 0 -> π(a^m + b^m - 1) = 0 -> 2 ∣ a^m + b^m - 1
  obtain ⟨r4, hr4⟩ := h4
  let m := 2 * r4
  have hlm : l = 2 * m := by omega
  have hsq1 : (π (a ^ m + b ^ m - 1)) ^ 2 = 0 := by
    have h2z : (2 : (ZMod 2)[X] ⧸ Ideal.span {((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)}) = 0 := by
      change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
      rw [two_eq_zero_poly_zmod2, map_zero]
    have hchar2 : ∀ x y : (ZMod 2)[X] ⧸ Ideal.span {((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)},
        (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      have : (x + y) ^ 2 - (x ^ 2 + y ^ 2) = 2 * (x * y) := by ring
      rw [h2z, zero_mul] at this; exact sub_eq_zero.mp this
    have hneg2 : ∀ x : (ZMod 2)[X] ⧸ Ideal.span {((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)}, -x = x := fun x => by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z, zero_mul]
    have hpow_a : (π (a ^ m)) ^ 2 = π (a ^ l) := by
      rw [← map_pow, ← pow_mul, mul_comm m 2, ← hlm]
    have hpow_b : (π (b ^ m)) ^ 2 = π (b ^ l) := by
      rw [← map_pow, ← pow_mul, mul_comm m 2, ← hlm]
    rw [map_sub, map_add, map_one, sub_eq_add_neg, hneg2, hchar2, hchar2, one_pow,
      hpow_a, hpow_b, ← map_add, hab_l, map_one, ← two_mul, h2z, zero_mul]
  have hker := hQ1_red _ hsq1
  obtain ⟨w, hw⟩ := hπ_ker (a ^ m + b ^ m - 1) hker
  have h4z : (4 : Q2) = 0 := by
    change Ideal.Quotient.mk _ (C (4 : ZMod (2 ^ 2))) = 0
    have : (4 : ZMod (2 ^ 2)) = 0 := rfl
    rw [this, map_zero, map_zero]
  have hsq2 : (a ^ m + b ^ m - 1) ^ 2 = 0 := by
    rw [hw, mul_pow, show (2 : Q2) ^ 2 = 4 by norm_num, h4z, zero_mul]
  have h2ab : (2 : Q2) * (a * b) ^ m = 0 := by
    have hexp : (a ^ m + b ^ m - 1) ^ 2 =
        (a ^ l + b ^ l - 1) + 2 * (a * b) ^ m - 2 * (a ^ m + b ^ m - 1) := by
      rw [hlm, mul_pow, pow_mul, pow_mul]; ring
    rw [hexp, hab_l, sub_self, zero_add, hw, ← mul_assoc, show (2 : Q2) * 2 = 4 by norm_num,
      h4z, zero_mul, sub_zero] at hsq2
    exact hsq2
  have hab_u : IsUnit ((a * b) ^ m) := (ha_u.mul hb_u).pow m
  have h2eq0 : (2 : Q2) = 0 := by
    obtain ⟨u, hu⟩ := hab_u
    have := congrArg (fun x : Q2 => x * (u⁻¹ : Q2ˣ)) h2ab
    rw [mul_assoc, ← hu, Units.mul_inv, mul_one, zero_mul] at this
    exact this
  have h2z4 : (2 : ZMod (2 ^ 2)) = 0 := zmod_inj_quotient hHe_monic (by omega) 2 h2eq0
  exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) h2z4

/-- Helper for `#737475`: if `H` is monic `2`-integral and `H ∣ Rm` where
`B_m = X*(X-1)*(X-1/2)*Rm`, then the duplication sum for `2 • B_m` vanishes in `Q_e`. -/
private theorem odd_bernoulli_eval_zero_Qe {H : ℚ[X]} (hH_monic : H.Monic)
    (hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) (e : ℕ) (m : ℕ) (Rm : ℚ[X])
    (hRm_eq : Polynomial.bernoulli m = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rm)
    (hHRm : H ∣ Rm) :
    let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
    let a : (ZMod (2 ^ e))[X] ⧸ Ideal.span {He} := Ideal.Quotient.mk _ X
    let b : (ZMod (2 ^ e))[X] ⧸ Ideal.span {He} := Ideal.Quotient.mk _ (X + 1)
    ∑ j ∈ range (m + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ), dup_coeff_mem_Z2 m j⟩))) *
      (a ^ (m - j) + b ^ (m - j)) = 0 := by
  intro He a b
  obtain ⟨Qm, hQm⟩ := hHRm
  have h2Bm : H * ((X * (X - 1) * (2 * X - 1)) * Qm) = (2 : ℚ) • Polynomial.bernoulli m := by
    rw [hRm_eq, hQm, smul_eq_C_mul]
    have h1 : C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ))) = X * (X - 1) * (2 * X - 1) := by
      have h12 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by rw [← map_mul]; norm_num
      have h2c : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
      calc C (2 : ℚ) * (X * (X - 1) * (X - C (1 / 2 : ℚ)))
          = X * (X - 1) * (C (2 : ℚ) * X - C (2 : ℚ) * C (1 / 2 : ℚ)) := by ring
        _ = X * (X - 1) * (2 * X - 1) := by rw [h12, h2c]
    calc
      H * (X * (X - 1) * (2 * X - 1) * Qm)
          = X * (X - 1) * (2 * X - 1) * (H * Qm) := by ring
      _ = C 2 * (X * (X - 1) * (X - C (1 / 2 : ℚ))) * (H * Qm) := by rw [h1]
      _ = C 2 * (X * (X - 1) * (X - C (1 / 2 : ℚ)) * (H * Qm)) := by ring
  have hquotZ : ∀ i, ((X * (X - 1) * (2 * X - 1)) * Qm).coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    let HZ2 := (fun p h => (liftWitness p h).choose) H hHZ
    let PZ2 := (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)
    have hHL := liftZ2_monic hHZ hH_monic
    let QZ2 := PZ2 /ₘ HZ2
    let RZ2 := PZ2 %ₘ HZ2
    have hdiv := Polynomial.modByMonic_add_div PZ2 HZ2
    have hmap_div := congrArg (Polynomial.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, ← h2Bm] at hmap_div
    have hR0 : RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype = 0 := by
      by_contra hne
      have h0 : RZ2 ≠ 0 := by intro hz; rw [hz, Polynomial.map_zero] at hne; exact hne rfl
      have hlt : (RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype).natDegree < H.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective, ← hHL.2]
        have hlt_deg : (RZ2.natDegree : WithBot ℕ) < (HZ2.natDegree : WithBot ℕ) := by
          rw [← Polynomial.degree_eq_natDegree h0, ← Polynomial.degree_eq_natDegree hHL.1.ne_zero]
          exact Polynomial.degree_modByMonic_lt PZ2 hHL.1
        exact WithBot.coe_lt_coe.mp hlt_deg
      obtain ⟨T, hT⟩ : H ∣ RZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype :=
        ⟨(X * (X - 1) * (2 * X - 1)) * Qm - QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype, by
          dsimp [RZ2, QZ2]; linear_combination hmap_div⟩
      have hT0 : T ≠ 0 := by intro hz; rw [hz, mul_zero] at hT; exact hne hT
      rw [hT, hH_monic.natDegree_mul' hT0] at hlt; omega
    have hQeq : (X * (X - 1) * (2 * X - 1)) * Qm = QZ2.map (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype := by
      apply mul_left_cancel₀ hH_monic.ne_zero
      rw [hR0, zero_add] at hmap_div; exact hmap_div.symm
    intro i; rw [hQeq, coeff_map]; exact (QZ2.coeff i).2
  have hmul_Z2 : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) ((X * (X - 1) * (2 * X - 1)) * Qm) hquotZ =
      (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m) := by
    apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
    rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, h2Bm]
  have hsum_Z2 : (fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m) =
      ∑ j ∈ range (m + 1),
        C (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (m.choose j : ℚ), dup_coeff_mem_Z2 m j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) *
        (X ^ (m - j) + (X + 1) ^ (m - j)) := by
    apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
    rw [map_subtype_liftZ2, bernoulli_duplication_sum m, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [smul_eq_C_mul]
    ring
  have hdvd_e : He ∣ ((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)).map ((fun e => (residueWitness e).choose) e) := by
    refine ⟨((fun p h => (liftWitness p h).choose) ((X * (X - 1) * (2 * X - 1)) * Qm) hquotZ).map ((fun e => (residueWitness e).choose) e), ?_⟩
    rw [← hmul_Z2, Polynomial.map_mul]
  have h0 : Ideal.Quotient.mk (Ideal.span {He})
      (((fun p h => (liftWitness p h).choose) ((2 : ℚ) • Polynomial.bernoulli m) (two_smul_bernoulli_mem_Z2 m)).map ((fun e => (residueWitness e).choose) e)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hdvd_e
  rw [hsum_Z2, Polynomial.map_sum, map_sum] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hX1 : ((X + 1 : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)[X]).map ((fun e => (residueWitness e).choose) e)) = X + 1 := by simp
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_pow, map_X, hX1, map_mul, map_add, map_pow, map_pow]

set_option maxHeartbeats 600000 in
/-- Formalization of `#737475`: for odd `3 ≤ k < l`,
`R_odd k` and `R_odd l` have no common monic nonconstant factor in `ℚ[X]`. -/
private theorem even_even_no_common_factor {k l : ℕ} (hk : 3 ≤ k) (hodd_k : Odd k)
    (hodd_l : Odd l) (hkl : k < l)
    {Rk Rl H : ℚ[X]}
    (hRk_eq : Polynomial.bernoulli k = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rk)
    (hRl_eq : Polynomial.bernoulli l = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rl)
    (hRk_monic : Rk.Monic) (hRkZ : ∀ i, Rk.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hRk_mod2 : ((fun p h => (liftWitness p h).choose) Rk hRkZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (k - 2) + (X + 1) ^ (k - 2) : (ZMod 2)[X]))
    (hRl_monic : Rl.Monic) (hRlZ : ∀ i, Rl.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))
    (hRl_mod2 : ((fun p h => (liftWitness p h).choose) Rl hRlZ).map ((fun e => (residueWitness e).choose) 1) = (X ^ (l - 2) + (X + 1) ^ (l - 2) : (ZMod 2)[X]))
    (hH_monic : H.Monic) (hH_deg : 1 ≤ H.natDegree)
    (hHRk : H ∣ Rk) (hHRl : H ∣ Rl) : False := by
  -- Write l - k = 2^s * u with s ≥ 1 and Odd u
  obtain ⟨s, u, hd_eq, hu_odd⟩ := nat_split_two (l - k) (by omega)
  have hs : 1 ≤ s := by
    by_contra! hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, pow_zero, one_mul] at hd_eq
    have hev : Even (l - k) := by
      obtain ⟨ak, hak⟩ := hodd_k; obtain ⟨al, hal⟩ := hodd_l; exact ⟨al - ak, by omega⟩
    rw [hd_eq] at hev
    exact (Nat.not_even_iff_odd.mpr hu_odd) hev
  have hl_eq : l = k + 2 ^ s * u := by omega
  let e := s + 1
  have hHZ : ∀ i, H.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := monic_dvd_monic_Z2 hH_monic hRk_monic hRkZ hHRk
  obtain ⟨hHe_monic, hHe_deg, hQ1_red, habk1, ha_u, hb_u, π, hπ_mk, hπ_ker⟩ :=
    odd_factor_quotient_setup hk hodd_k hRk_monic hRkZ hRk_mod2 hH_monic hH_deg hHRk hHZ e (by omega)
  let He : (ZMod (2 ^ e))[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) e)
  let H1 : (ZMod 2)[X] := ((fun p h => (liftWitness p h).choose) H hHZ).map ((fun e => (residueWitness e).choose) 1)
  let Qe := (ZMod (2 ^ e))[X] ⧸ Ideal.span {He}
  let Q1 := (ZMod 2)[X] ⧸ Ideal.span {H1}
  let a : Qe := Ideal.Quotient.mk _ X
  let b : Qe := Ideal.Quotient.mk _ (X + 1)
  let a1 : Q1 := Ideal.Quotient.mk _ X
  let b1 : Q1 := Ideal.Quotient.mk _ (X + 1)
  have h2z_Q1 : (2 : Q1) = 0 := by
    change Ideal.Quotient.mk _ (2 : (ZMod 2)[X]) = 0
    rw [two_eq_zero_poly_zmod2, map_zero]
  have hneg_Q1 : ∀ x : Q1, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2z_Q1, zero_mul]
  have hsq_Q1 : ∀ x y : Q1, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    have : (x + y) ^ 2 - (x ^ 2 + y ^ 2) = 2 * (x * y) := by ring
    rw [h2z_Q1, zero_mul] at this; exact sub_eq_zero.mp this
  -- Also a1^(l-2) = b1^(l-2) in Q1
  have habl1 : a1 ^ (l - 2) = b1 ^ (l - 2) := by
    obtain ⟨Ql, hQl⟩ := hHRl
    have hQl_monic : Ql.Monic := by
      have hlc : H.leadingCoeff * Ql.leadingCoeff = Rl.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hQl]
      rw [hH_monic.leadingCoeff, hRl_monic.leadingCoeff, one_mul] at hlc; exact hlc
    have hQlZ : ∀ i, Ql.coeff i ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) :=
      monic_dvd_monic_Z2 hQl_monic hRl_monic hRlZ ⟨H, by rw [mul_comm, hQl]⟩
    have hmul : (fun p h => (liftWitness p h).choose) H hHZ * (fun p h => (liftWitness p h).choose) Ql hQlZ = (fun p h => (liftWitness p h).choose) Rl hRlZ := by
      apply Polynomial.map_injective (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).subtype Subtype.val_injective
      rw [Polynomial.map_mul, map_subtype_liftZ2, map_subtype_liftZ2, map_subtype_liftZ2, ← hQl]
    have hH1_dvd_l : H1 ∣ (X ^ (l - 2) + (X + 1) ^ (l - 2) : (ZMod 2)[X]) := by
      refine ⟨((fun p h => (liftWitness p h).choose) Ql hQlZ).map ((fun e => (residueWitness e).choose) 1), ?_⟩
      rw [← hRl_mod2, ← hmul, Polynomial.map_mul]
    have h0 : Ideal.Quotient.mk (Ideal.span {H1}) (X ^ (l - 2) + (X + 1) ^ (l - 2)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hH1_dvd_l
    have h1 : a1 ^ (l - 2) + b1 ^ (l - 2) = 0 := by rw [map_add, map_pow, map_pow] at h0; exact h0
    have : a1 ^ (l - 2) - b1 ^ (l - 2) = a1 ^ (l - 2) + b1 ^ (l - 2) - 2 * b1 ^ (l - 2) := by ring
    rw [h1, h2z_Q1, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Deduce a1^u = b1^u in Q1 (hence 2 ∣ a^u - b^u in Qe)
  have habu1 : a1 ^ u = b1 ^ u := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hb1_u : IsUnit b1 := hπb ▸ hb_u.map π
    have hdiff_pow : (a1 ^ u + b1 ^ u) ^ (2 ^ s) = 0 := by
      have hpow2 : ∀ r : ℕ, (a1 ^ u + b1 ^ u) ^ (2 ^ r) = a1 ^ (2 ^ r * u) + b1 ^ (2 ^ r * u) := by
        intro r
        induction r with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_mul, ihm, hsq_Q1, ← pow_mul, ← pow_mul]
          have hexp : 2 ^ m * u * 2 = 2 ^ m * 2 * u := by ring
          rw [hexp]
      rw [hpow2 s]
      have hlk2 : l - 2 = (k - 2) + 2 ^ s * u := by omega
      have hmul : b1 ^ (k - 2) * (a1 ^ (2 ^ s * u) + b1 ^ (2 ^ s * u)) = 0 := by
        have h1 : b1 ^ (k - 2) * a1 ^ (2 ^ s * u) = a1 ^ (l - 2) := by
          rw [← habk1, ← pow_add, hlk2]
        have h2 : b1 ^ (k - 2) * b1 ^ (2 ^ s * u) = b1 ^ (l - 2) := by
          rw [← pow_add, hlk2]
        rw [mul_add, h1, h2, habl1, ← two_mul, h2z_Q1, zero_mul]
      obtain ⟨ub, hub⟩ := hb1_u.pow (k - 2)
      have := congrArg (fun x : Q1 => (ub⁻¹ : Q1ˣ) * x) hmul
      rw [← mul_assoc, ← hub, Units.inv_mul, one_mul, mul_zero] at this
      exact this
    -- Reduce (a1^u + b1^u)^(2^s) = 0 down to a1^u + b1^u = 0 via hQ1_red!
    have hzero : ∀ r : ℕ, ∀ y : Q1, y ^ (2 ^ r) = 0 → y = 0 := by
      intro r
      induction r with
      | zero => intro y hy; simpa using hy
      | succ m ihm =>
        intro y hy
        rw [pow_succ', pow_mul] at hy
        exact hQ1_red y (ihm (y ^ 2) hy)
    have hsum0 := hzero s (a1 ^ u + b1 ^ u) hdiff_pow
    have : a1 ^ u - b1 ^ u = a1 ^ u + b1 ^ u - 2 * b1 ^ u := by ring
    rw [hsum0, h2z_Q1, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  -- Lift to a^(l-k) = b^(l-k) in Qe!
  have hab_diff : a ^ (2 ^ s * u) = b ^ (2 ^ s * u) := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker : π (a ^ u - b ^ u) = 0 := by
      rw [map_sub, map_pow, map_pow, hπa, hπb, habu1, sub_self]
    have h2dvd := hπ_ker (a ^ u - b ^ u) hker
    have hdvd_e := pow_two_dvd_sub_pow_two_pow h2dvd s
    rw [← pow_mul, ← pow_mul, mul_comm u (2 ^ s)] at hdvd_e
    have h2e0 : (2 : Qe) ^ (s + 1) = 0 := by
      change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
      rw [← map_pow, show (2 : (ZMod (2 ^ e))[X]) = C 2 from rfl, ← C_pow,
        two_pow_eq_zero_zmod e, map_zero, map_zero]
    obtain ⟨t, ht⟩ := hdvd_e
    rw [h2e0, zero_mul] at ht
    exact sub_eq_zero.mp ht
  -- Show (2 • B_k)(a) = 0 and (2 • B_l)(a) = 0 in Qe!
  have hPk0 := odd_bernoulli_eval_zero_Qe hH_monic hHZ e k Rk hRk_eq hHRk
  have hPl0 := odd_bernoulli_eval_zero_Qe hH_monic hHZ e l Rl hRl_eq hHRl
  have hPk0_ext : ∑ j ∈ range (l + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    have hsub : range (k + 1) ⊆ range (l + 1) := Finset.range_mono (by omega)
    have hlk : a ^ l = a ^ k * a ^ (2 ^ s * u) := by rw [hl_eq, pow_add]
    have heq_sum : ∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
        (a ^ k * (a ^ (l - j) + b ^ (l - j))) =
        a ^ l * ∑ j ∈ range (k + 1),
          (Ideal.Quotient.mk (Ideal.span {He})
            (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
          (a ^ (k - j) + b ^ (k - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hpow_eq : a ^ k * (a ^ (l - j) + b ^ (l - j)) = a ^ l * (a ^ (k - j) + b ^ (k - j)) := by
          have h1 : k + (l - j) = l + (k - j) := by omega
          have h2 : l - j = (k - j) + 2 ^ s * u := by omega
          rw [mul_add, mul_add]
          have ha_part : a ^ k * a ^ (l - j) = a ^ l * a ^ (k - j) := by
            rw [← pow_add, ← pow_add, h1]
          have hb_part : a ^ k * b ^ (l - j) = a ^ l * b ^ (k - j) := by
            calc a ^ k * b ^ (l - j)
                = a ^ k * b ^ ((k - j) + 2 ^ s * u) := by rw [h2]
              _ = a ^ k * (b ^ (k - j) * b ^ (2 ^ s * u)) := by congr 1; exact pow_add b (k - j) (2 ^ s * u)
              _ = a ^ k * (b ^ (k - j) * a ^ (2 ^ s * u)) := by rw [← hab_diff]
              _ = (a ^ k * a ^ (2 ^ s * u)) * b ^ (k - j) := by ring
              _ = a ^ l * b ^ (k - j) := by rw [← hlk]
          rw [ha_part, hb_part]
        rw [hpow_eq]; ring
      · intro j _ hjk
        have hgt : k < j := by rw [mem_range] at hjk; omega
        have hch0 : k.choose j = 0 := Nat.choose_eq_zero_of_lt hgt
        have hval0 : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 0 := by
          apply Subtype.ext; simp [hch0]
        rw [hval0, map_zero, map_zero, map_zero, zero_mul]
    rw [heq_sum, hPk0, mul_zero]
  have hcomb : ∑ j ∈ range (l + 1),
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    have hdiff : a ^ k * (∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩))) *
        (a ^ (l - j) + b ^ (l - j))) -
      (∑ j ∈ range (l + 1),
        (Ideal.Quotient.mk (Ideal.span {He})
          (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩))) *
        (a ^ k * (a ^ (l - j) + b ^ (l - j)))) = 0 := by
      rw [hPl0, mul_zero, hPk0_ext, sub_self]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
    rw [← hdiff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub_Z2 : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ), dup_coeff_mem_Z2 l j⟩ -
        ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ), dup_coeff_mem_Z2 k j⟩ := by
      apply Subtype.ext
      change (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)) =
        (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) - (2 : ℚ) ^ j * _root_.bernoulli j * (k.choose j : ℚ)
      ring
    rw [hsub_Z2, map_sub, map_sub, map_sub]
    ring
  have hj0 : (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * ((l.choose 0 : ℚ) - (k.choose 0 : ℚ)), dup_coeff_diff_mem_Z2 k l 0⟩))) *
      (a ^ k * (a ^ (l - 0) + b ^ (l - 0))) = 0 := by
    have h0 : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * ((l.choose 0 : ℚ) - (k.choose 0 : ℚ)), dup_coeff_diff_mem_Z2 k l 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 0 := by
      apply Subtype.ext; simp
    rw [h0, map_zero, map_zero, map_zero, zero_mul]
  have hj2 : (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 2 * _root_.bernoulli 2 * ((l.choose 2 : ℚ) - (k.choose 2 : ℚ)), dup_coeff_diff_mem_Z2 k l 2⟩))) *
      (a ^ k * (a ^ (l - 2) + b ^ (l - 2))) = 0 := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hker2 : π (a ^ (l - 2) + b ^ (l - 2)) = 0 := by
      rw [map_add, map_pow, map_pow, hπa, hπb, habl1, ← two_mul, h2z_Q1, zero_mul]
    obtain ⟨w2, hw2⟩ := hπ_ker (a ^ (l - 2) + b ^ (l - 2)) hker2
    have hc2_eq : (⟨(2 : ℚ) ^ 2 * _root_.bernoulli 2 * ((l.choose 2 : ℚ) - (k.choose 2 : ℚ)), dup_coeff_diff_mem_Z2 k l 2⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ *
        ⟨((u * (l + k - 1) : ℕ) : ℚ) / (3 : ℤ), div_odd_mem_Z2 (natCast_mem_Z2 _) (by decide)⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul]
      have hB2 : _root_.bernoulli 2 = 1 / 6 := by
        rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
      have hcl : (l.choose 2 : ℚ) = (l : ℚ) * ((l - 1 : ℕ) : ℚ) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self l).two_dvd]; push_cast; rfl
      have hck : (k.choose 2 : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self k).two_dvd]; push_cast; rfl
      rw [hB2, hcl, hck]
      have hl1 : ((l - 1 : ℕ) : ℚ) = (l : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hlk1 : ((l + k - 1 : ℕ) : ℚ) = (l : ℚ) + (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hl_cast : (l : ℚ) = (k : ℚ) + (2 : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hl_eq
      rw [hl1, hk1, Nat.cast_mul, hlk1, hl_cast]; push_cast; ring
    rw [hc2_eq, map_mul, map_mul, map_mul, hw2]
    have h2e0 : Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩)) * (2 : Qe) = 0 := by
      have hpow : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ = (2 : ZMod (2 ^ e)) ^ s := by
        have : (⟨(2 : ℚ) ^ s, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) s⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ s := by
          apply Subtype.ext; simp
        rw [this, map_pow, red_two e]
      have h2Q : (2 : Qe) = Ideal.Quotient.mk (Ideal.span {He}) (C (2 : ZMod (2 ^ e))) := by
        rw [map_ofNat C 2]; rfl
      rw [hpow, h2Q, ← map_mul, ← map_mul, ← pow_succ, two_pow_eq_zero_zmod e, map_zero, map_zero]
    linear_combination (Ideal.Quotient.mk (Ideal.span {He})
      (C ((fun e => (residueWitness e).choose) e ⟨((u * (l + k - 1) : ℕ) : ℚ) / (3 : ℤ), div_odd_mem_Z2 (natCast_mem_Z2 _) (by decide)⟩)) *
      a ^ k * w2) * h2e0
  have hge3 : ∀ j ∈ range (l + 1), 3 ≤ j →
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    intro j _ hj3
    obtain ⟨t, ht⟩ := two_pow_dvd_choose_diff hs hl_eq hj3
    have hval : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ *
        ⟨((2 : ℚ) * _root_.bernoulli j) * (t : ℚ),
          (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem (two_mul_bernoulli_mem_Z2 j) (intCast_mem_Z2 t)⟩ := by
      apply Subtype.ext
      simp only [Subring.coe_mul]
      have htQ : (2 : ℚ) ^ j * ((l.choose j : ℚ) - (k.choose j : ℚ)) = (2 : ℚ) ^ (s + 2) * (t : ℚ) := by
        exact_mod_cast ht
      have hpow : (2 : ℚ) ^ (s + 2) = (2 : ℚ) ^ e * 2 := by dsimp [e]; rw [pow_succ]
      calc
        (2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ))
            = _root_.bernoulli j * ((2 : ℚ) ^ j * ((l.choose j : ℚ) - (k.choose j : ℚ))) := by ring
        _ = _root_.bernoulli j * ((2 : ℚ) ^ (s + 2) * (t : ℚ)) := by rw [htQ]
        _ = (2 : ℚ) ^ e * ((2 : ℚ) * _root_.bernoulli j * (t : ℚ)) := by rw [hpow]; ring
    have hred0 : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ = 0 := by
      have : (⟨(2 : ℚ) ^ e, (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) e⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = ⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ e := by
        apply Subtype.ext; simp
      rw [this, map_pow, red_two e, two_pow_eq_zero_zmod e]
    rw [hval, map_mul, hred0, zero_mul, map_zero, map_zero, zero_mul]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < l + 1)), hj0, zero_add] at hcomb
  have h1m : 1 ∈ (range (l + 1)).erase 0 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1m] at hcomb
  have h2m : 2 ∈ ((range (l + 1)).erase 0).erase 1 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h2m, hj2, zero_add] at hcomb
  have hrest0 : ∑ j ∈ (((range (l + 1)).erase 0).erase 1).erase 2,
      (Ideal.Quotient.mk (Ideal.span {He})
        (C ((fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ j * _root_.bernoulli j * ((l.choose j : ℚ) - (k.choose j : ℚ)), dup_coeff_diff_mem_Z2 k l j⟩))) *
      (a ^ k * (a ^ (l - j) + b ^ (l - j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    exact hge3 j (mem_range.mpr hj.2.2.2) (by omega)
  rw [hrest0, add_zero] at hcomb
  have hj1_val : (fun e => (residueWitness e).choose) e ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * ((l.choose 1 : ℚ) - (k.choose 1 : ℚ)), dup_coeff_diff_mem_Z2 k l 1⟩ =
      -((2 : ZMod (2 ^ e)) ^ s * (u : ZMod (2 ^ e))) := by
    have hval : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * ((l.choose 1 : ℚ) - (k.choose 1 : ℚ)), dup_coeff_diff_mem_Z2 k l 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        -(⟨(2 : ℚ), natCast_mem_Z2 2⟩ ^ s * ⟨(u : ℚ), natCast_mem_Z2 u⟩) := by
      apply Subtype.ext
      have hl_cast : (l : ℚ) = (k : ℚ) + (2 : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hl_eq
      simp [_root_.bernoulli_one, hl_cast]; ring
    rw [hval, map_neg, map_mul, map_pow, red_two e, red_natCast e u]
  rw [hj1_val] at hcomb
  -- Show a^(l-1) + b^(l-1) is a unit in Qe (in Q1 it equals a1^(l-2) * (a1 + b1) = a1^(l-2), a unit!)
  have hal1_u : IsUnit (a ^ (l - 1) + b ^ (l - 1)) := by
    have hπa : π a = a1 := by dsimp [a, a1]; rw [hπ_mk, map_X]
    have hπb : π b = b1 := by dsimp [b, b1]; rw [hπ_mk, Polynomial.map_add, map_X, Polynomial.map_one]
    have hchar_Qe : (2 : Qe) ^ e = 0 := by
      change (Ideal.Quotient.mk (Ideal.span {He}) (2 : (ZMod (2 ^ e))[X])) ^ e = 0
      rw [← map_pow, ← map_ofNat C 2, ← C_pow,
        two_pow_eq_zero_zmod e, map_zero, map_zero]
    have hval1 : π (a ^ (l - 1) + b ^ (l - 1)) = a1 ^ (l - 2) := by
      rw [map_add, map_pow, map_pow, hπa, hπb]
      have hl1 : l - 1 = (l - 2) + 1 := by omega
      rw [hl1, pow_succ, pow_succ, ← habl1, ← mul_add]
      have hab_one : a1 + b1 = 1 := by
        dsimp [a1, b1]
        rw [show Ideal.Quotient.mk (Ideal.span {H1}) (X + 1) =
            Ideal.Quotient.mk (Ideal.span {H1}) X + 1 by rw [map_add, map_one]]
        have : Ideal.Quotient.mk (Ideal.span {H1}) X + (Ideal.Quotient.mk (Ideal.span {H1}) X + 1) =
            2 * Ideal.Quotient.mk (Ideal.span {H1}) X + 1 := by ring
        rw [this, h2z_Q1, zero_mul, zero_add]
      rw [hab_one, mul_one]
    obtain ⟨ua, hua⟩ := ha_u.pow (l - 2)
    have hker : π ((a ^ (l - 1) + b ^ (l - 1)) * (ua⁻¹ : Qeˣ) - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hval1]
      have h1 : a1 ^ (l - 2) = π (ua : Qe) := by rw [hua, map_pow, hπa]
      rw [h1, ← map_mul, Units.mul_inv, map_one, sub_self]
    obtain ⟨r, hr⟩ := hπ_ker _ hker
    exact isUnit_of_mul_eq_one_add_two hchar_Qe (by rw [add_comm (1 : Qe) (2 * r)]; exact eq_add_of_sub_eq hr)
  -- Cancel all units (-1, u, a^k, a^(l-1)+b^(l-1)) from hcomb to get (2^s : Qe) = 0!
  have hu_u : IsUnit (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e)))) := by
    have hcop : Nat.Coprime u (2 ^ e) := (Nat.coprime_two_right.mpr hu_odd).pow_right e
    exact ((ZMod.unitOfCoprime u hcop).isUnit.map C).map (Ideal.Quotient.mk (Ideal.span {He}))
  have hprod_u : IsUnit (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e))) *
      (a ^ k * (a ^ (l - 1) + b ^ (l - 1)))) :=
    hu_u.mul ((ha_u.pow k).mul hal1_u)
  have h2s_eq0 : Ideal.Quotient.mk (Ideal.span {He}) (C ((2 : ZMod (2 ^ e)) ^ s)) = 0 := by
    have hcomb' : Ideal.Quotient.mk (Ideal.span {He}) (C ((2 : ZMod (2 ^ e)) ^ s)) *
        (Ideal.Quotient.mk (Ideal.span {He}) (C (u : ZMod (2 ^ e))) *
          (a ^ k * (a ^ (l - 1) + b ^ (l - 1)))) = 0 := by
      rw [map_neg, map_mul, map_neg, map_mul] at hcomb
      linear_combination -hcomb
    obtain ⟨U, hU⟩ := hprod_u
    have := congrArg (fun x : Qe => x * (U⁻¹ : Qeˣ)) hcomb'
    rw [mul_assoc, ← hU, Units.mul_inv, mul_one, zero_mul] at this
    exact this
  have h2s_zmod : (2 : ZMod (2 ^ e)) ^ s = 0 := zmod_inj_quotient hHe_monic (by omega) _ h2s_eq0
  have h2s_ne : (2 : ZMod (2 ^ e)) ^ s ≠ 0 := by
    have hcast : ((2 ^ s : ℕ) : ZMod (2 ^ e)) = (2 : ZMod (2 ^ e)) ^ s := by push_cast; rfl
    rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  exact h2s_ne h2s_zmod

/-- For every even `l ≥ 2`, `_root_.bernoulli l ≠ 0` (pure `ZMod 2` proof via duplication). -/
private theorem even_bernoulli_ne_zero {l : ℕ} (hl : 2 ≤ l) (heven : Even l) :
    _root_.bernoulli l ≠ 0 := by
  intro hBl0
  have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_sum l)
  simp only [eval_smul, bernoulli_eval_zero, smul_eq_mul, eval_finsetSum, eval_add,
    eval_pow, eval_X, eval_one, zero_add, one_pow] at hdup
  rw [Finset.sum_range_succ] at hdup
  simp only [hBl0, mul_zero, zero_mul, add_zero] at hdup
  have hterm_mem : ∀ j : ℕ,
      (2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1) ∈ (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec) := by
    intro j
    refine (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ?_ ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)
    rcases j with _ | j
    · simp [_root_.bernoulli_zero]
    · have : (2 : ℚ) ^ (j + 1) * _root_.bernoulli (j + 1) * (l.choose (j + 1) : ℚ) =
          (2 : ℚ) ^ j * ((2 : ℚ) * _root_.bernoulli (j + 1)) * (l.choose (j + 1) : ℚ) := by
        rw [pow_succ]; ring
      rw [this]
      exact (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) j)
        (two_mul_bernoulli_mem_Z2 (j + 1))) (natCast_mem_Z2 _)
  have hsum_Z2 : (∑ j ∈ range l,
      (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec))) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa only [Subring.coe_zero] using hdup.symm
  have hred0 := congrArg ((fun e => (residueWitness e).choose) 1) hsum_Z2
  rw [map_sum, map_zero] at hred0
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < l))] at hred0
  have h1m : 1 ∈ (range l).erase 0 := by simp; omega
  rw [← Finset.add_sum_erase _ _ h1m] at hred0
  have h2_1 : (2 : ZMod (2 ^ 1)) = 0 := rfl
  have hj0 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (l.choose 0 : ℚ) * ((0 : ℚ) ^ (l - 0) + 1),
      hterm_mem 0⟩ = 1 := by
    have : (⟨(2 : ℚ) ^ 0 * _root_.bernoulli 0 * (l.choose 0 : ℚ) * ((0 : ℚ) ^ (l - 0) + 1),
        hterm_mem 0⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = 1 := by
      apply Subtype.ext
      simp [_root_.bernoulli_zero, zero_pow (by omega : l ≠ 0)]
    rw [this, map_one]
  have hj1 : (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (l.choose 1 : ℚ) * ((0 : ℚ) ^ (l - 1) + 1),
      hterm_mem 1⟩ = 0 := by
    obtain ⟨m, hm⟩ := heven
    have : (⟨(2 : ℚ) ^ 1 * _root_.bernoulli 1 * (l.choose 1 : ℚ) * ((0 : ℚ) ^ (l - 1) + 1),
        hterm_mem 1⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) = -(⟨(2 : ℚ), natCast_mem_Z2 2⟩ * ⟨(m : ℚ), natCast_mem_Z2 m⟩) := by
      apply Subtype.ext
      have hlm : (l : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (show l = 2 * m by omega)
      simp [_root_.bernoulli_one, zero_pow (by omega : l - 1 ≠ 0), hlm]; ring
    rw [this, map_neg, map_mul, red_two 1, h2_1, zero_mul, neg_zero]
  have hrest : ∑ j ∈ ((range l).erase 0).erase 1,
      (fun e => (residueWitness e).choose) 1 ⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    have hval : (⟨(2 : ℚ) ^ j * _root_.bernoulli j * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
        hterm_mem j⟩ : (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec)) =
        ⟨(2 : ℚ), natCast_mem_Z2 2⟩ *
        ⟨(2 : ℚ) ^ (j - 2) * ((2 : ℚ) * _root_.bernoulli j) * (l.choose j : ℚ) * ((0 : ℚ) ^ (l - j) + 1),
          (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).mul_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (natCast_mem_Z2 2) (j - 2))
            (two_mul_bernoulli_mem_Z2 j)) (natCast_mem_Z2 _))
            ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).add_mem ((localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).pow_mem (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).zero_mem _) (localRingWitness.choose.copy {q : ℚ | Odd q.den} localRingWitness.choose_spec).one_mem)⟩ := by
      apply Subtype.ext
      have hpow : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 2) * 2 := by
        have : j = (j - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      simp only [Subring.coe_mul]
      rw [hpow]; ring
    rw [hval, map_mul, red_two 1, h2_1, zero_mul]
  rw [hj0, hj1, hrest, add_zero, add_zero] at hred0
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hred0

/-- For every even `l ≥ 2`, `(Polynomial.bernoulli l - C (_root_.bernoulli l)).eval (1/2) ≠ 0`. -/
private theorem even_bernoulli_eval_half_sub_ne_zero {l : ℕ} (hl : 2 ≤ l) (heven : Even l) :
    (Polynomial.bernoulli l - C (_root_.bernoulli l)).eval (1 / 2 : ℚ) ≠ 0 := by
  have hBl := even_bernoulli_ne_zero hl heven
  have hdup := congrArg (Polynomial.eval 0) (bernoulli_duplication_comp l)
  simp only [eval_smul, eval_add, eval_comp, eval_X, eval_one, smul_eq_mul,
    mul_zero, zero_add, mul_one, bernoulli_eval_zero] at hdup
  intro hev
  rw [eval_sub, eval_C, sub_eq_zero] at hev
  rw [hev] at hdup
  have hfac : ((2 : ℚ) ^ l - 1) * _root_.bernoulli l = 0 := by linarith
  have h2ne : (2 : ℚ) ^ l - 1 ≠ 0 := by
    have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ l := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
    linarith
  exact (mul_ne_zero h2ne hBl) hfac

private theorem theory_coprime {R S : ℚ[X]}
    (hno : ∀ H : ℚ[X], H.Monic → 1 ≤ H.natDegree → H ∣ R → H ∣ S → False) :
    IsCoprime R S := by
  apply isCoprime_of_dvd
  · rintro ⟨rfl,rfl⟩
    exact hno X monic_X (by simp) (dvd_zero _) (dvd_zero _)
  intro z hz hne hr hs
  have hm := Polynomial.monic_normalize hne
  apply hno _ hm _ (normalize_dvd_iff.mpr hr) (normalize_dvd_iff.mpr hs)
  by_contra! h
  have he : normalize z = 1 := by
    have hc := eq_C_of_natDegree_eq_zero (by omega : (normalize z).natDegree = 0)
    have hl := hm.leadingCoeff
    rw [leadingCoeff, show (normalize z).natDegree = 0 by omega] at hl
    simpa [hl] using hc
  have hdiv : z ∣ normalize z := dvd_normalize_iff.mpr (dvd_refl _)
  rw [he] at hdiv
  exact hz (isUnit_of_dvd_one hdiv)

private theorem theory_shift_dvd (n : ℕ) :
    f n ∣ (Polynomial.bernoulli (n+1) - C (_root_.bernoulli (n+1))).comp (X+1) := by
  rw [f, Polynomial.bernoulli_eval_zero, sub_comp, C_comp, smul_eq_C_mul]
  refine ⟨C ((n : ℚ)+1), ?_⟩
  rw [mul_right_comm, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one, one_mul]

private theorem theory_base_two :
    f 2 = C (1/3 : ℚ) * (X * (X-1) * (X-C (1/2 : ℚ))).comp (X+1) := by
  have h2 : (2 : ℚ[X]) * C (1/2 : ℚ) = 1 := by
    change C (2 : ℚ) * _ = _
    rw [← map_mul]; norm_num
  have h6 : (3 : ℚ[X]) * C (1/6 : ℚ) = C (1/2 : ℚ) := by
    change C (3 : ℚ) * _ = _
    rw [← map_mul]; norm_num
  have hb : Polynomial.bernoulli 3 = X * (X-1) * (X-C (1/2 : ℚ)) := by
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
      bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide), Nat.choose]
    linear_combination X*h6-X^2*h2
  norm_num [f, hb, smul_eq_C_mul]

private theorem theory_base_one :
    f 1 = C (1/2 : ℚ) * (X * (X-1) : ℚ[X]).comp (X+1) := by
  have hb : Polynomial.bernoulli 2 - C (_root_.bernoulli 2) = X * (X-1) := by
    norm_num [Polynomial.bernoulli, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial,
      _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, Nat.choose]
    have h2 : (2 : ℚ[X]) * C (1/2 : ℚ) = 1 := by
      change C (2 : ℚ) * _ = _
      rw [← map_mul]; norm_num
    linear_combination -X*h2
  rw [f, Polynomial.bernoulli_eval_zero, ← C_comp (p := X+1), ← sub_comp,
    smul_eq_C_mul, hb]
  norm_num


private theorem theory_transfer {R S T D : ℚ[X]} (hc : IsCoprime R S)
    (hR : D ∣ (T*R).comp (X+1)) (hS : D ∣ (T*S).comp (X+1)) :
    D ∣ T.comp (X+1) := by
  obtain ⟨a,b,h⟩ := hc.map (compRingHom (X+1))
  change a * R.comp (X+1) + b * S.comp (X+1) = 1 at h
  rw [mul_comp] at hR hS
  have hd := dvd_add (dvd_mul_of_dvd_right hR a) (dvd_mul_of_dvd_right hS b)
  convert hd using 1
  linear_combination -(T.comp (X+1))*h

private theorem theory_odd_shift {n : ℕ} (hn : 1 < n) (hEven_n : Even n) :
    f n ∣ (Polynomial.bernoulli (n+1)).comp (X+1) := by
  simpa only [bernoulli_eq_zero_of_odd hEven_n.add_one (by omega), map_zero, sub_zero]
    using theory_shift_dvd n

private theorem even_even_gcd_dvd_f2 {n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hEven_n : Even n) (hEven_m : Even m) {Rn Rm : ℚ[X]}
    (hRn : Polynomial.bernoulli (n + 1) = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rn)
    (hRm : Polynomial.bernoulli (m + 1) = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rm)
    (hno : ∀ H : ℚ[X], H.Monic → 1 ≤ H.natDegree → H ∣ Rn → H ∣ Rm → False) :
    gcd (f n) (f m) ∣ f 2 := by
  have h1 := (gcd_dvd_left (f n) (f m)).trans (theory_odd_shift hn hEven_n)
  have h2 := (gcd_dvd_right (f n) (f m)).trans (theory_odd_shift hm hEven_m)
  rw [hRn] at h1
  rw [hRm] at h2
  rw [theory_base_two]
  exact dvd_mul_of_dvd_right (theory_transfer (theory_coprime hno) h1 h2) _

private theorem mixed_gcd_dvd_f1 {n m : ℕ} (hn : 1 < n) (_hm : 1 < m)
    (hEven_n : Even n) (_hOdd_m : Odd m) {Rn : ℚ[X]}
    (hRn : Polynomial.bernoulli (n + 1) = X * (X - 1) * (X - C (1 / 2 : ℚ)) * Rn)
    (hBm_ne : (Polynomial.bernoulli (m + 1) - C (_root_.bernoulli (m + 1))).eval (1 / 2 : ℚ) ≠ 0)
    (hno : ∀ H : ℚ[X], H.Monic → 1 ≤ H.natDegree → H ∣ Rn →
      H ∣ (Polynomial.bernoulli (m + 1) - C (_root_.bernoulli (m + 1))) → False) :
    gcd (f n) (f m) ∣ f 1 := by
  let P := Polynomial.bernoulli (m+1) - C (_root_.bernoulli (m+1))
  have hc : IsCoprime (X - C (1/2 : ℚ)) P :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun h => hBm_ne (dvd_iff_isRoot.mp h))
  have h1 := (gcd_dvd_left (f n) (f m)).trans (theory_odd_shift hn hEven_n)
  have h2 := (gcd_dvd_right (f n) (f m)).trans (theory_shift_dvd m)
  rw [hRn, mul_assoc (X * (X-1))] at h1
  have h3 : gcd (f n) (f m) ∣ ((X * (X-1)) * P).comp (X+1) := by
    rw [mul_comp]
    exact dvd_mul_of_dvd_right h2 _
  rw [theory_base_one]
  exact dvd_mul_of_dvd_right (theory_transfer (hc.mul_left (theory_coprime hno)) h1 h3) _

/-- Mixed-parity pairs with `n, m > 12`, `n` even, `m` odd, and `m ≡ 1 (mod 4)` share no
nonstandard common factor beyond `f 1`. -/
def H1 : Prop := ∀ n m : ℕ, 12 < n → 12 < m → Even n → Odd m → m % 4 = 1 →
    gcd (f n) (f m) ∣ f 1

/-- Odd-odd pairs with `12 < n < m` share no nonstandard common factor beyond `f 3`. -/
def H2 : Prop := ∀ n m : ℕ, 12 < n → n < m → Odd n → Odd m →
    gcd (f n) (f m) ∣ f 3

theorem main : H1 → H2 → OMA.R_mse_5049175_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n _ _ _ _ _ _ _ _ _ _ m hn hm _ hne
  have hgcd_symm : ∀ p q d : ℚ[X], gcd p q ∣ d → gcd q p ∣ d := fun p q d h =>
    (dvd_gcd (gcd_dvd_right q p) (gcd_dvd_left q p)).trans h
  rcases Nat.even_or_odd n with hEn | hOn <;> rcases Nat.even_or_odd m with hEm | hOm
  · have hnot : ¬ (Odd n ∧ Odd m) := fun ⟨ho, _⟩ => (Nat.not_odd_iff_even.mpr hEn) ho
    rw [if_neg hnot, if_pos ⟨hEn, hEm⟩]
    obtain ⟨Rn, hRnZ, hRn_eq, hRn_mon, hRn_mod2⟩ :=
      bernoulli_odd_factor (n + 1) (by omega) hEn.add_one
    obtain ⟨Rm, hRmZ, hRm_eq, hRm_mon, hRm_mod2⟩ :=
      bernoulli_odd_factor (m + 1) (by omega) hEm.add_one
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact even_even_gcd_dvd_f2 (by omega) (by omega) hEn hEm hRn_eq hRm_eq
        (fun H hHm hHd hHRn hHRm => even_even_no_common_factor (by omega) hEn.add_one hEm.add_one
          (by omega) hRn_eq hRm_eq hRn_mon hRnZ hRn_mod2 hRm_mon hRmZ hRm_mod2 hHm hHd hHRn hHRm)
    · exact hgcd_symm (f m) (f n) (f 2)
        (even_even_gcd_dvd_f2 (by omega) (by omega) hEm hEn hRm_eq hRn_eq
          (fun H hHm hHd hHRm hHRn => even_even_no_common_factor (by omega) hEm.add_one hEn.add_one
            (by omega) hRm_eq hRn_eq hRm_mon hRmZ hRm_mod2 hRn_mon hRnZ hRn_mod2 hHm hHd hHRm hHRn))
  · have hnot1 : ¬ (Odd n ∧ Odd m) := fun ⟨ho, _⟩ => (Nat.not_odd_iff_even.mpr hEn) ho
    have hnot2 : ¬ (Even n ∧ Even m) := fun ⟨_, he⟩ => (Nat.not_even_iff_odd.mpr hOm) he
    rw [if_neg hnot1, if_neg hnot2]
    have hm_mod : m % 4 = 1 ∨ m % 4 = 3 := by
      have := Nat.odd_iff.mp hOm
      omega
    rcases hm_mod with hm1 | hm3
    · exact h1 n m hn hm hEn hOm hm1
    · obtain ⟨Rn, hRnZ, hRn_eq, hRn_mon, hRn_mod2⟩ :=
        bernoulli_odd_factor (n + 1) (by omega) hEn.add_one
      exact mixed_gcd_dvd_f1 (by omega) (by omega) hEn hOm hRn_eq
        (even_bernoulli_eval_half_sub_ne_zero (by omega) hOm.add_one)
        (fun H hHm hHd hHRn hHBm => mixed_four_dvd_no_common_factor (by omega) hEn.add_one
          (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) hRn_mon hRnZ hRn_mod2 hHm hHd hHRn hHBm)
  · have hnot1 : ¬ (Odd n ∧ Odd m) := fun ⟨_, ho⟩ => (Nat.not_odd_iff_even.mpr hEm) ho
    have hnot2 : ¬ (Even n ∧ Even m) := fun ⟨he, _⟩ => (Nat.not_even_iff_odd.mpr hOn) he
    rw [if_neg hnot1, if_neg hnot2]
    have hn_mod : n % 4 = 1 ∨ n % 4 = 3 := by
      have := Nat.odd_iff.mp hOn
      omega
    rcases hn_mod with hn1 | hn3
    · exact hgcd_symm (f m) (f n) (f 1) (h1 m n hm hn hEm hOn hn1)
    · obtain ⟨Rm, hRmZ, hRm_eq, hRm_mon, hRm_mod2⟩ :=
        bernoulli_odd_factor (m + 1) (by omega) hEm.add_one
      exact hgcd_symm (f m) (f n) (f 1)
        (mixed_gcd_dvd_f1 (by omega) (by omega) hEm hOn hRm_eq
          (even_bernoulli_eval_half_sub_ne_zero (by omega) hOn.add_one)
          (fun H hHm hHd hHRm hHBn => mixed_four_dvd_no_common_factor (by omega) hEm.add_one
            (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) hRm_mon hRmZ hRm_mod2 hHm hHd hHRm hHBn))
  · rw [if_pos ⟨hOn, hOm⟩]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 n m hn hlt hOn hOm
    · exact hgcd_symm (f m) (f n) (f 3) (h2 m n hm hgt hOm hOn)

end OMA.R_mse_5049175_R1_H2_R1_H2_R1_H3_R1
