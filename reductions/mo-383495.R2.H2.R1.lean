import OMAReductions.R_mo_383495_R2

/-!
# Degree-five witness (`p = 3`) and parity split for `X^n - X - 1` irreducibility

Reduction of `OMA.R_mo_383495_R2.H2`:
1. Proves unconditionally the case `n = 5` with explicit prime `p = 3` (`2 * 3 = 6 < 40`):
   `X^5 - X - 1` is irreducible over `ZMod 3` (no roots in `ZMod 3`, and no monic quadratic
   factor over `ZMod 3` divides it).
2. Splits the remaining degrees `n >= 6` into even `n` (`H1`) and odd `n` (`H2`).
-/

namespace OMA.R_mo_383495_R2_H2_R1

open Polynomial

private lemma no_root_deg5 : ∀ x : ZMod 3, (X ^ 5 - X - 1 : (ZMod 3)[X]).eval x ≠ 0 := by
  intro x
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  exact (by decide : ∀ a : ZMod 3, a ^ 5 - a - 1 ≠ 0) x

private lemma deg5_irreducible : Irreducible (X ^ 5 - X - 1 : (ZMod 3)[X]) := by
  have hf_deg : (X ^ 5 - X - 1 : (ZMod 3)[X]).natDegree = 5 := by compute_degree!
  have hf_monic : (X ^ 5 - X - 1 : (ZMod 3)[X]).Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp [coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => hf_monic.ne_zero (by simpa [h] using hab)
  have hb0 : b ≠ 0 := fun h => hf_monic.ne_zero (by simpa [h] using hab)
  have hdeg : a.natDegree + b.natDegree = 5 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hf_deg]
  by_cases ha : a.natDegree = 0
  · left; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha]; rfl)
  by_cases hb : b.natDegree = 0
  · right; exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb]; rfl)
  exfalso
  have hsmall : ∃ q : (ZMod 3)[X], q ∣ (X ^ 5 - X - 1 : (ZMod 3)[X]) ∧
      (q.natDegree = 1 ∨ q.natDegree = 2) := by
    by_cases hle : a.natDegree ≤ b.natDegree
    · exact ⟨a, ⟨b, hab⟩, by omega⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, by omega⟩
  obtain ⟨q, hqf, hqd⟩ := hsmall
  have hq0 : q ≠ 0 := fun h => hf_monic.ne_zero (by simpa [h] using hqf)
  let u : ZMod 3 := q.leadingCoeff⁻¹
  have hu0 : u ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq0)
  let q' : (ZMod 3)[X] := C u * q
  have hq'_monic : q'.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0)]
  have hq'_dvd : q' ∣ (X ^ 5 - X - 1 : (ZMod 3)[X]) := by
    obtain ⟨r, hr⟩ := hqf
    refine ⟨C q.leadingCoeff * r, ?_⟩
    calc (X ^ 5 - X - 1 : (ZMod 3)[X]) = q * r := hr
      _ = C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * r) := by
            rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0), map_one, one_mul]
      _ = q' * (C q.leadingCoeff * r) := by dsimp [q', u]; rw [map_mul]; ring
  have hq'_deg : q'.natDegree = q.natDegree := natDegree_C_mul hu0
  rcases hqd with hd1 | hd2
  · have hdeg1 : q'.natDegree = 1 := by omega
    have hq'_eq : q' = X + C (q'.coeff 0) := by
      ext k
      match k with
      | 0 => simp
      | 1 =>
        have : q'.coeff 1 = 1 := by rw [← hdeg1]; exact hq'_monic.coeff_natDegree
        simp [this]
      | k + 2 =>
        have : q'.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this, coeff_X_of_ne_one (by omega : k + 2 ≠ 1)]
    have hroot : (X ^ 5 - X - 1 : (ZMod 3)[X]).eval (-q'.coeff 0) = 0 := by
      obtain ⟨r, hr⟩ := hq'_dvd
      rw [hr, eval_mul, hq'_eq]
      simp
    exact no_root_deg5 (-q'.coeff 0) hroot
  · have hdeg2 : q'.natDegree = 2 := by omega
    have hq'_eq : q' = X ^ 2 + C (q'.coeff 1) * X + C (q'.coeff 0) := by
      ext k
      match k with
      | 0 => simp
      | 1 => simp
      | 2 =>
        have : q'.coeff 2 = 1 := by rw [← hdeg2]; exact hq'_monic.coeff_natDegree
        simp [this]
      | k + 3 =>
        have : q'.coeff (k + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this, coeff_X_pow]
    have hno_div : ∀ c1 c0 : ZMod 3,
        ¬ (X ^ 2 + C c1 * X + C c0 : (ZMod 3)[X]) ∣ (X ^ 5 - X - 1 : (ZMod 3)[X]) := by
      intro c1 c0 hd
      let g : (ZMod 3)[X] := X ^ 2 + C c1 * X + C c0
      have hg_deg : g.natDegree = 2 := by dsimp [g]; compute_degree!
      let r1 : ZMod 3 := c1 ^ 4 - 3 * c1 ^ 2 * c0 + c0 ^ 2 - 1
      let r0 : ZMod 3 := c1 ^ 3 * c0 - 2 * c1 * c0 ^ 2 - 1
      have hdiv_eq : (X ^ 5 - X - 1 : (ZMod 3)[X]) =
          g * (X ^ 3 - C c1 * X ^ 2 + C (c1 ^ 2 - c0) * X + C (2 * c1 * c0 - c1 ^ 3)) +
            (C r1 * X + C r0) := by
        dsimp [g, r1, r0]
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
        ring
      have hd_rem : g ∣ (C r1 * X + C r0 : (ZMod 3)[X]) := by
        have h1 : g ∣ (X ^ 5 - X - 1 : (ZMod 3)[X]) := hd
        have h2 : g ∣ g * (X ^ 3 - C c1 * X ^ 2 + C (c1 ^ 2 - c0) * X + C (2 * c1 * c0 - c1 ^ 3)) :=
          dvd_mul_right _ _
        have hsub : (C r1 * X + C r0 : (ZMod 3)[X]) =
            (X ^ 5 - X - 1 : (ZMod 3)[X]) -
              g * (X ^ 3 - C c1 * X ^ 2 + C (c1 ^ 2 - c0) * X + C (2 * c1 * c0 - c1 ^ 3)) := by
          rw [hdiv_eq]; ring
        rw [hsub]
        exact dvd_sub h1 h2
      have hrem_zero : (C r1 * X + C r0 : (ZMod 3)[X]) = 0 := by
        apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hd_rem
        have hlt : (C r1 * X + C r0 : (ZMod 3)[X]).natDegree ≤ 1 := by compute_degree!
        omega
      have hr1 : r1 = 0 := by
        have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) hrem_zero
        simpa using this
      have hr0 : r0 = 0 := by
        have := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) hrem_zero
        simpa using this
      dsimp [r1, r0] at hr1 hr0
      have hbad : ∀ a b : ZMod 3,
          ¬ (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 - 1 = 0 ∧
             a ^ 3 * b - 2 * a * b ^ 2 - 1 = 0) := by decide
      exact hbad c1 c0 ⟨hr1, hr0⟩
    exact hno_div (q'.coeff 1) (q'.coeff 0) (hq'_eq ▸ hq'_dvd)

/-- Even degrees `n >= 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

/-- Odd degrees `n >= 7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_mo_383495_R2.H2 := by
  intro h1 h2 n hn
  by_cases h5 : n = 5
  · subst h5
    exact ⟨3, by decide, by decide, deg5_irreducible⟩
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n (by rcases he with ⟨k, hk⟩; omega) he
  · exact h2 n (by rcases ho with ⟨k, hk⟩; omega) ho

end OMA.R_mo_383495_R2_H2_R1
