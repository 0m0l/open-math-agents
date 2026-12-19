import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1
import Mathlib

/- Legendre and the bitset helpers are copied from the merged dimension 7–65 proof by @tannerbahora. -/
/- The following proof of Legendre's theorem is adapted from ATLAS,
MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean at
https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The upstream license is reproduced at the end of this file.
The induction binder, a distance lemma, and the conversion between multiplicity
and padicValNat are adapted across versions of Mathlib. -/

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on
    rename_i N ih
    intro X T hNT
    by_cases h0 : X ^ 2 + d * T ^ 2 = 0
    · rw [h0, padicValInt.zero]
      exact ⟨0, rfl⟩
    by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
    · have hT : (p : ℤ) ∣ T := by
        by_contra hT
        have hTz : (T : ZMod p) ≠ 0 := fun hz =>
          hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
        have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
          have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
          push_cast at h
          exact h
        set x : ZMod p := (X : ZMod p) with hx
        set t : ZMod p := (T : ZMod p) with ht
        set δ : ZMod p := (d : ZMod p) with hδ
        have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
        have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
        have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
          have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
            ring
          rw [e4, e2, mul_one]
        have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
          have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
          rw [e, hx2, e3]
        exact hd ⟨x * t⁻¹, hsq⟩
      have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
      have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
      have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
      obtain ⟨X', hX'⟩ := hX
      obtain ⟨T', hT'⟩ := hT
      have hfactor : X ^ 2 + d * T ^ 2
          = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
        rw [hX', hT']
        ring
      have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
        intro hcon
        apply h0
        rw [hfactor, hcon, mul_zero]
      have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
        have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
        have hp0 : (p : ℤ) ≠ 0 := by
          have := hp2
          omega
        rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
      have hval : padicValInt p (X ^ 2 + d * T ^ 2)
          = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
        rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
      have eX : X.natAbs = p * X'.natAbs := by
        rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
      have eT : T.natAbs = p * T'.natAbs := by
        rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
      have hXle : X'.natAbs ≤ X.natAbs := by
        rw [eX]
        exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
      have hTle : T'.natAbs ≤ T.natAbs := by
        rw [eT]
        exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
      have hne00 : X ≠ 0 ∨ T ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply h0
        rw [hcon.1, hcon.2]
        simp
      have hltN : X'.natAbs + T'.natAbs < N := by
        have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
          intro hneX
          have hneX' : X' ≠ 0 := by
            intro hcon
            apply hneX
            rw [hX', hcon, mul_zero]
          rw [eX]
          have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
          calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
            _ < p * X'.natAbs := by
              rw [one_mul]
              exact lt_mul_of_one_lt_left hpos hp2
        have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
          intro hneT
          have hneT' : T' ≠ 0 := by
            intro hcon
            apply hneT
            rw [hT', hcon, mul_zero]
          rw [eT]
          have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
          calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
            _ < p * T'.natAbs := by
              rw [one_mul]
              exact lt_mul_of_one_lt_left hpos hp2
        rcases hne00 with hneX | hneT
        · have := hXlt hneX
          omega
        · have := hTlt hneT
          omega
      have ihE := ih _ hltN X' T' rfl
      rw [hval]
      obtain ⟨r, hr⟩ := ihE
      exact ⟨r + 1, by omega⟩
    · rw [padicValInt.eq_zero_of_not_dvd hdvd]
      exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      simpa only [padicValInt.of_nat, padicValNat_def] using
        (padicValInt.mul (p := q) hk0 hN0')
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    have hknd : ¬(q : ℤ) ∣ (k : ℤ) := by exact_mod_cast hqk
    have hkzero : padicValNat q k = 0 := by
      simpa only [padicValInt.of_nat, padicValNat_def] using
        (padicValInt.eq_zero_of_not_dvd hknd)
    rw [← hrep, hmul, hkzero, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    "On a Conjecture of Farhi", Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', hn4, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq, h0, mul_zero])
  obtain ⟨m, c, hmpos, hc, hcm, hmsq⟩ := Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd : Odd c := by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t, ht⟩ := hcon
    apply hn4
    have h4c : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have hc2n : c ^ 2 ∣ n' := ⟨m, hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2 : c ^ 2 % 8 = 1 := by
    have hodd8 := odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, hc2, Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7 : m % 8 ≠ 7 := by
    intro hm7
    apply h
    have hnm7 : n' % 8 = 7 := hnm.trans hm7
    have hn'' : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [hn_eq, ← hn'']
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have hfin : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← hcm, ← hxyz, h4e]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [hn_eq]
  exact hfin

end Nat

namespace SunPolygonal

open OeisA160324 (polygonalNumber)

def value (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => polygonalNumber s x + value (s + 1) xs

def represents (s d n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = d ∧ value s xs = n

lemma twice_half (u : ℕ) : 2 * (((u+1)*u)/2) = (u+1)*u := by
  have h : 2 ∣ (u+1)*u := by
    rcases (show 2 ∣ u ∨ 2 ∣ u+1 by omega) with he | he
    · exact dvd_mul_of_dvd_right he _
    · exact dvd_mul_of_dvd_left he _
  omega

lemma value_fin (s : ℕ) (xs : List ℕ) :
    value s xs = ∑ i : Fin xs.length, polygonalNumber (s+(i:ℕ)) (xs.get i) := by
  induction xs generalizing s with
  | nil => simp [value]
  | cons x xs ih =>
    change value s (x::xs) = ∑ i : Fin (xs.length+1), polygonalNumber (s+(i:ℕ)) ((x::xs).get i)
    rw [Fin.sum_univ_succ]
    simpa [value, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (polygonalNumber s x + ·) (ih (s+1))

lemma to_catalog {m n : ℕ} (h : represents (m+1) m n) :
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, polygonalNumber (m+(i:ℕ)+1) (x i) := by
  obtain ⟨xs, hlen, hval⟩ := h
  subst m
  refine ⟨xs.get, ?_⟩
  rw [← hval]
  simpa only [Nat.add_right_comm] using (value_fin (xs.length+1) xs)



/-- Bits from one extra polygonal position whose index is less than `choices`. -/
def addChoices (s bits : ℕ) : (choices : ℕ) → ℕ
  | 0 => 0
  | j+1 => addChoices s bits j ||| (bits <<< polygonalNumber s j)

lemma addChoices_sound (s bits choices n : ℕ)
    (hn : (addChoices s bits choices).testBit n = true) :
    ∃ x, polygonalNumber s x ≤ n ∧ bits.testBit (n - polygonalNumber s x) = true := by
  induction choices with
  | zero => simp [addChoices] at hn
  | succ j ih =>
    simp only [addChoices, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with h | h
    · exact ih h
    · exact ⟨j, h⟩

/-- Bit n certifies a representation by d positions starting at order s.
Keep the lowest cap bits and allow each index from zero up to choices − 1. -/
def reachableWith (cap choices s : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => addChoices s (reachableWith cap choices (s+1) d) choices % 2^cap

lemma reachableWith_sound (cap choices s d n : ℕ)
    (hn : (reachableWith cap choices s d).testBit n = true) : represents s d n := by
  induction d generalizing s n with
  | zero =>
    have hz : n = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
    subst n
    exact ⟨[], rfl, rfl⟩
  | succ d ih =>
    simp only [reachableWith, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hn
    obtain ⟨x, hle, hbit⟩ := addChoices_sound _ _ _ _ hn.2
    obtain ⟨xs, hlen, he⟩ := ih _ _ hbit
    exact ⟨x::xs, by simp [hlen], by simp only [value, he]; omega⟩

lemma twice_polygon (a x : ℕ) :
    2*polygonalNumber (a+2) x + a*x = a*x^2 + 2*x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ u =>
    have h := congrArg (fun z : ℕ => a*z) (twice_half u)
    simp only [polygonalNumber, Nat.add_sub_cancel, Nat.succ_sub_one]
    nlinarith only [h]

end SunPolygonal

/-!
For orders 5,6,7,8 the completed-square equation admits finitely many
rational orthogonal coordinate changes. Put 40n+29 = p²+10m and take
p in a prescribed class near the square root. Then m = 2 mod 4, so
Legendre writes m as a sum of three squares. The 36 residue classes
below specify p and select a coordinate change after folding the
three signed roots into residues 0 through 36 and sorting them.

A row gives 360 times one polygonal index, apart from the fixed
offset 60,90,108,120 respectively. The spatial coefficients are
stored divided by five. The Gram check certifies the norm identity.
The slope check ensures nonnegative indices when 50 times every root
magnitude is at most p. Both facts and every congruence choice are
checked here in the kernel. For the finite initial interval, three
polygonal terms cover consecutive offsets and the fourth fills the gaps.
-/
namespace SunFour

/-- The three spatial coefficients are stored in units of five. -/
structure Row where
  p : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving Inhabited

structure Frame where
  a : Row
  b : Row
  c : Row
  d : Row
  deriving Inhabited

def dot (f : Frame) (u v : Row → ℤ) : ℤ :=
  3*u f.a*v f.a + 4*u f.b*v f.b + 5*u f.c*v f.c + 6*u f.d*v f.d

def slope (a : Row) : Bool :=
  decide (0 ≤ a.p ∧ 5*(|a.x|+|a.y|+|a.z|) ≤ 50*a.p)

def valid (f : Frame) : Bool :=
  slope f.a && slope f.b && slope f.c && slope f.d &&
  decide (dot f Row.p Row.p=6480 ∧ dot f Row.x Row.x=2592 ∧ dot f Row.y Row.y=2592 ∧
    dot f Row.z Row.z=2592 ∧ dot f Row.p Row.x=0 ∧ dot f Row.p Row.y=0 ∧ dot f Row.p Row.z=0 ∧
    dot f Row.x Row.y=0 ∧ dot f Row.x Row.z=0 ∧ dot f Row.y Row.z=0)

def linear (a : Row) (p x y z : ℤ) := a.p*p+a.x*(5*x)+a.y*(5*y)+a.z*(5*z)

def hit (f : Frame) (p x y z : ℤ) : Bool :=
  decide ((linear f.a p x y z+60)%360=0 ∧ (linear f.b p x y z+90)%360=0 ∧
          (linear f.c p x y z+108)%360=0 ∧ (linear f.d p x y z+120)%360=0)

structure ClassData where
  p : ℕ
  residue : ℕ
  witnesses : Array ℕ
  deriving Inhabited
def frames : Array Frame := #[
  ⟨⟨30,12,6,18⟩,⟨5,18,5,(-17)⟩,⟨16,0,(-20),(-4)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨30,(-12),6,(-18)⟩,⟨5,(-18),5,17⟩,⟨16,0,(-20),4⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨30,(-12),18,(-6)⟩,⟨5,(-18),(-17),(-5)⟩,⟨16,0,(-4),20⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨20,24,(-8),(-8)⟩,⟨20,(-6),16,(-14)⟩,⟨16,(-12),(-16),(-4)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,12,18,6⟩,⟨5,18,(-17),5⟩,⟨16,0,(-4),(-20)⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨15,(-3),(-27),(-6)⟩,⟨10,(-12),8,(-20)⟩,⟨31,(-3),5,10⟩,⟨10,18,2,(-8)⟩⟩,
  ⟨⟨20,24,8,(-8)⟩,⟨20,(-6),(-16),(-14)⟩,⟨16,(-12),16,(-4)⟩,⟨20,0,(-4),16⟩⟩,
  ⟨⟨5,(-9),(-22),17⟩,⟨30,0,12,12⟩,⟨21,(-9),(-6),(-15)⟩,⟨10,18,(-8),(-2)⟩⟩,
  ⟨⟨30,6,18,(-12)⟩,⟨5,5,(-17),(-18)⟩,⟨16,(-20),(-4),0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨30,6,18,12⟩,⟨5,5,(-17),18⟩,⟨16,(-20),(-4),0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨30,6,12,(-18)⟩,⟨5,5,18,17⟩,⟨16,(-20),0,4⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨30,6,(-18),(-12)⟩,⟨5,5,17,(-18)⟩,⟨16,(-20),4,0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨30,18,(-6),12⟩,⟨5,(-17),(-5),18⟩,⟨16,(-4),20,0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨30,18,(-6),(-12)⟩,⟨5,(-17),(-5),(-18)⟩,⟨16,(-4),20,0⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨20,(-8),(-8),(-24)⟩,⟨20,16,(-14),6⟩,⟨16,(-16),(-4),12⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨20,(-8),(-24),(-8)⟩,⟨20,16,6,(-14)⟩,⟨16,(-16),12,(-4)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨30,18,(-12),6⟩,⟨5,(-17),(-18),5⟩,⟨16,(-4),0,(-20)⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨20,(-24),8,(-8)⟩,⟨20,6,14,16⟩,⟨16,12,4,(-16)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨30,(-6),(-12),(-18)⟩,⟨5,(-5),(-18),17⟩,⟨16,20,0,4⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨15,(-27),(-6),3⟩,⟨10,8,(-20),12⟩,⟨31,5,10,3⟩,⟨10,2,(-8),(-18)⟩⟩,
  ⟨⟨5,(-17),(-9),22⟩,⟨30,(-12),0,(-12)⟩,⟨21,15,(-9),6⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨30,(-6),12,(-18)⟩,⟨5,(-5),18,17⟩,⟨16,20,0,4⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨5,(-17),22,9⟩,⟨30,(-12),(-12),0⟩,⟨21,15,6,9⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨5,(-2),(-15),25⟩,⟨10,20,12,8⟩,⟨11,(-14),15,7⟩,⟨30,0,(-6),(-6)⟩⟩,
  ⟨⟨5,2,(-15),(-25)⟩,⟨10,(-20),12,(-8)⟩,⟨11,14,15,(-7)⟩,⟨30,0,(-6),6⟩⟩,
  ⟨⟨10,(-18),(-10),(-20)⟩,⟨30,0,(-12),12⟩,⟨6,18,(-6),(-12)⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨10,(-18),(-20),10⟩,⟨30,0,12,12⟩,⟨6,18,(-12),6⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,(-12),(-18),(-6)⟩,⟨5,(-18),17,(-5)⟩,⟨16,0,4,20⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨20,8,(-8),(-24)⟩,⟨20,14,16,6⟩,⟨16,4,(-16),12⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨30,12,6,(-18)⟩,⟨5,18,5,17⟩,⟨16,0,(-20),4⟩,⟨20,(-12),8,8⟩⟩,
  ⟨⟨20,8,(-8),(-24)⟩,⟨20,(-16),(-14),6⟩,⟨16,16,(-4),12⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨20,8,(-24),(-8)⟩,⟨20,(-16),6,(-14)⟩,⟨16,16,12,(-4)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨5,(-22),9,17⟩,⟨30,12,0,12⟩,⟨21,(-6),9,(-15)⟩,⟨10,(-8),(-18),(-2)⟩⟩,
  ⟨⟨10,(-10),(-20),18⟩,⟨30,(-12),12,0⟩,⟨6,(-6),(-12),(-18)⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,18,(-12),(-6)⟩,⟨5,(-17),(-18),(-5)⟩,⟨16,(-4),0,20⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-10),20,18⟩,⟨30,(-12),(-12),0⟩,⟨6,(-6),12,(-18)⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨5,25,(-2),15⟩,⟨10,8,20,(-12)⟩,⟨11,7,(-14),(-15)⟩,⟨30,(-6),0,6⟩⟩,
  ⟨⟨20,24,(-8),(-8)⟩,⟨20,(-6),(-14),16⟩,⟨16,(-12),(-4),(-16)⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨20,24,(-8),8⟩,⟨20,(-6),(-14),(-16)⟩,⟨16,(-12),(-4),16⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨30,12,(-18),(-6)⟩,⟨5,18,17,(-5)⟩,⟨16,0,4,20⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨15,(-3),6,27⟩,⟨10,(-12),20,(-8)⟩,⟨31,(-3),(-10),(-5)⟩,⟨10,18,8,(-2)⟩⟩,
  ⟨⟨20,(-8),8,(-24)⟩,⟨20,(-14),(-16),6⟩,⟨16,(-4),16,12⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨10,20,(-18),10⟩,⟨30,(-12),0,12⟩,⟨6,12,18,6⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,20,10,18⟩,⟨30,(-12),12,0⟩,⟨6,12,6,(-18)⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨5,(-25),2,15⟩,⟨10,(-8),(-20),(-12)⟩,⟨11,(-7),14,(-15)⟩,⟨30,6,0,6⟩⟩,
  ⟨⟨30,(-18),(-12),(-6)⟩,⟨5,17,(-18),(-5)⟩,⟨16,4,0,20⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨15,6,27,3⟩,⟨10,20,(-8),12⟩,⟨31,(-10),(-5),3⟩,⟨10,8,(-2),(-18)⟩⟩,
  ⟨⟨30,6,(-18),12⟩,⟨5,5,17,18⟩,⟨16,(-20),4,0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨40,(-8),4,12⟩,⟨5,2,(-25),3⟩,⟨14,20,2,(-6)⟩,⟨10,(-8),(-2),(-18)⟩⟩,
  ⟨⟨10,(-28),6,2⟩,⟨15,6,21,(-9)⟩,⟨24,0,(-12),(-12)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,2,28,6⟩,⟨15,(-9),(-6),21⟩,⟨24,(-12),0,(-12)⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,(-12),6,(-18)⟩,⟨10,4,(-24),(-4)⟩,⟨14,20,6,(-2)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨40,(-12),(-8),(-4)⟩,⟨5,(-3),2,25⟩,⟨14,6,20,(-2)⟩,⟨10,18,(-8),2⟩⟩,
  ⟨⟨10,(-28),2,6⟩,⟨15,6,(-9),21⟩,⟨24,0,(-12),(-12)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨15,(-6),27,(-3)⟩,⟨20,0,(-2),22⟩,⟨19,18,(-1),(-7)⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨10,28,(-6),(-2)⟩,⟨15,(-6),(-21),9⟩,⟨24,0,12,12⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨10,(-28),(-6),2⟩,⟨15,6,(-21),(-9)⟩,⟨24,0,12,(-12)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨15,27,3,(-6)⟩,⟨20,(-2),(-22),0⟩,⟨19,(-1),7,18⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,(-2),6,(-28)⟩,⟨15,9,21,6⟩,⟨24,12,(-12),0⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨40,12,(-8),(-4)⟩,⟨5,3,2,25⟩,⟨14,(-6),20,(-2)⟩,⟨10,(-18),(-8),2⟩⟩,
  ⟨⟨10,6,(-2),28⟩,⟨15,21,9,(-6)⟩,⟨24,(-12),12,0⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨10,(-2),(-6),28⟩,⟨15,9,(-21),(-6)⟩,⟨24,12,12,0⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨40,12,8,4⟩,⟨5,3,(-2),(-25)⟩,⟨14,(-6),(-20),2⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨15,27,6,(-3)⟩,⟨20,(-2),0,22⟩,⟨19,(-1),(-18),(-7)⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-2),6,28⟩,⟨15,9,21,(-6)⟩,⟨24,12,(-12),0⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨10,(-2),(-6),(-28)⟩,⟨15,9,(-21),6⟩,⟨24,12,12,0⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨10,(-2),(-28),6⟩,⟨15,9,6,21⟩,⟨24,12,0,(-12)⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨10,(-2),28,(-6)⟩,⟨15,9,(-6),(-21)⟩,⟨24,12,0,12⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨10,6,(-28),2⟩,⟨15,21,6,(-9)⟩,⟨24,(-12),0,(-12)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,(-28),(-2),6⟩,⟨15,6,9,21⟩,⟨24,0,12,(-12)⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨10,6,2,(-28)⟩,⟨15,21,(-9),6⟩,⟨24,(-12),(-12),0⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨40,4,8,(-12)⟩,⟨5,(-25),(-2),(-3)⟩,⟨14,2,(-20),6⟩,⟨10,(-2),8,18⟩⟩,
  ⟨⟨10,6,28,(-2)⟩,⟨15,21,(-6),9⟩,⟨24,(-12),0,12⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨15,3,(-6),(-27)⟩,⟨20,(-22),0,2⟩,⟨19,7,18,1⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨10,28,6,(-2)⟩,⟨15,(-6),21,9⟩,⟨24,0,(-12),12⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨30,12,18,6⟩,⟨10,(-4),4,(-24)⟩,⟨14,(-20),2,6⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨40,8,(-4),(-12)⟩,⟨5,(-2),25,(-3)⟩,⟨14,(-20),(-2),6⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨10,(-28),6,(-2)⟩,⟨15,6,21,9⟩,⟨24,0,(-12),12⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,2,(-6),(-28)⟩,⟨15,(-9),(-21),6⟩,⟨24,(-12),12,0⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨30,6,12,(-18)⟩,⟨10,(-24),(-4),(-4)⟩,⟨14,6,(-20),(-2)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,12,6,(-18)⟩,⟨10,(-4),(-24),(-4)⟩,⟨14,(-20),6,(-2)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,28,(-2),(-6)⟩,⟨15,(-6),9,(-21)⟩,⟨24,0,12,12⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨30,(-18),(-6),12⟩,⟨10,(-4),24,(-4)⟩,⟨14,(-2),(-6),(-20)⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨30,18,(-12),6⟩,⟨10,4,4,(-24)⟩,⟨14,2,20,6⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,18,(-6),(-12)⟩,⟨10,4,24,4⟩,⟨14,2,(-6),20⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨30,(-18),(-12),6⟩,⟨10,(-4),4,(-24)⟩,⟨14,(-2),20,6⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨10,(-6),(-28),(-2)⟩,⟨15,(-21),6,9⟩,⟨24,12,0,12⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨30,(-6),12,18⟩,⟨10,24,(-4),4⟩,⟨14,(-6),(-20),2⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨10,22,14,12⟩,⟨15,(-3),(-15),18⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨10,(-6),2,(-28)⟩,⟨15,(-21),(-9),6⟩,⟨24,12,(-12),0⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨40,(-4),(-8),12⟩,⟨5,25,2,3⟩,⟨14,(-2),20,(-6)⟩,⟨10,2,(-8),(-18)⟩⟩,
  ⟨⟨10,2,(-6),28⟩,⟨15,(-9),(-21),(-6)⟩,⟨24,(-12),12,0⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨10,(-6),(-2),28⟩,⟨15,(-21),9,(-6)⟩,⟨24,12,12,0⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨10,(-6),(-28),2⟩,⟨15,(-21),6,(-9)⟩,⟨24,12,0,(-12)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,2,6,(-28)⟩,⟨15,(-9),21,6⟩,⟨24,(-12),(-12),0⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨10,(-28),2,(-6)⟩,⟨15,6,(-9),(-21)⟩,⟨24,0,(-12),12⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨10,2,(-28),(-6)⟩,⟨15,(-9),6,(-21)⟩,⟨24,(-12),0,12⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨40,(-12),8,4⟩,⟨5,(-3),(-2),(-25)⟩,⟨14,6,(-20),2⟩,⟨10,18,8,(-2)⟩⟩,
  ⟨⟨10,28,6,2⟩,⟨15,(-6),21,(-9)⟩,⟨24,0,(-12),(-12)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,28,(-6),2⟩,⟨15,(-6),(-21),(-9)⟩,⟨24,0,12,(-12)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,(-6),2,28⟩,⟨15,(-21),(-9),(-6)⟩,⟨24,12,(-12),0⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨10,(-2),28,6⟩,⟨15,9,(-6),21⟩,⟨24,12,0,(-12)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,(-6),(-18),(-12)⟩,⟨10,24,(-4),4⟩,⟨14,(-6),(-2),20⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨40,(-4),(-8),(-12)⟩,⟨5,25,2,(-3)⟩,⟨14,(-2),20,6⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨40,(-12),(-4),8⟩,⟨5,(-3),25,(-2)⟩,⟨14,6,(-2),(-20)⟩,⟨10,18,2,8⟩⟩,
  ⟨⟨10,28,(-2),6⟩,⟨15,(-6),9,21⟩,⟨24,0,12,(-12)⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨30,(-12),(-6),18⟩,⟨5,(-18),(-5),(-17)⟩,⟨16,0,20,(-4)⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨30,(-6),(-18),12⟩,⟨5,(-5),17,18⟩,⟨16,20,4,0⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,20,18,(-10)⟩,⟨30,(-12),0,(-12)⟩,⟨6,12,(-18),(-6)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨10,20,18,10⟩,⟨30,(-12),0,12⟩,⟨6,12,(-18),6⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨30,(-12),(-18),6⟩,⟨5,(-18),17,5⟩,⟨16,0,4,(-20)⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨10,14,22,12⟩,⟨10,20,(-8),(-12)⟩,⟨26,(-2),(-10),12⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨30,18,12,(-6)⟩,⟨5,(-17),18,(-5)⟩,⟨16,(-4),0,20⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨30,(-12),(-6),(-18)⟩,⟨5,(-18),(-5),17⟩,⟨16,0,20,4⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨15,6,(-27),(-3)⟩,⟨10,20,8,(-12)⟩,⟨31,(-10),5,(-3)⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨20,24,8,8⟩,⟨20,(-6),14,(-16)⟩,⟨16,(-12),4,16⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨20,8,24,(-8)⟩,⟨20,14,(-6),16⟩,⟨16,4,(-12),(-16)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨20,24,(-8),8⟩,⟨20,(-6),16,14⟩,⟨16,(-12),(-16),4⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨20,8,8,(-24)⟩,⟨20,14,(-16),6⟩,⟨16,4,16,12⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨30,(-18),12,6⟩,⟨5,17,18,5⟩,⟨16,4,0,(-20)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨5,(-22),9,(-17)⟩,⟨30,12,0,(-12)⟩,⟨21,(-6),9,15⟩,⟨10,(-8),(-18),2⟩⟩,
  ⟨⟨15,3,(-6),27⟩,⟨10,12,(-20),(-8)⟩,⟨31,3,10,(-5)⟩,⟨10,(-18),(-8),(-2)⟩⟩,
  ⟨⟨15,3,(-27),6⟩,⟨10,12,8,20⟩,⟨31,3,5,(-10)⟩,⟨10,(-18),2,8⟩⟩,
  ⟨⟨10,(-12),14,22⟩,⟨10,12,20,(-8)⟩,⟨26,(-12),(-2),(-10)⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨5,9,17,22⟩,⟨30,0,12,(-12)⟩,⟨21,9,(-15),6⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨15,3,27,(-6)⟩,⟨10,12,(-8),(-20)⟩,⟨31,3,(-5),10⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨15,3,6,(-27)⟩,⟨10,12,20,8⟩,⟨31,3,(-10),5⟩,⟨10,(-18),8,2⟩⟩,
  ⟨⟨10,(-12),(-22),(-14)⟩,⟨10,12,8,(-20)⟩,⟨26,(-12),10,2⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨10,18,(-10),(-20)⟩,⟨30,0,(-12),12⟩,⟨6,(-18),(-6),(-12)⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨20,(-8),8,(-24)⟩,⟨20,16,14,6⟩,⟨16,(-16),4,12⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨10,18,(-20),10⟩,⟨30,0,12,12⟩,⟨6,(-18),(-12),6⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,18,6,(-12)⟩,⟨5,(-17),5,(-18)⟩,⟨16,(-4),(-20),0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-22),14,12⟩,⟨10,8,20,(-12)⟩,⟨26,10,(-2),12⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,(-10),20,(-18)⟩,⟨30,(-12),(-12),0⟩,⟨6,(-6),12,18⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨10,(-22),(-14),(-12)⟩,⟨10,8,(-20),12⟩,⟨26,10,2,(-12)⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-22),(-14),12⟩,⟨10,8,(-20),(-12)⟩,⟨26,10,2,12⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨10,(-10),(-18),(-20)⟩,⟨30,(-12),0,12⟩,⟨6,(-6),18,(-12)⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨15,(-27),(-3),6⟩,⟨10,8,(-12),20⟩,⟨31,5,(-3),(-10)⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨10,14,12,22⟩,⟨10,20,(-12),(-8)⟩,⟨26,(-2),12,(-10)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨30,18,6,12⟩,⟨5,(-17),5,18⟩,⟨16,(-4),(-20),0⟩,⟨20,(-8),8,(-12)⟩⟩,
  ⟨⟨30,(-6),18,12⟩,⟨5,(-5),(-17),18⟩,⟨16,20,(-4),0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨15,27,(-6),(-3)⟩,⟨10,(-8),(-20),(-12)⟩,⟨31,(-5),10,(-3)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨10,10,(-20),(-18)⟩,⟨30,12,12,0⟩,⟨6,6,(-12),18⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨5,(-22),(-17),(-9)⟩,⟨30,12,(-12),0⟩,⟨21,(-6),15,(-9)⟩,⟨10,(-8),2,18⟩⟩,
  ⟨⟨30,12,(-6),(-18)⟩,⟨5,18,(-5),17⟩,⟨16,0,20,4⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨10,20,10,(-18)⟩,⟨30,(-12),12,0⟩,⟨6,12,6,18⟩,⟨20,4,(-16),0⟩⟩,
  ⟨⟨30,(-12),18,6⟩,⟨5,(-18),(-17),5⟩,⟨16,0,(-4),(-20)⟩,⟨20,12,(-8),8⟩⟩,
  ⟨⟨10,(-14),(-12),22⟩,⟨10,(-20),12,(-8)⟩,⟨26,2,(-12),(-10)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨15,(-6),27,(-3)⟩,⟨10,(-20),(-8),(-12)⟩,⟨31,10,(-5),(-3)⟩,⟨10,(-8),(-2),18⟩⟩,
  ⟨⟨10,10,(-18),(-20)⟩,⟨30,12,0,12⟩,⟨6,6,18,(-12)⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨5,17,22,(-9)⟩,⟨30,12,(-12),0⟩,⟨21,(-15),6,(-9)⟩,⟨10,(-2),8,18⟩⟩,
  ⟨⟨10,22,12,(-14)⟩,⟨15,(-3),18,15⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨5,(-10),15,23⟩,⟨20,8,18,(-10)⟩,⟨29,(-10),(-9),(-1)⟩,⟨10,16,(-6),10⟩⟩,
  ⟨⟨10,22,(-12),14⟩,⟨15,(-3),(-18),(-15)⟩,⟨24,(-12),0,12⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨10,22,(-14),(-12)⟩,⟨15,(-3),15,(-18)⟩,⟨24,(-12),(-12),0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨5,(-10),23,(-15)⟩,⟨20,8,(-10),(-18)⟩,⟨29,(-10),(-1),9⟩,⟨10,16,10,6⟩⟩,
  ⟨⟨10,22,12,14⟩,⟨15,(-3),18,(-15)⟩,⟨24,(-12),0,12⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨10,12,22,14⟩,⟨15,18,(-3),(-15)⟩,⟨24,0,(-12),12⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨15,6,3,(-27)⟩,⟨20,0,(-22),2⟩,⟨19,(-18),7,1⟩,⟨20,12,8,8⟩⟩,
  ⟨⟨10,(-22),(-14),(-12)⟩,⟨15,3,15,(-18)⟩,⟨24,12,(-12),0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨15,(-6),(-27),(-3)⟩,⟨20,0,2,22⟩,⟨19,18,1,(-7)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨5,15,10,(-23)⟩,⟨20,18,(-8),10⟩,⟨29,(-9),10,1⟩,⟨10,(-6),(-16),(-10)⟩⟩,
  ⟨⟨10,(-12),14,(-22)⟩,⟨15,(-18),(-15),3⟩,⟨24,0,12,12⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨10,(-22),14,12⟩,⟨15,3,(-15),18⟩,⟨24,12,12,0⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,22,(-12),(-14)⟩,⟨15,(-3),(-18),15⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,(-14),(-12),(-22)⟩,⟨15,15,(-18),3⟩,⟨24,(-12),0,12⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨10,22,14,(-12)⟩,⟨15,(-3),(-15),(-18)⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,22,(-14),12⟩,⟨15,(-3),15,18⟩,⟨24,(-12),(-12),0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-14),12,(-22)⟩,⟨15,15,18,3⟩,⟨24,(-12),0,12⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨40,8,4,12⟩,⟨5,(-2),(-25),3⟩,⟨14,(-20),2,(-6)⟩,⟨10,8,(-2),(-18)⟩⟩,
  ⟨⟨40,12,4,8⟩,⟨5,3,(-25),(-2)⟩,⟨14,(-6),2,(-20)⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨25,(-22),(-9),7⟩,⟨10,(-4),24,4⟩,⟨19,14,(-3),13⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,(-12),(-14),(-22)⟩,⟨15,(-18),15,3⟩,⟨24,0,(-12),12⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨40,12,(-4),(-8)⟩,⟨5,3,25,2⟩,⟨14,(-6),(-2),20⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨40,4,8,12⟩,⟨5,(-25),(-2),3⟩,⟨14,2,(-20),(-6)⟩,⟨10,(-2),8,(-18)⟩⟩,
  ⟨⟨5,15,23,(-10)⟩,⟨20,18,(-10),8⟩,⟨29,(-9),(-1),(-10)⟩,⟨10,(-6),10,16⟩⟩,
  ⟨⟨5,15,(-23),10⟩,⟨20,18,10,(-8)⟩,⟨29,(-9),1,10⟩,⟨10,(-6),(-10),(-16)⟩⟩,
  ⟨⟨10,12,(-14),(-22)⟩,⟨15,18,15,3⟩,⟨24,0,(-12),12⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨40,(-12),(-4),(-8)⟩,⟨5,(-3),25,2⟩,⟨14,6,(-2),20⟩,⟨10,18,2,(-8)⟩⟩,
  ⟨⟨10,12,14,(-22)⟩,⟨15,18,(-15),3⟩,⟨24,0,12,12⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨5,10,(-23),(-15)⟩,⟨20,(-8),10,(-18)⟩,⟨29,10,1,9⟩,⟨10,(-16),(-10),6⟩⟩,
  ⟨⟨25,(-7),(-9),(-22)⟩,⟨10,(-4),24,(-4)⟩,⟨19,(-13),(-3),14⟩,⟨20,16,0,4⟩⟩,
  ⟨⟨10,14,12,(-22)⟩,⟨15,(-15),18,3⟩,⟨24,12,0,12⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨10,14,(-12),(-22)⟩,⟨15,(-15),(-18),3⟩,⟨24,12,0,12⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨5,23,(-10),(-15)⟩,⟨20,(-10),8,(-18)⟩,⟨29,(-1),(-10),9⟩,⟨10,10,16,6⟩⟩,
  ⟨⟨5,(-23),(-15),10⟩,⟨20,10,(-18),(-8)⟩,⟨29,1,9,10⟩,⟨10,(-10),6,(-16)⟩⟩,
  ⟨⟨10,(-14),(-22),(-12)⟩,⟨15,15,3,(-18)⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨15,27,(-3),(-6)⟩,⟨20,(-2),22,0⟩,⟨19,(-1),(-7),18⟩,⟨20,(-8),(-8),(-12)⟩⟩,
  ⟨⟨10,(-12),22,14⟩,⟨15,(-18),(-3),(-15)⟩,⟨24,0,(-12),12⟩,⟨20,12,8,(-8)⟩⟩,
  ⟨⟨30,12,(-6),(-18)⟩,⟨10,(-4),24,(-4)⟩,⟨14,(-20),(-6),(-2)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨40,(-4),(-12),(-8)⟩,⟨5,25,(-3),2⟩,⟨14,(-2),6,20⟩,⟨10,2,18,(-8)⟩⟩,
  ⟨⟨30,(-12),(-18),(-6)⟩,⟨10,4,(-4),24⟩,⟨14,20,(-2),(-6)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),12,8⟩,⟨5,25,3,(-2)⟩,⟨14,(-2),(-6),(-20)⟩,⟨10,2,(-18),8⟩⟩,
  ⟨⟨30,18,(-6),12⟩,⟨10,4,24,(-4)⟩,⟨14,2,(-6),(-20)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨30,18,6,(-12)⟩,⟨10,4,(-24),4⟩,⟨14,2,6,20⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨30,6,18,(-12)⟩,⟨10,(-24),4,4⟩,⟨14,6,2,20⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨30,6,18,12⟩,⟨10,(-24),4,(-4)⟩,⟨14,6,2,(-20)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨10,(-6),28,(-2)⟩,⟨15,(-21),(-6),9⟩,⟨24,12,0,12⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨10,2,(-28),6⟩,⟨15,(-9),6,21⟩,⟨24,(-12),0,(-12)⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨30,12,(-18),(-6)⟩,⟨10,(-4),(-4),24⟩,⟨14,(-20),(-2),(-6)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨40,8,12,4⟩,⟨5,(-2),3,(-25)⟩,⟨14,(-20),(-6),2⟩,⟨10,8,(-18),(-2)⟩⟩,
  ⟨⟨10,14,12,(-22)⟩,⟨10,20,(-12),8⟩,⟨26,(-2),12,10⟩,⟨20,(-8),(-12),(-8)⟩⟩,
  ⟨⟨10,14,22,(-12)⟩,⟨10,20,(-8),12⟩,⟨26,(-2),(-10),(-12)⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨30,(-6),(-12),18⟩,⟨5,(-5),(-18),(-17)⟩,⟨16,20,0,(-4)⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨15,6,3,(-27)⟩,⟨10,20,12,8⟩,⟨31,(-10),3,5⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨20,(-8),(-8),24⟩,⟨20,16,(-14),(-6)⟩,⟨16,(-16),(-4),(-12)⟩,⟨20,4,16,0⟩⟩,
  ⟨⟨30,6,(-12),(-18)⟩,⟨5,5,(-18),17⟩,⟨16,(-20),0,4⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,10,20,18⟩,⟨30,12,(-12),0⟩,⟨6,6,12,(-18)⟩,⟨20,(-16),4,0⟩⟩,
  ⟨⟨15,27,3,(-6)⟩,⟨10,(-8),12,(-20)⟩,⟨31,(-5),3,10⟩,⟨10,(-2),(-18),(-8)⟩⟩,
  ⟨⟨10,22,(-14),(-12)⟩,⟨10,(-8),(-20),12⟩,⟨26,(-10),2,(-12)⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨10,(-20),(-18),(-10)⟩,⟨30,12,0,(-12)⟩,⟨6,(-12),18,(-6)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨10,(-18),(-20),(-10)⟩,⟨30,0,12,(-12)⟩,⟨6,18,(-12),(-6)⟩,⟨20,0,(-4),16⟩⟩,
  ⟨⟨20,8,(-24),8⟩,⟨20,(-16),6,14⟩,⟨16,16,12,4⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨20,8,24,8⟩,⟨20,14,(-6),(-16)⟩,⟨16,4,(-12),16⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨5,22,(-17),9⟩,⟨30,(-12),(-12),0⟩,⟨21,6,15,9⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨15,6,3,27⟩,⟨10,20,12,(-8)⟩,⟨31,(-10),3,(-5)⟩,⟨10,8,(-18),(-2)⟩⟩,
  ⟨⟨15,(-27),3,6⟩,⟨10,8,12,20⟩,⟨31,5,3,(-10)⟩,⟨10,2,(-18),8⟩⟩,
  ⟨⟨15,(-27),(-3),(-6)⟩,⟨10,8,(-12),(-20)⟩,⟨31,5,(-3),10⟩,⟨10,2,18,(-8)⟩⟩,
  ⟨⟨30,(-18),6,12⟩,⟨5,17,5,18⟩,⟨16,4,(-20),0⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨15,(-6),(-3),27⟩,⟨10,(-20),(-12),(-8)⟩,⟨31,10,(-3),(-5)⟩,⟨10,(-8),18,(-2)⟩⟩,
  ⟨⟨15,(-3),6,(-27)⟩,⟨10,(-12),20,8⟩,⟨31,(-3),(-10),5⟩,⟨10,18,8,2⟩⟩,
  ⟨⟨5,(-9),17,(-22)⟩,⟨30,0,12,12⟩,⟨21,(-9),(-15),(-6)⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨10,12,(-22),(-14)⟩,⟨10,(-12),8,(-20)⟩,⟨26,12,10,2⟩,⟨20,(-12),(-8),8⟩⟩,
  ⟨⟨20,(-24),8,8⟩,⟨20,6,14,(-16)⟩,⟨16,12,4,16⟩,⟨20,0,(-16),(-4)⟩⟩,
  ⟨⟨20,24,8,(-8)⟩,⟨20,(-6),14,16⟩,⟨16,(-12),4,(-16)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨10,(-10),(-20),(-18)⟩,⟨30,(-12),12,0⟩,⟨6,(-6),(-12),18⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨30,12,(-6),18⟩,⟨5,18,(-5),(-17)⟩,⟨16,0,20,(-4)⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨20,8,8,24⟩,⟨20,14,(-16),(-6)⟩,⟨16,4,16,(-12)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨20,8,(-24),(-8)⟩,⟨20,14,6,16⟩,⟨16,4,12,(-16)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨20,8,24,(-8)⟩,⟨20,(-16),(-6),(-14)⟩,⟨16,16,(-12),(-4)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨15,3,(-27),(-6)⟩,⟨10,12,8,(-20)⟩,⟨31,3,5,10⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨15,6,27,(-3)⟩,⟨10,20,(-8),(-12)⟩,⟨31,(-10),(-5),(-3)⟩,⟨10,8,(-2),18⟩⟩,
  ⟨⟨20,(-24),(-8),(-8)⟩,⟨20,6,16,(-14)⟩,⟨16,12,(-16),(-4)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨10,(-14),(-12),22⟩,⟨15,15,(-18),(-3)⟩,⟨24,(-12),0,(-12)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨10,(-14),(-22),12⟩,⟨15,15,3,18⟩,⟨24,(-12),12,0⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨40,(-4),8,12⟩,⟨5,5,18,(-17)⟩,⟨14,(-10),(-12),(-14)⟩,⟨10,18,(-8),(-2)⟩⟩,
  ⟨⟨40,4,12,8⟩,⟨5,(-5),(-17),18⟩,⟨14,10,(-14),(-12)⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨40,(-12),(-8),4⟩,⟨5,17,(-18),(-5)⟩,⟨14,14,12,10⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨10,(-22),12,(-14)⟩,⟨15,3,18,15⟩,⟨24,12,0,(-12)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨30,(-6),18,(-12)⟩,⟨5,(-5),(-17),(-18)⟩,⟨16,20,(-4),0⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨15,27,(-6),3⟩,⟨10,(-8),(-20),12⟩,⟨31,(-5),10,3⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨15,27,(-3),(-6)⟩,⟨10,(-8),(-12),(-20)⟩,⟨31,(-5),(-3),10⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨5,17,(-9),22⟩,⟨30,12,0,(-12)⟩,⟨21,(-15),(-9),6⟩,⟨10,(-2),18,8⟩⟩,
  ⟨⟨10,22,14,(-12)⟩,⟨10,(-8),20,12⟩,⟨26,(-10),(-2),(-12)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨30,6,12,18⟩,⟨5,5,18,(-17)⟩,⟨16,(-20),0,(-4)⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨30,(-18),(-6),(-12)⟩,⟨5,17,(-5),(-18)⟩,⟨16,4,20,0⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,(-20),10,18⟩,⟨30,12,12,0⟩,⟨6,(-12),6,(-18)⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨10,(-20),18,(-10)⟩,⟨30,12,0,(-12)⟩,⟨6,(-12),(-18),(-6)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨5,22,(-9),(-17)⟩,⟨30,(-12),0,(-12)⟩,⟨21,6,(-9),15⟩,⟨10,8,18,2⟩⟩,
  ⟨⟨10,12,22,14⟩,⟨10,(-12),(-8),20⟩,⟨26,12,(-10),(-2)⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨10,12,(-14),(-22)⟩,⟨10,(-12),(-20),8⟩,⟨26,12,2,10⟩,⟨20,(-12),8,(-8)⟩⟩,
  ⟨⟨30,(-6),(-18),(-12)⟩,⟨5,(-5),17,(-18)⟩,⟨16,20,4,0⟩,⟨20,(-8),8,12⟩⟩,
  ⟨⟨10,(-14),(-12),(-22)⟩,⟨10,(-20),12,8⟩,⟨26,2,(-12),10⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨20,8,(-8),24⟩,⟨20,(-16),(-14),(-6)⟩,⟨16,16,(-4),(-12)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,(-14),(-22),(-12)⟩,⟨10,(-20),8,12⟩,⟨26,2,10,(-12)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,10,(-18),20⟩,⟨30,12,0,(-12)⟩,⟨6,6,18,12⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨10,22,14,12⟩,⟨10,(-8),20,(-12)⟩,⟨26,(-10),(-2),12⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨5,17,(-22),9⟩,⟨30,12,12,0⟩,⟨21,(-15),(-6),9⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨10,(-18),(-10),20⟩,⟨30,0,(-12),(-12)⟩,⟨6,18,(-6),12⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨10,20,(-18),(-10)⟩,⟨30,(-12),0,(-12)⟩,⟨6,12,18,(-6)⟩,⟨20,4,0,16⟩⟩,
  ⟨⟨5,9,22,17⟩,⟨30,0,(-12),12⟩,⟨21,9,6,(-15)⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨30,(-18),6,(-12)⟩,⟨5,17,5,(-18)⟩,⟨16,4,(-20),0⟩,⟨20,8,8,12⟩⟩,
  ⟨⟨5,(-25),2,(-15)⟩,⟨10,(-8),(-20),12⟩,⟨11,(-7),14,15⟩,⟨30,6,0,(-6)⟩⟩,
  ⟨⟨10,10,(-20),18⟩,⟨30,12,12,0⟩,⟨6,6,(-12),(-18)⟩,⟨20,(-16),(-4),0⟩⟩,
  ⟨⟨5,22,17,(-9)⟩,⟨30,(-12),12,0⟩,⟨21,6,(-15),(-9)⟩,⟨10,8,(-2),18⟩⟩,
  ⟨⟨20,(-8),(-24),8⟩,⟨20,16,6,14⟩,⟨16,(-16),12,4⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨15,6,(-3),(-27)⟩,⟨10,20,(-12),8⟩,⟨31,(-10),(-3),5⟩,⟨10,8,18,2⟩⟩,
  ⟨⟨5,(-2),15,25⟩,⟨10,20,(-12),8⟩,⟨11,(-14),(-15),7⟩,⟨30,0,6,(-6)⟩⟩,
  ⟨⟨20,(-8),(-24),8⟩,⟨20,(-14),6,(-16)⟩,⟨16,(-4),12,16⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨30,6,(-12),18⟩,⟨5,5,(-18),(-17)⟩,⟨16,(-20),0,(-4)⟩,⟨20,8,12,(-8)⟩⟩,
  ⟨⟨5,9,(-17),(-22)⟩,⟨30,0,(-12),12⟩,⟨21,9,15,(-6)⟩,⟨10,(-18),2,(-8)⟩⟩,
  ⟨⟨5,(-17),(-22),(-9)⟩,⟨30,(-12),12,0⟩,⟨21,15,(-6),(-9)⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨40,(-12),4,(-8)⟩,⟨5,(-3),(-25),2⟩,⟨14,6,2,20⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨40,(-12),8,(-4)⟩,⟨5,(-3),(-2),25⟩,⟨14,6,(-20),(-2)⟩,⟨10,18,8,2⟩⟩,
  ⟨⟨10,2,6,28⟩,⟨15,(-9),21,(-6)⟩,⟨24,(-12),(-12),0⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨30,(-6),12,(-18)⟩,⟨10,24,(-4),(-4)⟩,⟨14,(-6),(-20),(-2)⟩,⟨20,0,4,16⟩⟩,
  ⟨⟨30,(-6),18,12⟩,⟨10,24,4,(-4)⟩,⟨14,(-6),2,(-20)⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨40,4,(-8),12⟩,⟨5,(-25),2,3⟩,⟨14,2,20,(-6)⟩,⟨10,(-2),(-8),(-18)⟩⟩,
  ⟨⟨30,(-18),12,6⟩,⟨10,(-4),(-4),(-24)⟩,⟨14,(-2),(-20),6⟩,⟨20,16,4,0⟩⟩,
  ⟨⟨40,(-8),12,4⟩,⟨5,2,3,(-25)⟩,⟨14,20,(-6),2⟩,⟨10,(-8),(-18),(-2)⟩⟩,
  ⟨⟨30,(-12),(-18),6⟩,⟨10,4,(-4),(-24)⟩,⟨14,20,(-2),6⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),(-12),8⟩,⟨5,25,(-3),(-2)⟩,⟨14,(-2),6,(-20)⟩,⟨10,2,18,8⟩⟩,
  ⟨⟨30,18,6,12⟩,⟨10,4,(-24),(-4)⟩,⟨14,2,6,(-20)⟩,⟨20,(-16),0,4⟩⟩,
  ⟨⟨40,8,(-12),4⟩,⟨5,(-2),(-3),(-25)⟩,⟨14,(-20),6,2⟩,⟨10,8,18,(-2)⟩⟩,
  ⟨⟨10,28,2,6⟩,⟨15,(-6),(-9),21⟩,⟨24,0,(-12),(-12)⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨40,(-4),12,(-8)⟩,⟨5,25,3,2⟩,⟨14,(-2),(-6),20⟩,⟨10,2,(-18),(-8)⟩⟩,
  ⟨⟨30,(-12),6,18⟩,⟨10,4,(-24),4⟩,⟨14,20,6,2⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨10,(-28),(-6),(-2)⟩,⟨15,6,(-21),9⟩,⟨24,0,12,12⟩,⟨20,4,0,(-16)⟩⟩,
  ⟨⟨10,(-6),(-2),(-28)⟩,⟨15,(-21),9,6⟩,⟨24,12,12,0⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨30,(-6),(-12),18⟩,⟨10,24,4,4⟩,⟨14,(-6),20,2⟩,⟨20,0,(-4),(-16)⟩⟩,
  ⟨⟨30,(-12),(-6),(-18)⟩,⟨10,4,24,(-4)⟩,⟨14,20,(-6),(-2)⟩,⟨20,(-4),0,16⟩⟩,
  ⟨⟨40,8,(-4),12⟩,⟨5,(-2),25,3⟩,⟨14,(-20),(-2),(-6)⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨5,22,(-17),(-9)⟩,⟨30,(-12),(-12),0⟩,⟨21,6,15,(-9)⟩,⟨10,8,2,18⟩⟩,
  ⟨⟨15,6,(-3),27⟩,⟨10,20,(-12),(-8)⟩,⟨31,(-10),(-3),(-5)⟩,⟨10,8,18,(-2)⟩⟩,
  ⟨⟨20,(-8),24,8⟩,⟨20,(-14),(-6),(-16)⟩,⟨16,(-4),(-12),16⟩,⟨20,16,0,(-4)⟩⟩,
  ⟨⟨15,(-27),3,(-6)⟩,⟨10,8,12,(-20)⟩,⟨31,5,3,10⟩,⟨10,2,(-18),(-8)⟩⟩,
  ⟨⟨15,(-6),27,3⟩,⟨10,(-20),(-8),12⟩,⟨31,10,(-5),3⟩,⟨10,(-8),(-2),(-18)⟩⟩,
  ⟨⟨10,(-14),22,12⟩,⟨10,(-20),(-8),(-12)⟩,⟨26,2,(-10),12⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-14),(-22),12⟩,⟨10,(-20),8,(-12)⟩,⟨26,2,10,12⟩,⟨20,8,(-8),(-12)⟩⟩,
  ⟨⟨10,10,18,(-20)⟩,⟨30,12,0,12⟩,⟨6,6,(-18),(-12)⟩,⟨20,(-16),0,(-4)⟩⟩,
  ⟨⟨10,(-20),18,10⟩,⟨30,12,0,12⟩,⟨6,(-12),(-18),6⟩,⟨20,(-4),0,(-16)⟩⟩,
  ⟨⟨15,(-3),(-27),6⟩,⟨10,(-12),8,20⟩,⟨31,(-3),5,(-10)⟩,⟨10,18,2,8⟩⟩,
  ⟨⟨5,9,17,(-22)⟩,⟨30,0,12,12⟩,⟨21,9,(-15),(-6)⟩,⟨10,(-18),(-2),(-8)⟩⟩,
  ⟨⟨5,17,(-9),(-22)⟩,⟨30,12,0,12⟩,⟨21,(-15),(-9),(-6)⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨5,17,(-22),(-9)⟩,⟨30,12,12,0⟩,⟨21,(-15),(-6),(-9)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨35,(-3),(-2),(-19)⟩,⟨20,(-6),16,14⟩,⟨11,21,(-2),5⟩,⟨10,(-6),(-16),10⟩⟩,
  ⟨⟨5,9,22,(-17)⟩,⟨30,0,(-12),(-12)⟩,⟨21,9,6,15⟩,⟨10,(-18),8,2⟩⟩,
  ⟨⟨35,3,19,2⟩,⟨20,6,(-14),(-16)⟩,⟨11,(-21),(-5),2⟩,⟨10,6,(-10),16⟩⟩,
  ⟨⟨35,(-2),(-19),(-3)⟩,⟨20,16,14,(-6)⟩,⟨11,(-2),5,21⟩,⟨10,(-16),10,(-6)⟩⟩,
  ⟨⟨30,(-18),12,(-6)⟩,⟨5,17,18,(-5)⟩,⟨16,4,0,20⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨30,(-18),(-12),6⟩,⟨5,17,(-18),5⟩,⟨16,4,0,(-20)⟩,⟨20,8,12,8⟩⟩,
  ⟨⟨30,12,18,(-6)⟩,⟨5,18,(-17),(-5)⟩,⟨16,0,(-4),20⟩,⟨20,(-12),(-8),(-8)⟩⟩,
  ⟨⟨5,22,9,(-17)⟩,⟨30,(-12),0,(-12)⟩,⟨21,6,9,15⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨35,19,2,3⟩,⟨20,(-14),(-16),6⟩,⟨11,(-5),2,(-21)⟩,⟨10,(-10),16,6⟩⟩,
  ⟨⟨10,22,(-4),(-18)⟩,⟨15,13,10,17⟩,⟨24,(-4),(-16),4⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨10,(-18),22,(-4)⟩,⟨15,17,13,10⟩,⟨24,4,(-4),(-16)⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨10,18,(-22),4⟩,⟨15,(-17),(-13),(-10)⟩,⟨24,(-4),4,16⟩,⟨20,8,8,(-12)⟩⟩,
  ⟨⟨10,(-22),4,18⟩,⟨15,(-13),(-10),(-17)⟩,⟨24,4,16,(-4)⟩,⟨20,8,(-12),8⟩⟩,
  ⟨⟨10,(-22),(-12),14⟩,⟨15,3,(-18),(-15)⟩,⟨24,12,0,12⟩,⟨20,(-8),12,(-8)⟩⟩,
  ⟨⟨40,12,8,(-4)⟩,⟨5,(-17),18,5⟩,⟨14,(-14),(-12),(-10)⟩,⟨10,(-2),(-8),18⟩⟩,
  ⟨⟨10,18,22,(-4)⟩,⟨15,(-17),13,10⟩,⟨24,(-4),(-4),(-16)⟩,⟨20,8,(-8),12⟩⟩,
  ⟨⟨10,(-22),4,(-18)⟩,⟨15,(-13),(-10),17⟩,⟨24,4,16,4⟩,⟨20,8,(-12),(-8)⟩⟩,
  ⟨⟨10,28,2,(-6)⟩,⟨15,(-6),(-9),(-21)⟩,⟨24,0,(-12),12⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,6,(-28),(-2)⟩,⟨15,21,6,9⟩,⟨24,(-12),0,12⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨15,(-3),27,(-6)⟩,⟨10,(-12),(-8),(-20)⟩,⟨31,(-3),(-5),10⟩,⟨10,18,(-2),(-8)⟩⟩,
  ⟨⟨5,(-9),(-22),(-17)⟩,⟨30,0,12,(-12)⟩,⟨21,(-9),(-6),15⟩,⟨10,18,(-8),2⟩⟩,
  ⟨⟨20,(-24),(-8),8⟩,⟨20,6,(-14),(-16)⟩,⟨16,12,(-4),16⟩,⟨20,0,16,(-4)⟩⟩,
  ⟨⟨5,17,22,9⟩,⟨30,12,(-12),0⟩,⟨21,(-15),6,9⟩,⟨10,(-2),8,(-18)⟩⟩,
  ⟨⟨10,(-20),(-10),(-18)⟩,⟨30,12,(-12),0⟩,⟨6,(-12),(-6),18⟩,⟨20,(-4),16,0⟩⟩,
  ⟨⟨10,(-20),10,(-18)⟩,⟨30,12,12,0⟩,⟨6,(-12),6,18⟩,⟨20,(-4),(-16),0⟩⟩,
  ⟨⟨10,18,(-10),20⟩,⟨30,0,(-12),(-12)⟩,⟨6,(-18),(-6),12⟩,⟨20,0,16,4⟩⟩,
  ⟨⟨10,18,10,20⟩,⟨30,0,12,(-12)⟩,⟨6,(-18),6,12⟩,⟨20,0,(-16),4⟩⟩,
  ⟨⟨15,6,(-27),3⟩,⟨10,20,8,12⟩,⟨31,(-10),5,3⟩,⟨10,8,2,(-18)⟩⟩,
  ⟨⟨5,9,(-22),(-17)⟩,⟨30,0,12,(-12)⟩,⟨21,9,(-6),15⟩,⟨10,(-18),(-8),2⟩⟩,
  ⟨⟨40,4,(-12),(-8)⟩,⟨5,(-25),(-3),2⟩,⟨14,2,6,20⟩,⟨10,(-2),18,(-8)⟩⟩,
  ⟨⟨40,8,12,(-4)⟩,⟨5,(-2),3,25⟩,⟨14,(-20),(-6),(-2)⟩,⟨10,8,(-18),2⟩⟩,
  ⟨⟨40,12,(-4),8⟩,⟨5,3,25,(-2)⟩,⟨14,(-6),(-2),(-20)⟩,⟨10,(-18),2,8⟩⟩,
  ⟨⟨10,2,28,(-6)⟩,⟨15,(-9),(-6),(-21)⟩,⟨24,(-12),0,12⟩,⟨20,16,(-4),0⟩⟩,
  ⟨⟨40,(-8),4,(-12)⟩,⟨5,2,(-25),(-3)⟩,⟨14,20,2,6⟩,⟨10,(-8),(-2),18⟩⟩,
  ⟨⟨10,18,20,10⟩,⟨30,0,(-12),12⟩,⟨6,(-18),12,6⟩,⟨20,0,4,(-16)⟩⟩,
  ⟨⟨15,(-27),6,3⟩,⟨10,8,20,12⟩,⟨31,5,(-10),3⟩,⟨10,2,8,(-18)⟩⟩,
  ⟨⟨10,(-22),14,(-12)⟩,⟨10,8,20,12⟩,⟨26,10,(-2),(-12)⟩,⟨20,(-8),(-8),12⟩⟩,
  ⟨⟨15,(-27),(-6),(-3)⟩,⟨10,8,(-20),(-12)⟩,⟨31,5,10,(-3)⟩,⟨10,2,(-8),18⟩⟩,
  ⟨⟨10,(-22),12,(-14)⟩,⟨10,8,(-12),(-20)⟩,⟨26,10,12,2⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨10,14,(-12),22⟩,⟨10,20,12,(-8)⟩,⟨26,(-2),(-12),(-10)⟩,⟨20,(-8),12,8⟩⟩,
  ⟨⟨10,(-12),(-22),14⟩,⟨10,12,8,20⟩,⟨26,(-12),10,(-2)⟩,⟨20,12,(-8),(-8)⟩⟩,
  ⟨⟨15,3,27,6⟩,⟨10,12,(-8),20⟩,⟨31,3,(-5),(-10)⟩,⟨10,(-18),(-2),8⟩⟩,
  ⟨⟨15,3,6,27⟩,⟨10,12,20,(-8)⟩,⟨31,3,(-10),(-5)⟩,⟨10,(-18),8,(-2)⟩⟩,
  ⟨⟨30,18,12,6⟩,⟨5,(-17),18,5⟩,⟨16,(-4),0,(-20)⟩,⟨20,(-8),(-12),8⟩⟩,
  ⟨⟨15,(-3),(-6),27⟩,⟨10,(-12),(-20),(-8)⟩,⟨31,(-3),10,(-5)⟩,⟨10,18,(-8),(-2)⟩⟩]

def classes : Array ClassData := #[
  ⟨367,70,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,14,17,18,19,6,20,21,22,19,23,24,25,25,26,17,25,27,28,29,30,31,32,30,33,34,22,35,36,12,7,37,38,39,40,1,28,41,42,43,44,45,46,47]⟩,
  ⟨373,62,#[48,49,50,51,50,49,52,53,54,55,56,53,57,58,59,60,50,61,62,63,64,65,66,67,68,69,70,49,71,72,73,74,75,76,55,77,78,74,79,80,81,82,82,71,83,58,84,72,85,86,69,87,88,56,49,87,89,77,90,91,92,93,94,95,61,96,70,78,97,94,98,65,59,99,81,50,51,100,57,64,67,101,59,61,68,69,71,96,77,86,50,60,100,58,61,69,102,49,103,91,104,105,61,86,50,57,53,86]⟩,
  ⟨7,6,#[16,106,107,108,109,2,110,111,112,113,114,42,44,115,38,3,116,117,115,3,38,118,3,119,120,121,122,118,123,124,125,126,127,118,109,108,128,129,130,14,41,14,131,107,132,41,133,134,135,136,137,130,6,3,115,117,38,47,138,124,139,34,140,129,10,141,28,142,118,4,143,144,14,145,146,133,136,147,31,148,14,149,150,21]⟩,
  ⟨403,46,#[151,152,153,154,84,155,84,156,83,157,97,52,158,159,160,161,162,163,151,52,164,165,166,88,167,168,169,170,171,51,172,54,173,51,156,154,166,174,175,176,177,162,178,179,180,181,182,183,184,185,186,187,90,183]⟩,
  ⟨363,90,#[58,72,60,96,65,68,58,68,88,188,186,160,93,92,81,74,172,189,169,56,157,99,56,72,61,49,49,67,61,53,65,70,88,86,101,91,154,178,94,72,96,51,190,163,191,159,192,93,154,177,179,55,193,64,54,194,166,88,79,195,196,88,154,101,177,77,197,55,55,69,70,66,77,172,81,58,198,61,64,186,188,199,157,200,50,53,67,166,72,154,88,78,179,51,159,81,101,193,70,49,96,53,66,58,179,55,166,98]⟩,
  ⟨67,6,#[138,201,202,203,16,13,43,43,204,205,15,18,149,149,206,207,118,149,208,150,150,116,207,209,210,26,30,211,212,116,213,28,25,211,205,14,214,27,215,106,108,108,135,134,133,216,217,33,33,21,35,10,39,31,218,219,9,29,42,17,202,14,25,112,115,6,8,115,120,127,31,123,220,221,222,13,223,130,3,224,108,119,207,134]⟩,
  ⟨7,22,#[33,225,16,13,12,13,35,20,136,33,16,22,7,224,224,40,3,226,32,29,3,118,227,118,149,28,207,213,228,118,116,120,31,45,229,212,30,21,18,230,211,21,46,231,15,108,109,5,6,24,203,19,137,26,1,232,30,10,3,42]⟩,
  ⟨23,122,#[61,164,233,100,72,66,68,186,72,68,185,234,74,168,77,157,188,98,81,105,78,192,159,197,157,60,157,49,51,177,68,48,76,157,78,234,186,61,86,67,153,61,60,64,56,78,77,49,235,96,91,69,95,166,88,61,236,81,67,55,58,74,182,174,78,163,164,88,91,50,61,86,95,92,163,188,89,172,154,66,53,152,193,91,237,70,60,186,168,77,157,55,238,186,53,74,157,70,177,186,234,67,153,92,53,49,96,166,179,67,78,50,191,188,49,91,52,49,74,182]⟩,
  ⟨127,6,#[42,15,145,14,138,214,107,17,211,12,239,138,10,240,241,242,242,243,142,207,207,244,245,213,118,227,228,0,4,246,246,247,144,120,40,248,5,249,7,214,250,220,20,33,203,17,22,139,251,33,232,147,252,45,221,253,254,221,18,43,1,108,146,204,149,255,256,257,210,25,258,32,108,46,128,132,19,119,120,11,34,44,3,33]⟩,
  ⟨7,34,#[228,136,35,28,37,38,33,41,228,136,35,33,42,259,43,145,260,126,232,29,27,26,0,259,44,45,44,142,149,119,261,262,263,264,265,266,108,265,15,267,0,268,23,2,3,268,6,128,11,47,269,208,9,141,252,229,212,31,106,126,232,270,26,25,108,244,13,108,271,23,229,33]⟩,
  ⟨3,42,#[272,91,198,74,80,200,273,69,89,197,105,49,151,64,73,274,275,60,276,277,78,197,198,278,100,279,82,280,78,49,281,282,61,74,283,284,66,84,63,285,101,61,165,151,190,48,74,151,77,286,287,91,95,104,93,69,65,198,288,289,48,100,290,83,283,151,285,197,77,78,56,291]⟩,
  ⟨7,42,#[113,292,1,145,43,259,293,2,265,146,294,113,139,133,35,33,217,22,22,295,35,12,31,24,296,297,31,7,229,120,298,17,139,26,14,138,34,25,26,149,241,242,10,207,299,25,228,211,213,116,300,15,7,43,204,301,131,107,33,135,144,47,4,215,108,113,44,116,302,128,109,139]⟩,
  ⟨17,22,#[116,28,244,10,11,47,213,118,28,269,9,118,3,303,42,249,304,4,3,2,43,305,25,25,220,26,124,258,117,306,307,18,308,21,33,136,136,27,309,120,114,45,209,209,246,240,6,250,35,6,16,254,310,15,311,43,312,2,313,31]⟩,
  ⟨3,54,#[314,71,98,287,99,60,58,154,179,67,77,70,153,233,65,89,91,315,50,72,59,164,58,316,55,50,168,53,81,91,100,50,168,314,95,81,66,68,164,157,53,48,51,92,58,153,65,50,86,163,68,153,168,317,188,56,98,96,189,186,318,77,66,99,319,69,60,52,316,88,68,94,92,320,315,321,81,74,86,159,274,71,194,55,64,80,153,316,154,78,67,59,322,50,77,89,314,66,105,60,323,58,65,86,168,179,98,77,99,70,88,316,317,233,151,153,53,65,64,168]⟩,
  ⟨67,42,#[5,15,7,324,221,325,40,214,5,40,46,5,134,140,12,17,326,133,133,19,16,22,3,117,115,224,37,130,11,6,30,27,46,21,108,109,2,214,1,119,299,28,47,8,327,328,30,39,329,0,253,330,130,331,259,14,20,19,136,41,32,221,9,42,203,42,149,118,213,332,110,46]⟩,
  ⟨7,58,#[208,10,6,19,137,20,8,9,17,18,47,150,211,26,333,1,0,25,32,23,246,258,223,27,31,30,30,30,329,32,3,117,2,37,47,11,8,9,224,40,14,205,42,112,43,16,17,38,41,35,43,39,25,2,17,28,263,245,20,12,115,39,118,207,45,266]⟩,
  ⟨363,138,#[186,49,96,172,200,178,86,165,50,97,169,160,277,104,66,166,67,334,97,164,166,50,96,188,159,158,280,90,56,48,167,200,277,322,334,162,335,61,156,64,67,336,90,337,159,338,153,336,68,154,49,160,335,165,273,166,66,86,273,88,338,190,280,61,154,68,156,190,72,154,157,65]⟩,
  ⟨127,42,#[128,330,130,46,294,41,339,14,128,42,145,128,21,340,341,342,16,136,13,225,343,133,226,4,47,39,298,29,297,309,8,129,145,344,34,18,15,265,344,44,38,37,209,3,38,230,345,118,302,346,347,292,109,231,41,2,41,225,348,20,117,115,38,21,14,16,10,261,329,5,349,145]⟩,
  ⟨7,70,#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,14,17,18,19,6,20,21,22,19,23,24,25,25,26,17,25,27,28,29,30,31,32,30,33,34,22,35,36,12,7,37,38,39,40,1,28,41,42,43,44,45,46,47]⟩,
  ⟨13,62,#[48,49,50,51,50,49,52,53,54,55,56,53,57,58,59,60,50,61,62,63,64,65,66,67,68,69,70,49,71,72,73,74,75,76,55,77,78,74,79,80,81,82,82,71,83,58,84,72,85,86,69,87,88,56,49,87,89,77,90,91,92,93,94,95,61,96,70,78,97,94,98,65,59,99,81,50,51,100,57,64,67,101,59,61,68,69,71,96,77,86,50,60,100,58,61,69,102,49,103,91,104,105,61,86,50,57,53,86]⟩,
  ⟨367,6,#[16,106,107,108,109,2,110,111,112,113,114,42,44,115,38,3,116,117,115,3,38,118,3,119,120,121,122,118,123,124,125,126,127,118,109,108,128,129,130,14,41,14,131,107,132,41,133,134,135,136,137,130,6,3,115,117,38,47,138,124,139,34,140,129,10,141,28,142,118,4,143,144,14,145,146,133,136,147,31,148,14,149,150,21]⟩,
  ⟨43,46,#[151,152,153,154,84,155,84,156,83,157,97,52,158,159,160,161,162,163,151,52,164,165,166,88,167,168,169,170,171,51,172,54,173,51,156,154,166,174,175,176,177,162,178,179,180,181,182,183,184,185,186,187,90,183]⟩,
  ⟨3,90,#[58,72,60,96,65,68,58,68,88,188,186,160,93,92,81,74,172,189,169,56,157,99,56,72,61,49,49,67,61,53,65,70,88,86,101,91,154,178,94,72,96,51,190,163,191,159,192,93,154,177,179,55,193,64,54,194,166,88,79,195,196,88,154,101,177,77,197,55,55,69,70,66,77,172,81,58,198,61,64,186,188,199,157,200,50,53,67,166,72,154,88,78,179,51,159,81,101,193,70,49,96,53,66,58,179,55,166,98]⟩,
  ⟨427,6,#[138,201,202,203,16,13,43,43,204,205,15,18,149,149,206,207,118,149,208,150,150,116,207,209,210,26,30,211,212,116,213,28,25,211,205,14,214,27,215,106,108,108,135,134,133,216,217,33,33,21,35,10,39,31,218,219,9,29,42,17,202,14,25,112,115,6,8,115,120,127,31,123,220,221,222,13,223,130,3,224,108,119,207,134]⟩,
  ⟨367,22,#[33,225,16,13,12,13,35,20,136,33,16,22,7,224,224,40,3,226,32,29,3,118,227,118,149,28,207,213,228,118,116,120,31,45,229,212,30,21,18,230,211,21,46,231,15,108,109,5,6,24,203,19,137,26,1,232,30,10,3,42]⟩,
  ⟨383,122,#[61,164,233,100,72,66,68,186,72,68,185,234,74,168,77,157,188,98,81,105,78,192,159,197,157,60,157,49,51,177,68,48,76,157,78,234,186,61,86,67,153,61,60,64,56,78,77,49,235,96,91,69,95,166,88,61,236,81,67,55,58,74,182,174,78,163,164,88,91,50,61,86,95,92,163,188,89,172,154,66,53,152,193,91,237,70,60,186,168,77,157,55,238,186,53,74,157,70,177,186,234,67,153,92,53,49,96,166,179,67,78,50,191,188,49,91,52,49,74,182]⟩,
  ⟨487,6,#[42,15,145,14,138,214,107,17,211,12,239,138,10,240,241,242,242,243,142,207,207,244,245,213,118,227,228,0,4,246,246,247,144,120,40,248,5,249,7,214,250,220,20,33,203,17,22,139,251,33,232,147,252,45,221,253,254,221,18,43,1,108,146,204,149,255,256,257,210,25,258,32,108,46,128,132,19,119,120,11,34,44,3,33]⟩,
  ⟨367,34,#[228,136,35,28,37,38,33,41,228,136,35,33,42,259,43,145,260,126,232,29,27,26,0,259,44,45,44,142,149,119,261,262,263,264,265,266,108,265,15,267,0,268,23,2,3,268,6,128,11,47,269,208,9,141,252,229,212,31,106,126,232,270,26,25,108,244,13,108,271,23,229,33]⟩,
  ⟨363,42,#[272,91,198,74,80,200,273,69,89,197,105,49,151,64,73,274,275,60,276,277,78,197,198,278,100,279,82,280,78,49,281,282,61,74,283,284,66,84,63,285,101,61,165,151,190,48,74,151,77,286,287,91,95,104,93,69,65,198,288,289,48,100,290,83,283,151,285,197,77,78,56,291]⟩,
  ⟨367,42,#[113,292,1,145,43,259,293,2,265,146,294,113,139,133,35,33,217,22,22,295,35,12,31,24,296,297,31,7,229,120,298,17,139,26,14,138,34,25,26,149,241,242,10,207,299,25,228,211,213,116,300,15,7,43,204,301,131,107,33,135,144,47,4,215,108,113,44,116,302,128,109,139]⟩,
  ⟨377,22,#[116,28,244,10,11,47,213,118,28,269,9,118,3,303,42,249,304,4,3,2,43,305,25,25,220,26,124,258,117,306,307,18,308,21,33,136,136,27,309,120,114,45,209,209,246,240,6,250,35,6,16,254,310,15,311,43,312,2,313,31]⟩,
  ⟨363,54,#[314,71,98,287,99,60,58,154,179,67,77,70,153,233,65,89,91,315,50,72,59,164,58,316,55,50,168,53,81,91,100,50,168,314,95,81,66,68,164,157,53,48,51,92,58,153,65,50,86,163,68,153,168,317,188,56,98,96,189,186,318,77,66,99,319,69,60,52,316,88,68,94,92,320,315,321,81,74,86,159,274,71,194,55,64,80,153,316,154,78,67,59,322,50,77,89,314,66,105,60,323,58,65,86,168,179,98,77,99,70,88,316,317,233,151,153,53,65,64,168]⟩,
  ⟨427,42,#[5,15,7,324,221,325,40,214,5,40,46,5,134,140,12,17,326,133,133,19,16,22,3,117,115,224,37,130,11,6,30,27,46,21,108,109,2,214,1,119,299,28,47,8,327,328,30,39,329,0,253,330,130,331,259,14,20,19,136,41,32,221,9,42,203,42,149,118,213,332,110,46]⟩,
  ⟨367,58,#[208,10,6,19,137,20,8,9,17,18,47,150,211,26,333,1,0,25,32,23,246,258,223,27,31,30,30,30,329,32,3,117,2,37,47,11,8,9,224,40,14,205,42,112,43,16,17,38,41,35,43,39,25,2,17,28,263,245,20,12,115,39,118,207,45,266]⟩,
  ⟨3,138,#[186,49,96,172,200,178,86,165,50,97,169,160,277,104,66,166,67,334,97,164,166,50,96,188,159,158,280,90,56,48,167,200,277,322,334,162,335,61,156,64,67,336,90,337,159,338,153,336,68,154,49,160,335,165,273,166,66,86,273,88,338,190,280,61,154,68,156,190,72,154,157,65]⟩,
  ⟨487,42,#[128,330,130,46,294,41,339,14,128,42,145,128,21,340,341,342,16,136,13,225,343,133,226,4,47,39,298,29,297,309,8,129,145,344,34,18,15,265,344,44,38,37,209,3,38,230,345,118,302,346,347,292,109,231,41,2,41,225,348,20,117,115,38,21,14,16,10,261,329,5,349,145]⟩]

def rootTable : Array (List ℕ) := #[
[0,12,24,36],[1,17],[],[],[2,34],[],[],[],[],[3,21,27],[],[],
[],[],[],[],[4,32],[],[],[],[],[],[],[],
[],[5,13],[],[],[],[],[],[],[],[],[],[],
[6,18,30],[],[],[],[],[],[],[],[],[],[],[],
[],[7,25],[],[],[14,22],[],[],[],[],[],[],[],
[],[],[],[],[8,28],[],[],[],[],[],[],[],
[],[19,35],[],[],[],[],[],[],[],[9,15,33],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[23,31],[],[],[10,26],[],[],[],[],[],[],[],
[],[],[],[],[16,20],[],[],[],[],[],[],[],
[],[11,29],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[]]
private lemma lookup_root : ∀ z : Fin 37, z.val ∈ rootTable[z.val^2%144]! := by decide +kernel

def triples (r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 37).flatMap fun x => (List.range 37).flatMap fun y =>
    if x ≤ y then (rootTable[(r+144-(x^2+y^2)%144)%144]!).filterMap fun z =>
      if y ≤ z then some (x,y,z) else none
    else []

lemma in_triples {x y z r : ℕ} (h : x ≤ y) (h' : y ≤ z) (hu : z ≤ 36)
    (hr : (x^2+y^2+z^2)%144=r) : (x,y,z) ∈ triples r := by
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr (by omega),?_⟩
  simp only [if_pos h, List.mem_filterMap]
  have index : (r+144-(x^2+y^2)%144)%144=z^2%144 := by omega
  rw [index]
  exact ⟨z,lookup_root ⟨z,by omega⟩,by simp [h']⟩

def certified (j : Fin 36) : Bool :=
  let e := classes[j.val]!
  let ts := triples e.residue
  decide (e.p<720 ∧ e.residue%4=2 ∧ e.residue<144 ∧
    (40*j.val+29)%1440=(e.p^2+10*e.residue)%1440) &&
    ts.zipIdx.all fun ⟨(x,y,z),i⟩ =>
      let k := e.witnesses[i]?.getD frames.size
      decide (k < frames.size) && hit frames[k]! e.p x y z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem gram : frames.all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert0 : certified 0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1 : certified 1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2 : certified 2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert3 : certified 3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert4 : certified 4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert5 : certified 5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6 : certified 6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert7 : certified 7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert8 : certified 8=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert9 : certified 9=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert10 : certified 10=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert11 : certified 11=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert12 : certified 12=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert13 : certified 13=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert14 : certified 14=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert15 : certified 15=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert16 : certified 16=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert17 : certified 17=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert18 : certified 18=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert19 : certified 19=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert20 : certified 20=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert21 : certified 21=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert22 : certified 22=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert23 : certified 23=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert24 : certified 24=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert25 : certified 25=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert26 : certified 26=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert27 : certified 27=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert28 : certified 28=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert29 : certified 29=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert30 : certified 30=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert31 : certified 31=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert32 : certified 32=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert33 : certified 33=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert34 : certified 34=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert35 : certified 35=true := by decide +kernel

theorem table (j : Fin 36) : certified j=true := by
  fin_cases j
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35

lemma entry (j : Fin 36) :
    let e := classes[j.val]!
    e.p<720 ∧ e.residue%4=2 ∧ e.residue<144 ∧
      (40*j.val+29)%1440=(e.p^2+10*e.residue)%1440 := by
  have h := table j
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma findFrame (j : Fin 36) (x y z : ℕ) (h : x ≤ y) (h' : y ≤ z) (hu : z ≤ 36)
    (hr : (x^2+y^2+z^2)%144=(classes[j.val]!).residue) :
    ∃ f : Frame, valid f = true ∧ hit f (classes[j.val]!).p x y z = true := by
  let e := classes[j.val]!
  let ts := triples e.residue
  have hin : (x,y,z) ∈ ts := in_triples h h' hu hr
  obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hin
  have hz : ((x,y,z),i) ∈ ts.zipIdx := by
    apply List.mk_mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem hi,hget]
  have certifiedJ := table j
  simp only [certified,Bool.and_eq_true] at certifiedJ
  have all := certifiedJ.2
  have found := List.all_eq_true.mp all _ hz
  let k := e.witnesses[i]?.getD frames.size
  change (decide (k < frames.size) && hit frames[k]! e.p x y z)=true at found
  simp only [Bool.and_eq_true] at found
  obtain ⟨hk,hf⟩ := found
  have hk' : k < frames.size := of_decide_eq_true hk
  refine ⟨frames[k]!,?_,hf⟩
  have H := Array.all_eq_true.mp gram k hk'
  simpa [getElem!_pos, hk'] using H

end SunFour
namespace SunFour
open SunPolygonal
open OeisA160324 (polygonalNumber)

private lemma initialBits : reachableWith 8000 80 5 4=2^8000-1 := by decide +kernel
private lemma tailBits : reachableWith 200000 320 6 3 / 2^8000 = 2^192000-1 := by decide +kernel

private lemma initial (n : ℕ) (hn : n<5000000000) : represents 5 4 n := by
  by_cases hs : n<8000
  · apply reachableWith_sound 8000 80
    rw [initialBits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  let x := Nat.findGreatest (fun i => polygonalNumber 5 i+8000 ≤ n) n
  have hx : polygonalNumber 5 x+8000 ≤ n := Nat.findGreatest_spec
    (P := fun i => polygonalNumber 5 i+8000 ≤ n) (Nat.zero_le _) (by change 0+8000 ≤ n; omega)
  have nx : x ≤ 60000 := by
    by_contra! h
    have H := Nat.mul_le_mul_right x (show 60001≤x by omega)
    nlinarith only [H,twice_polygon 3 x,hn,hx,h]
  have upp : n < polygonalNumber 5 (x+1)+8000 := by
    by_contra! h
    have H : x+1 ≤ n := by nlinarith only [h,twice_polygon 3 (x+1),Nat.zero_le (x*x)]
    exact Nat.findGreatest_is_greatest (P := fun i => polygonalNumber 5 i+8000 ≤ n)
      (show x<x+1 by omega) H h
  have step : polygonalNumber 5 (x+1)=polygonalNumber 5 x+3*x+1 := by
    nlinarith only [twice_polygon 3 x,twice_polygon 3 (x+1)]
  let rem := n-polygonalNumber 5 x
  have hl : 8000 ≤ rem := by dsimp [rem]; omega
  have hu : rem < 200000 := by dsimp [rem]; omega
  have bit : (reachableWith 200000 320 6 3).testBit rem = true := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
    rw [hv,Nat.add_comm 8000,Nat.testBit_add,tailBits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨xs,hlen,he⟩ := reachableWith_sound 200000 320 6 3 rem bit
  exact ⟨x::xs, by simp [hlen], by simp only [value,he]; dsimp [rem]; omega⟩

private lemma identity (f : Frame) (ok : valid f=true) (p x y z : ℤ) :
    3*(linear f.a p x y z)^2+4*(linear f.b p x y z)^2+
    5*(linear f.c p x y z)^2+6*(linear f.d p x y z)^2 =
    6480*(p^2+10*(x^2+y^2+z^2)) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10⟩ := ok.2
  unfold dot at H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  unfold linear
  linear_combination p^2*H1 + (25*x^2)*H2 + (25*y^2)*H3 + (25*z^2)*H4 +
    (10*p*x)*H5+(10*p*y)*H6+(10*p*z)*H7+(50*x*y)*H8+(50*x*z)*H9+(50*y*z)*H10

private lemma linear_nonneg (a : Row) (ha : slope a=true) (p x y z b : ℤ)
    (hp : 50*b ≤ p) (hx : |x| ≤ b) (hy : |y| ≤ b) (hz : |z| ≤ b) :
    0 ≤ linear a p x y z := by
  obtain ⟨hpos,hs⟩ := of_decide_eq_true ha
  have t (v w : ℤ) (h : |w|≤b) : -( |v| * b ) ≤ v*w := by
    have H := mul_le_mul_of_nonneg_left h (abs_nonneg v)
    have H' := neg_abs_le (v*w)
    rw [abs_mul] at H'
    linarith only [H,H']
  have B : 0 ≤ b := le_trans (abs_nonneg x) hx
  unfold linear
  nlinarith only [t a.x x hx,t a.y y hy,t a.z z hz,
    mul_le_mul_of_nonneg_right hs B,mul_le_mul_of_nonneg_left hp hpos]

private def residue (x : ℤ) := (x%72).toNat

private lemma liftHit (a : Row) (p p0 : ℕ) (hp : p%360=p0%360) (x y z c : ℤ)
    (h : (linear a p0 (residue x) (residue y) (residue z)+c)%360=0) :
    (linear a p x y z+c)%360=0 := by
  have P : (p:ℤ) ≡ (p0:ℤ) [ZMOD 360] := by exact_mod_cast hp
  have aux (v : ℤ) : 5*v ≡ 5*(residue v :ℤ) [ZMOD 360] := by
    change _%360=_%360
    dsimp [residue]
    omega
  unfold linear at *
  have eq := ((((P.mul_left a.p).add ((aux x).mul_left a.x)).add
    ((aux y).mul_left a.y)).add ((aux z).mul_left a.z)).add_right c
  exact Eq.trans eq h

private lemma coordinate (a : Row) (ha : slope a=true) (p p0 : ℕ) (hp : p%360=p0%360)
    (x y z b c : ℤ) (hp' : 50*b ≤ (p:ℤ)) (hx : |x|≤b) (hy : |y|≤b)
    (hz : |z|≤b) (hc : 0≤c)
    (h : (linear a p0 (residue x) (residue y) (residue z)+c)%360=0) :
    ∃ v : ℕ, linear a p x y z=360*(v:ℤ)-c := by
  have e := liftHit a p p0 hp x y z c h
  have pos := linear_nonneg a ha p x y z b hp' hx hy hz
  exact ⟨((linear a p x y z+c)/360).toNat, by omega⟩

private lemma residue_square (v : ℤ) :
    v^2 = (residue v : ℤ)^2 + 144*((v/72)*(v%72)+36*(v/72)^2) := by
  have hv : v = v%72+72*(v/72) := by omega
  dsimp [residue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  nth_rw 1 [hv]
  ring

private lemma ordered (j : Fin 36) (p n m : ℕ) (hp : p%360=(classes[j.val]!).p%360)
    (form : 40*n+29=p^2+10*m) (hr : m%144=(classes[j.val]!).residue)
    (x y z b : ℤ) (h50 : 50*b ≤ (p:ℤ))
    (H : x^2+y^2+z^2=(m:ℤ)) (hx : |x|≤b) (hy : |y|≤b) (hz : |z|≤b)
    (hxy : residue x ≤ residue y) (hyz : residue y ≤ residue z) (hu : residue z ≤ 36) :
    represents 5 4 n := by
  have rem : ((residue x)^2+(residue y)^2+(residue z)^2)%144=(classes[j.val]!).residue := by
    have E1 := residue_square x
    have E2 := residue_square y
    have E3 := residue_square z
    zify at hr ⊢
    omega
  obtain ⟨f,hf,hg⟩ := findFrame j _ _ _ hxy hyz hu rem
  have ident := identity f hf p x y z
  simp only [valid,Bool.and_eq_true] at hf
  obtain ⟨⟨⟨fa,fb⟩,fc⟩,fd⟩ := hf.1
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hg
  obtain ⟨a,ea⟩ := coordinate f.a fa _ _ hp x y z b 60 h50 hx hy hz (by decide) ha
  obtain ⟨a',eb⟩ := coordinate f.b fb _ _ hp x y z b 90 h50 hx hy hz (by decide) hb
  obtain ⟨a'',ec⟩ := coordinate f.c fc _ _ hp x y z b 108 h50 hx hy hz (by decide) hc
  obtain ⟨a''',ed⟩ := coordinate f.d fd _ _ hp x y z b 120 h50 hx hy hz (by decide) hd
  rw [ea,eb,ec,ed,H] at ident
  refine ⟨[a,a',a'',a'''],rfl,?_⟩
  dsimp only [value]
  have A := twice_polygon 3 a
  have B := twice_polygon 4 a'
  have C := twice_polygon 5 a''
  have D := twice_polygon 6 a'''
  zify at form A B C D ⊢
  nlinarith only [ident,form,A,B,C,D]

private def signed (v : ℕ) : ℤ := if v%72 ≤ 36 then (v:ℤ) else -(v:ℤ)

private lemma signed_facts (v : ℕ) :
    residue (signed v)≤36 ∧ (signed v)^2=(v:ℤ)^2 ∧ |signed v|=(v:ℤ) := by
  dsimp [signed,residue]
  split <;> simp <;> omega

private lemma large (n : ℕ) (hn : 5000000000 ≤ n) : represents 5 4 n := by
  let j : Fin 36 := ⟨n%36,by omega⟩
  let p0 := (classes[j.val]!).p
  let r := (classes[j.val]!).residue
  obtain ⟨h0,hr4,hr0,hclass⟩ := entry j
  change p0<720 at h0
  change r%4=2 at hr4
  change r<144 at hr0
  change (40*(n%36)+29)%1440=(p0^2+10*r)%1440 at hclass
  let h := Nat.findGreatest (fun t => (720*t+p0)^2 ≤ 40*n+29) n
  have start : (720*560+p0)^2 ≤ 40*n+29 := by
    calc (720*560+p0)^2 ≤ (720*560+720)^2 := by gcongr
         _ ≤ 40*n+29 := by omega
  have lo := Nat.findGreatest_spec (P := fun t => (720*t+p0)^2≤40*n+29)
    (by omega : 560≤n) start
  have hh : 560≤h := Nat.le_findGreatest (P := fun t => (720*t+p0)^2≤40*n+29) (by omega) start
  let p := 720*h+p0
  change p^2≤40*n+29 at lo
  have hi : 40*n+29 < (p+720)^2 := by
    by_contra! fail
    have step : (720*(h+1)+p0)^2 ≤ 40*n+29 := by simpa [p,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fail
    have le : h+1 ≤ n := by
      by_contra! dis
      nlinarith only [step,dis,hn,Nat.mul_self_le_mul_self dis, Nat.zero_le (h*p0),Nat.zero_le (p0^2)]
    exact Nat.findGreatest_is_greatest (P := fun t => (720*t+p0)^2≤40*n+29)
      (show h<h+1 by omega) le step
  have pp : p^2=p0^2+1440*(360*h^2+h*p0) := by dsimp [p]; ring
  let m := (40*n+29-p^2)/10
  have form : 40*n+29=p^2+10*m := by dsimp [m]; omega
  have hr : m%144=r := by dsimp [m]; omega
  have mx : ∀ v : ℕ, v^2 ≤ m → 50*v ≤ p := by
    intro v hv
    by_contra! big
    have H := Nat.mul_self_le_mul_self (show p+1≤50*v by omega)
    have pmin : 400000 ≤ p := by dsimp [p]; omega
    have HH := Nat.mul_le_mul_right p pmin
    nlinarith only [H,HH,pmin,hi,form,hv]
  obtain ⟨a,b,c,habc⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven m (by
    have hm : m%4=2 := by omega
    rintro ⟨d,k,e⟩
    cases d with
    | zero => simp at e; omega
    | succ d =>
      have E : m=4*(4^d*(8*k+7)) := by rw [e,pow_succ]; ring
      omega)
  have ba := mx a (by omega)
  have bb := mx b (by omega)
  have bc := mx c (by omega)
  obtain ⟨ua,sa,aa⟩ := signed_facts a
  obtain ⟨ub,sb,ab⟩ := signed_facts b
  obtain ⟨uc,sc,ac⟩ := signed_facts c
  have hp : p%360=p0%360 := by dsimp [p]; omega
  have g := ordered j p n m hp form hr
  let bound : ℤ := (p:ℤ)/50
  have h50 : 50*bound ≤ (p:ℤ) := by dsimp [bound]; omega
  have A : |signed a|≤bound := by dsimp [bound]; omega
  have B : |signed b|≤bound := by dsimp [bound]; omega
  have C : |signed c|≤bound := by dsimp [bound]; omega
  zify at habc
  rcases le_total (residue (signed a)) (residue (signed b)) with h|h <;>
    rcases le_total (residue (signed a)) (residue (signed c)) with h'|h' <;>
    rcases le_total (residue (signed b)) (residue (signed c)) with h''|h'' <;>
    first
    | exact g _ _ _ bound h50 (by omega) A B C (by omega) (by omega) uc
    | exact g _ _ _ bound h50 (by omega) A C B (by omega) (by omega) ub
    | exact g _ _ _ bound h50 (by omega) B A C (by omega) (by omega) uc
    | exact g _ _ _ bound h50 (by omega) B C A (by omega) (by omega) ua
    | exact g _ _ _ bound h50 (by omega) C A B (by omega) (by omega) ub
    | exact g _ _ _ bound h50 (by omega) C B A (by omega) (by omega) ua

end SunFour

theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R1.H2 := by
  intro n
  apply SunPolygonal.to_catalog
  by_cases hn : n<5000000000
  · exact SunFour.initial n hn
  · exact SunFour.large n (by omega)
/- Upstream ATLAS license for the Legendre proof

Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
