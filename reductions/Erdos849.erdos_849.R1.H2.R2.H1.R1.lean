import OMAReductions.R_Erdos849_erdos_849_R1_H2_R2
import Mathlib

/-!
# Avanesov 2-descent reduction for `Erdos849.erdos_849.R1.H2.R2.H1`

The parent step asserts Avanesov's theorem: `m.choose 2 = n.choose 3 → m.choose 2 ≤ 7140`.

We reduce this statement via the exact algebraic 2-descent in the cubic order
`ℤ[α] = ℤ[X] / (X^3 - 4X + 6)` (discriminant `-716 = -4 * 179`, class number `1`,
fundamental unit `ε = -19 - 5α + α^2` of norm `+1`).

Proved unconditionally below:
1. Equivalence of `m.choose 2 = n.choose 3` (for `n ≥ 1`, setting `x = n - 1` and
   `Y = 2m - 1`) with `(2x)^3 - 4(2x) + 6 = 6 Y^2`, together with the exact
   multiplicative norm `cubicNorm` on `ℤ[α]` satisfying `cubicNorm (2x, -1, 0) = (2x)^3 - 4(2x) + 6`.
2. Unconditional modulo-2 elimination of the fundamental unit `ε`: for all three
   coset representatives `γ ∈ {-α, -2 - α, 2 - α}` and all `ξ ∈ ℤ[α]`, the `α` and `α^2`
   coordinates of `γ * ε * ξ^2` always have the same parity, contradicting `(2x, -1, 0)`.
3. Unconditional conic descent in all three residue classes `2x mod 3 ∈ {0, 1, 2}`:
   the vanishing of the `α^2`-coordinate yields `A * B = 3 * w^2`, the `α`-coordinate
   equation yields a Bezout witness `IsCoprime A B`, coprime square factorization reduces
   the equation to one of three explicit binary quartic Thue equations `Q_i(X, Y) ∈ {1, 9}`,
   and evaluating `2x` on every bounded solution gives `2x ≤ 70`, hence `n ≤ 36` and
   `m.choose 2 = n.choose 3 ≤ 36.choose 3 = 7140`.

This leaves four orthogonal, self-contained hypotheses:
* `H1`: 2-descent factorization in `ℤ[α]` (from PID/class-number-1 and unit-group structure).
* `H2`: Solution bound for `X^4 - 36 X Y^3 + 36 Y^4 ∈ {1, 9}` (case `2x ≡ 0 mod 3`).
* `H3`: Solution bound for `X^4 + 18 X^2 Y^2 - 36 X Y^3 + 9 Y^4 ∈ {1, 9}` (case `2x ≡ 1 mod 3`).
* `H4`: Solution bound for `X^4 - 18 X^2 Y^2 - 36 X Y^3 + 9 Y^4 ∈ {1, 9}` (case `2x ≡ 2 mod 3`).
-/

namespace OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1

/- ### 1. Concrete arithmetic of the cubic order `ℤ[α] = ℤ[X]/(X^3 - 4X + 6)` -/

/-- Multiplication in `ℤ[α]` (`α^3 = 4α - 6`), represented by coordinate triples `(a0, a1, a2)`
for `a0 + a1 * α + a2 * α^2`. -/
private def cubicMul (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a0, a1, a2) := x
  let (b0, b1, b2) := y
  (a0 * b0 - 6 * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + 4 * (a1 * b2 + a2 * b1) - 6 * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + 4 * (a2 * b2))

/-- The norm `N_{ℚ(α)/ℚ}(a0 + a1 α + a2 α^2)` on `ℤ[α]`. -/
private def cubicNorm (x : ℤ × ℤ × ℤ) : ℤ :=
  let (a0, a1, a2) := x
  a0 ^ 3 + 8 * a0 ^ 2 * a2 - 4 * a0 * a1 ^ 2 + 18 * a0 * a1 * a2 +
    16 * a0 * a2 ^ 2 - 6 * a1 ^ 3 + 24 * a1 * a2 ^ 2 + 36 * a2 ^ 3

/-- The principal norm-6 generator `γ_r` matching `Z - α` modulo `(2, α)` and `(3, Z - α)`. -/
private def gammaOfMod3 (Z : ℤ) : ℤ × ℤ × ℤ :=
  if Z % 3 = 0 then (0, -1, 0)
  else if Z % 3 = 1 then (-2, -1, 0)
  else (2, -1, 0)

/- ### 2. Unconditional cubic-order properties and mod-2 elimination of `ε` -/

private lemma cubicNorm_mul (x y : ℤ × ℤ × ℤ) :
    cubicNorm (cubicMul x y) = cubicNorm x * cubicNorm y := by
  rcases x with ⟨a0, a1, a2⟩
  rcases y with ⟨b0, b1, b2⟩
  dsimp only [cubicMul, cubicNorm]
  ring

private lemma cubicNorm_linear (Z : ℤ) : cubicNorm (Z, -1, 0) = Z ^ 3 - 4 * Z + 6 := by
  dsimp only [cubicNorm]
  ring

private lemma cubicNorm_gammaOfMod3 (Z : ℤ) : cubicNorm (gammaOfMod3 Z) = 6 := by
  unfold gammaOfMod3
  split_ifs <;> decide

private lemma cubicNorm_eps : cubicNorm (-19, -5, 1) = 1 := by
  decide

private lemma cubicMul_one_left (x : ℤ × ℤ × ℤ) : cubicMul (1, 0, 0) x = x := by
  rcases x with ⟨a0, a1, a2⟩
  simp only [cubicMul, one_mul, zero_mul, add_zero, mul_zero, sub_zero]

/-- Modulo 2, `γ * ε * ξ^2` always has equal parity in its `α` and `α^2` coordinates,
so it can never equal `(2x, -1, 0)`. -/
private lemma no_eps_solution (x c : ℤ) (ξ : ℤ × ℤ × ℤ) :
    (2 * x, -1, 0) ≠ cubicMul (2 * c, -1, 0) (cubicMul (-19, -5, 1) (cubicMul ξ ξ)) := by
  rcases ξ with ⟨u, v, w⟩
  intro h
  have h1 : (-1 : ℤ) = (cubicMul (2 * c, -1, 0) (cubicMul (-19, -5, 1) (cubicMul (u, v, w) (u, v, w)))).2.1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
  have h2 : (0 : ℤ) = (cubicMul (2 * c, -1, 0) (cubicMul (-19, -5, 1) (cubicMul (u, v, w) (u, v, w)))).2.2 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) h
  dsimp only [cubicMul] at h1 h2
  have hdiff : (-1 : ℤ) - 0 = 2 * (-(6 * c * u ^ 2) - 20 * c * u * v - 22 * c * u * w -
      11 * c * v ^ 2 - 8 * c * v * w + 16 * c * w ^ 2 + 5 * u ^ 2 + 11 * u * v +
      4 * u * w + 2 * v ^ 2 - 16 * v * w - 25 * w ^ 2) := by
    linear_combination h1 - h2
  omega

/- ### 4. Unconditional coprime square factorization for `A * B = 3 * w^2` -/

private lemma nat_coprime_mul_eq_sq {a b w : ℕ} (hcop : Nat.Coprime a b) (h : a * b = w ^ 2) :
    (∃ p : ℕ, a = p ^ 2) ∧ (∃ q : ℕ, b = q ^ 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_eq_zero] at h
    rcases h with rfl | rfl
    · have hb : b = 1 := by simpa using hcop
      exact ⟨⟨0, by norm_num⟩, ⟨1, by omega⟩⟩
    · have ha : a = 1 := by simpa using hcop
      exact ⟨⟨1, by omega⟩, ⟨0, by norm_num⟩⟩
  · have hab0 : a * b ≠ 0 := by rw [h]; exact pow_ne_zero 2 hw
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have heven : ∀ p : ℕ, p.Prime → Even (a.factorization p) ∧ Even (b.factorization p) := by
      intro p hp
      have hsum : a.factorization p + b.factorization p = 2 * w.factorization p := by
        have hf := congrArg (fun n : ℕ => n.factorization p) h
        rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul] at hf
        exact hf
      have hdisj : a.factorization p = 0 ∨ b.factorization p = 0 := by
        by_contra hboth
        push Not at hboth
        have hpa : p ∣ a := (hp.dvd_iff_one_le_factorization ha0).mpr (by omega)
        have hpb : p ∣ b := (hp.dvd_iff_one_le_factorization hb0).mpr (by omega)
        have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpb
        exact hp.not_dvd_one hp1
      rcases hdisj with ha' | hb'
      · exact ⟨⟨0, by omega⟩, ⟨w.factorization p, by omega⟩⟩
      · exact ⟨⟨w.factorization p, by omega⟩, ⟨0, by omega⟩⟩
    have hsq_of_even : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → Even (n.factorization p)) →
        ∃ k : ℕ, n = k ^ 2 := by
      intro n hn0 hev
      refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
      rw [← Finset.prod_pow]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpP : p.Prime := (Nat.mem_primeFactors.mp hp).1
      rcases hev p hpP with ⟨r, hr⟩
      rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by omega]
    exact ⟨hsq_of_even a ha0 (fun p hp => (heven p hp).1),
      hsq_of_even b hb0 (fun p hp => (heven p hp).2)⟩

private lemma coprime_mul_eq_three_mul_sq {A B w : ℤ} (hcop : IsCoprime A B)
    (hAB : A * B = 3 * w ^ 2) :
    ∃ (s p q : ℤ), (s = 1 ∨ s = -1) ∧
      ((A = 3 * s * p ^ 2 ∧ B = s * q ^ 2 ∧ w = s * p * q) ∨
       (A = s * p ^ 2 ∧ B = 3 * s * q ^ 2 ∧ w = s * p * q)) := by
  have hnat_cop : Nat.Coprime A.natAbs B.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hnat_eq : A.natAbs * B.natAbs = 3 * w.natAbs ^ 2 := by
    have h := congrArg Int.natAbs hAB
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 from rfl] using h
  rcases eq_or_ne A 0 with rfl | hA0
  · have hB1 : B = 1 ∨ B = -1 := by
      rcases hcop with ⟨u, v, huv⟩
      have h1 : B * v = 1 := by linarith
      have hba : B.natAbs = 1 := by
        have := congrArg Int.natAbs h1
        rw [Int.natAbs_mul] at this
        exact Nat.eq_one_of_mul_eq_one_right this
      rcases Int.natAbs_eq B with hB | hB <;> omega
    have hw0 : w = 0 := by nlinarith
    exact ⟨B, 0, 1, hB1, Or.inl ⟨by ring, by ring, by rw [hw0]; ring⟩⟩
  · rcases eq_or_ne B 0 with rfl | hB0
    · have hA1 : A = 1 ∨ A = -1 := by
        rcases hcop with ⟨u, v, huv⟩
        have h1 : u * A = 1 := by linarith
        have haa : A.natAbs = 1 := by
          have := congrArg Int.natAbs h1
          rw [Int.natAbs_mul] at this
          exact Nat.eq_one_of_mul_eq_one_left this
        rcases Int.natAbs_eq A with hA | hA <;> omega
      have hw0 : w = 0 := by nlinarith
      exact ⟨A, 1, 0, hA1, Or.inr ⟨by ring, by ring, by rw [hw0]; ring⟩⟩
    · have hsame : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ A = s * (A.natAbs : ℤ) ∧ B = s * (B.natAbs : ℤ) := by
        have hpos : 0 ≤ A * B := by nlinarith
        rcases Int.natAbs_eq A with hA | hA <;> rcases Int.natAbs_eq B with hB | hB
        · exact ⟨1, Or.inl rfl, by omega, by omega⟩
        · have : A * B < 0 := by
            have ha' : (0 : ℤ) < (A.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hA0)
            have hb' : (0 : ℤ) < (B.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hB0)
            nlinarith
          omega
        · have : A * B < 0 := by
            have ha' : (0 : ℤ) < (A.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hA0)
            have hb' : (0 : ℤ) < (B.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hB0)
            nlinarith
          omega
        · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
      obtain ⟨s, hs, hAs, hBs⟩ := hsame
      have h3dvd : 3 ∣ A.natAbs * B.natAbs := ⟨w.natAbs ^ 2, hnat_eq⟩
      rcases (Nat.prime_three.dvd_mul).mp h3dvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
      · have hmul : a' * B.natAbs = w.natAbs ^ 2 := by
          rw [ha', mul_assoc] at hnat_eq
          exact Nat.mul_left_cancel (by decide : 0 < 3) hnat_eq
        have hcop' : Nat.Coprime a' B.natAbs := by
          rw [ha'] at hnat_cop
          exact (Nat.coprime_mul_iff_left.mp hnat_cop).2
        obtain ⟨⟨p0, hp0⟩, ⟨q0, hq0⟩⟩ := nat_coprime_mul_eq_sq hcop' hmul
        have hW : w.natAbs = p0 * q0 := by
          have hsq : w.natAbs ^ 2 = (p0 * q0) ^ 2 := by
            rw [← hmul, hp0, hq0]; ring
          exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
        have hws : w = s * (p0 : ℤ) * (q0 : ℤ) ∨ w = -(s * (p0 : ℤ) * (q0 : ℤ)) := by
          rcases Int.natAbs_eq w with hw1 | hw1 <;> rcases hs with rfl | rfl <;>
            simp [hW] at hw1 ⊢ <;> omega
        let p : ℤ := if w = s * (p0 : ℤ) * (q0 : ℤ) then (p0 : ℤ) else -(p0 : ℤ)
        refine ⟨s, p, (q0 : ℤ), hs, Or.inl ⟨?_, ?_, ?_⟩⟩
        · have hp2 : p ^ 2 = (p0 : ℤ) ^ 2 := by dsimp [p]; split_ifs <;> ring
          rw [hAs, ha', hp0, hp2]; push_cast; ring
        · rw [hBs, hq0]; push_cast; ring
        · dsimp [p]
          split_ifs with hcond
          · exact hcond
          · rcases hws with h1 | h2
            · exact absurd h1 hcond
            · rw [h2]; ring
      · have hmul : A.natAbs * b' = w.natAbs ^ 2 := by
          rw [hb', mul_left_comm] at hnat_eq
          exact Nat.mul_left_cancel (by decide : 0 < 3) hnat_eq
        have hcop' : Nat.Coprime A.natAbs b' := by
          rw [hb'] at hnat_cop
          exact (Nat.coprime_mul_iff_right.mp hnat_cop).2
        obtain ⟨⟨p0, hp0⟩, ⟨q0, hq0⟩⟩ := nat_coprime_mul_eq_sq hcop' hmul
        have hW : w.natAbs = p0 * q0 := by
          have hsq : w.natAbs ^ 2 = (p0 * q0) ^ 2 := by
            rw [← hmul, hp0, hq0]; ring
          exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
        have hws : w = s * (p0 : ℤ) * (q0 : ℤ) ∨ w = -(s * (p0 : ℤ) * (q0 : ℤ)) := by
          rcases Int.natAbs_eq w with hw1 | hw1 <;> rcases hs with rfl | rfl <;>
            simp [hW] at hw1 ⊢ <;> omega
        let p : ℤ := if w = s * (p0 : ℤ) * (q0 : ℤ) then (p0 : ℤ) else -(p0 : ℤ)
        refine ⟨s, p, (q0 : ℤ), hs, Or.inr ⟨?_, ?_, ?_⟩⟩
        · have hp2 : p ^ 2 = (p0 : ℤ) ^ 2 := by dsimp [p]; split_ifs <;> ring
          rw [hAs, hp0, hp2]; push_cast; ring
        · rw [hBs, hb', hq0]; push_cast; ring
        · dsimp [p]
          split_ifs with hcond
          · exact hcond
          · rcases hws with h1 | h2
            · exact absurd h1 hcond
            · rw [h2]; ring

/- ### 5. Unconditional conic descent in each residue class mod 3 -/

private lemma case_mod0
    (h2 : ∀ X Y : ℤ,
      X ^ 4 - 36 * X * Y ^ 3 + 36 * Y ^ 4 = 1 ∨
      X ^ 4 - 36 * X * Y ^ 3 + 36 * Y ^ 4 = 9 →
      |X| ≤ 3 ∧ |Y| ≤ 1)
    {x : ℤ} {ξ : ℤ × ℤ × ℤ}
    (heq : (2 * x, -1, 0) = cubicMul (0, -1, 0) (cubicMul ξ ξ)) :
    2 * x ≤ 70 := by
  rcases ξ with ⟨u, v, w⟩
  have h0 : 2 * x = (cubicMul (0, -1, 0) (cubicMul (u, v, w) (u, v, w))).1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.1) heq
  have h1 : (-1 : ℤ) = (cubicMul (0, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) heq
  have h2' : (0 : ℤ) = (cubicMul (0, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.2 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) heq
  dsimp only [cubicMul] at h0 h1 h2'
  let A : ℤ := u + 4 * w
  let B : ℤ := v
  have hAB : A * B = 3 * w ^ 2 := by
    have : 2 * (A * B - 3 * w ^ 2) = 0 := by dsimp only [A, B]; linear_combination h2'
    omega
  have hquad : A ^ 2 + 4 * B ^ 2 - 12 * B * w = 1 := by
    dsimp only [A, B]; linear_combination h1
  have hZ : 2 * x = -8 * A * B + 12 * A * w + 6 * B ^ 2 := by
    have hZ0 : 2 * x = 12 * A * w + 6 * B ^ 2 - 24 * w ^ 2 := by
      dsimp only [A, B]; linear_combination h0
    linear_combination hZ0 + 8 * hAB
  have hcop : IsCoprime A B := ⟨A, 4 * B - 12 * w, by linear_combination hquad⟩
  obtain ⟨s, p, q, hs, hcase⟩ := coprime_mul_eq_three_mul_sq hcop hAB
  rcases hcase with ⟨hA, hB, hw⟩ | ⟨hA, hB, hw⟩
  · have hQ : (3 * p) ^ 4 - 36 * (3 * p) * q ^ 3 + 36 * q ^ 4 = 9 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination 9 * hquad
    obtain ⟨hX, hY⟩ := h2 (3 * p) q (Or.inr hQ)
    have hp_bnd : -1 ≤ p ∧ p ≤ 1 := by
      have := abs_le.mp hX; omega
    have hq_bnd : -1 ≤ q ∧ q ≤ 1 := abs_le.mp hY
    have hZp : 2 * x = -24 * p ^ 2 * q ^ 2 + 36 * p ^ 3 * q + 6 * q ^ 4 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp]
    rcases hp_bnd with ⟨hp1, hp2⟩
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases p <;> interval_cases q <;> first | (norm_num at hQ; done) | norm_num
  · have hQ : p ^ 4 - 36 * p * q ^ 3 + 36 * q ^ 4 = 1 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination hquad
    obtain ⟨hX, hY⟩ := h2 p q (Or.inl hQ)
    have hp_bnd : -3 ≤ p ∧ p ≤ 3 := abs_le.mp hX
    have hq_bnd : -1 ≤ q ∧ q ≤ 1 := abs_le.mp hY
    have hZp : 2 * x = -24 * p ^ 2 * q ^ 2 + 12 * p ^ 3 * q + 54 * q ^ 4 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp]
    rcases hp_bnd with ⟨hp1, hp2⟩
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases p <;> interval_cases q <;> first | (norm_num at hQ; done) | norm_num

private lemma case_mod1
    (h3 : ∀ X Y : ℤ,
      X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
      X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
      |X| ≤ 3 ∧ |Y| ≤ 2)
    {x : ℤ} {ξ : ℤ × ℤ × ℤ}
    (heq : (2 * x, -1, 0) = cubicMul (-2, -1, 0) (cubicMul ξ ξ)) :
    2 * x ≤ 70 := by
  rcases ξ with ⟨u, v, w⟩
  have h0 : 2 * x = (cubicMul (-2, -1, 0) (cubicMul (u, v, w) (u, v, w))).1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.1) heq
  have h1 : (-1 : ℤ) = (cubicMul (-2, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) heq
  have h2' : (0 : ℤ) = (cubicMul (-2, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.2 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) heq
  dsimp only [cubicMul] at h0 h1 h2'
  let A : ℤ := u + v + 2 * w
  let B : ℤ := v + 2 * w
  have hAB : A * B = 3 * w ^ 2 := by
    have : 2 * (A * B - 3 * w ^ 2) = 0 := by dsimp only [A, B]; linear_combination h2'
    omega
  have hquad : A ^ 2 + 6 * A * B + B ^ 2 - 12 * B * w = 1 := by
    have hq0 : A ^ 2 + 2 * A * B + B ^ 2 - 12 * B * w + 12 * w ^ 2 = 1 := by
      dsimp only [A, B]; linear_combination h1
    linear_combination hq0 + 4 * hAB
  have hZ : 2 * x = -2 * A ^ 2 + 4 * A * B + 12 * A * w + 4 * B ^ 2 - 12 * B * w := by
    dsimp only [A, B]; linear_combination h0
  have hcop : IsCoprime A B := ⟨A + 6 * B, B - 12 * w, by linear_combination hquad⟩
  obtain ⟨s, p, q, hs, hcase⟩ := coprime_mul_eq_three_mul_sq hcop hAB
  rcases hcase with ⟨hA, hB, hw⟩ | ⟨hA, hB, hw⟩
  · have hQ : (3 * p) ^ 4 + 18 * (3 * p) ^ 2 * q ^ 2 - 36 * (3 * p) * q ^ 3 + 9 * q ^ 4 = 9 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination 9 * hquad
    obtain ⟨hX, hY⟩ := h3 (3 * p) q (Or.inr hQ)
    have hp_bnd : -1 ≤ p ∧ p ≤ 1 := by
      have := abs_le.mp hX; omega
    have hq_bnd : -2 ≤ q ∧ q ≤ 2 := abs_le.mp hY
    have hZp : 2 * x = -18 * p ^ 4 + 12 * p ^ 2 * q ^ 2 + 36 * p ^ 3 * q +
        4 * q ^ 4 - 12 * p * q ^ 3 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp]
    rcases hp_bnd with ⟨hp1, hp2⟩
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases p <;> interval_cases q <;> first | (norm_num at hQ; done) | norm_num
  · have hQ : p ^ 4 + 18 * p ^ 2 * q ^ 2 - 36 * p * q ^ 3 + 9 * q ^ 4 = 1 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination hquad
    obtain ⟨hX, hY⟩ := h3 p q (Or.inl hQ)
    have hp_bnd : -3 ≤ p ∧ p ≤ 3 := abs_le.mp hX
    have hq_bnd : -2 ≤ q ∧ q ≤ 2 := abs_le.mp hY
    have hZp : 2 * x = -2 * p ^ 4 + 12 * p ^ 2 * q ^ 2 + 12 * p ^ 3 * q +
        36 * q ^ 4 - 36 * p * q ^ 3 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp]
    rcases hp_bnd with ⟨hp1, hp2⟩
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases p <;> interval_cases q <;> first | (norm_num at hQ; done) | norm_num

private lemma case_mod2
    (h4 : ∀ X Y : ℤ,
      X ^ 4 - 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
      X ^ 4 - 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
      |X| ≤ 1 ∧ |Y| ≤ 1)
    {x : ℤ} {ξ : ℤ × ℤ × ℤ}
    (heq : (2 * x, -1, 0) = cubicMul (2, -1, 0) (cubicMul ξ ξ)) :
    2 * x ≤ 70 := by
  rcases ξ with ⟨u, v, w⟩
  have h0 : 2 * x = (cubicMul (2, -1, 0) (cubicMul (u, v, w) (u, v, w))).1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.1) heq
  have h1 : (-1 : ℤ) = (cubicMul (2, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.1 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) heq
  have h2' : (0 : ℤ) = (cubicMul (2, -1, 0) (cubicMul (u, v, w) (u, v, w))).2.2 :=
    congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) heq
  dsimp only [cubicMul] at h0 h1 h2'
  let A : ℤ := u - v + 2 * w
  let B : ℤ := v - 2 * w
  have hAB : A * B = 3 * w ^ 2 := by
    have : 2 * (A * B - 3 * w ^ 2) = 0 := by dsimp only [A, B]; linear_combination h2'
    omega
  have hquad : A ^ 2 - 6 * A * B + B ^ 2 - 12 * B * w = 1 := by
    have hq0 : A ^ 2 - 2 * A * B + B ^ 2 - 12 * B * w - 12 * w ^ 2 = 1 := by
      dsimp only [A, B]; linear_combination h1
    linear_combination hq0 - 4 * hAB
  have hZ : 2 * x = 2 * A ^ 2 + 4 * A * B + 12 * A * w + 8 * B ^ 2 + 12 * B * w := by
    dsimp only [A, B]; linear_combination h0
  have hcop : IsCoprime A B := ⟨A - 6 * B, B - 12 * w, by linear_combination hquad⟩
  obtain ⟨s, p, q, hs, hcase⟩ := coprime_mul_eq_three_mul_sq hcop hAB
  rcases hcase with ⟨hA, hB, hw⟩ | ⟨hA, hB, hw⟩
  · have hQ : (3 * p) ^ 4 - 18 * (3 * p) ^ 2 * q ^ 2 - 36 * (3 * p) * q ^ 3 + 9 * q ^ 4 = 9 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination 9 * hquad
    obtain ⟨hX, hY⟩ := h4 (3 * p) q (Or.inr hQ)
    have hp_bnd : p = 0 := by
      have := abs_le.mp hX; omega
    have hq_bnd : -1 ≤ q ∧ q ≤ 1 := abs_le.mp hY
    have hZp : 2 * x = 18 * p ^ 4 + 12 * p ^ 2 * q ^ 2 + 36 * p ^ 3 * q +
        8 * q ^ 4 + 12 * p * q ^ 3 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp, hp_bnd]
    rw [hp_bnd] at hQ
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases q <;> first | (norm_num at hQ; done) | norm_num
  · have hQ : p ^ 4 - 18 * p ^ 2 * q ^ 2 - 36 * p * q ^ 3 + 9 * q ^ 4 = 1 := by
      rw [hA, hB, hw] at hquad
      rcases hs with rfl | rfl <;> linear_combination hquad
    obtain ⟨hX, hY⟩ := h4 p q (Or.inl hQ)
    have hp_bnd : -1 ≤ p ∧ p ≤ 1 := abs_le.mp hX
    have hq_bnd : -1 ≤ q ∧ q ≤ 1 := abs_le.mp hY
    have hZp : 2 * x = 2 * p ^ 4 + 12 * p ^ 2 * q ^ 2 + 12 * p ^ 3 * q +
        72 * q ^ 4 + 36 * p * q ^ 3 := by
      rw [hA, hB, hw] at hZ
      rcases hs with rfl | rfl <;> linear_combination hZ
    rw [hZp]
    rcases hp_bnd with ⟨hp1, hp2⟩
    rcases hq_bnd with ⟨hq1, hq2⟩
    interval_cases p <;> interval_cases q <;> first | (norm_num at hQ; done) | norm_num

/- ### 6. Diophantine bridge from `m.choose 2 = n.choose 3` and main reduction -/

private lemma choose_two_eq_choose_three_dioph {m n : ℕ} (hn : 1 ≤ n)
    (heq : m.choose 2 = n.choose 3) :
    let x : ℤ := (n : ℤ) - 1
    let Y : ℤ := 2 * (m : ℤ) - 1
    (2 * x) ^ 3 - 4 * (2 * x) + 6 = 6 * Y ^ 2 := by
  have hm2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
    exact Nat.mul_div_cancel' h2
  have hn3 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    cases n with
    | zero => decide
    | succ a =>
      cases a with
      | zero => decide
      | succ b =>
        cases b with
        | zero => decide
        | succ c =>
          have hdesc := Nat.choose_eq_descFactorial_div_factorial (c + 3) 3
          have hdvd : (3 : ℕ).factorial ∣ (c + 3).descFactorial 3 :=
            Nat.factorial_dvd_descFactorial (c + 3) 3
          have hmul : 6 * (c + 3).choose 3 = (c + 3).descFactorial 3 := by
            rw [hdesc, show (6 : ℕ) = (3 : ℕ).factorial by decide]
            exact Nat.mul_div_cancel' hdvd
          rw [hmul]
          simp [Nat.descFactorial_succ]
          ring
  have hnat : 3 * (m * (m - 1)) = n * (n - 1) * (n - 2) := by omega
  have hnatZ : (3 : ℤ) * ((m * (m - 1) : ℕ) : ℤ) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
    exact_mod_cast hnat
  have hmZ : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    cases m with
    | zero => simp
    | succ k => push_cast; ring
  have hnZ : ((n * (n - 1) * (n - 2) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    cases n with
    | zero => omega
    | succ a =>
      cases a with
      | zero => simp
      | succ b => push_cast; ring
  rw [hmZ, hnZ] at hnatZ
  dsimp only
  linear_combination -8 * hnatZ

private lemma choose_three_le_of_le {n : ℕ} (hn : n ≤ 36) : n.choose 3 ≤ 7140 := by
  calc
    n.choose 3 ≤ (36 : ℕ).choose 3 := Nat.choose_le_choose 3 hn
    _ = 7140 := by decide

/- ### 7. The four orthogonal hypotheses and main reduction -/

/-- `H1`: 2-descent factorization in `ℤ[α] = ℤ[X]/(X^3 - 4X + 6)` for nonnegative even `Z = 2x`
with `Z^3 - 4Z + 6 = 6 Y^2` (class number `1`, fundamental unit `ε = (-19, -5, 1)`). -/
def H1 : Prop :=
  let mul : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) := fun x y =>
    let (a0, a1, a2) := x
    let (b0, b1, b2) := y
    (a0 * b0 - 6 * (a1 * b2 + a2 * b1),
     a0 * b1 + a1 * b0 + 4 * (a1 * b2 + a2 * b1) - 6 * (a2 * b2),
     a0 * b2 + a1 * b1 + a2 * b0 + 4 * (a2 * b2))
  let gamma : ℤ → ℤ × ℤ × ℤ := fun Z =>
    if Z % 3 = 0 then (0, -1, 0)
    else if Z % 3 = 1 then (-2, -1, 0)
    else (2, -1, 0)
  ∀ x Y : ℤ, 0 ≤ x → (2 * x) ^ 3 - 4 * (2 * x) + 6 = 6 * Y ^ 2 →
    ∃ (k : Bool) (ξ : ℤ × ℤ × ℤ),
      (2 * x, -1, 0) =
        mul (gamma (2 * x))
          (mul (if k then (-19, -5, 1) else (1, 0, 0)) (mul ξ ξ))

/-- `H2`: Binary quartic Thue bound for the `2x ≡ 0 (mod 3)` 2-covering. -/
def H2 : Prop :=
  ∀ X Y : ℤ,
    X ^ 4 - 36 * X * Y ^ 3 + 36 * Y ^ 4 = 1 ∨
    X ^ 4 - 36 * X * Y ^ 3 + 36 * Y ^ 4 = 9 →
    |X| ≤ 3 ∧ |Y| ≤ 1

/-- `H3`: Binary quartic Thue bound for the `2x ≡ 1 (mod 3)` 2-covering. -/
def H3 : Prop :=
  ∀ X Y : ℤ,
    X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
    X ^ 4 + 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
    |X| ≤ 3 ∧ |Y| ≤ 2

/-- `H4`: Binary quartic Thue bound for the `2x ≡ 2 (mod 3)` 2-covering. -/
def H4 : Prop :=
  ∀ X Y : ℤ,
    X ^ 4 - 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 1 ∨
    X ^ 4 - 18 * X ^ 2 * Y ^ 2 - 36 * X * Y ^ 3 + 9 * Y ^ 4 = 9 →
    |X| ≤ 1 ∧ |Y| ≤ 1

/-- Main reduction theorem: `H1 → H2 → H3 → H4 → OMA.R_Erdos849_erdos_849_R1_H2_R2.H1`. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos849_erdos_849_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 m n heq
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [heq]; decide
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let x : ℤ := (n : ℤ) - 1
  let Y : ℤ := 2 * (m : ℤ) - 1
  have hx0 : 0 ≤ x := by dsimp [x]; omega
  have hdioph : (2 * x) ^ 3 - 4 * (2 * x) + 6 = 6 * Y ^ 2 :=
    choose_two_eq_choose_three_dioph hn1 heq
  obtain ⟨k, ξ, hfac⟩ := h1 x Y hx0 hdioph
  change (2 * x, -1, 0) =
    cubicMul (gammaOfMod3 (2 * x))
      (cubicMul (if k then (-19, -5, 1) else (1, 0, 0)) (cubicMul ξ ξ)) at hfac
  have hmod : (2 * x) % 3 = 0 ∨ (2 * x) % 3 = 1 ∨ (2 * x) % 3 = 2 := by omega
  have h2x_le : 2 * x ≤ 70 := by
    rcases hmod with hm0 | hm1 | hm2
    · have hg : gammaOfMod3 (2 * x) = (0, -1, 0) := by simp [gammaOfMod3, hm0]
      rw [hg] at hfac
      cases k with
      | true =>
        simp only [↓reduceIte] at hfac
        exact absurd hfac (by simpa using no_eps_solution x 0 ξ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, cubicMul_one_left] at hfac
        exact case_mod0 h2 hfac
    · have hg : gammaOfMod3 (2 * x) = (-2, -1, 0) := by simp [gammaOfMod3, hm1]
      rw [hg] at hfac
      cases k with
      | true =>
        simp only [↓reduceIte] at hfac
        exact absurd hfac (by simpa using no_eps_solution x (-1) ξ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, cubicMul_one_left] at hfac
        exact case_mod1 h3 hfac
    · have hg : gammaOfMod3 (2 * x) = (2, -1, 0) := by simp [gammaOfMod3, hm2]
      rw [hg] at hfac
      cases k with
      | true =>
        simp only [↓reduceIte] at hfac
        exact absurd hfac (by simpa using no_eps_solution x 1 ξ)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, cubicMul_one_left] at hfac
        exact case_mod2 h4 hfac
  have hn36 : n ≤ 36 := by dsimp [x] at h2x_le; omega
  rw [heq]
  exact choose_three_le_of_le hn36

end OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1
