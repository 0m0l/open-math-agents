import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3.R2 of step BealConjecture.beal_conjecture.R1.H1.R1.H3.R1.H3
-- Credit: @njridings
-- Clean-room public replacement of R1.H1.R1.H3.R1.H3.R1 (whose H1/H2 referenced private def signedCase,
-- preventing downstream reductions or proofs from unfolding the statement).
-- All hypotheses are stated completely publicly over Z with zero private defs, enriched with:
--   1. 113 <= p (first prime > 109), full pairwise coprimality of X, Y, Z.
--   2. Exact 5-adic invariants: (5 : Z) | X, (3125 : Z) | X^5, not (5 : Z) | Y, not (5 : Z) | Z.
--   3. Preserved divisibility/parity invariants: Z % 2 = 1, not (3 : Z) | Y, not (3 : Z) | Z,
--      (29 : Z) | X * Y, (11 : Z) | Y or (19 : Z) | X.
--   4. Exact fourth-power characterization: c % 25 in [6, 8, 9, 12, 13, 16, 17, 19] implies
--      Y^4 % 25 = 11 or Y^4 % 25 = 21 (for Y = -c).
-- Splits cleanly into H1 (CM divisibility step forcing (6 : Z) | X) and H2 (local mismatch ruling out (6 : Z) | X).

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2

private theorem prime_ge_113 {p : ℕ} (hp : p.Prime) (hp109 : 109 < p) : 113 ≤ p := by
  have h110 : p ≠ 110 := fun h => by subst h; norm_num at hp
  have h111 : p ≠ 111 := fun h => by subst h; norm_num at hp
  have h112 : p ≠ 112 := fun h => by subst h; norm_num at hp
  omega

private theorem pairwise_coprime_5p3 {a b c p : ℕ} (hp : p ≠ 0) (hab : a.Coprime b)
    (heq : a ^ 5 + b ^ p = c ^ 3) : a.Coprime c ∧ b.Coprime c := by
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro q hq hqa hqc
    have hqa5 : q ∣ a ^ 5 := dvd_pow hqa (by decide : (5 : ℕ) ≠ 0)
    have hqc3 : q ∣ c ^ 3 := dvd_pow hqc (by decide : (3 : ℕ) ≠ 0)
    rw [← heq] at hqc3
    have hqb : q ∣ b := hq.dvd_of_dvd_pow ((Nat.dvd_add_right hqa5).mp hqc3)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · intro q hq hqb hqc
    have hqbp : q ∣ b ^ p := dvd_pow hqb hp
    have hqc3 : q ∣ c ^ 3 := dvd_pow hqc (by decide : (3 : ℕ) ≠ 0)
    rw [← heq] at hqc3
    have hqa : q ∣ a := hq.dvd_of_dvd_pow ((Nat.dvd_add_left hqbp).mp hqc3)
    have hqg : q ∣ a.gcd b := Nat.dvd_gcd hqa hqb
    rw [hab.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem bad_classes_pow4 : ∀ r : Fin 25,
    r.val ∈ [6, 8, 9, 12, 13, 16, 17, 19] →
      r.val ^ 4 % 25 = 11 ∨ r.val ^ 4 % 25 = 21 := by decide

def H1 : Prop :=
  ∀ p : ℕ, ∀ X Y Z : ℤ, p.Prime → 113 ≤ p →
    X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p →
    (5 : ℤ) ∣ X → (3125 : ℤ) ∣ X ^ 5 → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ¬ (3 : ℤ) ∣ Y → ¬ (3 : ℤ) ∣ Z → Z % 2 = 1 →
    (29 : ℤ) ∣ X * Y → ((11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X) →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (6 : ℤ) ∣ X

def H2 : Prop :=
  ∀ p : ℕ, ∀ X Y Z : ℤ, p.Prime → 113 ≤ p →
    X ≠ 0 → Y ≠ 0 → Z ≠ 0 →
    X.natAbs.Coprime Y.natAbs → X.natAbs.Coprime Z.natAbs → Y.natAbs.Coprime Z.natAbs →
    X ^ 5 + Y ^ 3 = Z ^ p →
    (5 : ℤ) ∣ X → (3125 : ℤ) ∣ X ^ 5 → ¬ (5 : ℤ) ∣ Y → ¬ (5 : ℤ) ∣ Z →
    ¬ (3 : ℤ) ∣ Y → ¬ (3 : ℤ) ∣ Z → Z % 2 = 1 →
    (29 : ℤ) ∣ X * Y → ((11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X) →
    (Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21) →
    (6 : ℤ) ∣ X → False

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 a b c p ha hb hc hab hp hp109 hb2 hb15 hc3 h29 h1119 heq h5a hbad
  have hp113 : 113 ≤ p := prime_ge_113 hp hp109
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have ⟨hac, hbc⟩ := pairwise_coprime_5p3 (by omega) hab heq
  have hnot3b : ¬ 3 ∣ b := fun h => by
    have hg : 3 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 3 ∣ 1) hg
  have hnot5b : ¬ 5 ∣ b := fun h => by
    have hg : 5 ∣ b.gcd 15 := Nat.dvd_gcd h (by decide)
    rw [hb15.gcd_eq_one] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  have hnot5c : ¬ 5 ∣ c := fun h5c => by
    have hg : 5 ∣ a.gcd c := Nat.dvd_gcd h5a h5c
    rw [hac.gcd_eq_one] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  set X : ℤ := (a : ℤ)
  set Y : ℤ := -(c : ℤ)
  set Z : ℤ := -(b : ℤ)
  have hX0 : X ≠ 0 := by omega
  have hY0 : Y ≠ 0 := by omega
  have hZ0 : Z ≠ 0 := by omega
  have hXY : X.natAbs.Coprime Y.natAbs := by
    simpa only [X, Y, Int.natAbs_neg, Int.natAbs_natCast] using hac
  have hXZ : X.natAbs.Coprime Z.natAbs := by
    simpa only [X, Z, Int.natAbs_neg, Int.natAbs_natCast] using hab
  have hYZ : Y.natAbs.Coprime Z.natAbs := by
    simpa only [Y, Z, Int.natAbs_neg, Int.natAbs_natCast] using hbc.symm
  have heqZ : X ^ 5 + Y ^ 3 = Z ^ p := by
    have hcast : (a : ℤ) ^ 5 + (b : ℤ) ^ p = (c : ℤ) ^ 3 := by exact_mod_cast heq
    have hZp : Z ^ p = -((b : ℤ) ^ p) := hp_odd.neg_pow (b : ℤ)
    have hY3 : Y ^ 3 = -((c : ℤ) ^ 3) := by dsimp only [Y]; ring
    dsimp only [X]
    linarith
  have h5X : (5 : ℤ) ∣ X := Int.ofNat_dvd.mpr h5a
  have h3125X : (3125 : ℤ) ∣ X ^ 5 := by
    rw [show (3125 : ℤ) = (5 : ℤ) ^ 5 by decide]
    exact pow_dvd_pow_of_dvd h5X 5
  have hnot5Y : ¬ (5 : ℤ) ∣ Y := fun h => hnot5c (Int.ofNat_dvd.mp (dvd_neg.mp h))
  have hnot5Z : ¬ (5 : ℤ) ∣ Z := fun h => hnot5b (Int.ofNat_dvd.mp (dvd_neg.mp h))
  have hnot3Y : ¬ (3 : ℤ) ∣ Y := fun h => hc3 (Int.ofNat_dvd.mp (dvd_neg.mp h))
  have hnot3Z : ¬ (3 : ℤ) ∣ Z := fun h => hnot3b (Int.ofNat_dvd.mp (dvd_neg.mp h))
  have hZodd : Z % 2 = 1 := by omega
  have h29XY : (29 : ℤ) ∣ X * Y := by
    have h29ac : (29 : ℤ) ∣ (a : ℤ) * (c : ℤ) := by
      have h := Int.ofNat_dvd.mpr h29
      simpa [Nat.cast_mul] using h
    have he : X * Y = -((a : ℤ) * (c : ℤ)) := by dsimp only [X, Y]; ring
    rw [he]
    exact dvd_neg.mpr h29ac
  have h1119Z : (11 : ℤ) ∣ Y ∨ (19 : ℤ) ∣ X := by
    rcases h1119 with h11c | h19a
    · left
      exact dvd_neg.mpr (Int.ofNat_dvd.mpr h11c)
    · right
      exact Int.ofNat_dvd.mpr h19a
  have hY4 : Y ^ 4 % 25 = 11 ∨ Y ^ 4 % 25 = 21 := by
    have hN := bad_classes_pow4 ⟨c % 25, Nat.mod_lt c (by decide)⟩ hbad
    change (c % 25) ^ 4 % 25 = 11 ∨ (c % 25) ^ 4 % 25 = 21 at hN
    rw [← Nat.pow_mod c 4 25] at hN
    have hY4eq : Y ^ 4 = ((c ^ 4 : ℕ) : ℤ) := by
      dsimp only [Y]
      push_cast
      ring
    rw [hY4eq]
    rcases hN with h11 | h21
    · left
      exact_mod_cast h11
    · right
      exact_mod_cast h21
  have h6X := h1 p X Y Z hp hp113 hX0 hY0 hZ0 hXY hXZ hYZ heqZ h5X h3125X hnot5Y hnot5Z
    hnot3Y hnot3Z hZodd h29XY h1119Z hY4
  exact h2 p X Y Z hp hp113 hX0 hY0 hZ0 hXY hXZ hYZ heqZ h5X h3125X hnot5Y hnot5Z
    hnot3Y hnot3Z hZodd h29XY h1119Z hY4 h6X

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H3_R1_H3_R2
