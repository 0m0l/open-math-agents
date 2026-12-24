import OMAStatements.S_mo_342611
import Mathlib

namespace OMA.P_mo_342611
open OMA.S_mo_342611

theorem k4_mod (a r : Nat) : kronNeg4 (12 * a + r) = kronNeg4 r := by
  unfold kronNeg4
  have h1 : (12 * a + r) % 2 = r % 2 := by omega
  have h2 : (12 * a + r) % 4 = r % 4 := by omega
  rw [h1, h2]

theorem k3_mod (a r : Nat) : kronNeg3 (12 * a + r) = kronNeg3 r := by
  unfold kronNeg3
  have h1 : (12 * a + r) % 3 = r % 3 := by omega
  rw [h1]

theorem g_mod (a b r s : Nat) : genusNum (12 * a + r) (12 * b + s) =
    genusNum r s + 12 * (12 * a * b + a * ((s : Int) - 1) + b * ((r : Int) - 1)) := by
  unfold genusNum e2Pair e3Pair
  rw [k4_mod, k4_mod, k3_mod, k3_mod]
  push_cast; ring

theorem finite_check : ∀ r < 12, ∀ s < 12, (r % 2 = 0 → r = 2) → (r % 3 = 0 → r = 3) →
    (s % 2 = 0 → s = 2) → (s % 3 = 0 → s = 3) → ¬ (r = 2 ∧ s = 2) → ¬ (r = 3 ∧ s = 3) →
    genusNum r s % 12 = 0 := by
  intro r hr s hs
  interval_cases r <;> interval_cases s <;> unfold genusNum e2Pair e3Pair kronNeg4 kronNeg3 <;> decide

theorem prime_two {p : Nat} (hp : isPrimeNat p) : p % 2 = 0 → p = 2 := by
  intro h
  by_contra hne
  exact hp.2 2 le_rfl (by have := hp.1; omega) h

theorem prime_three {p : Nat} (hp : isPrimeNat p) : p % 3 = 0 → p = 3 := by
  intro h
  by_contra hne
  have : p ≠ 0 := by have := hp.1; omega
  exact hp.2 3 (by norm_num) (by omega) h

theorem k4_bd (n : Nat) : 0 ≤ 1 - kronNeg4 n ∧ 1 - kronNeg4 n ≤ 2 := by
  unfold kronNeg4; split_ifs <;> norm_num

theorem k3_bd (n : Nat) : 0 ≤ 1 - kronNeg3 n ∧ 1 - kronNeg3 n ≤ 2 := by
  unfold kronNeg3; split_ifs <;> norm_num

end OMA.P_mo_342611

open OMA.S_mo_342611 OMA.P_mo_342611 in
/-- Ring identities for quaternions; genus via residues mod 12 plus a finite bound; positive definite conics; stereographic identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_342611.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, by decide, by decide, by decide⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ ⟨z0, z1, z2, z3⟩
    simp only [qMul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rintro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [qMul, qConj, Prod.mk.injEq, neg_neg]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> ring
  · rintro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [qMul, qNrd]
    ring
  · intro p q hp hq hpq
    obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < 12 ∧ p = 12 * a + r := ⟨p / 12, p % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 12).symm⟩
    obtain ⟨b, s, hs, rfl⟩ : ∃ b s, s < 12 ∧ q = 12 * b + s := ⟨q / 12, q % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 12).symm⟩
    rw [g_mod, Int.add_mul_emod_self_left]
    have p2 := prime_two hp
    have p3 := prime_three hp
    have q2 := prime_two hq
    have q3 := prime_three hq
    apply finite_check r hr s hs
    · intro h; have := p2 (by omega); omega
    · intro h; have := p3 (by omega); omega
    · intro h; have := q2 (by omega); omega
    · intro h; have := q3 (by omega); omega
    · rintro ⟨h1, h2⟩
      have := p2 (by omega); have := q2 (by omega); omega
    · rintro ⟨h1, h2⟩
      have := p3 (by omega); have := q3 (by omega); omega
  · intro p q hp hq hpq
    constructor
    · intro h
      have hp2 := hp.1
      have e2b : e2Pair p q ≤ 4 := by
        unfold e2Pair
        have := k4_bd p; have := k4_bd q
        nlinarith
      have e2n : 0 ≤ e2Pair p q := by
        unfold e2Pair
        have := k4_bd p; have := k4_bd q
        nlinarith
      have e3b : e3Pair p q ≤ 4 := by
        unfold e3Pair
        have := k3_bd p; have := k3_bd q
        nlinarith
      have hb : ((p : Int) - 1) * ((q : Int) - 1) ≤ 16 := by
        unfold genusNum at h; linarith
      have hpI : (2 : Int) ≤ p := by exact_mod_cast hp2
      have hqI : (p : Int) + 1 ≤ q := by exact_mod_cast hpq
      have hp4 : p ≤ 4 := by
        have : (p : Int) ≤ 4 := by nlinarith
        exact_mod_cast this
      have hq17 : q ≤ 17 := by
        have : (q : Int) ≤ 17 := by nlinarith
        exact_mod_cast this
      interval_cases p <;> interval_cases q <;>
        first
        | decide
        | exact absurd h (by decide)
        | exact absurd (hq.2 2 (by norm_num) (by norm_num)) (by norm_num)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · intro x y z h
    have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨by assumption, by assumption, by assumption⟩
  · intro x y z h
    have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨by assumption, by assumption, by assumption⟩
  · intro x y z h
    have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨by assumption, by assumption, by assumption⟩
  · intro a b c x0 y0 z0 s t h
    simp only [stereoConic]
    linear_combination (a * s * s + b * t * t) ^ 2 * h
  · intro p
    simp [hypInv, alInv]
  · intro c6 c4 c2 c0 x y h
    unfold onBielliptic at h ⊢
    simp only [hypInv, alInv]
    refine ⟨by linear_combination h, by linear_combination h, by linear_combination h,
      by linear_combination (x * x) * h⟩
