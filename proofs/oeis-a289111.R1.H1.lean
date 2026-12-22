import OMAReductions.R_oeis_a289111_R1
import Mathlib

/-!
Covering congruences modulo 48: for every k one of the primes 3, 7, 5, 17, 13, 257, 97 divides
444813635233 - 2 ^ k, and one of 3, 5, 17, 13, 257, 241, 673 divides 444813635231 - 2 ^ k.
Since 2 ^ 38 < 444813635232 < 2 ^ 39 with margin, the absolute values exceed 673, so both
numbers are composite.
-/

namespace A289111Member

open OMA.S_oeis_a289111

/-- A covering system for the exponent `k` modulo 48: entries are `(p, d, c)` with
`2 ^ d ≡ 1` and `2 ^ c ≡ t` modulo `p`, and every residue `r` modulo 48 has `r % d = c` for some
entry. -/
private def Covers (t : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ r : ℕ, r < 48 → ∃ x ∈ l, 48 % x.2.1 = 0 ∧ r % x.2.1 = x.2.2 ∧ 2 ^ x.2.1 % x.1 = 1 % x.1 ∧
    2 ^ x.2.2 % x.1 = t % x.1 ∧ 2 ≤ x.1 ∧ x.1 ≤ 673

private instance (t : ℕ) (l : List (ℕ × ℕ × ℕ)) : Decidable (Covers t l) := by
  unfold Covers; infer_instance

private theorem pow_period (p d k : ℕ) (h : 2 ^ d % p = 1 % p) :
    2 ^ k ≡ 2 ^ (k % d) [MOD p] := by
  have e : 2 ^ k = (2 ^ d) ^ (k / d) * 2 ^ (k % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h1 : (2 ^ d) ^ (k / d) ≡ 1 ^ (k / d) [MOD p] := Nat.ModEq.pow _ h
  rw [e]
  simpa using h1.mul_right (2 ^ (k % d))

private theorem composite_of_cover (t : ℕ) (l : List (ℕ × ℕ × ℕ)) (hc : Covers t l)
    (h1 : 274877906944 + 1000 < t) (h2 : t + 1000 < 549755813888) (k : ℕ) :
    Composite (Int.natAbs ((t : ℤ) - (2 : ℤ) ^ k)) := by
  obtain ⟨⟨p, d, c⟩, -, hd, hr, hp1, hpc, hp2, hp3⟩ := hc (k % 48) (Nat.mod_lt _ (by norm_num))
  simp only at hd hr hp1 hpc hp2 hp3
  have hkd : k % d = c := by
    rw [← hr, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)]
  have hmod : 2 ^ k ≡ t [MOD p] := by
    have := pow_period p d k hp1
    rw [hkd] at this
    exact this.trans hpc
  have hdvd : (p : ℤ) ∣ (t : ℤ) - (2 : ℤ) ^ k := by
    have := (Nat.modEq_iff_dvd).mp hmod
    simpa using this
  have hnat : p ∣ Int.natAbs ((t : ℤ) - (2 : ℤ) ^ k) := Int.natCast_dvd.mp hdvd
  have hbig : 673 < Int.natAbs ((t : ℤ) - (2 : ℤ) ^ k) := by
    have hcast : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast]
    rcases Nat.lt_or_ge k 39 with hk | hk
    · have : 2 ^ k ≤ 2 ^ 38 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e38 : (2 : ℕ) ^ 38 = 274877906944 := by norm_num
      omega
    · have : 2 ^ 39 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have e39 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
      omega
  refine ⟨by omega, fun hprime => ?_⟩
  rcases (Nat.dvd_prime hprime).mp hnat with h | h <;> omega

private theorem cover_plus : Covers 444813635233
    [(3, 2, 0), (7, 3, 1), (5, 4, 3), (17, 8, 5), (13, 12, 5), (257, 16, 9), (97, 48, 33)] := by
  decide +kernel

private theorem cover_minus : Covers 444813635231
    [(3, 2, 1), (5, 4, 0), (17, 8, 6), (13, 12, 2), (257, 16, 10), (241, 24, 10), (673, 48, 18)] := by
  decide +kernel

theorem member : goodEven 444813635232 := by
  refine ⟨⟨222406817616, by norm_num⟩, fun k _ => ⟨?_, ?_⟩⟩
  · have h := composite_of_cover 444813635233 _ cover_plus (by norm_num) (by norm_num) k
    have e : ((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k + 1 = ((444813635233 : ℕ) : ℤ) - (2 : ℤ) ^ k := by
      push_cast; ring
    rw [e]; exact h
  · have h := composite_of_cover 444813635231 _ cover_minus (by norm_num) (by norm_num) k
    have e : ((444813635232 : ℕ) : ℤ) - (2 : ℤ) ^ k - 1 = ((444813635231 : ℕ) : ℤ) - (2 : ℤ) ^ k := by
      push_cast; ring
    rw [e]; exact h

end A289111Member

theorem OMA.solution : OMA.R_oeis_a289111_R1.H1 := A289111Member.member
