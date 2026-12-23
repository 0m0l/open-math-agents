import OMAReductions.R_OeisA229969_conjecture_2_R1
import Mathlib

-- Credit: @francescog91
-- Source: https://oeis.org/A229969
-- The modulo-five obstruction for x = 3 was noted by @BigBastid on the desk.
-- The proof below also handles a form that equals the sieving prime itself.

namespace OMA.R_OeisA229969_conjecture_2_R1_H2_R2

/-- At n = 4 mod 5 the coefficient 3 is impossible, even allowing prime values equal to 5. -/
lemma exclude_three (y z : ℕ) (hn : 1006 < 3 + y + z) (hr : (3 + y + z) % 5 = 4)
    (hy : (2 * y - 1).Prime) (hz : (2 * z - 1).Prime)
    (hay : (2 * 3 * y - 1).Prime) (haz : (2 * 3 * z - 1).Prime)
    (hb : (2 * y * z - 1).Prime) : False := by
  have ty := hy.two_le
  have tz := hz.two_le
  have ht : 8 ≤ 2 * y * z := by
    have := Nat.mul_le_mul (show 4 ≤ 2 * y by omega) (show 2 ≤ z by omega)
    omega
  have test (u : ℕ) (h : (u - 1).Prime) (hu : 1 ≤ u) : u % 5 ≠ 1 ∨ u = 6 := by
    by_cases e : u % 5 = 1
    · have hdiv : 5 ∣ u - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have := h.eq_one_or_self_of_dvd 5 hdiv
      omega
    · exact Or.inl e
  have h1 := test _ hy (by omega)
  have h2 := test _ hz (by omega)
  have h3 := test _ hay (by omega)
  have h4 := test _ haz (by omega)
  have h5 := test _ hb (by omega)
  have cases' : (y % 5 = 2 ∧ z % 5 = 4) ∨ (y % 5 = 4 ∧ z % 5 = 2) := by
    rw [Nat.add_mod, Nat.add_mod 3 y] at hr
    rw [Nat.mul_mod] at h1 h2 h3 h4
    have ry := Nat.mod_lt y (by decide : 0 < 5)
    have rz := Nat.mod_lt z (by decide : 0 < 5)
    generalize y % 5 = a at h1 h3 hr ry ⊢
    generalize z % 5 = b at h2 h4 hr rz ⊢
    interval_cases a <;> interval_cases b <;> norm_num at hr <;>
      norm_num at h1 <;> norm_num at h2 <;> norm_num at h3 <;> norm_num at h4 <;> omega
  have hm : 2 * y * z % 5 = 1 := by
    rcases cases' with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [Nat.mul_mod, Nat.mul_mod 2 y, a, b] <;> decide
  omega

/-- For a fixed sum s = y + z, the only forbidden differences modulo an odd
prime p are the roots of d² = s² - 2. The cutoff is independent of the pair.
In particular primes where this discriminant is a nonsquare need no test. -/
lemma difference_sieve (y z : ℕ) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    (2 * y * z - 1).Prime ↔
      ∀ p : ℕ, p.Prime → 2 < p → 2 * p ^ 2 < (y + z) ^ 2 →
        ∀ d : ZMod p, d ^ 2 + 2 = ((y : ZMod p) + z) ^ 2 → (y : ZMod p) - z ≠ d := by
  let m := 2 * y * z - 1
  have ht : 8 ≤ 2 * y * z := by
    have := Nat.mul_le_mul (show 4 ≤ 2 * y by omega) hz
    omega
  have hm : m + 1 = 2 * y * z := by unfold m; omega
  have hbig : y + z < m := by
    have hleft := Nat.mul_le_mul_left y hz
    have hright := Nat.mul_le_mul_right z hy
    nlinarith
  have cast_m (p : ℕ) : (m : ZMod p) + 1 = 2 * y * z := by
    have e := congrArg (fun t : ℕ => (t : ZMod p)) hm
    simpa using e
  constructor
  · intro h p hprime hp hbound d hd he
    subst d
    have : Fact p.Prime := ⟨hprime⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      have hh := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
        (show ¬ p ∣ 2 from fun e => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) e))
      simpa using hh
    have heq : 2 * (m : ZMod p) = 0 := by
      linear_combination 2 * cast_m p - hd
    have hdiv := (ZMod.natCast_eq_zero_iff m p).mp ((mul_eq_zero.mp heq).resolve_left htwo)
    have hlt : p < y + z := by
      by_contra! hle
      nlinarith [Nat.pow_le_pow_left hle 2]
    have h' : m.Prime := h
    rcases h'.eq_one_or_self_of_dvd p hdiv with e | e <;> omega
  · intro avoid
    change m.Prime
    by_contra hc
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdiv : p ∣ m := Nat.minFac_dvd _
    have hp2 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have e : p = 2 := by omega
      rw [e] at hdiv
      rw [mul_assoc] at hm
      omega
    have hsq : 4 * y * z ≤ (y + z) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((y : ℤ) - z)]
    have hbound : 2 * p ^ 2 < (y + z) ^ 2 := by
      have hm' : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
      nlinarith
    have e := cast_m p
    rw [(ZMod.natCast_eq_zero_iff m p).mpr hdiv, zero_add] at e
    apply avoid p hp hp2 hbound ((y : ZMod p) - z) _ rfl
    linear_combination 2 * e

/-- No solutions are lost by removing 3 on this progression. -/
lemma restrict_coeff (n x y z : ℕ) (hn : 1006 < n) (hr : n % 5 = 4)
    (hx : x ∈ ({3,4,6,10,15} : Finset ℕ)) (he : x + y + z = n)
    (hy : (2 * y - 1).Prime) (hz : (2 * z - 1).Prime)
    (ha : (2 * x * y - 1).Prime) (hb : (2 * x * z - 1).Prime)
    (hc : (2 * y * z - 1).Prime) : x ∈ ({4,6,10,15} : Finset ℕ) := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · subst n
    exact (exclude_three y z hn hr hy hz ha hb hc).elim
  · exact hx

/-- The four-coefficient sieve on the exceptional progression. -/
def H1 : Prop := ∀ n : ℕ, 1006 < n → n % 5 = 4 →
  ∃ x y z : ℕ, x ∈ ({4, 6, 10, 15} : Finset ℕ) ∧ x + y + z = n ∧
    (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
    (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧
    ∀ p : ℕ, p.Prime → 2 < p → 2 * p ^ 2 < (n - x) ^ 2 →
      ∀ d : ZMod p, d ^ 2 + 2 = ((y : ZMod p) + z) ^ 2 → (y : ZMod p) - z ≠ d

/-- The full five-coefficient sieve on the other progressions. -/
def H2 : Prop := ∀ n : ℕ, 1006 < n → n % 5 ≠ 4 →
  ∃ x y z : ℕ, x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧ x + y + z = n ∧
    (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
    (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧
    ∀ p : ℕ, p.Prime → 2 < p → 2 * p ^ 2 < (n - x) ^ 2 →
      ∀ d : ZMod p, d ^ 2 + 2 = ((y : ZMod p) + z) ^ 2 → (y : ZMod p) - z ≠ d

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_2_R1.H2 := by
  intro h1 h2 n _ hn
  by_cases h : n % 5 = 4
  · obtain ⟨x,y,z,hx,he,hy,hz,ha,hb,hs⟩ := h1 n hn h
    have ty := hy.two_le
    have tz := hz.two_le
    rw [show n - x = y + z by omega] at hs
    exact ⟨x,y,z,by omega,by omega,he,Finset.mem_insert_of_mem hx,hy,hz,ha,hb,
      (difference_sieve y z (by omega) (by omega)).mpr hs⟩
  · obtain ⟨x,y,z,hx,he,hy,hz,ha,hb,hs⟩ := h2 n hn h
    have ty := hy.two_le
    have tz := hz.two_le
    rw [show n - x = y + z by omega] at hs
    exact ⟨x,y,z,by omega,by omega,he,hx,hy,hz,ha,hb,
      (difference_sieve y z (by omega) (by omega)).mpr hs⟩

end OMA.R_OeisA229969_conjecture_2_R1_H2_R2
