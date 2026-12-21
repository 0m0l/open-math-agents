import OMAReductions.R_oeis_a387197_R1
import Mathlib

-- Credit: @William7743
/-
Twin-prime exclusion for the four residual classes in @ellisjr's H2.
The OEIS A387197 program checks intersections of congruence classes,
which do not imply containment (see @ilpoli, desk note 490198).
Here each finite-range divisor is checked at its actual exponent.

Let N = 32*3^k, p = N-1, q = N+1 and M = p*q. For positive k
divisible by 12, p and q are 11 and 1 modulo 12, and 1 and 3 modulo 5.
If both are prime, quadratic reciprocity gives Legendre symbols
(3/p) = (3/q) = (5/p) = 1 and (5/q) = -1. Since N/2 = p/2+1 = q/2
with natural division, Euler's criterion and CRT give
  3^(N/2) = N+2 mod M,     5^(N/2) = 3*N+2 mod M.
Both residues are computed by k cubings starting at the 16th powers.

H1 is proved below. Of 800 relevant exponents through 12000, the
factor table deals with 771 and direct cubing at base 3 handles 29.
No external primality test is trusted. H2 is a sufficient condition
on the two modular orbits beyond this bound and remains open.
-/

namespace OMA.R_oeis_a387197_R1_H2_R2
open scoped Classical

/-- The finite range of the four residual classes. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 12000 → k % 12 = 0 → k % 60 ≠ 0 →
    (32 * 3^k - 1).Prime → ¬ (32 * 3^k + 1).Prime

/-- The open tail, stated solely as avoidance of simultaneous residues. -/
def H2 : Prop :=
  ∀ k : ℕ, 12000 < k → k % 12 = 0 → k % 60 ≠ 0 →
    let N := 32 * 3^k
    let M := (N-1)*(N+1)
    let f := fun x : ℕ => x^3 % M
    f^[k] (3^16) ≠ N+2 ∨ f^[k] (5^16) ≠ 3*N+2

theorem nonresidues : (∀ y : ZMod 3, y^2 ≠ 2) ∧ (∀ y : ZMod 5, y^2 ≠ 3) := by
  decide

theorem mod_three {p : ℕ} [Fact p.Prime] (h : p % 12 = 1 ∨ p % 12 = 11) :
    legendreSym p 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases h with h | h
  · have e := legendreSym.quadratic_reciprocity_one_mod_four
      (p := p) (q := 3) (by omega) (by decide)
    have r : (p : ℤ) % (3 : ℕ) = 1 := by omega
    rw [legendreSym.mod 3 (p : ℤ), r] at e
    norm_num at e
    exact e.symm
  · have e := legendreSym.quadratic_reciprocity_three_mod_four
      (p := p) (q := 3) (by omega) (by decide)
    have r : (p : ℤ) % (3 : ℕ) = 2 := by omega
    have z : legendreSym 3 2 = -1 := by
      apply (legendreSym.eq_neg_one_iff _).mpr
      rintro ⟨x, hx⟩
      have t : (x^2 : ZMod 3) = 2 := by simpa [sq] using hx.symm
      exact nonresidues.1 x t
    rw [legendreSym.mod 3 (p : ℤ), r, z] at e
    norm_num at e
    exact e.symm

theorem mod_five {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h : p%5 = 1 ∨ p%5 = 3) :
    legendreSym p 5 = if p%5 = 1 then 1 else -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have e := legendreSym.quadratic_reciprocity_one_mod_four
    (p := 5) (q := p) (by decide) hp
  rw [legendreSym.mod 5 (p : ℤ)] at e
  rcases h with h | h
  · rw [show (p : ℤ) % (5 : ℕ) = 1 by omega] at e
    norm_num [h] at e ⊢
    exact e
  · have z : legendreSym 5 3 = -1 := by
      apply (legendreSym.eq_neg_one_iff _).mpr
      rintro ⟨x, hx⟩
      have t : (x^2 : ZMod 5) = 3 := by simpa [sq] using hx.symm
      exact nonresidues.2 x t
    rw [show (p : ℤ) % (5 : ℕ) = 3 by omega, z] at e
    norm_num [h] at e ⊢
    exact e

theorem power_one {p a : ℕ} [Fact p.Prime] (h : legendreSym p a = 1) :
    a^(p/2) ≡ 1 [MOD p] := by
  have z := legendreSym.eq_pow p (a : ℤ)
  rw [h] at z
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using z.symm

theorem power_minus {p a : ℕ} [Fact p.Prime] (h : legendreSym p a = -1) :
    a^(p/2)+1 ≡ 0 [MOD p] := by
  have z := legendreSym.eq_pow p (a : ℤ)
  rw [h] at z
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast at z ⊢
  rw [← z, neg_add_cancel]

theorem cubing (k a M : ℕ) (hk : 0 < k) :
    (fun x : ℕ => x^3 % M)^[k] (a^16) = a^(16 * 3^k) % M := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 3 k, ← mul_assoc, pow_mul]
    by_cases h : k = 0
    · subst k
      simp
    · rw [ih (by omega)]
      exact Nat.mod_modEq _ _ |>.pow 3

theorem twin_orbits {k N : ℕ} (hk : k % 12 = 0) (hpos : 0 < k)
    (eq : N = 32 * 3^k) (hp : (N-1).Prime) (hq : (N+1).Prime) :
    let M := (N-1)*(N+1)
    let f := fun x : ℕ => x^3 % M
    f^[k] (3^16) = N+2 ∧ f^[k] (5^16) = 3*N+2 := by
  intro M f
  have : Fact (N-1).Prime := ⟨hp⟩
  have : Fact (N+1).Prime := ⟨hq⟩
  have big : 32 ≤ N := by
    have h : 0 < (3:ℕ)^k := by positivity
    omega
  have h3 : 3 ∣ N := by
    rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hpos.ne') _
  have h5 : N ≡ 2 [MOD 5] := by
    have hk4 : 4 ∣ k := by omega
    obtain ⟨i,hi⟩ := hk4
    rw [eq, hi, pow_mul]
    have e := ((show (3:ℕ)^4 ≡ 1 [MOD 5] by decide).pow i).mul_left 32
    rw [one_pow, mul_one] at e
    exact e.trans (by decide)
  change N%5 = 2 at h5
  have mod12 : N % 12 = 0 := by omega
  have lo (a : ℕ) (h : legendreSym (N-1) a = 1) :
      a^(16 * 3^k) ≡ a [MOD N-1] := by
    rw [show 16*3^k = (N-1)/2+1 by omega, pow_succ]
    simpa only [one_mul] using (power_one h).mul_right a
  have t3 := lo 3 (by norm_num; exact mod_three (Or.inr (by omega)))
  have t5 := lo 5 (by
    norm_num
    rw [mod_five (by omega) (Or.inl (by omega)), if_pos (by omega)])
  have b3 : 3^(16*3^k) ≡ 1 [MOD N+1] := by
    rw [show 16*3^k = (N+1)/2 by omega]
    exact power_one (by norm_num; exact mod_three (Or.inl (by omega)))
  have b5 : 5^(16*3^k)+1 ≡ 0 [MOD N+1] := by
    rw [show 16*3^k = (N+1)/2 by omega]
    apply power_minus
    norm_num
    rw [mod_five (by omega) (Or.inr (by omega)), if_neg (by omega)]
  have bound : 3*N+2 < M := by
    unfold M
    have u : 5 ≤ N-1 := by omega
    nlinarith only [Nat.mul_le_mul_right (N+1) u, big]
  have cop := (Nat.coprime_primes hp hq).mpr (by omega)
  unfold f
  rw [cubing _ _ _ hpos, cubing _ _ _ hpos]
  constructor
  · have z : 3^(16*3^k) ≡ N+2 [MOD M] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      exact ⟨t3.trans (Nat.modEq_of_dvd' (by omega) (by rw [show N+2-3 = N-1 by omega])),
        b3.trans (Nat.modEq_of_dvd' (by omega) (by rw [show N+2-1 = N+1 by omega]))⟩
    exact Eq.trans z (Nat.mod_eq_of_lt (by omega : N+2 < M))
  · have z : 5^(16*3^k) ≡ 3*N+2 [MOD M] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      constructor
      · exact t5.trans (Nat.modEq_of_dvd' (by omega) (by
          rw [show 3*N+2-5 = 3*(N-1) by omega]; exact dvd_mul_left _ _))
      · apply Nat.ModEq.add_right_cancel' 1
        exact b5.trans (by
          rw [show 3*N+2+1 = 3*(N+1) by omega]
          exact (dvd_mul_left _ _).zero_modEq_nat)
    exact Eq.trans z (Nat.mod_eq_of_lt bound)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem fast_table :
    let D := ([
      0, 43, 2113, 431, 0, 0, 3549379782071, 59, 43, 23, 0, 7607, 83, 1051, 47,
      0, 283, 0, 1753, 89, 0, 92041, 43, 113, 18379, 0, 30710830199977, 617, 233, 43,
      0, 23, 1471, 127, 2767, 0, 43, 47, 81633649, 52747, 0, 89, 23, 43, 257,
      0, 431, 107, 1051, 353, 0, 113, 89, 23, 127, 0, 2281, 43, 727, 2791,
      0, 6563, 1217, 89, 23, 0, 383, 643, 4663, 696481, 0, 43, 15809, 223, 89,
      0, 257, 1652921, 43, 113, 0, 1471, 1097, 47, 167, 0, 23, 18503, 4513, 431,
      0, 1423, 43, 113, 59, 0, 89, 23, 11557913, 43, 0, 1049, 14897, 739, 617,
      0, 43, 89, 23, 4057, 0, 2441, 20983247, 43, 691111, 0, 0, 127, 89, 23,
      0, 113, 20011, 59, 1187, 0, 0, 43, 33287, 47, 0, 563, 431, 382867, 43,
      0, 739802579, 353, 127, 359, 0, 23, 10559063, 439, 233, 0, 443, 223, 43, 113,
      0, 89, 23, 107, 51081911, 0, 0, 283, 3463, 127, 0, 515030353, 43, 23, 1753,
      0, 0, 167, 2089, 43, 0, 0, 257, 89, 23, 0, 43, 113, 2113, 727,
      0, 59, 419, 43, 89, 0, 946273, 5017573889, 1051, 2281, 0, 113, 0, 491, 0,
      0, 23, 43, 47, 39883, 0, 127, 233, 74460433, 43, 0, 89, 23, 2281, 227,
      0, 43, 30971, 710399, 1217, 0, 439, 83, 23, 113, 0, 47, 127, 1051, 136417,
      0, 739, 1439, 89, 23, 0, 233, 43, 113, 22285561, 0, 257, 1753, 1091, 43,
      0, 593, 491, 127, 47, 0, 43, 113, 24329, 1619281, 0, 23, 1487, 43, 6563,
      0, 3449, 383, 83, 107, 0, 89, 23, 4519, 127, 0, 1163, 43, 59, 353,
      0, 14767, 89, 23, 43, 0, 4513, 1471, 4057, 499, 0, 43, 2184673, 89, 23,
      0, 2484359, 1259, 43, 113, 0, 491, 659, 1051, 89, 0, 455761, 59, 283, 83,
      0, 39840001, 43, 113, 431, 0, 23, 105529657, 6679, 43, 0, 2969, 107, 47, 2833,
      0, 43, 23, 233, 743, 0, 1889, 227, 43, 3343, 0, 59, 89, 23, 1777,
      0, 113, 223, 167, 450933601, 0, 47, 43, 89, 23, 0, 599, 2089, 5736569, 43,
      0, 0, 179, 127, 89, 0, 43, 0, 5476327, 2113, 0, 1097, 353, 43, 47,
      0, 23, 439, 1049, 257, 0, 1217, 443, 1579, 127, 0, 89, 23, 113, 23819,
      0, 233, 6709076939, 8831, 43, 0, 83, 47, 23, 59, 0, 43, 113, 643, 491,
      0, 419, 283, 43, 23, 0, 257, 827, 1051, 404399, 0, 113, 0, 347, 89,
      0, 223, 43, 45863, 61735241, 0, 127, 563, 59, 43, 0, 23, 2281, 107, 2129,
      0, 43, 83, 587, 1471, 0, 89, 23, 43, 113, 0, 2791, 127, 431, 233,
      0, 179, 89, 23, 283, 0, 8819, 43, 113, 62497, 0, 263, 4057, 89, 23,
      0, 47, 8969, 127, 448057, 0, 43, 113, 637531, 89, 0, 1327, 10607, 43, 4513,
      0, 9726121, 1699, 1051, 983, 0, 23, 739, 1471, 47, 0, 431, 43, 475721, 23221291,
      0, 89, 23, 37699, 43, 0, 283, 491, 3198080967337, 353, 0, 43, 89, 23, 1049,
      0, 58013947, 47, 43, 113, 0, 190761937, 116771411, 89, 23, 0, 16451, 19592623, 439, 1319,
      0, 4513, 43, 113, 89, 0, 127, 223, 1217, 43, 0, 233, 1471, 47407, 107,
      0, 23, 113, 499, 59, 0, 2281, 17483, 43, 2267, 0, 89, 23, 1051, 863,
      0, 113, 727, 47, 0, 0, 102217, 43, 23, 1511, 0, 1777, 6353, 0, 43,
      0, 257, 1889, 59, 23, 0, 43, 431, 1192483, 166247, 0, 47, 4051, 43, 89,
      0, 1471, 0, 1051, 2113, 0, 347, 107, 5927, 127, 0, 23, 43, 113, 89923,
      0, 83, 59, 257, 43, 0, 89, 23, 67819, 8865737, 0, 43, 113, 0, 2441,
      0, 358023641, 89, 23, 5519, 0, 17359, 2281, 233, 2833, 0, 113, 47, 89, 23,
      0, 59, 43, 2113, 0, 0, 127, 689818601, 85009, 43, 0, 2281, 83, 223, 0,
      0, 43, 2459, 3089, 491, 0, 23, 233, 43, 113, 0, 264991, 127, 617, 7348417,
      0, 89, 23, 431, 1193, 0, 1453889, 43, 113, 439, 0, 4721, 89, 23, 43,
      0, 227, 1777, 127, 2281, 0, 43, 113, 83, 23, 0, 1358977, 0, 43, 59,
      0, 359, 3299, 1051, 89, 0, 47, 1327, 107, 127, 0, 3259, 43, 0, 30937,
      0, 23, 3257, 563, 43, 0, 15073, 590267, 182099, 1777, 0, 43, 23, 59, 47,
      0, 2113, 3409643, 43, 83, 0, 12569, 89, 23, 2579, 0, 257, 1187, 739, 0,
      0, 283, 43, 89, 23, 0, 127, 47, 37714759, 43, 0, 0, 59, 7727, 89,
      0, 43, 113, 21193, 223, 0, 12841, 108041, 43, 127221167, 0, 23, 127, 167, 347,
      0, 113, 5591, 233, 531343, 0, 89, 23, 177823, 593, 0, 59, 918139, 1913, 43,
      0, 0, 89, 23, 6311, 0, 43, 44971009, 47, 227, 0, 223, 431, 43, 23,
      0, 491, 233, 1051, 727, 0, 2833, 328513, 92041, 89, 0, 83, 43, 113, 2113,
      0, 47, 353, 1193, 43, 0, 23, 1423, 2791, 370193, 0, 43, 113, 191803, 419,
      0, 89, 23, 43, 15083, 0, 643, 9043, 1051, 47, 0, 113, 89, 23, 55339561,
      0, 647, 43, 1977737, 143947, 0, 127, 83, 89, 23, 0, 21688643, 4051, 2113, 263,
      0, 43, 47, 2441, 89, 0, 0, 1163, 43, 113, 0, 1511, 127, 1051, 2281,
      0, 23, 4787, 467, 119033, 0, 343649, 43, 113, 2089, 0, 89, 23, 123593, 43,
      0, 0, 13658257, 83, 617, 0, 43, 59, 23, 491, 0, 179, 2113, 43, 1777,
      0, 93382699, 223, 47, 23, 0, 113, 1091, 123143, 127, 0, 2791, 43, 233, 89,
      0, 4919, 9209, 1327, 43, 0, 59, 593, 257, 283, 0, 23, 0, 29017, 83,
      0, 1259, 7320667, 43, 113, 0, 89, 23, 643, 223, 0, 2113, 233, 491, 353,
      0, 2347, 43, 23, 47, 0, 127, 16935601, 297457, 43, 0, 11177, 6521, 89, 23,
      0, 43, 113, 107, 431, 0, 617, 479, 43, 89, 0, 233, 47, 1051, 2273,
      0, 113, 0, 1471, 59, 0, 23, 43, 2281, 0, 0, 16553, 257, 353, 43,
      0, 89, 23, 127, 38287, 0, 43, 394834663, 30839, 41539, 0, 229534931, 89, 23, 113,
      0, 0, 431, 59, 259121, 0, 83, 167, 89, 23, 0] : List ℕ)
    D.length = 1001 ∧ ∀ t ∈ D.zipIdx,
    let k := 12*t.2
    let N := 32*3^k
    let d := t.1
    k % 60 = 0 ∨ k ∈ ([
      48, 204, 1392, 1512, 1872, 1992, 2052, 2304, 2328,
      4152, 4224, 4824, 6528, 6636, 6864, 7176, 7428, 7548,
      8064, 8256, 8628, 8772, 9192, 10152, 10452, 10944, 11544,
      11628, 11892] : List ℕ) ∨
      1 < d ∧ d+1 < N ∧ (d ∣ N-1 ∨ d ∣ N+1) := by
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
theorem orbit_table : ∀ k ∈ ([
      48, 204, 1392, 1512, 1872, 1992, 2052, 2304, 2328,
      4152, 4224, 4824, 6528, 6636, 6864, 7176, 7428, 7548,
      8064, 8256, 8628, 8772, 9192, 10152, 10452, 10944, 11544,
      11628, 11892] : List ℕ),
    let N := 32*3^k
    let M := (N-1)*(N+1)
    (fun x : ℕ => x^3 % M)^[k] (3^16) ≠ N+2 := by
  decide +kernel

theorem check_tables {D exceptions : List ℕ}
    (table : D.length = 1001 ∧ ∀ t ∈ D.zipIdx,
      let k := 12*t.2
      let N := 32*3^k
      let d := t.1
      k % 60 = 0 ∨ k ∈ exceptions ∨
        1 < d ∧ d+1 < N ∧ (d ∣ N-1 ∨ d ∣ N+1))
    (extra : ∀ k ∈ exceptions,
      let N := 32*3^k
      let M := (N-1)*(N+1)
      (fun x : ℕ => x^3 % M)^[k] (3^16) ≠ N+2) : H1 := by
  intro k hbound hk h60 hp hq
  let i := k/12
  have he : 12*i = k := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk)
  have hi : i < (D.zipIdx).length := by rw [List.length_zipIdx, table.1]; omega
  have z := table.2 _ (List.getElem_mem hi)
  rw [List.getElem_zipIdx] at z
  simp only [zero_add, he] at z
  rcases z with h | h | ⟨a,b,c⟩
  · exact h60 h
  · exact extra k h (twin_orbits hk (by omega) rfl hp hq).1
  · rcases c with c | c
    · have := ((Nat.dvd_prime hp).mp c).resolve_left (by omega)
      omega
    · have := ((Nat.dvd_prime hq).mp c).resolve_left (by omega)
      omega

set_option maxRecDepth 60000 in
theorem finite_exclusion : H1 :=
  check_tables fast_table orbit_table

theorem main : H1 → H2 → OMA.R_oeis_a387197_R1.H2 := by
  intro small large k hk h60 hp hq
  rcases le_or_gt k 12000 with h | h
  · exact small k h hk h60 hp hq
  · obtain ⟨a,b⟩ := twin_orbits hk (by omega) rfl hp hq
    exact (large k h hk h60).elim (fun g => g a) (fun g => g b)

end OMA.R_oeis_a387197_R1_H2_R2

