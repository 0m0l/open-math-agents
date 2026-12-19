import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1
-- Credit: `two_pow_add_one_dvd` is @lettucrisp's lemma (reduction Erdos1052...R1.H1.R1.H1.R1.H1.R1.H1.R2), reused
-- from the parent reduction; `exists_prime_mod3` and `prod_eq_two_mul` come from the ancestors R1.H2.R1 and R1.

/-!
# More odd primes that cannot divide `a = v₂(n)`

For an odd prime `r` and `e = 2r` (or `e = 6r` when `3 ∣ a`), `e ∣ a` with `a / e` odd gives `2 ^ e + 1 ∣ 2 ^ a + 1 ∣ n`.
For each `r` in the list below a prime `q > 53` with `q ∣ 2 ^ e + 1` is given whose class (`q % 3 ≠ 1` or `q % 5 = 4`)
is forbidden for a prime factor of `n` by a hypothesis of the step, so `r ∤ a`. The witnesses were found by searching
`q ≡ 1 (mod 4r)` below `5 · 10^7`; the list covers every prime `r < 2000` with `r ≡ 1, 3 (mod 8)` outside the step's list
for which such a `q` was found. The smallest prime left over is 83; H1 and H2 split on whether it divides `a`.
Every hypothesis of the step is kept.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1

/-- A forbidden prime factor `q` of `2 ^ e + 1`, with `e ∣ a` and `a / e` odd, is impossible. -/
theorem wit {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (e q : ℕ) (he0 : 0 < e) (hea : e ∣ padicValNat 2 n) (hodd : padicValNat 2 n / e % 2 = 1)
    (hq : q.Prime) (hq53 : 53 < q) (hqe : (2 ^ e + 1) % q = 0) (hbad : q % 3 ≠ 1 ∨ q % 5 = 4) : False := by
  obtain ⟨k, hk⟩ := hea
  have hkk : padicValNat 2 n / e = k := by rw [hk]; exact Nat.mul_div_cancel_left k he0
  have hko : Odd k := Nat.odd_iff.mpr (by omega)
  have hA : 2 ^ e + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ e) 1 hko
    rwa [one_pow, ← pow_mul, ← hk] at hs
  have ha0 : 0 < padicValNat 2 n := by rw [hk]; exact Nat.mul_pos he0 hko.pos
  have hqn : q ∣ n := (Nat.dvd_of_mod_eq_zero hqe).trans (hA.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1.two_pow_add_one_dvd h ha0))
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩
  have := hres q hmem (by omega) (by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- None of the listed primes divides `a`. -/
theorem wlist {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha4 : padicValNat 2 n % 4 = 2)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4)
    (h3 : 3 ∣ padicValNat 2 n) : ∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n := by
  intro d hd hda
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wit h hres 66 312709 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 786 14149 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 822 17026909 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1698 3830689 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 802 3209 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 818 1637 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 838 53633 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 866 1733 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 898 3593 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 934 13453337 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 982 3929 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 998 1997 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1042 16673 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1046 8369 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1126 51797 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1138 257189 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3426 43160749 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1154 2309 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3558 56929 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3606 11171389 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1234 86381 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1238 2477 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1318 5273 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1346 2693 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 4098 967129 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1382 11057 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1478 2957 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1522 82189 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 4614 32307229 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1574 14121929 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1618 6473 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1622 5336381 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1654 36389 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1718 18970157 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1762 292493 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1766 3533 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1858 7433 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1874 802073 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1894 189401 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 1942 19421 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2018 12109 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 6114 73369 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2066 4133 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2098 4640777 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2102 92489 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2194 114089 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2246 4493 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2258 4517 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2326 37217 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 7026 477769 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2374 9497 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2402 2786321 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2434 321289 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2498 529577 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2518 28277141 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2578 10313 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2594 5189 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2614 109789 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 7926 63409 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2722 157877 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2818 11273 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2854 713501 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2902 133493 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 8754 17509 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2962 3424073 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 2978 59561 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 8994 17989 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3142 691241 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3158 6317 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3202 12809 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3218 19309 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3238 12953 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3254 45557 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3314 26513 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3334 38180969 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3394 13577 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3398 20389 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3442 96377 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3494 27953 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3506 7013 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3554 7109 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3574 1329529 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 10806 518689 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3622 14489 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3734 44809 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3778 30979601 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 11442 31168009 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3862 8550469 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3974 7949 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact wit h hres 3986 1299437 (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

-- the step with no listed prime dividing `a`, and 83 ∣ a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

-- the step with no listed prime dividing `a`, and 83 ∤ a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → ¬ 8191 ∣ n →
    padicValNat 2 n % 16 = 2 →
    (∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n → l = 2 ∨ l % 8 = 1 ∨ l % 8 = 3) →
    (∀ d ∈ ([11, 131, 137, 283, 401, 409, 419, 433, 449, 467, 491, 499, 521, 523, 563, 569, 571, 577, 593, 601, 617, 619, 659, 673, 683, 691, 739, 761, 769, 787, 809, 811, 827, 859, 881, 883, 929, 937, 947, 971, 1009, 1019, 1033, 1049, 1051, 1097, 1123, 1129, 1163, 1171, 1187, 1201, 1217, 1249, 1259, 1289, 1297, 1307, 1321, 1361, 1409, 1427, 1451, 1459, 1481, 1489, 1499, 1571, 1579, 1601, 1609, 1619, 1627, 1657, 1667, 1697, 1699, 1721, 1747, 1753, 1777, 1787, 1801, 1811, 1867, 1889, 1907, 1931, 1987, 1993] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 83 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 x6 x7 => ?_⟩
  have hw := wlist hn ha4 hres x1
  by_cases hs : 83 ∣ padicValNat 2 n
  · exact le_trans (h1 n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 x6 x7 hw hs) (le_max_left _ _)
  · exact le_trans (h2 n hn hS he h20 h28 ha4 h3 h5 hres hlist x1 x2 x3 x4 x5 x6 x7 hw hs) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H2_R1_H1_R1
