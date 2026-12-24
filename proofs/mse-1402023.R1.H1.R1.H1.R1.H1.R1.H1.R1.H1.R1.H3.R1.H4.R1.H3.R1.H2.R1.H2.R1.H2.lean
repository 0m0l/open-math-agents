import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Fermat test: a number that fails `a ^ (M - 1) ≡ 1 (mod M)` for some `a` prime to it is not prime. -/
theorem fermat_refute (M a f : ℕ) (hM : 1 < M) (ha : a % M ≠ 0) (hf : M - 1 < 256 ^ f)
    (hne : powMod M f a (M - 1) ≠ 1) : ¬ M.Prime := by
  intro hp
  haveI := Fact.mk hp
  have h0 : (a : ZMod M) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  rw [zpow_one_iff M a _ hM, ← powMod_eq M f a _ hf] at h1
  exact hne h1

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2

-- Every prime `1280 ≤ t < 2203` has a known proper factor of `2 ^ t - 1` or (for `t = 1619, 1753`)
-- fails a Fermat test to base 3, so the hypothesis that `2 ^ t - 1` is prime fails.
open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro t ht hlt hto htp hqm _
  exfalso
  rcases (by omega : (1280 ≤ t ∧ t < 1430) ∨ (1430 ≤ t ∧ t < 1580) ∨ (1580 ≤ t ∧ t < 1730) ∨ (1730 ≤ t ∧ t < 1880) ∨ (1880 ≤ t ∧ t < 2030) ∨ (2030 ≤ t ∧ t < 2203)) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4824675346114250541198242904214396192319) (n := 2 ^ 1283 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 15856636079) (n := 2 ^ 1289 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 998943080897) (n := 2 ^ 1291 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 12097392013313) (n := 2 ^ 1297 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 161317830296866767945829203107381353) (n := 2 ^ 1301 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10444849) (n := 2 ^ 1303 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 101286184577) (n := 2 ^ 1307 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 712292734142687) (n := 2 ^ 1319 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 7927) (n := 2 ^ 1321 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2730967) (n := 2 ^ 1327 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8167) (n := 2 ^ 1361 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10937) (n := 2 ^ 1367 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1957392737) (n := 2 ^ 1373 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8287) (n := 2 ^ 1381 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 28875361) (n := 2 ^ 1399 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 264136919719) (n := 2 ^ 1409 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1699063) (n := 2 ^ 1423 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 19054580564725546974193126830978590503) (n := 2 ^ 1427 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1757766958557127850108708353) (n := 2 ^ 1429 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 20063) (n := 2 ^ 1433 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2879) (n := 2 ^ 1439 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 57881) (n := 2 ^ 1447 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2903) (n := 2 ^ 1451 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 8719) (n := 2 ^ 1453 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 14591) (n := 2 ^ 1459 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 652662073639) (n := 2 ^ 1471 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 71089) (n := 2 ^ 1481 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 910188101009715972185070554697411008108729) (n := 2 ^ 1483 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 24464753918382797416777) (n := 2 ^ 1487 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 71473) (n := 2 ^ 1489 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3788526319) (n := 2 ^ 1493 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2999) (n := 2 ^ 1499 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3023) (n := 2 ^ 1511 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2522089) (n := 2 ^ 1523 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 88799) (n := 2 ^ 1531 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 101839) (n := 2 ^ 1543 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 168920851817441) (n := 2 ^ 1549 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 14194270913) (n := 2 ^ 1553 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3119) (n := 2 ^ 1559 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 29257873823) (n := 2 ^ 1567 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 33788630721577) (n := 2 ^ 1571 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 132272831) (n := 2 ^ 1579 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3167) (n := 2 ^ 1583 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 46421116904392458242754417331076737) (n := 2 ^ 1597 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 158098751) (n := 2 ^ 1601 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 28927) (n := 2 ^ 1607 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2394193) (n := 2 ^ 1609 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 165545417) (n := 2 ^ 1613 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact fermat_refute (2 ^ 1619 - 1) 3 203 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 649412561933038085071) (n := 2 ^ 1621 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 25722871) (n := 2 ^ 1627 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 81679753) (n := 2 ^ 1637 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10788426156438350117334292343137689257142387557947087583) (n := 2 ^ 1657 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 16631) (n := 2 ^ 1663 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 13337) (n := 2 ^ 1667 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 112493750443412941745410571996247741731544451845539488817) (n := 2 ^ 1669 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10159) (n := 2 ^ 1693 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1235417) (n := 2 ^ 1697 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2714024454610151) (n := 2 ^ 1699 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 379399) (n := 2 ^ 1709 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 175543) (n := 2 ^ 1721 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 17231) (n := 2 ^ 1723 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 29042669704339553664002303) (n := 2 ^ 1733 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1002817) (n := 2 ^ 1741 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 16811052664235873) (n := 2 ^ 1747 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact fermat_refute (2 ^ 1753 - 1) 3 220 (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 5295124011028151) (n := 2 ^ 1759 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 10663) (n := 2 ^ 1777 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 107022793) (n := 2 ^ 1783 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 838124596866091911697) (n := 2 ^ 1787 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 39359) (n := 2 ^ 1789 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 28817) (n := 2 ^ 1801 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3623) (n := 2 ^ 1811 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 120319) (n := 2 ^ 1823 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 202081830521) (n := 2 ^ 1831 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 33247) (n := 2 ^ 1847 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1023551) (n := 2 ^ 1861 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 597702354293770769) (n := 2 ^ 1867 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 14969) (n := 2 ^ 1871 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 229751533588720817346889) (n := 2 ^ 1873 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 15017) (n := 2 ^ 1877 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 605039) (n := 2 ^ 1879 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 62178021761) (n := 2 ^ 1889 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 12147391) (n := 2 ^ 1901 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1685696416143478298579153) (n := 2 ^ 1907 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 6301423) (n := 2 ^ 1913 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3863) (n := 2 ^ 1931 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 645881023) (n := 2 ^ 1933 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4936745974543) (n := 2 ^ 1949 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 16866820319) (n := 2 ^ 1951 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 122327) (n := 2 ^ 1973 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 32392273) (n := 2 ^ 1979 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 67559) (n := 2 ^ 1987 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 11959) (n := 2 ^ 1993 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 395407) (n := 2 ^ 1997 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 1807097) (n := 2 ^ 1999 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4007) (n := 2 ^ 2003 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2171881) (n := 2 ^ 2011 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 9338711) (n := 2 ^ 2017 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 5405684681) (n := 2 ^ 2027 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2174887297707195387137) (n := 2 ^ 2029 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · clear ht hlt
    interval_cases t <;>
      first
      | (revert hto; decide)
      | (revert htp; norm_num; done)
      | skip
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4079) (n := 2 ^ 2039 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3994132379033469883845814767575996546561) (n := 2 ^ 2053 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 4127) (n := 2 ^ 2063 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 326903) (n := 2 ^ 2069 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 266369) (n := 2 ^ 2081 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 7269671) (n := 2 ^ 2083 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 561653441) (n := 2 ^ 2087 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 16673027617) (n := 2 ^ 2089 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 22858111) (n := 2 ^ 2099 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 341983) (n := 2 ^ 2111 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 2231329) (n := 2 ^ 2113 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 91216137441620511446965843907479) (n := 2 ^ 2129 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 3273217) (n := 2 ^ 2131 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 434527865148151913428610180914321766584011558417928142522774921) (n := 2 ^ 2137 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 389663) (n := 2 ^ 2141 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 19076561690287) (n := 2 ^ 2143 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 66074717928721) (n := 2 ^ 2153 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 117194366114889271070074059667667222873) (n := 2 ^ 2161 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
    · exact (Nat.not_prime_of_dvd_of_lt (m := 248407) (n := 2 ^ 2179 - 1)
        (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
