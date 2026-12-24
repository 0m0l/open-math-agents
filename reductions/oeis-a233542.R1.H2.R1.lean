import OMAReductions.R_oeis_a233542_R1
import Mathlib

/-
  Every n with 1005 < n ≤ 1155 satisfies the leftover claim H2 of oeis-a233542.R1, by explicit witnesses.
  The leftover is every n > 1155.
-/


namespace OMA.R_oeis_a233542_R1_H2_R1

private theorem exists_1006 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1006 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 981, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 981 = 648 := (by have e : (981:ℕ) = 9 * (109) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (109:ℕ) = 109^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1007 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1007 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 991, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 991 = 990 := (by rw [show (991:ℕ) = 991^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1008 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1008 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11^2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 887 = 886 := (by rw [show (887:ℕ) = 887^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1009 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1009 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1000, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1000 = 400 := (by have e : (1000:ℕ) = 8 * (125) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (125:ℕ) = 5^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1010 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1010 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 994, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 994 = 420 := (by have e : (994:ℕ) = 2 * (7 * (71)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (71:ℕ) = 71^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1011 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1011 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1007, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1007 = 936 := (by have e : (1007:ℕ) = 19 * (53) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (19:ℕ) = 19^1 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1012 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1012 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨7, 963, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7^2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 963 = 636 := (by have e : (963:ℕ) = 9 * (107) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (107:ℕ) = 107^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1013 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1013 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1012, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1012 = 440 := (by have e : (1012:ℕ) = 4 * (11 * (23)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1014 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1014 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1005, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1005 = 528 := (by have e : (1005:ℕ) = 3 * (5 * (67)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1015 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1015 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1014, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1014 = 312 := (by have e : (1014:ℕ) = 2 * (3 * (169)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1016 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1016 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨14, 820, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14^2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 820 = 320 := (by have e : (820:ℕ) = 4 * (5 * (41)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1017 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1017 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1016, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1016 = 504 := (by have e : (1016:ℕ) = 8 * (127) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (127:ℕ) = 127^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1018 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1018 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1009, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1009 = 1008 := (by rw [show (1009:ℕ) = 1009^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1019 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1019 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1010, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1010 = 400 := (by have e : (1010:ℕ) = 2 * (5 * (101)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1020 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1020 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨7, 971, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7^2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 971 = 970 := (by rw [show (971:ℕ) = 971^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1021 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1021 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨11, 900, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11^2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 900 = 240 := (by have e : (900:ℕ) = 4 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1022 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1022 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1021, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1021 = 1020 := (by rw [show (1021:ℕ) = 1021^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1023 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1023 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1022, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1022 = 432 := (by have e : (1022:ℕ) = 2 * (7 * (73)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1024 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1024 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1023, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1023 = 600 := (by have e : (1023:ℕ) = 3 * (11 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1025 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1025 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1021, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1021 = 1020 := (by rw [show (1021:ℕ) = 1021^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1026 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1026 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1022, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1022 = 432 := (by have e : (1022:ℕ) = 2 * (7 * (73)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1027 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1027 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨9, 946, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9^2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 946 = 420 := (by have e : (946:ℕ) = 2 * (11 * (43)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1028 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1028 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨8, 964, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8^2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 964 = 480 := (by have e : (964:ℕ) = 4 * (241) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (241:ℕ) = 241^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1029 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1029 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨6, 993, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6^2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 993 = 660 := (by have e : (993:ℕ) = 3 * (331) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (331:ℕ) = 331^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1030 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1030 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1029, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1029 = 588 := (by have e : (1029:ℕ) = 3 * (343) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (343:ℕ) = 7^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1031 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1031 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1027, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1027 = 936 := (by have e : (1027:ℕ) = 13 * (79) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (79:ℕ) = 79^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1032 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1032 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1007, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1007 = 936 := (by have e : (1007:ℕ) = 19 * (53) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (19:ℕ) = 19^1 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1033 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1033 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨10, 933, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10^2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 933 = 620 := (by have e : (933:ℕ) = 3 * (311) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (311:ℕ) = 311^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1034 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1034 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1033, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1033 = 1032 := (by rw [show (1033:ℕ) = 1033^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1035 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1035 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨8, 971, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8^2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 971 = 970 := (by rw [show (971:ℕ) = 971^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1036 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1036 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨6, 1000, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6^2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1000 = 400 := (by have e : (1000:ℕ) = 8 * (125) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (125:ℕ) = 5^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1037 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1037 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1036, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1036 = 432 := (by have e : (1036:ℕ) = 4 * (7 * (37)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1038 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1038 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1034, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1034 = 460 := (by have e : (1034:ℕ) = 2 * (11 * (47)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (47:ℕ) = 47^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1039 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1039 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1030, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1030 = 408 := (by have e : (1030:ℕ) = 2 * (5 * (103)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (103:ℕ) = 103^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1040 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1040 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1036, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1036 = 432 := (by have e : (1036:ℕ) = 4 * (7 * (37)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1041 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1041 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1040, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1040 = 384 := (by have e : (1040:ℕ) = 16 * (5 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1042 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1042 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1041, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1041 = 692 := (by have e : (1041:ℕ) = 3 * (347) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (347:ℕ) = 347^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1043 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1043 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1027, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1027 = 936 := (by have e : (1027:ℕ) = 13 * (79) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (79:ℕ) = 79^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1044 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1044 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1043, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1043 = 888 := (by have e : (1043:ℕ) = 7 * (149) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (149:ℕ) = 149^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1045 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1045 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1036, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1036 = 432 := (by have e : (1036:ℕ) = 4 * (7 * (37)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1046 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1046 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1045, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1045 = 720 := (by have e : (1045:ℕ) = 5 * (11 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1047 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1047 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1046, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1046 = 522 := (by have e : (1046:ℕ) = 2 * (523) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (523:ℕ) = 523^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1048 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1048 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1032, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1032 = 336 := (by have e : (1032:ℕ) = 8 * (3 * (43)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1049 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1049 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1045, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1045 = 720 := (by have e : (1045:ℕ) = 5 * (11 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1050 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1050 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨11, 929, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11^2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 929 = 928 := (by rw [show (929:ℕ) = 929^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1051 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1051 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1050, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1050 = 240 := (by have e : (1050:ℕ) = 2 * (3 * (25 * (7))) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1052 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1052 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1051, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1051 = 1050 := (by rw [show (1051:ℕ) = 1051^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1053 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1053 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1052, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1052 = 524 := (by have e : (1052:ℕ) = 4 * (263) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (263:ℕ) = 263^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1054 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1054 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1053, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1053 = 648 := (by have e : (1053:ℕ) = 81 * (13) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1055 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1055 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1054, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1054 = 480 := (by have e : (1054:ℕ) = 2 * (17 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (17:ℕ) = 17^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1056 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1056 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1055, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1055 = 840 := (by have e : (1055:ℕ) = 5 * (211) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (211:ℕ) = 211^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1057 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1057 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1048, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1048 = 520 := (by have e : (1048:ℕ) = 8 * (131) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (131:ℕ) = 131^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1058 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1058 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1049 = 1048 := (by rw [show (1049:ℕ) = 1049^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1059 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1059 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1050, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1050 = 240 := (by have e : (1050:ℕ) = 2 * (3 * (25 * (7))) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1060 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1060 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1051, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1051 = 1050 := (by rw [show (1051:ℕ) = 1051^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1061 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1061 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨9, 980, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9^2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 980 = 336 := (by have e : (980:ℕ) = 4 * (5 * (49)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1062 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1062 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨11, 941, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11^2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 941 = 940 := (by rw [show (941:ℕ) = 941^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1063 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1063 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1062, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1062 = 348 := (by have e : (1062:ℕ) = 2 * (9 * (59)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1064 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1064 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1063, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1063 = 1062 := (by rw [show (1063:ℕ) = 1063^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1065 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1065 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1064, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1064 = 432 := (by have e : (1064:ℕ) = 8 * (7 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1066 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1066 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1057, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1057 = 900 := (by have e : (1057:ℕ) = 7 * (151) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (151:ℕ) = 151^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1067 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1067 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1066, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1066 = 480 := (by have e : (1066:ℕ) = 2 * (13 * (41)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (13:ℕ) = 13^1 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1068 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1068 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1064, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1064 = 432 := (by have e : (1064:ℕ) = 8 * (7 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1069 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1069 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1044, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1044 = 336 := (by have e : (1044:ℕ) = 4 * (9 * (29)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1070 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1070 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1061 = 1060 := (by rw [show (1061:ℕ) = 1061^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1071 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1071 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1062, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1062 = 348 := (by have e : (1062:ℕ) = 2 * (9 * (59)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1072 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1072 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨10, 972, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10^2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 972 = 324 := (by have e : (972:ℕ) = 4 * (243) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (243:ℕ) = 3^5 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1073 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1073 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1064, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1064 = 432 := (by have e : (1064:ℕ) = 8 * (7 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1074 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1074 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1065, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1065 = 560 := (by have e : (1065:ℕ) = 3 * (5 * (71)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (71:ℕ) = 71^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1075 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1075 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1071, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1071 = 576 := (by have e : (1071:ℕ) = 9 * (7 * (17)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1076 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1076 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1075, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1075 = 840 := (by have e : (1075:ℕ) = 25 * (43) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1077 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1077 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1068, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1068 = 352 := (by have e : (1068:ℕ) = 4 * (3 * (89)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (89:ℕ) = 89^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1078 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1078 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1053, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1053 = 648 := (by have e : (1053:ℕ) = 81 * (13) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1079 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1079 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1078, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1078 = 420 := (by have e : (1078:ℕ) = 2 * (49 * (11)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (49:ℕ) = 7^2 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1080 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1080 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1079, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1079 = 984 := (by have e : (1079:ℕ) = 13 * (83) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (83:ℕ) = 83^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1081 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1081 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1072, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1072 = 528 := (by have e : (1072:ℕ) = 16 * (67) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1082 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1082 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1078, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1078 = 420 := (by have e : (1078:ℕ) = 2 * (49 * (11)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (49:ℕ) = 7^2 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1083 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1083 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨7, 1034, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7^2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1034 = 460 := (by have e : (1034:ℕ) = 2 * (11 * (47)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (47:ℕ) = 47^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1084 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1084 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1083, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1083 = 684 := (by have e : (1083:ℕ) = 3 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1085 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1085 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1069, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1069 = 1068 := (by rw [show (1069:ℕ) = 1069^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1086 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1086 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1085, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1085 = 720 := (by have e : (1085:ℕ) = 5 * (7 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1087 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1087 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1086, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1086 = 360 := (by have e : (1086:ℕ) = 2 * (3 * (181)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (181:ℕ) = 181^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1088 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1088 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1079, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1079 = 984 := (by have e : (1079:ℕ) = 13 * (83) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (83:ℕ) = 83^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1089 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1089 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1085, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1085 = 720 := (by have e : (1085:ℕ) = 5 * (7 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1090 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1090 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1089, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1089 = 660 := (by have e : (1089:ℕ) = 9 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1091 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1091 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1090, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1090 = 432 := (by have e : (1090:ℕ) = 2 * (5 * (109)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (109:ℕ) = 109^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1092 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1092 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨11, 971, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11^2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 971 = 970 := (by rw [show (971:ℕ) = 971^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1093 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1093 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1089, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1089 = 660 := (by have e : (1089:ℕ) = 9 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1094 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1094 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1093, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1093 = 1092 := (by rw [show (1093:ℕ) = 1093^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1095 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1095 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1091, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1091 = 1090 := (by rw [show (1091:ℕ) = 1091^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1096 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1096 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1071, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1071 = 576 := (by have e : (1071:ℕ) = 9 * (7 * (17)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1097 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1097 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1072, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1072 = 528 := (by have e : (1072:ℕ) = 16 * (67) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1098 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1098 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1094, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1094 = 546 := (by have e : (1094:ℕ) = 2 * (547) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (547:ℕ) = 547^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1099 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1099 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1098, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1098 = 360 := (by have e : (1098:ℕ) = 2 * (9 * (61)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (61:ℕ) = 61^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1100 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1100 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1096, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1096 = 544 := (by have e : (1096:ℕ) = 8 * (137) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (137:ℕ) = 137^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1101 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1101 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨6, 1065, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6^2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1065 = 560 := (by have e : (1065:ℕ) = 3 * (5 * (71)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (71:ℕ) = 71^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1102 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1102 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1098, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1098 = 360 := (by have e : (1098:ℕ) = 2 * (9 * (61)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (61:ℕ) = 61^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1103 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1103 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1102, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1102 = 504 := (by have e : (1102:ℕ) = 2 * (19 * (29)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (19:ℕ) = 19^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1104 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1104 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨7, 1055, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7^2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1055 = 840 := (by have e : (1055:ℕ) = 5 * (211) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (211:ℕ) = 211^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1105 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1105 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1089, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1089 = 660 := (by have e : (1089:ℕ) = 9 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1106 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1106 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨6, 1070, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6^2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1070 = 424 := (by have e : (1070:ℕ) = 2 * (5 * (107)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (107:ℕ) = 107^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1107 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1107 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1106, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1106 = 468 := (by have e : (1106:ℕ) = 2 * (7 * (79)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (79:ℕ) = 79^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1108 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1108 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1107, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1107 = 720 := (by have e : (1107:ℕ) = 27 * (41) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (27:ℕ) = 3^3 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1109 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1109 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1100, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1100 = 400 := (by have e : (1100:ℕ) = 4 * (25 * (11)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1110 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1110 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1101, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1101 = 732 := (by have e : (1101:ℕ) = 3 * (367) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (367:ℕ) = 367^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1111 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1111 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1107, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1107 = 720 := (by have e : (1107:ℕ) = 27 * (41) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (27:ℕ) = 3^3 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1112 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1112 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1108, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1108 = 552 := (by have e : (1108:ℕ) = 4 * (277) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (277:ℕ) = 277^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1113 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1113 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1104, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1104 = 352 := (by have e : (1104:ℕ) = 16 * (3 * (23)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1114 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1114 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1098, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1098 = 360 := (by have e : (1098:ℕ) = 2 * (9 * (61)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (61:ℕ) = 61^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1115 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1115 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1111, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1111 = 1000 := (by have e : (1111:ℕ) = 11 * (101) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1116 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1116 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1115, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1115 = 888 := (by have e : (1115:ℕ) = 5 * (223) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (223:ℕ) = 223^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1117 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1117 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1116, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1116 = 360 := (by have e : (1116:ℕ) = 4 * (9 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1118 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1118 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1093, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1093 = 1092 := (by rw [show (1093:ℕ) = 1093^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1119 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1119 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1118, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1118 = 504 := (by have e : (1118:ℕ) = 2 * (13 * (43)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (13:ℕ) = 13^1 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1120 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1120 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1119, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1119 = 744 := (by have e : (1119:ℕ) = 3 * (373) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (373:ℕ) = 373^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1121 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1121 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1120, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1120 = 384 := (by have e : (1120:ℕ) = 32 * (5 * (7)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (32:ℕ) = 2^5 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1122 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1122 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨12, 978, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12^2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 978 = 324 := (by have e : (978:ℕ) = 2 * (3 * (163)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (163:ℕ) = 163^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1123 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1123 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1119, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1119 = 744 := (by have e : (1119:ℕ) = 3 * (373) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (373:ℕ) = 373^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1124 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1124 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1099, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1099 = 936 := (by have e : (1099:ℕ) = 7 * (157) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (157:ℕ) = 157^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1125 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1125 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1121, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1121 = 1044 := (by have e : (1121:ℕ) = 19 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (19:ℕ) = 19^1 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1126 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1126 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1125, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1125 = 600 := (by have e : (1125:ℕ) = 9 * (125) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (125:ℕ) = 5^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1127 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1127 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1123, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1123 = 1122 := (by rw [show (1123:ℕ) = 1123^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1128 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1128 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1119, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1119 = 744 := (by have e : (1119:ℕ) = 3 * (373) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (373:ℕ) = 373^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1129 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1129 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1128, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1128 = 368 := (by have e : (1128:ℕ) = 8 * (3 * (47)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (47:ℕ) = 47^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1130 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1130 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1126, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1126 = 562 := (by have e : (1126:ℕ) = 2 * (563) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (563:ℕ) = 563^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1131 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1131 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1127, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1127 = 924 := (by have e : (1127:ℕ) = 49 * (23) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (49:ℕ) = 7^2 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1132 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1132 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1116, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1116 = 360 := (by have e : (1116:ℕ) = 4 * (9 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1133 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1133 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1132, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1132 = 564 := (by have e : (1132:ℕ) = 4 * (283) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (283:ℕ) = 283^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1134 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1134 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1133, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1133 = 1020 := (by have e : (1133:ℕ) = 11 * (103) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (103:ℕ) = 103^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1135 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1135 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1126, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1126 = 562 := (by have e : (1126:ℕ) = 2 * (563) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (563:ℕ) = 563^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1136 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1136 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨6, 1100, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6^2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1100 = 400 := (by have e : (1100:ℕ) = 4 * (25 * (11)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1137 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1137 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1133, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1133 = 1020 := (by have e : (1133:ℕ) = 11 * (103) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (103:ℕ) = 103^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1138 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1138 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1134, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1134 = 324 := (by have e : (1134:ℕ) = 2 * (81 * (7)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (81:ℕ) = 3^4 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1139 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1139 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨3, 1130, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3^2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1130 = 448 := (by have e : (1130:ℕ) = 2 * (5 * (113)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (113:ℕ) = 113^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1140 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1140 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨7, 1091, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7^2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1091 = 1090 := (by rw [show (1091:ℕ) = 1091^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1141 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1141 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨2, 1137, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2^2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1137 = 756 := (by have e : (1137:ℕ) = 3 * (379) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (379:ℕ) = 379^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1142 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1142 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1141, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1141 = 972 := (by have e : (1141:ℕ) = 7 * (163) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (163:ℕ) = 163^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1143 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1143 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1142, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1142 = 570 := (by have e : (1142:ℕ) = 2 * (571) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (571:ℕ) = 571^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1144 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1144 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨5, 1119, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5^2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1119 = 744 := (by have e : (1119:ℕ) = 3 * (373) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (373:ℕ) = 373^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1145 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1145 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1144, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1144 = 480 := (by have e : (1144:ℕ) = 8 * (11 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1146 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1146 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1145, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1145 = 912 := (by have e : (1145:ℕ) = 5 * (229) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (229:ℕ) = 229^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1147 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1147 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1146, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1146 = 380 := (by have e : (1146:ℕ) = 2 * (3 * (191)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (191:ℕ) = 191^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1148 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1148 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨9, 1067, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9^2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1067 = 960 := (by have e : (1067:ℕ) = 11 * (97) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (97:ℕ) = 97^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1149 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1149 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1148, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1148 = 480 := (by have e : (1148:ℕ) = 4 * (7 * (41)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1150 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1150 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1134, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1134 = 324 := (by have e : (1134:ℕ) = 2 * (81 * (7)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (81:ℕ) = 3^4 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1151 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1151 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1150, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1150 = 440 := (by have e : (1150:ℕ) = 2 * (25 * (23)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1152 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1152 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨10, 1052, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10^2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1052 = 524 := (by have e : (1052:ℕ) = 4 * (263) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (263:ℕ) = 263^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1153 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1153 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1152, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1152 = 384 := (by have e : (1152:ℕ) = 128 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (128:ℕ) = 2^7 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1154 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1154 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨1, 1153, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (1 ^ 2) = 1 := (by rw [show (1^2:ℕ) = 1 by norm_num]; exact (by norm_num))
    have h2 : Nat.totient 1153 = 1152 := (by rw [show (1153:ℕ) = 1153^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_1155 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 1155 = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime :=
  ⟨4, 1139, by norm_num, by norm_num, by norm_num, by
    have h1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4^2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have h2 : Nat.totient 1139 = 1056 := (by have e : (1139:ℕ) = 17 * (67) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [h1, h2]; norm_num⟩
private theorem exists_block_1006_1025 (n : ℕ) (hlo : 1006 ≤ n) (hhi : n ≤ 1025) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem exists_block_1026_1045 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1045) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
private theorem exists_block_1046_1065 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1065) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
private theorem exists_block_1066_1085 (n : ℕ) (hlo : 1066 ≤ n) (hhi : n ≤ 1085) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
private theorem exists_block_1086_1105 (n : ℕ) (hlo : 1086 ≤ n) (hhi : n ≤ 1105) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
private theorem exists_block_1106_1125 (n : ℕ) (hlo : 1106 ≤ n) (hhi : n ≤ 1125) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem exists_block_1126_1145 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1145) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
private theorem exists_block_1146_1155 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1155) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  interval_cases n
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155

private theorem exists_of_range (n : ℕ) (hn : 1005 < n) (hN : n ≤ 1155) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact exists_block_1006_1025 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact exists_block_1026_1045 n h1026 (Nat.lt_succ_iff.mp h1046)
  rcases Nat.lt_or_ge n 1066 with h1066 | h1066
  · exact exists_block_1046_1065 n h1046 (Nat.lt_succ_iff.mp h1066)
  rcases Nat.lt_or_ge n 1086 with h1086 | h1086
  · exact exists_block_1066_1085 n h1066 (Nat.lt_succ_iff.mp h1086)
  rcases Nat.lt_or_ge n 1106 with h1106 | h1106
  · exact exists_block_1086_1105 n h1086 (Nat.lt_succ_iff.mp h1106)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact exists_block_1106_1125 n h1106 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact exists_block_1126_1145 n h1126 (Nat.lt_succ_iff.mp h1146)
  exact exists_block_1146_1155 n h1146 hN

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → 1005 < n → n ≤ 1155 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 1155 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime

theorem H1_holds : H1 := by
  intro n hh0 hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a233542_R1.H2 := by
  intro h1 h2 n hh0 hn
  rcases Nat.lt_or_ge 1155 n with h | h
  · exact h2 n hh0 h
  · exact h1 n hh0 hn h

end OMA.R_oeis_a233542_R1_H2_R1
