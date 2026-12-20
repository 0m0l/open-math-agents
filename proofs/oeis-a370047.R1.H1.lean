import OMAReductions.R_oeis_a370047_R1
import Mathlib

-- Proof of oeis-a370047.R1.H1: every m with 1 ≤ m ≤ 20 occurs in A370047.
-- Credit: @bigdegenenergy
-- Method: the greedy rule is replayed for 307 steps by a Boolean checker that the kernel
-- evaluates. The sum of prime factors `sopfr` is read from a table. The table is certified by
-- trial division: the factor list has the right product and all factors are prime, so it is
-- a permutation of `Nat.primeFactorsList` (`Nat.primeFactorsList_unique`).

open OMA.S_oeis_a370047

namespace OMA.P_oeis_a370047_R1_H1

/-- Trial division with a fuel argument: the prime factors of `n`, divisors from `d` upward. -/
private def fl : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, n, d =>
    if n ≤ 1 then [] else if n % d = 0 then d :: fl f (n / d) d else fl f n (d + 1)

private def pf (n : ℕ) : List ℕ := fl (n + 12) n 2

private def sp (j : ℕ) : ℕ := (pf j).sum

private def isP (p : ℕ) : Bool := decide (2 ≤ p ∧ ∀ m < p, 2 ≤ m → p % m ≠ 0)

private theorem isP_prime {p : ℕ} (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [decide_eq_true_eq] at h
  exact Nat.prime_def_lt'.2
    ⟨h.1, fun m h2 hlt hd => h.2 m hlt h2 (Nat.mod_eq_zero_of_dvd hd)⟩

/-- The primes below 1000. -/
private def PL : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
    631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
    751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
    877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private theorem PL_isP : PL.all isP = true := by decide +kernel

private theorem PL_prime {p : ℕ} (hp : PL.contains p = true) : Nat.Prime p := by
  have h := List.all_eq_true.1 PL_isP p (List.contains_iff_mem.1 hp)
  exact isP_prime h

private def cert (j : ℕ) : Bool :=
  decide ((pf j).prod = j) && (pf j).all (fun p => PL.contains p)

private theorem cert_all : ∀ j < 1000, 0 < j → cert j = true := by decide +kernel

private theorem sp_eq {j : ℕ} (hj : j < 1000) : sp j = sopfr j := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    unfold sopfr
    rw [Nat.primeFactorsList_zero]
    first | rfl | decide
  · have hc := cert_all j hj h0
    unfold cert at hc
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    have hperm := Nat.primeFactorsList_unique hc.1 (fun p hp => PL_prime (hc.2 p hp))
    unfold sp sopfr
    exact hperm.sum_eq

/-- The table of `sp j` for `j < 1000`. -/
private def SPT : List ℕ :=
  [
    0, 0, 2, 3, 4, 5, 5, 7, 6, 6, 7, 11, 7, 13, 9, 8, 8, 17, 8, 19, 9, 10, 13, 23, 9, 10, 15,
    9, 11, 29, 10, 31, 10, 14, 19, 12, 10, 37, 21, 16, 11, 41, 12, 43, 15, 11, 25, 47, 11, 14,
    12, 20, 17, 53, 11, 16, 13, 22, 31, 59, 12, 61, 33, 13, 12, 18, 16, 67, 21, 26, 14, 71, 12,
    73, 39, 13, 23, 18, 18, 79, 13, 12, 43, 83, 14, 22, 45, 32, 17, 89, 13, 20, 27, 34, 49, 24,
    13, 97, 16, 17, 14, 101, 22, 103, 19, 15, 55, 107, 13, 109, 18, 40, 15, 113, 24, 28, 33,
    19, 61, 24, 14, 22, 63, 44, 35, 15, 15, 127, 14, 46, 20, 131, 18, 26, 69, 14, 23, 137, 28,
    139, 16, 50, 73, 24, 14, 34, 75, 17, 41, 149, 15, 151, 25, 23, 20, 36, 20, 157, 81, 56, 15,
    30, 14, 163, 45, 19, 85, 167, 16, 26, 24, 25, 47, 173, 34, 17, 19, 62, 91, 179, 15, 181,
    22, 64, 29, 42, 36, 28, 51, 16, 26, 191, 15, 193, 99, 21, 18, 197, 19, 199, 16, 70, 103,
    36, 24, 46, 105, 29, 21, 30, 17, 211, 57, 74, 109, 48, 15, 38, 111, 76, 20, 30, 42, 223,
    17, 16, 115, 227, 26, 229, 30, 21, 35, 233, 21, 52, 63, 82, 26, 239, 16, 241, 24, 15, 65,
    19, 46, 32, 37, 86, 17, 251, 17, 34, 129, 25, 16, 257, 48, 44, 22, 35, 133, 263, 20, 58,
    28, 92, 71, 269, 16, 271, 25, 23, 139, 21, 30, 277, 141, 37, 18, 281, 52, 283, 75, 27, 26,
    48, 16, 34, 36, 100, 77, 293, 19, 64, 43, 20, 151, 36, 17, 50, 153, 104, 27, 66, 25, 307,
    22, 106, 38, 311, 22, 313, 159, 18, 83, 317, 58, 40, 17, 110, 32, 36, 16, 23, 165, 112, 47,
    54, 21, 331, 87, 43, 169, 72, 18, 337, 28, 116, 26, 42, 27, 21, 49, 31, 175, 347, 36, 349,
    19, 22, 21, 353, 64, 76, 93, 27, 181, 359, 17, 38, 183, 25, 24, 78, 66, 367, 31, 47, 44,
    60, 38, 373, 30, 18, 53, 42, 18, 379, 28, 130, 193, 383, 17, 23, 195, 49, 101, 389, 23, 40,
    20, 134, 199, 84, 21, 397, 201, 29, 18, 401, 72, 44, 105, 17, 38, 48, 26, 409, 48, 140,
    107, 66, 31, 88, 23, 142, 32, 419, 19, 421, 213, 53, 59, 27, 76, 68, 111, 27, 50, 431, 17,
    433, 40, 37, 113, 42, 78, 439, 22, 20, 32, 443, 44, 94, 225, 152, 19, 449, 18, 52, 117,
    154, 229, 25, 28, 457, 231, 26, 32, 461, 23, 463, 37, 39, 235, 467, 23, 74, 54, 160, 65,
    54, 84, 29, 28, 59, 241, 479, 18, 50, 243, 33, 26, 102, 17, 487, 67, 166, 21, 491, 48, 46,
    34, 22, 39, 78, 88, 499, 19, 170, 253, 503, 19, 106, 36, 29, 131, 509, 27, 80, 18, 28, 259,
    108, 50, 58, 46, 176, 24, 521, 37, 523, 135, 20, 265, 48, 22, 46, 60, 65, 30, 54, 94, 112,
    73, 182, 271, 25, 18, 541, 273, 184, 27, 114, 25, 547, 141, 67, 23, 48, 32, 86, 279, 45,
    143, 557, 39, 56, 20, 31, 283, 563, 54, 118, 285, 19, 77, 569, 29, 571, 28, 194, 50, 33,
    18, 577, 36, 196, 38, 90, 102, 64, 79, 24, 295, 587, 21, 50, 66, 200, 45, 593, 22, 29, 153,
    202, 38, 599, 19, 601, 52, 73, 155, 27, 106, 607, 29, 39, 68, 60, 27, 613, 309, 49, 24,
    617, 108, 619, 40, 32, 313, 96, 24, 20, 315, 33, 161, 54, 20, 631, 85, 214, 319, 132, 60,
    27, 42, 77, 19, 641, 112, 643, 34, 51, 38, 647, 18, 70, 25, 41, 167, 653, 114, 136, 49, 79,
    56, 659, 23, 661, 333, 33, 89, 31, 45, 52, 171, 226, 74, 72, 20, 673, 339, 19, 30, 677,
    118, 104, 28, 230, 44, 683, 29, 142, 23, 232, 51, 66, 33, 691, 177, 24, 349, 144, 38, 58,
    351, 236, 21, 701, 24, 56, 23, 55, 355, 108, 66, 709, 78, 85, 95, 54, 29, 29, 183, 242,
    361, 719, 19, 110, 40, 244, 185, 39, 27, 727, 26, 18, 80, 60, 68, 733, 369, 22, 33, 78, 49,
    739, 46, 35, 62, 743, 40, 154, 375, 89, 32, 114, 20, 751, 55, 254, 44, 156, 20, 757, 381,
    37, 30, 761, 132, 116, 195, 28, 385, 72, 19, 769, 25, 260, 197, 773, 51, 41, 103, 47, 391,
    60, 25, 82, 42, 38, 22, 162, 136, 787, 201, 266, 86, 120, 23, 74, 399, 61, 203, 797, 31,
    64, 20, 95, 403, 84, 74, 35, 46, 272, 107, 809, 19, 811, 40, 274, 50, 168, 28, 62, 411, 26,
    50, 821, 142, 823, 109, 24, 68, 827, 33, 829, 90, 280, 25, 31, 144, 172, 34, 40, 421, 839,
    21, 58, 423, 284, 215, 31, 55, 29, 61, 286, 29, 60, 78, 853, 70, 30, 113, 857, 29, 859, 52,
    51, 433, 863, 19, 178, 435, 37, 42, 90, 39, 80, 115, 103, 44, 22, 80, 877, 441, 296, 24,
    881, 22, 883, 34, 67, 445, 887, 46, 134, 96, 23, 227, 66, 154, 184, 21, 39, 451, 60, 20,
    70, 54, 53, 119, 186, 156, 907, 231, 107, 27, 911, 30, 94, 459, 69, 233, 138, 28, 919, 34,
    310, 463, 84, 25, 47, 465, 109, 39, 929, 41, 33, 237, 314, 469, 33, 25, 937, 76, 316, 56,
    941, 162, 64, 67, 21, 56, 947, 86, 86, 31, 320, 30, 953, 61, 196, 243, 43, 481, 144, 20,
    62, 52, 113, 245, 198, 35, 967, 28, 39, 104, 971, 19, 146, 489, 26, 69, 977, 168, 100, 23,
    115, 493, 983, 50, 202, 48, 57, 36, 66, 24, 991, 41, 334, 80, 204, 90, 997, 501, 46]

private theorem SPT_spec : ∀ i < 1000, SPT.getD i 0 = sp i := by decide +kernel

/-- Admissibility of the candidate `j`, with `h` the newest term, `sh = sopfr h`, `s = sopfr j`. -/
private def ok (l : List ℕ) (h sh j s : ℕ) : Bool :=
  decide (0 < j ∧ 1 < Nat.gcd j h ∧ 1 < Nat.gcd s sh ∧ j ∉ l)

private theorem ok_iff (l : List ℕ) (j : ℕ) (hj : j < 1000) (hh : l.getD 0 0 < 1000) :
    ok l (l.getD 0 0) (sp (l.getD 0 0)) j (sp j) = true ↔
      (0 < j ∧ j ∉ l ∧ 1 < Nat.gcd j (l.getD 0 0) ∧
        1 < Nat.gcd (sopfr j) (sopfr (l.getD 0 0))) := by
  unfold ok
  rw [decide_eq_true_eq, sp_eq hj, sp_eq hh]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h4, h2, h3⟩, fun ⟨h1, h4, h2, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- No candidate among `j, j + 1, ..., j + c - 1` is admissible. The list holds `sp j, ...`. -/
private def noOk (l : List ℕ) (h sh : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | s :: tb, j, c + 1 => !(ok l h sh j s) && noOk l h sh tb (j + 1) c

private theorem noOk_sound (l : List ℕ) (h sh : ℕ) : ∀ (c : ℕ) (tb : List ℕ) (j : ℕ),
    noOk l h sh tb j c = true → (∀ i, i < c → tb.getD i 0 = sp (j + i)) →
    ∀ i, i < c → ok l h sh (j + i) (sp (j + i)) = false
  | 0, _, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | c + 1, [], j, hn, _ => by
    have hn' : false = true := hn
    exact Bool.noConfusion hn'
  | c + 1, s :: tb, j, hn, ht => by
    have hn' : (!(ok l h sh j s) && noOk l h sh tb (j + 1) c) = true := hn
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hn'
    have hs : s = sp j := by
      have h0 := ht 0 (Nat.succ_pos c)
      rw [List.getD_cons_zero, Nat.add_zero] at h0
      exact h0
    intro i hi
    cases i with
    | zero =>
      rw [Nat.add_zero, ← hs]
      exact hn'.1
    | succ i' =>
      have hrec := noOk_sound l h sh c tb (j + 1) hn'.2 (fun i2 hi2 => by
        have h2 := ht (i2 + 1) (by omega)
        rw [List.getD_cons_succ] at h2
        rw [h2, show j + (i2 + 1) = j + 1 + i2 by omega]) i' (by omega)
      rw [show j + (i' + 1) = j + 1 + i' by omega]
      exact hrec

/-- `k` is admissible and no smaller candidate is admissible. -/
private def good (l : List ℕ) (h sh k sk : ℕ) : Bool :=
  ok l h sh k sk && noOk l h sh SPT 0 k

private theorem next_eq {l : List ℕ} {h sh k sk : ℕ} (hh : l.getD 0 0 = h) (hsh : sp h = sh)
    (hh1 : h < 1000) (hk : k < 1000) (hsk : sp k = sk) (hg : good l h sh k sk = true) :
    next l = k := by
  subst hh
  subst hsh
  subst hsk
  unfold good at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  have hmem := (ok_iff l k hk hh1).1 h1
  have hmin := noOk_sound l _ _ k SPT 0 h2 (fun i hi => by
    rw [Nat.zero_add]
    exact SPT_spec i (by omega))
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨k, hmem⟩
    intro b hb
    by_contra hcon
    have hbk : b < k := not_le.1 hcon
    have h3 := hmin b hbk
    rw [Nat.zero_add] at h3
    have h4 := (ok_iff l b (by omega) hh1).2 hb
    rw [h4] at h3
    exact Bool.noConfusion h3

/-- Replay of the greedy rule. `l` holds the terms so far (newest first), `h` is the newest
term and `sh = sopfr h`. The last list holds the claimed next terms with their `sopfr`. -/
private def chk : List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | l, h, sh, (k, sk) :: rest =>
    decide (k < 1000 ∧ sp k = sk) && (good l h sh k sk && chk (k :: l) k sk rest)

private theorem run : ∀ (rest : List (ℕ × ℕ)) (l : List ℕ) (h sh n : ℕ), terms n = l →
    l.getD 0 0 = h → sp h = sh → h < 1000 → chk l h sh rest = true →
    terms (n + rest.length) = (rest.map Prod.fst).reverse ++ l
  | [], l, _, _, n, ht, _, _, _, _ => by
    simpa using ht
  | (k, sk) :: rest, l, h, sh, n, ht, hh, hsh, hh1, hc => by
    have hc2 : (decide (k < 1000 ∧ sp k = sk) &&
        (good l h sh k sk && chk (k :: l) k sk rest)) = true := hc
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc2
    obtain ⟨⟨hk, hsk⟩, hg, hc'⟩ := hc2
    have hnext : next l = k := next_eq hh hsh hh1 hk hsk hg
    have ht' : terms (n + 1) = k :: l := by
      have h0 : terms (n + 1) = next (terms n) :: terms n := rfl
      rw [h0, ht, hnext]
    have hrec := run rest (k :: l) k sk (n + 1) ht' List.getD_cons_zero hsk hk hc'
    rw [show n + ((k, sk) :: rest).length = n + 1 + rest.length by
      rw [List.length_cons]; omega, hrec]
    simp

/-- The terms a(3), ..., a(307 + 2), each with its `sopfr`. -/
private def data : List (ℕ × ℕ) :=
  [
    (4, 4), (8, 6), (14, 9), (20, 9), (24, 9), (3, 3), (9, 6), (15, 8), (18, 8), (16, 8),
    (30, 10), (5, 5), (25, 10), (35, 12), (21, 10), (6, 5), (26, 15), (32, 10), (36, 10),
    (33, 14), (12, 7), (10, 7), (38, 21), (42, 12), (27, 9), (60, 12), (39, 16), (51, 20),
    (57, 22), (45, 11), (40, 11), (28, 11), (48, 11), (54, 11), (62, 33), (44, 15), (46, 25),
    (86, 45), (50, 12), (55, 16), (65, 18), (70, 14), (7, 7), (49, 14), (77, 18), (66, 16),
    (64, 12), (68, 21), (72, 12), (69, 26), (63, 13), (56, 13), (22, 13), (74, 39), (78, 18),
    (81, 12), (84, 14), (87, 32), (93, 34), (99, 17), (88, 17), (52, 17), (166, 85), (106, 55),
    (102, 22), (85, 22), (95, 24), (100, 14), (94, 49), (120, 14), (98, 16), (91, 20),
    (105, 15), (110, 18), (92, 27), (112, 15), (114, 24), (111, 40), (123, 44), (129, 46),
    (132, 18), (116, 33), (122, 63), (124, 35), (126, 15), (119, 24), (133, 26), (140, 16),
    (115, 28), (130, 20), (125, 15), (150, 15), (134, 69), (76, 23), (136, 23), (153, 23),
    (246, 46), (128, 14), (138, 28), (135, 14), (141, 50), (144, 14), (154, 20), (121, 22),
    (11, 11), (308, 22), (143, 24), (156, 20), (146, 75), (152, 25), (160, 15), (155, 36),
    (145, 34), (170, 24), (158, 81), (164, 45), (180, 15), (171, 25), (192, 15), (186, 36),
    (159, 56), (162, 14), (168, 16), (161, 30), (182, 22), (169, 26), (13, 13), (286, 26),
    (80, 13), (75, 13), (90, 13), (96, 13), (108, 13), (178, 91), (190, 26), (174, 34),
    (147, 17), (175, 17), (210, 17), (188, 51), (194, 99), (196, 18), (189, 16), (177, 62),
    (183, 64), (201, 70), (195, 21), (185, 42), (200, 16), (204, 24), (187, 28), (209, 30),
    (220, 20), (205, 46), (215, 48), (225, 16), (213, 74), (219, 76), (117, 19), (104, 19),
    (34, 19), (176, 19), (165, 19), (198, 19), (212, 57), (206, 105), (208, 21), (216, 15),
    (218, 111), (222, 42), (228, 26), (230, 30), (226, 115), (232, 35), (234, 21), (221, 30),
    (238, 26), (203, 36), (217, 38), (245, 19), (294, 19), (262, 133), (236, 63), (242, 24),
    (231, 21), (243, 15), (255, 25), (261, 35), (264, 20), (237, 82), (240, 16), (235, 52),
    (260, 22), (247, 32), (266, 28), (256, 16), (258, 48), (249, 86), (267, 92), (270, 16),
    (265, 58), (280, 18), (254, 129), (82, 43), (296, 43), (333, 43), (948, 86), (276, 30),
    (244, 65), (272, 25), (284, 75), (278, 141), (172, 47), (328, 47), (369, 47), (534, 94),
    (282, 52), (288, 16), (290, 36), (275, 21), (285, 27), (304, 27), (302, 153), (224, 17),
    (250, 17), (252, 17), (300, 17), (320, 17), (360, 17), (384, 17), (405, 17), (432, 17),
    (486, 17), (494, 34), (299, 36), (253, 34), (297, 20), (291, 100), (303, 104), (309, 106),
    (312, 22), (292, 77), (326, 165), (306, 25), (321, 110), (315, 18), (259, 44), (287, 48),
    (301, 50), (322, 32), (310, 38), (295, 64), (305, 66), (330, 21), (314, 159), (332, 87),
    (184, 29), (207, 29), (318, 58), (324, 16), (327, 112), (336, 18), (329, 54), (343, 21),
    (357, 27), (323, 36), (289, 34), (17, 17), (884, 34), (338, 28), (340, 26), (334, 169),
    (386, 195), (342, 27), (348, 36), (319, 40), (341, 42), (352, 21), (344, 49), (346, 175),
    (374, 30), (354, 64), (339, 116), (351, 22), (364, 24), (356, 93), (58, 31), (368, 31),
    (345, 31), (414, 31), (554, 279), (362, 183), (118, 61), (716, 183), (366, 66), (370, 44),
    (335, 72), (355, 76), (350, 19), (372, 38), (375, 18), (365, 78), (380, 28), (361, 38),
    (19, 19), (646, 38), (378, 18)]

private theorem chk_data : chk [2, 1] 2 2 data = true := by decide +kernel

private theorem data_len : data.length = 307 := by decide +kernel

private theorem rev_terms : (terms 307).reverse = [1, 2] ++ data.map Prod.fst := by
  have h := run data [2, 1] 2 2 0 rfl rfl (by decide +kernel) (by norm_num) chk_data
  rw [data_len, Nat.zero_add] at h
  rw [h]
  simp

/-- `wit[m]` is an index `n` with `a n = m`. -/
private def wit : List ℕ :=
  [
    0, 1, 2, 8, 3, 14, 18, 45, 4, 9, 24, 107, 23, 129, 5, 10, 12, 270, 11, 307, 6]

private theorem wit_ok : ∀ m < 21, 1 ≤ m → 1 ≤ wit.getD m 0 ∧ wit.getD m 0 ≤ 307 ∧
    ([1, 2] ++ data.map Prod.fst).getD (wit.getD m 0 - 1) 0 = m := by decide +kernel

end OMA.P_oeis_a370047_R1_H1

open OMA.P_oeis_a370047_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a370047_R1.H1 := by
  intro m h1 h20
  obtain ⟨w1, w2, w3⟩ := wit_ok m (by omega) h1
  refine ⟨wit.getD m 0, ?_⟩
  rw [OMA.R_oeis_a370047_R1.a_eq w1 w2, rev_terms]
  exact w3
