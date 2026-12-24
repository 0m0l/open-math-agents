import OMAReductions.R_oeis_a234429_R1_H1_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a234429.R1.H1.R1.H2.R1 at r = 0.
  For r ≤ 0, b = 13, N = 1, and s = {0} satisfy 13 ≤ b, s ⊆ range 1, 1 + r < 2 * 1,
  and 9 * 13 + 1 = 118 = digitSum (829690291 ^ 2) where 829690291 is prime
  (certified by Lucas's primality test with base 3 and 829690290 = 2 * 3^4 * 5 * 11 * 13^2 * 19 * 29).
  The leftover is every r > 0.
-/

namespace OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a234429 (IsTerm digitSum)

private lemma pow_full : (3 : ZMod 829690291) ^ 829690290 = 1 := by
    have h0 : (3 : ZMod 829690291) ^ 1 = 3 := by simp
    have h1 : (3 : ZMod 829690291) ^ 3 = 27 := by rw [show (3 : ℕ) = 1 * 2 + 1 by norm_num, pow_add, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 6 = 729 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 12 = 531441 := by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 24 = 334837541 := by rw [show (24 : ℕ) = 12 * 2 by norm_num, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 49 = 395543564 := by rw [show (49 : ℕ) = 24 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 98 = 402597731 := by rw [show (98 : ℕ) = 49 * 2 by norm_num, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 197 = 644323061 := by rw [show (197 : ℕ) = 98 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 395 = 751079429 := by rw [show (395 : ℕ) = 197 * 2 + 1 by norm_num, pow_add, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 791 = 611253997 := by rw [show (791 : ℕ) = 395 * 2 + 1 by norm_num, pow_add, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 1582 = 349971281 := by rw [show (1582 : ℕ) = 791 * 2 by norm_num, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 3165 = 360573167 := by rw [show (3165 : ℕ) = 1582 * 2 + 1 by norm_num, pow_add, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 6330 = 32330448 := by rw [show (6330 : ℕ) = 3165 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 12660 = 764234248 := by rw [show (12660 : ℕ) = 6330 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 25320 = 282273452 := by rw [show (25320 : ℕ) = 12660 * 2 by norm_num, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 50640 = 192443996 := by rw [show (50640 : ℕ) = 25320 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 101280 = 224609110 := by rw [show (101280 : ℕ) = 50640 * 2 by norm_num, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 202561 = 748190849 := by rw [show (202561 : ℕ) = 101280 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 405122 = 408965256 := by rw [show (405122 : ℕ) = 202561 * 2 by norm_num, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 810244 = 113528813 := by rw [show (810244 : ℕ) = 405122 * 2 by norm_num, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 1620488 = 743261109 := by rw [show (1620488 : ℕ) = 810244 * 2 by norm_num, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 3240977 = 241840891 := by rw [show (3240977 : ℕ) = 1620488 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 6481955 = 466451737 := by rw [show (6481955 : ℕ) = 3240977 * 2 + 1 by norm_num, pow_add, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 12963910 = 205093434 := by rw [show (12963910 : ℕ) = 6481955 * 2 by norm_num, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 25927821 = 649881792 := by rw [show (25927821 : ℕ) = 12963910 * 2 + 1 by norm_num, pow_add, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 51855643 = 700674548 := by rw [show (51855643 : ℕ) = 25927821 * 2 + 1 by norm_num, pow_add, pow_mul, h24]; decide
    have h26 : (3 : ZMod 829690291) ^ 103711286 = 344734942 := by rw [show (103711286 : ℕ) = 51855643 * 2 by norm_num, pow_mul, h25]; decide
    have h27 : (3 : ZMod 829690291) ^ 207422572 = 450905437 := by rw [show (207422572 : ℕ) = 103711286 * 2 by norm_num, pow_mul, h26]; decide
    have h28 : (3 : ZMod 829690291) ^ 414845145 = 829690290 := by rw [show (414845145 : ℕ) = 207422572 * 2 + 1 by norm_num, pow_add, pow_mul, h27]; decide
    have h29 : (3 : ZMod 829690291) ^ 829690290 = 1 := by rw [show (829690290 : ℕ) = 414845145 * 2 by norm_num, pow_mul, h28]; decide
    exact h29

private lemma pow_q2 : (3 : ZMod 829690291) ^ 414845145 = 829690290 := by
    have h0 : (3 : ZMod 829690291) ^ 1 = 3 := by simp
    have h1 : (3 : ZMod 829690291) ^ 3 = 27 := by rw [show (3 : ℕ) = 1 * 2 + 1 by norm_num, pow_add, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 6 = 729 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 12 = 531441 := by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 24 = 334837541 := by rw [show (24 : ℕ) = 12 * 2 by norm_num, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 49 = 395543564 := by rw [show (49 : ℕ) = 24 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 98 = 402597731 := by rw [show (98 : ℕ) = 49 * 2 by norm_num, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 197 = 644323061 := by rw [show (197 : ℕ) = 98 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 395 = 751079429 := by rw [show (395 : ℕ) = 197 * 2 + 1 by norm_num, pow_add, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 791 = 611253997 := by rw [show (791 : ℕ) = 395 * 2 + 1 by norm_num, pow_add, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 1582 = 349971281 := by rw [show (1582 : ℕ) = 791 * 2 by norm_num, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 3165 = 360573167 := by rw [show (3165 : ℕ) = 1582 * 2 + 1 by norm_num, pow_add, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 6330 = 32330448 := by rw [show (6330 : ℕ) = 3165 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 12660 = 764234248 := by rw [show (12660 : ℕ) = 6330 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 25320 = 282273452 := by rw [show (25320 : ℕ) = 12660 * 2 by norm_num, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 50640 = 192443996 := by rw [show (50640 : ℕ) = 25320 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 101280 = 224609110 := by rw [show (101280 : ℕ) = 50640 * 2 by norm_num, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 202561 = 748190849 := by rw [show (202561 : ℕ) = 101280 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 405122 = 408965256 := by rw [show (405122 : ℕ) = 202561 * 2 by norm_num, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 810244 = 113528813 := by rw [show (810244 : ℕ) = 405122 * 2 by norm_num, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 1620488 = 743261109 := by rw [show (1620488 : ℕ) = 810244 * 2 by norm_num, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 3240977 = 241840891 := by rw [show (3240977 : ℕ) = 1620488 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 6481955 = 466451737 := by rw [show (6481955 : ℕ) = 3240977 * 2 + 1 by norm_num, pow_add, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 12963910 = 205093434 := by rw [show (12963910 : ℕ) = 6481955 * 2 by norm_num, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 25927821 = 649881792 := by rw [show (25927821 : ℕ) = 12963910 * 2 + 1 by norm_num, pow_add, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 51855643 = 700674548 := by rw [show (51855643 : ℕ) = 25927821 * 2 + 1 by norm_num, pow_add, pow_mul, h24]; decide
    have h26 : (3 : ZMod 829690291) ^ 103711286 = 344734942 := by rw [show (103711286 : ℕ) = 51855643 * 2 by norm_num, pow_mul, h25]; decide
    have h27 : (3 : ZMod 829690291) ^ 207422572 = 450905437 := by rw [show (207422572 : ℕ) = 103711286 * 2 by norm_num, pow_mul, h26]; decide
    have h28 : (3 : ZMod 829690291) ^ 414845145 = 829690290 := by rw [show (414845145 : ℕ) = 207422572 * 2 + 1 by norm_num, pow_add, pow_mul, h27]; decide
    exact h28

private lemma pow_q3 : (3 : ZMod 829690291) ^ 276563430 = 153332135 := by
    have h0 : (3 : ZMod 829690291) ^ 2 = 9 := by decide
    have h1 : (3 : ZMod 829690291) ^ 4 = 81 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 8 = 6561 := by rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 16 = 43046721 := by rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 32 = 678906224 := by rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 65 = 731749686 := by rw [show (65 : ℕ) = 32 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 131 = 410516245 := by rw [show (131 : ℕ) = 65 * 2 + 1 by norm_num, pow_add, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 263 = 606146841 := by rw [show (263 : ℕ) = 131 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 527 = 62129579 := by rw [show (527 : ℕ) = 263 * 2 + 1 by norm_num, pow_add, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 1055 = 38081312 := by rw [show (1055 : ℕ) = 527 * 2 + 1 by norm_num, pow_add, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 2110 = 532852920 := by rw [show (2110 : ℕ) = 1055 * 2 by norm_num, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 4220 = 412481716 := by rw [show (4220 : ℕ) = 2110 * 2 by norm_num, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 8440 = 531385031 := by rw [show (8440 : ℕ) = 4220 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 16880 = 424925918 := by rw [show (16880 : ℕ) = 8440 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 33760 = 55397067 := by rw [show (33760 : ℕ) = 16880 * 2 by norm_num, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 67520 = 644870128 := by rw [show (67520 : ℕ) = 33760 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 135040 = 664146517 := by rw [show (135040 : ℕ) = 67520 * 2 by norm_num, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 270081 = 824275023 := by rw [show (270081 : ℕ) = 135040 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 540162 = 553866720 := by rw [show (540162 : ℕ) = 270081 * 2 by norm_num, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 1080325 = 771540333 := by rw [show (1080325 : ℕ) = 540162 * 2 + 1 by norm_num, pow_add, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 2160651 = 529708369 := by rw [show (2160651 : ℕ) = 1080325 * 2 + 1 by norm_num, pow_add, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 4321303 = 302518487 := by rw [show (4321303 : ℕ) = 2160651 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 8642607 = 165336181 := by rw [show (8642607 : ℕ) = 4321303 * 2 + 1 by norm_num, pow_add, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 17285214 = 312071334 := by rw [show (17285214 : ℕ) = 8642607 * 2 by norm_num, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 34570428 = 489365214 := by rw [show (34570428 : ℕ) = 17285214 * 2 by norm_num, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 69140857 = 225452718 := by rw [show (69140857 : ℕ) = 34570428 * 2 + 1 by norm_num, pow_add, pow_mul, h24]; decide
    have h26 : (3 : ZMod 829690291) ^ 138281715 = 153332136 := by rw [show (138281715 : ℕ) = 69140857 * 2 + 1 by norm_num, pow_add, pow_mul, h25]; decide
    have h27 : (3 : ZMod 829690291) ^ 276563430 = 153332135 := by rw [show (276563430 : ℕ) = 138281715 * 2 by norm_num, pow_mul, h26]; decide
    exact h27

private lemma pow_q5 : (3 : ZMod 829690291) ^ 165938058 = 164063023 := by
    have h0 : (3 : ZMod 829690291) ^ 2 = 9 := by decide
    have h1 : (3 : ZMod 829690291) ^ 4 = 81 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 9 = 19683 := by rw [show (9 : ℕ) = 4 * 2 + 1 by norm_num, pow_add, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 19 = 332571176 := by rw [show (19 : ℕ) = 9 * 2 + 1 by norm_num, pow_add, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 39 = 451981289 := by rw [show (39 : ℕ) = 19 * 2 + 1 by norm_num, pow_add, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 79 = 409193810 := by rw [show (79 : ℕ) = 39 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 158 = 531984670 := by rw [show (158 : ℕ) = 79 * 2 by norm_num, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 316 = 638173082 := by rw [show (316 : ℕ) = 158 * 2 by norm_num, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 633 = 795697951 := by rw [show (633 : ℕ) = 316 * 2 + 1 by norm_num, pow_add, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 1266 = 208940667 := by rw [show (1266 : ℕ) = 633 * 2 by norm_num, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 2532 = 819491992 := by rw [show (2532 : ℕ) = 1266 * 2 by norm_num, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 5064 = 305755387 := by rw [show (5064 : ℕ) = 2532 * 2 by norm_num, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 10128 = 45532950 := by rw [show (10128 : ℕ) = 5064 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 20256 = 353675007 := by rw [show (20256 : ℕ) = 10128 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 40512 = 655143077 := by rw [show (40512 : ℕ) = 20256 * 2 by norm_num, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 81024 = 467015741 := by rw [show (81024 : ℕ) = 40512 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 162048 = 452091587 := by rw [show (162048 : ℕ) = 81024 * 2 by norm_num, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 324097 = 397792285 := by rw [show (324097 : ℕ) = 162048 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 648195 = 517855292 := by rw [show (648195 : ℕ) = 324097 * 2 + 1 by norm_num, pow_add, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 1296391 = 626184500 := by rw [show (1296391 : ℕ) = 648195 * 2 + 1 by norm_num, pow_add, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 2592782 = 465074759 := by rw [show (2592782 : ℕ) = 1296391 * 2 by norm_num, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 5185564 = 776977145 := by rw [show (5185564 : ℕ) = 2592782 * 2 by norm_num, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 10371128 = 662453475 := by rw [show (10371128 : ℕ) = 5185564 * 2 by norm_num, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 20742257 = 266697655 := by rw [show (20742257 : ℕ) = 10371128 * 2 + 1 by norm_num, pow_add, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 41484514 = 526758776 := by rw [show (41484514 : ℕ) = 20742257 * 2 by norm_num, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 82969029 = 103563022 := by rw [show (82969029 : ℕ) = 41484514 * 2 + 1 by norm_num, pow_add, pow_mul, h24]; decide
    have h26 : (3 : ZMod 829690291) ^ 165938058 = 164063023 := by rw [show (165938058 : ℕ) = 82969029 * 2 by norm_num, pow_mul, h25]; decide
    exact h26

private lemma pow_q11 : (3 : ZMod 829690291) ^ 75426390 = 240473930 := by
    have h0 : (3 : ZMod 829690291) ^ 2 = 9 := by decide
    have h1 : (3 : ZMod 829690291) ^ 4 = 81 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 8 = 6561 := by rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 17 = 129140163 := by rw [show (17 : ℕ) = 8 * 2 + 1 by norm_num, pow_add, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 35 = 77281646 := by rw [show (35 : ℕ) = 17 * 2 + 1 by norm_num, pow_add, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 71 = 784354272 := by rw [show (71 : ℕ) = 35 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 143 = 590811468 := by rw [show (143 : ℕ) = 71 * 2 + 1 by norm_num, pow_add, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 287 = 322119157 := by rw [show (287 : ℕ) = 143 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 575 = 537175142 := by rw [show (575 : ℕ) = 287 * 2 + 1 by norm_num, pow_add, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 1150 = 627139603 := by rw [show (1150 : ℕ) = 575 * 2 by norm_num, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 2301 = 465887148 := by rw [show (2301 : ℕ) = 1150 * 2 + 1 by norm_num, pow_add, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 4603 = 244336045 := by rw [show (4603 : ℕ) = 2301 * 2 + 1 by norm_num, pow_add, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 9207 = 538406943 := by rw [show (9207 : ℕ) = 4603 * 2 + 1 by norm_num, pow_add, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 18414 = 328486973 := by rw [show (18414 : ℕ) = 9207 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 36829 = 613230430 := by rw [show (36829 : ℕ) = 18414 * 2 + 1 by norm_num, pow_add, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 73658 = 615016637 := by rw [show (73658 : ℕ) = 36829 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 147317 = 820269215 := by rw [show (147317 : ℕ) = 73658 * 2 + 1 by norm_num, pow_add, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 294634 = 554118051 := by rw [show (294634 : ℕ) = 147317 * 2 by norm_num, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 589268 = 565911400 := by rw [show (589268 : ℕ) = 294634 * 2 by norm_num, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 1178537 = 204087158 := by rw [show (1178537 : ℕ) = 589268 * 2 + 1 by norm_num, pow_add, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 2357074 = 348565860 := by rw [show (2357074 : ℕ) = 1178537 * 2 by norm_num, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 4714149 = 400654482 := by rw [show (4714149 : ℕ) = 2357074 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 9428298 = 177773904 := by rw [show (9428298 : ℕ) = 4714149 * 2 by norm_num, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 18856597 = 274121650 := by rw [show (18856597 : ℕ) = 9428298 * 2 + 1 by norm_num, pow_add, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 37713195 = 133731952 := by rw [show (37713195 : ℕ) = 18856597 * 2 + 1 by norm_num, pow_add, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 75426390 = 240473930 := by rw [show (75426390 : ℕ) = 37713195 * 2 by norm_num, pow_mul, h24]; decide
    exact h25

private lemma pow_q13 : (3 : ZMod 829690291) ^ 63822330 = 347774077 := by
    have h0 : (3 : ZMod 829690291) ^ 1 = 3 := by simp
    have h1 : (3 : ZMod 829690291) ^ 3 = 27 := by rw [show (3 : ℕ) = 1 * 2 + 1 by norm_num, pow_add, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 7 = 2187 := by rw [show (7 : ℕ) = 3 * 2 + 1 by norm_num, pow_add, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 15 = 14348907 := by rw [show (15 : ℕ) = 7 * 2 + 1 by norm_num, pow_add, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 30 = 167621835 := by rw [show (30 : ℕ) = 15 * 2 by norm_num, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 60 = 351276376 := by rw [show (60 : ℕ) = 30 * 2 by norm_num, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 121 = 232422524 := by rw [show (121 : ℕ) = 60 * 2 + 1 by norm_num, pow_add, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 243 = 22884171 := by rw [show (243 : ℕ) = 121 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 486 = 534793570 := by rw [show (486 : ℕ) = 243 * 2 by norm_num, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 973 = 774647985 := by rw [show (973 : ℕ) = 486 * 2 + 1 by norm_num, pow_add, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 1947 = 432780049 := by rw [show (1947 : ℕ) = 973 * 2 + 1 by norm_num, pow_add, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 3895 = 4319031 := by rw [show (3895 : ℕ) = 1947 * 2 + 1 by norm_num, pow_add, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 7790 = 101966408 := by rw [show (7790 : ℕ) = 3895 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 15581 = 246809530 := by rw [show (15581 : ℕ) = 7790 * 2 + 1 by norm_num, pow_add, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 31163 = 53807656 := by rw [show (31163 : ℕ) = 15581 * 2 + 1 by norm_num, pow_add, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 62326 = 665759175 := by rw [show (62326 : ℕ) = 31163 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 124652 = 301195957 := by rw [show (124652 : ℕ) = 62326 * 2 by norm_num, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 249305 = 583564782 := by rw [show (249305 : ℕ) = 124652 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 498611 = 640640960 := by rw [show (498611 : ℕ) = 249305 * 2 + 1 by norm_num, pow_add, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 997223 = 548948967 := by rw [show (997223 : ℕ) = 498611 * 2 + 1 by norm_num, pow_add, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 1994447 = 696260898 := by rw [show (1994447 : ℕ) = 997223 * 2 + 1 by norm_num, pow_add, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 3988895 = 583697668 := by rw [show (3988895 : ℕ) = 1994447 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 7977791 = 717203382 := by rw [show (7977791 : ℕ) = 3988895 * 2 + 1 by norm_num, pow_add, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 15955582 = 75599205 := by rw [show (15955582 : ℕ) = 7977791 * 2 by norm_num, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 31911165 = 269561711 := by rw [show (31911165 : ℕ) = 15955582 * 2 + 1 by norm_num, pow_add, pow_mul, h23]; decide
    have h25 : (3 : ZMod 829690291) ^ 63822330 = 347774077 := by rw [show (63822330 : ℕ) = 31911165 * 2 by norm_num, pow_mul, h24]; decide
    exact h25

private lemma pow_q19 : (3 : ZMod 829690291) ^ 43667910 = 715131013 := by
    have h0 : (3 : ZMod 829690291) ^ 2 = 9 := by decide
    have h1 : (3 : ZMod 829690291) ^ 5 = 243 := by rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_add, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 10 = 59049 := by rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 20 = 168023237 := by rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 41 = 749070437 := by rw [show (41 : ℕ) = 20 * 2 + 1 by norm_num, pow_add, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 83 = 786777261 := by rw [show (83 : ℕ) = 41 * 2 + 1 by norm_num, pow_add, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 166 = 674055924 := by rw [show (166 : ℕ) = 83 * 2 by norm_num, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 333 = 365138296 := by rw [show (333 : ℕ) = 166 * 2 + 1 by norm_num, pow_add, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 666 = 700386810 := by rw [show (666 : ℕ) = 333 * 2 by norm_num, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 1332 = 796891019 := by rw [show (1332 : ℕ) = 666 * 2 by norm_num, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 2665 = 144911565 := by rw [show (2665 : ℕ) = 1332 * 2 + 1 by norm_num, pow_add, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 5330 = 798064436 := by rw [show (5330 : ℕ) = 2665 * 2 by norm_num, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 10661 = 49448374 := by rw [show (10661 : ℕ) = 5330 * 2 + 1 by norm_num, pow_add, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 21322 = 430081453 := by rw [show (21322 : ℕ) = 10661 * 2 by norm_num, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 42644 = 419306202 := by rw [show (42644 : ℕ) = 21322 * 2 by norm_num, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 85288 = 281198839 := by rw [show (85288 : ℕ) = 42644 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 170577 = 465869223 := by rw [show (170577 : ℕ) = 85288 * 2 + 1 by norm_num, pow_add, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 341155 = 42159010 := by rw [show (341155 : ℕ) = 170577 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 682311 = 670079330 := by rw [show (682311 : ℕ) = 341155 * 2 + 1 by norm_num, pow_add, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 1364622 = 233002119 := by rw [show (1364622 : ℕ) = 682311 * 2 by norm_num, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 2729244 = 599274812 := by rw [show (2729244 : ℕ) = 1364622 * 2 by norm_num, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 5458488 = 321816051 := by rw [show (5458488 : ℕ) = 2729244 * 2 by norm_num, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 10916977 = 139225883 := by rw [show (10916977 : ℕ) = 5458488 * 2 + 1 by norm_num, pow_add, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 21833955 = 612588899 := by rw [show (21833955 : ℕ) = 10916977 * 2 + 1 by norm_num, pow_add, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 43667910 = 715131013 := by rw [show (43667910 : ℕ) = 21833955 * 2 by norm_num, pow_mul, h23]; decide
    exact h24

private lemma pow_q29 : (3 : ZMod 829690291) ^ 28610010 = 411196883 := by
    have h0 : (3 : ZMod 829690291) ^ 1 = 3 := by simp
    have h1 : (3 : ZMod 829690291) ^ 3 = 27 := by rw [show (3 : ℕ) = 1 * 2 + 1 by norm_num, pow_add, pow_mul, h0]; decide
    have h2 : (3 : ZMod 829690291) ^ 6 = 729 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h1]; decide
    have h3 : (3 : ZMod 829690291) ^ 13 = 1594323 := by rw [show (13 : ℕ) = 6 * 2 + 1 by norm_num, pow_add, pow_mul, h2]; decide
    have h4 : (3 : ZMod 829690291) ^ 27 = 743710697 := by rw [show (27 : ℕ) = 13 * 2 + 1 by norm_num, pow_add, pow_mul, h3]; decide
    have h5 : (3 : ZMod 829690291) ^ 54 = 702702587 := by rw [show (54 : ℕ) = 27 * 2 by norm_num, pow_mul, h4]; decide
    have h6 : (3 : ZMod 829690291) ^ 109 = 462219679 := by rw [show (109 : ℕ) = 54 * 2 + 1 by norm_num, pow_add, pow_mul, h5]; decide
    have h7 : (3 : ZMod 829690291) ^ 218 = 377308264 := by rw [show (218 : ℕ) = 109 * 2 by norm_num, pow_mul, h6]; decide
    have h8 : (3 : ZMod 829690291) ^ 436 = 291928320 := by rw [show (436 : ℕ) = 218 * 2 by norm_num, pow_mul, h7]; decide
    have h9 : (3 : ZMod 829690291) ^ 873 = 660020252 := by rw [show (873 : ℕ) = 436 * 2 + 1 by norm_num, pow_add, pow_mul, h8]; decide
    have h10 : (3 : ZMod 829690291) ^ 1746 = 466279231 := by rw [show (1746 : ℕ) = 873 * 2 by norm_num, pow_mul, h9]; decide
    have h11 : (3 : ZMod 829690291) ^ 3492 = 354861256 := by rw [show (3492 : ℕ) = 1746 * 2 by norm_num, pow_mul, h10]; decide
    have h12 : (3 : ZMod 829690291) ^ 6984 = 762789125 := by rw [show (6984 : ℕ) = 3492 * 2 by norm_num, pow_mul, h11]; decide
    have h13 : (3 : ZMod 829690291) ^ 13969 = 233938422 := by rw [show (13969 : ℕ) = 6984 * 2 + 1 by norm_num, pow_add, pow_mul, h12]; decide
    have h14 : (3 : ZMod 829690291) ^ 27939 = 131634130 := by rw [show (27939 : ℕ) = 13969 * 2 + 1 by norm_num, pow_add, pow_mul, h13]; decide
    have h15 : (3 : ZMod 829690291) ^ 55878 = 92630468 := by rw [show (55878 : ℕ) = 27939 * 2 by norm_num, pow_mul, h14]; decide
    have h16 : (3 : ZMod 829690291) ^ 111757 = 663127919 := by rw [show (111757 : ℕ) = 55878 * 2 + 1 by norm_num, pow_add, pow_mul, h15]; decide
    have h17 : (3 : ZMod 829690291) ^ 223515 = 667793932 := by rw [show (223515 : ℕ) = 111757 * 2 + 1 by norm_num, pow_add, pow_mul, h16]; decide
    have h18 : (3 : ZMod 829690291) ^ 447031 = 240669092 := by rw [show (447031 : ℕ) = 223515 * 2 + 1 by norm_num, pow_add, pow_mul, h17]; decide
    have h19 : (3 : ZMod 829690291) ^ 894062 = 57507380 := by rw [show (894062 : ℕ) = 447031 * 2 by norm_num, pow_mul, h18]; decide
    have h20 : (3 : ZMod 829690291) ^ 1788125 = 810964670 := by rw [show (1788125 : ℕ) = 894062 * 2 + 1 by norm_num, pow_add, pow_mul, h19]; decide
    have h21 : (3 : ZMod 829690291) ^ 3576251 = 578734425 := by rw [show (3576251 : ℕ) = 1788125 * 2 + 1 by norm_num, pow_add, pow_mul, h20]; decide
    have h22 : (3 : ZMod 829690291) ^ 7152502 = 431152424 := by rw [show (7152502 : ℕ) = 3576251 * 2 by norm_num, pow_mul, h21]; decide
    have h23 : (3 : ZMod 829690291) ^ 14305005 = 556708683 := by rw [show (14305005 : ℕ) = 7152502 * 2 + 1 by norm_num, pow_add, pow_mul, h22]; decide
    have h24 : (3 : ZMod 829690291) ^ 28610010 = 411196883 := by rw [show (28610010 : ℕ) = 14305005 * 2 by norm_num, pow_mul, h23]; decide
    exact h24

private lemma prime_829690291 : Nat.Prime 829690291 := by
  apply lucas_primality 829690291 (3 : ZMod 829690291)
  · exact pow_full
  · intro q hq hdvd
    have hfac : 829690291 - 1 = 2 * (3 ^ 4 * (5 * (11 * (13 ^ 2 * (19 * 29))))) := by norm_num
    rw [hfac] at hdvd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 29 := by
      rcases hq.dvd_mul.mp hdvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
      rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)))
      rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
      rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
      rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))))))
      rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))))
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (829690291 - 1) / 2 = 414845145 by norm_num, pow_q2]; decide
    · rw [show (829690291 - 1) / 3 = 276563430 by norm_num, pow_q3]; decide
    · rw [show (829690291 - 1) / 5 = 165938058 by norm_num, pow_q5]; decide
    · rw [show (829690291 - 1) / 11 = 75426390 by norm_num, pow_q11]; decide
    · rw [show (829690291 - 1) / 13 = 63822330 by norm_num, pow_q13]; decide
    · rw [show (829690291 - 1) / 19 = 43667910 by norm_num, pow_q19]; decide
    · rw [show (829690291 - 1) / 29 = 28610010 by norm_num, pow_q29]; decide

private lemma digits_eq_of_ofDigits {n : ℕ} {l : List ℕ}
    (hval : Nat.ofDigits 10 l = n)
    (hlt : ∀ d ∈ l, d < 10)
    (hlast : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    Nat.digits 10 n = l := by
  rw [← hval]
  exact Nat.digits_ofDigits 10 (by norm_num) l hlt hlast

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 0 → ∃ b N : ℕ, ∃ s : Finset ℕ,
    13 ≤ b ∧ s ⊆ Finset.range N ∧ N + r < 2 * s.card ∧
      ∀ i ∈ s, IsTerm (9 * (b + i) + 1)

def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ b N : ℕ, ∃ s : Finset ℕ,
    13 ≤ b ∧ s ⊆ Finset.range N ∧ N + r < 2 * s.card ∧
      ∀ i ∈ s, IsTerm (9 * (b + i) + 1)

theorem H1_holds : H1 := by
  intro r hr
  refine ⟨13, 1, {0}, le_rfl, ?_, ?_, ?_⟩
  · decide
  · simp; omega
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    refine ⟨829690291, prime_829690291, ?_⟩
    unfold digitSum
    have hd : Nat.digits 10 (829690291 ^ 2) = [1, 8, 6, 4, 6, 6, 9, 7, 9, 8, 7, 9, 5, 8, 3, 8, 8, 6] :=
      digits_eq_of_ofDigits (by norm_num [Nat.ofDigits]) (by decide) (by decide)
    rw [hd]; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r
  rcases Nat.lt_or_ge 0 r with h | h
  · exact h2 r h
  · exact h1 r h

end OMA.R_oeis_a234429_R1_H1_R1_H2_R1_H1_R1
