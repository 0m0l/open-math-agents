import OMAReductions.R_oeis_a033919_R1_H1_R2
import Mathlib

/-
  Explicit witnesses for k ≤ 400 (k ≡ 1 mod 4) of H1 of oeis-a033919.R1.H1.R2.
  The leftover is the same statement for 400 < k < 30000.
-/

namespace OMA.R_oeis_a033919_R1_H1_R2_H1_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_0 (hm : 0 % 4 = 1) : ∃ m : ℕ, (0 + 2 ^ m).Prime :=
  by omega
private theorem exists_1 (hm : 1 % 4 = 1) : ∃ m : ℕ, (1 + 2 ^ m).Prime :=
  ⟨0, by norm_num⟩
private theorem exists_2 (hm : 2 % 4 = 1) : ∃ m : ℕ, (2 + 2 ^ m).Prime :=
  by omega
private theorem exists_3 (hm : 3 % 4 = 1) : ∃ m : ℕ, (3 + 2 ^ m).Prime :=
  by omega
private theorem exists_4 (hm : 4 % 4 = 1) : ∃ m : ℕ, (4 + 2 ^ m).Prime :=
  by omega
private theorem exists_5 (hm : 5 % 4 = 1) : ∃ m : ℕ, (5 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_6 (hm : 6 % 4 = 1) : ∃ m : ℕ, (6 + 2 ^ m).Prime :=
  by omega
private theorem exists_7 (hm : 7 % 4 = 1) : ∃ m : ℕ, (7 + 2 ^ m).Prime :=
  by omega
private theorem exists_8 (hm : 8 % 4 = 1) : ∃ m : ℕ, (8 + 2 ^ m).Prime :=
  by omega
private theorem exists_9 (hm : 9 % 4 = 1) : ∃ m : ℕ, (9 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_10 (hm : 10 % 4 = 1) : ∃ m : ℕ, (10 + 2 ^ m).Prime :=
  by omega
private theorem exists_11 (hm : 11 % 4 = 1) : ∃ m : ℕ, (11 + 2 ^ m).Prime :=
  by omega
private theorem exists_12 (hm : 12 % 4 = 1) : ∃ m : ℕ, (12 + 2 ^ m).Prime :=
  by omega
private theorem exists_13 (hm : 13 % 4 = 1) : ∃ m : ℕ, (13 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_14 (hm : 14 % 4 = 1) : ∃ m : ℕ, (14 + 2 ^ m).Prime :=
  by omega
private theorem exists_15 (hm : 15 % 4 = 1) : ∃ m : ℕ, (15 + 2 ^ m).Prime :=
  by omega
private theorem exists_16 (hm : 16 % 4 = 1) : ∃ m : ℕ, (16 + 2 ^ m).Prime :=
  by omega
private theorem exists_17 (hm : 17 % 4 = 1) : ∃ m : ℕ, (17 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_18 (hm : 18 % 4 = 1) : ∃ m : ℕ, (18 + 2 ^ m).Prime :=
  by omega
private theorem exists_19 (hm : 19 % 4 = 1) : ∃ m : ℕ, (19 + 2 ^ m).Prime :=
  by omega
private theorem exists_20 (hm : 20 % 4 = 1) : ∃ m : ℕ, (20 + 2 ^ m).Prime :=
  by omega
private theorem exists_21 (hm : 21 % 4 = 1) : ∃ m : ℕ, (21 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_22 (hm : 22 % 4 = 1) : ∃ m : ℕ, (22 + 2 ^ m).Prime :=
  by omega
private theorem exists_23 (hm : 23 % 4 = 1) : ∃ m : ℕ, (23 + 2 ^ m).Prime :=
  by omega
private theorem exists_24 (hm : 24 % 4 = 1) : ∃ m : ℕ, (24 + 2 ^ m).Prime :=
  by omega
private theorem exists_25 (hm : 25 % 4 = 1) : ∃ m : ℕ, (25 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_26 (hm : 26 % 4 = 1) : ∃ m : ℕ, (26 + 2 ^ m).Prime :=
  by omega
private theorem exists_27 (hm : 27 % 4 = 1) : ∃ m : ℕ, (27 + 2 ^ m).Prime :=
  by omega
private theorem exists_28 (hm : 28 % 4 = 1) : ∃ m : ℕ, (28 + 2 ^ m).Prime :=
  by omega
private theorem exists_29 (hm : 29 % 4 = 1) : ∃ m : ℕ, (29 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_30 (hm : 30 % 4 = 1) : ∃ m : ℕ, (30 + 2 ^ m).Prime :=
  by omega
private theorem exists_31 (hm : 31 % 4 = 1) : ∃ m : ℕ, (31 + 2 ^ m).Prime :=
  by omega
private theorem exists_32 (hm : 32 % 4 = 1) : ∃ m : ℕ, (32 + 2 ^ m).Prime :=
  by omega
private theorem exists_33 (hm : 33 % 4 = 1) : ∃ m : ℕ, (33 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_34 (hm : 34 % 4 = 1) : ∃ m : ℕ, (34 + 2 ^ m).Prime :=
  by omega
private theorem exists_35 (hm : 35 % 4 = 1) : ∃ m : ℕ, (35 + 2 ^ m).Prime :=
  by omega
private theorem exists_36 (hm : 36 % 4 = 1) : ∃ m : ℕ, (36 + 2 ^ m).Prime :=
  by omega
private theorem exists_37 (hm : 37 % 4 = 1) : ∃ m : ℕ, (37 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_38 (hm : 38 % 4 = 1) : ∃ m : ℕ, (38 + 2 ^ m).Prime :=
  by omega
private theorem exists_39 (hm : 39 % 4 = 1) : ∃ m : ℕ, (39 + 2 ^ m).Prime :=
  by omega
private theorem exists_40 (hm : 40 % 4 = 1) : ∃ m : ℕ, (40 + 2 ^ m).Prime :=
  by omega
private theorem exists_41 (hm : 41 % 4 = 1) : ∃ m : ℕ, (41 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_42 (hm : 42 % 4 = 1) : ∃ m : ℕ, (42 + 2 ^ m).Prime :=
  by omega
private theorem exists_43 (hm : 43 % 4 = 1) : ∃ m : ℕ, (43 + 2 ^ m).Prime :=
  by omega
private theorem exists_44 (hm : 44 % 4 = 1) : ∃ m : ℕ, (44 + 2 ^ m).Prime :=
  by omega
private theorem exists_45 (hm : 45 % 4 = 1) : ∃ m : ℕ, (45 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_46 (hm : 46 % 4 = 1) : ∃ m : ℕ, (46 + 2 ^ m).Prime :=
  by omega
private theorem exists_47 (hm : 47 % 4 = 1) : ∃ m : ℕ, (47 + 2 ^ m).Prime :=
  by omega
private theorem exists_48 (hm : 48 % 4 = 1) : ∃ m : ℕ, (48 + 2 ^ m).Prime :=
  by omega
private theorem exists_49 (hm : 49 % 4 = 1) : ∃ m : ℕ, (49 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_50 (hm : 50 % 4 = 1) : ∃ m : ℕ, (50 + 2 ^ m).Prime :=
  by omega
private theorem exists_51 (hm : 51 % 4 = 1) : ∃ m : ℕ, (51 + 2 ^ m).Prime :=
  by omega
private theorem exists_52 (hm : 52 % 4 = 1) : ∃ m : ℕ, (52 + 2 ^ m).Prime :=
  by omega
private theorem exists_53 (hm : 53 % 4 = 1) : ∃ m : ℕ, (53 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_54 (hm : 54 % 4 = 1) : ∃ m : ℕ, (54 + 2 ^ m).Prime :=
  by omega
private theorem exists_55 (hm : 55 % 4 = 1) : ∃ m : ℕ, (55 + 2 ^ m).Prime :=
  by omega
private theorem exists_56 (hm : 56 % 4 = 1) : ∃ m : ℕ, (56 + 2 ^ m).Prime :=
  by omega
private theorem exists_57 (hm : 57 % 4 = 1) : ∃ m : ℕ, (57 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_58 (hm : 58 % 4 = 1) : ∃ m : ℕ, (58 + 2 ^ m).Prime :=
  by omega
private theorem exists_59 (hm : 59 % 4 = 1) : ∃ m : ℕ, (59 + 2 ^ m).Prime :=
  by omega
private theorem exists_60 (hm : 60 % 4 = 1) : ∃ m : ℕ, (60 + 2 ^ m).Prime :=
  by omega
private theorem exists_61 (hm : 61 % 4 = 1) : ∃ m : ℕ, (61 + 2 ^ m).Prime :=
  ⟨8, by norm_num⟩
private theorem exists_62 (hm : 62 % 4 = 1) : ∃ m : ℕ, (62 + 2 ^ m).Prime :=
  by omega
private theorem exists_63 (hm : 63 % 4 = 1) : ∃ m : ℕ, (63 + 2 ^ m).Prime :=
  by omega
private theorem exists_64 (hm : 64 % 4 = 1) : ∃ m : ℕ, (64 + 2 ^ m).Prime :=
  by omega
private theorem exists_65 (hm : 65 % 4 = 1) : ∃ m : ℕ, (65 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_66 (hm : 66 % 4 = 1) : ∃ m : ℕ, (66 + 2 ^ m).Prime :=
  by omega
private theorem exists_67 (hm : 67 % 4 = 1) : ∃ m : ℕ, (67 + 2 ^ m).Prime :=
  by omega
private theorem exists_68 (hm : 68 % 4 = 1) : ∃ m : ℕ, (68 + 2 ^ m).Prime :=
  by omega
private theorem exists_69 (hm : 69 % 4 = 1) : ∃ m : ℕ, (69 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_70 (hm : 70 % 4 = 1) : ∃ m : ℕ, (70 + 2 ^ m).Prime :=
  by omega
private theorem exists_71 (hm : 71 % 4 = 1) : ∃ m : ℕ, (71 + 2 ^ m).Prime :=
  by omega
private theorem exists_72 (hm : 72 % 4 = 1) : ∃ m : ℕ, (72 + 2 ^ m).Prime :=
  by omega
private theorem exists_73 (hm : 73 % 4 = 1) : ∃ m : ℕ, (73 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_74 (hm : 74 % 4 = 1) : ∃ m : ℕ, (74 + 2 ^ m).Prime :=
  by omega
private theorem exists_75 (hm : 75 % 4 = 1) : ∃ m : ℕ, (75 + 2 ^ m).Prime :=
  by omega
private theorem exists_76 (hm : 76 % 4 = 1) : ∃ m : ℕ, (76 + 2 ^ m).Prime :=
  by omega
private theorem exists_77 (hm : 77 % 4 = 1) : ∃ m : ℕ, (77 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_78 (hm : 78 % 4 = 1) : ∃ m : ℕ, (78 + 2 ^ m).Prime :=
  by omega
private theorem exists_79 (hm : 79 % 4 = 1) : ∃ m : ℕ, (79 + 2 ^ m).Prime :=
  by omega
private theorem exists_80 (hm : 80 % 4 = 1) : ∃ m : ℕ, (80 + 2 ^ m).Prime :=
  by omega
private theorem exists_81 (hm : 81 % 4 = 1) : ∃ m : ℕ, (81 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_82 (hm : 82 % 4 = 1) : ∃ m : ℕ, (82 + 2 ^ m).Prime :=
  by omega
private theorem exists_83 (hm : 83 % 4 = 1) : ∃ m : ℕ, (83 + 2 ^ m).Prime :=
  by omega
private theorem exists_84 (hm : 84 % 4 = 1) : ∃ m : ℕ, (84 + 2 ^ m).Prime :=
  by omega
private theorem exists_85 (hm : 85 % 4 = 1) : ∃ m : ℕ, (85 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_86 (hm : 86 % 4 = 1) : ∃ m : ℕ, (86 + 2 ^ m).Prime :=
  by omega
private theorem exists_87 (hm : 87 % 4 = 1) : ∃ m : ℕ, (87 + 2 ^ m).Prime :=
  by omega
private theorem exists_88 (hm : 88 % 4 = 1) : ∃ m : ℕ, (88 + 2 ^ m).Prime :=
  by omega
private theorem exists_89 (hm : 89 % 4 = 1) : ∃ m : ℕ, (89 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_90 (hm : 90 % 4 = 1) : ∃ m : ℕ, (90 + 2 ^ m).Prime :=
  by omega
private theorem exists_91 (hm : 91 % 4 = 1) : ∃ m : ℕ, (91 + 2 ^ m).Prime :=
  by omega
private theorem exists_92 (hm : 92 % 4 = 1) : ∃ m : ℕ, (92 + 2 ^ m).Prime :=
  by omega
private theorem exists_93 (hm : 93 % 4 = 1) : ∃ m : ℕ, (93 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_94 (hm : 94 % 4 = 1) : ∃ m : ℕ, (94 + 2 ^ m).Prime :=
  by omega
private theorem exists_95 (hm : 95 % 4 = 1) : ∃ m : ℕ, (95 + 2 ^ m).Prime :=
  by omega
private theorem exists_96 (hm : 96 % 4 = 1) : ∃ m : ℕ, (96 + 2 ^ m).Prime :=
  by omega
private theorem exists_97 (hm : 97 % 4 = 1) : ∃ m : ℕ, (97 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_98 (hm : 98 % 4 = 1) : ∃ m : ℕ, (98 + 2 ^ m).Prime :=
  by omega
private theorem exists_99 (hm : 99 % 4 = 1) : ∃ m : ℕ, (99 + 2 ^ m).Prime :=
  by omega
private theorem exists_100 (hm : 100 % 4 = 1) : ∃ m : ℕ, (100 + 2 ^ m).Prime :=
  by omega
private theorem exists_101 (hm : 101 % 4 = 1) : ∃ m : ℕ, (101 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_102 (hm : 102 % 4 = 1) : ∃ m : ℕ, (102 + 2 ^ m).Prime :=
  by omega
private theorem exists_103 (hm : 103 % 4 = 1) : ∃ m : ℕ, (103 + 2 ^ m).Prime :=
  by omega
private theorem exists_104 (hm : 104 % 4 = 1) : ∃ m : ℕ, (104 + 2 ^ m).Prime :=
  by omega
private theorem exists_105 (hm : 105 % 4 = 1) : ∃ m : ℕ, (105 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_106 (hm : 106 % 4 = 1) : ∃ m : ℕ, (106 + 2 ^ m).Prime :=
  by omega
private theorem exists_107 (hm : 107 % 4 = 1) : ∃ m : ℕ, (107 + 2 ^ m).Prime :=
  by omega
private theorem exists_108 (hm : 108 % 4 = 1) : ∃ m : ℕ, (108 + 2 ^ m).Prime :=
  by omega
private theorem exists_109 (hm : 109 % 4 = 1) : ∃ m : ℕ, (109 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_110 (hm : 110 % 4 = 1) : ∃ m : ℕ, (110 + 2 ^ m).Prime :=
  by omega
private theorem exists_111 (hm : 111 % 4 = 1) : ∃ m : ℕ, (111 + 2 ^ m).Prime :=
  by omega
private theorem exists_112 (hm : 112 % 4 = 1) : ∃ m : ℕ, (112 + 2 ^ m).Prime :=
  by omega
private theorem exists_113 (hm : 113 % 4 = 1) : ∃ m : ℕ, (113 + 2 ^ m).Prime :=
  ⟨7, by norm_num⟩
private theorem exists_114 (hm : 114 % 4 = 1) : ∃ m : ℕ, (114 + 2 ^ m).Prime :=
  by omega
private theorem exists_115 (hm : 115 % 4 = 1) : ∃ m : ℕ, (115 + 2 ^ m).Prime :=
  by omega
private theorem exists_116 (hm : 116 % 4 = 1) : ∃ m : ℕ, (116 + 2 ^ m).Prime :=
  by omega
private theorem exists_117 (hm : 117 % 4 = 1) : ∃ m : ℕ, (117 + 2 ^ m).Prime :=
  ⟨5, by norm_num⟩
private theorem exists_118 (hm : 118 % 4 = 1) : ∃ m : ℕ, (118 + 2 ^ m).Prime :=
  by omega
private theorem exists_119 (hm : 119 % 4 = 1) : ∃ m : ℕ, (119 + 2 ^ m).Prime :=
  by omega
private theorem exists_120 (hm : 120 % 4 = 1) : ∃ m : ℕ, (120 + 2 ^ m).Prime :=
  by omega
private theorem exists_121 (hm : 121 % 4 = 1) : ∃ m : ℕ, (121 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_122 (hm : 122 % 4 = 1) : ∃ m : ℕ, (122 + 2 ^ m).Prime :=
  by omega
private theorem exists_123 (hm : 123 % 4 = 1) : ∃ m : ℕ, (123 + 2 ^ m).Prime :=
  by omega
private theorem exists_124 (hm : 124 % 4 = 1) : ∃ m : ℕ, (124 + 2 ^ m).Prime :=
  by omega
private theorem exists_125 (hm : 125 % 4 = 1) : ∃ m : ℕ, (125 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_126 (hm : 126 % 4 = 1) : ∃ m : ℕ, (126 + 2 ^ m).Prime :=
  by omega
private theorem exists_127 (hm : 127 % 4 = 1) : ∃ m : ℕ, (127 + 2 ^ m).Prime :=
  by omega
private theorem exists_128 (hm : 128 % 4 = 1) : ∃ m : ℕ, (128 + 2 ^ m).Prime :=
  by omega
private theorem exists_129 (hm : 129 % 4 = 1) : ∃ m : ℕ, (129 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_130 (hm : 130 % 4 = 1) : ∃ m : ℕ, (130 + 2 ^ m).Prime :=
  by omega
private theorem exists_131 (hm : 131 % 4 = 1) : ∃ m : ℕ, (131 + 2 ^ m).Prime :=
  by omega
private theorem exists_132 (hm : 132 % 4 = 1) : ∃ m : ℕ, (132 + 2 ^ m).Prime :=
  by omega
private theorem exists_133 (hm : 133 % 4 = 1) : ∃ m : ℕ, (133 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_134 (hm : 134 % 4 = 1) : ∃ m : ℕ, (134 + 2 ^ m).Prime :=
  by omega
private theorem exists_135 (hm : 135 % 4 = 1) : ∃ m : ℕ, (135 + 2 ^ m).Prime :=
  by omega
private theorem exists_136 (hm : 136 % 4 = 1) : ∃ m : ℕ, (136 + 2 ^ m).Prime :=
  by omega
private theorem exists_137 (hm : 137 % 4 = 1) : ∃ m : ℕ, (137 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_138 (hm : 138 % 4 = 1) : ∃ m : ℕ, (138 + 2 ^ m).Prime :=
  by omega
private theorem exists_139 (hm : 139 % 4 = 1) : ∃ m : ℕ, (139 + 2 ^ m).Prime :=
  by omega
private theorem exists_140 (hm : 140 % 4 = 1) : ∃ m : ℕ, (140 + 2 ^ m).Prime :=
  by omega
private theorem exists_141 (hm : 141 % 4 = 1) : ∃ m : ℕ, (141 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_142 (hm : 142 % 4 = 1) : ∃ m : ℕ, (142 + 2 ^ m).Prime :=
  by omega
private theorem exists_143 (hm : 143 % 4 = 1) : ∃ m : ℕ, (143 + 2 ^ m).Prime :=
  by omega
private theorem exists_144 (hm : 144 % 4 = 1) : ∃ m : ℕ, (144 + 2 ^ m).Prime :=
  by omega
private theorem exists_145 (hm : 145 % 4 = 1) : ∃ m : ℕ, (145 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_146 (hm : 146 % 4 = 1) : ∃ m : ℕ, (146 + 2 ^ m).Prime :=
  by omega
private theorem exists_147 (hm : 147 % 4 = 1) : ∃ m : ℕ, (147 + 2 ^ m).Prime :=
  by omega
private theorem exists_148 (hm : 148 % 4 = 1) : ∃ m : ℕ, (148 + 2 ^ m).Prime :=
  by omega
private theorem exists_149 (hm : 149 % 4 = 1) : ∃ m : ℕ, (149 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_150 (hm : 150 % 4 = 1) : ∃ m : ℕ, (150 + 2 ^ m).Prime :=
  by omega
private theorem exists_151 (hm : 151 % 4 = 1) : ∃ m : ℕ, (151 + 2 ^ m).Prime :=
  by omega
private theorem exists_152 (hm : 152 % 4 = 1) : ∃ m : ℕ, (152 + 2 ^ m).Prime :=
  by omega
private theorem exists_153 (hm : 153 % 4 = 1) : ∃ m : ℕ, (153 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_154 (hm : 154 % 4 = 1) : ∃ m : ℕ, (154 + 2 ^ m).Prime :=
  by omega
private theorem exists_155 (hm : 155 % 4 = 1) : ∃ m : ℕ, (155 + 2 ^ m).Prime :=
  by omega
private theorem exists_156 (hm : 156 % 4 = 1) : ∃ m : ℕ, (156 + 2 ^ m).Prime :=
  by omega
private theorem exists_157 (hm : 157 % 4 = 1) : ∃ m : ℕ, (157 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_158 (hm : 158 % 4 = 1) : ∃ m : ℕ, (158 + 2 ^ m).Prime :=
  by omega
private theorem exists_159 (hm : 159 % 4 = 1) : ∃ m : ℕ, (159 + 2 ^ m).Prime :=
  by omega
private theorem exists_160 (hm : 160 % 4 = 1) : ∃ m : ℕ, (160 + 2 ^ m).Prime :=
  by omega
private theorem exists_161 (hm : 161 % 4 = 1) : ∃ m : ℕ, (161 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_162 (hm : 162 % 4 = 1) : ∃ m : ℕ, (162 + 2 ^ m).Prime :=
  by omega
private theorem exists_163 (hm : 163 % 4 = 1) : ∃ m : ℕ, (163 + 2 ^ m).Prime :=
  by omega
private theorem exists_164 (hm : 164 % 4 = 1) : ∃ m : ℕ, (164 + 2 ^ m).Prime :=
  by omega
private theorem exists_165 (hm : 165 % 4 = 1) : ∃ m : ℕ, (165 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_166 (hm : 166 % 4 = 1) : ∃ m : ℕ, (166 + 2 ^ m).Prime :=
  by omega
private theorem exists_167 (hm : 167 % 4 = 1) : ∃ m : ℕ, (167 + 2 ^ m).Prime :=
  by omega
private theorem exists_168 (hm : 168 % 4 = 1) : ∃ m : ℕ, (168 + 2 ^ m).Prime :=
  by omega
private theorem exists_169 (hm : 169 % 4 = 1) : ∃ m : ℕ, (169 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_170 (hm : 170 % 4 = 1) : ∃ m : ℕ, (170 + 2 ^ m).Prime :=
  by omega
private theorem exists_171 (hm : 171 % 4 = 1) : ∃ m : ℕ, (171 + 2 ^ m).Prime :=
  by omega
private theorem exists_172 (hm : 172 % 4 = 1) : ∃ m : ℕ, (172 + 2 ^ m).Prime :=
  by omega
private theorem exists_173 (hm : 173 % 4 = 1) : ∃ m : ℕ, (173 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_174 (hm : 174 % 4 = 1) : ∃ m : ℕ, (174 + 2 ^ m).Prime :=
  by omega
private theorem exists_175 (hm : 175 % 4 = 1) : ∃ m : ℕ, (175 + 2 ^ m).Prime :=
  by omega
private theorem exists_176 (hm : 176 % 4 = 1) : ∃ m : ℕ, (176 + 2 ^ m).Prime :=
  by omega
private theorem exists_177 (hm : 177 % 4 = 1) : ∃ m : ℕ, (177 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_178 (hm : 178 % 4 = 1) : ∃ m : ℕ, (178 + 2 ^ m).Prime :=
  by omega
private theorem exists_179 (hm : 179 % 4 = 1) : ∃ m : ℕ, (179 + 2 ^ m).Prime :=
  by omega
private theorem exists_180 (hm : 180 % 4 = 1) : ∃ m : ℕ, (180 + 2 ^ m).Prime :=
  by omega
private theorem exists_181 (hm : 181 % 4 = 1) : ∃ m : ℕ, (181 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_182 (hm : 182 % 4 = 1) : ∃ m : ℕ, (182 + 2 ^ m).Prime :=
  by omega
private theorem exists_183 (hm : 183 % 4 = 1) : ∃ m : ℕ, (183 + 2 ^ m).Prime :=
  by omega
private theorem exists_184 (hm : 184 % 4 = 1) : ∃ m : ℕ, (184 + 2 ^ m).Prime :=
  by omega
private theorem exists_185 (hm : 185 % 4 = 1) : ∃ m : ℕ, (185 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_186 (hm : 186 % 4 = 1) : ∃ m : ℕ, (186 + 2 ^ m).Prime :=
  by omega
private theorem exists_187 (hm : 187 % 4 = 1) : ∃ m : ℕ, (187 + 2 ^ m).Prime :=
  by omega
private theorem exists_188 (hm : 188 % 4 = 1) : ∃ m : ℕ, (188 + 2 ^ m).Prime :=
  by omega
private theorem exists_189 (hm : 189 % 4 = 1) : ∃ m : ℕ, (189 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_190 (hm : 190 % 4 = 1) : ∃ m : ℕ, (190 + 2 ^ m).Prime :=
  by omega
private theorem exists_191 (hm : 191 % 4 = 1) : ∃ m : ℕ, (191 + 2 ^ m).Prime :=
  by omega
private theorem exists_192 (hm : 192 % 4 = 1) : ∃ m : ℕ, (192 + 2 ^ m).Prime :=
  by omega
private theorem exists_193 (hm : 193 % 4 = 1) : ∃ m : ℕ, (193 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_194 (hm : 194 % 4 = 1) : ∃ m : ℕ, (194 + 2 ^ m).Prime :=
  by omega
private theorem exists_195 (hm : 195 % 4 = 1) : ∃ m : ℕ, (195 + 2 ^ m).Prime :=
  by omega
private theorem exists_196 (hm : 196 % 4 = 1) : ∃ m : ℕ, (196 + 2 ^ m).Prime :=
  by omega
private theorem exists_197 (hm : 197 % 4 = 1) : ∃ m : ℕ, (197 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_198 (hm : 198 % 4 = 1) : ∃ m : ℕ, (198 + 2 ^ m).Prime :=
  by omega
private theorem exists_199 (hm : 199 % 4 = 1) : ∃ m : ℕ, (199 + 2 ^ m).Prime :=
  by omega
private theorem exists_200 (hm : 200 % 4 = 1) : ∃ m : ℕ, (200 + 2 ^ m).Prime :=
  by omega
private theorem exists_201 (hm : 201 % 4 = 1) : ∃ m : ℕ, (201 + 2 ^ m).Prime :=
  ⟨5, by norm_num⟩
private theorem exists_202 (hm : 202 % 4 = 1) : ∃ m : ℕ, (202 + 2 ^ m).Prime :=
  by omega
private theorem exists_203 (hm : 203 % 4 = 1) : ∃ m : ℕ, (203 + 2 ^ m).Prime :=
  by omega
private theorem exists_204 (hm : 204 % 4 = 1) : ∃ m : ℕ, (204 + 2 ^ m).Prime :=
  by omega
private theorem exists_205 (hm : 205 % 4 = 1) : ∃ m : ℕ, (205 + 2 ^ m).Prime :=
  ⟨6, by norm_num⟩
private theorem exists_206 (hm : 206 % 4 = 1) : ∃ m : ℕ, (206 + 2 ^ m).Prime :=
  by omega
private theorem exists_207 (hm : 207 % 4 = 1) : ∃ m : ℕ, (207 + 2 ^ m).Prime :=
  by omega
private theorem exists_208 (hm : 208 % 4 = 1) : ∃ m : ℕ, (208 + 2 ^ m).Prime :=
  by omega
private theorem exists_209 (hm : 209 % 4 = 1) : ∃ m : ℕ, (209 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_210 (hm : 210 % 4 = 1) : ∃ m : ℕ, (210 + 2 ^ m).Prime :=
  by omega
private theorem exists_211 (hm : 211 % 4 = 1) : ∃ m : ℕ, (211 + 2 ^ m).Prime :=
  by omega
private theorem exists_212 (hm : 212 % 4 = 1) : ∃ m : ℕ, (212 + 2 ^ m).Prime :=
  by omega
private theorem exists_213 (hm : 213 % 4 = 1) : ∃ m : ℕ, (213 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_214 (hm : 214 % 4 = 1) : ∃ m : ℕ, (214 + 2 ^ m).Prime :=
  by omega
private theorem exists_215 (hm : 215 % 4 = 1) : ∃ m : ℕ, (215 + 2 ^ m).Prime :=
  by omega
private theorem exists_216 (hm : 216 % 4 = 1) : ∃ m : ℕ, (216 + 2 ^ m).Prime :=
  by omega
private theorem exists_217 (hm : 217 % 4 = 1) : ∃ m : ℕ, (217 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_218 (hm : 218 % 4 = 1) : ∃ m : ℕ, (218 + 2 ^ m).Prime :=
  by omega
private theorem exists_219 (hm : 219 % 4 = 1) : ∃ m : ℕ, (219 + 2 ^ m).Prime :=
  by omega
private theorem exists_220 (hm : 220 % 4 = 1) : ∃ m : ℕ, (220 + 2 ^ m).Prime :=
  by omega
private theorem exists_221 (hm : 221 % 4 = 1) : ∃ m : ℕ, (221 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_222 (hm : 222 % 4 = 1) : ∃ m : ℕ, (222 + 2 ^ m).Prime :=
  by omega
private theorem exists_223 (hm : 223 % 4 = 1) : ∃ m : ℕ, (223 + 2 ^ m).Prime :=
  by omega
private theorem exists_224 (hm : 224 % 4 = 1) : ∃ m : ℕ, (224 + 2 ^ m).Prime :=
  by omega
private theorem exists_225 (hm : 225 % 4 = 1) : ∃ m : ℕ, (225 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_226 (hm : 226 % 4 = 1) : ∃ m : ℕ, (226 + 2 ^ m).Prime :=
  by omega
private theorem exists_227 (hm : 227 % 4 = 1) : ∃ m : ℕ, (227 + 2 ^ m).Prime :=
  by omega
private theorem exists_228 (hm : 228 % 4 = 1) : ∃ m : ℕ, (228 + 2 ^ m).Prime :=
  by omega
private theorem exists_229 (hm : 229 % 4 = 1) : ∃ m : ℕ, (229 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_230 (hm : 230 % 4 = 1) : ∃ m : ℕ, (230 + 2 ^ m).Prime :=
  by omega
private theorem exists_231 (hm : 231 % 4 = 1) : ∃ m : ℕ, (231 + 2 ^ m).Prime :=
  by omega
private theorem exists_232 (hm : 232 % 4 = 1) : ∃ m : ℕ, (232 + 2 ^ m).Prime :=
  by omega
private theorem exists_233 (hm : 233 % 4 = 1) : ∃ m : ℕ, (233 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_234 (hm : 234 % 4 = 1) : ∃ m : ℕ, (234 + 2 ^ m).Prime :=
  by omega
private theorem exists_235 (hm : 235 % 4 = 1) : ∃ m : ℕ, (235 + 2 ^ m).Prime :=
  by omega
private theorem exists_236 (hm : 236 % 4 = 1) : ∃ m : ℕ, (236 + 2 ^ m).Prime :=
  by omega
private theorem exists_237 (hm : 237 % 4 = 1) : ∃ m : ℕ, (237 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_238 (hm : 238 % 4 = 1) : ∃ m : ℕ, (238 + 2 ^ m).Prime :=
  by omega
private theorem exists_239 (hm : 239 % 4 = 1) : ∃ m : ℕ, (239 + 2 ^ m).Prime :=
  by omega
private theorem exists_240 (hm : 240 % 4 = 1) : ∃ m : ℕ, (240 + 2 ^ m).Prime :=
  by omega
private theorem exists_241 (hm : 241 % 4 = 1) : ∃ m : ℕ, (241 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_242 (hm : 242 % 4 = 1) : ∃ m : ℕ, (242 + 2 ^ m).Prime :=
  by omega
private theorem exists_243 (hm : 243 % 4 = 1) : ∃ m : ℕ, (243 + 2 ^ m).Prime :=
  by omega
private theorem exists_244 (hm : 244 % 4 = 1) : ∃ m : ℕ, (244 + 2 ^ m).Prime :=
  by omega
private theorem exists_245 (hm : 245 % 4 = 1) : ∃ m : ℕ, (245 + 2 ^ m).Prime :=
  ⟨5, by norm_num⟩
private theorem exists_246 (hm : 246 % 4 = 1) : ∃ m : ℕ, (246 + 2 ^ m).Prime :=
  by omega
private theorem exists_247 (hm : 247 % 4 = 1) : ∃ m : ℕ, (247 + 2 ^ m).Prime :=
  by omega
private theorem exists_248 (hm : 248 % 4 = 1) : ∃ m : ℕ, (248 + 2 ^ m).Prime :=
  by omega
private theorem exists_249 (hm : 249 % 4 = 1) : ∃ m : ℕ, (249 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_250 (hm : 250 % 4 = 1) : ∃ m : ℕ, (250 + 2 ^ m).Prime :=
  by omega
private theorem exists_251 (hm : 251 % 4 = 1) : ∃ m : ℕ, (251 + 2 ^ m).Prime :=
  by omega
private theorem exists_252 (hm : 252 % 4 = 1) : ∃ m : ℕ, (252 + 2 ^ m).Prime :=
  by omega
private theorem exists_253 (hm : 253 % 4 = 1) : ∃ m : ℕ, (253 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_254 (hm : 254 % 4 = 1) : ∃ m : ℕ, (254 + 2 ^ m).Prime :=
  by omega
private theorem exists_255 (hm : 255 % 4 = 1) : ∃ m : ℕ, (255 + 2 ^ m).Prime :=
  by omega
private theorem exists_256 (hm : 256 % 4 = 1) : ∃ m : ℕ, (256 + 2 ^ m).Prime :=
  by omega
private theorem exists_257 (hm : 257 % 4 = 1) : ∃ m : ℕ, (257 + 2 ^ m).Prime :=
  ⟨9, by norm_num⟩
private theorem exists_258 (hm : 258 % 4 = 1) : ∃ m : ℕ, (258 + 2 ^ m).Prime :=
  by omega
private theorem exists_259 (hm : 259 % 4 = 1) : ∃ m : ℕ, (259 + 2 ^ m).Prime :=
  by omega
private theorem exists_260 (hm : 260 % 4 = 1) : ∃ m : ℕ, (260 + 2 ^ m).Prime :=
  by omega
private theorem exists_261 (hm : 261 % 4 = 1) : ∃ m : ℕ, (261 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_262 (hm : 262 % 4 = 1) : ∃ m : ℕ, (262 + 2 ^ m).Prime :=
  by omega
private theorem exists_263 (hm : 263 % 4 = 1) : ∃ m : ℕ, (263 + 2 ^ m).Prime :=
  by omega
private theorem exists_264 (hm : 264 % 4 = 1) : ∃ m : ℕ, (264 + 2 ^ m).Prime :=
  by omega
private theorem exists_265 (hm : 265 % 4 = 1) : ∃ m : ℕ, (265 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_266 (hm : 266 % 4 = 1) : ∃ m : ℕ, (266 + 2 ^ m).Prime :=
  by omega
private theorem exists_267 (hm : 267 % 4 = 1) : ∃ m : ℕ, (267 + 2 ^ m).Prime :=
  by omega
private theorem exists_268 (hm : 268 % 4 = 1) : ∃ m : ℕ, (268 + 2 ^ m).Prime :=
  by omega
private theorem exists_269 (hm : 269 % 4 = 1) : ∃ m : ℕ, (269 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_270 (hm : 270 % 4 = 1) : ∃ m : ℕ, (270 + 2 ^ m).Prime :=
  by omega
private theorem exists_271 (hm : 271 % 4 = 1) : ∃ m : ℕ, (271 + 2 ^ m).Prime :=
  by omega
private theorem exists_272 (hm : 272 % 4 = 1) : ∃ m : ℕ, (272 + 2 ^ m).Prime :=
  by omega
private theorem exists_273 (hm : 273 % 4 = 1) : ∃ m : ℕ, (273 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_274 (hm : 274 % 4 = 1) : ∃ m : ℕ, (274 + 2 ^ m).Prime :=
  by omega
private theorem exists_275 (hm : 275 % 4 = 1) : ∃ m : ℕ, (275 + 2 ^ m).Prime :=
  by omega
private theorem exists_276 (hm : 276 % 4 = 1) : ∃ m : ℕ, (276 + 2 ^ m).Prime :=
  by omega
private theorem exists_277 (hm : 277 % 4 = 1) : ∃ m : ℕ, (277 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_278 (hm : 278 % 4 = 1) : ∃ m : ℕ, (278 + 2 ^ m).Prime :=
  by omega
private theorem exists_279 (hm : 279 % 4 = 1) : ∃ m : ℕ, (279 + 2 ^ m).Prime :=
  by omega
private theorem exists_280 (hm : 280 % 4 = 1) : ∃ m : ℕ, (280 + 2 ^ m).Prime :=
  by omega
private theorem exists_281 (hm : 281 % 4 = 1) : ∃ m : ℕ, (281 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_282 (hm : 282 % 4 = 1) : ∃ m : ℕ, (282 + 2 ^ m).Prime :=
  by omega
private theorem exists_283 (hm : 283 % 4 = 1) : ∃ m : ℕ, (283 + 2 ^ m).Prime :=
  by omega
private theorem exists_284 (hm : 284 % 4 = 1) : ∃ m : ℕ, (284 + 2 ^ m).Prime :=
  by omega
private theorem exists_285 (hm : 285 % 4 = 1) : ∃ m : ℕ, (285 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_286 (hm : 286 % 4 = 1) : ∃ m : ℕ, (286 + 2 ^ m).Prime :=
  by omega
private theorem exists_287 (hm : 287 % 4 = 1) : ∃ m : ℕ, (287 + 2 ^ m).Prime :=
  by omega
private theorem exists_288 (hm : 288 % 4 = 1) : ∃ m : ℕ, (288 + 2 ^ m).Prime :=
  by omega
private theorem exists_289 (hm : 289 % 4 = 1) : ∃ m : ℕ, (289 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_290 (hm : 290 % 4 = 1) : ∃ m : ℕ, (290 + 2 ^ m).Prime :=
  by omega
private theorem exists_291 (hm : 291 % 4 = 1) : ∃ m : ℕ, (291 + 2 ^ m).Prime :=
  by omega
private theorem exists_292 (hm : 292 % 4 = 1) : ∃ m : ℕ, (292 + 2 ^ m).Prime :=
  by omega
private theorem exists_293 (hm : 293 % 4 = 1) : ∃ m : ℕ, (293 + 2 ^ m).Prime :=
  ⟨7, by norm_num⟩
private theorem exists_294 (hm : 294 % 4 = 1) : ∃ m : ℕ, (294 + 2 ^ m).Prime :=
  by omega
private theorem exists_295 (hm : 295 % 4 = 1) : ∃ m : ℕ, (295 + 2 ^ m).Prime :=
  by omega
private theorem exists_296 (hm : 296 % 4 = 1) : ∃ m : ℕ, (296 + 2 ^ m).Prime :=
  by omega
private theorem exists_297 (hm : 297 % 4 = 1) : ∃ m : ℕ, (297 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_298 (hm : 298 % 4 = 1) : ∃ m : ℕ, (298 + 2 ^ m).Prime :=
  by omega
private theorem exists_299 (hm : 299 % 4 = 1) : ∃ m : ℕ, (299 + 2 ^ m).Prime :=
  by omega
private theorem exists_300 (hm : 300 % 4 = 1) : ∃ m : ℕ, (300 + 2 ^ m).Prime :=
  by omega
private theorem exists_301 (hm : 301 % 4 = 1) : ∃ m : ℕ, (301 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_302 (hm : 302 % 4 = 1) : ∃ m : ℕ, (302 + 2 ^ m).Prime :=
  by omega
private theorem exists_303 (hm : 303 % 4 = 1) : ∃ m : ℕ, (303 + 2 ^ m).Prime :=
  by omega
private theorem exists_304 (hm : 304 % 4 = 1) : ∃ m : ℕ, (304 + 2 ^ m).Prime :=
  by omega
private theorem exists_305 (hm : 305 % 4 = 1) : ∃ m : ℕ, (305 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_306 (hm : 306 % 4 = 1) : ∃ m : ℕ, (306 + 2 ^ m).Prime :=
  by omega
private theorem exists_307 (hm : 307 % 4 = 1) : ∃ m : ℕ, (307 + 2 ^ m).Prime :=
  by omega
private theorem exists_308 (hm : 308 % 4 = 1) : ∃ m : ℕ, (308 + 2 ^ m).Prime :=
  by omega
private theorem exists_309 (hm : 309 % 4 = 1) : ∃ m : ℕ, (309 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_310 (hm : 310 % 4 = 1) : ∃ m : ℕ, (310 + 2 ^ m).Prime :=
  by omega
private theorem exists_311 (hm : 311 % 4 = 1) : ∃ m : ℕ, (311 + 2 ^ m).Prime :=
  by omega
private theorem exists_312 (hm : 312 % 4 = 1) : ∃ m : ℕ, (312 + 2 ^ m).Prime :=
  by omega
private theorem exists_313 (hm : 313 % 4 = 1) : ∃ m : ℕ, (313 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_314 (hm : 314 % 4 = 1) : ∃ m : ℕ, (314 + 2 ^ m).Prime :=
  by omega
private theorem exists_315 (hm : 315 % 4 = 1) : ∃ m : ℕ, (315 + 2 ^ m).Prime :=
  by omega
private theorem exists_316 (hm : 316 % 4 = 1) : ∃ m : ℕ, (316 + 2 ^ m).Prime :=
  by omega
private theorem exists_317 (hm : 317 % 4 = 1) : ∃ m : ℕ, (317 + 2 ^ m).Prime :=
  ⟨5, by norm_num⟩
private theorem exists_318 (hm : 318 % 4 = 1) : ∃ m : ℕ, (318 + 2 ^ m).Prime :=
  by omega
private theorem exists_319 (hm : 319 % 4 = 1) : ∃ m : ℕ, (319 + 2 ^ m).Prime :=
  by omega
private theorem exists_320 (hm : 320 % 4 = 1) : ∃ m : ℕ, (320 + 2 ^ m).Prime :=
  by omega
private theorem exists_321 (hm : 321 % 4 = 1) : ∃ m : ℕ, (321 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_322 (hm : 322 % 4 = 1) : ∃ m : ℕ, (322 + 2 ^ m).Prime :=
  by omega
private theorem exists_323 (hm : 323 % 4 = 1) : ∃ m : ℕ, (323 + 2 ^ m).Prime :=
  by omega
private theorem exists_324 (hm : 324 % 4 = 1) : ∃ m : ℕ, (324 + 2 ^ m).Prime :=
  by omega
private theorem exists_325 (hm : 325 % 4 = 1) : ∃ m : ℕ, (325 + 2 ^ m).Prime :=
  ⟨6, by norm_num⟩
private theorem exists_326 (hm : 326 % 4 = 1) : ∃ m : ℕ, (326 + 2 ^ m).Prime :=
  by omega
private theorem exists_327 (hm : 327 % 4 = 1) : ∃ m : ℕ, (327 + 2 ^ m).Prime :=
  by omega
private theorem exists_328 (hm : 328 % 4 = 1) : ∃ m : ℕ, (328 + 2 ^ m).Prime :=
  by omega
private theorem exists_329 (hm : 329 % 4 = 1) : ∃ m : ℕ, (329 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_330 (hm : 330 % 4 = 1) : ∃ m : ℕ, (330 + 2 ^ m).Prime :=
  by omega
private theorem exists_331 (hm : 331 % 4 = 1) : ∃ m : ℕ, (331 + 2 ^ m).Prime :=
  by omega
private theorem exists_332 (hm : 332 % 4 = 1) : ∃ m : ℕ, (332 + 2 ^ m).Prime :=
  by omega
private theorem exists_333 (hm : 333 % 4 = 1) : ∃ m : ℕ, (333 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_334 (hm : 334 % 4 = 1) : ∃ m : ℕ, (334 + 2 ^ m).Prime :=
  by omega
private theorem exists_335 (hm : 335 % 4 = 1) : ∃ m : ℕ, (335 + 2 ^ m).Prime :=
  by omega
private theorem exists_336 (hm : 336 % 4 = 1) : ∃ m : ℕ, (336 + 2 ^ m).Prime :=
  by omega
private theorem exists_337 (hm : 337 % 4 = 1) : ∃ m : ℕ, (337 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_338 (hm : 338 % 4 = 1) : ∃ m : ℕ, (338 + 2 ^ m).Prime :=
  by omega
private theorem exists_339 (hm : 339 % 4 = 1) : ∃ m : ℕ, (339 + 2 ^ m).Prime :=
  by omega
private theorem exists_340 (hm : 340 % 4 = 1) : ∃ m : ℕ, (340 + 2 ^ m).Prime :=
  by omega
private theorem exists_341 (hm : 341 % 4 = 1) : ∃ m : ℕ, (341 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_342 (hm : 342 % 4 = 1) : ∃ m : ℕ, (342 + 2 ^ m).Prime :=
  by omega
private theorem exists_343 (hm : 343 % 4 = 1) : ∃ m : ℕ, (343 + 2 ^ m).Prime :=
  by omega
private theorem exists_344 (hm : 344 % 4 = 1) : ∃ m : ℕ, (344 + 2 ^ m).Prime :=
  by omega
private theorem exists_345 (hm : 345 % 4 = 1) : ∃ m : ℕ, (345 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_346 (hm : 346 % 4 = 1) : ∃ m : ℕ, (346 + 2 ^ m).Prime :=
  by omega
private theorem exists_347 (hm : 347 % 4 = 1) : ∃ m : ℕ, (347 + 2 ^ m).Prime :=
  by omega
private theorem exists_348 (hm : 348 % 4 = 1) : ∃ m : ℕ, (348 + 2 ^ m).Prime :=
  by omega
private theorem exists_349 (hm : 349 % 4 = 1) : ∃ m : ℕ, (349 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_350 (hm : 350 % 4 = 1) : ∃ m : ℕ, (350 + 2 ^ m).Prime :=
  by omega
private theorem exists_351 (hm : 351 % 4 = 1) : ∃ m : ℕ, (351 + 2 ^ m).Prime :=
  by omega
private theorem exists_352 (hm : 352 % 4 = 1) : ∃ m : ℕ, (352 + 2 ^ m).Prime :=
  by omega
private theorem exists_353 (hm : 353 % 4 = 1) : ∃ m : ℕ, (353 + 2 ^ m).Prime :=
  ⟨27, by convert (lucas_prime 134218081 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 31069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)) using 1; norm_num⟩
private theorem exists_354 (hm : 354 % 4 = 1) : ∃ m : ℕ, (354 + 2 ^ m).Prime :=
  by omega
private theorem exists_355 (hm : 355 % 4 = 1) : ∃ m : ℕ, (355 + 2 ^ m).Prime :=
  by omega
private theorem exists_356 (hm : 356 % 4 = 1) : ∃ m : ℕ, (356 + 2 ^ m).Prime :=
  by omega
private theorem exists_357 (hm : 357 % 4 = 1) : ∃ m : ℕ, (357 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_358 (hm : 358 % 4 = 1) : ∃ m : ℕ, (358 + 2 ^ m).Prime :=
  by omega
private theorem exists_359 (hm : 359 % 4 = 1) : ∃ m : ℕ, (359 + 2 ^ m).Prime :=
  by omega
private theorem exists_360 (hm : 360 % 4 = 1) : ∃ m : ℕ, (360 + 2 ^ m).Prime :=
  by omega
private theorem exists_361 (hm : 361 % 4 = 1) : ∃ m : ℕ, (361 + 2 ^ m).Prime :=
  ⟨8, by norm_num⟩
private theorem exists_362 (hm : 362 % 4 = 1) : ∃ m : ℕ, (362 + 2 ^ m).Prime :=
  by omega
private theorem exists_363 (hm : 363 % 4 = 1) : ∃ m : ℕ, (363 + 2 ^ m).Prime :=
  by omega
private theorem exists_364 (hm : 364 % 4 = 1) : ∃ m : ℕ, (364 + 2 ^ m).Prime :=
  by omega
private theorem exists_365 (hm : 365 % 4 = 1) : ∃ m : ℕ, (365 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_366 (hm : 366 % 4 = 1) : ∃ m : ℕ, (366 + 2 ^ m).Prime :=
  by omega
private theorem exists_367 (hm : 367 % 4 = 1) : ∃ m : ℕ, (367 + 2 ^ m).Prime :=
  by omega
private theorem exists_368 (hm : 368 % 4 = 1) : ∃ m : ℕ, (368 + 2 ^ m).Prime :=
  by omega
private theorem exists_369 (hm : 369 % 4 = 1) : ∃ m : ℕ, (369 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_370 (hm : 370 % 4 = 1) : ∃ m : ℕ, (370 + 2 ^ m).Prime :=
  by omega
private theorem exists_371 (hm : 371 % 4 = 1) : ∃ m : ℕ, (371 + 2 ^ m).Prime :=
  by omega
private theorem exists_372 (hm : 372 % 4 = 1) : ∃ m : ℕ, (372 + 2 ^ m).Prime :=
  by omega
private theorem exists_373 (hm : 373 % 4 = 1) : ∃ m : ℕ, (373 + 2 ^ m).Prime :=
  ⟨4, by norm_num⟩
private theorem exists_374 (hm : 374 % 4 = 1) : ∃ m : ℕ, (374 + 2 ^ m).Prime :=
  by omega
private theorem exists_375 (hm : 375 % 4 = 1) : ∃ m : ℕ, (375 + 2 ^ m).Prime :=
  by omega
private theorem exists_376 (hm : 376 % 4 = 1) : ∃ m : ℕ, (376 + 2 ^ m).Prime :=
  by omega
private theorem exists_377 (hm : 377 % 4 = 1) : ∃ m : ℕ, (377 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_378 (hm : 378 % 4 = 1) : ∃ m : ℕ, (378 + 2 ^ m).Prime :=
  by omega
private theorem exists_379 (hm : 379 % 4 = 1) : ∃ m : ℕ, (379 + 2 ^ m).Prime :=
  by omega
private theorem exists_380 (hm : 380 % 4 = 1) : ∃ m : ℕ, (380 + 2 ^ m).Prime :=
  by omega
private theorem exists_381 (hm : 381 % 4 = 1) : ∃ m : ℕ, (381 + 2 ^ m).Prime :=
  ⟨1, by norm_num⟩
private theorem exists_382 (hm : 382 % 4 = 1) : ∃ m : ℕ, (382 + 2 ^ m).Prime :=
  by omega
private theorem exists_383 (hm : 383 % 4 = 1) : ∃ m : ℕ, (383 + 2 ^ m).Prime :=
  by omega
private theorem exists_384 (hm : 384 % 4 = 1) : ∃ m : ℕ, (384 + 2 ^ m).Prime :=
  by omega
private theorem exists_385 (hm : 385 % 4 = 1) : ∃ m : ℕ, (385 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_386 (hm : 386 % 4 = 1) : ∃ m : ℕ, (386 + 2 ^ m).Prime :=
  by omega
private theorem exists_387 (hm : 387 % 4 = 1) : ∃ m : ℕ, (387 + 2 ^ m).Prime :=
  by omega
private theorem exists_388 (hm : 388 % 4 = 1) : ∃ m : ℕ, (388 + 2 ^ m).Prime :=
  by omega
private theorem exists_389 (hm : 389 % 4 = 1) : ∃ m : ℕ, (389 + 2 ^ m).Prime :=
  ⟨3, by norm_num⟩
private theorem exists_390 (hm : 390 % 4 = 1) : ∃ m : ℕ, (390 + 2 ^ m).Prime :=
  by omega
private theorem exists_391 (hm : 391 % 4 = 1) : ∃ m : ℕ, (391 + 2 ^ m).Prime :=
  by omega
private theorem exists_392 (hm : 392 % 4 = 1) : ∃ m : ℕ, (392 + 2 ^ m).Prime :=
  by omega
private theorem exists_393 (hm : 393 % 4 = 1) : ∃ m : ℕ, (393 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_394 (hm : 394 % 4 = 1) : ∃ m : ℕ, (394 + 2 ^ m).Prime :=
  by omega
private theorem exists_395 (hm : 395 % 4 = 1) : ∃ m : ℕ, (395 + 2 ^ m).Prime :=
  by omega
private theorem exists_396 (hm : 396 % 4 = 1) : ∃ m : ℕ, (396 + 2 ^ m).Prime :=
  by omega
private theorem exists_397 (hm : 397 % 4 = 1) : ∃ m : ℕ, (397 + 2 ^ m).Prime :=
  ⟨2, by norm_num⟩
private theorem exists_398 (hm : 398 % 4 = 1) : ∃ m : ℕ, (398 + 2 ^ m).Prime :=
  by omega
private theorem exists_399 (hm : 399 % 4 = 1) : ∃ m : ℕ, (399 + 2 ^ m).Prime :=
  by omega
private theorem exists_400 (hm : 400 % 4 = 1) : ∃ m : ℕ, (400 + 2 ^ m).Prime :=
  by omega
private theorem exists_block_0_19 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 19) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_0 hm
  · exact exists_1 hm
  · exact exists_2 hm
  · exact exists_3 hm
  · exact exists_4 hm
  · exact exists_5 hm
  · exact exists_6 hm
  · exact exists_7 hm
  · exact exists_8 hm
  · exact exists_9 hm
  · exact exists_10 hm
  · exact exists_11 hm
  · exact exists_12 hm
  · exact exists_13 hm
  · exact exists_14 hm
  · exact exists_15 hm
  · exact exists_16 hm
  · exact exists_17 hm
  · exact exists_18 hm
  · exact exists_19 hm
private theorem exists_block_20_39 (k : ℕ) (hlo : 20 ≤ k) (hhi : k ≤ 39) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_20 hm
  · exact exists_21 hm
  · exact exists_22 hm
  · exact exists_23 hm
  · exact exists_24 hm
  · exact exists_25 hm
  · exact exists_26 hm
  · exact exists_27 hm
  · exact exists_28 hm
  · exact exists_29 hm
  · exact exists_30 hm
  · exact exists_31 hm
  · exact exists_32 hm
  · exact exists_33 hm
  · exact exists_34 hm
  · exact exists_35 hm
  · exact exists_36 hm
  · exact exists_37 hm
  · exact exists_38 hm
  · exact exists_39 hm
private theorem exists_block_40_59 (k : ℕ) (hlo : 40 ≤ k) (hhi : k ≤ 59) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_40 hm
  · exact exists_41 hm
  · exact exists_42 hm
  · exact exists_43 hm
  · exact exists_44 hm
  · exact exists_45 hm
  · exact exists_46 hm
  · exact exists_47 hm
  · exact exists_48 hm
  · exact exists_49 hm
  · exact exists_50 hm
  · exact exists_51 hm
  · exact exists_52 hm
  · exact exists_53 hm
  · exact exists_54 hm
  · exact exists_55 hm
  · exact exists_56 hm
  · exact exists_57 hm
  · exact exists_58 hm
  · exact exists_59 hm
private theorem exists_block_60_79 (k : ℕ) (hlo : 60 ≤ k) (hhi : k ≤ 79) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_60 hm
  · exact exists_61 hm
  · exact exists_62 hm
  · exact exists_63 hm
  · exact exists_64 hm
  · exact exists_65 hm
  · exact exists_66 hm
  · exact exists_67 hm
  · exact exists_68 hm
  · exact exists_69 hm
  · exact exists_70 hm
  · exact exists_71 hm
  · exact exists_72 hm
  · exact exists_73 hm
  · exact exists_74 hm
  · exact exists_75 hm
  · exact exists_76 hm
  · exact exists_77 hm
  · exact exists_78 hm
  · exact exists_79 hm
private theorem exists_block_80_99 (k : ℕ) (hlo : 80 ≤ k) (hhi : k ≤ 99) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_80 hm
  · exact exists_81 hm
  · exact exists_82 hm
  · exact exists_83 hm
  · exact exists_84 hm
  · exact exists_85 hm
  · exact exists_86 hm
  · exact exists_87 hm
  · exact exists_88 hm
  · exact exists_89 hm
  · exact exists_90 hm
  · exact exists_91 hm
  · exact exists_92 hm
  · exact exists_93 hm
  · exact exists_94 hm
  · exact exists_95 hm
  · exact exists_96 hm
  · exact exists_97 hm
  · exact exists_98 hm
  · exact exists_99 hm
private theorem exists_block_100_119 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 119) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_100 hm
  · exact exists_101 hm
  · exact exists_102 hm
  · exact exists_103 hm
  · exact exists_104 hm
  · exact exists_105 hm
  · exact exists_106 hm
  · exact exists_107 hm
  · exact exists_108 hm
  · exact exists_109 hm
  · exact exists_110 hm
  · exact exists_111 hm
  · exact exists_112 hm
  · exact exists_113 hm
  · exact exists_114 hm
  · exact exists_115 hm
  · exact exists_116 hm
  · exact exists_117 hm
  · exact exists_118 hm
  · exact exists_119 hm
private theorem exists_block_120_139 (k : ℕ) (hlo : 120 ≤ k) (hhi : k ≤ 139) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_120 hm
  · exact exists_121 hm
  · exact exists_122 hm
  · exact exists_123 hm
  · exact exists_124 hm
  · exact exists_125 hm
  · exact exists_126 hm
  · exact exists_127 hm
  · exact exists_128 hm
  · exact exists_129 hm
  · exact exists_130 hm
  · exact exists_131 hm
  · exact exists_132 hm
  · exact exists_133 hm
  · exact exists_134 hm
  · exact exists_135 hm
  · exact exists_136 hm
  · exact exists_137 hm
  · exact exists_138 hm
  · exact exists_139 hm
private theorem exists_block_140_159 (k : ℕ) (hlo : 140 ≤ k) (hhi : k ≤ 159) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_140 hm
  · exact exists_141 hm
  · exact exists_142 hm
  · exact exists_143 hm
  · exact exists_144 hm
  · exact exists_145 hm
  · exact exists_146 hm
  · exact exists_147 hm
  · exact exists_148 hm
  · exact exists_149 hm
  · exact exists_150 hm
  · exact exists_151 hm
  · exact exists_152 hm
  · exact exists_153 hm
  · exact exists_154 hm
  · exact exists_155 hm
  · exact exists_156 hm
  · exact exists_157 hm
  · exact exists_158 hm
  · exact exists_159 hm
private theorem exists_block_160_179 (k : ℕ) (hlo : 160 ≤ k) (hhi : k ≤ 179) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_160 hm
  · exact exists_161 hm
  · exact exists_162 hm
  · exact exists_163 hm
  · exact exists_164 hm
  · exact exists_165 hm
  · exact exists_166 hm
  · exact exists_167 hm
  · exact exists_168 hm
  · exact exists_169 hm
  · exact exists_170 hm
  · exact exists_171 hm
  · exact exists_172 hm
  · exact exists_173 hm
  · exact exists_174 hm
  · exact exists_175 hm
  · exact exists_176 hm
  · exact exists_177 hm
  · exact exists_178 hm
  · exact exists_179 hm
private theorem exists_block_180_199 (k : ℕ) (hlo : 180 ≤ k) (hhi : k ≤ 199) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_180 hm
  · exact exists_181 hm
  · exact exists_182 hm
  · exact exists_183 hm
  · exact exists_184 hm
  · exact exists_185 hm
  · exact exists_186 hm
  · exact exists_187 hm
  · exact exists_188 hm
  · exact exists_189 hm
  · exact exists_190 hm
  · exact exists_191 hm
  · exact exists_192 hm
  · exact exists_193 hm
  · exact exists_194 hm
  · exact exists_195 hm
  · exact exists_196 hm
  · exact exists_197 hm
  · exact exists_198 hm
  · exact exists_199 hm
private theorem exists_block_200_219 (k : ℕ) (hlo : 200 ≤ k) (hhi : k ≤ 219) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_200 hm
  · exact exists_201 hm
  · exact exists_202 hm
  · exact exists_203 hm
  · exact exists_204 hm
  · exact exists_205 hm
  · exact exists_206 hm
  · exact exists_207 hm
  · exact exists_208 hm
  · exact exists_209 hm
  · exact exists_210 hm
  · exact exists_211 hm
  · exact exists_212 hm
  · exact exists_213 hm
  · exact exists_214 hm
  · exact exists_215 hm
  · exact exists_216 hm
  · exact exists_217 hm
  · exact exists_218 hm
  · exact exists_219 hm
private theorem exists_block_220_239 (k : ℕ) (hlo : 220 ≤ k) (hhi : k ≤ 239) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_220 hm
  · exact exists_221 hm
  · exact exists_222 hm
  · exact exists_223 hm
  · exact exists_224 hm
  · exact exists_225 hm
  · exact exists_226 hm
  · exact exists_227 hm
  · exact exists_228 hm
  · exact exists_229 hm
  · exact exists_230 hm
  · exact exists_231 hm
  · exact exists_232 hm
  · exact exists_233 hm
  · exact exists_234 hm
  · exact exists_235 hm
  · exact exists_236 hm
  · exact exists_237 hm
  · exact exists_238 hm
  · exact exists_239 hm
private theorem exists_block_240_259 (k : ℕ) (hlo : 240 ≤ k) (hhi : k ≤ 259) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_240 hm
  · exact exists_241 hm
  · exact exists_242 hm
  · exact exists_243 hm
  · exact exists_244 hm
  · exact exists_245 hm
  · exact exists_246 hm
  · exact exists_247 hm
  · exact exists_248 hm
  · exact exists_249 hm
  · exact exists_250 hm
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
private theorem exists_block_260_279 (k : ℕ) (hlo : 260 ≤ k) (hhi : k ≤ 279) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_260 hm
  · exact exists_261 hm
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
private theorem exists_block_280_299 (k : ℕ) (hlo : 280 ≤ k) (hhi : k ≤ 299) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_280 hm
  · exact exists_281 hm
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
private theorem exists_block_300_319 (k : ℕ) (hlo : 300 ≤ k) (hhi : k ≤ 319) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_300 hm
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm
  · exact exists_304 hm
  · exact exists_305 hm
  · exact exists_306 hm
  · exact exists_307 hm
  · exact exists_308 hm
  · exact exists_309 hm
  · exact exists_310 hm
  · exact exists_311 hm
  · exact exists_312 hm
  · exact exists_313 hm
  · exact exists_314 hm
  · exact exists_315 hm
  · exact exists_316 hm
  · exact exists_317 hm
  · exact exists_318 hm
  · exact exists_319 hm
private theorem exists_block_320_339 (k : ℕ) (hlo : 320 ≤ k) (hhi : k ≤ 339) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_320 hm
  · exact exists_321 hm
  · exact exists_322 hm
  · exact exists_323 hm
  · exact exists_324 hm
  · exact exists_325 hm
  · exact exists_326 hm
  · exact exists_327 hm
  · exact exists_328 hm
  · exact exists_329 hm
  · exact exists_330 hm
  · exact exists_331 hm
  · exact exists_332 hm
  · exact exists_333 hm
  · exact exists_334 hm
  · exact exists_335 hm
  · exact exists_336 hm
  · exact exists_337 hm
  · exact exists_338 hm
  · exact exists_339 hm
private theorem exists_block_340_359 (k : ℕ) (hlo : 340 ≤ k) (hhi : k ≤ 359) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_340 hm
  · exact exists_341 hm
  · exact exists_342 hm
  · exact exists_343 hm
  · exact exists_344 hm
  · exact exists_345 hm
  · exact exists_346 hm
  · exact exists_347 hm
  · exact exists_348 hm
  · exact exists_349 hm
  · exact exists_350 hm
  · exact exists_351 hm
  · exact exists_352 hm
  · exact exists_353 hm
  · exact exists_354 hm
  · exact exists_355 hm
  · exact exists_356 hm
  · exact exists_357 hm
  · exact exists_358 hm
  · exact exists_359 hm
private theorem exists_block_360_379 (k : ℕ) (hlo : 360 ≤ k) (hhi : k ≤ 379) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_360 hm
  · exact exists_361 hm
  · exact exists_362 hm
  · exact exists_363 hm
  · exact exists_364 hm
  · exact exists_365 hm
  · exact exists_366 hm
  · exact exists_367 hm
  · exact exists_368 hm
  · exact exists_369 hm
  · exact exists_370 hm
  · exact exists_371 hm
  · exact exists_372 hm
  · exact exists_373 hm
  · exact exists_374 hm
  · exact exists_375 hm
  · exact exists_376 hm
  · exact exists_377 hm
  · exact exists_378 hm
  · exact exists_379 hm
private theorem exists_block_380_399 (k : ℕ) (hlo : 380 ≤ k) (hhi : k ≤ 399) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_380 hm
  · exact exists_381 hm
  · exact exists_382 hm
  · exact exists_383 hm
  · exact exists_384 hm
  · exact exists_385 hm
  · exact exists_386 hm
  · exact exists_387 hm
  · exact exists_388 hm
  · exact exists_389 hm
  · exact exists_390 hm
  · exact exists_391 hm
  · exact exists_392 hm
  · exact exists_393 hm
  · exact exists_394 hm
  · exact exists_395 hm
  · exact exists_396 hm
  · exact exists_397 hm
  · exact exists_398 hm
  · exact exists_399 hm
private theorem exists_block_400_400 (k : ℕ) (hlo : 400 ≤ k) (hhi : k ≤ 400) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_400 hm

private theorem exists_of_range (k : ℕ) (hlo : 0 ≤ k) (hN : k ≤ 400) (hm : k % 4 = 1) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  rcases Nat.lt_or_ge k 20 with h20 | h20
  · exact exists_block_0_19 k hlo (Nat.lt_succ_iff.mp h20) hm
  rcases Nat.lt_or_ge k 40 with h40 | h40
  · exact exists_block_20_39 k h20 (Nat.lt_succ_iff.mp h40) hm
  rcases Nat.lt_or_ge k 60 with h60 | h60
  · exact exists_block_40_59 k h40 (Nat.lt_succ_iff.mp h60) hm
  rcases Nat.lt_or_ge k 80 with h80 | h80
  · exact exists_block_60_79 k h60 (Nat.lt_succ_iff.mp h80) hm
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact exists_block_80_99 k h80 (Nat.lt_succ_iff.mp h100) hm
  rcases Nat.lt_or_ge k 120 with h120 | h120
  · exact exists_block_100_119 k h100 (Nat.lt_succ_iff.mp h120) hm
  rcases Nat.lt_or_ge k 140 with h140 | h140
  · exact exists_block_120_139 k h120 (Nat.lt_succ_iff.mp h140) hm
  rcases Nat.lt_or_ge k 160 with h160 | h160
  · exact exists_block_140_159 k h140 (Nat.lt_succ_iff.mp h160) hm
  rcases Nat.lt_or_ge k 180 with h180 | h180
  · exact exists_block_160_179 k h160 (Nat.lt_succ_iff.mp h180) hm
  rcases Nat.lt_or_ge k 200 with h200 | h200
  · exact exists_block_180_199 k h180 (Nat.lt_succ_iff.mp h200) hm
  rcases Nat.lt_or_ge k 220 with h220 | h220
  · exact exists_block_200_219 k h200 (Nat.lt_succ_iff.mp h220) hm
  rcases Nat.lt_or_ge k 240 with h240 | h240
  · exact exists_block_220_239 k h220 (Nat.lt_succ_iff.mp h240) hm
  rcases Nat.lt_or_ge k 260 with h260 | h260
  · exact exists_block_240_259 k h240 (Nat.lt_succ_iff.mp h260) hm
  rcases Nat.lt_or_ge k 280 with h280 | h280
  · exact exists_block_260_279 k h260 (Nat.lt_succ_iff.mp h280) hm
  rcases Nat.lt_or_ge k 300 with h300 | h300
  · exact exists_block_280_299 k h280 (Nat.lt_succ_iff.mp h300) hm
  rcases Nat.lt_or_ge k 320 with h320 | h320
  · exact exists_block_300_319 k h300 (Nat.lt_succ_iff.mp h320) hm
  rcases Nat.lt_or_ge k 340 with h340 | h340
  · exact exists_block_320_339 k h320 (Nat.lt_succ_iff.mp h340) hm
  rcases Nat.lt_or_ge k 360 with h360 | h360
  · exact exists_block_340_359 k h340 (Nat.lt_succ_iff.mp h360) hm
  rcases Nat.lt_or_ge k 380 with h380 | h380
  · exact exists_block_360_379 k h360 (Nat.lt_succ_iff.mp h380) hm
  rcases Nat.lt_or_ge k 400 with h400 | h400
  · exact exists_block_380_399 k h380 (Nat.lt_succ_iff.mp h400) hm
  exact exists_block_400_400 k h400 hN hm

def H1 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → k ≤ 400 → ∃ m : ℕ, (k + 2 ^ m).Prime

def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → 400 < k → k < 30000 → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem H1_holds : H1 := by
  intro k hm hhi
  exact exists_of_range k (Nat.zero_le k) hhi hm

theorem main : H1 → H2 → OMA.R_oeis_a033919_R1_H1_R2.H1 := by
  intro h1 h2 k hm hhi
  rcases Nat.lt_or_ge 400 k with h | h
  · exact h2 k hm h hhi
  · exact h1 k hm h

end OMA.R_oeis_a033919_R1_H1_R2_H1_R1
