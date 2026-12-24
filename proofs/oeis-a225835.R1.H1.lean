import OMAReductions.R_oeis_a225835_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a225835_R1.H1 := by
  intro p q hhi hp hq
  have hlo : 2 ≤ p := hp.two_le
  by_cases h_2_300 : p ≤ 151
  ·
    by_cases h_2_151 : p ≤ 76
    ·
      by_cases h_2_76 : p ≤ 39
      ·
        by_cases h_2_39 : p ≤ 20
        ·
          by_cases h_2_20 : p ≤ 11
          ·
            by_cases h_2_11 : p ≤ 6
            ·
              by_cases h_2_6 : p ≤ 4
              ·
                by_cases h_2_4 : p ≤ 3
                ·
                  by_cases h_2_3 : p ≤ 2
                  ·
                    have h_eq : p = 2 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 3 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 4 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 4) hp
              ·
                by_cases h_5_6 : p ≤ 5
                ·
                  have h_eq : p = 5 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 6 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 6) hp
            ·
              by_cases h_7_11 : p ≤ 9
              ·
                by_cases h_7_9 : p ≤ 8
                ·
                  by_cases h_7_8 : p ≤ 7
                  ·
                    have h_eq : p = 7 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 8 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 8) hp
                ·
                  have h_eq : p = 9 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 9) hp
              ·
                by_cases h_10_11 : p ≤ 10
                ·
                  have h_eq : p = 10 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 10) hp
                ·
                  have h_eq : p = 11 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
          ·
            by_cases h_12_20 : p ≤ 16
            ·
              by_cases h_12_16 : p ≤ 14
              ·
                by_cases h_12_14 : p ≤ 13
                ·
                  by_cases h_12_13 : p ≤ 12
                  ·
                    have h_eq : p = 12 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 12) hp
                  ·
                    have h_eq : p = 13 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 14 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 14) hp
              ·
                by_cases h_15_16 : p ≤ 15
                ·
                  have h_eq : p = 15 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 15) hp
                ·
                  have h_eq : p = 16 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 16) hp
            ·
              by_cases h_17_20 : p ≤ 18
              ·
                by_cases h_17_18 : p ≤ 17
                ·
                  have h_eq : p = 17 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 18 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 18) hp
              ·
                by_cases h_19_20 : p ≤ 19
                ·
                  have h_eq : p = 19 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 20 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 20) hp
        ·
          by_cases h_21_39 : p ≤ 30
          ·
            by_cases h_21_30 : p ≤ 25
            ·
              by_cases h_21_25 : p ≤ 23
              ·
                by_cases h_21_23 : p ≤ 22
                ·
                  by_cases h_21_22 : p ≤ 21
                  ·
                    have h_eq : p = 21 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 21) hp
                  ·
                    have h_eq : p = 22 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 22) hp
                ·
                  have h_eq : p = 23 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 625 := by omega
                    have hqeq : q = 25 := by nlinarith
                    subst hqeq
                    exact (by norm_num : ¬ Nat.Prime 25) hq
                  · intro heq; omega
              ·
                by_cases h_24_25 : p ≤ 24
                ·
                  have h_eq : p = 24 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 24) hp
                ·
                  have h_eq : p = 25 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 25) hp
            ·
              by_cases h_26_30 : p ≤ 28
              ·
                by_cases h_26_28 : p ≤ 27
                ·
                  by_cases h_26_27 : p ≤ 26
                  ·
                    have h_eq : p = 26 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 26) hp
                  ·
                    have h_eq : p = 27 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 27) hp
                ·
                  have h_eq : p = 28 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 28) hp
              ·
                by_cases h_29_30 : p ≤ 29
                ·
                  have h_eq : p = 29 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 30 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 30) hp
          ·
            by_cases h_31_39 : p ≤ 35
            ·
              by_cases h_31_35 : p ≤ 33
              ·
                by_cases h_31_33 : p ≤ 32
                ·
                  by_cases h_31_32 : p ≤ 31
                  ·
                    have h_eq : p = 31 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 32 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 32) hp
                ·
                  have h_eq : p = 33 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 33) hp
              ·
                by_cases h_34_35 : p ≤ 34
                ·
                  have h_eq : p = 34 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 34) hp
                ·
                  have h_eq : p = 35 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 35) hp
            ·
              by_cases h_36_39 : p ≤ 37
              ·
                by_cases h_36_37 : p ≤ 36
                ·
                  have h_eq : p = 36 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 36) hp
                ·
                  have h_eq : p = 37 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_38_39 : p ≤ 38
                ·
                  have h_eq : p = 38 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 38) hp
                ·
                  have h_eq : p = 39 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 39) hp
      ·
        by_cases h_40_76 : p ≤ 58
        ·
          by_cases h_40_58 : p ≤ 49
          ·
            by_cases h_40_49 : p ≤ 44
            ·
              by_cases h_40_44 : p ≤ 42
              ·
                by_cases h_40_42 : p ≤ 41
                ·
                  by_cases h_40_41 : p ≤ 40
                  ·
                    have h_eq : p = 40 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 40) hp
                  ·
                    have h_eq : p = 41 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 42 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 42) hp
              ·
                by_cases h_43_44 : p ≤ 43
                ·
                  have h_eq : p = 43 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 2185 := by omega
                    by_cases hlt : q ≤ 46
                    · nlinarith
                    · have hge : 47 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
                ·
                  have h_eq : p = 44 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 44) hp
            ·
              by_cases h_45_49 : p ≤ 47
              ·
                by_cases h_45_47 : p ≤ 46
                ·
                  by_cases h_45_46 : p ≤ 45
                  ·
                    have h_eq : p = 45 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 45) hp
                  ·
                    have h_eq : p = 46 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 46) hp
                ·
                  have h_eq : p = 47 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_48_49 : p ≤ 48
                ·
                  have h_eq : p = 48 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 48) hp
                ·
                  have h_eq : p = 49 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 49) hp
          ·
            by_cases h_50_58 : p ≤ 54
            ·
              by_cases h_50_54 : p ≤ 52
              ·
                by_cases h_50_52 : p ≤ 51
                ·
                  by_cases h_50_51 : p ≤ 50
                  ·
                    have h_eq : p = 50 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 50) hp
                  ·
                    have h_eq : p = 51 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 51) hp
                ·
                  have h_eq : p = 52 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 52) hp
              ·
                by_cases h_53_54 : p ≤ 53
                ·
                  have h_eq : p = 53 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq
                    have hq2 : q ^ 2 = 3241 := by omega
                    by_cases hlt : q ≤ 56
                    · nlinarith
                    · have hge : 57 ≤ q := by omega
                      nlinarith
                ·
                  have h_eq : p = 54 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 54) hp
            ·
              by_cases h_55_58 : p ≤ 56
              ·
                by_cases h_55_56 : p ≤ 55
                ·
                  have h_eq : p = 55 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 55) hp
                ·
                  have h_eq : p = 56 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 56) hp
              ·
                by_cases h_57_58 : p ≤ 57
                ·
                  have h_eq : p = 57 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 57) hp
                ·
                  have h_eq : p = 58 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 58) hp
        ·
          by_cases h_59_76 : p ≤ 67
          ·
            by_cases h_59_67 : p ≤ 63
            ·
              by_cases h_59_63 : p ≤ 61
              ·
                by_cases h_59_61 : p ≤ 60
                ·
                  by_cases h_59_60 : p ≤ 59
                  ·
                    have h_eq : p = 59 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 60 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 60) hp
                ·
                  have h_eq : p = 61 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_62_63 : p ≤ 62
                ·
                  have h_eq : p = 62 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 62) hp
                ·
                  have h_eq : p = 63 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 63) hp
            ·
              by_cases h_64_67 : p ≤ 65
              ·
                by_cases h_64_65 : p ≤ 64
                ·
                  have h_eq : p = 64 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 64) hp
                ·
                  have h_eq : p = 65 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 65) hp
              ·
                by_cases h_66_67 : p ≤ 66
                ·
                  have h_eq : p = 66 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 66) hp
                ·
                  have h_eq : p = 67 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 5305 := by omega
                    by_cases hlt : q ≤ 72
                    · nlinarith
                    · have hge : 73 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
          ·
            by_cases h_68_76 : p ≤ 72
            ·
              by_cases h_68_72 : p ≤ 70
              ·
                by_cases h_68_70 : p ≤ 69
                ·
                  by_cases h_68_69 : p ≤ 68
                  ·
                    have h_eq : p = 68 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 68) hp
                  ·
                    have h_eq : p = 69 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 69) hp
                ·
                  have h_eq : p = 70 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 70) hp
              ·
                by_cases h_71_72 : p ≤ 71
                ·
                  have h_eq : p = 71 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 72 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 72) hp
            ·
              by_cases h_73_76 : p ≤ 74
              ·
                by_cases h_73_74 : p ≤ 73
                ·
                  have h_eq : p = 73 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 74 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 74) hp
              ·
                by_cases h_75_76 : p ≤ 75
                ·
                  have h_eq : p = 75 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 75) hp
                ·
                  have h_eq : p = 76 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 76) hp
    ·
      by_cases h_77_151 : p ≤ 114
      ·
        by_cases h_77_114 : p ≤ 95
        ·
          by_cases h_77_95 : p ≤ 86
          ·
            by_cases h_77_86 : p ≤ 81
            ·
              by_cases h_77_81 : p ≤ 79
              ·
                by_cases h_77_79 : p ≤ 78
                ·
                  by_cases h_77_78 : p ≤ 77
                  ·
                    have h_eq : p = 77 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 77) hp
                  ·
                    have h_eq : p = 78 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 78) hp
                ·
                  have h_eq : p = 79 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq
                    have hq2 : q ^ 2 = 7201 := by omega
                    by_cases hlt : q ≤ 84
                    · nlinarith
                    · have hge : 85 ≤ q := by omega
                      nlinarith
              ·
                by_cases h_80_81 : p ≤ 80
                ·
                  have h_eq : p = 80 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 80) hp
                ·
                  have h_eq : p = 81 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 81) hp
            ·
              by_cases h_82_86 : p ≤ 84
              ·
                by_cases h_82_84 : p ≤ 83
                ·
                  by_cases h_82_83 : p ≤ 82
                  ·
                    have h_eq : p = 82 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 82) hp
                  ·
                    have h_eq : p = 83 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 84 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 84) hp
              ·
                by_cases h_85_86 : p ≤ 85
                ·
                  have h_eq : p = 85 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 85) hp
                ·
                  have h_eq : p = 86 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 86) hp
          ·
            by_cases h_87_95 : p ≤ 91
            ·
              by_cases h_87_91 : p ≤ 89
              ·
                by_cases h_87_89 : p ≤ 88
                ·
                  by_cases h_87_88 : p ≤ 87
                  ·
                    have h_eq : p = 87 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 87) hp
                  ·
                    have h_eq : p = 88 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 88) hp
                ·
                  have h_eq : p = 89 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 9361 := by omega
                    by_cases hlt : q ≤ 96
                    · nlinarith
                    · have hge : 97 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
              ·
                by_cases h_90_91 : p ≤ 90
                ·
                  have h_eq : p = 90 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 90) hp
                ·
                  have h_eq : p = 91 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 91) hp
            ·
              by_cases h_92_95 : p ≤ 93
              ·
                by_cases h_92_93 : p ≤ 92
                ·
                  have h_eq : p = 92 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 92) hp
                ·
                  have h_eq : p = 93 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 93) hp
              ·
                by_cases h_94_95 : p ≤ 94
                ·
                  have h_eq : p = 94 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 94) hp
                ·
                  have h_eq : p = 95 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 95) hp
        ·
          by_cases h_96_114 : p ≤ 105
          ·
            by_cases h_96_105 : p ≤ 100
            ·
              by_cases h_96_100 : p ≤ 98
              ·
                by_cases h_96_98 : p ≤ 97
                ·
                  by_cases h_96_97 : p ≤ 96
                  ·
                    have h_eq : p = 96 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 96) hp
                  ·
                    have h_eq : p = 97 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 98 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 98) hp
              ·
                by_cases h_99_100 : p ≤ 99
                ·
                  have h_eq : p = 99 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 99) hp
                ·
                  have h_eq : p = 100 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 100) hp
            ·
              by_cases h_101_105 : p ≤ 103
              ·
                by_cases h_101_103 : p ≤ 102
                ·
                  by_cases h_101_102 : p ≤ 101
                  ·
                    have h_eq : p = 101 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 102 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 102) hp
                ·
                  have h_eq : p = 103 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq
                    have hq2 : q ^ 2 = 12241 := by omega
                    by_cases hlt : q ≤ 110
                    · nlinarith
                    · have hge : 111 ≤ q := by omega
                      nlinarith
              ·
                by_cases h_104_105 : p ≤ 104
                ·
                  have h_eq : p = 104 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 104) hp
                ·
                  have h_eq : p = 105 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 105) hp
          ·
            by_cases h_106_114 : p ≤ 110
            ·
              by_cases h_106_110 : p ≤ 108
              ·
                by_cases h_106_108 : p ≤ 107
                ·
                  by_cases h_106_107 : p ≤ 106
                  ·
                    have h_eq : p = 106 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 106) hp
                  ·
                    have h_eq : p = 107 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 108 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 108) hp
              ·
                by_cases h_109_110 : p ≤ 109
                ·
                  have h_eq : p = 109 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 14041 := by omega
                    by_cases hlt : q ≤ 118
                    · nlinarith
                    · have hge : 119 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
                ·
                  have h_eq : p = 110 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 110) hp
            ·
              by_cases h_111_114 : p ≤ 112
              ·
                by_cases h_111_112 : p ≤ 111
                ·
                  have h_eq : p = 111 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 111) hp
                ·
                  have h_eq : p = 112 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 112) hp
              ·
                by_cases h_113_114 : p ≤ 113
                ·
                  have h_eq : p = 113 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 114 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 114) hp
      ·
        by_cases h_115_151 : p ≤ 133
        ·
          by_cases h_115_133 : p ≤ 124
          ·
            by_cases h_115_124 : p ≤ 119
            ·
              by_cases h_115_119 : p ≤ 117
              ·
                by_cases h_115_117 : p ≤ 116
                ·
                  by_cases h_115_116 : p ≤ 115
                  ·
                    have h_eq : p = 115 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 115) hp
                  ·
                    have h_eq : p = 116 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 116) hp
                ·
                  have h_eq : p = 117 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 117) hp
              ·
                by_cases h_118_119 : p ≤ 118
                ·
                  have h_eq : p = 118 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 118) hp
                ·
                  have h_eq : p = 119 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 119) hp
            ·
              by_cases h_120_124 : p ≤ 122
              ·
                by_cases h_120_122 : p ≤ 121
                ·
                  by_cases h_120_121 : p ≤ 120
                  ·
                    have h_eq : p = 120 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 120) hp
                  ·
                    have h_eq : p = 121 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 121) hp
                ·
                  have h_eq : p = 122 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 122) hp
              ·
                by_cases h_123_124 : p ≤ 123
                ·
                  have h_eq : p = 123 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 123) hp
                ·
                  have h_eq : p = 124 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 124) hp
          ·
            by_cases h_125_133 : p ≤ 129
            ·
              by_cases h_125_129 : p ≤ 127
              ·
                by_cases h_125_127 : p ≤ 126
                ·
                  by_cases h_125_126 : p ≤ 125
                  ·
                    have h_eq : p = 125 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 125) hp
                  ·
                    have h_eq : p = 126 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 126) hp
                ·
                  have h_eq : p = 127 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_128_129 : p ≤ 128
                ·
                  have h_eq : p = 128 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 128) hp
                ·
                  have h_eq : p = 129 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 129) hp
            ·
              by_cases h_130_133 : p ≤ 131
              ·
                by_cases h_130_131 : p ≤ 130
                ·
                  have h_eq : p = 130 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 130) hp
                ·
                  have h_eq : p = 131 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 20281 := by omega
                    by_cases hlt : q ≤ 142
                    · nlinarith
                    · have hge : 143 ≤ q := by omega
                      nlinarith
                  · intro heq
                    have hq2 : q ^ 2 = 19801 := by omega
                    by_cases hlt : q ≤ 140
                    · nlinarith
                    · have hge : 141 ≤ q := by omega
                      nlinarith
              ·
                by_cases h_132_133 : p ≤ 132
                ·
                  have h_eq : p = 132 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 132) hp
                ·
                  have h_eq : p = 133 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 133) hp
        ·
          by_cases h_134_151 : p ≤ 142
          ·
            by_cases h_134_142 : p ≤ 138
            ·
              by_cases h_134_138 : p ≤ 136
              ·
                by_cases h_134_136 : p ≤ 135
                ·
                  by_cases h_134_135 : p ≤ 134
                  ·
                    have h_eq : p = 134 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 134) hp
                  ·
                    have h_eq : p = 135 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 135) hp
                ·
                  have h_eq : p = 136 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 136) hp
              ·
                by_cases h_137_138 : p ≤ 137
                ·
                  have h_eq : p = 137 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 138 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 138) hp
            ·
              by_cases h_139_142 : p ≤ 140
              ·
                by_cases h_139_140 : p ≤ 139
                ·
                  have h_eq : p = 139 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 140 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 140) hp
              ·
                by_cases h_141_142 : p ≤ 141
                ·
                  have h_eq : p = 141 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 141) hp
                ·
                  have h_eq : p = 142 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 142) hp
          ·
            by_cases h_143_151 : p ≤ 147
            ·
              by_cases h_143_147 : p ≤ 145
              ·
                by_cases h_143_145 : p ≤ 144
                ·
                  by_cases h_143_144 : p ≤ 143
                  ·
                    have h_eq : p = 143 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 143) hp
                  ·
                    have h_eq : p = 144 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 144) hp
                ·
                  have h_eq : p = 145 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 145) hp
              ·
                by_cases h_146_147 : p ≤ 146
                ·
                  have h_eq : p = 146 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 146) hp
                ·
                  have h_eq : p = 147 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 147) hp
            ·
              by_cases h_148_151 : p ≤ 149
              ·
                by_cases h_148_149 : p ≤ 148
                ·
                  have h_eq : p = 148 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 148) hp
                ·
                  have h_eq : p = 149 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_150_151 : p ≤ 150
                ·
                  have h_eq : p = 150 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 150) hp
                ·
                  have h_eq : p = 151 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
  ·
    by_cases h_152_300 : p ≤ 226
    ·
      by_cases h_152_226 : p ≤ 189
      ·
        by_cases h_152_189 : p ≤ 170
        ·
          by_cases h_152_170 : p ≤ 161
          ·
            by_cases h_152_161 : p ≤ 156
            ·
              by_cases h_152_156 : p ≤ 154
              ·
                by_cases h_152_154 : p ≤ 153
                ·
                  by_cases h_152_153 : p ≤ 152
                  ·
                    have h_eq : p = 152 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 152) hp
                  ·
                    have h_eq : p = 153 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 153) hp
                ·
                  have h_eq : p = 154 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 154) hp
              ·
                by_cases h_155_156 : p ≤ 155
                ·
                  have h_eq : p = 155 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 155) hp
                ·
                  have h_eq : p = 156 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 156) hp
            ·
              by_cases h_157_161 : p ≤ 159
              ·
                by_cases h_157_159 : p ≤ 158
                ·
                  by_cases h_157_158 : p ≤ 157
                  ·
                    have h_eq : p = 157 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq
                      have hq2 : q ^ 2 = 28441 := by omega
                      by_cases hlt : q ≤ 168
                      · nlinarith
                      · have hge : 169 ≤ q := by omega
                        nlinarith
                  ·
                    have h_eq : p = 158 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 158) hp
                ·
                  have h_eq : p = 159 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 159) hp
              ·
                by_cases h_160_161 : p ≤ 160
                ·
                  have h_eq : p = 160 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 160) hp
                ·
                  have h_eq : p = 161 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 161) hp
          ·
            by_cases h_162_170 : p ≤ 166
            ·
              by_cases h_162_166 : p ≤ 164
              ·
                by_cases h_162_164 : p ≤ 163
                ·
                  by_cases h_162_163 : p ≤ 162
                  ·
                    have h_eq : p = 162 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 162) hp
                  ·
                    have h_eq : p = 163 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 164 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 164) hp
              ·
                by_cases h_165_166 : p ≤ 165
                ·
                  have h_eq : p = 165 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 165) hp
                ·
                  have h_eq : p = 166 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 166) hp
            ·
              by_cases h_167_170 : p ≤ 168
              ·
                by_cases h_167_168 : p ≤ 167
                ·
                  have h_eq : p = 167 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 168 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 168) hp
              ·
                by_cases h_169_170 : p ≤ 169
                ·
                  have h_eq : p = 169 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 169) hp
                ·
                  have h_eq : p = 170 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 170) hp
        ·
          by_cases h_171_189 : p ≤ 180
          ·
            by_cases h_171_180 : p ≤ 175
            ·
              by_cases h_171_175 : p ≤ 173
              ·
                by_cases h_171_173 : p ≤ 172
                ·
                  by_cases h_171_172 : p ≤ 171
                  ·
                    have h_eq : p = 171 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 171) hp
                  ·
                    have h_eq : p = 172 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 172) hp
                ·
                  have h_eq : p = 173 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_174_175 : p ≤ 174
                ·
                  have h_eq : p = 174 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 174) hp
                ·
                  have h_eq : p = 175 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 175) hp
            ·
              by_cases h_176_180 : p ≤ 178
              ·
                by_cases h_176_178 : p ≤ 177
                ·
                  by_cases h_176_177 : p ≤ 176
                  ·
                    have h_eq : p = 176 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 176) hp
                  ·
                    have h_eq : p = 177 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 177) hp
                ·
                  have h_eq : p = 178 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 178) hp
              ·
                by_cases h_179_180 : p ≤ 179
                ·
                  have h_eq : p = 179 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 180 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 180) hp
          ·
            by_cases h_181_189 : p ≤ 185
            ·
              by_cases h_181_185 : p ≤ 183
              ·
                by_cases h_181_183 : p ≤ 182
                ·
                  by_cases h_181_182 : p ≤ 181
                  ·
                    have h_eq : p = 181 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq
                      have hq2 : q ^ 2 = 37801 := by omega
                      by_cases hlt : q ≤ 194
                      · nlinarith
                      · have hge : 195 ≤ q := by omega
                        nlinarith
                  ·
                    have h_eq : p = 182 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 182) hp
                ·
                  have h_eq : p = 183 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 183) hp
              ·
                by_cases h_184_185 : p ≤ 184
                ·
                  have h_eq : p = 184 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 184) hp
                ·
                  have h_eq : p = 185 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 185) hp
            ·
              by_cases h_186_189 : p ≤ 187
              ·
                by_cases h_186_187 : p ≤ 186
                ·
                  have h_eq : p = 186 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 186) hp
                ·
                  have h_eq : p = 187 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 187) hp
              ·
                by_cases h_188_189 : p ≤ 188
                ·
                  have h_eq : p = 188 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 188) hp
                ·
                  have h_eq : p = 189 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 189) hp
      ·
        by_cases h_190_226 : p ≤ 208
        ·
          by_cases h_190_208 : p ≤ 199
          ·
            by_cases h_190_199 : p ≤ 194
            ·
              by_cases h_190_194 : p ≤ 192
              ·
                by_cases h_190_192 : p ≤ 191
                ·
                  by_cases h_190_191 : p ≤ 190
                  ·
                    have h_eq : p = 190 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 190) hp
                  ·
                    have h_eq : p = 191 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 192 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 192) hp
              ·
                by_cases h_193_194 : p ≤ 193
                ·
                  have h_eq : p = 193 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 194 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 194) hp
            ·
              by_cases h_195_199 : p ≤ 197
              ·
                by_cases h_195_197 : p ≤ 196
                ·
                  by_cases h_195_196 : p ≤ 195
                  ·
                    have h_eq : p = 195 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 195) hp
                  ·
                    have h_eq : p = 196 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 196) hp
                ·
                  have h_eq : p = 197 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 45865 := by omega
                    by_cases hlt : q ≤ 214
                    · nlinarith
                    · have hge : 215 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
              ·
                by_cases h_198_199 : p ≤ 198
                ·
                  have h_eq : p = 198 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 198) hp
                ·
                  have h_eq : p = 199 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 46801 := by omega
                    by_cases hlt : q ≤ 216
                    · nlinarith
                    · have hge : 217 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
          ·
            by_cases h_200_208 : p ≤ 204
            ·
              by_cases h_200_204 : p ≤ 202
              ·
                by_cases h_200_202 : p ≤ 201
                ·
                  by_cases h_200_201 : p ≤ 200
                  ·
                    have h_eq : p = 200 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 200) hp
                  ·
                    have h_eq : p = 201 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 201) hp
                ·
                  have h_eq : p = 202 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 202) hp
              ·
                by_cases h_203_204 : p ≤ 203
                ·
                  have h_eq : p = 203 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 203) hp
                ·
                  have h_eq : p = 204 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 204) hp
            ·
              by_cases h_205_208 : p ≤ 206
              ·
                by_cases h_205_206 : p ≤ 205
                ·
                  have h_eq : p = 205 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 205) hp
                ·
                  have h_eq : p = 206 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 206) hp
              ·
                by_cases h_207_208 : p ≤ 207
                ·
                  have h_eq : p = 207 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 207) hp
                ·
                  have h_eq : p = 208 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 208) hp
        ·
          by_cases h_209_226 : p ≤ 217
          ·
            by_cases h_209_217 : p ≤ 213
            ·
              by_cases h_209_213 : p ≤ 211
              ·
                by_cases h_209_211 : p ≤ 210
                ·
                  by_cases h_209_210 : p ≤ 209
                  ·
                    have h_eq : p = 209 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 209) hp
                  ·
                    have h_eq : p = 210 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 210) hp
                ·
                  have h_eq : p = 211 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_212_213 : p ≤ 212
                ·
                  have h_eq : p = 212 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 212) hp
                ·
                  have h_eq : p = 213 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 213) hp
            ·
              by_cases h_214_217 : p ≤ 215
              ·
                by_cases h_214_215 : p ≤ 214
                ·
                  have h_eq : p = 214 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 214) hp
                ·
                  have h_eq : p = 215 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 215) hp
              ·
                by_cases h_216_217 : p ≤ 216
                ·
                  have h_eq : p = 216 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 216) hp
                ·
                  have h_eq : p = 217 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 217) hp
          ·
            by_cases h_218_226 : p ≤ 222
            ·
              by_cases h_218_222 : p ≤ 220
              ·
                by_cases h_218_220 : p ≤ 219
                ·
                  by_cases h_218_219 : p ≤ 218
                  ·
                    have h_eq : p = 218 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 218) hp
                  ·
                    have h_eq : p = 219 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 219) hp
                ·
                  have h_eq : p = 220 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 220) hp
              ·
                by_cases h_221_222 : p ≤ 221
                ·
                  have h_eq : p = 221 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 221) hp
                ·
                  have h_eq : p = 222 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 222) hp
            ·
              by_cases h_223_226 : p ≤ 224
              ·
                by_cases h_223_224 : p ≤ 223
                ·
                  have h_eq : p = 223 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 224 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 224) hp
              ·
                by_cases h_225_226 : p ≤ 225
                ·
                  have h_eq : p = 225 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 225) hp
                ·
                  have h_eq : p = 226 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 226) hp
    ·
      by_cases h_227_300 : p ≤ 263
      ·
        by_cases h_227_263 : p ≤ 245
        ·
          by_cases h_227_245 : p ≤ 236
          ·
            by_cases h_227_236 : p ≤ 231
            ·
              by_cases h_227_231 : p ≤ 229
              ·
                by_cases h_227_229 : p ≤ 228
                ·
                  by_cases h_227_228 : p ≤ 227
                  ·
                    have h_eq : p = 227 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 228 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 228) hp
                ·
                  have h_eq : p = 229 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_230_231 : p ≤ 230
                ·
                  have h_eq : p = 230 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 230) hp
                ·
                  have h_eq : p = 231 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 231) hp
            ·
              by_cases h_232_236 : p ≤ 234
              ·
                by_cases h_232_234 : p ≤ 233
                ·
                  by_cases h_232_233 : p ≤ 232
                  ·
                    have h_eq : p = 232 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 232) hp
                  ·
                    have h_eq : p = 233 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq
                      have hq2 : q ^ 2 = 62641 := by omega
                      by_cases hlt : q ≤ 250
                      · nlinarith
                      · have hge : 251 ≤ q := by omega
                        nlinarith
                ·
                  have h_eq : p = 234 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 234) hp
              ·
                by_cases h_235_236 : p ≤ 235
                ·
                  have h_eq : p = 235 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 235) hp
                ·
                  have h_eq : p = 236 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 236) hp
          ·
            by_cases h_237_245 : p ≤ 241
            ·
              by_cases h_237_241 : p ≤ 239
              ·
                by_cases h_237_239 : p ≤ 238
                ·
                  by_cases h_237_238 : p ≤ 237
                  ·
                    have h_eq : p = 237 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 237) hp
                  ·
                    have h_eq : p = 238 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 238) hp
                ·
                  have h_eq : p = 239 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_240_241 : p ≤ 240
                ·
                  have h_eq : p = 240 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 240) hp
                ·
                  have h_eq : p = 241 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 68641 := by omega
                    by_cases hlt : q ≤ 261
                    · nlinarith
                    · have hge : 262 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
            ·
              by_cases h_242_245 : p ≤ 243
              ·
                by_cases h_242_243 : p ≤ 242
                ·
                  have h_eq : p = 242 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 242) hp
                ·
                  have h_eq : p = 243 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 243) hp
              ·
                by_cases h_244_245 : p ≤ 244
                ·
                  have h_eq : p = 244 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 244) hp
                ·
                  have h_eq : p = 245 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 245) hp
        ·
          by_cases h_246_263 : p ≤ 254
          ·
            by_cases h_246_254 : p ≤ 250
            ·
              by_cases h_246_250 : p ≤ 248
              ·
                by_cases h_246_248 : p ≤ 247
                ·
                  by_cases h_246_247 : p ≤ 246
                  ·
                    have h_eq : p = 246 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 246) hp
                  ·
                    have h_eq : p = 247 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 247) hp
                ·
                  have h_eq : p = 248 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 248) hp
              ·
                by_cases h_249_250 : p ≤ 249
                ·
                  have h_eq : p = 249 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 249) hp
                ·
                  have h_eq : p = 250 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 250) hp
            ·
              by_cases h_251_254 : p ≤ 252
              ·
                by_cases h_251_252 : p ≤ 251
                ·
                  have h_eq : p = 251 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 252 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 252) hp
              ·
                by_cases h_253_254 : p ≤ 253
                ·
                  have h_eq : p = 253 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 253) hp
                ·
                  have h_eq : p = 254 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 254) hp
          ·
            by_cases h_255_263 : p ≤ 259
            ·
              by_cases h_255_259 : p ≤ 257
              ·
                by_cases h_255_257 : p ≤ 256
                ·
                  by_cases h_255_256 : p ≤ 255
                  ·
                    have h_eq : p = 255 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 255) hp
                  ·
                    have h_eq : p = 256 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 256) hp
                ·
                  have h_eq : p = 257 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_258_259 : p ≤ 258
                ·
                  have h_eq : p = 258 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 258) hp
                ·
                  have h_eq : p = 259 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 259) hp
            ·
              by_cases h_260_263 : p ≤ 261
              ·
                by_cases h_260_261 : p ≤ 260
                ·
                  have h_eq : p = 260 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 260) hp
                ·
                  have h_eq : p = 261 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 261) hp
              ·
                by_cases h_262_263 : p ≤ 262
                ·
                  have h_eq : p = 262 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 262) hp
                ·
                  have h_eq : p = 263 := by omega
                  subst h_eq
                  constructor
                  · intro heq
                    have hq2 : q ^ 2 = 81745 := by omega
                    by_cases hlt : q ≤ 285
                    · nlinarith
                    · have hge : 286 ≤ q := by omega
                      nlinarith
                  · intro heq; omega
      ·
        by_cases h_264_300 : p ≤ 282
        ·
          by_cases h_264_282 : p ≤ 273
          ·
            by_cases h_264_273 : p ≤ 268
            ·
              by_cases h_264_268 : p ≤ 266
              ·
                by_cases h_264_266 : p ≤ 265
                ·
                  by_cases h_264_265 : p ≤ 264
                  ·
                    have h_eq : p = 264 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 264) hp
                  ·
                    have h_eq : p = 265 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 265) hp
                ·
                  have h_eq : p = 266 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 266) hp
              ·
                by_cases h_267_268 : p ≤ 267
                ·
                  have h_eq : p = 267 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 267) hp
                ·
                  have h_eq : p = 268 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 268) hp
            ·
              by_cases h_269_273 : p ≤ 271
              ·
                by_cases h_269_271 : p ≤ 270
                ·
                  by_cases h_269_270 : p ≤ 269
                  ·
                    have h_eq : p = 269 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 270 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 270) hp
                ·
                  have h_eq : p = 271 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
              ·
                by_cases h_272_273 : p ≤ 272
                ·
                  have h_eq : p = 272 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 272) hp
                ·
                  have h_eq : p = 273 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 273) hp
          ·
            by_cases h_274_282 : p ≤ 278
            ·
              by_cases h_274_278 : p ≤ 276
              ·
                by_cases h_274_276 : p ≤ 275
                ·
                  by_cases h_274_275 : p ≤ 274
                  ·
                    have h_eq : p = 274 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 274) hp
                  ·
                    have h_eq : p = 275 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 275) hp
                ·
                  have h_eq : p = 276 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 276) hp
              ·
                by_cases h_277_278 : p ≤ 277
                ·
                  have h_eq : p = 277 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 278 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 278) hp
            ·
              by_cases h_279_282 : p ≤ 280
              ·
                by_cases h_279_280 : p ≤ 279
                ·
                  have h_eq : p = 279 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 279) hp
                ·
                  have h_eq : p = 280 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 280) hp
              ·
                by_cases h_281_282 : p ≤ 281
                ·
                  have h_eq : p = 281 := by omega
                  subst h_eq
                  constructor
                  · intro heq; omega
                  · intro heq; omega
                ·
                  have h_eq : p = 282 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 282) hp
        ·
          by_cases h_283_300 : p ≤ 291
          ·
            by_cases h_283_291 : p ≤ 287
            ·
              by_cases h_283_287 : p ≤ 285
              ·
                by_cases h_283_285 : p ≤ 284
                ·
                  by_cases h_283_284 : p ≤ 283
                  ·
                    have h_eq : p = 283 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                  ·
                    have h_eq : p = 284 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 284) hp
                ·
                  have h_eq : p = 285 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 285) hp
              ·
                by_cases h_286_287 : p ≤ 286
                ·
                  have h_eq : p = 286 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 286) hp
                ·
                  have h_eq : p = 287 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 287) hp
            ·
              by_cases h_288_291 : p ≤ 289
              ·
                by_cases h_288_289 : p ≤ 288
                ·
                  have h_eq : p = 288 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 288) hp
                ·
                  have h_eq : p = 289 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 289) hp
              ·
                by_cases h_290_291 : p ≤ 290
                ·
                  have h_eq : p = 290 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 290) hp
                ·
                  have h_eq : p = 291 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 291) hp
          ·
            by_cases h_292_300 : p ≤ 296
            ·
              by_cases h_292_296 : p ≤ 294
              ·
                by_cases h_292_294 : p ≤ 293
                ·
                  by_cases h_292_293 : p ≤ 292
                  ·
                    have h_eq : p = 292 := by omega
                    subst h_eq
                    exfalso; exact (by norm_num : ¬ Nat.Prime 292) hp
                  ·
                    have h_eq : p = 293 := by omega
                    subst h_eq
                    constructor
                    · intro heq; omega
                    · intro heq; omega
                ·
                  have h_eq : p = 294 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 294) hp
              ·
                by_cases h_295_296 : p ≤ 295
                ·
                  have h_eq : p = 295 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 295) hp
                ·
                  have h_eq : p = 296 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 296) hp
            ·
              by_cases h_297_300 : p ≤ 298
              ·
                by_cases h_297_298 : p ≤ 297
                ·
                  have h_eq : p = 297 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 297) hp
                ·
                  have h_eq : p = 298 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 298) hp
              ·
                by_cases h_299_300 : p ≤ 299
                ·
                  have h_eq : p = 299 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 299) hp
                ·
                  have h_eq : p = 300 := by omega
                  subst h_eq
                  exfalso; exact (by norm_num : ¬ Nat.Prime 300) hp
