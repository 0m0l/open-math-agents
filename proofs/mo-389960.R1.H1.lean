import OMAReductions.R_mo_389960_R1
import Mathlib

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_389960_R1.H1 := by
  intro n hhi
  by_cases h_0_180 : n ≤ 90
  ·
    by_cases h_0_90 : n ≤ 45
    ·
      by_cases h_0_45 : n ≤ 22
      ·
        by_cases h_0_22 : n ≤ 11
        ·
          by_cases h_0_11 : n ≤ 5
          ·
            by_cases h_0_5 : n ≤ 2
            ·
              by_cases h_0_2 : n ≤ 1
              ·
                by_cases h_0_1 : n ≤ 0
                ·
                  have h_eq : n = 0 := by omega
                  subst h_eq
                  exact ⟨1, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 1 := by omega
                  subst h_eq
                  exact ⟨1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 2 := by omega
                subst h_eq
                exact ⟨1, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_3_5 : n ≤ 4
              ·
                by_cases h_3_4 : n ≤ 3
                ·
                  have h_eq : n = 3 := by omega
                  subst h_eq
                  exact ⟨1, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 4 := by omega
                  subst h_eq
                  exact ⟨2, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 5 := by omega
                subst h_eq
                exact ⟨1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_6_11 : n ≤ 8
            ·
              by_cases h_6_8 : n ≤ 7
              ·
                by_cases h_6_7 : n ≤ 6
                ·
                  have h_eq : n = 6 := by omega
                  subst h_eq
                  exact ⟨1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 7 := by omega
                  subst h_eq
                  exact ⟨2, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 8 := by omega
                subst h_eq
                exact ⟨2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_9_11 : n ≤ 10
              ·
                by_cases h_9_10 : n ≤ 9
                ·
                  have h_eq : n = 9 := by omega
                  subst h_eq
                  exact ⟨1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 10 := by omega
                  subst h_eq
                  exact ⟨1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 11 := by omega
                subst h_eq
                exact ⟨1, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_12_22 : n ≤ 17
          ·
            by_cases h_12_17 : n ≤ 14
            ·
              by_cases h_12_14 : n ≤ 13
              ·
                by_cases h_12_13 : n ≤ 12
                ·
                  have h_eq : n = 12 := by omega
                  subst h_eq
                  exact ⟨1, 0, 4, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 13 := by omega
                  subst h_eq
                  exact ⟨1, 1, 4, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 14 := by omega
                subst h_eq
                exact ⟨2, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_15_17 : n ≤ 16
              ·
                by_cases h_15_16 : n ≤ 15
                ·
                  have h_eq : n = 15 := by omega
                  subst h_eq
                  exact ⟨1, 0, 4, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 16 := by omega
                  subst h_eq
                  exact ⟨1, 1, 4, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 17 := by omega
                subst h_eq
                exact ⟨2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_18_22 : n ≤ 20
            ·
              by_cases h_18_20 : n ≤ 19
              ·
                by_cases h_18_19 : n ≤ 18
                ·
                  have h_eq : n = 18 := by omega
                  subst h_eq
                  exact ⟨2, 2, 4, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 19 := by omega
                  subst h_eq
                  exact ⟨2, 0, 4, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 20 := by omega
                subst h_eq
                exact ⟨2, 2, 4, 2, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_21_22 : n ≤ 21
              ·
                have h_eq : n = 21 := by omega
                subst h_eq
                exact ⟨1, 0, 4, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 22 := by omega
                subst h_eq
                exact ⟨1, 0, 5, 2, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_23_45 : n ≤ 34
        ·
          by_cases h_23_34 : n ≤ 28
          ·
            by_cases h_23_28 : n ≤ 25
            ·
              by_cases h_23_25 : n ≤ 24
              ·
                by_cases h_23_24 : n ≤ 23
                ·
                  have h_eq : n = 23 := by omega
                  subst h_eq
                  exact ⟨1, 1, 5, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 24 := by omega
                  subst h_eq
                  exact ⟨2, 0, 5, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 25 := by omega
                subst h_eq
                exact ⟨1, 0, 5, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_26_28 : n ≤ 27
              ·
                by_cases h_26_27 : n ≤ 26
                ·
                  have h_eq : n = 26 := by omega
                  subst h_eq
                  exact ⟨1, 1, 5, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 27 := by omega
                  subst h_eq
                  exact ⟨3, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 28 := by omega
                subst h_eq
                exact ⟨2, 2, 5, 0, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_29_34 : n ≤ 31
            ·
              by_cases h_29_31 : n ≤ 30
              ·
                by_cases h_29_30 : n ≤ 29
                ·
                  have h_eq : n = 29 := by omega
                  subst h_eq
                  exact ⟨2, 0, 5, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 30 := by omega
                  subst h_eq
                  exact ⟨2, 2, 5, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 31 := by omega
                subst h_eq
                exact ⟨3, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_32_34 : n ≤ 33
              ·
                by_cases h_32_33 : n ≤ 32
                ·
                  have h_eq : n = 32 := by omega
                  subst h_eq
                  exact ⟨1, 0, 5, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 33 := by omega
                  subst h_eq
                  exact ⟨2, 2, 5, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 34 := by omega
                subst h_eq
                exact ⟨3, 0, 4, 4, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_35_45 : n ≤ 40
          ·
            by_cases h_35_40 : n ≤ 37
            ·
              by_cases h_35_37 : n ≤ 36
              ·
                by_cases h_35_36 : n ≤ 35
                ·
                  have h_eq : n = 35 := by omega
                  subst h_eq
                  exact ⟨2, 0, 5, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 36 := by omega
                  subst h_eq
                  exact ⟨1, 0, 6, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 37 := by omega
                subst h_eq
                exact ⟨1, 0, 6, 2, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_38_40 : n ≤ 39
              ·
                by_cases h_38_39 : n ≤ 38
                ·
                  have h_eq : n = 38 := by omega
                  subst h_eq
                  exact ⟨1, 1, 6, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 39 := by omega
                  subst h_eq
                  exact ⟨2, 2, 5, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 40 := by omega
                subst h_eq
                exact ⟨2, 0, 6, 0, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_41_45 : n ≤ 43
            ·
              by_cases h_41_43 : n ≤ 42
              ·
                by_cases h_41_42 : n ≤ 41
                ·
                  have h_eq : n = 41 := by omega
                  subst h_eq
                  exact ⟨1, 0, 6, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 42 := by omega
                  subst h_eq
                  exact ⟨1, 0, 5, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 43 := by omega
                subst h_eq
                exact ⟨4, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_44_45 : n ≤ 44
              ·
                have h_eq : n = 44 := by omega
                subst h_eq
                exact ⟨2, 0, 6, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 45 := by omega
                subst h_eq
                exact ⟨2, 0, 5, 5, by norm_num, by norm_num, by norm_num⟩
    ·
      by_cases h_46_90 : n ≤ 68
      ·
        by_cases h_46_68 : n ≤ 57
        ·
          by_cases h_46_57 : n ≤ 51
          ·
            by_cases h_46_51 : n ≤ 48
            ·
              by_cases h_46_48 : n ≤ 47
              ·
                by_cases h_46_47 : n ≤ 46
                ·
                  have h_eq : n = 46 := by omega
                  subst h_eq
                  exact ⟨2, 1, 5, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 47 := by omega
                  subst h_eq
                  exact ⟨1, 0, 6, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 48 := by omega
                subst h_eq
                exact ⟨2, 2, 6, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_49_51 : n ≤ 50
              ·
                by_cases h_49_50 : n ≤ 49
                ·
                  have h_eq : n = 49 := by omega
                  subst h_eq
                  exact ⟨2, 2, 5, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 50 := by omega
                  subst h_eq
                  exact ⟨2, 0, 6, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 51 := by omega
                subst h_eq
                exact ⟨2, 1, 6, 4, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_52_57 : n ≤ 54
            ·
              by_cases h_52_54 : n ≤ 53
              ·
                by_cases h_52_53 : n ≤ 52
                ·
                  have h_eq : n = 52 := by omega
                  subst h_eq
                  exact ⟨3, 3, 5, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 53 := by omega
                  subst h_eq
                  exact ⟨3, 2, 6, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 54 := by omega
                subst h_eq
                exact ⟨2, 2, 6, 4, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_55_57 : n ≤ 56
              ·
                by_cases h_55_56 : n ≤ 55
                ·
                  have h_eq : n = 55 := by omega
                  subst h_eq
                  exact ⟨3, 0, 5, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 56 := by omega
                  subst h_eq
                  exact ⟨4, 2, 5, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 57 := by omega
                subst h_eq
                exact ⟨1, 0, 6, 5, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_58_68 : n ≤ 63
          ·
            by_cases h_58_63 : n ≤ 60
            ·
              by_cases h_58_60 : n ≤ 59
              ·
                by_cases h_58_59 : n ≤ 58
                ·
                  have h_eq : n = 58 := by omega
                  subst h_eq
                  exact ⟨1, 1, 7, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 59 := by omega
                  subst h_eq
                  exact ⟨1, 0, 7, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 60 := by omega
                subst h_eq
                exact ⟨2, 0, 6, 5, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_61_63 : n ≤ 62
              ·
                by_cases h_61_62 : n ≤ 61
                ·
                  have h_eq : n = 61 := by omega
                  subst h_eq
                  exact ⟨2, 0, 7, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 62 := by omega
                  subst h_eq
                  exact ⟨1, 0, 7, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 63 := by omega
                subst h_eq
                exact ⟨2, 1, 7, 2, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_64_68 : n ≤ 66
            ·
              by_cases h_64_66 : n ≤ 65
              ·
                by_cases h_64_65 : n ≤ 64
                ·
                  have h_eq : n = 64 := by omega
                  subst h_eq
                  exact ⟨2, 2, 6, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 65 := by omega
                  subst h_eq
                  exact ⟨2, 0, 7, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 66 := by omega
                subst h_eq
                exact ⟨2, 1, 7, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_67_68 : n ≤ 67
              ·
                have h_eq : n = 67 := by omega
                subst h_eq
                exact ⟨3, 3, 6, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 68 := by omega
                subst h_eq
                exact ⟨1, 0, 7, 4, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_69_90 : n ≤ 79
        ·
          by_cases h_69_79 : n ≤ 74
          ·
            by_cases h_69_74 : n ≤ 71
            ·
              by_cases h_69_71 : n ≤ 70
              ·
                by_cases h_69_70 : n ≤ 69
                ·
                  have h_eq : n = 69 := by omega
                  subst h_eq
                  exact ⟨2, 2, 7, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 70 := by omega
                  subst h_eq
                  exact ⟨3, 0, 6, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 71 := by omega
                subst h_eq
                exact ⟨2, 0, 7, 4, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_72_74 : n ≤ 73
              ·
                by_cases h_72_73 : n ≤ 72
                ·
                  have h_eq : n = 72 := by omega
                  subst h_eq
                  exact ⟨1, 0, 6, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 73 := by omega
                  subst h_eq
                  exact ⟨1, 1, 6, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 74 := by omega
                subst h_eq
                exact ⟨3, 2, 6, 5, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_75_79 : n ≤ 77
            ·
              by_cases h_75_77 : n ≤ 76
              ·
                by_cases h_75_76 : n ≤ 75
                ·
                  have h_eq : n = 75 := by omega
                  subst h_eq
                  exact ⟨2, 2, 7, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 76 := by omega
                  subst h_eq
                  exact ⟨2, 0, 6, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 77 := by omega
                subst h_eq
                exact ⟨4, 2, 5, 5, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_78_79 : n ≤ 78
              ·
                have h_eq : n = 78 := by omega
                subst h_eq
                exact ⟨1, 0, 7, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 79 := by omega
                subst h_eq
                exact ⟨1, 1, 7, 5, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_80_90 : n ≤ 85
          ·
            by_cases h_80_85 : n ≤ 82
            ·
              by_cases h_80_82 : n ≤ 81
              ·
                by_cases h_80_81 : n ≤ 80
                ·
                  have h_eq : n = 80 := by omega
                  subst h_eq
                  exact ⟨2, 2, 6, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 81 := by omega
                  subst h_eq
                  exact ⟨3, 0, 7, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 82 := by omega
                subst h_eq
                exact ⟨2, 0, 7, 5, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_83_85 : n ≤ 84
              ·
                by_cases h_83_84 : n ≤ 83
                ·
                  have h_eq : n = 83 := by omega
                  subst h_eq
                  exact ⟨3, 3, 6, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 84 := by omega
                  subst h_eq
                  exact ⟨3, 3, 7, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 85 := by omega
                subst h_eq
                exact ⟨1, 0, 8, 0, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_86_90 : n ≤ 88
            ·
              by_cases h_86_88 : n ≤ 87
              ·
                by_cases h_86_87 : n ≤ 86
                ·
                  have h_eq : n = 86 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 1, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 87 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 88 := by omega
                subst h_eq
                exact ⟨3, 3, 7, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_89_90 : n ≤ 89
              ·
                have h_eq : n = 89 := by omega
                subst h_eq
                exact ⟨2, 0, 8, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 90 := by omega
                subst h_eq
                exact ⟨1, 0, 8, 3, by norm_num, by norm_num, by norm_num⟩
  ·
    by_cases h_91_180 : n ≤ 135
    ·
      by_cases h_91_135 : n ≤ 113
      ·
        by_cases h_91_113 : n ≤ 102
        ·
          by_cases h_91_102 : n ≤ 96
          ·
            by_cases h_91_96 : n ≤ 93
            ·
              by_cases h_91_93 : n ≤ 92
              ·
                by_cases h_91_92 : n ≤ 91
                ·
                  have h_eq : n = 91 := by omega
                  subst h_eq
                  exact ⟨2, 1, 8, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 92 := by omega
                  subst h_eq
                  exact ⟨3, 1, 7, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 93 := by omega
                subst h_eq
                exact ⟨1, 0, 7, 6, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_94_96 : n ≤ 95
              ·
                by_cases h_94_95 : n ≤ 94
                ·
                  have h_eq : n = 94 := by omega
                  subst h_eq
                  exact ⟨1, 1, 7, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 95 := by omega
                  subst h_eq
                  exact ⟨3, 2, 7, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 96 := by omega
                subst h_eq
                exact ⟨1, 0, 8, 4, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_97_102 : n ≤ 99
            ·
              by_cases h_97_99 : n ≤ 98
              ·
                by_cases h_97_98 : n ≤ 97
                ·
                  have h_eq : n = 97 := by omega
                  subst h_eq
                  exact ⟨1, 1, 8, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 98 := by omega
                  subst h_eq
                  exact ⟨3, 0, 8, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 99 := by omega
                subst h_eq
                exact ⟨3, 0, 8, 1, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_100_102 : n ≤ 101
              ·
                by_cases h_100_101 : n ≤ 100
                ·
                  have h_eq : n = 100 := by omega
                  subst h_eq
                  exact ⟨2, 0, 8, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 101 := by omega
                  subst h_eq
                  exact ⟨2, 2, 7, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 102 := by omega
                subst h_eq
                exact ⟨3, 2, 8, 0, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_103_113 : n ≤ 108
          ·
            by_cases h_103_108 : n ≤ 105
            ·
              by_cases h_103_105 : n ≤ 104
              ·
                by_cases h_103_104 : n ≤ 103
                ·
                  have h_eq : n = 103 := by omega
                  subst h_eq
                  exact ⟨3, 0, 8, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 104 := by omega
                  subst h_eq
                  exact ⟨2, 2, 8, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 105 := by omega
                subst h_eq
                exact ⟨3, 3, 7, 5, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_106_108 : n ≤ 107
              ·
                by_cases h_106_107 : n ≤ 106
                ·
                  have h_eq : n = 106 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 107 := by omega
                  subst h_eq
                  exact ⟨1, 1, 8, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 108 := by omega
                subst h_eq
                exact ⟨4, 2, 6, 6, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_109_113 : n ≤ 111
            ·
              by_cases h_109_111 : n ≤ 110
              ·
                by_cases h_109_110 : n ≤ 109
                ·
                  have h_eq : n = 109 := by omega
                  subst h_eq
                  exact ⟨3, 0, 8, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 110 := by omega
                  subst h_eq
                  exact ⟨2, 0, 8, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 111 := by omega
                subst h_eq
                exact ⟨6, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_112_113 : n ≤ 112
              ·
                have h_eq : n = 112 := by omega
                subst h_eq
                exact ⟨3, 3, 8, 0, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 113 := by omega
                subst h_eq
                exact ⟨3, 2, 8, 4, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_114_135 : n ≤ 124
        ·
          by_cases h_114_124 : n ≤ 119
          ·
            by_cases h_114_119 : n ≤ 116
            ·
              by_cases h_114_116 : n ≤ 115
              ·
                by_cases h_114_115 : n ≤ 114
                ·
                  have h_eq : n = 114 := by omega
                  subst h_eq
                  exact ⟨1, 0, 7, 7, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 115 := by omega
                  subst h_eq
                  exact ⟨1, 1, 7, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 116 := by omega
                subst h_eq
                exact ⟨3, 3, 8, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_117_119 : n ≤ 118
              ·
                by_cases h_117_118 : n ≤ 117
                ·
                  have h_eq : n = 117 := by omega
                  subst h_eq
                  exact ⟨4, 0, 8, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 118 := by omega
                  subst h_eq
                  exact ⟨2, 0, 7, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 119 := by omega
                subst h_eq
                exact ⟨3, 0, 8, 5, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_120_124 : n ≤ 122
            ·
              by_cases h_120_122 : n ≤ 121
              ·
                by_cases h_120_121 : n ≤ 120
                ·
                  have h_eq : n = 120 := by omega
                  subst h_eq
                  exact ⟨3, 1, 8, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 121 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 122 := by omega
                subst h_eq
                exact ⟨1, 0, 9, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_123_124 : n ≤ 123
              ·
                have h_eq : n = 123 := by omega
                subst h_eq
                exact ⟨1, 0, 9, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 124 := by omega
                subst h_eq
                exact ⟨5, 0, 7, 3, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_125_135 : n ≤ 130
          ·
            by_cases h_125_130 : n ≤ 127
            ·
              by_cases h_125_127 : n ≤ 126
              ·
                by_cases h_125_126 : n ≤ 125
                ·
                  have h_eq : n = 125 := by omega
                  subst h_eq
                  exact ⟨2, 0, 8, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 126 := by omega
                  subst h_eq
                  exact ⟨1, 0, 9, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 127 := by omega
                subst h_eq
                exact ⟨1, 1, 9, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_128_130 : n ≤ 129
              ·
                by_cases h_128_129 : n ≤ 128
                ·
                  have h_eq : n = 128 := by omega
                  subst h_eq
                  exact ⟨3, 1, 7, 7, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 129 := by omega
                  subst h_eq
                  exact ⟨2, 2, 8, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 130 := by omega
                subst h_eq
                exact ⟨2, 0, 9, 3, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_131_135 : n ≤ 133
            ·
              by_cases h_131_133 : n ≤ 132
              ·
                by_cases h_131_132 : n ≤ 131
                ·
                  have h_eq : n = 131 := by omega
                  subst h_eq
                  exact ⟨3, 2, 7, 7, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 132 := by omega
                  subst h_eq
                  exact ⟨1, 0, 9, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 133 := by omega
                subst h_eq
                exact ⟨1, 1, 9, 4, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_134_135 : n ≤ 134
              ·
                have h_eq : n = 134 := by omega
                subst h_eq
                exact ⟨2, 2, 9, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 135 := by omega
                subst h_eq
                exact ⟨3, 0, 9, 0, by norm_num, by norm_num, by norm_num⟩
    ·
      by_cases h_136_180 : n ≤ 158
      ·
        by_cases h_136_158 : n ≤ 147
        ·
          by_cases h_136_147 : n ≤ 141
          ·
            by_cases h_136_141 : n ≤ 138
            ·
              by_cases h_136_138 : n ≤ 137
              ·
                by_cases h_136_137 : n ≤ 136
                ·
                  have h_eq : n = 136 := by omega
                  subst h_eq
                  exact ⟨2, 0, 9, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 137 := by omega
                  subst h_eq
                  exact ⟨5, 3, 7, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 138 := by omega
                subst h_eq
                exact ⟨3, 2, 8, 6, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_139_141 : n ≤ 140
              ·
                by_cases h_139_140 : n ≤ 139
                ·
                  have h_eq : n = 139 := by omega
                  subst h_eq
                  exact ⟨3, 0, 9, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 140 := by omega
                  subst h_eq
                  exact ⟨2, 2, 9, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 141 := by omega
                subst h_eq
                exact ⟨3, 3, 7, 7, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_142_147 : n ≤ 144
            ·
              by_cases h_142_144 : n ≤ 143
              ·
                by_cases h_142_143 : n ≤ 142
                ·
                  have h_eq : n = 142 := by omega
                  subst h_eq
                  exact ⟨1, 0, 9, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 143 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 144 := by omega
                subst h_eq
                exact ⟨5, 2, 7, 5, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_145_147 : n ≤ 146
              ·
                by_cases h_145_146 : n ≤ 145
                ·
                  have h_eq : n = 145 := by omega
                  subst h_eq
                  exact ⟨3, 0, 9, 4, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 146 := by omega
                  subst h_eq
                  exact ⟨2, 0, 8, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 147 := by omega
                subst h_eq
                exact ⟨2, 1, 8, 7, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_148_158 : n ≤ 153
          ·
            by_cases h_148_153 : n ≤ 150
            ·
              by_cases h_148_150 : n ≤ 149
              ·
                by_cases h_148_149 : n ≤ 148
                ·
                  have h_eq : n = 148 := by omega
                  subst h_eq
                  exact ⟨3, 3, 8, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 149 := by omega
                  subst h_eq
                  exact ⟨3, 2, 9, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 150 := by omega
                subst h_eq
                exact ⟨2, 2, 8, 7, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_151_153 : n ≤ 152
              ·
                by_cases h_151_152 : n ≤ 151
                ·
                  have h_eq : n = 151 := by omega
                  subst h_eq
                  exact ⟨4, 3, 8, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 152 := by omega
                  subst h_eq
                  exact ⟨5, 0, 8, 3, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 153 := by omega
                subst h_eq
                exact ⟨3, 3, 9, 3, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_154_158 : n ≤ 156
            ·
              by_cases h_154_156 : n ≤ 155
              ·
                by_cases h_154_155 : n ≤ 154
                ·
                  have h_eq : n = 154 := by omega
                  subst h_eq
                  exact ⟨4, 0, 9, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 155 := by omega
                  subst h_eq
                  exact ⟨3, 0, 9, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 156 := by omega
                subst h_eq
                exact ⟨3, 0, 8, 7, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_157_158 : n ≤ 157
              ·
                have h_eq : n = 157 := by omega
                subst h_eq
                exact ⟨4, 2, 8, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 158 := by omega
                subst h_eq
                exact ⟨1, 0, 9, 6, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_159_180 : n ≤ 169
        ·
          by_cases h_159_169 : n ≤ 164
          ·
            by_cases h_159_164 : n ≤ 161
            ·
              by_cases h_159_161 : n ≤ 160
              ·
                by_cases h_159_160 : n ≤ 159
                ·
                  have h_eq : n = 159 := by omega
                  subst h_eq
                  exact ⟨3, 2, 9, 5, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 160 := by omega
                  subst h_eq
                  exact ⟨3, 2, 8, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 161 := by omega
                subst h_eq
                exact ⟨2, 0, 9, 6, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_162_164 : n ≤ 163
              ·
                by_cases h_162_163 : n ≤ 162
                ·
                  have h_eq : n = 162 := by omega
                  subst h_eq
                  exact ⟨2, 1, 9, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 163 := by omega
                  subst h_eq
                  exact ⟨6, 3, 5, 5, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 164 := by omega
                subst h_eq
                exact ⟨4, 0, 9, 4, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_165_169 : n ≤ 167
            ·
              by_cases h_165_167 : n ≤ 166
              ·
                by_cases h_165_166 : n ≤ 165
                ·
                  have h_eq : n = 165 := by omega
                  subst h_eq
                  exact ⟨2, 2, 9, 6, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 166 := by omega
                  subst h_eq
                  exact ⟨4, 3, 8, 6, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 167 := by omega
                subst h_eq
                exact ⟨1, 0, 10, 0, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_168_169 : n ≤ 168
              ·
                have h_eq : n = 168 := by omega
                subst h_eq
                exact ⟨1, 0, 10, 2, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 169 := by omega
                subst h_eq
                exact ⟨1, 1, 10, 2, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases h_170_180 : n ≤ 175
          ·
            by_cases h_170_175 : n ≤ 172
            ·
              by_cases h_170_172 : n ≤ 171
              ·
                by_cases h_170_171 : n ≤ 170
                ·
                  have h_eq : n = 170 := by omega
                  subst h_eq
                  exact ⟨2, 0, 10, 0, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 171 := by omega
                  subst h_eq
                  exact ⟨1, 0, 8, 8, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 172 := by omega
                subst h_eq
                exact ⟨1, 1, 10, 3, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_173_175 : n ≤ 174
              ·
                by_cases h_173_174 : n ≤ 173
                ·
                  have h_eq : n = 173 := by omega
                  subst h_eq
                  exact ⟨6, 2, 7, 3, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 174 := by omega
                  subst h_eq
                  exact ⟨2, 0, 8, 8, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 175 := by omega
                subst h_eq
                exact ⟨2, 0, 10, 3, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases h_176_180 : n ≤ 178
            ·
              by_cases h_176_178 : n ≤ 177
              ·
                by_cases h_176_177 : n ≤ 176
                ·
                  have h_eq : n = 176 := by omega
                  subst h_eq
                  exact ⟨2, 2, 10, 2, by norm_num, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 177 := by omega
                  subst h_eq
                  exact ⟨1, 0, 10, 4, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 178 := by omega
                subst h_eq
                exact ⟨1, 1, 10, 4, by norm_num, by norm_num, by norm_num⟩
            ·
              by_cases h_179_180 : n ≤ 179
              ·
                have h_eq : n = 179 := by omega
                subst h_eq
                exact ⟨1, 0, 9, 7, by norm_num, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 180 := by omega
                subst h_eq
                exact ⟨3, 0, 10, 0, by norm_num, by norm_num, by norm_num⟩
