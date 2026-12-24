import OMAReductions.R_oeis_a230030_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a230030.R1.H1.R1 at k = 149.
  For every k ≤ 149, we exhibit a base-5 digit d > 1 of 25*k^2 + 32*k + 10.
  The leftover is every k > 149.
-/

namespace OMA.R_oeis_a230030_R1_H1_R1_H2_R1

private theorem exists_0 : ∃ d ∈ Nat.digits 5 (25*0^2 + 32*0 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_1 : ∃ d ∈ Nat.digits 5 (25*1^2 + 32*1 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_2 : ∃ d ∈ Nat.digits 5 (25*2^2 + 32*2 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_3 : ∃ d ∈ Nat.digits 5 (25*3^2 + 32*3 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_4 : ∃ d ∈ Nat.digits 5 (25*4^2 + 32*4 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_5 : ∃ d ∈ Nat.digits 5 (25*5^2 + 32*5 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_6 : ∃ d ∈ Nat.digits 5 (25*6^2 + 32*6 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_7 : ∃ d ∈ Nat.digits 5 (25*7^2 + 32*7 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_8 : ∃ d ∈ Nat.digits 5 (25*8^2 + 32*8 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_9 : ∃ d ∈ Nat.digits 5 (25*9^2 + 32*9 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_10 : ∃ d ∈ Nat.digits 5 (25*10^2 + 32*10 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_11 : ∃ d ∈ Nat.digits 5 (25*11^2 + 32*11 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_12 : ∃ d ∈ Nat.digits 5 (25*12^2 + 32*12 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_13 : ∃ d ∈ Nat.digits 5 (25*13^2 + 32*13 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_14 : ∃ d ∈ Nat.digits 5 (25*14^2 + 32*14 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_15 : ∃ d ∈ Nat.digits 5 (25*15^2 + 32*15 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_16 : ∃ d ∈ Nat.digits 5 (25*16^2 + 32*16 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_17 : ∃ d ∈ Nat.digits 5 (25*17^2 + 32*17 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_18 : ∃ d ∈ Nat.digits 5 (25*18^2 + 32*18 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_19 : ∃ d ∈ Nat.digits 5 (25*19^2 + 32*19 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_20 : ∃ d ∈ Nat.digits 5 (25*20^2 + 32*20 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_21 : ∃ d ∈ Nat.digits 5 (25*21^2 + 32*21 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_22 : ∃ d ∈ Nat.digits 5 (25*22^2 + 32*22 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_23 : ∃ d ∈ Nat.digits 5 (25*23^2 + 32*23 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_24 : ∃ d ∈ Nat.digits 5 (25*24^2 + 32*24 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_25 : ∃ d ∈ Nat.digits 5 (25*25^2 + 32*25 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_26 : ∃ d ∈ Nat.digits 5 (25*26^2 + 32*26 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_27 : ∃ d ∈ Nat.digits 5 (25*27^2 + 32*27 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_28 : ∃ d ∈ Nat.digits 5 (25*28^2 + 32*28 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_29 : ∃ d ∈ Nat.digits 5 (25*29^2 + 32*29 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_30 : ∃ d ∈ Nat.digits 5 (25*30^2 + 32*30 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_31 : ∃ d ∈ Nat.digits 5 (25*31^2 + 32*31 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_32 : ∃ d ∈ Nat.digits 5 (25*32^2 + 32*32 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_33 : ∃ d ∈ Nat.digits 5 (25*33^2 + 32*33 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_34 : ∃ d ∈ Nat.digits 5 (25*34^2 + 32*34 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_35 : ∃ d ∈ Nat.digits 5 (25*35^2 + 32*35 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_36 : ∃ d ∈ Nat.digits 5 (25*36^2 + 32*36 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_37 : ∃ d ∈ Nat.digits 5 (25*37^2 + 32*37 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_38 : ∃ d ∈ Nat.digits 5 (25*38^2 + 32*38 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_39 : ∃ d ∈ Nat.digits 5 (25*39^2 + 32*39 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_40 : ∃ d ∈ Nat.digits 5 (25*40^2 + 32*40 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_41 : ∃ d ∈ Nat.digits 5 (25*41^2 + 32*41 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_42 : ∃ d ∈ Nat.digits 5 (25*42^2 + 32*42 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_43 : ∃ d ∈ Nat.digits 5 (25*43^2 + 32*43 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_44 : ∃ d ∈ Nat.digits 5 (25*44^2 + 32*44 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_45 : ∃ d ∈ Nat.digits 5 (25*45^2 + 32*45 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_46 : ∃ d ∈ Nat.digits 5 (25*46^2 + 32*46 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_47 : ∃ d ∈ Nat.digits 5 (25*47^2 + 32*47 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_48 : ∃ d ∈ Nat.digits 5 (25*48^2 + 32*48 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_49 : ∃ d ∈ Nat.digits 5 (25*49^2 + 32*49 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_50 : ∃ d ∈ Nat.digits 5 (25*50^2 + 32*50 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_51 : ∃ d ∈ Nat.digits 5 (25*51^2 + 32*51 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_52 : ∃ d ∈ Nat.digits 5 (25*52^2 + 32*52 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_53 : ∃ d ∈ Nat.digits 5 (25*53^2 + 32*53 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_54 : ∃ d ∈ Nat.digits 5 (25*54^2 + 32*54 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_55 : ∃ d ∈ Nat.digits 5 (25*55^2 + 32*55 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_56 : ∃ d ∈ Nat.digits 5 (25*56^2 + 32*56 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_57 : ∃ d ∈ Nat.digits 5 (25*57^2 + 32*57 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_58 : ∃ d ∈ Nat.digits 5 (25*58^2 + 32*58 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_59 : ∃ d ∈ Nat.digits 5 (25*59^2 + 32*59 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_60 : ∃ d ∈ Nat.digits 5 (25*60^2 + 32*60 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_61 : ∃ d ∈ Nat.digits 5 (25*61^2 + 32*61 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_62 : ∃ d ∈ Nat.digits 5 (25*62^2 + 32*62 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_63 : ∃ d ∈ Nat.digits 5 (25*63^2 + 32*63 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_64 : ∃ d ∈ Nat.digits 5 (25*64^2 + 32*64 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_65 : ∃ d ∈ Nat.digits 5 (25*65^2 + 32*65 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_66 : ∃ d ∈ Nat.digits 5 (25*66^2 + 32*66 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_67 : ∃ d ∈ Nat.digits 5 (25*67^2 + 32*67 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_68 : ∃ d ∈ Nat.digits 5 (25*68^2 + 32*68 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_69 : ∃ d ∈ Nat.digits 5 (25*69^2 + 32*69 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_70 : ∃ d ∈ Nat.digits 5 (25*70^2 + 32*70 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_71 : ∃ d ∈ Nat.digits 5 (25*71^2 + 32*71 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_72 : ∃ d ∈ Nat.digits 5 (25*72^2 + 32*72 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_73 : ∃ d ∈ Nat.digits 5 (25*73^2 + 32*73 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_74 : ∃ d ∈ Nat.digits 5 (25*74^2 + 32*74 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_75 : ∃ d ∈ Nat.digits 5 (25*75^2 + 32*75 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_76 : ∃ d ∈ Nat.digits 5 (25*76^2 + 32*76 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_77 : ∃ d ∈ Nat.digits 5 (25*77^2 + 32*77 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_78 : ∃ d ∈ Nat.digits 5 (25*78^2 + 32*78 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_79 : ∃ d ∈ Nat.digits 5 (25*79^2 + 32*79 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_80 : ∃ d ∈ Nat.digits 5 (25*80^2 + 32*80 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_81 : ∃ d ∈ Nat.digits 5 (25*81^2 + 32*81 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_82 : ∃ d ∈ Nat.digits 5 (25*82^2 + 32*82 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_83 : ∃ d ∈ Nat.digits 5 (25*83^2 + 32*83 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_84 : ∃ d ∈ Nat.digits 5 (25*84^2 + 32*84 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_85 : ∃ d ∈ Nat.digits 5 (25*85^2 + 32*85 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_86 : ∃ d ∈ Nat.digits 5 (25*86^2 + 32*86 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_87 : ∃ d ∈ Nat.digits 5 (25*87^2 + 32*87 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_88 : ∃ d ∈ Nat.digits 5 (25*88^2 + 32*88 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_89 : ∃ d ∈ Nat.digits 5 (25*89^2 + 32*89 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_90 : ∃ d ∈ Nat.digits 5 (25*90^2 + 32*90 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_91 : ∃ d ∈ Nat.digits 5 (25*91^2 + 32*91 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_92 : ∃ d ∈ Nat.digits 5 (25*92^2 + 32*92 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_93 : ∃ d ∈ Nat.digits 5 (25*93^2 + 32*93 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_94 : ∃ d ∈ Nat.digits 5 (25*94^2 + 32*94 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_95 : ∃ d ∈ Nat.digits 5 (25*95^2 + 32*95 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_96 : ∃ d ∈ Nat.digits 5 (25*96^2 + 32*96 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_97 : ∃ d ∈ Nat.digits 5 (25*97^2 + 32*97 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_98 : ∃ d ∈ Nat.digits 5 (25*98^2 + 32*98 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_99 : ∃ d ∈ Nat.digits 5 (25*99^2 + 32*99 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_100 : ∃ d ∈ Nat.digits 5 (25*100^2 + 32*100 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_101 : ∃ d ∈ Nat.digits 5 (25*101^2 + 32*101 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_102 : ∃ d ∈ Nat.digits 5 (25*102^2 + 32*102 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_103 : ∃ d ∈ Nat.digits 5 (25*103^2 + 32*103 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_104 : ∃ d ∈ Nat.digits 5 (25*104^2 + 32*104 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_105 : ∃ d ∈ Nat.digits 5 (25*105^2 + 32*105 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_106 : ∃ d ∈ Nat.digits 5 (25*106^2 + 32*106 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_107 : ∃ d ∈ Nat.digits 5 (25*107^2 + 32*107 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_108 : ∃ d ∈ Nat.digits 5 (25*108^2 + 32*108 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_109 : ∃ d ∈ Nat.digits 5 (25*109^2 + 32*109 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_110 : ∃ d ∈ Nat.digits 5 (25*110^2 + 32*110 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_111 : ∃ d ∈ Nat.digits 5 (25*111^2 + 32*111 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_112 : ∃ d ∈ Nat.digits 5 (25*112^2 + 32*112 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_113 : ∃ d ∈ Nat.digits 5 (25*113^2 + 32*113 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_114 : ∃ d ∈ Nat.digits 5 (25*114^2 + 32*114 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_115 : ∃ d ∈ Nat.digits 5 (25*115^2 + 32*115 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_116 : ∃ d ∈ Nat.digits 5 (25*116^2 + 32*116 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_117 : ∃ d ∈ Nat.digits 5 (25*117^2 + 32*117 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_118 : ∃ d ∈ Nat.digits 5 (25*118^2 + 32*118 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_119 : ∃ d ∈ Nat.digits 5 (25*119^2 + 32*119 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_120 : ∃ d ∈ Nat.digits 5 (25*120^2 + 32*120 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_121 : ∃ d ∈ Nat.digits 5 (25*121^2 + 32*121 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_122 : ∃ d ∈ Nat.digits 5 (25*122^2 + 32*122 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_123 : ∃ d ∈ Nat.digits 5 (25*123^2 + 32*123 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_124 : ∃ d ∈ Nat.digits 5 (25*124^2 + 32*124 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_125 : ∃ d ∈ Nat.digits 5 (25*125^2 + 32*125 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_126 : ∃ d ∈ Nat.digits 5 (25*126^2 + 32*126 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_127 : ∃ d ∈ Nat.digits 5 (25*127^2 + 32*127 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_128 : ∃ d ∈ Nat.digits 5 (25*128^2 + 32*128 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_129 : ∃ d ∈ Nat.digits 5 (25*129^2 + 32*129 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_130 : ∃ d ∈ Nat.digits 5 (25*130^2 + 32*130 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_131 : ∃ d ∈ Nat.digits 5 (25*131^2 + 32*131 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_132 : ∃ d ∈ Nat.digits 5 (25*132^2 + 32*132 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_133 : ∃ d ∈ Nat.digits 5 (25*133^2 + 32*133 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_134 : ∃ d ∈ Nat.digits 5 (25*134^2 + 32*134 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_135 : ∃ d ∈ Nat.digits 5 (25*135^2 + 32*135 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_136 : ∃ d ∈ Nat.digits 5 (25*136^2 + 32*136 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_137 : ∃ d ∈ Nat.digits 5 (25*137^2 + 32*137 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_138 : ∃ d ∈ Nat.digits 5 (25*138^2 + 32*138 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_139 : ∃ d ∈ Nat.digits 5 (25*139^2 + 32*139 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_140 : ∃ d ∈ Nat.digits 5 (25*140^2 + 32*140 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_141 : ∃ d ∈ Nat.digits 5 (25*141^2 + 32*141 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_142 : ∃ d ∈ Nat.digits 5 (25*142^2 + 32*142 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_143 : ∃ d ∈ Nat.digits 5 (25*143^2 + 32*143 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_144 : ∃ d ∈ Nat.digits 5 (25*144^2 + 32*144 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_145 : ∃ d ∈ Nat.digits 5 (25*145^2 + 32*145 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_146 : ∃ d ∈ Nat.digits 5 (25*146^2 + 32*146 + 10), 1 < d := ⟨2, by decide, by norm_num⟩
private theorem exists_147 : ∃ d ∈ Nat.digits 5 (25*147^2 + 32*147 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_148 : ∃ d ∈ Nat.digits 5 (25*148^2 + 32*148 + 10), 1 < d := ⟨4, by decide, by norm_num⟩
private theorem exists_149 : ∃ d ∈ Nat.digits 5 (25*149^2 + 32*149 + 10), 1 < d := ⟨3, by decide, by norm_num⟩
private theorem exists_block_0_24 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 24) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
private theorem exists_block_25_49 (k : ℕ) (hlo : 25 ≤ k) (hhi : k ≤ 49) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
private theorem exists_block_50_74 (k : ℕ) (hlo : 50 ≤ k) (hhi : k ≤ 74) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
private theorem exists_block_75_99 (k : ℕ) (hlo : 75 ≤ k) (hhi : k ≤ 99) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
private theorem exists_block_100_124 (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 124) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
private theorem exists_block_125_149 (k : ℕ) (hlo : 125 ≤ k) (hhi : k ≤ 149) :
    ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d := by
  interval_cases k
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149

def H1 : Prop := ∀ k : ℕ, k ≤ 149 → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

def H2 : Prop := ∀ k : ℕ, 149 < k → ∃ d ∈ Nat.digits 5 (25*k^2 + 32*k + 10), 1 < d

theorem H1_holds : H1 := by
  intro k hk
  rcases Nat.lt_or_ge k 25 with h25 | h25
  · exact exists_block_0_24 k (Nat.zero_le k) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge k 50 with h50 | h50
  · exact exists_block_25_49 k h25 (Nat.lt_succ_iff.mp h50)
  rcases Nat.lt_or_ge k 75 with h75 | h75
  · exact exists_block_50_74 k h50 (Nat.lt_succ_iff.mp h75)
  rcases Nat.lt_or_ge k 100 with h100 | h100
  · exact exists_block_75_99 k h75 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge k 125 with h125 | h125
  · exact exists_block_100_124 k h100 (Nat.lt_succ_iff.mp h125)
  exact exists_block_125_149 k h125 hk

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1.H2 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 149 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a230030_R1_H1_R1_H2_R1
