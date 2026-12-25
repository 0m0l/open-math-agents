import OMAReductions.R_oeis_a085068_R3
import Mathlib

/-!
  Threshold split for H2 of oeis-a085068.R3 at t = 149.
  For every t ≤ 149, we exhibit an explicit iterate j such that 3 ∣ ((fun x => (4*x+2)/3)^[j] (36*t+26)).
  The leftover is every t > 149.
-/

namespace OMA.R_oeis_a085068_R3_H2_R1

private theorem exists_0 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*0+26) := ⟨3, by decide⟩
private theorem exists_1 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*1+26) := ⟨2, by decide⟩
private theorem exists_2 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*2+26) := ⟨3, by decide⟩
private theorem exists_3 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*3+26) := ⟨4, by decide⟩
private theorem exists_4 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*4+26) := ⟨2, by decide⟩
private theorem exists_5 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*5+26) := ⟨4, by decide⟩
private theorem exists_6 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*6+26) := ⟨5, by decide⟩
private theorem exists_7 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*7+26) := ⟨2, by decide⟩
private theorem exists_8 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*8+26) := ⟨6, by decide⟩
private theorem exists_9 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*9+26) := ⟨3, by decide⟩
private theorem exists_10 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*10+26) := ⟨2, by decide⟩
private theorem exists_11 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*11+26) := ⟨3, by decide⟩
private theorem exists_12 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*12+26) := ⟨10, by decide⟩
private theorem exists_13 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*13+26) := ⟨2, by decide⟩
private theorem exists_14 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*14+26) := ⟨5, by decide⟩
private theorem exists_15 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*15+26) := ⟨4, by decide⟩
private theorem exists_16 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*16+26) := ⟨2, by decide⟩
private theorem exists_17 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*17+26) := ⟨4, by decide⟩
private theorem exists_18 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*18+26) := ⟨3, by decide⟩
private theorem exists_19 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*19+26) := ⟨2, by decide⟩
private theorem exists_20 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*20+26) := ⟨3, by decide⟩
private theorem exists_21 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*21+26) := ⟨11, by decide⟩
private theorem exists_22 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*22+26) := ⟨2, by decide⟩
private theorem exists_23 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*23+26) := ⟨5, by decide⟩
private theorem exists_24 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*24+26) := ⟨7, by decide⟩
private theorem exists_25 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*25+26) := ⟨2, by decide⟩
private theorem exists_26 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*26+26) := ⟨7, by decide⟩
private theorem exists_27 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*27+26) := ⟨3, by decide⟩
private theorem exists_28 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*28+26) := ⟨2, by decide⟩
private theorem exists_29 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*29+26) := ⟨3, by decide⟩
private theorem exists_30 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*30+26) := ⟨4, by decide⟩
private theorem exists_31 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*31+26) := ⟨2, by decide⟩
private theorem exists_32 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*32+26) := ⟨4, by decide⟩
private theorem exists_33 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*33+26) := ⟨7, by decide⟩
private theorem exists_34 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*34+26) := ⟨2, by decide⟩
private theorem exists_35 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*35+26) := ⟨7, by decide⟩
private theorem exists_36 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*36+26) := ⟨3, by decide⟩
private theorem exists_37 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*37+26) := ⟨2, by decide⟩
private theorem exists_38 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*38+26) := ⟨3, by decide⟩
private theorem exists_39 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*39+26) := ⟨5, by decide⟩
private theorem exists_40 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*40+26) := ⟨2, by decide⟩
private theorem exists_41 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*41+26) := ⟨7, by decide⟩
private theorem exists_42 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*42+26) := ⟨4, by decide⟩
private theorem exists_43 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*43+26) := ⟨2, by decide⟩
private theorem exists_44 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*44+26) := ⟨4, by decide⟩
private theorem exists_45 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*45+26) := ⟨3, by decide⟩
private theorem exists_46 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*46+26) := ⟨2, by decide⟩
private theorem exists_47 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*47+26) := ⟨3, by decide⟩
private theorem exists_48 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*48+26) := ⟨5, by decide⟩
private theorem exists_49 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*49+26) := ⟨2, by decide⟩
private theorem exists_50 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*50+26) := ⟨6, by decide⟩
private theorem exists_51 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*51+26) := ⟨6, by decide⟩
private theorem exists_52 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*52+26) := ⟨2, by decide⟩
private theorem exists_53 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*53+26) := ⟨5, by decide⟩
private theorem exists_54 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*54+26) := ⟨3, by decide⟩
private theorem exists_55 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*55+26) := ⟨2, by decide⟩
private theorem exists_56 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*56+26) := ⟨3, by decide⟩
private theorem exists_57 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*57+26) := ⟨4, by decide⟩
private theorem exists_58 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*58+26) := ⟨2, by decide⟩
private theorem exists_59 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*59+26) := ⟨4, by decide⟩
private theorem exists_60 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*60+26) := ⟨7, by decide⟩
private theorem exists_61 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*61+26) := ⟨2, by decide⟩
private theorem exists_62 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*62+26) := ⟨5, by decide⟩
private theorem exists_63 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*63+26) := ⟨3, by decide⟩
private theorem exists_64 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*64+26) := ⟨2, by decide⟩
private theorem exists_65 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*65+26) := ⟨3, by decide⟩
private theorem exists_66 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*66+26) := ⟨7, by decide⟩
private theorem exists_67 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*67+26) := ⟨2, by decide⟩
private theorem exists_68 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*68+26) := ⟨7, by decide⟩
private theorem exists_69 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*69+26) := ⟨4, by decide⟩
private theorem exists_70 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*70+26) := ⟨2, by decide⟩
private theorem exists_71 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*71+26) := ⟨4, by decide⟩
private theorem exists_72 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*72+26) := ⟨3, by decide⟩
private theorem exists_73 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*73+26) := ⟨2, by decide⟩
private theorem exists_74 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*74+26) := ⟨3, by decide⟩
private theorem exists_75 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*75+26) := ⟨7, by decide⟩
private theorem exists_76 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*76+26) := ⟨2, by decide⟩
private theorem exists_77 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*77+26) := ⟨7, by decide⟩
private theorem exists_78 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*78+26) := ⟨5, by decide⟩
private theorem exists_79 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*79+26) := ⟨2, by decide⟩
private theorem exists_80 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*80+26) := ⟨11, by decide⟩
private theorem exists_81 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*81+26) := ⟨3, by decide⟩
private theorem exists_82 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*82+26) := ⟨2, by decide⟩
private theorem exists_83 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*83+26) := ⟨3, by decide⟩
private theorem exists_84 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*84+26) := ⟨4, by decide⟩
private theorem exists_85 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*85+26) := ⟨2, by decide⟩
private theorem exists_86 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*86+26) := ⟨4, by decide⟩
private theorem exists_87 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*87+26) := ⟨5, by decide⟩
private theorem exists_88 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*88+26) := ⟨2, by decide⟩
private theorem exists_89 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*89+26) := ⟨11, by decide⟩
private theorem exists_90 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*90+26) := ⟨3, by decide⟩
private theorem exists_91 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*91+26) := ⟨2, by decide⟩
private theorem exists_92 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*92+26) := ⟨3, by decide⟩
private theorem exists_93 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*93+26) := ⟨6, by decide⟩
private theorem exists_94 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*94+26) := ⟨2, by decide⟩
private theorem exists_95 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*95+26) := ⟨5, by decide⟩
private theorem exists_96 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*96+26) := ⟨4, by decide⟩
private theorem exists_97 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*97+26) := ⟨2, by decide⟩
private theorem exists_98 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*98+26) := ⟨4, by decide⟩
private theorem exists_99 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*99+26) := ⟨3, by decide⟩
private theorem exists_100 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*100+26) := ⟨2, by decide⟩
private theorem exists_101 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*101+26) := ⟨3, by decide⟩
private theorem exists_102 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*102+26) := ⟨7, by decide⟩
private theorem exists_103 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*103+26) := ⟨2, by decide⟩
private theorem exists_104 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*104+26) := ⟨5, by decide⟩
private theorem exists_105 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*105+26) := ⟨6, by decide⟩
private theorem exists_106 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*106+26) := ⟨2, by decide⟩
private theorem exists_107 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*107+26) := ⟨6, by decide⟩
private theorem exists_108 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*108+26) := ⟨3, by decide⟩
private theorem exists_109 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*109+26) := ⟨2, by decide⟩
private theorem exists_110 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*110+26) := ⟨3, by decide⟩
private theorem exists_111 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*111+26) := ⟨4, by decide⟩
private theorem exists_112 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*112+26) := ⟨2, by decide⟩
private theorem exists_113 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*113+26) := ⟨4, by decide⟩
private theorem exists_114 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*114+26) := ⟨16, by decide⟩
private theorem exists_115 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*115+26) := ⟨2, by decide⟩
private theorem exists_116 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*116+26) := ⟨13, by decide⟩
private theorem exists_117 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*117+26) := ⟨3, by decide⟩
private theorem exists_118 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*118+26) := ⟨2, by decide⟩
private theorem exists_119 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*119+26) := ⟨3, by decide⟩
private theorem exists_120 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*120+26) := ⟨5, by decide⟩
private theorem exists_121 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*121+26) := ⟨2, by decide⟩
private theorem exists_122 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*122+26) := ⟨12, by decide⟩
private theorem exists_123 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*123+26) := ⟨4, by decide⟩
private theorem exists_124 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*124+26) := ⟨2, by decide⟩
private theorem exists_125 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*125+26) := ⟨4, by decide⟩
private theorem exists_126 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*126+26) := ⟨3, by decide⟩
private theorem exists_127 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*127+26) := ⟨2, by decide⟩
private theorem exists_128 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*128+26) := ⟨3, by decide⟩
private theorem exists_129 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*129+26) := ⟨5, by decide⟩
private theorem exists_130 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*130+26) := ⟨2, by decide⟩
private theorem exists_131 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*131+26) := ⟨8, by decide⟩
private theorem exists_132 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*132+26) := ⟨7, by decide⟩
private theorem exists_133 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*133+26) := ⟨2, by decide⟩
private theorem exists_134 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*134+26) := ⟨5, by decide⟩
private theorem exists_135 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*135+26) := ⟨3, by decide⟩
private theorem exists_136 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*136+26) := ⟨2, by decide⟩
private theorem exists_137 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*137+26) := ⟨3, by decide⟩
private theorem exists_138 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*138+26) := ⟨4, by decide⟩
private theorem exists_139 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*139+26) := ⟨2, by decide⟩
private theorem exists_140 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*140+26) := ⟨4, by decide⟩
private theorem exists_141 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*141+26) := ⟨6, by decide⟩
private theorem exists_142 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*142+26) := ⟨2, by decide⟩
private theorem exists_143 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*143+26) := ⟨5, by decide⟩
private theorem exists_144 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*144+26) := ⟨3, by decide⟩
private theorem exists_145 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*145+26) := ⟨2, by decide⟩
private theorem exists_146 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*146+26) := ⟨3, by decide⟩
private theorem exists_147 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*147+26) := ⟨6, by decide⟩
private theorem exists_148 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*148+26) := ⟨2, by decide⟩
private theorem exists_149 : ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*149+26) := ⟨6, by decide⟩
private theorem exists_block_0_24 (t : ℕ) (hlo : 0 ≤ t) (hhi : t ≤ 24) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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
private theorem exists_block_25_49 (t : ℕ) (hlo : 25 ≤ t) (hhi : t ≤ 49) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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
private theorem exists_block_50_74 (t : ℕ) (hlo : 50 ≤ t) (hhi : t ≤ 74) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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
private theorem exists_block_75_99 (t : ℕ) (hlo : 75 ≤ t) (hhi : t ≤ 99) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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
private theorem exists_block_100_124 (t : ℕ) (hlo : 100 ≤ t) (hhi : t ≤ 124) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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
private theorem exists_block_125_149 (t : ℕ) (hlo : 125 ≤ t) (hhi : t ≤ 149) :
    ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26) := by
  interval_cases t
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

def H1 : Prop := ∀ t : ℕ, t ≤ 149 → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26)

def H2 : Prop := ∀ t : ℕ, 149 < t → ∃ j : ℕ, 3 ∣ (fun x : ℕ => (4*x+2)/3)^[j] (36*t+26)

theorem H1_holds : H1 := by
  intro t ht
  rcases Nat.lt_or_ge t 25 with h25 | h25
  · exact exists_block_0_24 t (Nat.zero_le t) (Nat.lt_succ_iff.mp h25)
  rcases Nat.lt_or_ge t 50 with h50 | h50
  · exact exists_block_25_49 t h25 (Nat.lt_succ_iff.mp h50)
  rcases Nat.lt_or_ge t 75 with h75 | h75
  · exact exists_block_50_74 t h50 (Nat.lt_succ_iff.mp h75)
  rcases Nat.lt_or_ge t 100 with h100 | h100
  · exact exists_block_75_99 t h75 (Nat.lt_succ_iff.mp h100)
  rcases Nat.lt_or_ge t 125 with h125 | h125
  · exact exists_block_100_124 t h100 (Nat.lt_succ_iff.mp h125)
  exact exists_block_125_149 t h125 ht

theorem main : H1 → H2 → OMA.R_oeis_a085068_R3.H2 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 149 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_oeis_a085068_R3_H2_R1
