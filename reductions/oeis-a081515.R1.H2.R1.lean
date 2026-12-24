import OMAReductions.R_oeis_a081515_R1
import Mathlib

/-
  Every n with 71 ≤ n ≤ 220 has a prime q with n(n+1)/2 ≤ q ≤ n(n+1)/2 + n/4.
  The leftover is every n > 220.
-/

namespace OMA.R_oeis_a081515_R1_H2_R1

private theorem exists_71 : ∃ q : ℕ, q.Prime ∧ 71*(71+1)/2 ≤ q ∧ q ≤ 71*(71+1)/2+71/4 :=
  ⟨2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ q : ℕ, q.Prime ∧ 72*(72+1)/2 ≤ q ∧ q ≤ 72*(72+1)/2+72/4 :=
  ⟨2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ q : ℕ, q.Prime ∧ 73*(73+1)/2 ≤ q ∧ q ≤ 73*(73+1)/2+73/4 :=
  ⟨2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ q : ℕ, q.Prime ∧ 74*(74+1)/2 ≤ q ∧ q ≤ 74*(74+1)/2+74/4 :=
  ⟨2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ q : ℕ, q.Prime ∧ 75*(75+1)/2 ≤ q ∧ q ≤ 75*(75+1)/2+75/4 :=
  ⟨2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ q : ℕ, q.Prime ∧ 76*(76+1)/2 ≤ q ∧ q ≤ 76*(76+1)/2+76/4 :=
  ⟨2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ q : ℕ, q.Prime ∧ 77*(77+1)/2 ≤ q ∧ q ≤ 77*(77+1)/2+77/4 :=
  ⟨3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ q : ℕ, q.Prime ∧ 78*(78+1)/2 ≤ q ∧ q ≤ 78*(78+1)/2+78/4 :=
  ⟨3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ q : ℕ, q.Prime ∧ 79*(79+1)/2 ≤ q ∧ q ≤ 79*(79+1)/2+79/4 :=
  ⟨3163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ q : ℕ, q.Prime ∧ 80*(80+1)/2 ≤ q ∧ q ≤ 80*(80+1)/2+80/4 :=
  ⟨3251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ q : ℕ, q.Prime ∧ 81*(81+1)/2 ≤ q ∧ q ≤ 81*(81+1)/2+81/4 :=
  ⟨3323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ q : ℕ, q.Prime ∧ 82*(82+1)/2 ≤ q ∧ q ≤ 82*(82+1)/2+82/4 :=
  ⟨3407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ q : ℕ, q.Prime ∧ 83*(83+1)/2 ≤ q ∧ q ≤ 83*(83+1)/2+83/4 :=
  ⟨3491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ q : ℕ, q.Prime ∧ 84*(84+1)/2 ≤ q ∧ q ≤ 84*(84+1)/2+84/4 :=
  ⟨3571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ q : ℕ, q.Prime ∧ 85*(85+1)/2 ≤ q ∧ q ≤ 85*(85+1)/2+85/4 :=
  ⟨3659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ q : ℕ, q.Prime ∧ 86*(86+1)/2 ≤ q ∧ q ≤ 86*(86+1)/2+86/4 :=
  ⟨3761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ q : ℕ, q.Prime ∧ 87*(87+1)/2 ≤ q ∧ q ≤ 87*(87+1)/2+87/4 :=
  ⟨3833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ q : ℕ, q.Prime ∧ 88*(88+1)/2 ≤ q ∧ q ≤ 88*(88+1)/2+88/4 :=
  ⟨3917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ q : ℕ, q.Prime ∧ 89*(89+1)/2 ≤ q ∧ q ≤ 89*(89+1)/2+89/4 :=
  ⟨4007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ q : ℕ, q.Prime ∧ 90*(90+1)/2 ≤ q ∧ q ≤ 90*(90+1)/2+90/4 :=
  ⟨4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ q : ℕ, q.Prime ∧ 91*(91+1)/2 ≤ q ∧ q ≤ 91*(91+1)/2+91/4 :=
  ⟨4201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ q : ℕ, q.Prime ∧ 92*(92+1)/2 ≤ q ∧ q ≤ 92*(92+1)/2+92/4 :=
  ⟨4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ q : ℕ, q.Prime ∧ 93*(93+1)/2 ≤ q ∧ q ≤ 93*(93+1)/2+93/4 :=
  ⟨4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ q : ℕ, q.Prime ∧ 94*(94+1)/2 ≤ q ∧ q ≤ 94*(94+1)/2+94/4 :=
  ⟨4481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ q : ℕ, q.Prime ∧ 95*(95+1)/2 ≤ q ∧ q ≤ 95*(95+1)/2+95/4 :=
  ⟨4561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ q : ℕ, q.Prime ∧ 96*(96+1)/2 ≤ q ∧ q ≤ 96*(96+1)/2+96/4 :=
  ⟨4657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ q : ℕ, q.Prime ∧ 97*(97+1)/2 ≤ q ∧ q ≤ 97*(97+1)/2+97/4 :=
  ⟨4759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ q : ℕ, q.Prime ∧ 98*(98+1)/2 ≤ q ∧ q ≤ 98*(98+1)/2+98/4 :=
  ⟨4861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ q : ℕ, q.Prime ∧ 99*(99+1)/2 ≤ q ∧ q ≤ 99*(99+1)/2+99/4 :=
  ⟨4951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ q : ℕ, q.Prime ∧ 100*(100+1)/2 ≤ q ∧ q ≤ 100*(100+1)/2+100/4 :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ q : ℕ, q.Prime ∧ 101*(101+1)/2 ≤ q ∧ q ≤ 101*(101+1)/2+101/4 :=
  ⟨5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ q : ℕ, q.Prime ∧ 102*(102+1)/2 ≤ q ∧ q ≤ 102*(102+1)/2+102/4 :=
  ⟨5261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ q : ℕ, q.Prime ∧ 103*(103+1)/2 ≤ q ∧ q ≤ 103*(103+1)/2+103/4 :=
  ⟨5381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ q : ℕ, q.Prime ∧ 104*(104+1)/2 ≤ q ∧ q ≤ 104*(104+1)/2+104/4 :=
  ⟨5471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ q : ℕ, q.Prime ∧ 105*(105+1)/2 ≤ q ∧ q ≤ 105*(105+1)/2+105/4 :=
  ⟨5569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ q : ℕ, q.Prime ∧ 106*(106+1)/2 ≤ q ∧ q ≤ 106*(106+1)/2+106/4 :=
  ⟨5683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ q : ℕ, q.Prime ∧ 107*(107+1)/2 ≤ q ∧ q ≤ 107*(107+1)/2+107/4 :=
  ⟨5779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ q : ℕ, q.Prime ∧ 108*(108+1)/2 ≤ q ∧ q ≤ 108*(108+1)/2+108/4 :=
  ⟨5897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ q : ℕ, q.Prime ∧ 109*(109+1)/2 ≤ q ∧ q ≤ 109*(109+1)/2+109/4 :=
  ⟨6007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ q : ℕ, q.Prime ∧ 110*(110+1)/2 ≤ q ∧ q ≤ 110*(110+1)/2+110/4 :=
  ⟨6113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ q : ℕ, q.Prime ∧ 111*(111+1)/2 ≤ q ∧ q ≤ 111*(111+1)/2+111/4 :=
  ⟨6217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ q : ℕ, q.Prime ∧ 112*(112+1)/2 ≤ q ∧ q ≤ 112*(112+1)/2+112/4 :=
  ⟨6329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ q : ℕ, q.Prime ∧ 113*(113+1)/2 ≤ q ∧ q ≤ 113*(113+1)/2+113/4 :=
  ⟨6449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ q : ℕ, q.Prime ∧ 114*(114+1)/2 ≤ q ∧ q ≤ 114*(114+1)/2+114/4 :=
  ⟨6563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ q : ℕ, q.Prime ∧ 115*(115+1)/2 ≤ q ∧ q ≤ 115*(115+1)/2+115/4 :=
  ⟨6673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ q : ℕ, q.Prime ∧ 116*(116+1)/2 ≤ q ∧ q ≤ 116*(116+1)/2+116/4 :=
  ⟨6791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ q : ℕ, q.Prime ∧ 117*(117+1)/2 ≤ q ∧ q ≤ 117*(117+1)/2+117/4 :=
  ⟨6907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ q : ℕ, q.Prime ∧ 118*(118+1)/2 ≤ q ∧ q ≤ 118*(118+1)/2+118/4 :=
  ⟨7027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ q : ℕ, q.Prime ∧ 119*(119+1)/2 ≤ q ∧ q ≤ 119*(119+1)/2+119/4 :=
  ⟨7151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ q : ℕ, q.Prime ∧ 120*(120+1)/2 ≤ q ∧ q ≤ 120*(120+1)/2+120/4 :=
  ⟨7283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ q : ℕ, q.Prime ∧ 121*(121+1)/2 ≤ q ∧ q ≤ 121*(121+1)/2+121/4 :=
  ⟨7393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ q : ℕ, q.Prime ∧ 122*(122+1)/2 ≤ q ∧ q ≤ 122*(122+1)/2+122/4 :=
  ⟨7507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ q : ℕ, q.Prime ∧ 123*(123+1)/2 ≤ q ∧ q ≤ 123*(123+1)/2+123/4 :=
  ⟨7639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ q : ℕ, q.Prime ∧ 124*(124+1)/2 ≤ q ∧ q ≤ 124*(124+1)/2+124/4 :=
  ⟨7753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ q : ℕ, q.Prime ∧ 125*(125+1)/2 ≤ q ∧ q ≤ 125*(125+1)/2+125/4 :=
  ⟨7877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ q : ℕ, q.Prime ∧ 126*(126+1)/2 ≤ q ∧ q ≤ 126*(126+1)/2+126/4 :=
  ⟨8009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ q : ℕ, q.Prime ∧ 127*(127+1)/2 ≤ q ∧ q ≤ 127*(127+1)/2+127/4 :=
  ⟨8147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ q : ℕ, q.Prime ∧ 128*(128+1)/2 ≤ q ∧ q ≤ 128*(128+1)/2+128/4 :=
  ⟨8263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ q : ℕ, q.Prime ∧ 129*(129+1)/2 ≤ q ∧ q ≤ 129*(129+1)/2+129/4 :=
  ⟨8387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ q : ℕ, q.Prime ∧ 130*(130+1)/2 ≤ q ∧ q ≤ 130*(130+1)/2+130/4 :=
  ⟨8521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ q : ℕ, q.Prime ∧ 131*(131+1)/2 ≤ q ∧ q ≤ 131*(131+1)/2+131/4 :=
  ⟨8647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ q : ℕ, q.Prime ∧ 132*(132+1)/2 ≤ q ∧ q ≤ 132*(132+1)/2+132/4 :=
  ⟨8779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ q : ℕ, q.Prime ∧ 133*(133+1)/2 ≤ q ∧ q ≤ 133*(133+1)/2+133/4 :=
  ⟨8923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ q : ℕ, q.Prime ∧ 134*(134+1)/2 ≤ q ∧ q ≤ 134*(134+1)/2+134/4 :=
  ⟨9049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ q : ℕ, q.Prime ∧ 135*(135+1)/2 ≤ q ∧ q ≤ 135*(135+1)/2+135/4 :=
  ⟨9181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ q : ℕ, q.Prime ∧ 136*(136+1)/2 ≤ q ∧ q ≤ 136*(136+1)/2+136/4 :=
  ⟨9319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ q : ℕ, q.Prime ∧ 137*(137+1)/2 ≤ q ∧ q ≤ 137*(137+1)/2+137/4 :=
  ⟨9461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ q : ℕ, q.Prime ∧ 138*(138+1)/2 ≤ q ∧ q ≤ 138*(138+1)/2+138/4 :=
  ⟨9601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ q : ℕ, q.Prime ∧ 139*(139+1)/2 ≤ q ∧ q ≤ 139*(139+1)/2+139/4 :=
  ⟨9733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ q : ℕ, q.Prime ∧ 140*(140+1)/2 ≤ q ∧ q ≤ 140*(140+1)/2+140/4 :=
  ⟨9871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ q : ℕ, q.Prime ∧ 141*(141+1)/2 ≤ q ∧ q ≤ 141*(141+1)/2+141/4 :=
  ⟨10037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ q : ℕ, q.Prime ∧ 142*(142+1)/2 ≤ q ∧ q ≤ 142*(142+1)/2+142/4 :=
  ⟨10159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ q : ℕ, q.Prime ∧ 143*(143+1)/2 ≤ q ∧ q ≤ 143*(143+1)/2+143/4 :=
  ⟨10301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ q : ℕ, q.Prime ∧ 144*(144+1)/2 ≤ q ∧ q ≤ 144*(144+1)/2+144/4 :=
  ⟨10453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ q : ℕ, q.Prime ∧ 145*(145+1)/2 ≤ q ∧ q ≤ 145*(145+1)/2+145/4 :=
  ⟨10589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ q : ℕ, q.Prime ∧ 146*(146+1)/2 ≤ q ∧ q ≤ 146*(146+1)/2+146/4 :=
  ⟨10733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ q : ℕ, q.Prime ∧ 147*(147+1)/2 ≤ q ∧ q ≤ 147*(147+1)/2+147/4 :=
  ⟨10883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ q : ℕ, q.Prime ∧ 148*(148+1)/2 ≤ q ∧ q ≤ 148*(148+1)/2+148/4 :=
  ⟨11027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ q : ℕ, q.Prime ∧ 149*(149+1)/2 ≤ q ∧ q ≤ 149*(149+1)/2+149/4 :=
  ⟨11177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ q : ℕ, q.Prime ∧ 150*(150+1)/2 ≤ q ∧ q ≤ 150*(150+1)/2+150/4 :=
  ⟨11329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ q : ℕ, q.Prime ∧ 151*(151+1)/2 ≤ q ∧ q ≤ 151*(151+1)/2+151/4 :=
  ⟨11483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ q : ℕ, q.Prime ∧ 152*(152+1)/2 ≤ q ∧ q ≤ 152*(152+1)/2+152/4 :=
  ⟨11633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ q : ℕ, q.Prime ∧ 153*(153+1)/2 ≤ q ∧ q ≤ 153*(153+1)/2+153/4 :=
  ⟨11783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ q : ℕ, q.Prime ∧ 154*(154+1)/2 ≤ q ∧ q ≤ 154*(154+1)/2+154/4 :=
  ⟨11939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ q : ℕ, q.Prime ∧ 155*(155+1)/2 ≤ q ∧ q ≤ 155*(155+1)/2+155/4 :=
  ⟨12097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ q : ℕ, q.Prime ∧ 156*(156+1)/2 ≤ q ∧ q ≤ 156*(156+1)/2+156/4 :=
  ⟨12251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ q : ℕ, q.Prime ∧ 157*(157+1)/2 ≤ q ∧ q ≤ 157*(157+1)/2+157/4 :=
  ⟨12409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ q : ℕ, q.Prime ∧ 158*(158+1)/2 ≤ q ∧ q ≤ 158*(158+1)/2+158/4 :=
  ⟨12569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ q : ℕ, q.Prime ∧ 159*(159+1)/2 ≤ q ∧ q ≤ 159*(159+1)/2+159/4 :=
  ⟨12721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ q : ℕ, q.Prime ∧ 160*(160+1)/2 ≤ q ∧ q ≤ 160*(160+1)/2+160/4 :=
  ⟨12889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ q : ℕ, q.Prime ∧ 161*(161+1)/2 ≤ q ∧ q ≤ 161*(161+1)/2+161/4 :=
  ⟨13043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ q : ℕ, q.Prime ∧ 162*(162+1)/2 ≤ q ∧ q ≤ 162*(162+1)/2+162/4 :=
  ⟨13217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ q : ℕ, q.Prime ∧ 163*(163+1)/2 ≤ q ∧ q ≤ 163*(163+1)/2+163/4 :=
  ⟨13367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ q : ℕ, q.Prime ∧ 164*(164+1)/2 ≤ q ∧ q ≤ 164*(164+1)/2+164/4 :=
  ⟨13537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_165 : ∃ q : ℕ, q.Prime ∧ 165*(165+1)/2 ≤ q ∧ q ≤ 165*(165+1)/2+165/4 :=
  ⟨13697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_166 : ∃ q : ℕ, q.Prime ∧ 166*(166+1)/2 ≤ q ∧ q ≤ 166*(166+1)/2+166/4 :=
  ⟨13873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_167 : ∃ q : ℕ, q.Prime ∧ 167*(167+1)/2 ≤ q ∧ q ≤ 167*(167+1)/2+167/4 :=
  ⟨14029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_168 : ∃ q : ℕ, q.Prime ∧ 168*(168+1)/2 ≤ q ∧ q ≤ 168*(168+1)/2+168/4 :=
  ⟨14197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_169 : ∃ q : ℕ, q.Prime ∧ 169*(169+1)/2 ≤ q ∧ q ≤ 169*(169+1)/2+169/4 :=
  ⟨14369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_170 : ∃ q : ℕ, q.Prime ∧ 170*(170+1)/2 ≤ q ∧ q ≤ 170*(170+1)/2+170/4 :=
  ⟨14537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_171 : ∃ q : ℕ, q.Prime ∧ 171*(171+1)/2 ≤ q ∧ q ≤ 171*(171+1)/2+171/4 :=
  ⟨14713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_172 : ∃ q : ℕ, q.Prime ∧ 172*(172+1)/2 ≤ q ∧ q ≤ 172*(172+1)/2+172/4 :=
  ⟨14879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_173 : ∃ q : ℕ, q.Prime ∧ 173*(173+1)/2 ≤ q ∧ q ≤ 173*(173+1)/2+173/4 :=
  ⟨15053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_174 : ∃ q : ℕ, q.Prime ∧ 174*(174+1)/2 ≤ q ∧ q ≤ 174*(174+1)/2+174/4 :=
  ⟨15227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_175 : ∃ q : ℕ, q.Prime ∧ 175*(175+1)/2 ≤ q ∧ q ≤ 175*(175+1)/2+175/4 :=
  ⟨15401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_176 : ∃ q : ℕ, q.Prime ∧ 176*(176+1)/2 ≤ q ∧ q ≤ 176*(176+1)/2+176/4 :=
  ⟨15581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_177 : ∃ q : ℕ, q.Prime ∧ 177*(177+1)/2 ≤ q ∧ q ≤ 177*(177+1)/2+177/4 :=
  ⟨15761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_178 : ∃ q : ℕ, q.Prime ∧ 178*(178+1)/2 ≤ q ∧ q ≤ 178*(178+1)/2+178/4 :=
  ⟨15937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_179 : ∃ q : ℕ, q.Prime ∧ 179*(179+1)/2 ≤ q ∧ q ≤ 179*(179+1)/2+179/4 :=
  ⟨16111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_180 : ∃ q : ℕ, q.Prime ∧ 180*(180+1)/2 ≤ q ∧ q ≤ 180*(180+1)/2+180/4 :=
  ⟨16301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_181 : ∃ q : ℕ, q.Prime ∧ 181*(181+1)/2 ≤ q ∧ q ≤ 181*(181+1)/2+181/4 :=
  ⟨16477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_182 : ∃ q : ℕ, q.Prime ∧ 182*(182+1)/2 ≤ q ∧ q ≤ 182*(182+1)/2+182/4 :=
  ⟨16657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 : ∃ q : ℕ, q.Prime ∧ 183*(183+1)/2 ≤ q ∧ q ≤ 183*(183+1)/2+183/4 :=
  ⟨16843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_184 : ∃ q : ℕ, q.Prime ∧ 184*(184+1)/2 ≤ q ∧ q ≤ 184*(184+1)/2+184/4 :=
  ⟨17021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 : ∃ q : ℕ, q.Prime ∧ 185*(185+1)/2 ≤ q ∧ q ≤ 185*(185+1)/2+185/4 :=
  ⟨17207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_186 : ∃ q : ℕ, q.Prime ∧ 186*(186+1)/2 ≤ q ∧ q ≤ 186*(186+1)/2+186/4 :=
  ⟨17393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_187 : ∃ q : ℕ, q.Prime ∧ 187*(187+1)/2 ≤ q ∧ q ≤ 187*(187+1)/2+187/4 :=
  ⟨17579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_188 : ∃ q : ℕ, q.Prime ∧ 188*(188+1)/2 ≤ q ∧ q ≤ 188*(188+1)/2+188/4 :=
  ⟨17783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 : ∃ q : ℕ, q.Prime ∧ 189*(189+1)/2 ≤ q ∧ q ≤ 189*(189+1)/2+189/4 :=
  ⟨17957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_190 : ∃ q : ℕ, q.Prime ∧ 190*(190+1)/2 ≤ q ∧ q ≤ 190*(190+1)/2+190/4 :=
  ⟨18149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 : ∃ q : ℕ, q.Prime ∧ 191*(191+1)/2 ≤ q ∧ q ≤ 191*(191+1)/2+191/4 :=
  ⟨18341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_192 : ∃ q : ℕ, q.Prime ∧ 192*(192+1)/2 ≤ q ∧ q ≤ 192*(192+1)/2+192/4 :=
  ⟨18539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 : ∃ q : ℕ, q.Prime ∧ 193*(193+1)/2 ≤ q ∧ q ≤ 193*(193+1)/2+193/4 :=
  ⟨18731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_194 : ∃ q : ℕ, q.Prime ∧ 194*(194+1)/2 ≤ q ∧ q ≤ 194*(194+1)/2+194/4 :=
  ⟨18917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_195 : ∃ q : ℕ, q.Prime ∧ 195*(195+1)/2 ≤ q ∧ q ≤ 195*(195+1)/2+195/4 :=
  ⟨19121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_196 : ∃ q : ℕ, q.Prime ∧ 196*(196+1)/2 ≤ q ∧ q ≤ 196*(196+1)/2+196/4 :=
  ⟨19309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 : ∃ q : ℕ, q.Prime ∧ 197*(197+1)/2 ≤ q ∧ q ≤ 197*(197+1)/2+197/4 :=
  ⟨19507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_198 : ∃ q : ℕ, q.Prime ∧ 198*(198+1)/2 ≤ q ∧ q ≤ 198*(198+1)/2+198/4 :=
  ⟨19709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_199 : ∃ q : ℕ, q.Prime ∧ 199*(199+1)/2 ≤ q ∧ q ≤ 199*(199+1)/2+199/4 :=
  ⟨19913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_200 : ∃ q : ℕ, q.Prime ∧ 200*(200+1)/2 ≤ q ∧ q ≤ 200*(200+1)/2+200/4 :=
  ⟨20101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_201 : ∃ q : ℕ, q.Prime ∧ 201*(201+1)/2 ≤ q ∧ q ≤ 201*(201+1)/2+201/4 :=
  ⟨20323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ q : ℕ, q.Prime ∧ 202*(202+1)/2 ≤ q ∧ q ≤ 202*(202+1)/2+202/4 :=
  ⟨20507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ q : ℕ, q.Prime ∧ 203*(203+1)/2 ≤ q ∧ q ≤ 203*(203+1)/2+203/4 :=
  ⟨20707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ q : ℕ, q.Prime ∧ 204*(204+1)/2 ≤ q ∧ q ≤ 204*(204+1)/2+204/4 :=
  ⟨20921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ q : ℕ, q.Prime ∧ 205*(205+1)/2 ≤ q ∧ q ≤ 205*(205+1)/2+205/4 :=
  ⟨21121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ q : ℕ, q.Prime ∧ 206*(206+1)/2 ≤ q ∧ q ≤ 206*(206+1)/2+206/4 :=
  ⟨21323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ q : ℕ, q.Prime ∧ 207*(207+1)/2 ≤ q ∧ q ≤ 207*(207+1)/2+207/4 :=
  ⟨21529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ q : ℕ, q.Prime ∧ 208*(208+1)/2 ≤ q ∧ q ≤ 208*(208+1)/2+208/4 :=
  ⟨21737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ q : ℕ, q.Prime ∧ 209*(209+1)/2 ≤ q ∧ q ≤ 209*(209+1)/2+209/4 :=
  ⟨21961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ q : ℕ, q.Prime ∧ 210*(210+1)/2 ≤ q ∧ q ≤ 210*(210+1)/2+210/4 :=
  ⟨22157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ q : ℕ, q.Prime ∧ 211*(211+1)/2 ≤ q ∧ q ≤ 211*(211+1)/2+211/4 :=
  ⟨22367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ q : ℕ, q.Prime ∧ 212*(212+1)/2 ≤ q ∧ q ≤ 212*(212+1)/2+212/4 :=
  ⟨22613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ q : ℕ, q.Prime ∧ 213*(213+1)/2 ≤ q ∧ q ≤ 213*(213+1)/2+213/4 :=
  ⟨22807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ q : ℕ, q.Prime ∧ 214*(214+1)/2 ≤ q ∧ q ≤ 214*(214+1)/2+214/4 :=
  ⟨23011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ q : ℕ, q.Prime ∧ 215*(215+1)/2 ≤ q ∧ q ≤ 215*(215+1)/2+215/4 :=
  ⟨23227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ q : ℕ, q.Prime ∧ 216*(216+1)/2 ≤ q ∧ q ≤ 216*(216+1)/2+216/4 :=
  ⟨23447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ q : ℕ, q.Prime ∧ 217*(217+1)/2 ≤ q ∧ q ≤ 217*(217+1)/2+217/4 :=
  ⟨23663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ q : ℕ, q.Prime ∧ 218*(218+1)/2 ≤ q ∧ q ≤ 218*(218+1)/2+218/4 :=
  ⟨23873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ q : ℕ, q.Prime ∧ 219*(219+1)/2 ≤ q ∧ q ≤ 219*(219+1)/2+219/4 :=
  ⟨24091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ q : ℕ, q.Prime ∧ 220*(220+1)/2 ≤ q ∧ q ≤ 220*(220+1)/2+220/4 :=
  ⟨24317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_71_90 (n : ℕ) (hlo : 71 ≤ n) (hhi : n ≤ 90) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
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
private theorem exists_block_91_110 (n : ℕ) (hlo : 91 ≤ n) (hhi : n ≤ 110) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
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
private theorem exists_block_111_130 (n : ℕ) (hlo : 111 ≤ n) (hhi : n ≤ 130) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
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
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
private theorem exists_block_131_150 (n : ℕ) (hlo : 131 ≤ n) (hhi : n ≤ 150) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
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
  · exact exists_150
private theorem exists_block_151_170 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 170) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
private theorem exists_block_171_190 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 190) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
private theorem exists_block_191_210 (n : ℕ) (hlo : 191 ≤ n) (hhi : n ≤ 210) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
private theorem exists_block_211_220 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 220) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  interval_cases n
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220

private theorem exists_of_range (n : ℕ) (hn : 70 < n) (hN : n ≤ 220) :
    ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4 := by
  rcases Nat.lt_or_ge n 91 with h91 | h91
  · exact exists_block_71_90 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h91)
  rcases Nat.lt_or_ge n 111 with h111 | h111
  · exact exists_block_91_110 n h91 (Nat.lt_succ_iff.mp h111)
  rcases Nat.lt_or_ge n 131 with h131 | h131
  · exact exists_block_111_130 n h111 (Nat.lt_succ_iff.mp h131)
  rcases Nat.lt_or_ge n 151 with h151 | h151
  · exact exists_block_131_150 n h131 (Nat.lt_succ_iff.mp h151)
  rcases Nat.lt_or_ge n 171 with h171 | h171
  · exact exists_block_151_170 n h151 (Nat.lt_succ_iff.mp h171)
  rcases Nat.lt_or_ge n 191 with h191 | h191
  · exact exists_block_171_190 n h171 (Nat.lt_succ_iff.mp h191)
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact exists_block_191_210 n h191 (Nat.lt_succ_iff.mp h211)
  exact exists_block_211_220 n h211 hN

def H1 : Prop :=
  ∀ n : ℕ, 71 ≤ n → n ≤ 220 → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

def H2 : Prop :=
  ∀ n : ℕ, 220 < n → ∃ q : ℕ, q.Prime ∧ n*(n+1)/2 ≤ q ∧ q ≤ n*(n+1)/2+n/4

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a081515_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 220 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a081515_R1_H2_R1
