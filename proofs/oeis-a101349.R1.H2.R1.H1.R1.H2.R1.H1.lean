import OMAReductions.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1

-- The first prime above each lower cube suffices.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i^3 < p ∧ p < (i+1)^3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 160) : Row i := by
  interval_cases i
  · exact ⟨3442963, by norm_num⟩
  · exact ⟨3511817, by norm_num⟩
  · exact ⟨3581579, by norm_num⟩
  · exact ⟨3652279, by norm_num⟩
  · exact ⟨3723893, by norm_num⟩
  · exact ⟨3796451, by norm_num⟩
  · exact ⟨3869917, by norm_num⟩
  · exact ⟨3944329, by norm_num⟩
  · exact ⟨4019689, by norm_num⟩
  · exact ⟨4096013, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases161 (i : ℕ) (lo : 161 ≤ i) (hi : i ≤ 170) : Row i := by
  interval_cases i
  · exact ⟨4173287, by norm_num⟩
  · exact ⟨4251553, by norm_num⟩
  · exact ⟨4330757, by norm_num⟩
  · exact ⟨4410947, by norm_num⟩
  · exact ⟨4492157, by norm_num⟩
  · exact ⟨4574299, by norm_num⟩
  · exact ⟨4657493, by norm_num⟩
  · exact ⟨4741643, by norm_num⟩
  · exact ⟨4826813, by norm_num⟩
  · exact ⟨4913009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases171 (i : ℕ) (lo : 171 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨5000213, by norm_num⟩
  · exact ⟨5088467, by norm_num⟩
  · exact ⟨5177719, by norm_num⟩
  · exact ⟨5268031, by norm_num⟩
  · exact ⟨5359379, by norm_num⟩
  · exact ⟨5451779, by norm_num⟩
  · exact ⟨5545273, by norm_num⟩
  · exact ⟨5639759, by norm_num⟩
  · exact ⟨5735357, by norm_num⟩
  · exact ⟨5832007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 190) : Row i := by
  interval_cases i
  · exact ⟨5929747, by norm_num⟩
  · exact ⟨6028571, by norm_num⟩
  · exact ⟨6128491, by norm_num⟩
  · exact ⟨6229507, by norm_num⟩
  · exact ⟨6331669, by norm_num⟩
  · exact ⟨6434861, by norm_num⟩
  · exact ⟨6539209, by norm_num⟩
  · exact ⟨6644681, by norm_num⟩
  · exact ⟨6751271, by norm_num⟩
  · exact ⟨6859003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases191 (i : ℕ) (lo : 191 ≤ i) (hi : i ≤ 200) : Row i := by
  interval_cases i
  · exact ⟨6967897, by norm_num⟩
  · exact ⟨7077893, by norm_num⟩
  · exact ⟨7189081, by norm_num⟩
  · exact ⟨7301389, by norm_num⟩
  · exact ⟨7414879, by norm_num⟩
  · exact ⟨7529573, by norm_num⟩
  · exact ⟨7645387, by norm_num⟩
  · exact ⟨7762397, by norm_num⟩
  · exact ⟨7880627, by norm_num⟩
  · exact ⟨8000009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨8120617, by norm_num⟩
  · exact ⟨8242411, by norm_num⟩
  · exact ⟨8365447, by norm_num⟩
  · exact ⟨8489729, by norm_num⟩
  · exact ⟨8615137, by norm_num⟩
  · exact ⟨8741839, by norm_num⟩
  · exact ⟨8869747, by norm_num⟩
  · exact ⟨8998919, by norm_num⟩
  · exact ⟨9129331, by norm_num⟩
  · exact ⟨9261013, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 220) : Row i := by
  interval_cases i
  · exact ⟨9393949, by norm_num⟩
  · exact ⟨9528131, by norm_num⟩
  · exact ⟨9663629, by norm_num⟩
  · exact ⟨9800363, by norm_num⟩
  · exact ⟨9938377, by norm_num⟩
  · exact ⟨10077721, by norm_num⟩
  · exact ⟨10218323, by norm_num⟩
  · exact ⟨10360241, by norm_num⟩
  · exact ⟨10503461, by norm_num⟩
  · exact ⟨10648021, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases221 (i : ℕ) (lo : 221 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨10793941, by norm_num⟩
  · exact ⟨10941059, by norm_num⟩
  · exact ⟨11089577, by norm_num⟩
  · exact ⟨11239427, by norm_num⟩
  · exact ⟨11390641, by norm_num⟩
  · exact ⟨11543227, by norm_num⟩
  · exact ⟨11697097, by norm_num⟩
  · exact ⟨11852359, by norm_num⟩
  · exact ⟨12008999, by norm_num⟩
  · exact ⟨12167009, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨12326393, by norm_num⟩
  · exact ⟨12487177, by norm_num⟩
  · exact ⟨12649349, by norm_num⟩
  · exact ⟨12812963, by norm_num⟩
  · exact ⟨12977879, by norm_num⟩
  · exact ⟨13144259, by norm_num⟩
  · exact ⟨13312067, by norm_num⟩
  · exact ⟨13481287, by norm_num⟩
  · exact ⟨13651943, by norm_num⟩
  · exact ⟨13824017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 250) : Row i := by
  interval_cases i
  · exact ⟨13997537, by norm_num⟩
  · exact ⟨14172493, by norm_num⟩
  · exact ⟨14348909, by norm_num⟩
  · exact ⟨14526793, by norm_num⟩
  · exact ⟨14706127, by norm_num⟩
  · exact ⟨14886943, by norm_num⟩
  · exact ⟨15069233, by norm_num⟩
  · exact ⟨15253009, by norm_num⟩
  · exact ⟨15438251, by norm_num⟩
  · exact ⟨15625007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨15813257, by norm_num⟩
  · exact ⟨16003021, by norm_num⟩
  · exact ⟨16194287, by norm_num⟩
  · exact ⟨16387081, by norm_num⟩
  · exact ⟨16581391, by norm_num⟩
  · exact ⟨16777259, by norm_num⟩
  · exact ⟨16974611, by norm_num⟩
  · exact ⟨17173523, by norm_num⟩
  · exact ⟨17373989, by norm_num⟩
  · exact ⟨17576017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨17779613, by norm_num⟩
  · exact ⟨17984749, by norm_num⟩
  · exact ⟨18191449, by norm_num⟩
  · exact ⟨18399749, by norm_num⟩
  · exact ⟨18609637, by norm_num⟩
  · exact ⟨18821111, by norm_num⟩
  · exact ⟨19034173, by norm_num⟩
  · exact ⟨19248847, by norm_num⟩
  · exact ⟨19465129, by norm_num⟩
  · exact ⟨19683007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact ⟨19902517, by norm_num⟩
  · exact ⟨20123659, by norm_num⟩
  · exact ⟨20346427, by norm_num⟩
  · exact ⟨20570839, by norm_num⟩
  · exact ⟨20796901, by norm_num⟩
  · exact ⟨21024581, by norm_num⟩
  · exact ⟨21253937, by norm_num⟩
  · exact ⟨21484973, by norm_num⟩
  · exact ⟨21717643, by norm_num⟩
  · exact ⟨21952003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨22188053, by norm_num⟩
  · exact ⟨22425779, by norm_num⟩
  · exact ⟨22665191, by norm_num⟩
  · exact ⟨22906307, by norm_num⟩
  · exact ⟨23149153, by norm_num⟩
  · exact ⟨23393659, by norm_num⟩
  · exact ⟨23639923, by norm_num⟩
  · exact ⟨23887933, by norm_num⟩
  · exact ⟨24137573, by norm_num⟩
  · exact ⟨24389003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨24642173, by norm_num⟩
  · exact ⟨24897097, by norm_num⟩
  · exact ⟨25153763, by norm_num⟩
  · exact ⟨25412201, by norm_num⟩
  · exact ⟨25672379, by norm_num⟩
  · exact ⟨25934341, by norm_num⟩
  · exact ⟨26198083, by norm_num⟩
  · exact ⟨26463607, by norm_num⟩
  · exact ⟨26730901, by norm_num⟩
  · exact ⟨27000011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact ⟨27270911, by norm_num⟩
  · exact ⟨27543611, by norm_num⟩
  · exact ⟨27818149, by norm_num⟩
  · exact ⟨28094503, by norm_num⟩
  · exact ⟨28372627, by norm_num⟩
  · exact ⟨28652623, by norm_num⟩
  · exact ⟨28934453, by norm_num⟩
  · exact ⟨29218187, by norm_num⟩
  · exact ⟨29503657, by norm_num⟩
  · exact ⟨29791007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨30080233, by norm_num⟩
  · exact ⟨30371377, by norm_num⟩
  · exact ⟨30664303, by norm_num⟩
  · exact ⟨30959167, by norm_num⟩
  · exact ⟨31255897, by norm_num⟩
  · exact ⟨31554511, by norm_num⟩
  · exact ⟨31855027, by norm_num⟩
  · exact ⟨32157451, by norm_num⟩
  · exact ⟨32461777, by norm_num⟩
  · exact ⟨32768011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨33076171, by norm_num⟩
  · exact ⟨33386273, by norm_num⟩
  · exact ⟨33698279, by norm_num⟩
  · exact ⟨34012229, by norm_num⟩
  · exact ⟨34328131, by norm_num⟩
  · exact ⟨34645991, by norm_num⟩
  · exact ⟨34965817, by norm_num⟩
  · exact ⟨35287561, by norm_num⟩
  · exact ⟨35611307, by norm_num⟩
  · exact ⟨35937047, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact ⟨36264707, by norm_num⟩
  · exact ⟨36594373, by norm_num⟩
  · exact ⟨36926047, by norm_num⟩
  · exact ⟨37259713, by norm_num⟩
  · exact ⟨37595387, by norm_num⟩
  · exact ⟨37933067, by norm_num⟩
  · exact ⟨38272757, by norm_num⟩
  · exact ⟨38614483, by norm_num⟩
  · exact ⟨38958229, by norm_num⟩
  · exact ⟨39304037, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨39651823, by norm_num⟩
  · exact ⟨40001711, by norm_num⟩
  · exact ⟨40353611, by norm_num⟩
  · exact ⟨40707613, by norm_num⟩
  · exact ⟨41063629, by norm_num⟩
  · exact ⟨41421761, by norm_num⟩
  · exact ⟨41781941, by norm_num⟩
  · exact ⟨42144217, by norm_num⟩
  · exact ⟨42508559, by norm_num⟩
  · exact ⟨42875033, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨43243583, by norm_num⟩
  · exact ⟨43614227, by norm_num⟩
  · exact ⟨43986991, by norm_num⟩
  · exact ⟨44361913, by norm_num⟩
  · exact ⟨44738879, by norm_num⟩
  · exact ⟨45118033, by norm_num⟩
  · exact ⟨45499297, by norm_num⟩
  · exact ⟨45882737, by norm_num⟩
  · exact ⟨46268293, by norm_num⟩
  · exact ⟨46656011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact ⟨47045897, by norm_num⟩
  · exact ⟨47437961, by norm_num⟩
  · exact ⟨47832149, by norm_num⟩
  · exact ⟨48228553, by norm_num⟩
  · exact ⟨48627143, by norm_num⟩
  · exact ⟨49027919, by norm_num⟩
  · exact ⟨49430879, by norm_num⟩
  · exact ⟨49836043, by norm_num⟩
  · exact ⟨50243411, by norm_num⟩
  · exact ⟨50653003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨51064831, by norm_num⟩
  · exact ⟨51478859, by norm_num⟩
  · exact ⟨51895141, by norm_num⟩
  · exact ⟨52313627, by norm_num⟩
  · exact ⟨52734389, by norm_num⟩
  · exact ⟨53157427, by norm_num⟩
  · exact ⟨53582651, by norm_num⟩
  · exact ⟨54010163, by norm_num⟩
  · exact ⟨54439943, by norm_num⟩
  · exact ⟨54872011, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨55306369, by norm_num⟩
  · exact ⟨55742993, by norm_num⟩
  · exact ⟨56181899, by norm_num⟩
  · exact ⟨56623153, by norm_num⟩
  · exact ⟨57066643, by norm_num⟩
  · exact ⟨57512461, by norm_num⟩
  · exact ⟨57960619, by norm_num⟩
  · exact ⟨58411097, by norm_num⟩
  · exact ⟨58863901, by norm_num⟩
  · exact ⟨59319019, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact ⟨59776477, by norm_num⟩
  · exact ⟨60236303, by norm_num⟩
  · exact ⟨60698471, by norm_num⟩
  · exact ⟨61162987, by norm_num⟩
  · exact ⟨61629877, by norm_num⟩
  · exact ⟨62099161, by norm_num⟩
  · exact ⟨62570789, by norm_num⟩
  · exact ⟨63044803, by norm_num⟩
  · exact ⟨63521219, by norm_num⟩
  · exact ⟨64000031, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨64481251, by norm_num⟩
  · exact ⟨64964831, by norm_num⟩
  · exact ⟨65450849, by norm_num⟩
  · exact ⟨65939273, by norm_num⟩
  · exact ⟨66430163, by norm_num⟩
  · exact ⟨66923447, by norm_num⟩
  · exact ⟨67419167, by norm_num⟩
  · exact ⟨67917331, by norm_num⟩
  · exact ⟨68417941, by norm_num⟩
  · exact ⟨68921003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨69426547, by norm_num⟩
  · exact ⟨69934537, by norm_num⟩
  · exact ⟨70445017, by norm_num⟩
  · exact ⟨70957961, by norm_num⟩
  · exact ⟨71473399, by norm_num⟩
  · exact ⟨71991329, by norm_num⟩
  · exact ⟨72511723, by norm_num⟩
  · exact ⟨73034657, by norm_num⟩
  · exact ⟨73560061, by norm_num⟩
  · exact ⟨74088013, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact ⟨74618473, by norm_num⟩
  · exact ⟨75151457, by norm_num⟩
  · exact ⟨75686983, by norm_num⟩
  · exact ⟨76225031, by norm_num⟩
  · exact ⟨76765627, by norm_num⟩
  · exact ⟨77308783, by norm_num⟩
  · exact ⟨77854493, by norm_num⟩
  · exact ⟨78402761, by norm_num⟩
  · exact ⟨78953599, by norm_num⟩
  · exact ⟨79507003, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨80062993, by norm_num⟩
  · exact ⟨80621609, by norm_num⟩
  · exact ⟨81182767, by norm_num⟩
  · exact ⟨81746507, by norm_num⟩
  · exact ⟨82312877, by norm_num⟩
  · exact ⟨82881889, by norm_num⟩
  · exact ⟨83453479, by norm_num⟩
  · exact ⟨84027677, by norm_num⟩
  · exact ⟨84604537, by norm_num⟩
  · exact ⟨85184017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨85766147, by norm_num⟩
  · exact ⟨86350921, by norm_num⟩
  · exact ⟨86938333, by norm_num⟩
  · exact ⟨87528391, by norm_num⟩
  · exact ⟨88121141, by norm_num⟩
  · exact ⟨88716569, by norm_num⟩
  · exact ⟨89314637, by norm_num⟩
  · exact ⟨89915437, by norm_num⟩
  · exact ⟨90518861, by norm_num⟩
  · exact ⟨91125017, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 450) : Row i := by
  by_cases hb151 : i ≤ 160
  · exact cases151 i (by omega) hb151
  by_cases hb161 : i ≤ 170
  · exact cases161 i (by omega) hb161
  by_cases hb171 : i ≤ 180
  · exact cases171 i (by omega) hb171
  by_cases hb181 : i ≤ 190
  · exact cases181 i (by omega) hb181
  by_cases hb191 : i ≤ 200
  · exact cases191 i (by omega) hb191
  by_cases hb201 : i ≤ 210
  · exact cases201 i (by omega) hb201
  by_cases hb211 : i ≤ 220
  · exact cases211 i (by omega) hb211
  by_cases hb221 : i ≤ 230
  · exact cases221 i (by omega) hb221
  by_cases hb231 : i ≤ 240
  · exact cases231 i (by omega) hb231
  by_cases hb241 : i ≤ 250
  · exact cases241 i (by omega) hb241
  by_cases hb251 : i ≤ 260
  · exact cases251 i (by omega) hb251
  by_cases hb261 : i ≤ 270
  · exact cases261 i (by omega) hb261
  by_cases hb271 : i ≤ 280
  · exact cases271 i (by omega) hb271
  by_cases hb281 : i ≤ 290
  · exact cases281 i (by omega) hb281
  by_cases hb291 : i ≤ 300
  · exact cases291 i (by omega) hb291
  by_cases hb301 : i ≤ 310
  · exact cases301 i (by omega) hb301
  by_cases hb311 : i ≤ 320
  · exact cases311 i (by omega) hb311
  by_cases hb321 : i ≤ 330
  · exact cases321 i (by omega) hb321
  by_cases hb331 : i ≤ 340
  · exact cases331 i (by omega) hb331
  by_cases hb341 : i ≤ 350
  · exact cases341 i (by omega) hb341
  by_cases hb351 : i ≤ 360
  · exact cases351 i (by omega) hb351
  by_cases hb361 : i ≤ 370
  · exact cases361 i (by omega) hb361
  by_cases hb371 : i ≤ 380
  · exact cases371 i (by omega) hb371
  by_cases hb381 : i ≤ 390
  · exact cases381 i (by omega) hb381
  by_cases hb391 : i ≤ 400
  · exact cases391 i (by omega) hb391
  by_cases hb401 : i ≤ 410
  · exact cases401 i (by omega) hb401
  by_cases hb411 : i ≤ 420
  · exact cases411 i (by omega) hb411
  by_cases hb421 : i ≤ 430
  · exact cases421 i (by omega) hb421
  by_cases hb431 : i ≤ 440
  · exact cases431 i (by omega) hb431
  exact cases441 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a101349_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
