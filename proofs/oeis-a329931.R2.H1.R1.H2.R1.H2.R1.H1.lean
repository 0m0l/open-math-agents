import OMAReductions.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1

-- A prime strictly between the lower endpoint and the cube.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i^3-i < p ∧ p < i^3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases165 (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 174) : Row i := by
  interval_cases i
  · exact ⟨4492123, by norm_num⟩
  · exact ⟨4574287, by norm_num⟩
  · exact ⟨4657453, by norm_num⟩
  · exact ⟨4741613, by norm_num⟩
  · exact ⟨4826797, by norm_num⟩
  · exact ⟨4912991, by norm_num⟩
  · exact ⟨5000201, by norm_num⟩
  · exact ⟨5088443, by norm_num⟩
  · exact ⟨5177701, by norm_num⟩
  · exact ⟨5268017, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases175 (i : ℕ) (lo : 175 ≤ i) (hi : i ≤ 184) : Row i := by
  interval_cases i
  · exact ⟨5359357, by norm_num⟩
  · exact ⟨5451769, by norm_num⟩
  · exact ⟨5545229, by norm_num⟩
  · exact ⟨5639749, by norm_num⟩
  · exact ⟨5735291, by norm_num⟩
  · exact ⟨5831983, by norm_num⟩
  · exact ⟨5929723, by norm_num⟩
  · exact ⟨6028537, by norm_num⟩
  · exact ⟨6128477, by norm_num⟩
  · exact ⟨6229501, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases185 (i : ℕ) (lo : 185 ≤ i) (hi : i ≤ 194) : Row i := by
  interval_cases i
  · exact ⟨6331609, by norm_num⟩
  · exact ⟨6434849, by norm_num⟩
  · exact ⟨6539201, by norm_num⟩
  · exact ⟨6644647, by norm_num⟩
  · exact ⟨6751267, by norm_num⟩
  · exact ⟨6858997, by norm_num⟩
  · exact ⟨6967861, by norm_num⟩
  · exact ⟨7077883, by norm_num⟩
  · exact ⟨7189037, by norm_num⟩
  · exact ⟨7301369, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases195 (i : ℕ) (lo : 195 ≤ i) (hi : i ≤ 204) : Row i := by
  interval_cases i
  · exact ⟨7414853, by norm_num⟩
  · exact ⟨7529519, by norm_num⟩
  · exact ⟨7645343, by norm_num⟩
  · exact ⟨7762373, by norm_num⟩
  · exact ⟨7880557, by norm_num⟩
  · exact ⟨7999993, by norm_num⟩
  · exact ⟨8120599, by norm_num⟩
  · exact ⟨8242363, by norm_num⟩
  · exact ⟨8365421, by norm_num⟩
  · exact ⟨8489659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases205 (i : ℕ) (lo : 205 ≤ i) (hi : i ≤ 214) : Row i := by
  interval_cases i
  · exact ⟨8615099, by norm_num⟩
  · exact ⟨8741813, by norm_num⟩
  · exact ⟨8869741, by norm_num⟩
  · exact ⟨8998901, by norm_num⟩
  · exact ⟨9129301, by norm_num⟩
  · exact ⟨9260963, by norm_num⟩
  · exact ⟨9393929, by norm_num⟩
  · exact ⟨9528119, by norm_num⟩
  · exact ⟨9663587, by norm_num⟩
  · exact ⟨9800327, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases215 (i : ℕ) (lo : 215 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact ⟨9938347, by norm_num⟩
  · exact ⟨10077689, by norm_num⟩
  · exact ⟨10218311, by norm_num⟩
  · exact ⟨10360219, by norm_num⟩
  · exact ⟨10503443, by norm_num⟩
  · exact ⟨10647983, by norm_num⟩
  · exact ⟨10793851, by norm_num⟩
  · exact ⟨10941043, by norm_num⟩
  · exact ⟨11089553, by norm_num⟩
  · exact ⟨11239421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases225 (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 234) : Row i := by
  interval_cases i
  · exact ⟨11390593, by norm_num⟩
  · exact ⟨11543167, by norm_num⟩
  · exact ⟨11697079, by norm_num⟩
  · exact ⟨11852341, by norm_num⟩
  · exact ⟨12008963, by norm_num⟩
  · exact ⟨12166997, by norm_num⟩
  · exact ⟨12326371, by norm_num⟩
  · exact ⟨12487147, by norm_num⟩
  · exact ⟨12649319, by norm_num⟩
  · exact ⟨12812893, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases235 (i : ℕ) (lo : 235 ≤ i) (hi : i ≤ 244) : Row i := by
  interval_cases i
  · exact ⟨12977869, by norm_num⟩
  · exact ⟨13144249, by norm_num⟩
  · exact ⟨13312043, by norm_num⟩
  · exact ⟨13481269, by norm_num⟩
  · exact ⟨13651909, by norm_num⟩
  · exact ⟨13823987, by norm_num⟩
  · exact ⟨13997519, by norm_num⟩
  · exact ⟨14172479, by norm_num⟩
  · exact ⟨14348891, by norm_num⟩
  · exact ⟨14526779, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases245 (i : ℕ) (lo : 245 ≤ i) (hi : i ≤ 254) : Row i := by
  interval_cases i
  · exact ⟨14706119, by norm_num⟩
  · exact ⟨14886919, by norm_num⟩
  · exact ⟨15069211, by norm_num⟩
  · exact ⟨15252973, by norm_num⟩
  · exact ⟨15438233, by norm_num⟩
  · exact ⟨15624979, by norm_num⟩
  · exact ⟨15813241, by norm_num⟩
  · exact ⟨16002991, by norm_num⟩
  · exact ⟨16194263, by norm_num⟩
  · exact ⟨16387039, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases255 (i : ℕ) (lo : 255 ≤ i) (hi : i ≤ 264) : Row i := by
  interval_cases i
  · exact ⟨16581371, by norm_num⟩
  · exact ⟨16777213, by norm_num⟩
  · exact ⟨16974589, by norm_num⟩
  · exact ⟨17173493, by norm_num⟩
  · exact ⟨17373977, by norm_num⟩
  · exact ⟨17575981, by norm_num⟩
  · exact ⟨17779577, by norm_num⟩
  · exact ⟨17984723, by norm_num⟩
  · exact ⟨18191443, by norm_num⟩
  · exact ⟨18399737, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases265 (i : ℕ) (lo : 265 ≤ i) (hi : i ≤ 274) : Row i := by
  interval_cases i
  · exact ⟨18609623, by norm_num⟩
  · exact ⟨18821083, by norm_num⟩
  · exact ⟨19034161, by norm_num⟩
  · exact ⟨19248773, by norm_num⟩
  · exact ⟨19465093, by norm_num⟩
  · exact ⟨19682987, by norm_num⟩
  · exact ⟨19902499, by norm_num⟩
  · exact ⟨20123633, by norm_num⟩
  · exact ⟨20346407, by norm_num⟩
  · exact ⟨20570821, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases275 (i : ℕ) (lo : 275 ≤ i) (hi : i ≤ 284) : Row i := by
  interval_cases i
  · exact ⟨20796871, by norm_num⟩
  · exact ⟨21024569, by norm_num⟩
  · exact ⟨21253931, by norm_num⟩
  · exact ⟨21484937, by norm_num⟩
  · exact ⟨21717637, by norm_num⟩
  · exact ⟨21951997, by norm_num⟩
  · exact ⟨22188007, by norm_num⟩
  · exact ⟨22425763, by norm_num⟩
  · exact ⟨22665163, by norm_num⟩
  · exact ⟨22906291, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases285 (i : ℕ) (lo : 285 ≤ i) (hi : i ≤ 294) : Row i := by
  interval_cases i
  · exact ⟨23149111, by norm_num⟩
  · exact ⟨23393651, by norm_num⟩
  · exact ⟨23639897, by norm_num⟩
  · exact ⟨23887849, by norm_num⟩
  · exact ⟨24137567, by norm_num⟩
  · exact ⟨24388979, by norm_num⟩
  · exact ⟨24642161, by norm_num⟩
  · exact ⟨24897083, by norm_num⟩
  · exact ⟨25153699, by norm_num⟩
  · exact ⟨25412141, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases295 (i : ℕ) (lo : 295 ≤ i) (hi : i ≤ 304) : Row i := by
  interval_cases i
  · exact ⟨25672349, by norm_num⟩
  · exact ⟨25934303, by norm_num⟩
  · exact ⟨26198063, by norm_num⟩
  · exact ⟨26463587, by norm_num⟩
  · exact ⟨26730889, by norm_num⟩
  · exact ⟨26999981, by norm_num⟩
  · exact ⟨27270889, by norm_num⟩
  · exact ⟨27543601, by norm_num⟩
  · exact ⟨27818101, by norm_num⟩
  · exact ⟨28094459, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases305 (i : ℕ) (lo : 305 ≤ i) (hi : i ≤ 314) : Row i := by
  interval_cases i
  · exact ⟨28372621, by norm_num⟩
  · exact ⟨28652593, by norm_num⟩
  · exact ⟨28934413, by norm_num⟩
  · exact ⟨29218103, by norm_num⟩
  · exact ⟨29503613, by norm_num⟩
  · exact ⟨29790983, by norm_num⟩
  · exact ⟨30080227, by norm_num⟩
  · exact ⟨30371311, by norm_num⟩
  · exact ⟨30664259, by norm_num⟩
  · exact ⟨30959107, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases315 (i : ℕ) (lo : 315 ≤ i) (hi : i ≤ 324) : Row i := by
  interval_cases i
  · exact ⟨31255841, by norm_num⟩
  · exact ⟨31554493, by norm_num⟩
  · exact ⟨31855007, by norm_num⟩
  · exact ⟨32157409, by norm_num⟩
  · exact ⟨32461757, by norm_num⟩
  · exact ⟨32767997, by norm_num⟩
  · exact ⟨33076151, by norm_num⟩
  · exact ⟨33386233, by norm_num⟩
  · exact ⟨33698257, by norm_num⟩
  · exact ⟨34012219, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases325 (i : ℕ) (lo : 325 ≤ i) (hi : i ≤ 334) : Row i := by
  interval_cases i
  · exact ⟨34328093, by norm_num⟩
  · exact ⟨34645969, by norm_num⟩
  · exact ⟨34965779, by norm_num⟩
  · exact ⟨35287547, by norm_num⟩
  · exact ⟨35611273, by norm_num⟩
  · exact ⟨35936969, by norm_num⟩
  · exact ⟨36264677, by norm_num⟩
  · exact ⟨36594359, by norm_num⟩
  · exact ⟨36925997, by norm_num⟩
  · exact ⟨37259687, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases335 (i : ℕ) (lo : 335 ≤ i) (hi : i ≤ 344) : Row i := by
  interval_cases i
  · exact ⟨37595359, by norm_num⟩
  · exact ⟨37933043, by norm_num⟩
  · exact ⟨38272739, by norm_num⟩
  · exact ⟨38614469, by norm_num⟩
  · exact ⟨38958193, by norm_num⟩
  · exact ⟨39303997, by norm_num⟩
  · exact ⟨39651817, by norm_num⟩
  · exact ⟨40001657, by norm_num⟩
  · exact ⟨40353601, by norm_num⟩
  · exact ⟨40707577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases345 (i : ℕ) (lo : 345 ≤ i) (hi : i ≤ 354) : Row i := by
  interval_cases i
  · exact ⟨41063611, by norm_num⟩
  · exact ⟨41421727, by norm_num⟩
  · exact ⟨41781913, by norm_num⟩
  · exact ⟨42144161, by norm_num⟩
  · exact ⟨42508537, by norm_num⟩
  · exact ⟨42874991, by norm_num⟩
  · exact ⟨43243537, by norm_num⟩
  · exact ⟨43614199, by norm_num⟩
  · exact ⟨43986941, by norm_num⟩
  · exact ⟨44361847, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases355 (i : ℕ) (lo : 355 ≤ i) (hi : i ≤ 364) : Row i := by
  interval_cases i
  · exact ⟨44738873, by norm_num⟩
  · exact ⟨45118009, by norm_num⟩
  · exact ⟨45499291, by norm_num⟩
  · exact ⟨45882703, by norm_num⟩
  · exact ⟨46268273, by norm_num⟩
  · exact ⟨46655981, by norm_num⟩
  · exact ⟨47045849, by norm_num⟩
  · exact ⟨47437921, by norm_num⟩
  · exact ⟨47832131, by norm_num⟩
  · exact ⟨48228461, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases365 (i : ℕ) (lo : 365 ≤ i) (hi : i ≤ 374) : Row i := by
  interval_cases i
  · exact ⟨48627091, by norm_num⟩
  · exact ⟨49027871, by norm_num⟩
  · exact ⟨49430861, by norm_num⟩
  · exact ⟨49836023, by norm_num⟩
  · exact ⟨50243407, by norm_num⟩
  · exact ⟨50652989, by norm_num⟩
  · exact ⟨51064789, by norm_num⟩
  · exact ⟨51478837, by norm_num⟩
  · exact ⟨51895093, by norm_num⟩
  · exact ⟨52313617, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases375 (i : ℕ) (lo : 375 ≤ i) (hi : i ≤ 384) : Row i := by
  interval_cases i
  · exact ⟨52734343, by norm_num⟩
  · exact ⟨53157367, by norm_num⟩
  · exact ⟨53582609, by norm_num⟩
  · exact ⟨54010147, by norm_num⟩
  · exact ⟨54439871, by norm_num⟩
  · exact ⟨54871969, by norm_num⟩
  · exact ⟨55306331, by norm_num⟩
  · exact ⟨55742933, by norm_num⟩
  · exact ⟨56181883, by norm_num⟩
  · exact ⟨56623093, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases385 (i : ℕ) (lo : 385 ≤ i) (hi : i ≤ 394) : Row i := by
  interval_cases i
  · exact ⟨57066619, by norm_num⟩
  · exact ⟨57512453, by norm_num⟩
  · exact ⟨57960601, by norm_num⟩
  · exact ⟨58411063, by norm_num⟩
  · exact ⟨58863863, by norm_num⟩
  · exact ⟨59318993, by norm_num⟩
  · exact ⟨59776469, by norm_num⟩
  · exact ⟨60236237, by norm_num⟩
  · exact ⟨60698447, by norm_num⟩
  · exact ⟨61162973, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases395 (i : ℕ) (lo : 395 ≤ i) (hi : i ≤ 404) : Row i := by
  interval_cases i
  · exact ⟨61629859, by norm_num⟩
  · exact ⟨62099123, by norm_num⟩
  · exact ⟨62570747, by norm_num⟩
  · exact ⟨63044783, by norm_num⟩
  · exact ⟨63521179, by norm_num⟩
  · exact ⟨63999979, by norm_num⟩
  · exact ⟨64481191, by norm_num⟩
  · exact ⟨64964777, by norm_num⟩
  · exact ⟨65450821, by norm_num⟩
  · exact ⟨65939239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases405 (i : ℕ) (lo : 405 ≤ i) (hi : i ≤ 414) : Row i := by
  interval_cases i
  · exact ⟨66430121, by norm_num⟩
  · exact ⟨66923411, by norm_num⟩
  · exact ⟨67419139, by norm_num⟩
  · exact ⟨67917293, by norm_num⟩
  · exact ⟨68417891, by norm_num⟩
  · exact ⟨68920997, by norm_num⟩
  · exact ⟨69426529, by norm_num⟩
  · exact ⟨69934523, by norm_num⟩
  · exact ⟨70444981, by norm_num⟩
  · exact ⟨70957919, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases415 (i : ℕ) (lo : 415 ≤ i) (hi : i ≤ 424) : Row i := by
  interval_cases i
  · exact ⟨71473333, by norm_num⟩
  · exact ⟨71991289, by norm_num⟩
  · exact ⟨72511711, by norm_num⟩
  · exact ⟨73034617, by norm_num⟩
  · exact ⟨73560043, by norm_num⟩
  · exact ⟨74087983, by norm_num⟩
  · exact ⟨74618449, by norm_num⟩
  · exact ⟨75151411, by norm_num⟩
  · exact ⟨75686957, by norm_num⟩
  · exact ⟨76225007, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases425 (i : ℕ) (lo : 425 ≤ i) (hi : i ≤ 434) : Row i := by
  interval_cases i
  · exact ⟨76765597, by norm_num⟩
  · exact ⟨77308769, by norm_num⟩
  · exact ⟨77854481, by norm_num⟩
  · exact ⟨78402749, by norm_num⟩
  · exact ⟨78953579, by norm_num⟩
  · exact ⟨79506979, by norm_num⟩
  · exact ⟨80062981, by norm_num⟩
  · exact ⟨80621561, by norm_num⟩
  · exact ⟨81182723, by norm_num⟩
  · exact ⟨81746491, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases435 (i : ℕ) (lo : 435 ≤ i) (hi : i ≤ 444) : Row i := by
  interval_cases i
  · exact ⟨82312873, by norm_num⟩
  · exact ⟨82881847, by norm_num⟩
  · exact ⟨83453449, by norm_num⟩
  · exact ⟨84027653, by norm_num⟩
  · exact ⟨84604517, by norm_num⟩
  · exact ⟨85183981, by norm_num⟩
  · exact ⟨85766053, by norm_num⟩
  · exact ⟨86350843, by norm_num⟩
  · exact ⟨86938301, by norm_num⟩
  · exact ⟨87528379, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases445 (i : ℕ) (lo : 445 ≤ i) (hi : i ≤ 454) : Row i := by
  interval_cases i
  · exact ⟨88121123, by norm_num⟩
  · exact ⟨88716533, by norm_num⟩
  · exact ⟨89314609, by norm_num⟩
  · exact ⟨89915383, by norm_num⟩
  · exact ⟨90518837, by norm_num⟩
  · exact ⟨91124983, by norm_num⟩
  · exact ⟨91733839, by norm_num⟩
  · exact ⟨92345401, by norm_num⟩
  · exact ⟨92959673, by norm_num⟩
  · exact ⟨93576599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases455 (i : ℕ) (lo : 455 ≤ i) (hi : i ≤ 464) : Row i := by
  interval_cases i
  · exact ⟨94196369, by norm_num⟩
  · exact ⟨94818793, by norm_num⟩
  · exact ⟨95443991, by norm_num⟩
  · exact ⟨96071909, by norm_num⟩
  · exact ⟨96702577, by norm_num⟩
  · exact ⟨97335989, by norm_num⟩
  · exact ⟨97972169, by norm_num⟩
  · exact ⟨98611103, by norm_num⟩
  · exact ⟨99252823, by norm_num⟩
  · exact ⟨99897341, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 464) : Row i := by
  by_cases hb165 : i ≤ 174
  · exact cases165 i (by omega) hb165
  by_cases hb175 : i ≤ 184
  · exact cases175 i (by omega) hb175
  by_cases hb185 : i ≤ 194
  · exact cases185 i (by omega) hb185
  by_cases hb195 : i ≤ 204
  · exact cases195 i (by omega) hb195
  by_cases hb205 : i ≤ 214
  · exact cases205 i (by omega) hb205
  by_cases hb215 : i ≤ 224
  · exact cases215 i (by omega) hb215
  by_cases hb225 : i ≤ 234
  · exact cases225 i (by omega) hb225
  by_cases hb235 : i ≤ 244
  · exact cases235 i (by omega) hb235
  by_cases hb245 : i ≤ 254
  · exact cases245 i (by omega) hb245
  by_cases hb255 : i ≤ 264
  · exact cases255 i (by omega) hb255
  by_cases hb265 : i ≤ 274
  · exact cases265 i (by omega) hb265
  by_cases hb275 : i ≤ 284
  · exact cases275 i (by omega) hb275
  by_cases hb285 : i ≤ 294
  · exact cases285 i (by omega) hb285
  by_cases hb295 : i ≤ 304
  · exact cases295 i (by omega) hb295
  by_cases hb305 : i ≤ 314
  · exact cases305 i (by omega) hb305
  by_cases hb315 : i ≤ 324
  · exact cases315 i (by omega) hb315
  by_cases hb325 : i ≤ 334
  · exact cases325 i (by omega) hb325
  by_cases hb335 : i ≤ 344
  · exact cases335 i (by omega) hb335
  by_cases hb345 : i ≤ 354
  · exact cases345 i (by omega) hb345
  by_cases hb355 : i ≤ 364
  · exact cases355 i (by omega) hb355
  by_cases hb365 : i ≤ 374
  · exact cases365 i (by omega) hb365
  by_cases hb375 : i ≤ 384
  · exact cases375 i (by omega) hb375
  by_cases hb385 : i ≤ 394
  · exact cases385 i (by omega) hb385
  by_cases hb395 : i ≤ 404
  · exact cases395 i (by omega) hb395
  by_cases hb405 : i ≤ 414
  · exact cases405 i (by omega) hb405
  by_cases hb415 : i ≤ 424
  · exact cases415 i (by omega) hb415
  by_cases hb425 : i ≤ 434
  · exact cases425 i (by omega) hb425
  by_cases hb435 : i ≤ 444
  · exact cases435 i (by omega) hb435
  by_cases hb445 : i ≤ 454
  · exact cases445 i (by omega) hb445
  exact cases455 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a329931_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
