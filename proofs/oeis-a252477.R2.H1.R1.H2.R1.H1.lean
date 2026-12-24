import OMAReductions.R_oeis_a252477_R2_H1_R1_H2_R1

-- The prime lies in the open interval between the two consecutive squares.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p ∈ Set.Ioo (i^2) ((i+1)^2), Nat.Prime p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨22807, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨23117, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨23417, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨23719, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨24029, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨24337, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨24659, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨24967, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨25301, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨25601, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨25931, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨26249, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨26573, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨26903, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨27239, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨27581, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨27893, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨28229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨28571, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨28901, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨29243, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨29587, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨29947, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨30293, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨30631, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨30977, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨31333, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨31687, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨32051, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨32401, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨32771, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨33149, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨33493, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨33857, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨34231, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨34603, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨34981, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨35353, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨35729, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨36107, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨36493, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨36871, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨37253, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨37643, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨38039, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨38431, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨38821, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨39209, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨39607, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨40009, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨40423, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨40813, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨41213, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨41617, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨42043, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨42437, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨42853, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨43271, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨43691, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨44101, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨44531, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨44953, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨45377, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨45817, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨46229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨46663, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨47093, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨47527, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨47963, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨48407, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨48847, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨49297, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨49739, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨50177, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨50627, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨51109, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨51539, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨51991, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨52453, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨52901, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨53377, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨53831, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨54293, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨54767, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨55229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨55697, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨56171, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨56659, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨57131, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨57601, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨58099, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨58567, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨59051, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨59539, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨60029, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨60521, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨61027, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨61507, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨62003, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨62501, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨63029, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨63521, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨64013, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨64553, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨65027, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨65537, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨66067, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨66569, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨67103, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨67601, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨68141, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨68659, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨69191, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨69697, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨70229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨70769, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨71293, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨71837, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨72367, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨72901, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨73453, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨73999, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨74531, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨75079, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨75629, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨76207, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨76733, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨77291, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨77849, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨78401, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨78977, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨79531, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨80107, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨80657, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨81233, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨81799, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨82373, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨82963, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨83537, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨84121, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨84691, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨85297, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨85853, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨86441, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨87037, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨87623, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨88211, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨88807, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨89413, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨90001, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨90617, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨91229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨91811, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨92419, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨93047, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨93637, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨94253, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨94873, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨95483, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨96137, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨96731, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨97367, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨97973, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨98597, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨99233, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨99859, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨100493, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨101141, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨101771, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨102407, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨103043, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨103687, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨104347, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨104987, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨105649, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨106277, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨106937, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨107599, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨108247, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨108907, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨109567, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨110233, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨110899, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨111577, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨112237, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨112901, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨113591, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨114259, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨114941, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨115601, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨116293, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨116969, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨117659, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨118343, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨119027, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨119723, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨120413, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨121123, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨121843, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨122501, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨123203, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨123911, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨124633, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨125329, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨126031, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨126739, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨127453, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨128173, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨128903, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨129607, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨130337, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨131059, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨131771, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨132499, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨133241, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨133963, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨134699, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨135427, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨136163, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨136943, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨137653, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨138389, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨139133, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨139883, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨140627, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨141397, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨142151, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨142897, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨143651, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨144407, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨145177, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨145931, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨146701, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨147457, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨148229, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨148997, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨149771, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨150551, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨151337, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨152111, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 405) : Row i := by
  interval_cases i
  · exact ⟨152897, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨153689, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨154459, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨155251, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨156041, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨156817, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨157627, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨158407, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨159209, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨160001, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨160807, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨161611, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨162413, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨163223, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨164039, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases406 (i : ℕ) (lo : 406 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨164837, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨165653, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨166471, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨167309, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨168109, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨168937, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨169751, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨170579, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨171401, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨172243, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨173059, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨173891, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨174737, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨175573, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨176401, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨177257, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨178091, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨178931, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨179779, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨180629, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨181499, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨182333, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨183191, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨184043, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨184901, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨185767, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨186629, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨187507, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨188359, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨189229, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨190097, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨190979, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨191861, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨192737, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨193601, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨194483, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨195389, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨196271, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨197137, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨198031, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨198929, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨199811, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨200713, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨201611, by norm_num [Set.mem_Ioo], by norm_num⟩
  · exact ⟨202519, by norm_num [Set.mem_Ioo], by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 450) : Row i := by
  by_cases hb151 : i ≤ 165
  · exact cases151 i (by omega) hb151
  by_cases hb166 : i ≤ 180
  · exact cases166 i (by omega) hb166
  by_cases hb181 : i ≤ 195
  · exact cases181 i (by omega) hb181
  by_cases hb196 : i ≤ 210
  · exact cases196 i (by omega) hb196
  by_cases hb211 : i ≤ 225
  · exact cases211 i (by omega) hb211
  by_cases hb226 : i ≤ 240
  · exact cases226 i (by omega) hb226
  by_cases hb241 : i ≤ 255
  · exact cases241 i (by omega) hb241
  by_cases hb256 : i ≤ 270
  · exact cases256 i (by omega) hb256
  by_cases hb271 : i ≤ 285
  · exact cases271 i (by omega) hb271
  by_cases hb286 : i ≤ 300
  · exact cases286 i (by omega) hb286
  by_cases hb301 : i ≤ 315
  · exact cases301 i (by omega) hb301
  by_cases hb316 : i ≤ 330
  · exact cases316 i (by omega) hb316
  by_cases hb331 : i ≤ 345
  · exact cases331 i (by omega) hb331
  by_cases hb346 : i ≤ 360
  · exact cases346 i (by omega) hb346
  by_cases hb361 : i ≤ 375
  · exact cases361 i (by omega) hb361
  by_cases hb376 : i ≤ 390
  · exact cases376 i (by omega) hb376
  by_cases hb391 : i ≤ 405
  · exact cases391 i (by omega) hb391
  by_cases hb406 : i ≤ 420
  · exact cases406 i (by omega) hb406
  by_cases hb421 : i ≤ 435
  · exact cases421 i (by omega) hb421
  exact cases436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a252477_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
